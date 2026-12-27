import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573631 : Store4 := (node (node (node (node (node (lf 548871) (lf 8855301943827497287824) (lf 4722803383716721393696) (lf 12215148598)) (node (lf 10134659219) (lf 1581237) (lf 7584211051) (lf 131956428636256)) (node (lf 18144022470681) (lf 13893214411) (lf 7986798679) (lf 18144022470681)) (node (lf 11879653543) (lf 14564368595) (lf 3211625) (lf 11879653543))) (node (node (lf 13355901063) (lf 1482931) (lf 860261) (lf 123156980039726)) (node (lf 1237015) (lf 4362592303) (lf 1080995317645164718) (lf 16241328242)) (node (lf 35736342700049) (lf 4058707078566841499662) (lf 2072701) (lf 35736342700049)) (node (lf 15906218155) (lf 66526963769431) (lf 131951059927056) (lf 15906218155))) (node (node (lf 11476885643) (lf 135802102669491) (lf 135805189808295) (lf 131953610063926)) (node (lf 101715631349911) (lf 680003) (lf 1085497268139327664) (lf 101715631349911)) (node (lf 319523) (lf 62127843434513) (lf 1007727) (lf 319523)) (node (lf 131403384971431) (lf 14765670554) (lf 133051108442136) (lf 131403384971431))) (node (node (lf 113811198697611) (lf 66524279136281) (lf 128108541313192) (lf 123159127523406)) (node (lf 10537361547) (lf 113263121064070) (lf 2007157) (lf 10537361547)) (node (lf 100617059377319) (lf 123709085524113) (lf 8658034801) (lf 100617059377319)) (node (lf 97318524493969) (lf 14832738461) (lf 138548935098396) (lf 97318524493969)))) (node (node (node (lf 1335431) (lf 12282405043) (lf 123709890961569) (lf 15033720928)) (node (lf 12013723795) (lf 1482909) (lf 7449960551) (lf 15435907174)) (node (lf 18144022437905) (lf 6241787981) (lf 16577880247) (lf 18144022437905)) (node (lf 12416589993) (lf 14832836821) (lf 83572547584016) (lf 12416589993))) (node (node (lf 92918464454791) (lf 12416622741) (lf 65427989127207) (lf 131953073193006)) (node (lf 47830836371475) (lf 4228243487) (lf 4722875450107926216752) (lf 47830836371475)) (node (lf 106113677893785) (lf 131405666967755) (lf 576529479968325724) (lf 106113677893785)) (node (lf 1417357) (lf 123709622493337) (lf 85772107743256) (lf 1417357))) (node (node (lf 918828891648401546) (lf 100617327796375) (lf 9076843046387410583718) (lf 12885450816)) (node (lf 119309428072601) (lf 696387) (lf 4501537042520552914994) (lf 119309428072601)) (node (lf 1466531) (lf 132505178595533) (lf 974943) (lf 1466531)) (node (lf 1071953480082866318) (lf 68725987057749) (lf 10940022812) (lf 1071953480082866318))) (node (node (lf 927837190414786698) (lf 106115288719529) (lf 4501501009324950700106) (lf 133054732320846)) (node (lf 1286173) (lf 7047159881) (lf 139104664576181) (lf 1286173)) (node (lf 127005875314855) (lf 8265082710607389065360) (lf 8657969217) (lf 127005875314855)) (node (lf 132503030849681) (lf 139103322218701) (lf 12885426206) (lf 132503030849681)))) (node (node (node (lf 89070240874630) (lf 133602810945683) (lf 123709823844512) (lf 16241680498)) (node (lf 14161436819) (lf 2072733) (lf 7449927727) (lf 138553901154406)) (node (lf 53328528793617) (lf 14832771277) (lf 66527500640313) (lf 53328528793617)) (node (lf 15637749897) (lf 16443416725) (lf 95667175669776) (lf 15637749897))) (node (node (lf 110511187435657) (lf 1499191) (lf 4353927053985891008550) (lf 105565330604086)) (node (lf 100615582834823) (lf 576496490592469024) (lf 132507057856721) (lf 100615582834823)) (node (lf 123708011454621) (lf 1071971074416656582) (lf 16980484317) (lf 123708011454621)) (node (lf 61026184060943) (lf 119311240331416) (lf 100065759117336) (lf 61026184060943))) (node (node (lf 43432789811215) (lf 828762948696850582) (lf 66528037642343) (lf 126456722931776)) (node (lf 7969822186296669536392) (lf 1745101) (lf 134706483585203) (lf 7969822186296669536392)) (node (lf 1482915) (lf 114912858284177) (lf 778303) (lf 1482915)) (node (lf 35737416622097) (lf 68725987057693) (lf 113260167282716) (lf 35737416622097))) (node (node (lf 97317584773263) (lf 106115288604825) (lf 1941613) (lf 15435874390)) (node (lf 14832345237) (lf 13490512009) (lf 2023543) (lf 14832345237)) (node (lf 127005338427527) (lf 12470386349580669698066) (lf 3309875) (lf 127005338427527)) (node (lf 106114751733905) (lf 6510338135) (lf 15435874334) (lf 106114751733905)))) (node (node (node (lf 10134610055) (lf 16308920467) (lf 63229100089443) (lf 105564793733166)) (node (lf 117108257235091) (lf 16980123821) (lf 16175194287) (lf 16912449642)) (node (lf 53328528777241) (lf 15906480269) (lf 4722911483302723125304) (lf 53328528777241)) (node (lf 11611234443) (lf 4353854988144777773078) (lf 9664380944) (lf 11611234443))) (node (node (lf 13624254603) (lf 4353710855362368028694) (lf 135805324288167) (lf 123157516910646)) (node (lf 100065759912070) (lf 12953526433) (lf 1085498367919587504) (lf 100065759912070)) (node (lf 123708011454609) (lf 1071970524325265550) (lf 1056879) (lf 123708011454609)) (node (lf 97318524510351) (lf 14832722075) (lf 123155503644696) (lf 97318524510351))) (node (node (lf 113809185431691) (lf 1107986125593821334) (lf 132506789404841) (lf 12885884992)) (node (lf 17044376608779) (lf 127007486189767) (lf 1108019665061036210) (lf 17044376608779)) (node (lf 98967590600866) (lf 132506252353741) (lf 8658067577) (lf 98967590600866)) (node (lf 106114751783085) (lf 15101304989) (lf 10469851164) (lf 106114751783085))) (node (node (lf 7674638256168252850316) (lf 1466523) (lf 139104396091565) (lf 983126)) (node (lf 3468267126628559306766) (lf 15638143177) (lf 8121147447) (lf 3468267126628559306766)) (node (lf 8486322021408760414342) (lf 16309182611) (lf 3342661) (lf 8486322021408760414342)) (node (lf 7084346957107568115856) (lf 6376054815) (lf 983070) (lf 7084346957107568115856))))) (node (node (node (node (lf 9518817198302440800262) (lf 8855301943827363070096) (lf 4722803383716721328160) (lf 12886237248)) (node (lf 12013707411) (lf 1581229) (lf 7584211047) (lf 133055940280416)) (node (lf 18144022470673) (lf 13758980235) (lf 7986798647) (lf 18144022470673)) (node (lf 12416524455) (lf 14832804051) (lf 3309941) (lf 12416524455))) (node (node (lf 13356032135) (lf 12148170901) (lf 893029) (lf 11677769774)) (node (lf 30238650343447) (lf 4362592287) (lf 1974385) (lf 138554706460786)) (node (lf 53330676293657) (lf 4058707078566841466894) (lf 4722929499901061333084) (lf 53330676293657)) (node (lf 1450157) (lf 53332287348761) (lf 133050571571216) (lf 1450157))) (node (node (lf 13624369291) (lf 101717107859607) (lf 9076870068535266394310) (lf 133053121708086)) (node (lf 119307817394327) (lf 811075) (lf 1990771) (lf 119307817394327)) (node (lf 417827) (lf 62128917192777) (lf 1007711) (lf 417827)) (node (lf 792729753094504590) (lf 14765605018) (lf 10201530392) (lf 792729753094504590))) (node (node (lf 113811198697607) (lf 66524816023577) (lf 131957033337000) (lf 126457662455886)) (node (lf 1286299) (lf 126457260597382) (lf 68727597867123) (lf 1286299)) (node (lf 96218610196615) (lf 132505178546321) (lf 8658034785) (lf 96218610196615)) (node (lf 132503030849705) (lf 16980353181) (lf 1335326) (lf 132503030849705)))) (node (node (node (lf 1204363) (lf 100617462112403) (lf 123709890896033) (lf 15436374118)) (node (lf 14161207443) (lf 2072757) (lf 7449960527) (lf 131956831289446)) (node (lf 35736342749209) (lf 14027432139) (lf 16577781943) (lf 35736342749209)) (node (lf 11879653513) (lf 16443449557) (lf 85771570872336) (lf 11879653513))) (node (node (lf 92919001325703) (lf 16443187381) (lf 4353927054535982596166) (lf 133052584837166)) (node (lf 47830836371463) (lf 1581121) (lf 4722875450107926020144) (lf 47830836371463)) (node (lf 123705863938201) (lf 114912858300559) (lf 139104664527069) (lf 123705863938201)) (node (lf 1941677) (lf 123709622395033) (lf 10200793112) (lf 1941677))) (node (node (lf 918828892453707914) (lf 135801968418983) (lf 9076870068535266164902) (lf 113262583201856)) (node (lf 6789122479188201341064) (lf 11953940565911115726914) (lf 4501537041969656250418) (lf 6789122479188201341064)) (node (lf 1859747) (lf 114912858316945) (lf 974911) (lf 1859747)) (node (lf 1071953480082833550) (lf 53332555767837) (lf 95667980976156) (lf 1071953480082833550))) (node (node (lf 927837190414786694) (lf 106115288719513) (lf 4501501009324950700074) (lf 13825409102)) (node (lf 10805813403) (lf 14027399367) (lf 134706483601589) (lf 10805813403)) (node (lf 127004935774343) (lf 8855378520966094717072) (lf 8657838145) (lf 127004935774343)) (node (lf 106114751766673) (lf 123709890863261) (lf 13825064990) (lf 106114751766673)))) (node (node (node (lf 9597689991) (lf 12282388627) (lf 123709823778976) (lf 1335416)) (node (lf 7748434236364146507923) (lf 12953493661) (lf 7449731119) (lf 16107044970)) (node (lf 53330676293663) (lf 15906513101) (lf 4722911483303528562776) (lf 53330676293663)) (node (lf 8560118009301034123400) (lf 52232775721031) (lf 100065222246416) (lf 8560118009301034123400))) (node (node (lf 110512261177481) (lf 31339772796951) (lf 131407277777123) (lf 12214362166)) (node (lf 819738705199775878) (lf 4722659250934043246624) (lf 132507057856689) (lf 819738705199775878)) (node (lf 106113677861009) (lf 936862535504150670) (lf 139104597410012) (lf 106113677861009)) (node (lf 4058562945784431853582) (lf 123159866572952) (lf 105563317338136) (lf 4058562945784431853582))) (node (node (lf 43433863553039) (lf 1107986675685277862) (lf 108807456308923179341512744) (lf 12885770304)) (node (lf 7969822190145161576584) (lf 14228750536) (lf 135805995212979) (lf 7969822190145161576584)) (node (lf 1417385) (lf 132506252353743) (lf 4722915986902753198142) (lf 1417385)) (node (lf 62126769446959) (lf 15101305045) (lf 10469687324) (lf 62126769446959))) (node (node (lf 6493974569610265067656) (lf 833265998702641304) (lf 68727060930667) (lf 868438)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 8121147507) (lf 8117288054694580748428)) (node (lf 127005875298439) (lf 16309199059) (lf 3350935) (lf 127005875298439)) (node (lf 132504104607913) (lf 6510338127) (lf 868382) (lf 132504104607913)))) (node (node (node (lf 11208351879) (lf 8929043885775664726162) (lf 15436898466) (lf 11677491246)) (node (lf 99516339658901) (lf 16980123805) (lf 16040911055) (lf 133057014022256)) (node (lf 35736342732817) (lf 1695823) (lf 8389615731) (lf 35736342732817)) (node (lf 11745452171) (lf 4353854988144777674774) (lf 123154966773776) (lf 11745452171))) (node (node (lf 10403045515) (lf 4353710854812276670486) (lf 128108608413863) (lf 12214640694)) (node (lf 100065692762246) (lf 12953460897) (lf 8892402629997261095088) (lf 100065692762246)) (node (lf 864779649611399312) (lf 1712209) (lf 1056863) (lf 864779649611399312)) (node (lf 131403519221931) (lf 14161633435) (lf 126454038577176) (lf 131403519221931))) (node (node (lf 96216999387271) (lf 1515577) (lf 132506789159081) (lf 138551351017536)) (node (lf 10537361555) (lf 113812943986823) (lf 1108019665060905138) (lf 10537361555)) (node (lf 1368103) (lf 123709085556881) (lf 8658067569) (lf 1368103)) (node (lf 97318524526737) (lf 16980353237) (lf 131951865233436) (lf 97318524526737))) (node (node (lf 7674638256168252850312) (lf 1400987) (lf 131957301805228) (lf 16912449622)) (node (lf 3468267126628559273998) (lf 14564270217) (lf 7986896999) (lf 3468267126628559273998)) (node (lf 8486322024707295297670) (lf 133055135768722) (lf 3293523) (lf 8486322024707295297670)) (node (lf 8855301943827497320616) (lf 6375989279) (lf 16912449566) (lf 8855301943827497320616))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 4722803383716452892704) (lf 13825761358)) (node (lf 14161191059) (lf 1581213) (lf 7584211023) (lf 15033368672)) (node (lf 35736342749213) (lf 13893197963) (lf 7986667575) (lf 35736342749213)) (node (lf 11342766217) (lf 16443416787) (lf 3187075) (lf 11342766217))) (node (node (lf 7305658333200028598407) (lf 16443154611) (lf 958565) (lf 126455514972206)) (node (lf 47830836387863) (lf 4228309039) (lf 62129856716849) (lf 16912449656)) (node (lf 53330676293649) (lf 4058707078016750108686) (lf 576529479968391276) (lf 53330676293649)) (node (lf 11879686285) (lf 66526426882073) (lf 9664659472) (lf 11879686285))) (node (node (lf 13624500363) (lf 135802102669479) (lf 9076870068535266394278) (lf 12214796342)) (node (lf 119309428007063) (lf 598083) (lf 4501537042520553046098) (lf 119309428007063)) (node (lf 1368227) (lf 62128917192721) (lf 1007679) (lf 1368227)) (node (lf 1071953480082866342) (lf 14094516378) (lf 138548666662936) (lf 1071953480082866342))) (node (node (lf 783705509597364358) (lf 106115288719541) (lf 67627280850987) (lf 13825294414)) (node (lf 1269907) (lf 1646665) (lf 112434676543674628493180980) (lf 1269907)) (node (lf 127005338443943) (lf 132506252353681) (lf 8658034753) (lf 127005338443943)) (node (lf 106114751783057) (lf 139103322218709) (lf 11677319198) (lf 106114751783057)))) (node (node (node (lf 1335435) (lf 12148170899) (lf 123709622460577) (lf 1335402)) (node (lf 12013756563) (lf 1417373) (lf 7449960495) (lf 133056342933606)) (node (lf 53328528793625) (lf 14832738507) (lf 135805928259766) (lf 53328528793625)) (node (lf 15637815465) (lf 16443482325) (lf 9663922192) (lf 15637815465))) (node (node (lf 110511187370119) (lf 1482901) (lf 4353927054535982596134) (lf 11677925422)) (node (lf 47832447049751) (lf 576496490592534576) (lf 4722875450107657584688) (lf 47832447049751)) (node (lf 106113677893777) (lf 114912858267791) (lf 16980549869) (lf 106113677893777)) (node (lf 15906218125) (lf 123159866671304) (lf 10939990040) (lf 15906218125))) (node (node (lf 1171471) (lf 135801968418967) (lf 9076870067985174806694) (lf 12885606464)) (node (lf 7969714099905612644488) (lf 1679561) (lf 135806129692883) (lf 7969714099905612644488)) (node (lf 1384611) (lf 123709085573321) (lf 909407) (lf 1384611)) (node (lf 1071952929991475342) (lf 68725987057741) (lf 100066027552796) (lf 1071952929991475342))) (node (node (lf 1187857) (lf 101717107875993) (lf 4501501009324950503466) (lf 138552290541646)) (node (lf 14832378013) (lf 14564270279) (lf 134706416484532) (lf 14832378013)) (node (lf 100617059360903) (lf 8855446076609772716176) (lf 3326211) (lf 100617059360903)) (node (lf 132504104607917) (lf 139103322218653) (lf 704542) (lf 132504104607917)))) (node (node (node (lf 10134560903) (lf 16308953267) (lf 123709555343520) (lf 16912769148)) (node (lf 86321931657363) (lf 16980123829) (lf 16175194343) (lf 16241279082)) (node (lf 18143888220177) (lf 14027432077) (lf 4722911483303528562744) (lf 18143888220177)) (node (lf 1400875) (lf 48934106488855) (lf 105562780467216) (lf 1400875))) (node (node (lf 9597722763) (lf 65424767508519) (lf 128108608643239) (lf 113261912113206)) (node (lf 83573018345606) (lf 576496490189815840) (lf 132506789224625) (lf 83573018345606)) (node (lf 123705863905425) (lf 1071971074416656526) (lf 1056891) (lf 123705863905425)) (node (lf 4058562945784431820814) (lf 14832787659) (lf 113259898847256) (lf 4058562945784431820814))) (node (node (lf 43433863667727) (lf 1107986675685277846) (lf 108807751456828358694338600) (lf 131954281152576)) (node (lf 7969822190145161560200) (lf 1630279) (lf 133605898215603) (lf 7969822190145161560200)) (node (lf 1482921) (lf 123709085573265) (lf 2023663) (lf 1482921)) (node (lf 62125695688721) (lf 15101305037) (lf 123155772080156) (lf 62125695688721))) (node (node (lf 7674566190327676371080) (lf 864792845361676440) (lf 62129722712141) (lf 16107044950)) (node (lf 3468132018089646800910) (lf 15638077641) (lf 8121147495) (lf 3468132018089646800910)) (node (lf 6715398561535624495238) (lf 14295916691) (lf 3195205) (lf 6715398561535624495238)) (node (lf 132503030800529) (lf 6510338079) (lf 16107044894) (lf 132503030800529)))) (node (node (node (lf 13355835527) (lf 3825639475) (lf 133056343859362) (lf 113261375242286)) (node (lf 117108525703317) (lf 1135012671294636188) (lf 16040911023) (lf 16107110512)) (node (lf 53328528777233) (lf 44535523106831) (lf 8389615723) (lf 53328528777233)) (node (lf 783720904639398026) (lf 4353854987594686316566) (lf 126453501706256) (lf 783720904639398026))) (node (node (lf 11476787339) (lf 101717107957927) (lf 131407143526599) (lf 126456051843126)) (node (lf 1253401) (lf 106115221553312) (lf 1085498367919390896) (lf 1253401)) (node (lf 1008894837687255184) (lf 62128917192783) (lf 1056831) (lf 1008894837687255184)) (node (lf 97318524477583) (lf 14765670602) (lf 10201415704) (lf 97318524477583))) (node (node (lf 113809185431687) (lf 35737953558553) (lf 131957033582792) (lf 16912449603)) (node (lf 10537361555) (lf 127007083520135) (lf 1099011914909499570) (lf 10537361555)) (node (lf 56628540203047) (lf 132505178579089) (lf 8658067553) (lf 56628540203047)) (node (lf 132503030849709) (lf 14832803997) (lf 133051376877596) (lf 132503030849709))) (node (node (lf 7674638256168252833928) (lf 12013887643) (lf 138554371571884) (lf 126458870415456)) (node (lf 3468267126078467915790) (lf 8560262142083443769480) (lf 7986896983) (lf 3468267126078467915790)) (node (lf 7046766631) (lf 6241820755) (lf 3318163) (lf 7046766631)) (node (lf 8855234388183685070992) (lf 1843297) (lf 11678277678) (lf 8855234388183685070992))))) (node (node (node (node (lf 1204359) (lf 11289650596080848748562) (lf 123709890961617) (lf 1335382)) (node (lf 10403111059) (lf 2072769) (lf 7584210991) (lf 138553498501216)) (node (lf 53328528793629) (lf 113263389532298) (lf 16577880295) (lf 53328528793629)) (node (lf 15637749927) (lf 14295916693) (lf 3219847) (lf 15637749927))) (node (node (lf 84122371432583) (lf 1515701) (lf 1892455) (lf 11677810734)) (node (lf 47832447000599) (lf 4228309023) (lf 4722875450107926216784) (lf 47832447000599)) (node (lf 88521223381137) (lf 114912858300615) (lf 576529479968391260) (lf 88521223381137)) (node (lf 15906250925) (lf 66526963769369) (lf 138548129792016) (lf 15906250925))) (node (node (lf 86321394720907) (lf 135802102669463) (lf 8781695141208057757862) (lf 138550679928886)) (node (lf 119309428007061) (lf 630851) (lf 4501537042520553046066) (lf 119309428007061)) (node (lf 1400995) (lf 123709085573325) (lf 974959) (lf 1400995)) (node (lf 8781442908838841073806) (lf 1810525) (lf 10469228572) (lf 8781442908838841073806))) (node (node (lf 927820697673220230) (lf 101717107974297) (lf 67627146371115) (lf 131955220676686)) (node (lf 1269899) (lf 7047028807) (lf 139104664576213) (lf 1269899)) (node (lf 100616656707719) (lf 8855446076609906966728) (lf 8657969249) (lf 100616656707719)) (node (lf 132504104607919) (lf 123709890928797) (lf 12214255646) (lf 132504104607919)))) (node (node (node (lf 1335443) (lf 16308936883) (lf 123709823844560) (lf 16107462768)) (node (lf 14161240211) (lf 2072749) (lf 7449927759) (lf 15436021862)) (node (lf 35736342749201) (lf 15906480331) (lf 66528440295513) (lf 35736342749201)) (node (lf 15637881001) (lf 14832803989) (lf 10939924496) (lf 15637881001))) (node (node (lf 92919001391241) (lf 2007221) (lf 4353927054535982366758) (lf 138550143057966)) (node (lf 100615582834835) (lf 576496490592534560) (lf 132507192107217) (lf 100615582834835)) (node (lf 123705863938193) (lf 131405532684431) (lf 16980549853) (lf 123705863938193)) (node (lf 1433647) (lf 123159866671256) (lf 95667712540696) (lf 1433647))) (node (node (lf 25840603766799) (lf 135801968320663) (lf 1908841) (lf 123158187999296)) (node (lf 7969822190145161576596) (lf 1745097) (lf 134706483716307) (lf 7969822190145161576596)) (node (lf 1417379) (lf 132505178595529) (lf 909375) (lf 1417379)) (node (lf 1450033) (lf 53332555702301) (lf 105563585773596) (lf 1450033))) (node (node (lf 114908697059469) (lf 106115288703129) (lf 4501501008774590709802) (lf 15033172054)) (node (lf 10537312397) (lf 15638012103) (lf 138554908508340) (lf 10537312397)) (node (lf 127005875364007) (lf 1728595) (lf 3162407) (lf 127005875364007)) (node (lf 132503030833297) (lf 9298167940976408625308) (lf 15033171998) (lf 132503030833297)))) (node (node (node (lf 13355786375) (lf 133602945163411) (lf 1859683) (lf 100067235512366)) (node (lf 99516071190675) (lf 12953428125) (lf 16175194319) (lf 983146)) (node (lf 35736342732825) (lf 15906611405) (lf 4722911483303528431672) (lf 35736342732825)) (node (lf 11745468587) (lf 4353854988144777773126) (lf 113259361976336) (lf 11745468587))) (node (node (lf 11476770955) (lf 4353710855362368126998) (lf 135805324288199) (lf 12214517814)) (node (lf 100065759912082) (lf 12953526449) (lf 1085498367919587536) (lf 100065759912082)) (node (lf 123708011454617) (lf 1071971074416623758) (lf 1056887) (lf 123708011454617)) (node (lf 97318524510375) (lf 14832787611) (lf 10201251864) (lf 97318524510375))) (node (node (lf 96216999387275) (lf 1107986675685179542) (lf 132506789404873) (lf 133053792796736)) (node (lf 1269787) (lf 56630687948871) (lf 1108019665061036242) (lf 1269787)) (node (lf 1482925) (lf 132505178595473) (lf 2015470) (lf 1482925)) (node (lf 62126769446929) (lf 16980386013) (lf 126454307012636) (lf 62126769446929))) (node (node (lf 7674638247921714299016) (lf 1466539) (lf 139104396091597) (lf 16241279062)) (node (lf 3468267126628559306774) (lf 14027399305) (lf 8121147479) (lf 3468267126628559306774)) (node (lf 8486285992611741450374) (lf 133604958691475) (lf 3293509) (lf 8486285992611741450374)) (node (lf 132504104607889) (lf 6376054863) (lf 16241279006) (lf 132504104607889)))) (node (node (node (lf 11208417415) (lf 7852204085) (lf 16242204834) (lf 11677646894)) (node (lf 954862087519248530) (lf 4362592311) (lf 16040714415) (lf 138554572243056)) (node (lf 53330676293661) (lf 4058707078566841499718) (lf 8255332459) (lf 53330676293661)) (node (lf 1417387) (lf 1777753) (lf 9664544784) (lf 1417387))) (node (node (lf 13624270987) (lf 101717107957911) (lf 131407143526567) (lf 12214681654)) (node (lf 119307280507029) (lf 614467) (lf 1085498367650955440) (lf 119307280507029)) (node (lf 1008911880453062800) (lf 53331750412305) (lf 1007735) (lf 1008911880453062800)) (node (lf 96218744414351) (lf 120960373571738) (lf 131951596797976) (lf 96218744414351))) (node (node (lf 113811198713999) (lf 66524816023607) (lf 131957033582760) (lf 13825130574)) (node (lf 10537361547) (lf 127007486173319) (lf 1108019114164240562) (lf 10537361547)) (node (lf 88859811120682653817520134) (lf 132506252353737) (lf 8658067521) (lf 88859811120682653817520134)) (node (lf 106114751783081) (lf 16980353229) (lf 10469965852) (lf 106114751783081))) (node (node (lf 5570453523) (lf 11946770586) (lf 1957999) (lf 15033253984)) (node (lf 1318945) (lf 1663051) (lf 7986896951) (lf 1318945)) (node (lf 7046897705) (lf 6241853525) (lf 3178857) (lf 7046897705)) (node (lf 8855301943827497320592) (lf 4722803383716721393744) (lf 12214255651) (lf 8855301943827497320592))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a9e2cd81d50c41 0x1aa60ea81d70c31 0x1aa42c881d30b29 0x12141f9831e8d53) (w 0xbcc16946ab867a 0xce417583348d5b 0x1ac627a842a8d5f 0x1892359c6a90959)) (q (w 0x18a235ac68b090e 0x1ad635a84830922 0xaca35bc04f0365 0x114434246b983a2) (w 0x75c15946bb8cfa 0x114427a85128d7b 0x1b0613182b28d7f 0x1b0e08983f50809))) (q (q (w 0x3ea362c1d70959 0x120c2a946c78546 0x118a365c4f50d93 0xc2c35646cd830e) (w 0xb4a368c3370d9f 0x9521a5c34b06a2 0xcec20246d3842a 0x1b5e0e982b28dab)) (q (w 0x1b6631882a70bd1 0x1b6e27a84f70ce1 0x1b7624084890d15 0x1b6c34785010cf1) (w 0x18b427b861e8db7 0x13dc28286448dbf 0x19e427c86368dc3 0x1b4419c46e18dc2)))) (q (q (q (w 0x13d427c863c8da3 0x1914281868e8dc7 0x114435946e38dc6 0x44c087859a8d67) (w 0x52410c80108dcb 0x1ba611584ee8dcf 0x1564375c4510a31 0x28c07d46ed89ea)) (q (w 0x193c1eb865a8ddf 0x104c1c086ce8de3 0x1bce1e183c10822 0x196a37ac2a30561) (w 0x9bc0ac46f7850a 0x1bee1d584148df3 0x105237bc2910ded 0x181c00846fd86a6))) (q (q (w 0x1c060f982bc8dff 0x42381c35f0829 0x180c00847058c2a 0x182630480108c07) (w 0xf94383c34d05a5 0x1c26208841507d2 0x104a383c3d50e0d 0xea416983e9068e)) (q (w 0xb4a385c7090756 0x1be2386c3e907ca 0xc041e146f984e2 0x5bc0e2470f87be) (w 0x192c24f86188e23 0x1c561a382d28e27 0xfe433d47178c96 0xfe432f47198bf6))))) (q (q (q (q (w 0xfe4326471b8bd6 0xfdc2f6471d8bd2 0x18d238dc71b07f6 0x17b238fc66b09f2) (w 0x1c8e2f387218a0a 0x19e2392c6010021 0x1c9e326863704be 0xb4a394c16f04b1)) (q (w 0xe84322472b87be 0x1a12396c6390c6e 0x1cbe31c864f04be 0x1cc614081df02b1) (w 0x185a399c3d305a5 0x18060d186010e62 0xa0c14386150df1 0x18bc0ec81588df3))) (q (q (w 0x146c29347318c2a 0x1cc40ef862e8e6b 0x181e30381588e63 0x17e230ac61502b1) (w 0x73239bc5ed09ee 0x155a39cc19b00c2 0xc141e1473b8a12 0x1cfe14f85e68e7b)) (q (w 0x1d061fc83f10bdd 0x1d0e32c84f30cad 0x1d1631884f90cb1 0x1d1e31c84f90d09) (w 0x155a3a4c49f0aad 0x156432c474b88fe 0x15942fc474d8abe 0x159433c474f8bd2)))) (q (q (q (w 0x19b41a9869e8ea3 0x15842b486588ea7 0x15742ac86848eab 0x15842b386848eaf) (w 0x193c2b186588eb3 0x15ac2b286848eb7 0x1164225475b8eb6 0x3c404f475d82ca)) (q (w 0x1792078c22d071e 0xfe430f422d81f6 0xfc032438f8bca 0xb4a3afc3370662) (w 0x1d862098331061a 0xef2040c08101e1 0x12042f940f1860a 0x127422547638bea))) (q (q (w 0x5bc0e6476582de 0x17ac24585f28ecf 0x1dae28d85528ed3 0x1ce624f87390021) (w 0x17923b6c4930c95 0x18623b7c5e90542 0x1dbe3b782a30552 0x1dc62fc83f90cf1)) (q (w 0x19322fec5fd0021 0x181400847738736 0x19bc1fa85ec8c0b 0x10642f947418e82) (w 0x88c04f47758bee 0x1dde0cd81c88447 0xaa40da477980c2 0x5de0a281768ef7)))))) (q (q (q (q (q (w 0x12f425c82f508c1 0x122424186928efb 0x5840ef81ca8eff 0x140427d86768f03) (w 0x1a042b1869c8f07 0x84c12a47598eb2 0xbe425f4785815e 0x1234314478785e6)) (q (w 0x120431347898d26 0x18b23c4c789090e 0x19fa3c5c61f0742 0x1e3e310878d891a) (w 0x1e4616782d106d9 0xcda3c9c4e30a2d 0x14ec35c479585be 0xdbc1e246b98aa2))) (q (q (w 0xe9428b479785fe 0x1e6e19384b68f33 0x1e7601b803d00e5 0x11f23cfc47308d5) (w 0x1e8625f84b90626 0xc4c3d1c461097d 0x1df43d2c47d059a 0x1ea622884a68f4f)) (q (w 0xdbc26247ab88e6 0x1ebe23985228f5b 0xcda3d8c205098d 0x141c33b47b38676) (w 0x14ec3d547b58ce2 0x67c0ce47ab8a9a 0x113c28a47b784fe 0x1eee27185f88f73)))) (q (q (q (w 0x1ef634b825f0ca5 0x19da3ddc7bb0bf5 0xb8a3dfc6370a12 0x81411d47c185d6) (w 0x1f1623985288f87 0x8e23e3c021066d 0x1f0419a47c984c2 0x1c9c15747c18672)) (q (w 0x1f361c183ee8f97 0x8da3e7c1cf0561 0x56c11c47d1840a 0x1f4e0e782b28473) (w 0x1f5612e825f0b85 0x18623ebc41908dd 0x145a3ecc61704be 0xf4429347db84c2))) (q (q (w 0x1f7e1a782d28fbb 0x14a2291c3d10a45 0x97c15947e188e2 0x1f9612f85e88fc7) (w 0x1076284850b0839 0xef4395c3db0e55 0x1fa60ae81b48fcf 0xf023f5c0a3046d)) (q (w 0x8bc29947ed81ca 0x67c0d181c88fdf 0x1fce13d81cc8fe3 0x7323fac1810391) (w 0x8bc27647f78082 0x11c423447f98a66 0x1ff61c2837a8ff7 0x72a3ffc34f066d))))) (q (q (q (q (w 0x115c25b480183c2 0x1c1e1e987069007 0x103a402c411082a 0x113c28c480786a6) (w 0x1ede0a387b69013 0x14ec35e480b84fe 0xbbc0c9480d8aa2 0x7442d0480f85e2)) (q (w 0xe9428c48118c52 0x6bc0e988109027 0x20463548810902b 0x205e2a4853b0dd5) (w 0xb4a40cc2610cb1 0x11cc255481b8602 0x192c1a68716903b 0x207e1ea82d28e2f))) (q (q (w 0xb4a410c4510a29 0x63423048238712 0x155a412c4b7097a 0xd4c25e48278652) (w 0x20ae3eb86509053 0xf02416c15304e9 0xf4c40f482f861a 0x8040a981fe9063)) (q (w 0x80622884a883ff 0x20ce2a1853b0a51 0x1c5241ac0210665 0xd4c1984715869a) (w 0x60c0bb4837892e 0x20ee12c883984aa 0x145a2d6c5ad0021 0x89c15e483d89c2)))) (q (q (q (w 0x210624e841a907f 0x14bc421c22f09dd 0x5360a68010908b 0x962423c35f05a5) (w 0xc442084849842a 0xb3416883b1082a 0xe2c23d85329097 0x85413f484d85a6)) (q (w 0x21460d182bc909f 0x214e20982f30821 0xe2c299485587ae 0x203e40782e290af) (w 0x101242cc03305a5 0xe3426b485b868a 0x189a42ec3730782 0x14d4157485f8a3e))) (q (q (w 0x13c2c948618a8a 0x21962a180f690c7 0x3da417c82f0789 0x137a433c3f9014a) (w 0xd6c2094869842a 0x13cc2a9486b8272 0x21be2ae855290db 0x21c617a82eb0895)) (q (w 0xf041de8043060d 0x21d62af82ae90e7 0x21de11284d109d9 0x11f243cc565055d) (w 0x7cc25c487b862e 0x1204239846890fb 0xea4169487f8a3a 0xd6442348818756))))))) (q (q (q (q (q (q (w 0x12dc0d3887a908f 0x14407c4883897e 0x11441d38518910b 0x162408185a8910f) (w 0x127c3fa81cc9113 0x10c01d83348feb 0x223627a85529117 0x1362447c6b50c4a)) (q (w 0x29c1cd4891842a 0x225602880fa9127 0xe6a44bc0510d8d 0x2b407b4899815a) (w 0x1164222489b854e 0x227e1d38400913b 0x1002450c1f10579 0x6040bb48a3878e))) (q (q (w 0x229e16b839a914b 0x95a454c3d10801 0xb2a455c16704da 0xa9c30b45798af2) (w 0x22be35f8628915b 0x1faa358c4510d61 0x4dc38547eb854e 0x22ce08884049163)) (q (w 0x1dbc02880ad0459 0x4d409b85910bca 0x22d630e841101fe 0xc7a457c8af0c49) (w 0x41443048b785ae 0x22d645a85ae9173 0x22ee19a801d0661 0xaf245ec3a50fb5)))) (q (q (q (w 0x15540f984bf031e 0x23061a988ba917f 0x22d61cf83a51169 0x230e19888bb05c5) (w 0x5da462c5010aa5 0x94c12a88c7803e 0x232e052839a9193 0x94c12a8155118d)) (q (w 0x233616b8396918f 0x1644467c1110bc9 0x234e15385e491a3 0x1dba46ac341094d) (w 0x9a412948d7850e 0x236e3c5840091b3 0x111246ec33d07fd 0xb7c22648df82d2))) (q (q (w 0x110c366844c91c3 0x238e00d83368d9b 0x1f6413081370b5d 0x15dc16548e58c2e) (w 0x137c11284ee8aef 0x45c157422589ae 0x144a474c26311cf 0x23ae22884f50ac2)) (q (w 0x1792462c8c50c3d 0x14419048ed8226 0x18640fb859091df 0xf12478c1130222) (w 0x4dc3b748f381ce 0x22b645685e491eb 0x185a1f2c3e50a65 0x94c3ec48f7815a))))) (q (q (q (q (w 0xef417f831e91f3 0x104c1c48414863f 0x23f6386853291f7 0x1dba47fc5070aad) (w 0x156c2a949018272 0x241613188789207 0xaca483c8af0c59 0x11fc2a9490984ba)) (q (w 0x24362b0862c9217 0x106a111c0830445 0x5140ba441b8296 0x5ee0a2817a82eb) (w 0x86a20fc14b083d 0x51c0ce421b8292 0x5e60a28178833b 0x20423b2c50b0ec9))) (q (q (w 0x52c20e48118556 0x21060a58840883b 0x2112434c50910d1 0x14244244845871a) (w 0x234e15288d29093 0x114a487c2ab0edd 0x109427244538842 0x1b0e2b586c289cb)) (q (w 0x81a22ac42108a9 0xb041b841438286 0x5060a0815e840f 0x22aa0afc49f0ef1) (w 0x159c42d42c18162 0x1afe2b286be86e3 0x1ce2359c4830d65 0xa9c11b47398bc6)))) (q (q (q (w 0x216e1f8839a8ef3 0x1012455c56b0801 0xfec442491187e6 0xfd61fa80f6910b) (w 0x221a44cc5051131 0xe8c44948878ac6 0x244e28285529127 0x8b23b9c71d0ee5)) (q (w 0x15b40014915871e 0xb2e2ba82ca8007 0xb2a2b6c5850add 0x15f42bd42cb8b0e) (w 0x15d62be85768adf 0x42001c5730005 0x5440084145828a 0x52e0a5801082a3))) (q (q (w 0x420a3c1470021 0x53c00841498292 0x15ce2f18010829f 0x422bbc60b0021) (w 0x183c008457b8c22 0x16162e480108afb 0x422c3c6130021 0x163c00845c98c1a)) (q (w 0x2600481588023 0x562006c00d02b1 0xe1443b400f801e 0x163e24b88c082b3) (w 0x1aca2f1c3f91135 0xfe444c460b8ac2 0x183e27a88868c1b 0x16ba308c5051125)))))) (q (q (q (q (q (w 0x22bc44783a511ea 0x23f431746138ab2 0x1144253847108e6 0x154a359c6270912) (w 0x54c3d148778912 0x20943d1c47d034e 0x223e3598628910f 0x21cc1c58827081d)) (q (w 0xdcc1e984d7077a 0x522413c41b05a6 0x223a449c00d0012 0x1282447c33b06b2) (w 0x15c244cc359068e 0x22c41d456f8ade 0x23c4054571800e 0x22642ab483b8016))) (q (q (w 0x23f647285169183 0x137a48ac0511229 0x245e20d882f04f2 0xe6248cc3030785) (w 0xe7c48dc5e5015a 0x85430b88c1081e 0x14041b7882707aa 0x23aa460c6250c3e)) (q (w 0x18a439d8617116a 0x18941ac83471132 0x30c12a88fc9133 0x103c1cf83b10192) (w 0x136427088990826 0xf54168841b1182 0x209c48b861f0a02 0x22661c7862d0c4a)))) (q (q (q (w 0x22d61cc80a50bc9 0x103c460c1370761 0x186431483590826 0xb4431685650ac2) (w 0x209e44c882707aa 0x22661ac890d0c51 0x16ba47ec3011185 0x3fc09b85e510ce)) (q (w 0xe2c359490d8c16 0xd54314890d100a 0x187c312833b06a6 0x29c3e846b38c5a) (w 0xea41c585af09ba 0x1acc47d840f11ca 0x18b430f84f10836 0xf0446980d710e6))) (q (q (w 0x185c16983d306e6 0x1862359c8270a12 0x159431787d1850e 0x18b435988e58ab2) (w 0x243623b88248d67 0x15642b0862f0c52 0x209c31685551132 0x133444748998d66)) (q (w 0xf54316830b077a 0x16440568914911f 0x3fc1d881350bca 0x23f4209840f0c3a) (w 0x22641ea88ad111e 0x185c30f86b305a2 0x189441385550a12 0x13641c284de8d67))))) (q (q (q (q (w 0x1de60568778904f 0x155a447c7890aa5 0x122c2a94899892a 0x245e07c85e4922b) (w 0x21ca48ec6df0aa5 0x247e16983d30636 0x12dc25f81a708f9 0x248613182ae834f)) (q (w 0x1874491c49b0aad 0x1acc283891f124b 0x249e0d5847a923f 0xdcc48f43e587ca) (w 0x2a4001491f85a6 0xac2001c0fb0156 0x226431440a98d52 0x23be1a088ee8157))) (q (q (w 0xd6c494c12f0825 0xf40ce492b87d6 0x1f4e3e984bc925b 0x23fa497c4f90aa5) (w 0x242fe4931892a 0x219a499c00d001e 0x28407a49358202 0x40c02881731092)) (q (w 0x38c2f285fd0b96 0x22b449bc0d701ce 0x126c30e886b0b22 0xde41e185070aae) (w 0xc8249cc3d5077a 0xd042a7893905fe 0x126c30e85e500a2 0x1254314886b0b22)))) (q (q (q (w 0xf5448786190aae 0x3ea49cc6b30a0e 0x40c028893b815a 0x24dc2f285cb0c2e) (w 0x247c49c86b301c6 0x18741bc861f0b22 0xc2c1a383bd0786 0x24de48f83d506b6)) (q (w 0x103c20982d11181 0x14742a948c187aa 0xf0c01d8064927b 0x187418083351176) (w 0x223c24a893d0916 0x24f6313862f0a3a 0x12f422c81a303f1 0x7e624a8477096e))) (q (q (w 0x204415986d30fb1 0x30c09a893d03f2 0x141c36f83b10192 0x18b449c82d10d66) (w 0xf54207841301fe 0x247c49b88c10c32 0x23060c082529023 0x213a48fc51d111d)) (q (w 0x219a3dbc2150f6e 0x204249bc5e501fe 0x15840554811871e 0x204435985070c5a) (w 0x1ace20c84c48157 0x155a408c26b0b5d 0x11c425e4939892e 0xb8c19b493d8a52)))))))) (q (q (q (q (q (q (q (w 0x129a49fc03f000a 0x2941cc4941890a 0x22d24a2c3a51287 0x22ba45ac5af074a) (w 0x6c0a2494789c6 0x242e48585569293 0x22ba3c9c4f30f25 0x142c2ab48af8a16)) (q (w 0x235c317494b892a 0xca42ab850b128e 0x126c3094947877a 0x184c45785568c27) (w 0xe94456854509c6 0x14ca309c8f50b5e 0x184c31788af924e 0x187c1d28947070a))) (q (q (w 0x16bc480840f06d6 0x18ac20888ad11ea 0x184e39982d30156 0x1b324a3c4e311d5) (w 0x189424d850b05be 0x18ac439841f128e 0x234c30b86290c5a 0x1b34143862e8d9b)) (q (w 0x10c30c80e50bfa 0xe041de83c1121e 0xb4c0558613073e 0xe5a309c62d0e66) (w 0xb5c18f86cd86de 0xcec2d7861f074a 0x1044207861d11ea 0x2ac31584f3100e)))) (q (q (q (w 0x22b44a586250a9e 0xd4c45b861c863f 0x18942a784130676 0xef417f88ad1296) (w 0x3d602880f4916f 0x189c238841908d1 0x3d430e8497104a 0x10342c885e5014a)) (q (w 0x35c45b80ff1202 0xef41e085af05fe 0xc7c1c083a90c3e 0x184c456894b0c4a) (w 0x1ccc16985450a9e 0x3d6055862b0c5a 0x13cc313851f111d 0x184e055862b063f))) (q (q (w 0x17f245bc51f0aa5 0x234e1dd888b1176 0x184e07a86130c59 0x245245ac1371169) (w 0x18ac27986270a3e 0x1ccc403861d0156 0x184e07a862d0c26 0x21cc1a989370825)) (q (w 0xf042d780d7063e 0x184c1c083a90c3e 0x18b439982d301ea 0x149207ac0ab0c56) (w 0xe3c07a431f88e6 0xaf40d181fc81eb 0x184e05280fa83fb 0xf0a399c0d70781))))) (q (q (q (q (w 0xbfc1de490181ae 0x35c2f1490f86de 0x15c60488570922b 0x18a249bc4851239) (w 0x5fc22948dd91ba 0x114e1c4885682ff 0xa6c2e548578ff2 0x9bc499494d8c32)) (q (w 0xbd425c494f84e2 0x7dc25f4951897a 0x146410f84e492a7 0x13a426c421f8a26) (w 0x144c0bf851689cb 0x189a0bfc2cb0b02 0x24ca48ec91d0916 0x17f24aac29503e2))) (q (q (w 0x142c12a495781ba 0x132410282330c2e 0x81a119c25b0142 0x81e26384c500fe) (w 0x1eba119c2330731 0x5cc12c495989c6 0x247442f862a92b7 0x1134177844492bb)) (q (w 0x258619e840492bf 0x5ac43c825b11f1 0xa1c13c89330c32 0x41c29984e9051e) (w 0xc3c2fe85cb0bca 0x21cc07380e301ca 0x141c18d83c1077a 0x23e6313851d0c5e)))) (q (q (q (w 0x258e13f828f0339 0x24744ae88f90c59 0x14cc268896291f3 0x259618383bb061e) (w 0x2b430b821512b5 0x179408388650142 0xf0c06b80e30b96 0x18bc28385fd12ca)) (q (w 0x256e1bc86270a3a 0x213c48dc91b0c2d 0x256c07383c3008a 0xdbc3c5861f0a7e) (w 0x257447c891d0636 0xf1c44c88dc91f3 0x25743c5850711f2 0x237620d88689133))) (q (q (w 0x41c46e889b0c2d 0x35c07185cb0bca 0x187c4ae88990782 0x13bc37488c69137) (w 0x23e628e8626918f 0x17924adc91d0c5e 0xf8c2e58401020e 0x1e2c44d83c712b6)) (q (w 0x226431282d70d9a 0x1e2c30f891d0a7e 0x2266110821a8d9b 0x23c1bd489b84fe) (w 0x211c209491d8786 0xeac4a185ae92cb 0xbe40d34943873e 0x20ee048883a92cf)))))) (q (q (q (q (q (w 0x2a430c496986f6 0x34c04080d48153 0xd7c1ac80f48103 0x115c0d3435f881e) (w 0x3ea4b5c2cd092a 0xc1c1e1496d8142 0xdec005808f12df 0x854129497190e6)) (q (w 0x96c28c49738a12 0x2ac42a895a92eb 0x2156366862112ba 0x21cc1b789430bc9) (w 0xc6c1af861f0dbe 0x18844ae80ab059a 0x24dc314435f8d9a 0x22d4054493786be))) (q (q (w 0x103c1b0887306de 0x2ac166862d0636 0x3fc366862112ba 0x14fc1af862910aa) (w 0x250a054c61f126e 0x187c166887306de 0x14fc05485e50156 0x18844ae831b126e)) (q (w 0x18844ad83d70d9a 0xf4420140a98d9a 0xf841ee82d286bf 0x1b360fb82bc87c3) (w 0x14ca42ac33d0805 0x35c07c48b588ee 0x1cce39985e2926f 0xc44356494386de)))) (q (q (q (w 0x24741de46ad8712 0x256e06e83c0923b 0x3d24aec21304b1 0x25aa4bbc2cf05a2) (w 0x11cc4a0497985e6 0x25ee18882d29283 0x103a4bec2151191 0x4342f2497f87ae)) (q (w 0xcc417688c29303 0x245e02689169307 0x17f24c2c3011239 0x18624c3c05d00b2) (w 0x2a4492498991da 0x262e1688984924b 0x189c4c6c51f10ed 0x26464928625131f))) (q (q (w 0xe07c80d90005 0xcd206cc3e10785 0x23c4694993807a 0x2656279888e91a7) (w 0x189239ac4e30e69 0x13cc4c8499790ee 0x24ca4c8c62b0c5a 0x7ac4aa4999852a)) (q (w 0xa644cc4955857a 0x255609989549333 0x25524cdc25b0fb2 0x1cd4317494f929e) (w 0x22fc4cc49558c56 0x3fc19d88bf9312 0x26544aa840107fe 0x1e2c4c8862d0c56))))) (q (q (q (q (w 0x217e315885f0c42 0x189a186c30d1045 0x18bc36f8823923e 0x100447687d0923f) (w 0x18843c58621123e 0x23b618784b68fa3 0x21da3efc3490fbd 0xb4a48fc6270a3a)) (q (w 0xb441d6495588a6 0x24e430e4989859a 0x1e8a3e8c7d10152 0x23b40d347a3861e) (w 0x1e8e3d1882491db 0x9fa412c45910f9 0x247c317487d8432 0x1f44283862509e2))) (q (q (w 0x266c2d7499190be 0x164428c861704c2 0x1e2c28484f1068a 0x141c312862908a2) (w 0xffe3c583ff0c5a 0x265626e82790781 0x25324ccc4e706e6 0x22fa4a6c125023a)) (q (w 0x3fc4a6859106ae 0x1f444c883ff11b6 0x1884054861d10be 0x144c173885a87ff) (w 0x128c30d862302fe 0x187c27e888e82ff 0x18ac30dc51b05cf 0x138c28946238c5e)))) (q (q (q (w 0x3c44ab83c08fa3 0x110c11982df06de 0x13f42898517089e 0x146c1e885cb078e) (w 0x138c054861d092e 0x5fa119c62107fe 0x138c119850b11ee 0xf341e484270c5a)) (q (w 0x187c27e862107fe 0x18ac311862f083e 0x13f4313851b132e 0x1e2c315862f0c3e) (w 0x23820bfc5e50c42 0xde44ad423382e6 0x115c471844a8793 0x17f416982df069e))) (q (q (w 0xf04182830106e6 0xf36283849b0786 0x35c24d8917066d 0xf3407085fd05be) (w 0x5fc1e486df1046 0x188431783d10b96 0x2a430e83ff078e 0x247a1e6c6210daa)) (q (w 0x187c1e686250a02 0xf36310878b0c5e 0x188e16884770ff1 0x142c30b85e30bc9) (w 0xf0406b861f124a 0x1b7e1ff83c706de 0x246a411c18102e9 0x187c27e89250a16))))))) (q (q (q (q (q (q (w 0x18843c586df0c56 0x189427d898e8dbf 0x87a36fc62b0dbe 0x241a10fc5750b06) (w 0x234c1de457589c2 0x248a2c1c3010e1e 0x141c492485f8a0e 0xdc42c848bf8dbe)) (q (w 0xc140ce827e91b7 0x265426988d30786 0x6ac054861d0aae 0xf1c31086d50a66) (w 0xf3436f841b07fe 0xa1c3ec46d5917e 0x14042ab85090a2e 0x138445f86250c3e))) (q (q (w 0xf3436f86d50c5a 0x1f6613c870e8dab 0x14cc26c81ab08f6 0x15d62ba80a90c3a) (w 0x1b5420d8555092e 0xf3436f88bf0f16 0xf1c31080a90c3a 0x23fc0bf43cd87fe)) (q (w 0x1b7e4c388d08dab 0x18bc313851d1189 0x1b5636a86b50c4a 0x179245fc5010c3d) (w 0x17f400b807b11e2 0xd5c19a8337060a 0x233c2c880ff0daa 0xf1c0bf83c90dbe)))) (q (q (q (w 0xf442e580a90c3a 0x18841e683ff0c5e 0x154c45f8624802f 0x5c0bfc47f0936) (w 0x187431786270a3a 0xa644a740178152 0x17f6278855687ff 0x179408983ff0c31)) (q (w 0x15d620d857487ff 0x5c4c083ff0b5d 0x18844688621079a 0x184c2f24017879a) (w 0xffe1ec8412879b 0x18ba30cc6db0aa5 0x259c07a461b8c36 0x261236ac9770e2a))) (q (q (w 0x186c36a86df87aa 0x2a430e801712ee 0x25ac4cb46d58986 0x187c27e88bf8c4e) (w 0x103c1ea80f50c36 0x5c4bb87150daa 0x18bc28d80a90c3a 0xf3607f83cc8c37)) (q (w 0x17f445f85fd111d 0x1c5430d862b0156 0x5c054861d12ee 0x24722fec62f11f2) (w 0x14740bf461b87aa 0x2a430e85fd0c4e 0x147c173417f8c5e 0x187a173c6270c56))))) (q (q (q (q (w 0x13444085af079a 0x160c07a82ed066e 0x104c20782e7092e 0x25dc38a817f07ae) (w 0xb9e00b80a90c3a 0x1cec30b80a70459 0x16bc30f841301fe 0xbb419b804d0756)) (q (w 0xf5c20782e70156 0x5c4bb871502fe 0x15d2055c0a90c3a 0x2ac2aa849b092e) (w 0xf5c207839f05ce 0x5c4bb871502fe 0x21ca00bc0a90c3a 0x239431640a98702))) (q (q (w 0xf5c4034017802e 0x5fe45485ca8157 0x5fc07f812d11b5 0x5fe07f80170a7a) (w 0x8b62a2853d0a4d 0x185a173c53d0e69 0xf36153810d1022 0x15d61e882850b95)) (q (w 0x160e2c883450805 0x24cc2e581f1020e 0x14f42f28281050a 0x5c2ba82bd0346) (w 0x14f420045918c52 0x18842c880ff002e 0x4cc2c145fd8c5e 0x17f431683a70b5e)))) (q (q (q (w 0x3fc31480170a7a 0x160e31786210b22 0x16bc31683a702fd 0x160c1e885cb0252) (w 0x188431786290b22 0x14f41e6840082ff 0xf362ba85e5002e 0xe9c2d7826b1159)) (q (w 0x5fc00b83cd0c5a 0x5120bfc62f0c42 0x106a1e6c01f0116 0xf0a2bac1cb02e2) (w 0x122c31a45839146 0x98c32245918c7e 0x17f61d386448bcb 0x2236ac4811039))) (q (q (w 0x14743e24811841e 0x20763e781c88f8b 0xb4a447c1d30561 0x9fa45fc3eb07ce) (w 0x3439248c58442 0x122c31f48cf801e 0x110c498841e91a3 0x107c0de844691a7)) (q (w 0x18f446985070da2 0x1e1c24684890c2e 0xbe4167847f0c7e 0x2346468863505da) (w 0x6f600d81bd1045 0x18fc24088d10c81 0xe0449b83c09047 0x18e408883ad0712)))))) (q (q (q (q (q (w 0x179c026854d0a9e 0xcdc02f88230b26 0x18d4246861708fe 0x1d82468c63f0916) (w 0x208c40d476191f6 0x1fb240dc48b0c6a 0x102440d88d38702 0x18c39288230ec2)) (q (w 0xcc401f848d0c2e 0x122c31a847f066e 0x233a204c8d10c7e 0x220409d47618012) (w 0xe2c1c084d69037 0x233e02d81ca89af 0x32a468c1e90391 0x12d40e548db827e))) (q (q (w 0x164c45985e691c3 0x18e41cf854d06ae 0x18d419d853906a6 0x18fc24086410916) (w 0x10e447044098812 0x238603083389167 0xd24169838101e1 0x18419a86ad1046)) (q (w 0x120431f434988fe 0xc141a488e38c82 0x185c246863e8693 0x232c2d843498692) (w 0x151c1cf88810c6e 0x232e20482d50a9a 0x179a30dc61b05a5 0xde41de48cb9196)))) (q (q (q (w 0xb4418083d50c36 0xb7c39288231196 0x102431f84890c7a 0xe2440f461b8692) (w 0xc0446982d2903f 0x18f416f87251046 0xd24204863f0912 0xf0c04783bc9197)) (q (w 0xb7c39288cb11a7 0x102431f84890c7a 0xe241d643498692 0xd26411861b0692) (w 0x1642204c1e90395 0xe041e043498692 0xc1c1e245918712 0x208e045861b905e))) (q (q (w 0x232e20d84dd0a19 0x2442472c8530761 0xb3c1d948f1867e 0x7a43c343af875e) (w 0xd5420943b38aaa 0x23e608985e691ef 0x241e0f882710579 0x179a488c1070bcd)) (q (w 0x24ac4404917821a 0x247e02f81ca9237 0x249614b82930ec1 0x71249bc18702f1) (w 0xa043b0494d82ca 0x68c25e494f8506 0x3cc0d4804892af 0x9bc13887608093))))) (q (q (q (q (w 0x256e16c82d28353 0xe1427649818e1e 0x1fec42b4985899a 0x261e08e85c68ff7) (w 0x1e8a4c7c72b0781 0xd3c198499192ce 0x265e22885f8932b 0x266e0a981dd0ef9)) (q (w 0xa724cec0e70785 0x26860d1899f8442 0x25ea4d1c0890291 0x25ee1e283c30706) (w 0x66c44d49a585d6 0x26a60b78256934f 0x26ae0a381450399 0x110c226818702e9))) (q (q (w 0x26b617f846e82eb 0x112a3cac49b0f29 0x269419a444b85f2 0x113c25449a58672) (w 0x26be0e989088953 0x9fa4d8c15d085d 0x7422649b3828e 0x74c0d949b58036)) (q (w 0xdec1c183c2936f 0xf1c1e149b991e6 0x11b617f846c9377 0x13624dec38306f5) (w 0x57433e49bf8836 0x270e13185b69383 0x1ffe24b82db0ffd 0x27161698373131d)))) (q (q (q (w 0xd3c0d382ef066d 0xf9c38a434f892e 0x27262088415138f 0x112a3e4c0a70f91) (w 0x1aca225c49b05b2 0xb8a359c5430a92 0xbb417149cb85de 0x154429d86c0939b)) (q (w 0x274620c84c6939f 0x1b124e9c5430a92 0x1b1624285690682 0x275602980550b19) (w 0x27542f5804f0b2d 0x275e1a084ac93ab 0x276615482a50bcd 0x18e24edc05501f5))) (q (q (w 0x159c4b049c19382 0x2b4282839893bb 0x17a4088859493bf 0x22a42e849e18c9e) (w 0x1542f449e38cda 0x242bd49e58c96 0x76400449e7801a 0x76444949e983be)) (q (w 0x242b949eb83be 0xa9c4f6c00f001a 0x9bc13589ef8ec2 0x12740bc49f184e2) (w 0x7124f9c1c90386 0x340048147028a 0x27c614189f093eb 0x7240e2803b1291))))))))) (q (q (q (q (q (q (q (q (w 0x22b64ec88ac93ef 0x1cfa4ecc00f13e9 0xad236cc6d90546 0xd0436a42b58236) (w 0x27d60d189ec8e7f 0x14f414682b50b8d 0x9fa15ac1d713da 0x15c2b989f981ca)) (q (w 0x5b40e482b50b1a 0xad64f68197038a 0xad42fa81ab0ef9 0x27d40e2816f047a) (w 0xad64f6819704b6 0x8542fb87bb0a29 0x27d62fc854b0a7a 0x27ee2a5853d0a29))) (q (q (w 0x13843dd84d90bed 0x17e422889f513f6 0x17c42fa828f13eb 0x155424e84991082) (w 0x96c2f489ed056a 0x1b6413682670ede 0x3c30142b593e2 0x65c0cd800913f7)) (q (w 0x152c29e882093fb 0x2400689fa93ff 0xad4151828f13f7 0x27c436c826704da) (w 0x1cfe29e873e9403 0x19544cdc4991335 0x194432c84e313fe 0x209c3744a038546)))) (q (q (q (w 0x280c32b86e989b2 0xa8c32d825b0836 0x281607289f69407 0x5bc11e82451405) (w 0x138c44886569407 0x194432a89ff09c2 0x155424e84991082 0x68c0d58a03038a)) (q (w 0x27f44fd8a010cb6 0x9b415a82a30cb2 0x96c3b786d904ce 0x12640e242b593e2) (w 0xb9e1e882e693e3 0x1932500c4990f41 0xcfc2014a038742 0x194416b864c940f))) (q (q (w 0x6240c181c49413 0x283627189fe9417 0x70a507c4791335 0x199a508c1890306) (w 0xc8a509c33f068a 0x195250ac5510a9e 0x210426c4a178dd6 0x286e42384be9433)) (q (w 0x155a50ec3410645 0xcfc1af4a1f893a 0x28860e0855686bf 0x145a511c3d1113d) (w 0x106a512c54b0a7a 0xa9430f4a27892a 0xb5c31a4a298c6e 0x1ec18a804a9457))))) (q (q (q (q (w 0x180415e4a2d80e6 0x28be2d882b50c03 0x28c615a82bd0db1 0x77c0ec828113d9) (w 0x1b6445685ab1462 0x28c41538a2e9463 0x28be45681af0db2 0x7640ef8281001d)) (q (w 0x1c9415385729463 0x28d628388ca9467 0x28de2f782a70c71 0x28e632082a70be9) (w 0x28ee2a8853d113d 0x232c049839109dd 0x28f600385070172 0x190c27187990c6d))) (q (q (w 0x2f42a5853d147a 0x1e6615386450c8e 0x1e641b789450c6d 0x1554505827b04ee) (w 0xa1c45685510a96 0x191415e825b145e 0xa0c14089ef054e 0xf1c3f647998db2)) (q (w 0x1c37386e8947b 0x28343214a3f8016 0x210451c863d147e 0x1e642ab8499093a) (w 0x191c32282bd04b6 0x1b6414388ad054e 0x28e44ff85f08f33 0x28e2506c499093a)))) (q (q (q (w 0x28342f987a1063e 0x151429e85f70f76 0x179c2fc82610bf6 0x14f42924a0d831e) (w 0x136a520c4730a8a 0x17b2521c50706f2 0x17c422888139026 0x28e452084e11486)) (q (w 0x152c29e85f30f42 0x179c2fc82610bf6 0x1e6450686e7031e 0xa0c143828113de) (w 0x1c4568a2f0db2 0x210451f4a438016 0x22b45068a430aaa 0xa044f78287145e))) (q (q (w 0xaf43cc86d90506 0xa044f747998db2 0x1e6451fc1d903be 0x1b623ccc8ad0db2) (w 0x14f45114a438502 0xf1c3794a238aa2 0x9ec31f8a458f8a 0x280451c853d1416)) (q (w 0x1b64141894f031e 0x2912523c8ad0a42 0x138c3218a1904f2 0x18f431f89ff09c2) (w 0x14f45238555093a 0x280451c864504b6 0x1b64141894f031e 0x288c31c88ad0a42)))))) (q (q (q (q (q (w 0xa142e681010c8a 0x180415386d9145e 0xa9c36c88ad035e 0x291e14386468c03) (w 0x180615386d90c02 0x18040ec81df13dd 0x180636c88ad1486 0x28fe36c8a3f1159)) (q (w 0x233a216c4510859 0x51c4f688cf82c6 0x512521c1970336 0x7240e2805b00ae) (w 0x1f142f94a439486 0x29142f94a4987a2 0x29162fd853d04f6 0x17ac228847311a9))) (q (q (w 0x127424f85f10be6 0x29242f78a45038a 0x60c2fd854f0a7a 0x15c2b948d58bf2) (w 0x9dc5088a4580b6 0x290c2aa88410dd2 0x280451c88d50b1a 0x27b42e3818f141a)) (q (w 0xa0c14282870502 0x1e643008a3f057a 0x1e664568a2f0db2 0x7840b1805b0385) (w 0xd6c1b082d291ab 0x6400f81ca86b7 0x78c0ee89ec941b 0x292624384ac945f)))) (q (q (q (w 0x292e02c805d0ae5 0x802526c4f50bf1 0x25aa527c49103a6 0x200a528c2cf108e) (w 0x29342f84803892a 0x130424a8460949b 0x211c2074a53897a 0x295e2b582ae94ab)) (q (w 0x155a52cc775098d 0x21dc2f94a5b8932 0x297626e85f690ef 0xf0252fc36305a5) (w 0x13ec2154a6181c6 0x25062ad89408857 0xcd2531c3c70a4d 0x12fa532c35500be))) (q (q (w 0x158c3524a67892e 0x18823abc7570d0e 0xad4067478b8f16 0x18b41d2861e819f) (w 0xe942d845af8b5e 0xbd42314a698c8a 0xe841d285b894d7 0x170c1d1868494db)) (q (w 0xe9c2db43a394da 0x29b61d186790cde 0x70a3b3c49d0ecd 0x137a537c16103be) (w 0xf40e24a718836 0x22043814a738396 0x7b44f64a75859a 0x61c0e54a7783e6))))) (q (q (q (q (w 0xb341a74a79831a 0x29ee15385f2869f 0x216a53ec1bf04fd 0x152c2184a7f85ae) (w 0xa7c3264a818a9e 0x127447f4a838c6e 0x2a1e1e383c0950b 0x15b416580010281)) (q (w 0x5f422a857f0b02 0x4942f740018842 0x18d20a0c6e50b1a 0x1bca2b6c641067a) (w 0x15431a457f87b2 0x6a613581a88dcb 0x241a4f0c14113c1 0x125441249078266))) (q (q (w 0x299624f8a64904b 0x1b523aec4950eb9 0x3c44946d58ab6 0x1cd62ac87349127) (w 0x277a3e2c55b0f89 0x12744a649df87f2 0x28662aa8a18929b 0x5fa4bec50912f9)) (q (w 0x1264459417f8e82 0x24ee1fc893a9167 0x275a42ac56710a9 0x158452749d7890a) (w 0x21962a28864949f 0x1e4a308c3f10c21 0x147c4ac47938ab2 0x26be14f89ae92b3)))) (q (q (q (w 0x22f24dbc2a1136d 0x156443648bd8a0a 0x23f616688fc9513 0x2512477c3fb11dd) (w 0x157c293494587f2 0x2a2e2b189208abf 0x1f722bac8410ae9 0xf6c4cc4a8d8aba)) (q (w 0x266615081b287b7 0x184a484c29f1211 0xfdc1cb461387f2 0x2a462b18404951f) (w 0x1f4a549c2a10dad 0x1403547d38aca 0x1c05c406980d2 0xa9c49d406b816e))) (q (q (w 0x2e61f98854816f 0x277242ac56112b1 0x2c4d343f387e6 0x269e2b489ae92b3) (w 0x23ba4d7c51b1511 0x13dc4a248ef890a 0x2a260918a8a93bb 0x2a4a4c6c4fb1319)) (q (w 0x13f445b4a8b8ad2 0x6860d0847a9527 0x2a56143828109dd 0x2a5e34381070bc1) (w 0x13be41384ef09b1 0x1ac254cc25b10e9 0x10ec49b46b18906 0x14f4454443b8046))))))) (q (q (q (q (q (q (w 0x9944ec4a9b8aa2 0x9944994a9d84d2 0xb5c5474a9f84d2 0x19b416b8690951f) (w 0x67c388899a9543 0x1df2388c4990356 0x266e24c816f02c2 0x1f762a2853d0fb9)) (q (w 0x942551c0450f81 0x4642e7497592ea 0x11144af8462954b 0x15442a588a6888b) (w 0x29fe2a58a7e914f 0xd042f781390b19 0x6405a4aa7867a 0x2a362718a8c9553))) (q (q (w 0x24664e2872b1231 0x1cd2555c43f09b1 0x1c4c2ab4aad878e 0x166c1a08660955f) (w 0x18c03085729563 0x127c03187c69567 0x26a628589a8956b 0x2ade34684510d41)) (q (w 0x15da55cc00f1355 0x7644f4800d001e 0x3c2c341d983be 0x269255dc009001a) (w 0x13541e24abd860a 0x138c33d4abf883e 0x9dc1284ac18cee 0xa044ec816113e2)))) (q (q (q (w 0x12640f382b90506 0x230e3d188c29587 0x126409c806706a6 0x14f449e4ac5800e) (w 0x17ec1e884990a8a 0xa142e381e7050e 0x24c1c080d0927b 0x4f449e87df0132)) (q (w 0x9dc13d828500be 0x11645628a370322 0xa0c4ec8a0108b6 0x72c53989f10502) (w 0x2b0c0f382870932 0x4cc51185aa8133 0x2b1451b809900ce 0x17ec56180ff000e))) (q (q (w 0x29cc0e582850b8e 0x28042fc845908b6 0xa0414189d9050e 0xd7a04cc49903ce) (w 0x204a0c8c5510a7a 0x28dc09b85ab04c2 0x2acc2c685eb0322 0x113c2fc80991486)) (q (w 0x152c29e81cb1402 0x17ec56185e701fe 0xa0c14285c7050e 0x26624c81e70502) (w 0x264409c1870f41 0xa0c143828113b2 0x289204cc49903ce 0xae404c493d874e))))) (q (q (q (q (w 0xaf41418a9c8133 0x288e24c81e70f32 0x1ac04c4a258572 0xd7c2f54ac39446) (w 0x4dc0af858d146e 0x14f40598a331486 0xa1c2fd80ff0aa2 0x283414285c70502)) (q (w 0x79c24c8a230132 0x13843dd8a5c8167 0x1e8422c841b0fba 0x22c5618137146e) (w 0x26424c80b30112 0x27b414385fb1446 0x171c0f382830502 0x1eec3ee40b3850a))) (q (q (w 0x14241afc5ef0bee 0x116422d8253158a 0x29cc50082770ae6 0x2cc3c0816113e2) (w 0x17ec4f685c7141a 0xa0c1438281050a 0x79c5118099144a 0x17c30d40998932)) (q (w 0x116422d8ac5027a 0xa1400787811402 0x79c14182870502 0x21c057800b0932) (w 0x116456240b38116 0xa1c4a7845b14f2 0x12fc511c00b0932 0x264153849903ce)))) (q (q (q (w 0x289420587ec944b 0x2a6a512c0b30116 0x18e414386470e5a 0x191c2fe8a9a94bb) (w 0x289452e45fd850e 0x3fc04c82a70b9a 0x2a72059c2850166 0x79c15e86010e22)) (q (w 0x79c38846018932 0x584539814c8e23 0x2834388828113b2 0x180405981e70932) (w 0x283405980bb0132 0x264300849903ce 0x57c50386348167 0x1372388c5510a7a))) (q (q (w 0x1f7c321841b06ee 0x27c4033873504ee 0x20940c38a790c8a 0x138423884b9097a) (w 0x151429e85270a52 0xf443888a330932 0xa1c32381290b9a 0x164c09b8639129e)) (q (w 0xa9c30080ff0266 0x18d21bbc1e70132 0x58c0e580630322 0x17344a7864706ee) (w 0x4a414385930c72 0x12640f38133026e 0x264153860101fe 0x151429e87e08253)))))) (q (q (q (q (q (w 0x25ea0c8c2a70c8e 0x64425e8359060e 0xc1c18587a28323 0x11640c883c70786) (w 0x9ec0c9813d08b6 0x180415c8287050a 0x79c24c89f10252 0x18c009805b0132)) (q (w 0x12640f381630396 0x264153894f000a 0xd5c1a9813c8323 0xc6618c804a86ef) (w 0x12fc2fe8a23146d 0x79c14285cd06ee 0x16c430080ff0932 0x28cc04c82a70252))) (q (q (w 0x253a294c1910336 0x126409c806714f2 0x26415381910c02 0x6442fe86388323) (w 0x4a42d8860101fe 0x4a604c82a70b9a 0x79c09482870f41 0x14a40cd81970932)) (q (w 0xa0c4094129850a 0x2641538287129e 0x79c24c812913e2 0x4a601d80668133) (w 0x646141828113b1 0x12640f389f102c2 0x58412845298132 0x2a7413b81910bfb)))) (q (q (q (w 0x12640f38529032e 0x24ca059c0990166 0x942294ca770552 0x1806003808702ee) (w 0x2cc0f681f30a51 0xd7c2e345298502 0xb9c317435f8bf6 0x27b2173c5cb0c42)) (q (w 0x9a454f85cb8552 0x2cc45682bd0506 0x1ba2310c5290502 0x172c4994711842a) (w 0x13bc0b4841a8b97 0x85428489730fc3 0xd4c1ac88729027 0xdbc1298555097a))) (q (q (w 0x151426384c5040a 0xf1c1e885ef0a96 0x1dd4292852708e2 0x171c2fb85f10f76) (w 0x22b42a2853d0bf6 0x2cc2948285050e 0x15143d88252904b 0x1e2a3d8c62b0a96)) (q (w 0x113c28985af11ea 0x10643d885550f42 0x18bc315862509c6 0x2094154862d0c4e) (w 0xa1c456854b0a7a 0x2cc31085290506 0x142c24a889c8f17 0x107c05988ad0f16))))) (q (q (q (q (w 0x10c416b861e8f17 0x187420c854f0a96 0x125c313862b0c4a 0xb5c2f6461d8f42) (w 0x17c42f587750862 0x1e8424b861d0552 0x1e2c0ad818702d2 0xa1c456854f0a96)) (q (w 0x10c605985290506 0x14a62f882a90c49 0x18762fd82a90c5d 0xe842d588f50bdd) (w 0x204c218478b874a 0x2cc1438281115a 0xa0405982830b96 0x2a7a059c6210572))) (q (q (w 0x10b429444318506 0x13bc0ad8169082e 0x152c10a850912e6 0x105e31688ad0a9e) (w 0x189a216c3a5114d 0x2cc30e86291482 0x172e1a086d48a53 0x18864be818112e5)) (q (w 0x7ac3d8c2811265 0x10c415e482583e2 0x209609c88250863 0x227631684e30c55) (w 0xadc0fe818112e6 0x105c31441fd8862 0xa0c1408933113a 0xae4059861d0a52)))) (q (q (q (w 0x1874294882503fa 0x6420fec0b3115a 0x14243888841056e 0x138c4f3441784d2) (w 0x3400785870e0a 0x99414184318012 0x105e0fe841704d2 0x161c2bb89ff0af9)) (q (w 0x14a6004800d001e 0x9a4132825b0166 0x52a30ec283082e 0x2096004800d001e) (w 0x1874285816f0889 0xa0c41281fd0166 0x14a230ec26504d2 0x105c141861d093a))) (q (q (w 0x2cc12d826504d2 0x824449441783fa 0x187600781448a53 0x94c00f8281001a) (w 0xa0c2aa852904aa 0x1a943e28696913b 0x1064265494f8d3a 0x151411686a30997)) (q (w 0x132434a49ff8a96 0x1a42264c54b0a8a 0x8b6264822d13fe 0x132634f84e30d35) (w 0x138c4ffc7c50d29 0x1a442658698940f 0x8b42648a070d46 0xf1c4a7854b0a8a)))))))) (q (q (q (q (q (q (q (w 0xfc1e2836f0786 0x814537801900ce 0x95c09c827904ee 0x58415e897304a6) (w 0x127424f889d03be 0x105c0fe80b30aaa 0x8b653d863e83fb 0x13262a5854513a1)) (q (w 0x132e2e382a70b99 0x227632184e30c89 0x14844a7c7bb0bed 0x2744153889c93a3) (w 0x18d415385ea913b 0xd04153859293a3 0x2cc51c8799154e 0x11cc1164a078db2))) (q (q (w 0x289620689829447 0x29762f882a70c79 0x1b640598a231471 0x281c09c8a369447) (w 0x2cc51c8799067a 0x28f43e24a078db2 0x28e4072827f0122 0x18c519822d0166)) (q (w 0x1b640af849f0392 0x1b620afca3f115a 0x265c4a04a33850a 0xaec4f7894d14ba) (w 0x1e6445682830502 0x8b436c80b31472 0x25060af89d1140e 0xa9c2c980511429)))) (q (q (q (w 0x2a1444e8524932f 0x18dc4cb82d70c7a 0x288c45685450a7a 0x1b643cc8139140e) (w 0x2504153815f13a2 0x28dc1e880b8913b 0x274451984cb113a 0x28e43cc80ff02be)) (q (w 0x9ec0afc6d90166 0xf1c23683c28997 0x654511854f0a8a 0x1f14265815f045a) (w 0x1b6411680b31472 0xa040f889ec82bf 0x9fa116c2bd0506 0x8b42c6446d81ce))) (q (q (w 0x136a08ec0ff023a 0x4742f4422d8a12 0x59c128411d823e 0x2276284894e8997) (w 0x14a24a0ca410be5 0x1264468494f851a 0x253e4a7827e91a3 0x8544b9801f04a9)) (q (w 0x274614189ec932f 0x275c2c649ef8502 0x281e01d857293af 0x96413f8019010e) (w 0x15143ba846a942b 0x17ec2f984730a9e 0x145c14587ba9447 0x17e412d854b0a7a))))) (q (q (q (q (w 0x17e41d285090bee 0x27b42f682b50b56 0x28ce36c876f032e 0x11c425c86eb0be9) (w 0x152c2a2853d08d6 0x1dd42f985550a9e 0x96c0c781890be2 0x17b41d285090a16)) (q (w 0x1bae2fc82b50b56 0x28cc132819f13d9 0x1e62375c1950dd6 0x1dba3ccc6d90572) (w 0x9d2519c2691416 0x89c51989ed0506 0xad42aa87990dd6 0x17b2519c5570dd7))) (q (q (w 0x274251bc5ab074a 0x106423549d184ca 0x285650a81c288d7 0x12742fa89f50be1) (w 0x1bac12d84991082 0x28cc29089d10ede 0x89c14789ec93a3 0x17b24e8c9d10bf6)) (q (w 0xb5c358442d885a 0x8543ba85ed13eb 0x6240c186eb142a 0x12742f8849f0bd6) (w 0x28cc24c85f50bf2 0x28564e882690ede 0x9dc12c80a10859 0x127c2f885eb142a)))) (q (q (q (w 0x1dbc2fc8a33093a 0x16ac4e8818304d2 0x10b63cc86eb056a 0x1b640af82870bf5) (w 0x1e6652c85f08dd7 0x274600d801904ad 0x73250ac2db0665 0x28bc4f84a3382da)) (q (w 0x28fe07385729473 0x9fa39fc73f0be5 0x84c4fc4a59810e 0x27bc3b74a5d8dd6) (w 0x39c2b9816d02ce 0x29be52e827f0dd6 0x78455980190251 0xa3c4fb81cd13da))) (q (q (w 0x4a652e88d70516 0x17d2503c019140d 0x7343b780b31282 0x4a42fd889d140e) (w 0x10b42aa8a6f04a2 0x4a613f8a5d0dd6 0x28fa4a0c7350bf5 0x4a41298255003e)) (q (w 0x9fc52e842d0dd6 0x70c02b858c8253 0x275a503c1cf03ae 0x275a51fc53d00ae) (w 0x14f451f81c303c2 0x297400287390bd6 0x17a43758161140e 0x17e42f88451050e)))))) (q (q (q (q (q (w 0x17ac3ba89f48e73 0x15cc4e887f50bda 0x29742fc85f10e72 0x287239cc6eb085a) (w 0x17ac3b2858d05aa 0x134559818d03c2 0x153c39c8767129a 0x1ce63758a5d0aa2)) (q (w 0x78422889d70bd5 0x7142f88ab3039e 0x1ce42aa850b039a 0x14a40b08a390bea) (w 0x29742fc853d051e 0x4a43758209042a 0x7140fe835e8e73 0x85452e829d13d6))) (q (q (w 0x7f60d786eb0412 0x281c02b873f0b19 0xd7e52e8ab30bd6 0x23542c681d70e7d) (w 0xa142f4835f0ae6 0x1ce42fd815303fa 0x4a41048a390bea 0x297455985eb0dd6)) (q (w 0x15544e8857283fb 0x68c2f481c506be 0x10b40fe85290506 0x17d439c85fb14ba) (w 0x1bac09482091472 0x17c426485f283fb 0x1eec10281fd0ece 0x4a410a85f70e72)))) (q (q (q (w 0x5bc3cc41fd8dd6 0x151439c87bb03fa 0x8542fb82050a96 0x17ca0fec6eb0252) (w 0x17ec3dd85f5063e 0x7f43b788d70166 0x14f409482150bee 0x17d2094c6eb0a8a)) (q (w 0x7f627180b31482 0x16321afc4e31481 0x7f42fc473983aa 0x17cc40985fb0bee) (w 0x1dbc14089ed11ae 0x94c094819f0382 0x1cfe21686eb0aaa 0x1cfa3b2c2ff0789))) (q (q (w 0x17aa39fc12904ee 0x11bc16b82ff0672 0x153c2a585450736 0x1cfc09481950aa2) (w 0x17e42d58775074a 0x6401080b10be2 0x9442f6850b0142 0x1bac216816d04a6)) (q (w 0x4a413b876f0be6 0x17d43d2899a8f33 0x6dc4f6828b1446 0x65c39f819502c2) (w 0x1e9637584270252 0x153c2a2876508dd 0x9440458129032a 0x17cc375842d0f4a))))) (q (q (q (q (w 0x1e642b9827b04ee 0x4a43b787750336 0x1d961d2879288df 0x17c4285816f04a5) (w 0x1bac216827708de 0x29c2237c1290ede 0x25cc12a816f079a 0x66c23782150a12)) (q (w 0x4a4375842d0ede 0x1cfc39d86ea88df 0xaf43c588ea8e7f 0x6040b485f10bda) (w 0xa043dd89ed02c2 0x10b42fc819f050e 0x2cc2fa81290dd6 0x1e2e39f85f708de))) (q (q (w 0x2bc3c9ca3711d5 0x17c423780b30bea 0x1bac3dd85f90a16 0x15cc05887928f33) (w 0x17d414387bb0f32 0x94439f85f70166 0x17e428585f108de 0x1bac216878b04a6)) (q (w 0x1cfc13b81288e7f 0x95c0b485288e7f 0x17da3c5c50b04aa 0x27b42fd881303fa) (w 0x1bac2168281050e 0x1cfc2f9819908de 0x20a2094c5f90252 0x15642fc419983e6)))) (q (q (q (w 0x251c2fa41fd8bf6 0x11be0ef894c885b 0x46408e82710b55 0xa044f682850b8e) (w 0x12242f9411d8506 0xb5c2f5473f8be2 0x17b41d084008f27 0xf443a085f90aba)) (q (w 0xa142e382870bf6 0x20208ec5ef023a 0x4dc15e84110316 0x156c27185248f33) (w 0x4dc15e452588e6 0x8bc44847a584e2 0x16dc1fc85aa9053 0x3400785ac91af))) (q (q (w 0x242e445ad8012 0x51a4cdc00f001a 0x13ba4ebc00f0012 0x18124fac269104a) (w 0x281e007800d0012 0x1a22105c20b04a5 0x1a0a50ec491091a 0x1d0429a851f0802)) (q (w 0x1b3e367891c9447 0x16da51bc35d05a5 0x10ba51cc0ad0146 0x154a217c15d0a06) (w 0x158c44f4a3f8ac6 0x227e3a086830b82 0x3400780090c11 0x16c405286369483))))))) (q (q (q (q (q (q (w 0x3c4f34a5d9472 0x29be0ae877a93cf 0x29c6322815d0d1d 0xc9253dc35714cd) (w 0x142446c432587f6 0x2a6e0e982ac91b3 0x1f22272c20f09c9 0x4141574a9d82ba)) (q (w 0x2a9e08582ae953f 0x5f6214817d08a9 0x115624980550ef5 0x4a2561c4910aa5) (w 0xaa40944ac58546 0x20543548654958f 0x124c24686648d53 0x7ee0c481fa902b))) (q (q (w 0x2b262b485650d39 0x8b2565c3eb1101 0x21040ce422d842a 0xb5c2478322959b) (w 0x20b60ab882c959f 0x72a568c171088d 0x156433c4ad382c6 0x2b5e050884895ab)) (q (w 0xab64b9825b0559 0x1e5256cc3790fd9 0x17c38d4adb80ba 0x1dde02b877695bb) (w 0x22ea56fc0610391 0xc1419a4ae18fbe 0x89c13a4ae380b2 0x1eb453042759416)))) (q (q (q (w 0x2b9603189a48f5b 0x246c573c3550829 0x10441f3835a9237 0xf9e4958881082a) (w 0x41433785990ba6 0x16dc07f8113021e 0x1224339492b8216 0x2bae1a388fc95d3)) (q (w 0x2bb609b88811009 0x220236fc2d10dbd 0x25443954aef868e 0x24de00d893695e3) (w 0x2202574cae90ce1 0x15a41594af38626 0x2bde38a840e95eb 0xd6a57cc3d70e81))) (q (q (w 0x2bee20884130752 0xb4a57ec48d0ce5 0xc5e25e8787062e 0x154a57fc3d3108d) (w 0x21c44014afd95fa 0xd944944b01892a 0x2c1652e85ec9607 0xc5a583c13911ed)) (q (w 0x2bcc42b43178712 0x2bce1eb84130822 0x1042584c353097d 0x1ba412a4b0b8e1a) (w 0xd7452f4b0d8a12 0x297e279867686bb 0x237a587c0af0dfd 0x200a46fc50b031e))))) (q (q (q (q (w 0xd8c25f4b1186c6 0x89c129436388ae 0xf644944b138442 0x2c56440840e9253) (w 0x2bea58bc45b05a5 0x14c4cc4afb826a 0x193449585ec9633 0x1b743bf86889637)) (q (w 0x2c7612f82ae8eff 0x2c7e34a848b0cd1 0x1a82590c25f0b99 0x2da591c4f709fa) (w 0x7443f14b2580a2 0x2ca602780b6964f 0x29ea4a7c0e3129d 0x67c14e4b2b88b2))) (q (q (w 0x12345494b2d84fe 0x2cc60e886f4965f 0x1fd2599c0b70c7d 0xc403b4b3580c2) (w 0x147428d8694966f 0x2cee28287789673 0x3ea59ec055016d 0x18c0e64b3f809e)) (q (w 0x2d0e02680b69683 0x2d1624584810ccd 0x284c2cb833d0b41 0x1bac15386469427) (w 0x1244331415f82be 0x1a725a3c4930dd7 0x100c20083450742 0x2d2e28e867e9693)))) (q (q (q (w 0x19fa5a6c51d0c8d 0x2dc31c4b4f965e 0x1414280863c96a3 0x65c0ed81c896a7) (w 0x2d5e1f9864096ab 0x192a372c6e50bcd 0x17942d84b5987e6 0x20642d945e58faa)) (q (w 0x29c2d547d58faa 0x2944ed481994ba 0x275e00689d696b7 0x154a5aecb290b35) (w 0x2d7431c4b5f943a 0xa3c1458a4096bb 0x2d8e24887e896c3 0x224a3bcc25f0ef1))) (q (q (w 0x1b5a5b2c1ef03ea 0x147c33446d784be 0x2cf431c4b678cca 0x2c660e88b1896d3) (w 0x2dae24984870ccd 0x2db62d2825f0b25 0x1a6a5b7c45b097d 0x5141294b718a3e)) (q (w 0x192c029859496e7 0x1a8428f869696eb 0x21d612f887496ef 0xf3e1e783cb0af1) (w 0x15e62f38b1d0bf1 0x26c251fc51f147d 0xcfc36149b185ae 0x1094210851296f3)))))) (q (q (q (q (q (w 0x109608985e28843 0xaca4ccc1951331 0x2dee089856b0546 0x3ca5bec28b0019) (w 0x2dca1eec3dd013a 0x8d422a4b738292 0x1b5e2b286d688ab 0x2caa3bcc4f70ef1)) (q (w 0x11c03a4b2b83ea 0x24be497868496ff 0x17da5c0c02f0195 0x297c33c4b838a3e) (w 0x2bc2b94a5f9646 0x106c0b9814a9647 0x1a7c28e8692970b 0xa3414489ec970f))) (q (q (w 0x2e2e35680f29713 0x19aa590cb210bbd 0x16125c6c63504be 0x2e3e0068009001e) (w 0x1e0c33884fd0d19 0x2e4615082b08f07 0x34004800f0af9 0x12e40d587a09727)) (q (w 0x13d428f8ac28973 0x2e5e08385ce972b 0x2e6627f84fb0c79 0x2e6e33b851f0ce5) (w 0x162a5cec51f0d31 0x17d25cfc1070222 0x8bc26c47398e72 0x2a5e54b85fa9743)))) (q (q (q (w 0x2e8e2f9851d0bf5 0x1632366c1330d99 0x17524c3cb9f130e 0x13dc3354b9f8206) (w 0x44c08685b2974b 0x44c09185aa974f 0x190427c869c9753 0x43408385a89757)) (q (w 0x16ac08c85c6975b 0x276c3334119975a 0x2ebe02a8612975b 0x19e25c1cb830be5) (w 0x177a5d8c5c316b6 0x12f25d9c6a507a2 0x13dc3034bb586ee 0x2ee609682bc976f))) (q (q (w 0x197a5ddc2690e01 0x26bc4f3465f974a 0x2b1c5d885f8974b 0xa4c4f34bb189ee) (w 0x2efe0278612977b 0x19b25e0cac70aa5 0x2f0e052810d13b6 0x2f16248894b0d21)) (q (w 0x19a232fcbb10cbd 0x197a5adc10d16b6 0x1b6a32fc10d017a 0x13c42ab865f0936) (w 0x2c04387b68cbf 0x8544cb8255016a 0x2f1e00c88489763 0x20925e4c0d707e9))))) (q (q (q (q (w 0xa042778bcb8506 0x1daa5e6c509042a 0x154a5adcb5b16d6 0x29408689db0dd6) (w 0x146c5d786688dd7 0x2f0c5ad894b0dd6 0x2e7435146eb821a 0x2d6e2a98b399672)) (q (w 0x197c5e6894b143a 0x1e245ad4b9d958e 0x2b1c0d78b9d16b7 0x248a5cecbcd0cbe) (w 0xa1c5ce4bc38a16 0x6bc2848bb0973b 0x2f3e5ce8269017a 0x4f44a9845b1185))) (q (q (w 0x252c15e828506ee 0x2d6c13481f3092e 0x2f3c37580bd07fa 0x2e7432f8ac7035e) (w 0x10fc26f465f850e 0x13ba375c50904a6 0x1424129843f1742 0x14243f088d89187)) (q (w 0x9944fa47e182aa 0x10fc20d48d98a12 0x2f341348bb092a7 0x27d605e81af0a12) (w 0x2d6e30a8ba51575 0x2e7627984f50d19 0x2e9634f89af0d35 0x2ec633489af0cd9)))) (q (q (q (w 0x2b0a5cecb9d0aa5 0x19ec3388bcf8a36 0x2f46278850b0f7e 0x2f4e46482830a51) (w 0x2e7420082971765 0x2f4c1328b5b158e 0x6bc4a5810d158e 0x2e763a589f51672)) (q (w 0x1a725d8cbb10cd5 0x2dac5d88961174a 0x4344fa8b9d158e 0x1e0c2a94ba59786) (w 0x6bc35a8b391763 0x2b1c5ce8ba51767 0x1e0c4854b9d93ea 0x242e5638b391296))) (q (q (w 0x1a6c5d2c4f30d39 0xa144ed89e297a7 0x1e2c0508bc3158e 0x1a2a4f1c26902a6) (w 0x2eca27dc69b09f6 0x2e744858ac713c6 0x8c45e8810d13ea 0x29b232fc65f158e)) (q (w 0x2f632f80bd07fa 0x187600680090c39 0x1e8205ec2870179 0x54c0f9865f88b2) (w 0x278e1fe811c9217 0x138c18f40bd817a 0x1a2c348868d0d12 0x2e7605e85c293eb)))))))))) (q (q (q (q (w 0xa04375800d0799 0x85412a873b0506 0x1bae4b981690a16 0x1e2c2d280a1167d) (w 0x1b3613582830d9a 0x154a3c5cb391781 0x2ce4366878914be 0x2e7413586eb158e)) (q (w 0x1f844be46cd835e 0x1b34375c1af042a 0x1a3a4becb9d04d6 0x1a943c186a1179e) (w 0x1b363668ac712fa 0x1b3408382850bbd 0x854461873a8d9b 0x230c43685c09187))) (q (q (w 0x17142de851d091a 0xa0c3f085ac90db 0x21b2461c2150502 0x21b605e86cd158e) (w 0x2b1c461876b0b81 0x16ec27a84910b8a 0x1dae36680bd10da 0x2b1c5e689af0b81)) (q (w 0x12343b582690d9a 0x2f605e85c50b7a 0x1cec140843f09dd 0x1dae285821512e6) (w 0x1e242a9826b14be 0x1dac59c8ac71296 0x21b60d780bd04d6 0x2f605e826b0dd6)))) (q (q (w 0x1852375c1331141 0x154c14089e70a36 0x1a3454685d69143 0xa145638ac30d22) (w 0x1b3443680bd0f06 0xf0c3e683c48d9b 0x2f459c86cc8f9b 0x1b361c380d0817b)) (q (w 0x2f2436c28113ad 0x2dca05ec9e3050e 0x140433a48c3860a 0xf4439a497d8d16) (w 0x1c142c28587135f 0x14c33549e38af6 0x6b418c4a8d8b4a 0x35b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,67958688046428083658456201333865422862),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,95663820357678),(36,544755278406032920444406988938),(52,113261375783055),(53,12215058583),(64,8154433759264942268552),(76,1085473625283616831),(84,990911229328998604),(85,1139543211977146575),(89,16174817343),(91,391843406298734606),(92,508960090381475872),(94,7121267441558950232111),(103,7969714099905612644415),(108,111064097464474),(120,120960373612683),(122,8301953677456122576942),(140,85772108308513),(142,15033966622),(148,516126),(160,123154966519841),(161,1378131176279400466),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,92918531571846),(167,95117554827398),(168,99515601338502),(172,16443400371),(175,16912924735),(186,609138438938087850119729102982),(187,1035923583082487942),(188,1035927981128999046),(189,1035927981531652230),(190,13282196230454150496295),(191,9298240000218438680622),(200,1071962825998852264),(204,72846562344933714533294249),(206,95669055742090),(208,131957301805227),(211,9298244511517264969932),(212,869296444452053046),(214,130302598029450),(222,100067437764751),(236,8486371567602402451558),(252,626470506182366823995866988688),(253,8855301948225745174700),(254,16912490526),(255,1080969475564880016),(256,38690090848701209583083568),(259,836884343148369394202361643092),(261,9076626847213997572243),(269,1089971177462849682),(271,1427416492866919709398011996156749585058431042),(273,116560246309013),(274,9298267032263778271442),(278,134156727763127),(281,74357719596934552620556423),(284,6161743979463638966294),(314,8781514971930772717720),(342,73448995797587611309555760),(346,12416393279),(352,1107986124989735047),(357,14499591248083033849922),(371,623989486065899643503907430446),(390,121510599155912),(395,8892402621749917253808),(399,4722929499901061374059),(402,4058639521273291726862),(420,119309226336310),(421,116562259992721),(423,1135039611141693582),(429,123709286916241),(430,132505379938449),(431,4612231017211802509375),(433,8892402627246401388689),(440,4169401061505165950993),(443,8892272009660383592600),(455,11677720622),(465,123155503587415),(471,15034163352),(473,9113777059233216716945),(484,133605428011155),(486,116009685147786),(487,123314123386407213708361757),(493,139104530219221),(494,7859033637662647066764),(496,14832697501),(498,9335151511562608091340),(499,1013397887625928849),(505,508960090113040416),(506,3578947591070816616470),(511,123709018079389),(516,8892402596457726746766),(523,76170628539851252494229550),(525,1884387),(526,16577749175),(527,1982691),(528,576527280676577368),(530,3579060199205053390874),(533,4243246590093725286470),(534,72540161407894961613635614),(535,4058752127206894788655),(536,9298248983227028275317),(541,128106460790951),(546,74357793415438794904371366),(549,9076838535089926774950),(553,139104060383445),(554,35968457975834282608156703),(565,36876480744838482845556778),(566,11946770571),(567,1040437628540108969),(596,8596759261230744305712),(604,1135039613222322352),(612,4280162597888548397106),(613,6789226075724801294471),(619,1108019114164297941),(626,1139545961964257461),(631,9298267032263778009266),(637,1090003066655006832),(657,38690238463189494440665117),(658,4612235524110099030123),(660,100617327837352),(687,563017031415988289),(694,8855364996965891448886),(695,2777395),(696,9076834028190153687187),(697,80273610948638),(698,1022413884181561479),(699,1035908187906162790),(700,6715191339320869126174),(701,1089951383434608754),(702,1080944184179867760),(703,123705796829338),(705,61056436064227560790884384),(706,702641815480746012),(707,80273610948728),(711,1085491219147604103),(712,14564368538),(726,810742502202212376),(727,95667712892974),(740,80273610948714),(741,4612194984014454849553),(753,391843406298734618),(754,100065759207481),(766,6789226075725204103318),(768,569508035411287266775788642451),(769,864771402066083904),(770,927821796849270862),(771,98967590600790),(772,1008886590141939808),(773,58034859457024725688836176),(774,396364600662482975),(775,4464621029226963206169),(776,436896997308817433),(777,3210012709596625575950),(778,1135006073687965820),(780,8486078801736289206334),(781,115462546604170),(782,98967590600871),(784,8966153548904489427118),(785,1139543762806735053),(815,76171219038348882730123433),(851,8264925050529462878257),(852,8855301942176215605295),(853,508960089509019718),(854,14832836817),(855,1071970524325290126),(856,544997684231815238),(857,4280162597888548659282),(858,131956831797359),(859,33247747651866065744683025),(860,3505174138770073845777),(861,1035951067181686880),(862,38689795484596856347164689),(863,4464634545523806371905),(864,38690090632502035163119641),(865,436897547735801887),(866,508963937799643153),(867,3468280637427441385486),(868,38690127764709004070862910),(869,38690127778219802952974398),(870,65289853522526062416937096),(871,1089992070667075793),(872,8781627576767011668110),(873,1108019111345447062),(874,563012083009585200),(875,36574175300271255224442912),(876,12886392895),(877,1884279),(878,131956831281259),(879,133056008151245),(880,1491063),(881,15436529783),(882,927841582420713487),(883,133602676392070),(884,9298267032263778050226),(885,869295894494912657),(886,4612231016111619637304),(887,28412044404924499361996814),(888,995401079087431744),(889,123709823385754),(890,576496489652813855),(891,10537107520),(892,106115288473724),(893,1013424278857842841),(894,1085491219751624864),(895,80273610948694),(896,1085473625417785504),(897,1085491219751575712),(898,1134987379708313724),(899,123709890896079),(900,1139534415280070816),(901,1139534414675706009),(902,139103322218696),(903,139102114128026),(904,9298267032263778050231),(905,1076465869292830766),(906,123709286916303),(907,8301989711202151415872),(908,16912449631),(909,1687647),(910,12885680192),(911,113261912449102),(912,7986405406),(913,12214788126),(914,819735405792378934),(915,105565330784313),(916,9076838516396282732694),(917,16980353224),(918,123157516853302),(919,1008911881861857337),(920,9298028306845622304814),(921,8117513196186397573151),(922,68727597850716),(923,974878),(924,1080943078694838302),(925,16309403831),(926,120960171851915),(927,15435948062),(928,1835103),(929,133053792837696),(930,105565331054656),(931,123157517099104),(932,16510476463),(933,2015343),(934,12885958781),(935,12885958686),(936,8657748033),(937,9298172437973059895374),(938,12885958769),(939,16913268865),(940,16107962497),(941,15033958529),(942,9076883578782177681577),(943,71938761044959085263454342),(944,819754099772031030),(945,16107036702),(946,4612231017210057261081),(947,1040432130981970062),(948,13825335326),(949,9298253514865611571383),(950,927847083804196911),(951,12886327359),(952,983135),(953,7084081197443707306006),(954,133047819984926),(955,1071953480082661515),(956,4464503914743112024095),(957,4058499894839288782862),(958,8892402629997126615208),(959,16108011631),(960,8781519474430888452238),(961,16242229367),(962,1107986675685073043),(963,1085498366644265136),(964,16107552879),(965,76171255436378944301678639),(966,123152752181295),(967,123156980162656),(968,1080987070167130256),(969,927798153926205470),(970,1040445877024571527),(971,10335445067),(972,8302007716804031750297),(973,72846562344937562824073415),(974,6494024117452704669832),(975,37783433377478385054007338),(976,9298244511517264707756),(977,76171219038348335122047176),(978,1013416030842986649),(979,76171219038348332974309544),(980,38690090848701209583083600),(981,37783396483988588099002448),(982,66496712905947782918856802),(983,38690238463189494776291420),(984,869290397138223150),(985,1071970524056371281),(986,135797337276502),(987,1094475326443176074),(988,8596759265629327753272),(989,138546317778974),(990,105560230273079),(991,135797337145398),(992,8781686120813052412038),(993,6604465837232600956950),(994,68727060914268),(995,8781587041617827709063),(996,36574359866791184122036249),(997,58035154532853066328686624),(998,9298167931629888307354),(999,797207507151339552),(1000,38690238458686994794741848),(1001,4888650045273050160951217225138208),(1002,105563317280823),(1003,36876480744837932821069866),(1004,139102114128051),(1005,38690090871222504912248857),(1006,563013731605798941),(1007,132505379938511),(1008,9298253493974219505833),(1009,38690090632502035633012768),(1010,864757652734271518),(1011,139102315430088),(1012,33249260347934903160397838),(1013,4353683833214512390169),(1014,14765670547),(1015,139104060407989),(1016,130853629173902),(1017,1071952929722949774),(1018,932341341543014542),(1019,8781438400290404548747),(1020,1139543762471190740),(1021,5132048859201813256543935165907018),(1022,134706416476306),(1023,1085481323139809415),(1024,8781438401940410212494),(1025,1085497268072218825),(1026,123709555335328),(1027,1085491220020134095),(1028,8596759265629327523896),(1029,97868213076106),(1030,4169392038360845123601),(1031,69520577260741613749321862),(1032,1094473127285817479),(1033,9298253489026417197225),(1034,13825335343),(1035,4464621029226829250616),(1036,819738700904062999),(1037,68010084159090768928276624),(1038,589312355476981717459817447456),(1039,123709890961608),(1040,38690090871222506590363704),(1041,927826195768303754),(1042,124806650757288),(1043,1108019114164265138),(1044,1108019114164019381),(1045,4665429614691450528371359934316586),(1046,105565532823704),(1047,14094540954),(1048,15101305032),(1049,68726725271644),(1050,7674777890846848172167),(1051,1085491219147604166),(1052,609136019315345003808002588806),(1053,14161395859),(1054,9039481123398356762680),(1055,106115020226720),(1056,16040878255),(1057,16913440980),(1058,2007261),(1059,132506252378321),(1060,133602945056918),(1061,123708816752792),(1062,76473413518691904609910956),(1063,133602945089690),(1064,106115221528736),(1065,123709823721632),(1066,4612231017211802509404),(1067,1139543762471190745),(1068,954875282531164297),(1069,4353868498943659786262),(1070,1108019114164265114),(1071,16309346511),(1072,67624327643168),(1073,6715263390866586460175),(1074,553960348433203222),(1075,3210012709596625584153),(1076,133605831098551),(1077,1013430876196315281),(1078,106114416205992),(1079,37783433399996382519738430),(1080,9076870067984033980582),(1081,120960373604556),(1082,4612230989720588836896),(1083,38690127764703505908482078),(1084,544971293200941088),(1085,138554371711148),(1086,133602072543379),(1087,563012083009732682),(1088,123709622419609),(1089,9298244511517265076432),(1090,2914864804417272758289),(1091,76171219038348335122055368),(1092,5756068777307792465944),(1093,1071971074416271499),(1094,38690127778218153685532734),(1095,4722875425365827117088),(1096,1108019665061036215),(1097,98968060395688),(1098,28412671625748202878320657),(1099,28412671639259001760432145),(1100,133053122240658),(1101,1089971176791556242),(1102,1135042908065275934),(1103,73148276912643758413807648),(1104,41875590688245778873795267196497936446),(1105,8154037394664548139040),(1106,1035925232752582790),(1107,3800425643785434161174),(1108,38690238350587407785787421),(1109,3579091739248066830368),(1110,12215238719),(1111,1139544862251253964),(1112,1139534414675976345),(1113,74660061741312600339505294),(1114,1139544862318362829),(1115,38689980177243966513332286),(1116,553978492052824093),(1117,1071971074416656519),(1118,4722911482202070376473),(1119,123709890822301),(1120,9076626847213796335785),(1121,74356575772678101706883206),(1122,12148097178),(1123,623996137777678498835893469358),(1124,74357424237336549335089320),(1125,9113790577179528446130),(1126,35667112131297494145056847),(1127,8781442908838773792903),(1128,1085463728873414798),(1129,14765605011),(1130,788223404620783751),(1131,10201325592),(1132,76171292622637906039029932),(1133,4543735175809403536546901261418632),(1134,133606099534007),(1135,8781690634856899731625),(1136,8781582535272575656075),(1137,131953610055734),(1138,8302025744398559740056),(1139,4722659250934043090969),(1140,4722911454162845933593),(1141,544999334170386520),(1142,9298244511517264969931),(1143,508950193568473105),(1144,4722803380417313636369),(1145,14094516363),(1146,1013405584475758655),(1147,1013430876330262673),(1148,819708462857895969),(1149,123709354016928),(1150,1071983169111711949),(1151,16309403879),(1152,14765604891),(1153,37783433399998032659595326),(1154,544971293200744473),(1155,106114214731921),(1156,4722659247085215547417),(1157,9298244511517197738153),(1158,76473450493251992415740104),(1159,14764630091),(1160,819708462119526429),(1161,38690127728669760617431095),(1162,698105774689484831),(1163,819708462119526425),(1164,1139544309810544779),(1165,8301967166263631487121),(1166,133055672647882),(1167,8781582520977380917393),(1168,4722911454162845958169),(1169,16510673103),(1170,869294794916208694),(1171,16108069068),(1172,123709018054801),(1173,47283362340895),(1174,95669055742095),(1175,554635827727579034015406473271),(1176,16309428455),(1177,810743601982406702),(1178,3210012709046735552537),(1179,1049465169229701263),(1180,16510755023),(1181,3210012722241076453390),(1182,4464634536725028732953),(1183,71939572706206877860036747),(1184,1134973634269118494),(1185,8116959251233207746591),(1186,4464643538428000198681),(1187,4612231017211802476632),(1188,91819019985034),(1189,16175128759),(1190,1040428282691272873),(1191,100616723824797),(1192,1085498367919333552),(1193,16040878247),(1194,1139540462661107912),(1195,1085498367919390893),(1196,1089971177127100555),(1197,1040448076048335047),(1198,1107986124788383891),(1199,9076870067985174831270),(1200,38689795628729638756933664),(1201,1139508573937811594),(1202,1085491220020101280),(1203,76171219038341188296474825),(1204,133055135768750),(1205,1135039612752363721),(1206,5571340082712265613326),(1207,990905181410640010),(1208,1089992070331482316),(1209,133603012305062),(1210,3712121714298197396716715365957720),(1211,1013427025824710702),(1212,1135039612752437449),(1213,114912522731674),(1214,131956831346800),(1215,139103322177744),(1216,9335092949373081411738),(1217,8781686126311013736650),(1218,135806129430708),(1219,85771571437601),(1220,15034163405),(1221,133055672606925),(1222,4722884455657577889854),(1223,139102315413658),(1224,623994626362149566267948368075),(1225,8781587041621250498699),(1226,8892402614052329169094),(1227,1108019111345447047),(1228,6309281904905026920462),(1229,98967590600810),(1230,14765605003),(1231,1135012671227527324),(1232,1135012671227568284),(1233,98416425255046),(1234,1071970524324905102),(1235,4169256924873861890073),(1236,1040432681274695830),(1237,8781438389294415822982),(1238,7489927593560938135594),(1239,563016481593106461),(1240,292187098568775833105761493039),(1241,801725405866311814),(1242,9076870067985174356103),(1243,4169459592354651783182),(1244,1089982170834026635),(1245,13557252189),(1246,133055739748498),(1247,1108019665061068978),(1248,8486511180284925698087),(1249,684613669585690681),(1250,1139544310079357082),(1251,1013431426220679325),(1252,1013428677307007133),(1253,128108541304966),(1254,126458401448070),(1255,4464539943539661078553),(1256,1107986675684991111),(1257,4280162597888548659250),(1258,113259361722383),(1259,98967590625448),(1260,8781460923787441963176),(1261,28412671625756449282711574),(1262,544983389170819097),(1263,396364601467789343),(1264,123158188392481),(1265,76171255562495128910217313),(1266,927847080649941007),(1267,1089970077414260850),(1268,869293696008708231),(1269,7121253958802984001682),(1270,98967590600734),(1271,12953387038),(1272,1085464278964977830),(1273,55012618834602977764950150),(1274,623994928667391397286040772710),(1275,8781442908838840983698),(1276,11946770579),(1277,864790096045736000),(1278,7084360468456138932288),(1279,1089939836951732316),(1280,9298244508214971719852),(1281,864757655418904640),(1282,1071953480082866331),(1283,927840490828922958),(1284,1035933472713662528),(1285,1071958427885191337),(1286,1071953480082710663),(1287,1139543212312354989),(1288,833262149740863630),(1289,1080977169931051089),(1290,7674777890850203615367),(1291,4868253712541577358988259659087928),(1292,1099011915781652655),(1293,8892402627797768110256),(1294,15435948079),(1295,16510673071),(1296,135251675668647),(1297,73148276782031671162241056),(1298,71939572782773569351925921),(1299,16175194339),(1300,100067235774527),(1301,7600878270131204579382),(1302,435806883542358030672054009992),(1303,1085466478122491934),(1304,106114751783059),(1305,8781474434036232470663),(1306,9113790584326354026674),(1307,1085484072456224913),(1308,83566574952471),(1309,4464548965583329427481),(1310,14094065757),(1311,299617157061987249828831936574),(1312,1008905284121591904),(1313,71937727887666722817318942),(1314,788210208870621214),(1315,106115086909494),(1316,4722875446807511826479),(1317,932325396946477086),(1318,15436013598),(1319,4464621031976145002543),(1320,1135039612752502985),(1321,8892393607402695819432),(1322,1085491220020134100),(1323,436884902144049184),(1324,97867944616083),(1325,16510754991),(1326,100065758928919),(1327,1982583),(1328,14765670557),(1329,995365894782664820),(1330,1013423729169260689),(1331,1085495067505451184),(1332,819738701038542902),(1333,131957033410728),(1334,15033630809),(1335,33249260316405857410867214),(1336,1035927977906790439),(1337,1071953480082833547),(1338,1085491218744606873),(1339,1085473625149415454),(1340,1071984816164249742),(1341,1085495067438088337),(1342,801736952147820687),(1343,31133418919791602168225814),(1344,463924642387058726),(1345,105565330784319),(1346,16309346479),(1347,14094123101),(1348,544988885588361241),(1349,508942495779250208),(1350,927820696128970767),(1351,4353895520541424107599),(1352,4464548966684519170080),(1353,38689869474259875979255870),(1354,16443408577),(1355,1135030261869674529),(1356,833234654902861856),(1357,4722875425365827190831),(1358,299617156619161784526542594073),(1359,4722659250934043107357),(1360,9298194954321929101383),(1361,71939572701683482929225862),(1362,7084252339176946802713),(1363,4722659250934043107353),(1364,83573018345615),(1365,74357941011913781099774119),(1366,121504424468595),(1367,1107991066684424238),(1368,8265069165717538734161),(1369,932341339932188702),(1370,936862533691826311),(1371,1089997561312190569),(1372,589313866818858806467603021958),(1373,98967590600824),(1374,1071970521103581323),(1375,124808127209626),(1376,1135040155125456982),(1378,532543),(1379,516143),(1380,16107184193),(1381,1013431426757140633),(1382,1076485117055426698),(1383,3800452665383265624078),(1384,71939646596776409152479367),(1385,8781442908838773768327),(1386,8658067542),(1387,133602945056791),(1388,16309256339),(1389,1040445877024596103),(1390,96216999387231),(1391,8781582520977380950155),(1392,8892402616801443790983),(1393,1071971074416189579),(1394,8781582535271031980167),(1395,1013428677307007121),(1396,15435948118),(1397,1071983170252562637),(1398,1013423729303625881),(1399,1013429227197423769),(1400,9335137999664952615088),(1401,1139543761732501657),(1402,4169256928722756698144),(1403,1013430876934668495),(1404,16980353119),(1405,123709823328401),(1406,38690127764698557569286191),(1407,132506252452049),(1408,9076883581533171556518),(1409,1085491220019650705),(1410,100065759379479),(1411,1013430876330533009),(1412,8892402627797768069296),(1413,1139534415280013472),(1414,9298253512116161364118),(1415,6752197464743073595478),(1416,1085497268072161425),(1417,135252212621478),(1418,1013430876397731993),(1419,1085495617529675945),(1420,4058639516323945988113),(1421,12885606433),(1422,4722911454162846146592),(1423,133054732320879),(1424,819740898450939932),(1425,6752197464743073595422),(1426,3210089283434741751825),(1427,316949222461456675905573486609),(1428,3209981192645638348817),(1429,1085494517682217105),(1430,9298023803246062305434),(1431,38689869460741929801596975),(1432,4722659242686095286289),(1433,6715092272221681606670),(1434,932341341543014539),(1435,62871559003796005113151628),(1436,16913416315),(1437,391843957598208031),(1438,3210089283435748392991),(1440,8781582520427289559175),(1441,644062579161038879),(1442,131955220668523),(1443,126457662529583),(1444,594249908062301939333169676305),(1445,123153691926624),(1446,1135007169910759478),(1447,554635827469261565488708173871),(1448,67706560945655459191447566),(1449,126456051982423),(1450,1071952930192629902),(1451,72542264228618128427761696),(1452,62266763768837797078106144),(1453,623994926453520921651934117950),(1454,554652149037737515406745403423),(1455,69517957543828079224799279),(1456,139103254675552),(1457,3800308532600855977998),(1458,1085466478256726161),(1459,133054732394574),(1460,554652147266809547535935602719),(1461,131955220668463),(1462,819734301381173264),(1463,8892402614602017669289),(1464,1090003059474301035),(1465,9076626847211648532614),(1466,7600923328665922953231),(1467,16241352824),(1468,3579064710501933244433),(1469,436884901741330463),(1470,139099765014667),(1471,62870046285209169762017416),(1472,55616823422429918951276689),(1473,16241352734),(1474,1022417731935420554),(1475,138554572234864),(1476,11275575326),(1477,65591937173778705698422924),(1478,927841584031473721),(1479,810742502202245148),(1480,576496489652936736),(1481,1080962878159519856),(1482,316949224306333771651193749551),(1483,7084252339176946802719),(1484,126456051982451),(1485,16241352790),(1487,8264843959342521901073),(1488,1108019114164002994),(1489,16912441374),(1490,131949382230128),(1491,864774697848676383),(1492,83569393803297),(1493,131953610121328),(1494,4868288370025977694765090603261974),(1495,26297051441430848226975769),(1496,73148498165486801358929982),(1498,596759038729615907618875998360),(1499,810742502201958519),(1500,869295894964707473),(1501,1085473625350676640),(1502,8929093420972781052018),(1503,26296424184570101287297041),(1504,4722915986902753198127),(1505,15503843511),(1506,9298244481273446653999),(1507,1094475325906215047),(1508,5718927546100824137750),(1509,124807523238056),(1513,133057014063216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573631,get4 s2573631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa204cc0991159 0x8c440c4319835e 0xfde1fb8ace8d53 0x2d021b1c49506c5) (w 0x9c43cc4819893e 0x66624b81988f33 0x802291c55d0a45 0x2b1c20b42018ac2)) (q (w 0x18060468600882f 0x246a3e4c4f90f91 0x49c1f348ad824e 0x246e1508b2687cf) (w 0x2c62561c2a516c5 0x43c5984acf8926 0x26c624789b09633 0x145a36bc2a50dad))) (q (q (w 0xa7c3f14b278ac6 0xfee1fd89da853f 0x8ea1f8c3f11691 0x13d428c47e3854a) (w 0x2cc624b8bb493b7 0xa409c1551025 0x2ce44fa400387f2 0x2cfe24487d693eb)) (q (w 0x223a2bcc1290af1 0x108410f4b418ad2 0x108628d8902843f 0x265a04cc0990db1) (w 0x142444849038a12 0x20a628488289123 0x8024cbc50b143d 0x139c1f242018906)))) (q (q (q (w 0x1c46284871087cb 0x26c248dc5651235 0x159414f49b18a02 0x2d2615483fa853f) (w 0x2cfa292c51d0a49 0xa845a04b3f8a3e 0x2d8e01f89b89683 0x10c45c784730a45)) (q (w 0x2ce44cd8b930c2a 0xe0c168896e8a47 0xf0a4b7c61b06f6 0x2edc55d48c39186) (w 0x1a0c5a7866e973b 0x1e2a337cac7017a 0x1e2e0d7878914be 0x17dc2d18bbf0b81))) (q (q (w 0x17ac5e185f0969f 0x16745df85ba9767 0x12445d9874b0a16 0x17123a5cac70926) (w 0x146c2fd85a7177e 0x297c563874b1782 0x2bf23a5cac7169e 0x1d2c33d86770a36)) (q (w 0x4dc3a5ca5f158e 0x19be07f866f0272 0x17c257ecb4b0d0d 0x1f845e547938f26) (w 0x1424140821509de 0x171428e85bc9697 0x2ece28e859e969f 0x2d2c3374bb58b4e))))) (q (q (q (q (w 0x2d2e0ea85ca8cdf 0xfda337c2870cdd 0x7543bd4bb780a6 0x11cc1004bbf809e) (w 0x105447d83b08403 0x2f06084858a91f7 0x1782444c8890b55 0x176a5e5c5fb0202)) (q (w 0x2aea5e6c5f50202 0x279a5e7c2830502 0x104a5e8c2830502 0x1052367c81f0d9e) (w 0x9945ad4bd59102 0x4040fb874a84cb 0xa045c78a770b5a 0xa0c13282bd050a))) (q (q (w 0x19bc563878b1776 0x22240808bc084cb 0x2b1c52f88a08e97 0x10441d489649143) (w 0xaf40d188a094ef 0x1e2c5dd826504d6 0x298c20942658cde 0x2f14271881506a6)) (q (w 0x6bc05e878f0a82 0x1a543c582650cde 0x123434b8265091a 0x215c20840bd84ca) (w 0xa1c05e426587ae 0x1e2e1a083f6817b 0x2f415b876b0c41 0xa0c46c42b7835e)))) (q (q (q (w 0xadc15e82151143 0x2f614380bd0cde 0x189215bc3d70825 0x2d426480210892) (w 0x95c47a8213040a 0x18b431384e304a6 0x634315801702fe 0x5540ef87310302)) (q (w 0x19a224c41f04d2 0x274405a813316c6 0x9dc13c849f0386 0x94c12b85570426) (w 0x2f4224817f02c2 0xd7c31744c984d2 0x18a400b862d0c4e 0x274405a466f8c56))) (q (q (w 0x95c13b80890386 0x1e94337816104a6 0x9a405e84490992 0x189c10086248893) (w 0x77c39886290c5a 0x208a264c155039e 0x4f609e80b500be 0x4f405789e30c11)) (q (w 0xa1413d8251141a 0x1e0453981c504ee 0x13242aa817f02c2 0x9a405e84490a16) (w 0x18942d78946827b 0x18ac314862d0c5e 0x11ae239846a8b5f 0x1dfc59c87d713e9)))))) (q (q (q (q (q (w 0x189439a86988c4b 0x1a8c4ff869a8c4b 0xf141e382ff0c4a 0x11ac34746258fda) (w 0x1a84352869d0d2e 0x283405a808b0c4a 0x65413b827b04a2 0x1e942d78161038a)) (q (w 0x142c3bf84c9027a 0x2f459c84490aaa 0x84c0a4413d84d2 0x10c449e85ac8893) (w 0x185418f8b928993 0xa04141899b0862 0xa0c499431f9672 0x4f418f44318502))) (q (q (w 0x1a54244868c827b 0x1a6424486908c4b 0x18ac17380168cdf 0x25b412842e78c5a) (w 0x714026811d04ee 0x2cc0c881610f02 0x3fc05e82e70932 0xa1415d82b9027a)) (q (w 0x20dc1bb87a285cf 0x944506880f00ce 0x714539845b04ee 0x252c0b087810f42) (w 0x4c415c82830322 0x79c24c8139026e 0x19b4028861280cf 0x19ec2fd85a70b8a)))) (q (q (q (w 0x2cc03380168573 0x2ce05e813d05ce 0x2d6a09ec1df063d 0x290455d877f0992) (w 0xaf4141825b04d2 0x2902173c13d107e 0xa0c0ef82810a46 0x5fc173826b057a)) (q (w 0x5fc0598997050a 0x2e7c2f7426b817a 0x16ba173c9870b36 0x215209ec13d017a) (w 0x18bc07a8853078e 0x189c31586290c5a 0x2f4425813d132e 0x1b3a07ac26b0166))) (q (q (w 0x25dc21887990756 0x4f6059826b017a 0x73c0ec82011335 0x68c14081df1726) (w 0x4f40ef8bcf132e 0x2f407a82810e62 0xaf4134831e81eb 0x276207ac0b301ea)) (q (w 0x1ec40f38499107e 0x2cc07a82831776 0x1dac46440b3817a 0x85428484171026) (w 0x13ba07ac01702fe 0x3d4420813d8502 0x3d6284873b042a 0x5fe34383a10cf5))))) (q (q (q (q (w 0x2f605980bd01e9 0x1c4424c87e11191 0x142420d873b042a 0x175c24485d881eb) (w 0x9ae24c873a83b3 0x252c05980f50179 0x13c2cf40b3817a 0x3d65e685be817b)) (q (w 0xc7e34d851b0d3d 0x4f21bbc1010ba9 0x1f1209ec2150836 0x75435b44179376) (w 0x170408085dc8863 0x148e5af80168993 0x198a2d7c8770be1 0xa1c05946278916))) (q (q (w 0x18a646088c88167 0x22242e381150b19 0x4044f641158e96 0x4540f585ad171e) (w 0x19d41d0868083d7 0x77c15e45ad8d3a 0x183e12d860e8c5f 0x29ca331c19713ad)) (q (w 0x11444ed46b782c2 0x1d2e1318a8a8d9f 0x1dae5d38ba90bd1 0x16523ccc8a30fd9) (w 0x251c32b47a186e2 0x22c3cc47b18cb6 0x19443d886548f33 0x1ec605981290546)))) (q (q (q (w 0x13ba3ebc0b30edd 0x8544208a19045e 0x20a427747e18a12 0x21de10a85090836) (w 0x85428488391091 0x15f424185769113 0x236656286549183 0xe8409482a30c99)) (q (w 0x17d23d8c0b30f62 0x1ec45d848f58226 0x1ec643b877f1672 0x2572499c3c71155) (w 0x192a41cc2131072 0x14bc1e1493d92c2 0x106c022889112c3 0xa3c5be496d84fe))) (q (q (w 0xf041e38a3a92ef 0x16cc05a80870116 0x2cd44bb49bb8ed6 0x29453f89d18c96) (w 0x1934328819b0252 0x584307825093b7 0x9fc14589fc8c1f 0x183c4fac0e513c7)) (q (w 0x26ec4ed86030426 0x183e05986510b66 0x180c53f819b13a1 0x194405080af0c9a) (w 0x27460b089769377 0x15540e680570f41 0x1e860cd89d104ae 0x84c128816113e9))))))) (q (q (q (q (q (q (w 0xad44dd87a10c06 0x4a2307c0b30c1e 0x173c501860f020e 0x11b2307c0b30522) (w 0x2b1430747a18336 0x2cc46c87b10fae 0x26e4182893c8c1f 0x236610a896c8faf)) (q (w 0x21c4b1493d8fae 0x25b605a800b0426 0x194a365c6cb0ca1 0x222432b86cb0a3e) (w 0x3944b146cb92da 0x24f24b6c00b0426 0x24f6057860301ce 0x258a3ebc7d70c05))) (q (q (w 0x1f5c00589bb8426 0x180a3ebc93d1112 0x280c3eb80e701ca 0x41c14885ce8faf) (w 0x2cc36587d70bd2 0x223c365c60f0f62 0x9fa3ebc60f002e 0xa442e3493d9332)) (q (w 0x1f5c089811f0f62 0xc145d646cb8d96 0x28446c85f51372 0x1a4a3ebc00b002e) (w 0x1a4a4ccc69b172a 0x22244cc49d18a3e 0x1ec430780170fae 0x15f23ebc6cb0d16)))) (q (q (q (w 0x1b2c3d887d71376 0x39c072857c8faf 0x23d436587d71333 0x1b2e05986cb0caa) (w 0x74c2a9850f1491 0x25409380ca8faf 0x276e5cb85e891eb 0x194a4fac55504ad)) (q (w 0x194432b8483147e 0x27fe0cd827f042a 0xac40e78b630385 0x66c13f82150016) (w 0x1e0c4ff897702c2 0x2cc0cd827f042a 0x27fe365860f0f62 0x27fa501c49f0671))) (q (q (w 0x96c2fe49ff81ce 0xa2c14782af001e 0x1bfc2db8213161e 0x283630786188bfb) (w 0x129620284a50565 0x26ca506c77f1419 0x5844eb49b38292 0x1424434808b12ba)) (q (w 0x194c28f865692bb 0x84c3cc89749477 0x2e6c4eb81610742 0xa2c20d828f12ba) (w 0x1e6629f821304fe 0x2574346497588a2 0x106c344828f0a3e 0x25d4109827f0516))))) (q (q (q (q (w 0x1b2c3d88a0d1366 0x2304446497593fe 0x183c4ff80e50aee 0x12942a9460f92ea) (w 0x51456b8864894b 0x15ec28f85c890cb 0x39406b857310ca 0x183e4ff89750c1e)) (q (w 0x276c08f81130b8d 0x25d608985729183 0x17aa4edc2911181 0x17c24ffc64b0226) (w 0x180a51fc6510226 0x38406e897592ea 0x2cc4ed860e81bb 0x274434d460f8f62))) (q (q (w 0x27460cd827f042a 0x106c349895d16e1 0x84c145828f04fe 0x1ec450689d10afa) (w 0x183c4cc860f0d96 0x1b2e0e98b908c1f 0x196430c82a30bf1 0x1a7434784830166)) (q (w 0x236443b42a38c1e 0x223c316461996ee 0x1a84145895c8c5b 0x1a5c28e851f0d4a) (w 0x9fc0cf862d0836 0x18642c385450426 0x1a7405986590546 0x39c2c342a38c1e)))) (q (q (q (w 0xa8e151860f01ca 0xa8c30cc1130bf1 0xa8e059860f0cb2 0x183e32884890ca5) (w 0x2342316c0451325 0x6dc3d347b180ae 0x23465748552911f 0x25762bb84890b91)) (q (w 0xe9e1d083a70bf9 0xb4a2fec0af04a1 0x78c35b4993921a 0x85c2b884de8d6f) (w 0x5840e245718a12 0x1eb24ccc49903c6 0x1f7429385cf078e 0x154c32b86530832))) (q (q (w 0x2cc32887830c1e 0x196c059865709c6 0x1f7656287ad8166 0x1adc3f8852904fd) (w 0x2c4dc803f008a 0x58444749d18932 0x9fc12d819704a2 0x2574109808b10f2)) (q (w 0x1eb43c183c10aa6 0x274445182a30932 0x1e0c15187dd0a46 0x2cc3b785228fbb) (w 0x2b1446845238f06 0x1f741d087ad0f06 0x1f762988af08f5b 0xb4c3ef845b14cd)))))) (q (q (q (q (q (w 0x188c1ba8307111f 0x180c3ee83c10786 0x12644fd81e30d6e 0x1f7c0f18b6e9147) (w 0x25741ba800f05a6 0xf0c31183070aa6 0x2b144e889330782 0x283c14584991146)) (q (w 0x1e0c05987ad0a46 0x2b144e883a70546 0x148c507828b1146 0xe9e15180b30f5a) (w 0x148e16785550f45 0x3423d6c60f0aa5 0x192a451c2ed05e2 0x21dc1d348d19412))) (q (q (w 0x189e313868893a3 0x276e10a88d912c5 0x142452d89d1074e 0x2ce41d3c2a3074e) (w 0x258c10989b293a3 0x16f428f85c0941b 0x29ce1d08b9a94c7 0x2cc1e08a3b1266)) (q (w 0x147c3444a7f874e 0x23345cd468d8d1a 0x167a466c36f0a7e 0x23345b34ad79632) (w 0x2834182868d14e6 0xe9c4e883c314fe 0x283441d89b8919b 0x29fc46683b513a2)))) (q (q (q (w 0x126435b8976919b 0x113c0f184be941b 0x1e641ba800f0fbe 0x188c50689b3060e) (w 0xa2c49983c10786 0x2cc51d8b9b0742 0x274424c8a0f074e 0x21da1d3c2a3119a)) (q (w 0xa8c13583a713b6 0x1f7c19843a7874e 0x196c1e885ce8f33 0x257456288b6919b) (w 0x39c2bd86030b92 0x1e0c1d380b301ca 0x12242478664916f 0x229453346278c4e))) (q (q (w 0x2343008251030e 0xec3e04601810e 0x228c17140438086 0x15cc43285529147) (w 0x2cc073876f12ba 0x1b6c45b83a701ae 0x23404784de90cb 0x142420d8865114b)) (q (w 0x22dc13583a7116e 0x20ec04943a78546 0xa4443b48658426 0x2ab437b48779182) (w 0xf7432b837b14c2 0xf1c4a046f7808e 0x17dc1bd8a610522 0x11c1ee86f70226))))) (q (q (q (q (w 0x1dac1fe89e112ea 0x2cc1d388c101fe 0x25405788648def 0xe9c37b88c10ed6) (w 0x2cc1d388770166 0xe9c05988c101ba 0x21961c082d28def 0x33c3c283b31312)) (q (w 0x1eb2067c0af056a 0x16ba1d9cb3909ea 0x24c06783b30226 0x3fc10982911672) (w 0x28fc27a83fd13c2 0x1dac4ba8095015e 0xc451b40cf9182 0x15c3ce83dd00f2))) (q (q (w 0x1e60f487b1008e 0x230403c826b019d 0x2cc3b583fd13c2 0xa8c1d380ff0dee) (w 0x2cc1d388c101ba 0x125c1ab8ae2819f 0x9ae17f832481bb 0xa8e18280610f81)) (q (w 0x19ca192c8050e81 0x1c521d3c5f307f2 0x1d04192841309ae 0xf7610087188767) (w 0x10aa26bc9ad1349 0x144c1c9c54d0726 0x1dd414387bb0857 0x11442a4853b0bee)))) (q (q (q (w 0x1dc438d8bc30be2 0x4f2289c3f90bea 0x4f638d8bc3050e 0x1c6433b85250ce9) (w 0x1dc409e82870a26 0x4f638d8939074e 0x285420780c90761 0xedc1dd87150766)) (q (w 0x85443487b7104e 0x1c6c00287411206 0x103c19d860a8193 0x273c2d581351102) (w 0x1c742d7c74101fe 0x1e761fc85f50be2 0xc94429828f1099 0x1b7c3b88af90f3a))) (q (q (w 0xfe42fa81d30e82 0x1c741c7871b1272 0x17c40e983dd027a 0xe9c3b883f90bea) (w 0x4f438e871b1272 0x270c5454325871e 0xd54305479d9102 0x2be4305c40f0676)) (q (w 0x1b7c2f6892b0f3a 0x1d043b8871d071e 0x11cc52747ad8e36 0x19c433a87ad0e32) (w 0x1dc40648325864a 0x1c7438d8939074e 0x32620d838f027a 0x17c23d6c7111205)))))))) (q (q (q (q (q (q (q (w 0x8061fc85f50402 0x1c6c5e187490191 0xe9c19287708193 0x212409e871d1272) (w 0x18c1c7801b0032 0x26d209ec71b0192 0x212420f813d0936 0x1c6c064801b0032)) (q (w 0x1c741fc85ae8193 0x994147847a827b 0x1dc43a08af9027a 0x1c741c785f503a6) (w 0x1c740e983dd07f2 0xfe428985f50be2 0x2bac28483a70ee2 0x1c6c064850b0aaa))) (q (q (w 0x182a09ec38f0e82 0xa1c38e892b0f3a 0x1c6c2aa8aeb15f2 0x19c42f6838f0e82) (w 0x19d43b880c90a16 0x15bc0a14265827a 0x8741be807f040e 0x145426289d310aa)) (q (w 0x114413287191582 0x1efc33886750832 0x150c2a4853b027a 0x14241d387710462) (w 0x201a03fc0c90a16 0x150c2a68af90ff6 0x1d0438d858f05fe 0x23b4227842a827b)))) (q (q (q (w 0x17dc3ba813d113a 0x152429d83f90be2 0x14242aa83a70ee2 0x1d041a9858f0a16) (w 0xa0c00441438e36 0x157c38e42078502 0xbe452a83c7040e 0x23b4560852308b6)) (q (w 0x106409e8719110e 0xd4c0a187bf0ce2 0x8c42a1807f0b1e 0x2bac28483a70ee2) (w 0x1c6c064850b0aaa 0xb3c4c7407f8e82 0x1fe413d828b130a 0x80209ecaf90a66))) (q (q (w 0x11ac33a41438a16 0x1c640a187bf0ce2 0x150c2a681a1027a 0x14241d387710462) (w 0x6543a0850b15d6 0x5b40e581cf1032 0x1fc03180c90aaa 0xa2c00441438e36)) (q (w 0x1ffc0f188870403 0x72c0cb814306a6 0x1fc0b680631032 0x3242aa850b15d6) (w 0x16d203fc71b0e82 0xa1c09d40c98216 0x7340c486628287 0x30c1d942078396))))) (q (q (q (q (w 0x8763a083ab103e 0x31406087090dd1 0x13ba060c509047e 0x1c5410e840f07ae) (w 0x9240aa8741104e 0x2d4060897302ee 0x142403f87410ae2 0x31624f82a28183)) (q (w 0x106c28487490181 0x1d2403f88888183 0x30638d80c10a12 0x8762f8842d0bed) (w 0x15ca132c9470ced 0x17c2151c6ff07f2 0x17d2192c67107f2 0x8721bec67507f2))) (q (q (w 0x19da1d9c5ed074a 0x1dc41d983f910aa 0xf1c1eb88d70e32 0x21c04580af0782) (w 0xa8c1be80c10e82 0x20e21d9c3a700fe 0xe4c47543dd80fe 0x17dc3ba87bb0727)) (q (w 0x10ae3b883f908a2 0xf7638d874907b9 0x17dc3ba889d0725 0x28f21c9c45107f2) (w 0x2b04359885506de 0xe4e38c83930cee 0x84c13f81a10279 0x1d0438d86df01ca)))) (q (q (q (w 0xa8c1d983dd0182 0xf743b8839300fe 0xc9406083a70766 0x4f603f82a306fa) (w 0x26e20d0c7fd115d 0xc141c9c00b01ce 0x30409e871b0767 0xf0c1e9837a8183)) (q (w 0x1fe209ec741078a 0xc0c4ce43dd924e 0x11ae18183bc885b 0x11a2262c4190d61) (w 0x215a234c5430a9a 0x11ec289c3d70356 0x1d0436f83d710ae 0xb44187891c88f7))) (q (q (w 0x222c39d813c8a47 0xd4c03f82a3060a 0x4f606084970e82 0x11842c8818f0c01) (w 0x1c453d87871326 0x15be24b83370ebe 0xa1c2d7c2910275 0x273419b856f15ba)) (q (w 0xf5c40384131102 0xd4c24b88fd00fe 0x15be09e80c10e82 0x125c47e89911449) (w 0x207a300c74106a6 0x23f437e841312ce 0x182e3a08353092e 0x1c459881ab0f4d)))))) (q (q (q (q (q (w 0xd3c22d8065026a 0xf4c16983d9034e 0x23f43058601100e 0x1fc3a08353092e) (w 0x3042b7813d0016 0x15bc033860a8cc7 0x19e33187410182 0x24c0cb809713ad)) (q (w 0x4ec057821304fe 0x26541da83b900ce 0xd3c4e5845b15ba 0xf6409e807f034e) (w 0x180440383d305a6 0xd4c47e856f0c16 0x30424b87410cc6 0x1e8c17c88ec80cf))) (q (q (w 0x1c6a03fc4971306 0x19e38d8bc300ce 0x24e182888b0785 0x166204bc46b10e5) (w 0xdf40ea873907f2 0x4f609c871c8183 0x19c2f383f90c6d 0x152429d87d08773)) (q (w 0x15be1fc85f688d7 0x113c4da846b0f6a 0x18040d384270f2a 0x107c38c839f092e) (w 0x304254446b8546 0x18c00d838f088e 0x126c3ca8adb05be 0x11cc20f854d0a76)))) (q (q (q (w 0x992254c3a706fa 0xdf425483250856 0x1dc41cf82a308d6 0x1d0420987190dbe) (w 0x11ae3f6871b01e2 0x111c19b8a7d1075 0xbe404780910936 0xfe4132408f85da)) (q (w 0xc9403f821d06fa 0xe041bd83b1011e 0x1dc4440839f08d6 0x1c643a0871b0dbe) (w 0x1164100408f883e 0x1e5416f801b088e 0x143449c421d892e 0x144c20f8067043a))) (q (q (w 0x1c6c3a0808f08f6 0x8743f682a2843b 0x23c23d84970126 0x14343a4421d8e36) (w 0x6f403884470ebe 0xbe41768787066e 0xe041bd83b1000e 0x11ec2098497043a)) (q (w 0x19c440841f011e 0x103c3a0871b0dbe 0x1064234408f8e82 0x2b441c741bd88e6) (w 0x1b5425380c1089e 0xdf4239854d0a76 0x2b04271856e843b 0x87415142658e32))))) (q (q (q (q (w 0xef43f68327043b 0x107c1aa833b01e2 0x1d040478353074e 0xa8a234c71b0936) (w 0x87416f83270726 0xcec24d846906ea 0xe9c20f871506aa 0xecc3a0808f06a6)) (q (w 0x243c359421d8e36 0xdf42158677037a 0x1c6c3a0808f06a6 0xe9c3b882650e32) (w 0x6f410e8324837b 0xfe42c641bd8e32 0x97c406421d8b32 0xa440a188b10e3a))) (q (q (w 0xd5410e837d0772 0x11ec38480ff0ee2 0x1d040478353037a 0x4dc46b408f8e36) (w 0x1d04130825f0e3a 0x217c04741438772 0x293c09e41bd8e36 0x3061be87410182)) (q (w 0xc9403f86ed06f9 0x1d042098143037a 0xe7c38c87710e36 0x234c45d82a2827b) (w 0x112a0dec71b0126 0x8e62a485510472 0x155c28387ab0649 0xdf41b983bd0652)))) (q (q (q (w 0x4f419d83530e2a 0xe9c38d808f0e82 0xc9209ec7190ee2 0xca42ab85070f52) (w 0xcec38a8373077a 0x23c2a6853b081e 0x201c1be84730ee2 0x1c643a0871b027a)) (q (w 0x24e438d413d874e 0x126c3678324864f 0x50c38d853b037a 0x1aa458241bd86fa) (w 0x10ae41e88ae87f3 0x14ec19381bd0602 0x103c1cf871b0a92 0x1d0409e84130286))) (q (q (w 0xaec38e41bd8ee2 0x87407f838f0d72 0x4ec1e482a288d3 0x1c423481e700c6) (w 0x264c17687870da2 0x24c3b884130286 0x15542838aeb1102 0x103c047871b037a)) (q (w 0x232a1e4c741027a 0xdcc273859104f2 0x50c40b44698a0e 0xc9423483c906fa) (w 0x104c1cf81bd0a0e 0x4f40478067081e 0x1c520dec7710e82 0xd4c1a3c34707ca))))))) (q (q (q (q (q (q (w 0x4f438d81bd0793 0x642047c08f0e82 0x116c09c806503ce 0x23c3a083d71106) (w 0x22043ed88d6827b 0xee42a4853b073e 0x6f63a0808f07aa 0x23c38381430829)) (q (w 0xc920a1c7410e36 0x9942a4853b1042 0xdf4047874107ae 0x107c3dc844288d3) (w 0x50c234849b05b2 0x14ec13281bd064e 0xb4c38d83d70a92 0x1d0404783d307aa))) (q (q (w 0x1ebc1be41bd8ee2 0x143413283a714a2 0x19c2a1853b0ee2 0xb4c1eb8719078e) (w 0x1d0404783d307aa 0x220446b41bd837a 0x1d041ea82610286 0x1fa0a1c3b9011e)) (q (w 0x205c192407f92f2 0xfe403f837d0472 0xee4033839f1102 0xb4c38d870707ae) (w 0x1d0404783d307aa 0x1c6a033c7710286 0xe3a03fc1bd10be 0xb6c15180c5085e)))) (q (q (q (w 0x1c6c1dc854d05aa 0x23c1e983d505a6 0xdf419284510e82 0xe3c06087e8818b) (w 0xccc24f804d082a 0xed41bc80c50662 0x1fc192841b044a 0x15342a883a708e6)) (q (w 0xf5c38c83b907a6 0x1d0438d808f0e0e 0xdf40338771037a 0xf1c4194067864e) (w 0x1d0404783d70e32 0x4f40f6881080ff 0x138426e8305069e 0x1fc23884bd0a4e))) (q (q (w 0x182c38c83c708b6 0x20dc1da85430a76 0xf5c2aa888305de 0xf4c1ea82d30e0e) (w 0x106c047871b0e82 0x3060de80670a0e 0x77415182111125 0x1c7435c838f00c6)) (q (w 0x149c27084dd0182 0x11c425e8071043a 0x20dc1da830500fe 0xd3c07f82ef08b6) (w 0x150c29d860b1106 0x1c1c1eb8719078e 0xf4c1ea82d30e36 0x1dc40a18741011e))))) (q (q (q (q (w 0x19c283841b0aaa 0xf1c3e24067837a 0x1c641d3806706fa 0x19e047874107ae) (w 0x1fe168837310e5 0x23e0a2814d0889 0x1902060c1a50095 0x31631a85930d8a)) (q (w 0x27a09eca3509b5 0x50e06680d30452 0x18c20dec0670aa5 0x156434f41ed8faa) (w 0x121434942118ac2 0x156c34e421d968a 0x4142c542258ab2 0x1442d34229821e))) (q (q (w 0x99649786388473 0x194a151c9ff0cc1 0x17cc192c67f0226 0x16cc08085e8864f) (w 0x42c2d4437d8b9e 0xe9e0338400871f 0x21ba1dcc1130171 0x874332440180ce)) (q (w 0xd8420a442f968a 0x11a60ea8ac2888b 0x1a92235c49d0885 0x4141c742118422) (w 0x11c628181bc871f 0x1052239c2710c5d 0x19aa23dc361026a 0x1952253c64b0aca)))) (q (q (q (w 0x17ba254c7551592 0x230432785d5020a 0x3de03380f68a07 0x144e2f5833d0be9) (w 0x149e2b3856b0ca9 0x14ee52085631575 0x150e2fc85610be9 0x3da222c1390889)) (q (w 0x159432d45498146 0x171a2a6c74d0d4a 0xdf41c785ab022e 0x275418c81b286fb) (w 0x1784082865a8367 0x84611282108aa3 0x1712112c1010a91 0x196c34f8647134e))) (q (q (w 0x16740ae85928a93 0x12540a9865e8aa7 0x99603382648adf 0x100a07cc06701f1) (w 0x35c07c440380ce 0x16460cd81468b17 0x16a6345815d0c81 0x225a300c05501f1)) (q (w 0x19c377460b80ce 0x197e05183fa8c5f 0x198e2e3811b0b19 0x18e230cc6190d09) (w 0x22142c9467191f2 0x8a433146b18bce 0x13e427f86a08453 0x190c279864489f3)))))) (q (q (q (q (q (w 0x122c34b44f989f2 0x19c07d448b8cd6 0xe5e033839681f7 0x3f2202c0670809) (w 0x19c1cd40fd80ce 0xe76033839c8737 0xc821ccc0670731 0x19c191432180ce)) (q (w 0x198e03386c68647 0xdc2359c0671155 0x19c489437180ce 0x5e03380168d73) (w 0x2a42362c0671319 0x19c54946c780ce 0x108603384208d9f 0x2252374c067165d))) (q (q (w 0x19c44646ed80ce 0x1b2603386c88ddf 0x2ca37ec0671151 0x19c37b40b380ce) (w 0x33e03380ce8def 0x1f5a252c0670949 0x19c2c1470980ce 0x52400c81cc80cf)) (q (w 0x28ca2c1c2130492 0xfe42f347198032 0x6ac25e43f994ba 0x29e053839a8e37) (w 0x130238ec15d0fc5 0x1d060a9818910f6 0xbf23a6c2d70739 0xc82009c01d0026)))) (q (q (q (w 0x6c0bc475585fe 0x14dc16b839a8ee3 0x27c449b81c88eeb 0x1ea602780fa8f3b) (w 0x17723d5c15b0ef5 0x115454547af87ce 0x75c37a445583a6 0x1ee602a86628f63)) (q (w 0x1f16028810901f5 0x1a0a3e8c8310821 0xf6420847d58172 0x1f6e06b80f68faf) (w 0x3ea3f1c997002d 0x1b2c3f147fb809a 0x1ff61ec85dc8fc7 0x20b4294841f11bd))) (q (q (w 0x5bc24e89a904b2 0x204602c8336901b 0x15ea18bc3170829 0x126c19a8795060a) (w 0x208608985f6902f 0x2d2419c33b0809 0x255a41cc0050016 0xf442af484d88f2)) (q (w 0x14dc38484048abf 0x151e29f85470a96 0x6f2384c4870379 0x124c0de485594be) (w 0x9c413789e690af 0x2ef243bc2bd10df 0x177414b887703e2 0x44408385c10b46))))) (q (q (q (q (w 0x195c07f85f7021a 0xa142ee48219042 0x221e5c089e690ef 0x22fa445c10d0bed) (w 0x2982446c411088a 0x22341ad86ad0702 0xffc410868301fe 0xffe410868301fe)) (q (w 0xffc2d181090bed 0x158435043ff8b82 0xffc26485f6911b 0x1326418841287ff) (w 0x7c42d1810310ed 0x2f4407f82bd0bee 0x2256141886e90ef 0x1ff21ffc3ff10ee))) (q (q (w 0x195c41086830236 0x2dfa08dc5a307fe 0x4143d747fd80b2 0x46c1ff86570bee) (w 0x1a0a08dc8210d06 0x46e08d882115f6 0x46c2d1810f0bed 0x17da08dc3ff0cae)) (q (w 0x195c08d85c10216 0x2b43dc43ff87fe 0x9ae13583bc8f5f 0xa843dcc2870cad) (w 0x35c43385f69043 0x19dc2e083ff131e 0x20841c082cf0752 0x1a0c4108a8890ef)))) (q (q (q (w 0x2c4265489790ee 0x295c12d825f0c86 0x279c07882790af6 0xa2c3f68873131e) (w 0x6ac4108381059e 0x1a0c1c583890a66 0x225c2e088770236 0x6f208dc6a105a2)) (q (w 0xf5c3ea44cb8c4a 0x2b1c24384308fab 0x208614589e68863 0x195243bc0a50cc5) (w 0x126432888978f16 0x91c2ab489d893a 0x81c45387129153 0x19443b78ac7044e))) (q (q (w 0x17a415a85b3014a 0x22ae1d28658914f 0x229e15a85b3114e 0x22c627188eb0ca9) (w 0x253a45bc21314b1 0x23441cd48c193fa 0x235e08485b29197 0x94246fc9971411)) (q (w 0x2cd43018213116e 0x1b643b781611032 0x52403184d691d7 0x94410984d784fa) (w 0x1b640b0854f0a8a 0x1dbc24f819b032a 0xe9445886f091db 0x203c32c80cf03c6))))))))) (q (q (q (q (q (q (q (q (w 0x16cc1e0850b0ca2 0x394057808b04a6 0x14f401086031346 0x1dbc0b089730cae) (w 0x1942407c64d0db2 0x203c4d488ed0832 0x1b640b089730cae 0x1132407c76f0336)) (q (w 0x22426b48b18a16 0x153c2a2825304ae 0x106424f819b032a 0x1dbc0b089730cae) (w 0x26b450144d78db2 0x1dbc2a7854500c6 0xf5c1ec8b2c91db 0x394045864f0782))) (q (q (w 0x9344768603019e 0x66c0ca81550a7a 0x93636c86590ede 0x18c569818b0049) (w 0x93412882130292 0x22c4328841909ae 0x194c32b849f101e 0x1b640b08973083e)) (q (w 0x25ba126c76f0336 0x1dca26bc21304fa 0x152c05885b3074a 0x203e050864d0db2) (w 0x180a411c0e51045 0x94432c8823101e 0x93432588df09ae 0x1dbc0b089730336)))) (q (q (q (w 0x22ac3b9424d8db2 0x152c05885b30ee7 0x23ac32588df0c9a 0x203e050876f0db2) (w 0x22ae2ca80511139 0x2d8c0e681c303c2 0x22dc407860301ce 0x19340b089730bd2)) (q (w 0x1b6412688eb0c96 0x131432c480f8ede 0x237c40789a90ca2 0x266447586550c96) (w 0x25cc32b8653049a 0x93636c876f02c2 0x70c32a803f082d 0x92432d89a113e2))) (q (q (w 0x39c4a7827f12ee 0x1dbc0cd824d0db2 0x138c32c44178ca6 0x196c3298419098e) (w 0x19442a5854512ee 0x105c23682051352 0x1b643b7819b0cae 0x8542364417849a)) (q (w 0x1dbc0cd841708db 0xf3446e44178db2 0x1652262c97302de 0x13402d81dd112e) (w 0x19344fe81cd038a 0x82410985290292 0x105c12689f504a2 0x1b643b789a90ca2))))) (q (q (q (q (w 0x1e9c1af8654898f 0x65c0db86530cb2 0x278c13f85550cb6 0x180c10980e504aa) (w 0x93432b84c702da 0x1b643b789a9082e 0xd7c28486d286bf 0x76c455435f8db2)) (q (w 0x14a426b87190386 0x5b400c864d0bd2 0x1b6418d88230c06 0x23443b944c78ede) (w 0x16cc26382530a16 0x208c301816d0162 0xd7c05084c50c9a 0x1dbc2a5831b082e))) (q (q (w 0x20aa1afc24d0db2 0x65450188b105fe 0x5b440c80630042 0x1c4c325854f0a8a) (w 0x194c32b8ac706be 0x1dbc36c84c5083e 0x1f0420c89ac898f 0x6e4105850b0ca2)) (q (w 0x1b642a78545036e 0x2b1c1af87130c96 0x9343b789fd032a 0x1c4c12687a68417) (w 0x265c0cb8ac706be 0x1952369c6d90ede 0x194420c86d30f3e 0x15140ca820b132e)))) (q (q (q (w 0x194c32b86d90a9e 0x9344f1865b0c06 0x268c04388b70ede 0x1dbc26284c70c06) (w 0x2b1c557420b8db2 0x66c03081cd049e 0x192c36c876f0416 0x82e563835f0e26)) (q (w 0x9540b682130289 0x92c40c424f84ae 0x512125c2130292 0x94413f816d01ca) (w 0x93c1af864b0496 0x1b643b7820b082e 0x1c5c1ba87ec898f 0x2a0416a83370e0e))) (q (q (w 0x6fc0a280cf0c9e 0x1064128815b02da 0x131c0cb86530a52 0x93c28486590cae) (w 0x82c4d48651082e 0x9341af864b0e26 0x1b643b78ac70a7a 0x63c5848a168417)) (q (w 0x152c29e822713f6 0xe94416855504b6 0x6e415a85b30cb2 0x82c122864d114e) (w 0x1b6428586510ede 0x17a4052854b1196 0xad42d98659074a 0x82c36c850b0c9a)))))) (q (q (q (q (q (w 0x934067864e849b 0x1964285853d000e 0xad42aa86d904ea 0x232a126c76f0416) (w 0xe94126860300c6 0x193432c80a5114e 0x17a42a5850b048a 0xad42d986d90ede)) (q (w 0x28843b742458416 0x9640b6814513f2 0x91636c876f048a 0x16543b7889d0aad) (w 0x134031805b0c96 0x8f4120876f114e 0x1b6410981490416 0x82c1228241143e))) (q (q (w 0x916326876f0db2 0x89c1eb83d90539 0x2034067864f0786 0xec00286d90a7a) (w 0x1964122876f007e 0x93610582b5105a 0xec126824104fd 0x82c3b782450336)) (q (w 0x1dbc0cd884f0db2 0x906122803b0db2 0x9fc11e89a10385 0x1b6407388c112ee) (w 0x66c11382411422 0x8f6105876f048a 0x90636c820b1152 0x90c15a8aa9114d)))) (q (q (q (w 0x127410586d9047a 0x20e4411876f0482 0x8f4120849f0c9a 0x82e3b7820b056a) (w 0x236414e80ed0785 0x8f61a0832081db 0xe0429984af081d 0x26840a989f28483)) (q (w 0x1bb42ca4245933e 0x93e29e82b8849b 0x9d600680091571 0x6b214ec19b0289) (w 0x6b619a80770072 0x149c34085690c9d 0x1d6c05584a8856b 0x1455142b98a9a))) (q (q (w 0x3da1afc19d125a 0xfe41ce441787f2 0x4c3ff441985aa 0xbcc09d84128027) (w 0xae41d5854d07ae 0x149e148854c898f 0x152e55d856513f5 0x131e3ad8527098d)) (q (w 0x104c44080eb0275 0x263c395875b06a6 0xae418082d30702 0x3ae254854d098e) (w 0x53c0a681510a95 0x163c04988d30277 0x125c3ad835307ae 0x3ae2a680eb0952))))) (q (q (q (q (w 0xae616682d10761 0x1b42263c80312a9 0xa2c2a5452780e2 0x2cac15c84c708f2) (w 0x4d4207854d0952 0x6b215cc0eb0826 0x152c02e802903ea 0x11e43f6828b0276)) (q (w 0xb3c1c08453127e 0x153451280eb025e 0x104c20784a9092e 0x149c3c3413b8572) (w 0x125c09d83b105da 0x104c09a840f0952 0xad209dc75b01d6 0x3ae075835706aa))) (q (q (w 0x1d6a0d6c7510c99 0x3ac2a6813b07ae 0x4ee1c480a881d7 0xd6420380eb10e5) (w 0x10344b242b58eb6 0xad215cc75b080e 0x4f215ac2b90702 0x4f626e84db083a)) (q (w 0x4ee07582d10275 0x25c20f6c5e503d9 0x1d6c2a682b987ae 0xfa4311438981d6) (w 0x19142b2863087d3 0x15341f48388881b 0xec21c4c75b0276 0x1dd220ec2f90276)))) (q (q (q (w 0x1d3c4fa840d015a 0x61c20e80c3035a 0x109c4c98461031e 0x129c09d839f0a9a) (w 0x1d6c15a841301d6 0x1594328441d85f2 0x21342a544278d1e 0x1074213849508b2)) (q (w 0x10762a687ef056a 0x109c29c87e90819 0x152c0fa80eb16ea 0x5c2a687ef0346) (w 0x13040e7853d0932 0xad420e84b7092a 0x28407d874e881b 0x104c07f840d04ae))) (q (q (w 0x2dd40c481810aaa 0x68c2a581f501d6 0x13042a687ef0eb6 0x107425b8499002e) (w 0x1d3a12bc53d056a 0x29c40da440d8c26 0x95c2b28a8d0c42 0x5c2a581f50312)) (q (w 0x125424c81cf0346 0x1fbc20e84b70982 0x1534075853d0a72 0x1d3a12bc389056a) (w 0x107607584a700aa 0x104c07f853d0819 0x22042e181ad056a 0x95c23b875b083a))))))) (q (q (q (q (q (q (w 0x107629e80170a9a 0x15942d989e50819 0x3ac29e8017083a 0x220415a841301fe) (w 0x153412b8477035a 0x2a3c21342b58eb6 0x88409e836f150a 0x1e1c0f1854b09d2)) (q (w 0xb4c0d682b50932 0x14dc12b847908ee 0x129c2a6813b073e 0x15341eb838901d6) (w 0x11ac00b413b8eb6 0x4ee09d84a8835b 0x1652110c7031615 0x162a12bc5a50aca))) (q (q (w 0x88429e874f01fe 0x12a42a6813b0eb6 0xe263aa83c2856b 0x102c19d8539056a) (w 0x12a42a6813b0442 0x4ec3ad897f0eb6 0xd944bf42b58a9a 0x1d3c15a805104ae)) (q (w 0x12a409d854d0eb6 0x1dac085864e8277 0x4ec07584a684af 0x4ee02780f881d7) (w 0x6f215aca1d0379 0xad400b440b81d6 0x107628f81bc881b 0x72a213cac50415)))) (q (q (q (w 0x122433f44538ff6 0x11ae085890888c3 0x6f2253cb8d0c95 0x4142e844a98ab6) (w 0x131e21381bc896f 0x1b840de452781d6 0x16dc08085ec8a6f 0xaf414285d304e2)) (q (w 0xa0c140860703e2 0x193229ccb1b01fe 0x16642f6810f050a 0x40c2f6454b8a72) (w 0x14e42cc854b0ba6 0x29d445f8a768a73 0x153602680f88a97 0x12fa037c06f1715))) (q (q (w 0x100a2adc459092a 0x741704565868a 0xa041418606803b 0x163e28e81bc85c3) (w 0x147425445998902 0x19e42b085368953 0x57c339851d0902 0x7122dbc2870cf6)) (q (w 0x5ea2e9c1c90ee2 0x74c235417b8036 0x181e243877a8bcb 0xcd419b830112b5) (w 0x24410d46218696 0x11ee1d5847a8da3 0x2062369cafb0e1a 0x214c16946d982e2))))) (q (q (q (q (w 0x2c1c09c886b00fe 0x12a624084a88e07 0x247a0afc28702bd 0x14e4157470d893e) (w 0x16dc0758a830c9a 0x22bc18988fc8e2f 0x1c9c38b474f8a66 0xcb422345b78b6e)) (q (w 0x3aa196c1cb14ce 0xbac00e4717850e 0x5942ad81cb088e 0x12e200ec49908b2) (w 0x4ac2a542eb8932 0x1c9e12f88788a97 0x148a3a8c48d0379 0x1f2a3adc47d10f6))) (q (q (w 0x2a0c3b7c0eb0a72 0x19323b8c2870c9a 0x14743a8476f8ede 0x19cc574858e8ee7) (w 0x2b5437082e108b2 0x16dc33a87710cf6 0x16dc33a80990ede 0x28a43b9861e8133)) (q (w 0x1b843b9867285c3 0x163e3b8867b15aa 0x79c326829f0cf1 0x16dc33a86370a72) (w 0x19ec56a82e1039e 0xb8633986e10ee2 0xa9631b82a50b1d 0x83c2aa8a271741)))) (q (q (q (w 0x1dc404c82ea8b1f 0x187c17085b70cea 0x3143184099854a 0xa962ac8a46818b) (w 0xb8616988310151 0xf1443883791291 0xd2a2dbc50712f6 0x23403284db071a)) (q (w 0x16dc1db81750296 0x126c19883390a0e 0x21c4498836c80cb 0x19402e801b0e0e) (w 0x126c19883110672 0x2afc13f40658a0e 0x1401e803b02ea 0x141c24d833900ca))) (q (q (w 0x2362ae86fc80cb 0x1554283841f088d 0xe36155840a82eb 0xc32205c48f0379) (w 0x136e19a833705da 0x157629e80a50f89 0x19d22dbc85101d5 0x142c39446138c26)) (q (w 0x18de073857c8c3f 0x584145828f1725 0x1ca63bf81bc8dfb 0x13c4284831f084e) (w 0x89c140825501d6 0x1bf40b085291726 0x1554502452982de 0x9523b7c19f0346)))))) (q (q (q (q (q (w 0x109c082876f1532 0x1bf434f82790bea 0xa342ed82830caa 0x13ec394476f8a52) (w 0x1dbc4278427063e 0x14a4141819f01d6 0x2d8a18fc6fd02de 0x27d4294c1cd0076)) (q (w 0x66c005831f1092 0x1dbe20e86928dfb 0x1a6c23f849d09f6 0x282c0d18b928ee3) (w 0x1dc43bac227038a 0x1dee14382108ee3 0x21243b8879f81d6 0x1bf637e819b063e))) (q (q (w 0x1f1629e80b3084d 0x1dec05946fd8dfa 0x1a4c3bf841c8ef7 0x21244d484fb0d36) (w 0x1dec07587c5063e 0x1a4c217841c89f7 0x1f1434d820700c6 0x1bf4109857d0412)) (q (w 0x2f4c27d877b01d6 0x1dba20ec31f1092 0x1a6c5e9841d08fe 0x3ac3e2831f1092) (w 0x1e7c367441d8ef6 0x19d43e288490d36 0x187c3bf8693063e 0x9b45c9431f883a)))) (q (q (q (w 0x9a4293441d84ce 0xdbc4a2867489f7 0x13ec28f869b09be 0x91c24e884112fa) (w 0x8fc2fa86930d3a 0x1fec103423f863e 0x42c21380a1047e 0x9a432a85bf0bea)) (q (w 0x184a11fc31f0486 0x8fc23f8207009a 0x19542fa84270216 0xc7c1218b9304d2) (w 0x3ea11fc41d0b7e 0x8fa123c4270216 0x1f843b8423f844e 0xa0c3ba828f084e))) (q (q (w 0x90c11f81970f3e 0xec2be423f863e 0x94c2aa81cd0e32 0x18da20ec23f063e) (w 0x22dc13f841d02da 0x2f4c263441d863e 0x1a6c349851f08fe 0x107410a877b01d6)) (q (w 0x17d408786f4898f 0x27ac2d080eb0caa 0x7142c18057039e 0x82412484c7039a) (w 0x92618f88b7083a 0x3ac2ab850b0e51 0x66c262441d884e 0xa043c08274898b))))) (q (q (q (q (w 0x147c5e98197083a 0xc7c11f84c50d36 0x195220ec2490d26 0x2bc3bd85bf048e) (w 0x107402680190afa 0xc7c0cd85f50142 0x135c12940af8492 0x2bc2aa849f0382)) (q (w 0xc7c124819b098a 0x41407b40af847e 0x2bec23d881e8383 0x4142ef423f95ce) (w 0xffc05b42478cb2 0xf02124c6430bee 0xc7e2668253908a 0x10760d5853110f5))) (q (q (w 0x11e60a984790ef9 0x253216ec2dd088d 0xe9405344c783c6 0x11a60278468814f) (w 0x19da26bc3a1074d 0x2b41ce44fb815a 0x14c62ac86a08a4f 0x12a2c1c2a70251)) (q (w 0x184e03d807d006a 0x14f42c180b30c85 0x39441d861a8c6f 0x58c0e346778016) (w 0x2c458741c780b6 0x1c6655b84ac8dfb 0x1dbe2a285350561 0x1dc60ab81551041)))) (q (q (q (w 0x24f23bac25d0fd5 0x74c2a085450b16 0x15a408787b08efb 0x1e7e0ee88928f03) (w 0x6ca3d8c6b50379 0x95c2f741b3884e 0x170212bc76b0b72 0x82a3b5c5c50a36)) (q (w 0x82e07581bd0542 0xa8600280e71185 0x6f23e5c8150415 0x13d436447e989e6) (w 0x60c11389d68d93 0x4e40f282bc8fd7 0x203626183b29007 0x10a407c0050085))) (q (q (w 0x10624f80410ece 0x2cc021c15f084d 0x6f40afc53d084e 0xce41858336903f) (w 0x1a9c30385ee9047 0x156430a46078d02 0x1a8a415cabb0d4f 0x1d5c05945318a62)) (q (w 0xa6414a853a905b 0xd4c15b42999776 0x20ee2ac866a8a77 0xa1c416484d8166) (w 0xa043538bce905b 0x1d6e3ad8b308d4f 0x20b40988137109a 0x19b2426c77b03e6)))))))) (q (q (q (q (q (q (w 0x20ac0f9884d0eb6 0x20b409881370166 0xa0c14082870ef6 0xa6429d8a068eb7) (w 0x2eec14186a7052a 0xa563bd80b30eb6 0x289c26c88271529 0xa5428482150e76)) (q (w 0xa3c27742958ef6 0x1a9e28482150533 0x63c277852d0981 0x1d6e28484d90312) (w 0x61c260852d1025 0x281c3ad89730c52 0x296c4a5858f0d4e 0x289c413884709b2))) (q (q (w 0x1cec24b82150a12 0x163c5138298830f 0xa6639d8509042a 0x57c09189050cd5) (w 0xa5432581870cc2 0x1ca0c3c73b092e 0xdc022859701da 0x17ac4278b19125a)) (q (w 0x18a45b9818501ce 0x16d413682c112e6 0x192c14c8a07030e 0x289c00b858f0ae2) (w 0x1cec52d894b092e 0x142414a80eb02be 0x8442440ed842a 0x6c5e341878046)))) (q (q (q (w 0x14b60cf88b68533 0x7062e881c10bd5 0x17a2064c0c90bd5 0x15c615780f781ee) (w 0x163e427819f0fd5 0x22c2968acd10d1 0x962314c00b116e 0x85428482550b1e)) (q (w 0x210421f88888b1f 0x18a412c858f114a 0x18a610a8509000e 0x85412c89530e75) (w 0xa3c3d646a78a12 0x60c26c822b0012 0x142410a825904aa 0x8ac07381448457))) (q (q (w 0x9642c7873b0c52 0x8ae10a85090d4e 0x35c0af81c10c95 0xa3c10a828d165a) (w 0x23220e0c29502ae 0x127c24d841b0e22 0x54c05085090382 0x5da0e0c28f042a)) (q (w 0x8bc5898a191556 0x1bd20bbc50902aa 0x5c2c281d3020a 0x15cc302849f01c6) (w 0x3ac0af86030afa 0x3b40738629052a 0x211415042598e76 0x13644eb80b504da))))) (q (q (q (q (w 0x51c0cd841b0942 0x18a42848259109e 0x5dc076822b0382 0xab212cc2150e76) (w 0x192c50381d302d2 0x127424d80170cce 0x3ac0af817704b2 0x8ac0e08215052a)) (q (w 0x192a0e0c0ed0e76 0x3ac0af86671536 0x19e212cc25b052a 0x1932150c8790732) (w 0xa842f485b310ce 0xccc38a86db14da 0xdbc07183bb06fa 0x1edc434882701ae))) (q (q (w 0x5c12c849b0836 0x854284829502be 0x96c14c8187000a 0x21e433541879206) (w 0x1c4c2f585b50216 0x96c0c381af093e 0x57c0e089030162 0x28439d80ed052a)) (q (w 0x4142f940ed8456 0x7062a28bae830f 0x1afa115c3df1315 0xca420786830742) (w 0x9c09d85a284b3 0x2c41ff854501a2 0x2a2c12d82630b82 0x5b43f9413b87fe)))) (q (q (q (w 0x96409d801700c6 0x1fb406b857b1706 0xe141c5898f0fce 0x1a6c45784e10722) (w 0x2ce411583b30a8a 0x1a8418d82951476 0x4ee5e1868d059e 0x188c439838512e1)) (q (w 0xa860f189e684b3 0xf0a156c27b1409 0x59413d81cb0656 0x12642ad84c7003a) (w 0x18c4b7432983c6 0x33c13d81cb000e 0x143435b899902c2 0x126420f85350652))) (q (q (w 0x14321c2ca5b03c6 0xca652d841f0652 0x1a0c055881b0a75 0x5841c283070e1a) (w 0x1a841e183290d6e 0xab414882870c46 0x2ce414789e703c6 0xab659c828b0932)) (q (w 0xa2c14782a10fb9 0xa8659c82ad0932 0x25bc06b86011705 0x1c002854516ce) (w 0xe1c13c898e855b 0x116c169811b01a2 0xac05882510326 0x14d4404432984da)))))) (q (q (q (q (q (w 0x20cc34143858a7e 0x98c1c28b09097e 0xab4115832914c6 0x2cc23c8a3b1042) (w 0x5c59c85351296 0x2082115c5450542 0x252c115847902ce 0x59c194422b9672)) (q (w 0x1a0c2e0882107d2 0x11e451d83a1074a 0x155c4a580b30f7e 0x5c59c85350456) (w 0x1a8411885450542 0x2d9c19d83f68457 0x168c055840f009e 0xa8400b86d31102))) (q (q (w 0xca659c83d70a8a 0xecc06b89bb0299 0x298c0e08b6710ce 0xa8400b8b830652) (w 0x2ce44a5868d0a8a 0x11e434183e91042 0x155c4a580cf0f7e 0x8c435083ff0456)) (q (w 0x286a0e0cb390a6a 0x1e1c52a422b962e 0x2c7451d438585a6 0x151459c8535050e) (w 0x1a841ff81c10c86 0x151431786428383 0x21dc51d438b87fe 0xe2c11880b30f7e)))) (q (q (q (w 0xe2e1ff85350aae 0x168c0f781f51041 0x2ce41c581ef809e 0xa840e08545002e) (w 0x5c0f78b388717 0x7be15081c10a8a 0x155c1248a6f0f69 0x73c2a280170a82)) (q (w 0x190c0f782a10382 0x288c1d0868283df 0x27a1c8c3c707ae 0x4fc06980cb0236) (w 0x62c0c480070162 0x20843b880cf03ea 0x188c0d183290d06 0x1a343508a3b0722))) (q (q (w 0x155c05987bf0522 0x17040f782311296 0x2ce434a85350716 0x7041ff8545002e) (w 0x15ea08dc5f70542 0x2b41fd41c181ce 0x188c432826a83df 0x25c2194c5410e56)) (q (w 0xe2e16682cf0722 0xffc34a8b390652 0xa8400b8b8300aa 0x2e6c16b86a10a8a) (w 0x1254346849716ce 0xe2c59c43298236 0x46c24b83ff0d2a 0x33a1c5cb9b0d42))))) (q (q (q (q (w 0x12bc2078683055a 0x96405b85330c86 0x2e6c194838b0e56 0x12541ff8b390a6a) (w 0x125c5b38b8300aa 0x151415080170236 0x2b404c411b8d42 0xf041c886a08543)) (q (w 0x35c1ff86951672 0x6bc1ff89690bc6 0xab61188099059e 0xca616782cd07b9) (w 0x1a0a1c5c2310131 0x25bc15c80d707ea 0x141ff8b39093e 0x15141568017059a))) (q (q (w 0xb3c003838b015a 0x25ba1f4c55707bb 0x142a2831b1792 0x205c5b343f5800e) (w 0x1a0c17a804d07ea 0xf5c0b882dd0492 0xf741f483290a1a 0xab400b838b015a)) (q (w 0x2ce420f85450462 0x8c600383ff0236 0x22c40e7833b0e31 0x18c24f81cb066e) (w 0xab62a0853502da 0xffc34a83911671 0x1a6a16ec6a11736 0x5a194c11b1682)))) (q (q (q (w 0x25c416d8329055a 0x14d40598a3b05ba 0x46c34d841f0a8a 0x190c16782cd07fe) (w 0x2182118c5f70462 0xa1c51d825f07fe 0xab632186a11672 0xa3c13d88d513cd)) (q (w 0x4ee09d8b9a859f 0x2ce4395811b05a6 0x2ce4118872b1316 0x1fbc1674329855a) (w 0xbfc5c188ef0b46 0xb444b78523123a 0x1c002811b0d36 0x2d9c59c82310e56))) (w 0x68443942cf8652 0x8c439580070236 0x68616783291672 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,8295720949409932432608761187901454),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,72846340893923491622494343),(11,11677450286),(14,72846304045470238884880553),(32,62568663461603193958523014),(33,1491007),(36,544755278406032920444406988938),(50,601708682713170795202264613038),(51,7453178230496528367648),(52,113261375783055),(53,12215058583),(55,537329149327595157081480634511),(60,596739995343826685928989139083),(63,133605428469966),(64,8154433759264942268552),(70,563003285641101341),(71,609139043659274607855133606022),(73,1071977671553573003),(75,120960373604491),(76,1491030),(83,4464643538427195088921),(84,990911229328998604),(85,1139543211977146575),(87,131953677688944),(89,12953510016),(91,391843406298734606),(92,508960090381475872),(94,648576623611994127),(96,918831641232777354),(98,72543150100227312495427638),(100,927825091357057057),(103,8486326506314072531041),(108,111064097464474),(110,132505043869835),(117,1572993),(118,16308953166),(120,120960373612683),(122,1080949682677350433),(123,7083837988767627690006),(124,279240771163602958),(125,279240771163570190),(126,279240221072211982),(138,85772108693537),(140,85772108308513),(141,133057081204850),(142,15033966622),(148,516126),(157,599235522680827703766226526322),(158,134156727763122),(160,123154966519841),(161,534854175943384603354314457224),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,92918531571846),(167,95117554827398),(168,99515601338502),(172,16443400371),(175,63),(186,1112516666813104294),(187,8966194080751245738118),(188,1035927981128999046),(189,1035927981531652239),(190,13282196230454150496295),(191,1135030259722166361),(195,58278478618653),(200,1071962825998852264),(204,8892393616749014556841),(206,95669055742090),(208,1089967326151794802),(211,9298244511517264969932),(212,869296444452053046),(214,74357498236005667500965934),(217,72543150100206419492331562),(222,576527830432464958),(224,1089956331773804658),(227,71937580309207786277970055),(236,126454307086364),(245,58337312421501896609693729),(246,105565331324985),(247,26297051441435247280128031),(252,626470506182366823995866988688),(253,8855301948225745174700),(254,16912490526),(255,1080969475564880016),(256,139099765014663),(259,8781483443984602022030),(261,864758206584176687),(264,16913399937),(269,1089971177462849682),(270,131955220668495),(271,174245177351918909838624457204208132227138),(272,1139543211977146528),(273,116560246309013),(274,2287643980163866378265),(276,85771571175457),(277,72846562295386971605172393),(278,134156727763127),(280,1089981619802955890),(281,74357719596934552620556423),(284,9297807599670978142223),(286,4169459600053044912142),(287,1013423726350508177),(288,626471413245806039027383181523),(290,5111642644108036047927687804731526),(291,864776898415435807),(292,1089971173032910862),(293,74658807137507017137406090),(294,475412499329965980320822190102),(295,76169927378906323197329440),(297,16443392154),(299,123158188458017),(300,9335156016262820888782),(306,67706561089789893955813438),(309,66498668206754957038444558),(314,8781460923237484789902),(330,12953509966),(332,133602944868487),(334,788223954242388102),(335,544971292731113504),(336,100059249369111),(337,1008919579114192929),(338,869294792298668086),(342,133053121781874),(346,8486078801736825815087),(347,139103322112160),(348,9335142496116143669452),(352,1107986124989735047),(357,14499591248083033849922),(366,133055739027570),(368,1013429226996072648),(371,123155772473377),(373,1135039612819210415),(390,121510599155912),(395,72846562295391919675932832),(396,1080969473349263407),(399,135806129692826),(400,495439944778072078),(401,495439944778039310),(402,1008911876761067551),(403,123158188081185),(406,4888650044064973364520012540666022),(419,9335147007962980688079),(420,119309226336310),(421,116562259992721),(423,1135039611141693582),(429,123709286916241),(430,132505379938449),(431,8781686120811173609643),(433,1085494517279621265),(440,508960090112655377),(443,8264843959342521901081),(446,105563586494497),(450,72846562295391370188783792),(452,8117261007253326651406),(454,549504033107746878),(455,702645109115854879),(457,16242000011),(459,531473140380483654),(460,531473140380483606),(461,531473140380385302),(462,531472590289027094),(465,123155503587415),(467,576514084792107040),(471,15034163352),(473,16242040971),(476,4169401060405050613791),(484,1139544311488717007),(486,116009685147786),(487,123314123386407213708361757),(493,139104530219221),(496,14832697501),(498,9335147007962980720844),(499,123705595469969),(504,72540271980260367356133393),(505,508960090113040416),(507,463918595744325646),(508,12215058455),(509,2914864812663677116438),(511,16241279009),(512,4612235522460495913022),(513,576514084792041504),(514,576514084523606048),(516,8892402596457726746766),(517,4722915986902283313214),(518,8486285970618488635454),(523,6715299424060645302298),(524,7342623880039386243154),(525,1884387),(526,1941725),(527,1982691),(528,4612217506412920422462),(530,3579060199205053390874),(531,1572927),(533,5132043907441176526704564937359416),(534,14765629579),(535,16107815023),(536,508932599234945041),(541,128106460790951),(546,1013428676904624273),(548,100617327558790),(549,9076838535089926774950),(553,589312657893012111959164968982),(554,294663884419202946561789394975),(560,123152752238688),(564,4169428061659701960721),(565,4722659247085215539225),(566,133602945089675),(567,1040437628540108969),(568,4722915982504236662839),(569,869290946692645017),(573,123708548259985),(581,13825409135),(594,21270122678718304475071195484671901728),(595,927847088569040953),(596,563014832191529022),(603,7600761162795520892959),(604,1135039613222322352),(610,8965946382771337650327),(611,1085494515534741673),(612,123709018407072),(613,73148498165486801895964734),(619,4722911471757045719072),(621,8781645593914367402126),(626,1139545961964257461),(631,9298267032263778009266),(636,16241836151),(637,1089933785677684759),(641,123158188490785),(649,1080977166776803358),(657,133056813564109),(658,563016481593237611),(659,4353823459647710224415),(660,73148793525087555235758219),(662,100616925012115),(664,138554706501746),(667,819725509113790526),(668,704545),(669,1139543211977072800),(673,16107184158),(675,299617459219596615550576746528),(676,623994322433377999307495825440),(677,132506251927705),(678,644048833722179610),(680,9298023790048297885727),(681,8486322008206566809616),(685,1085494517749383337),(686,4759651827617435426833),(687,4612235521360111607837),(690,4722875442960026304529),(694,8855364996965891448886),(695,1135039612752101545),(696,58033161987239035401355286),(697,80273610948638),(698,1022413884181561479),(699,1035908187906162790),(700,819725505287946270),(701,1089951383434608754),(702,1080944184179867760),(703,123705796829338),(705,516151),(706,702641815480746012),(707,80273610948728),(709,698092029250625550),(711,133602944958614),(712,96218744242310),(716,4722929497701836742718),(724,8855473083357954695207),(726,131956428636249),(727,1139516269646774416),(731,101166680899713),(740,80273610948714),(741,4612194984014454849553),(745,71939572589096243238879400),(753,391843406298734618),(754,38689795484593007452479513),(766,6789226075724599992467),(769,864771402066083904),(771,594278925122996459962341048334),(772,1008886590141939808),(773,2914878315216154837009),(774,396364600662482975),(775,126456723005504),(776,436896997308817433),(777,515044718053547161499015979144),(778,1135006073687965820),(780,123153355907105),(781,115462546604170),(782,98967590600871),(783,1040432131183337622),(784,8781690627161794420878),(785,1139543762806735053),(786,133056342933615),(787,15436726383),(788,133606703292563),(790,1071971074416402571),(795,133053859905599),(815,23878572581377886361215001),(817,292751570045681678),(823,138553901154415),(824,1008906376451637281),(827,13825851539),(852,83568722632727),(853,508960089509019718),(854,14832836817),(855,1071970524325290126),(856,55011437810577314846867482),(857,436899747295928352),(858,131956831797359),(860,4722915982503162921015),(861,1035951067181686880),(862,38689795484596856347164689),(864,38690090632502035163119641),(865,436897547735801887),(866,576523981403512894),(867,544988887132012576),(868,4722915988552222040126),(869,576522879072854048),(870,65289853522526062416937096),(871,4722884457307113709630),(872,1089987120515678387),(873,139103321661585),(874,563012083009585200),(875,4464621008333423632416),(876,1040445325121503367),(877,1884279),(878,131956831281259),(879,133056008151245),(880,1491063),(881,15436529783),(882,927841582420713487),(883,133602676392070),(884,4722884455656503885871),(885,869295894494912657),(886,2914864804417272725521),(887,4722915988552020713534),(888,995401079087431744),(889,123709823385754),(891,69519986919872166273949793),(892,106115288473724),(893,1013424278857842841),(894,824242854582894678),(895,80273610948694),(896,1085473625417785504),(897,1094498419274686609),(898,1134987379708313724),(899,123709890896079),(900,4722915986902954262575),(901,1139534414675706009),(903,139102114128026),(906,123709286916303),(907,2072705),(909,1085498366040080557),(910,4353895502396998934550),(911,113261912449102),(912,7986405406),(913,12214788126),(914,819735405792378934),(915,544971293200932896),(916,8855473053671812415550),(917,16980353224),(918,123157516853302),(919,1008911881861857337),(920,9298028306845622304814),(921,8117513196186397573151),(922,68727597850716),(923,974878),(924,1080943078694838302),(925,16309403831),(926,120960171851915),(927,15435948062),(928,76171219011321789555351721),(929,133053792837696),(930,105565331054656),(931,123157517099104),(932,16510476463),(933,4464621008332886638617),(934,4353895519991332724758),(935,76473561182728033450819791),(936,4722915986902551609391),(937,9298172437973059895374),(938,914291202865094670),(939,16913268865),(940,16107962497),(942,9076883578782177681577),(943,71938761044959085263454342),(944,819754099772031030),(945,16107036702),(946,4612231017210057261081),(947,1040432130981970062),(948,13825335326),(949,1135040157205880856),(950,927847083804196911),(951,67624327577632),(953,4722929497701433720879),(954,4353724365611158724633),(955,1071953480082661515),(956,4464503914743112024095),(957,16107708599),(958,440743832623805448186019176462),(959,16108011631),(960,62126769299473),(961,16242229367),(962,1107986675685073043),(964,16107552879),(965,4169428079254035374094),(966,123152752181295),(967,123156980162656),(968,1080987070167130256),(969,1035941169831927838),(970,1040445877024571527),(971,10335445067),(972,8892402616801443791046),(973,72846562344937562824073415),(974,596759038619039029267589882026),(975,8892141389879100956840),(976,11946811531),(977,76171219038348335122047176),(978,1013416030842986649),(979,76171219038348332974309544),(980,2287607951916737413137),(981,6161707942969434431502),(983,26297051454946046162239519),(984,72544035462848368971006014),(985,1071970524056371281),(986,135797337276502),(988,139104462192704),(989,138546317778974),(990,105560230273079),(992,8781686120813052412038),(993,6604465837232600956950),(994,1499199),(995,8781587041617827709063),(996,4464503913093844484121),(997,927847084542836783),(998,9298167931629888307354),(999,797207507151339552),(1000,123709555277984),(1001,4888650045273050160951217225138208),(1002,626470808044463457229750263840),(1003,123709554950301),(1004,139102114128051),(1005,698092029250625558),(1006,1139543212849602736),(1007,132505379938511),(1008,1135040712800657583),(1009,69822218167598691608150048),(1010,864757652734271518),(1011,139102315430088),(1012,4722915988552356315198),(1014,14765670547),(1016,130853629173902),(1018,932341341543014542),(1019,8781438400290404548747),(1020,1139543762471190740),(1021,644048833722179606),(1022,62871780292669494613074056),(1023,1085481323139809415),(1024,8781438401940410212494),(1025,1013416031379906705),(1026,123709555335328),(1027,1085491220020134095),(1029,97868213076106),(1030,13892673651),(1031,1071983169044177035),(1032,8781587041620981850251),(1033,1135040709109670057),(1034,13825335343),(1036,932341341542989959),(1038,589312355476981717459817447456),(1039,70376932425838),(1041,1071970524526592142),(1042,124806650757288),(1043,1108019114164265138),(1044,133605830877365),(1045,1135006073687965825),(1046,15033966775),(1047,14094540954),(1048,15101305032),(1050,7674777890846848172167),(1051,1085491219147604166),(1052,10201784459),(1053,113258355728462),(1054,9039481123398356762680),(1055,106115020226720),(1056,16040878255),(1057,16913440980),(1058,2007261),(1059,132506252378321),(1060,133602945056918),(1061,123708816752792),(1063,133602945089690),(1065,123709823721632),(1066,1089941486756020286),(1067,4722915986900672561199),(1068,954875282531164297),(1069,4353868498943659786262),(1070,1108019114164265114),(1071,16309346511),(1072,67624327643168),(1073,6715263390866586460175),(1076,133605831098551),(1078,106114416205992),(1079,8929093428119875035250),(1080,9076870067984033980582),(1081,120960373604556),(1082,4612230989720588836896),(1084,544971293200941088),(1085,138554371711148),(1086,133602072543379),(1087,563012083009732682),(1088,123709622419609),(1089,9298244511517265076432),(1090,2914864804417272758289),(1091,40212879281571180919325734689263722610),(1093,1089933788496273433),(1094,133049564938353),(1095,8892285520462151549097),(1096,134156727894199),(1097,98968060395688),(1098,1089977225112133746),(1100,133053122240658),(1101,1089971176791556242),(1103,73148276912643758413807648),(1104,9298253493974353764530),(1105,69520577260728968090386566),(1110,1013423726149181585),(1111,1139544862251253964),(1113,74660061741312600339505294),(1114,1139544862318362829),(1115,100616723685523),(1116,553978492052824093),(1117,1071971074416656519),(1118,4722911482202070376473),(1119,123709890822301),(1122,12148097178),(1123,623996137777678498835893469358),(1126,9298023790046486437952),(1127,8781442908838773792903),(1130,788223404620783751),(1131,7084234306634415071249),(1133,4543735175809403536546901261418632),(1136,8781582535272575656075),(1137,131953610055734),(1138,8302025744398559740056),(1139,4722659250934043090969),(1140,4722911454162845933593),(1143,508950193568473105),(1144,4722803380417313636369),(1145,14094516363),(1146,55616380669045303061651592),(1147,1013430876330262673),(1149,1013424278790733976),(1150,1071983169111711949),(1151,16309403879),(1152,14765604891),(1153,133603012305031),(1154,544971293200744473),(1155,106114214731921),(1156,4722659247085215547417),(1157,9298244511517197738153),(1158,76473450493251992415740104),(1160,819708462119526429),(1162,698105774689484831),(1163,819708462119526425),(1164,1139544309810544779),(1165,4464404830053214715921),(1168,4722911454162845958169),(1169,16510673103),(1170,869294794916208694),(1171,16108069068),(1172,123709018054801),(1174,95669055742095),(1176,16309428455),(1178,3210012709046735552537),(1180,16510755023),(1181,3210012722241076453390),(1185,8116959251233207746591),(1189,16175128759),(1190,1040428282691272873),(1191,100616723824797),(1192,1085498367919333552),(1196,1089971177127100555),(1198,1035908187906162799),(1199,9076870067985174831270),(1200,139104664240282),(1201,1139508573937811594),(1202,1085491220020101280),(1205,1135039612752363721),(1206,139100503261331),(1207,1089984369857282186),(1209,133603012305062),(1210,7084207325725359611937),(1211,16979918987),(1214,131956831346800),(1215,139103322177744),(1216,9335092949373081411738),(1219,85771571437601),(1221,133055672606925),(1223,139102315413658),(1225,76473450493251992684200136),(1227,15503646895),(1228,1085468127255675049),(1229,98967590600810),(1231,1135012671227527324),(1234,1071970524324905102),(1235,4169256924873861890073),(1236,1040432681274695830),(1237,8781438389294415822982),(1239,563016481593106461),(1240,3837386685927263756335),(1242,9076870067985174356103),(1243,4169459592354651783182),(1246,133055739748498),(1247,1108019665061068978),(1248,8486511180284925698087),(1250,1139544310079357082),(1251,1013431426220679325),(1252,1013428677307007133),(1254,126458401448070),(1258,113259361722383),(1259,98967590625448),(1260,8781460923787441963176),(1262,544983389170819097),(1263,396364601467789343),(1264,123158188392481),(1268,869293696008708231),(1269,7121253958802984001682),(1270,98967590600734),(1271,12953387038),(1272,1085464278964977830),(1275,8781442908838840983698),(1280,9298244508214971719852),(1282,1071953480082866331),(1284,1035933472713662528),(1285,1071958427885191337),(1288,833262149740863630),(1289,1080977169931051089),(1292,1099011915781652655),(1294,15435948079),(1299,16175194339),(1301,7600878270131204579382),(1302,435806883542358030672054009992),(1303,1085466478122491934),(1304,106114751783059),(1308,83566574952471),(1309,133053792870464),(1311,1035933474257379361),(1312,1008905284121591904),(1313,71937727887666722817318942),(1314,788210208870621214),(1316,4722875446807511826479),(1317,932325396946477086),(1318,15436013598),(1319,4464621031976145002543),(1320,1135039612752502985),(1321,8892393607402695819432),(1322,1085491220020134100),(1325,16510754991),(1326,100065758928919),(1327,1982583),(1328,14765670557),(1329,133051108515864),(1330,1013423729169260689),(1331,1085495067505451184),(1332,819738701038542902),(1333,131957033410728),(1334,15033630809),(1335,33249260316405857410867214),(1336,1035927977906790439),(1338,1085491218744606873),(1339,1085491220019675289),(1340,1071984816164249742),(1346,16309346479),(1347,14094123101),(1349,508942495779250208),(1350,927820696128970767),(1355,1135030261869674529),(1357,4722875425365827190831),(1358,299617156619161784526542594073),(1359,4722659250934043107357),(1360,9298194954321929101383),(1362,7084252339176946802713),(1363,4722659250934043107353),(1368,8265069165717538734161),(1369,932341339932188702),(1370,936862533691826311),(1373,98967590600824),(1374,1071970521103581323),(1377,463901001410535438),(1381,1013431426757140633),(1383,355820107844632593),(1385,8781442908838773768327),(1387,5313238812259133022239),(1388,16309256339),(1389,1040445877024596103),(1391,8781582520977380950155),(1392,8892402616801443790983),(1394,8781582535271031980167),(1395,1013428677307007121),(1397,1071983170252562637),(1398,1013423729303625881),(1399,1013429227197423769),(1401,1139543761732501657),(1402,4169256928722756698144),(1403,1013430876934668495),(1405,123709823328401),(1406,138553498493024),(1407,132506252452049),(1408,9076883581533171556518),(1409,1085491220019650705),(1411,1013430876330533009),(1412,8892402627797768069296),(1414,9298253512116161364118),(1416,1085497268072161425),(1417,135252212621478),(1418,1013430876397731993),(1420,576496489585696785),(1422,4722911454162846146592),(1423,133054732320879),(1424,819740898450939932),(1425,6752197464743073595422),(1426,3210089283434741751825),(1427,4464643554371925901368),(1428,3209981192645638348817),(1433,6715092272221681606670),(1434,932341341543014539),(1435,62871559003796005113151628),(1436,16913416315),(1437,391843957598208031),(1438,3210089283435748392991),(1439,517972787932512298),(1440,62126769430560),(1441,644062579161038879),(1443,126457662529583),(1444,355810211233259542),(1445,4612194984014454841361),(1446,1135007169910759478),(1447,138548666654744),(1448,67706560945655459191447566),(1449,126456051982423),(1450,1071952930192629902),(1451,72542264228618128427761696),(1452,62266763768837797078106144),(1454,554652149037737515406745403423),(1456,139103254675552),(1458,1085466478256726161),(1459,133054732394574),(1460,554652147266809547535935602719),(1461,131955220668463),(1462,819734301381173264),(1468,3579064710501933244433),(1469,436884901741330463),(1473,16241352734),(1474,1022417731935420554),(1475,138554572234864),(1476,11275575326),(1478,927841584031473721),(1479,810742502202245148),(1480,576496489652936736),(1484,126456051982451),(1486,98967590600823),(1489,16912441374),(1490,131949382230128),(1492,83569393803297),(1493,131953610121328),(1497,79173226815504),(1498,138548129783824),(1499,3800421136337515962385),(1500,869295894964707473),(1503,4169459582458443063313),(1505,15503843511),(1509,1134992876326101017),(1511,12953387128),(1512,133053860348018),(1514,1013424279059169433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3e156811b0ef5 0x9e4194c0550ef9 0x1a6c5b3896f1706 0x1c00283ff0236) (w 0x28ec2a281a1002e 0x1cac4c581a1859e 0x682167cb390462 0xab416782d30276)) (q (w 0x46c59c82310e56 0x22bc0ac827e8277 0xf041e1842d008a 0x1b2a0d0c0e707ae) (w 0x46c34d83ff0a6a 0x70607281c08463 0x1ee2156c49b0ced 0x1f52118cb390462))) (q (q (w 0xb3e1ff869b078e 0x25c2168159115d 0x9fc59a8b67059e 0x46c59c819b12ee) (w 0x8c400b813b0382 0xdd427642318a8a 0x8c42bd83c10516 0x4ee59c813b0382)) (q (w 0x4ec45785230a65 0x46e16e811b1672 0xf042ab82590481 0x39c1eb81a10572) (w 0x1a4a09dc3930606 0x19fc067894b0fc6 0x1a5c2a285350276 0xa442ec8187000a)))) (q (q (q (w 0xa1c51d811b0a3e 0x298a09dc3b31672 0x4ec0a682c111d2 0xa1c51d85450a6a) (w 0x1764145828f1336 0x46c28f86970522 0x298a0e0cb3912da 0x15140588231920a)) (q (w 0x1a5c59c82871476 0x2b5a120c11b0a3e 0xa1c51d853500ba 0x96659c811b0a3e) (w 0xb4c4c783810d99 0x1c3c015802505b6 0xb3c4908a62859f 0x9e44b78b8304b2))) (q (q (w 0x28ec29a824104a2 0x151400b8697050e 0x266c4b6814d02ce 0xa2c08d851f051e) (w 0x61c51d41679672 0x2ce414885d9050e 0x167a120c11b0a3e 0x1dbc20781d106ca)) (q (w 0x6841e082b90702 0x1bdc181867f07ae 0x1407383930766 0x704285824102ce) (w 0x1a5c1438a3b0a6a 0x151400b811b0a3e 0x239c53141679672 0x14d40b3825b04da))))) (q (q (q (q (w 0x266c1438a3b0a8a 0xa442ec828b051e 0x59e08d851f1672 0x28ec2a285351241) (w 0x2ce41208697050e 0x5320e0c11b0a3e 0x9b409d82c10f0a 0x46c28f828f1336)) (q (w 0x17f209dcb390516 0x92c4b742598426 0x2c4128827904ee 0x5841368259029a) (w 0x92c0cd85288497 0x9b409d855504b2 0xa3c4cd816702c2 0x2ce4145811b0a3e))) (q (q (w 0x28ec2a282410462 0x147c34b8b39050e 0x2bcc33f413b8236 0x97c43c80ff023e) (w 0xa1c51d85450d2e 0x18fc59c82910bb2 0x147c0e085bd0276 0x14d458e411b8236)) (q (w 0xe8434b411f8a8a 0x59e02e87fe8277 0x12ea0e0c4970f31 0x73c0e9869306ba) (w 0x21ec56782b10b3e 0x151429a83c3030e 0x24b402289a50cca 0x39c00b884f032a)))) (q (q (q (w 0x52c0bb816f086a 0x17641b9841b06f2 0x194c448822d1206 0x8bc1138b130512) (w 0x15140ab82810516 0x2d20abc11b0a12 0x266c0b4897304da 0x46c13d858f033e)) (q (w 0xf0a0bbc00b000a 0x5dc20d84d9108a 0x1140ab811b0a12 0x22820bbc27b1016) (w 0x96c45c8653050e 0x17642e485f31206 0x213c07180e701ca 0x17220bbc11b02ee))) (q (q (w 0x240c12a88b701ce 0x61e13d811b0a12 0x28440e181a31335 0x3942e4829902da) (w 0x46c13d818701ce 0x16f20c3c17702ae 0x9b42f98653154e 0x13144cd825b04d2)) (q (w 0x61c2c7884f032e 0x46c2a2853502ee 0x14b40ce415782ae 0x106c0a5816f116e) (w 0x5be08d83cd10d2 0x5de2a2810507f5 0x46c284843f0aad 0x61c41489d6830f)))))) (q (q (q (q (q (w 0x46c0cf897302d2 0x136441388c682d3 0x5bc0cd81690836 0x142412a890312e6) (w 0x106c26c89610236 0x5bc13d804502d2 0x240c4b9850904aa 0x9540b7846d0236)) (q (w 0x46c284890312e6 0xa1c54f860282d3 0x39c38285730b0a 0x5be2a2853501c6) (w 0x96c143837d0ae1 0x19ec49a85c4830f 0x14d40c38ba30bc2 0x5a40ab851d0a8a))) (q (q (w 0x35c0b780b101c6 0x147408d884f116e 0x2840b4825b02ae 0x18543f08ad282df) (w 0x61e14c8005033a 0x5ba0cec1bb040d 0x21e434241bb84f6 0x103c53683f30c9e)) (q (w 0xc1c166830b0762 0xdf429783c3015e 0x209c24f849901da 0x72c143829109b2) (w 0x67c0ce81870aea 0x2c40dd82271016 0x14242a280050532 0x96c0ab851d0236)))) (q (q (q (w 0x55e0b781690486 0x66c0a386290e75 0x55e0b7811b02ae 0x9ec0ab88391015) (w 0x67c4eb826d02de 0x55e0b4816f044e 0x5140b9841b1619 0x163c42480e701ca)) (q (w 0x2c9a0b7c11b02ae 0xa3c00441738742 0x3945c284e5028a 0x60c2c7850901ce) (w 0x5a408d81571092 0xe7c1cc414582de 0x5a629f839882af 0xe5a0b7c8110ebd))) (q (q (w 0x30c15b41838a7e 0x140a0c3c3d7081e 0x40c2ca419d850e 0x6ee11485cf0bd2) (w 0x6741eb837d15f6 0x266a0cec291050e 0x6bc39881df0a3a 0x16f40808ba283bf)) (q (w 0x8b62ec899b04e2 0xa1437c8bcb0b89 0x8bc28e822c845f 0xa141418281033a) (w 0x167c0818ba2845b 0x6742ec899b03e2 0x169c08185fa845f 0x14742f0861503e2))))) (q (q (q (q (w 0xa1411682bd045e 0x67407f82810506 0x8be08285fa845b 0x1a1c2e283e70b4d) (w 0x2e8c089810b021e 0x67432d822f0bc2 0x15fc192422f845a 0x67407f80e31746)) (q (w 0x8c6116822f0a3a 0x8c42ec81051745 0x674117851d0ca6 0x1474382419d845a) (w 0x44c343422d8b92 0x8be192851d0cb6 0x2c8a10ec31b0439 0xb441f242318162))) (q (q (w 0x90e24a890a8483 0x188a125c49f11c1 0x125c584425587be 0x71e0f081c684b3) (w 0x33a134c5670ac9 0x3c404b40cf8ac6 0x3c60f5837c812f 0x1e720f5c135047d)) (q (w 0x63c3a042b98932 0xb3e280840a8583 0x6ca16ec5690bc9 0xec02041b396d6) (w 0x5be002816e8083 0xfea181c5610a31 0x78c00e4325854e 0xe2e2b584a4803b)))) (q (q (q (w 0x1b2203cc12700f1 0x43c30543918ac2 0x10600280408727 0x26203cc0e100f1) (w 0x3860ce81450bc6 0xece06b81450c7e 0xecc28e80e10c8d 0x22070c0d7028a)) (q (w 0x18fa137c27104de 0x94c09e43b3969a 0x2c7432d42538236 0x20c21eec5450a6a) (w 0x105437c808105ee 0x2061ee81370822 0x5fc04089dd0b89 0x94c1b789df073e))) (q (q (w 0xecc070819d0d4a 0x15400b4081828a 0x94e24d89a482ff 0xf760ce85351721) (w 0x202c06e8b490cc9 0xecc05680e1033a 0x6bc040851d028a 0xf761ee81d3170e)) (q (w 0x194a0d5c1ab08f9 0xf76040851d07ba 0x1dc199803305c5 0xf1424d83730696) (w 0x24ec02a8665134a 0xdc022800d03e2 0xa0c1408005007a 0x15141ee827f1016))))))) (q (q (q (q (q (q (w 0xecc070819d0236 0x6bc040851d028a 0xcc3d4859e8067 0xecc05680810a3a) (w 0xce0ce8545028a 0x14742a288750d2d 0x2040a283b3033a 0xde040851d0ca6)) (q (w 0xf626f831f09b9 0x2b4a1eec74d0cc9 0xf741f2c49f00c6 0xf41b78379045a) (w 0x46c29f841b0d12 0x14744eb819b015a 0x67c14081df0102 0x5141d980e104fe))) (q (q (w 0xdc2a28033002e 0x12740b284528103 0xa044eb81df0102 0x5c13f819f006e) (w 0x151407080ad0066 0x2640a283b3033a 0x14743524033828a 0xcc5d140378d2e)) (q (w 0x1bc41d080668067 0xa1c01940818cb2 0x67e2f1864481c3 0x5a64a180ad02d1) (w 0x20920efc19d0e65 0x155a1eec28f0516 0x51a1f4c8af144e 0x25340cd81cb00b6)))) (q (q (q (w 0x5c2d2884102ca 0xac40e781d303ae 0x10741f488b50d3a 0xac61ee841b06f2) (w 0x198c335804d04a5 0x2c442d640b98172 0x5c58c85a50172 0xed43958685150a)) (q (w 0x14cc1e383d7076e 0x14d426c841b0562 0xcc0ce811b0a8a 0x17e405680e10cb2) (w 0x19aa05cc1450c8a 0x151400b835f02ee 0x1694026880082ef 0x19aa129cb25016e))) (q (q (w 0x51c0b1825315ca 0xa3c55d81770336 0xedc1da828b04fe 0x2b40708659033a) (w 0xde40a286450bf2 0xa442ef85070aaa 0x223a158c11b0066 0xd7e3a788b503c6)) (q (w 0x58c0c0829d0391 0x19ac05b8253009a 0x46c1b9837906be 0x94e147828b1576) (w 0x94c0bb891504fd 0xa442ef82b1051e 0x67405c85550a0e 0x2b407086590066))))) (q (q (q (q (w 0x46c0a286450bf2 0x12743a6868e8173 0x5de056836f0aae 0x13340bb87490cd5) (w 0x3441dd883482ef 0x94e002802712c6 0x161c45183050665 0x2dec12d82530176)) (q (w 0x1694369834b0d0a 0xb74026804f0b86 0x125c34e81d30efa 0x5c26689230aae) (w 0x1914070865902ee 0x14fc0ce85f9028a 0xde4148809f0a8a 0x2e4274839f06e6))) (q (q (w 0x1912129c0330236 0xa762a28017167a 0x5dc14e82530cd5 0x14fc2fc86450172) (w 0x2e60ce81450236 0x5142fc89df0c89 0x18d205cc0b906de 0x5de4ef86410652)) (q (w 0x5dc129c9df0c61 0x19140ef85f882ef 0xcc05c872b028a 0xf5c1dc868483bf) (w 0x17e434e8873078e 0x2e401980e10cb2 0xa7618d81df059a 0x2c0402a81cf0f55)))) (q (q (q (w 0x296c295801712a2 0x289c18d82cd10e6 0x17e42a08545053a 0x137c20d8033027a) (w 0x77e0ef811b0172 0x46c26f885f0835 0x77e05c81df0cd6 0x4f40ef8915063d)) (q (w 0x46c05c85f90c8a 0x5fa05cc19d028a 0xb5c2c9826b038e 0x18f43b0872511de) (w 0x264c3ed80ad0c82 0xbfc185828f04f6 0x155416983df0fce 0x5fe07280e70a0e))) (q (q (w 0x5fc166852f10e5 0x6740a285410a8a 0xcc27384e90636 0x5fe08d813d063e) (w 0x71e1eb81730bdd 0x5fc2f387270bd1 0x3840ce81450a8a 0x1a4012417f8172)) (q (w 0xec457d81870056 0xc2c0b5843d081e 0xef4412814b0aae 0x2a1407380e5059a) (w 0x106c1e08873051e 0x284c55885ac804b 0x64c12d83210a2e 0xae18d89d50056)))))) (q (q (q (q (q (w 0xac1d181ed0a2d 0x3da015c01703fe 0x1a61fc81ed10f2 0x21e42f481ef0c61) (w 0x193c19485ee81ef 0x144a0c3c3a10b5a 0xe6c202831d01f6 0x96c39780d10142)) (q (w 0xa4034818701ee 0x35c17f83dd0056 0x25c00b809f0296 0xab44178a61077a) (w 0x2104513843f0866 0x14fc2a085450a6a 0x1384070819d028a 0x13a401283ad0836))) (q (q (w 0xcc27382d30636 0x5fc26f80b9027a 0x960bf85570236 0x21ca014c7e50bcd) (w 0x9618d8025059a 0x14d4015c4d70e5d 0x71c0b98b6880d3 0xf5c542801700d2)) (q (w 0x137c20d8025078e 0x151409e84e102fe 0x6740a2811b0a7e 0x9605c80e10066) (w 0x1a629a84d70c71 0x151429a82af0101 0xedc0708521033a 0xac01283b50066)))) (q (q (q (w 0x3840ce81450a6a 0xcc1eb83c70172 0x193c57d824c8057 0x2b41d283a10b66) (w 0x2b429f85450732 0x2e4070819d10c2 0x206015802506de 0x2bec18589010d61)) (q (w 0xe7c3968a69081e 0x5dc00b4097872e 0x27e2a28931150a 0xe4c2c940f78636) (w 0x1cb453483950da6 0xb5c31e863101ee 0x151404082d3012e 0xcc0ce81450a7e))) (q (q (w 0x941b9836f01c2 0x18f2040c02b0236 0x14fc1cb82d7013e 0xdbc18d819d0236) (w 0x25e0708145004a 0x29542c986bd0c81 0xe7c3968a690da6 0x151429a8631012e)) (q (w 0x384019819d028a 0xac08d802506e6 0xdbc29f839c812f 0x27e04b80ad004a) (w 0x16b435d8b3d0359 0x5a07bc44f0742 0x16720b9ca85064a 0xd840b98a090726))))) (q (q (q (q (w 0xe7c05680f7081e 0x27c28a82d705aa 0x22bc27084cd099e 0x46c29f85450a6a) (w 0x2e40708033033a 0x204166802b004a 0x1d7400b4081812e 0x19f4283832516c2)) (q (w 0xe7405682d505ae 0x14fc2a2808114aa 0xdcc1b78033033a 0x2b4015811b004a) (w 0x2e41d0839f012e 0x941b7809713be 0x6cc23383208103 0x163400b834113aa))) (q (q (w 0xfcc2f786d3150a 0xc6c2a085450bea 0x296c0fc8880812f 0x27e4238a550da6) (w 0xd8c22181f507b9 0x1f4c23b82d308ae 0x3de24a850706ba 0x17bc07b88f10b19)) (q (w 0x1e4c2838097013e 0xe64354839705aa 0xc6c29f85450a6a 0x25e2f4837306de) (w 0x1b4c2fa86bd0b19 0xe842d585ef14aa 0x17cc04b839f074a 0x14d404085e70bd2)))) (q (q (q (w 0xcc0ce81450a8a 0x941b980b901c2 0x312040c02b0236 0xe7c396851114aa) (w 0xe2204bc25f0636 0x15042a2888501ae 0x7e204fc34100a2 0x29544238881150a)) (q (w 0xb5c31e809f0c82 0x25c5bc86390306 0x25e12f81ed16da 0x24c431e82d70305) (w 0x1b4c31c8b5706de 0xdcc0158029012e 0x7b408d819d06de 0x97c019802501c2))) (q (q (w 0x1cb40a280b90102 0x67412f80970da6 0x941b9836f0066 0xa40f6802b0236) (w 0x51407080b90102 0x193c1d089de8057 0x18c4056824d0da6 0x2040f680290056)) (q (w 0x5142a2802506de 0x2e40708033033a 0x201c1a3840e804b 0x18c40ce89428057) (w 0x1bc2040c0e1028a 0x67429a83c709ae 0x38405c80330a42 0x258a040c081012f)))))))) (q (q (q (q (q (q (q (w 0x27e16d8337093e 0x204070814504a5 0xe84015864e8103 0x192c04b8081073e) (w 0x2e407080330236 0x75c57a4081804a 0x27c1a5859b012f 0x2dc02687ff0b5a)) (q (w 0x1cbc019819d0a8a 0x51439683a101c2 0xdcc18286090172 0x1c3c1e083c3138a) (w 0xe7c0158ad90102 0x2e41d0811b0066 0x514015872d122a 0x46c1cf8033033a))) (q (q (w 0x165c04b8666813f 0x103c369807f108e 0x27c33085b5171a 0x15141cf83a50742) (w 0xcc0ce81450236 0x1fe04080250172 0x2e40ce854510f1 0x5140b48634812f)) (q (w 0x27e03f8025033a 0x277c1b7883d0279 0x2e408d853f0a6a 0x2b6c39240c580fe) (w 0xcec1a280930b26 0xd0c10f40f78d86 0x135c20283090796 0x14fc29a863d08a2)))) (q (q (q (w 0x14840ce811b0986 0x18cc01982911642 0x2e412f81450c82 0x5a424d80f682d3) (w 0x27c56c807f0c82 0x2e4040825f0236 0xdcc09e40f7828a 0x5a6019811b09ce)) (q (w 0x22ec2aa849b137d 0xcc08d85330626 0x14d407b851682e7 0x5cc270807f0a7e) (w 0x1c3c06b84250e4a 0x10b401980b90102 0xc040a2811b15b2 0x125c5704173813e))) (q (q (w 0x35c212872502e6 0x514180842d0e1e 0x27c56c808102d2 0xf3a0b9c0330236) (w 0x1ffc02684d70006 0x125c3ef80930e4a 0x18cc17285450a6a 0x10aa001c63b0bfe)) (q (w 0x14d42e6800301ee 0x2e40ce81450a7e 0xa4408d8ad900fe 0xcc0b4817305a6) (w 0x97c04b4003813e 0xe04080b90006 0x20405c825f0189 0x35c44084168103))))) (q (q (q (q (w 0x24e1de83c10602 0x1c3c19980d70a99 0xb5452e88810602 0x24c1b783970732) (w 0xac38a853f0a8a 0x27c00180810c72 0x6740a2811b00fe 0x1a2001c1690066)) (q (w 0xf1c05c819d028a 0x1a6019800307ae 0x1abc1da852f0279 0x67408d80b7009a) (w 0xc019872b00d2 0x106c29784d880d3 0x46c03485550936 0x1982034c0330006))) (q (q (w 0xf1c1eb806909ae 0xcc0ce85350006 0x2182001c0250172 0xc01485e9033a) (w 0xe05c814501c2 0x1042012c1450132 0x156412740338262 0x7cc22d84c080d3)) (q (w 0x1074141861500ff 0x15641698aff0502 0xf5c10883d507a6 0x1fa040c82d0166) (w 0xb4c57f8bcf083a 0x84404083d507a6 0x1fe41680b307ae 0x3fc09b813900d1)))) (q (q (q (w 0xa542ae867880d3 0x2cc0fe81370b86 0x20641681390b4a 0x104414a831b05c1) (w 0x2044b282d110a6 0x20b403f80b30422 0xc6c03484108103 0x15742e24093852a)) (q (w 0x25e4b2867b0752 0x104c04b83650b4d 0x156404981fd00d2 0xa5418d82110102) (w 0xa1c03f882d0166 0x25941ac80a880d3 0x15642d2407f856e 0x1b6c0de40818b4e))) (q (q (w 0x25e11c85fa8127 0x2b7a029c0530f15 0xddc2dc409f893e 0x186432c40a98232) (w 0xa601485f88167 0x190432a825f0d39 0x31656185f08173 0x1a3a070c1e30f3d)) (q (w 0x34207bc66b091e 0x26f41e240d19422 0xd4c316413d8786 0x183c0de4145892e) (w 0x18f405685f082d3 0x5de1fc8b4882e7 0xe5c4ef8a2b02e5 0x5ce1cb87930732)))))) (q (q (q (q (q (w 0x17e20bfc4510605 0x27b20c1c5ab04c6 0xdf20c3c1db03c2 0x140a0cec2870522) (w 0x1b4c23981ad8522 0x2e8c0ce8ba301fe 0x71e071857e8367 0xa1c0ce86d30359)) (q (w 0x4a425485f283b7 0x28040f7c5f503bf 0x54c136818f0e46 0x156c0f741f58bf6) (w 0x1c8c03782cf0be2 0x23d406a82310bda 0xbc2fd812903ea 0x25406d800b01d6))) (q (q (w 0x17ac07f84730a06 0xe442fc406f80be 0x59417585f10bea 0x290c03781cb14f2) (w 0x61c0d981db0252 0xc54179836683df 0x1bc06a807b00e6 0x7d4281802f012a)) (q (w 0x352037c0ff08e6 0xc541b380ef05e6 0x1bc522807b00e6 0x7d40f78499093e) (w 0x140c01781db0366 0xbe07f818708e6 0x1be57d847b1061 0x71c1be402f805e)))) (q (q (q (w 0x95c142811880e7 0x77c2fd40958bde 0x28042fa80690e46 0x79440189ed031e) (w 0x6f2077c2810506 0x1cfc23841b38252 0x5840b285e70be2 0x3ac5c48ba30252)) (q (w 0x29340ef412981de 0x76e24c849d0bea 0x17c3b487370365 0x2e8c09481db0396) (w 0x3ac1be8289030e 0x6742fd809501de 0x3be08d81bc812b 0xc32094c47313dd))) (q (q (w 0x29945738afb08f6 0x4a40378502830f 0xba094c0ff012a 0x1322017c09502aa) (w 0x46c3f4409588f6 0xbc5c4812883b7 0x4a622889b0805f 0x77e2cf81030bb1)) (q (w 0x7960f888590c25 0x7be318810f0b25 0x192a0fac6d50bc1 0x83c01240c98192) (w 0x143c0be41f98236 0x7fe17484ac82fb 0x21e10b80870c3d 0xe6208bc1170ba9))))) (q (q (q (q (w 0xf641be42178742 0x168408785f4843f 0x7bc2f342398caa 0x16542a588d683df) (w 0x43c2a58588849b 0x1b9a126c24d0216 0x46c0fc861d119e 0x1ddc5aa81cb004a)) (q (w 0x1a427b8658849f 0x194a129c0690c9a 0xe84363425b8902 0x126c285823284c7) (w 0x107c08d81690467 0x57c301825301da 0x5a603480eb0636 0x1a3a103c227040d))) (q (q (w 0x16f2113c5bb0d82 0x89c59f86970d82 0xce41a982ff0282 0x9440588021156a) (w 0x57c0aa82090406 0x65c0ca806901d6 0x18c0e581cf1032 0x3b420f8233093e)) (q (w 0x1ca20a0c16d0636 0x57c0a0827503c6 0x20640cb806901d6 0x46c24f80630396) (w 0xc6c076841f0466 0x57c10384cb02da 0x18c0b6806901d6 0x107c119811b093e)))) (q (q (q (w 0xad20a0c31b01da 0x3ac20f811b0466 0x50400b80ed00d2 0x50618d815f02d2) (w 0x1ca2066c3810199 0x1a4075815f06ae 0x3b420f82330236 0x1024206416d8636)) (q (w 0x57c24b83370046 0x8cc02e806901d6 0xc6c076811b083e 0x1a4075815f0e52) (w 0x8cc3c1816d0236 0x8e18d80ed083e 0x8c0a08bc30f05 0x1c002831b01da))) (q (q (w 0x168402785f48047 0x50600c87c680bb 0x3320b6c31b01d9 0xb417e40cd870e) (w 0x854012419585b6 0x5b408d42038236 0x180c082858482db 0x82623d87d0840f)) (q (w 0xe3c11480ff047d 0x17442e382ab0a06 0x8ce2798420844f 0x177c11984810bb1) (w 0x104c57784108467 0x64615d8190847f 0x20fc141818f13b1 0x1a12129c499057a))))))) (q (q (q (q (q (q (w 0x9ae31c85b90f92 0x1a8214ac637084d 0xa5442a429d913e 0x18ac2468694855b) (w 0xab608d82ac8563 0x13ec07d42b18562 0x13c0348643052a 0x98613086a0856b)) (q (w 0x18ac2d183ff0569 0xa0c44342b58bee 0x8da15bc133112a 0x984051829514be) (w 0x20c15a82b70b82 0x1a43218089041a 0x232106c5f7040a 0x24e4334408d8742))) (q (q (w 0x1244249869b0f6a 0x83444c4261890e 0x1bac5e8420d80d2 0xab215ac28310de) (w 0x1564034824904c2 0xad42d1804f0d42 0x17dc14386a30c56 0x1a6c24382ac8493)) (q (w 0x98634d888d0c56 0x190c14a865f0bed 0x9241ff85c100d2 0xa7215ac6690c56) (w 0x1704341888b07a2 0x1a8c14285dd0492 0x514405429d850e 0x83413f829d056a)))) (q (q (q (w 0x8942fb414584c2 0xa142ee814501ae 0x17040348643052a 0x20c453b41458492) (w 0xc5c209420d94ea 0x162c3aa83c4844b 0x51407582b08493 0x5940f1832c828b)) (q (w 0xa1c298416588b2 0x2c7c0de826181d6 0xa7614a811b14be 0x195a156c2610559) (w 0x190c5e886a1163a 0x120434d894b02ca 0xa7424f82ad0c4a 0xffc0a2829504c2))) (q (q (w 0x8fa0a2c695083e 0x136c20a4261826e 0xa7643081bc852b 0xab60e5843b066d) (w 0x1144d242b1897e 0xac624c82b0808b 0x243215ac13717a9 0xf5c1e142b7859a)) (q (w 0x76e0ed81448577 0x12e2168c4f30951 0x1f4216ec49903ce 0x82a170c139088a) (w 0x2ea42dc42e58556 0x1d8c2a181b285d3 0x164c02886348367 0x1694028866a85d7))))) (q (q (q (q (w 0x1694088868485fb 0xfc434243038bf2 0x9aa184c7590b4a 0x13c303426b9382) (w 0x1fa185c9c10b36 0x1fe29d822107ae 0xaf2110c28101d5 0x88441581f30582)) (q (w 0x101c07582110506 0xfdc34742c18e2e 0x1a42186c66b151a 0xc342ac8753176e) (w 0x104c19d83650102 0x90c0f9818f04b2 0x84425182831056 0x88407580690132))) (q (q (w 0x20aa160c7170582 0xaf42db821103e6 0x1c5c07582210582 0x88641d866c83e7) (w 0x7cc20a8aff0821 0x1d5a0f9c7170422 0x7cc160c0eb050e 0xc3629e87a883e7)) (q (w 0x1a7c34881d514dd 0x24c40a24315809e 0x7cc07f830c862f 0xb0409c8080861b) (w 0x7cc075830d0e2e 0x1a4152864483e7 0xa840f942a581d6 0x7ce0758069054a)))) (q (q (q (w 0x7cc075828703f9 0x275424b833683e7 0x156432242a1809a 0xa9607580690c8e) (w 0xcd2160c3d70781 0x512186c49706a6 0x9cc2db431d91fe 0x9ce07580691056)) (q (w 0xc7e0fb83650449 0xc8625884b30449 0x3ea192c1370419 0xcb602883299472) (w 0xca2129c2530971 0xc840fe804d01fe 0xd4c12c8199055a 0x1e9424c82a500d2))) (q (q (w 0x1c5c10881e70eae 0x3ac29e81f3002e 0x20419681fc8333 0xa9415e880301fe) (w 0x8440f387570f4a 0x3ac29e81f3002e 0x66638b81990442 0x5c0cc818f05b9)) (q (w 0x844075853d03e6 0x20fc139418f8e2e 0x5c38b821103ce 0x63c075853d03e6) (w 0x8841a982b0831f 0x1d5c034804d00a2 0x5c38b821103ce 0x3ec075853d03e6)))))) (q (q (q (q (q (w 0x63c07f81390102 0x3ac15287571472 0x1d5c192853d0e2e 0x7f438b821101d6) (w 0x2a140a240818e2e 0x63e040853681d7 0x16920ccc0810379 0x40c2e18685030e)) (q (w 0x177c07f8101020e 0x7ce0568662830f 0x10433c8187033d 0x1b642c385f901be) (w 0x8c0cf41fd81ae 0x127c06b880f0b0e 0x17e20cfc67903fa 0x7f60af804d01f6))) (q (q (w 0x19640af849f1039 0x8460fe8081179e 0x88634784890d2d 0x28c432c810f03f9) (w 0x18c2c3849f038a 0x17c2d285f9166a 0x120c07741fd8fea 0x1a7443e815f0d1e)) (q (w 0x39424f81c503c6 0x1fd459a80630b0e 0x2b433c42738102 0x9cc4d48645054b) (w 0x127c50581fd0142 0xa9411d41fd8bf2 0x17e40af827f040a 0x18c2c380e502b6)))) (q (q (q (w 0x5843228b350fea 0xa94108416183fa 0x191414685f9030e 0x9fc46282131576) (w 0x53a0fec16101ca 0x68c3f8809f00c6 0x58424f88c51576 0x61c0cf409f83fa)) (q (w 0x68c55d8289033f 0x127c0fe89f702c2 0x1e0a04fc5f9013e 0x184370884f0ece) (w 0x21f42c34161813e 0x27c37184f90db2 0x213c52f416182c2 0x58604f81610347))) (q (q (w 0x17e20fec6d90db5 0x7f42c380df033e 0x27e04f816101ca 0x297c04382990b0d) (w 0x21e07386db0ece 0x1b6c0438a8509f1 0x21c0d186e0810f 0x19643c0869c810f)) (q (w 0x15c4f580e10b4a 0x9fc43e81cd038a 0x1bb206fc8c50bf2 0x19ac0878161854a) (w 0x169432285830bf2 0x140bc81810eee 0x67e04f80df109e 0xa142ef810302c1))))) (q (q (q (q (w 0x1ddc2d2819f0cb2 0x160c06f81790302 0x191404f866b0bf2 0x1a9206fc005109e) (w 0x3420b0c0810b32 0x170c02b8031073e 0x1e0430885a510b6 0x88c32c8abb0d0a)) (q (w 0xa1c48c828f0342 0xb5c42e81610522 0xa9c33c80bb015a 0x27c34780870cd6) (w 0x1914462827f10fa 0x21042aa8005109e 0x37c24c869d0d2e 0xbf407d40318bf2))) (q (q (w 0x2f3c2ef88d50202 0xa72068c09f050a 0x34432c81ed0216 0x17e404385c30146) (w 0x34604086450b06 0x58c55d828f006d 0x134152866281bf 0x191446280df0386)) (q (w 0x21c0cc87cf109e 0x213c32285830bf2 0x235455d40df8102 0x91c087828d0b4a) (w 0x17e4462865901be 0x1a1401b840081bf 0xa1c5e787a50d4a 0x160c06880df13d2)))) (q (q (q (w 0x213c32288c5010e 0x3dc13f80310dce 0x21c0774031813e 0x22640408069084e) (w 0x1c018809f01ee 0x3dc04381bc81a3 0xc408d8081013e 0x161c10986450b06)) (q (w 0x1f144ac40d181a2 0x21c077803101a2 0x204018809f01ee 0x1a4322403184fe) (w 0x170a043c583084e 0x1b9c08d40d18f4a 0x37e0058007004a 0x19e4077c6cf0289))) (q (q (w 0x2c072861b06f2 0x20424580870d2e 0x16c02b858681ef 0x40c0e385de80af) (w 0x16942fc80ff0606 0x4c609881c682c3 0x122c04380ef0d2d 0x1912077c0810cf2)) (q (w 0x1bb405080ad0b1e 0x58433c80ef0b16 0x13407b80570b4a 0x15e33585f9010e) (w 0x275a077c87d0289 0x84c128826d04ce 0x2b405286450b86 0x65c2fc86790142))))))))) (q (q (q (q (q (q (q (q (w 0x18c2c3809f037e 0x1962052c05700c2 0x43c084830301a2 0x17e407d85a50bf2) (w 0x3ec144818681a3 0x6e405280d113ae 0x15c04f805f032e 0x15e02680870bf2)) (q (w 0x196c32982d10ca9 0x29625b864a810f 0x6ec1be82090a05 0xd6c04a40d181fe) (w 0x3441d481bb01fe 0x3de1be850301a3 0x19920b0c08110ad 0x1a220bcc66d0a3a))) (q (q (w 0xb5c55081878a3a 0xba42d9419f82f2 0x68e04086b88343 0x16220dec0811535) (w 0x16aa0dfc58d0216 0x4860df8121021e 0x169a049c0810125 0x20440f41bf8daa)) (q (w 0x846284814483fb 0x512107c20f0289 0x13740a2424789d6 0x99e373814484a3) (w 0x512139c4c3083d 0x204159429989aa 0x86e261821a853b 0xe9a152c0810809)))) (q (q (q (w 0x20428a42a78102 0xace1b98144855b 0x512168c4c306f5 0x134c0a242d786f2) (w 0xba6268814485bb 0x100a17ec0810955 0x141c0a243038102 0xca6261850c8643)) (q (w 0x51210ac2150289 0x20415742198432 0xcb62618742855f 0x51219cc73b0289) (w 0x130c3fc42418482 0xd1e04088bc8687 0x24221acc3db0289 0x27140a2435d8102))) (q (q (w 0xd86261895886bf 0x1b121b1c0811491 0x28640a243678102 0xdde277814486e7) (w 0x5121bcc8130289 0x130c579437b90be 0xe3e26186de8713 0x1ba21c8cad90289)) (q (w 0x2042bc43938102 0xe5e2618a5e872b 0x1bba1ccc4c30f05 0x204033439b8102) (w 0x956261825480cf 0x2ce21d2c4c309f1 0x130c4b743a78986 0xeb6040846a8753))))) (q (q (q (q (w 0xb3a1dbc7030289 0x1940a242cf8102 0xee6040877280cb 0x5121ddc08109ad) (w 0xac0a240ed81da 0xef62c781448057 0x46a1e5c4c31135 0x130c3b5411b8986)) (q (w 0xf601e8144879f 0x99209ec4c30279 0x2040ff42658102 0xf6e040870883ff) (w 0x1d421eec0810f61 0x130c36843df8102 0x5161e4814487d3 0x206261808103b5))) (q (q (w 0x94a0edc4610cf9 0x662129c49903ce 0x123400b43c98236 0x1343d943f18a9e) (w 0xfee3bf819887eb 0xffe2ec81070be5 0xf22201c7890331 0x10e1d280430692)) (q (w 0x17321a4c3c70605 0x44c0838631050a 0x6a614b81a8880b 0x1b4c31c84050bcd) (w 0x173408085e6880b 0x18c2203c4050b62 0x101c2f3810b0536 0x7ba202c4050b62)))) (q (q (q (w 0x179a14dc4050536 0x164c14d85cd0206 0x244431c429b880a 0x18e457d8592880b) (w 0x40408381030b62 0x1732203c5cd0bce 0x1ab41044405880a 0x16c4081859301fe)) (q (w 0x164c20380950202 0x179c08085b10206 0x25607f84050b9a 0x19c431889071249) (w 0x18fa080c09507ce 0x98432086351696 0x179c08886390a96 0x3fc49284730c2e))) (q (q (w 0x164c04a829b0c8e 0x1b5431f42098202 0x104c320833b03ae 0x18c409286390a96) (w 0xa6c32380ff0412 0x75e0808593012a 0x18c409283d90c71 0x75c0808593012a)) (q (w 0xbdc0d480d4824b 0x25407f836b0353 0xc443568101024a 0x6a41b4420983ae) (w 0x25407f82090a96 0xc4435681250202 0x4442f341a983ae 0x271c2c982098c72)))))) (q (q (q (q (q (w 0x75c08080950352 0x8241f582b48353 0x2540eb81250352 0x1f5a092c1010b26) (w 0x179c088863901fe 0x6a60808593012a 0xaf40e785cb0c7d 0x191c07f81a9018e)) (q (w 0x19040f781250536 0x179c08886390a96 0x18d404a81010b26 0x1c5407f8412818f) (w 0x31c04a8125013a 0x6a437d88be8353 0x49404e80ff0e2a 0x164c10480c7012a))) (q (q (w 0x42c2f3409d8202 0x4c404e85b10c62 0x245c31c4095812a 0x25604e85b1012a) (w 0x29841b789dd0bcd 0x16c4322809907b2 0x2b2c4e4409d8256 0x2740e340c7847e)) (q (w 0x40605b8098813b 0x662092c4910331 0x65c2e941a987e2 0xab20ebc1530932) (w 0x28fc33e41ef84be 0x9bc01380d48413 0x45e0918116847f 0x68408b8aa50c9d)))) (q (q (q (w 0x17ba08bc3e307ae 0x138c1a341198232 0x6861f4861a8247 0x662043c0870cb1) (w 0xe4c00b429b8a3a 0xaf61ec8a60855b 0xda612f83a10715 0xdae0dd82b50229)) (q (w 0x1641c5c9750c11 0xfc42f943e793c2 0xc6c40680ec87d7 0x5b439f8198880b) (w 0x112203ca4d02be 0x2acc3b382310082 0x106203849b0116 0x104022c0230169))) (q (q (w 0x5b40fe40418116 0x66402083ea816b 0x10639b816d02be 0x8c602c834b0665) (w 0x492022c08b0089 0x15dc280816d02be 0x57c3fd89aa824b 0xfac092801687d7)) (q (w 0x57c02280b10dfa 0x116020808b0142 0x57c022847f0125 0xacc169404582da) (w 0x504411827310e2 0x24e00c849b089a 0x126c285844d0296 0x1161e6808b008a))))) (q (q (q (q (w 0xdf409083551251 0x22b4008412584ae 0x49405882070c12 0x5a40228113021e) (w 0x101402080690116 0x5c1f880bc8083 0x2c602e80fa808b 0x1bfc0a68b9d0739)) (q (w 0xb541b78151029e 0x22c0208021080a 0xd4c0a040418142 0xaca05ec47f0efe) (w 0x57c38a810f8792 0xed41808b14824b 0x8403581250666 0x2ec05e86e10032))) (q (q (w 0x100a05ec0410116 0x118c08d812594f2 0x5d4190834d06a6 0x2f424d80930f2a) (w 0x8400f815f0dc2 0x10404580bb0032 0x5a637181fc817b 0x6fc02e42078236)) (q (w 0x66202ec0fb009e 0xc542d341bf9746 0x1a242348692862b 0x6fc02e863f0b3e) (w 0x27843bf80170632 0xb74012819880bb 0x1dfc371815f0aae 0x2ec0a082b30fbe)))) (q (q (q (w 0xab218cc0410116 0xb44194879114b6 0x50404c815f0632 0x2f4020808b0176) (w 0x1a5c10b867e855b 0xdbc05082ad042f 0x10437180bd0132 0xd2c3bf810e855b)) (q (w 0x57c37182ad06ae 0x10404580bb0282 0xd5c0928a6a855b 0x49608d84f102be) (w 0x4941b688b30351 0x13c404c815f042e 0x5d4190811b05ea 0x50441182ad0126))) (q (q (w 0x8400f836f0142 0x10404580bb0032 0xa14173401f817a 0x2f4092c9e10127) (w 0x43e087834a82eb 0x8fc0fd41a982be 0xe041c380d581aa 0x2840ab80d483f7)) (q (w 0x5407f809906de 0x85e04580bb00d6 0x636004818d0329 0xb4c10b809b017e) (w 0xc0406081a503f6 0x6a4199807500f6 0x1403580ff02ea 0x2ec00c8021002a))))))) (q (q (q (q (q (q (w 0x127c24b847f0116 0x10400f849b0dc6 0xb4c04d818c82eb 0x1ec18080c1034a) (w 0x2fc1a5833300ea 0x540108005070e 0x69406a409b8032 0x43a03ac07500f6)) (q (w 0x1d203dc15f08fe 0x28404d807b02ae 0x54035809906de 0x127c04580bb0032) (w 0x7c24d86e3092e 0x54c4cf40158082 0xb4c457819508be 0x46c01282b305d2))) (q (q (w 0xccc1da83010332 0x1b8c0af849708fe 0x30c09381a90936 0x8403580150266) (w 0x11fc04580bb0032 0x10400f849b0dc6 0x1ae01281fc802b 0x5745df407585d2)) (q (w 0x18fc2cf868900f7 0x26c28e85a68137 0x22bc02e80b1068a 0xc2c0cc802505d2) (w 0x11fc1da815f002e 0x2fe24b849f0936 0x941748349115d 0xccc19d805d0332)))) (q (q (q (w 0xc2c371847f017e 0x57c24f80170936 0x1d429940bf892e 0xcec189831100ba) (w 0x81c05f83010666 0x125c24f847f02be 0xeca03ac49b0dc6 0x2fe28e8287062a)) (q (w 0x66204dc09b0d25 0x11fc03a809b017e 0x57c24f8017092e 0x9203ac49b0dc6) (w 0x17c40ae81990f86 0x5d400a80750bce 0x127c24d80170dc6 0x57c05e801f08fe))) (q (q (w 0x2ec00c80210142 0xfea00ac0410116 0x2e6408d801f82be 0x1064ae81988043) (w 0x292c00b87391585 0x1d60af804d00c2 0x2f624b87df0281 0x171205fc30f115d)) (q (w 0x306323865b06ba 0x14745a789a70ca5 0x1524061cb870766 0x43e1ca85e881ab) (w 0x6620a0c2710e01 0x160c132415795fa 0x2bf20bac0690c72 0x1a042408175050e))))) (q (q (q (q (w 0xa1c12941758cfe 0x55a0bac175031b 0x1a43a386390b06 0xa1c33f867d0912) (w 0x5d4121819082af 0x55e14381570932 0x1a431c85830951 0x55c343867f0d02)) (q (w 0x1a4282809882af 0x5d4143815682eb 0x8a20abc0690c72 0x11940cc4175805e) (w 0x16040da843102fa 0xd8c21184750596 0x7540ff837f05fa 0x20bec3710606))) (q (q (w 0x151c2148a8b046a 0x119414381990c92 0x21fc17e83630cba 0xb0c15f81af07e2) (w 0x10c416482c5058e 0xfc4154817d036a 0x602681d5035e 0xa6a0bec1b10539)) (q (w 0xb742ab41958912 0x6a61eb83c1034b 0x42c5e581310cb5 0x165408485e88263) (w 0x262084c1210b66 0x1a1a090c2d50c1a 0x4c62fd810d0262 0x100a0dac6e30415)))) (q (q (q (w 0x57c16741fb835e 0x82e31381fc83ff 0x8da10bc1e314cd 0x1bc2d0422982be) (w 0x3d408381030d02 0x202a07ac5db0bea 0x248c30d40af815e 0x13c4072800b05ae)) (q (w 0x66411acba512fa 0xf041e383ba846f 0x106c075880a847f 0xb5c0038267007a) (w 0x1a02003c00b01ca 0x17d407a8113057a 0xe7c57b85ac84a7 0xdbc1ba83b513be))) (q (q (w 0x84c05742658cea 0xed44d240af8016 0x2f0c1b3868a8427 0x9c60af80070d26) (w 0x17d413882650c81 0x127c02682130786 0x9941e1427181ca 0x39424f82130bea)) (q (w 0x190430f83fa8427 0x24411a80250426 0x662109c15f0116 0x187c349815f0dba) (w 0x22c048823502da 0x8e414280f48117 0x17c0458641016e 0x19d42fa82710426)))))) (q (q (q (q (q (w 0x8d401284028117 0x22e0af808b0122 0x3d412982850ca9 0x1cd434e41998116) (w 0x22c3f683c7000e 0xaba003c2870d3e 0x57c00386550332 0x1c07280af0172)) (q (w 0x199c10e8236800f 0x1e06f815f000e 0x1c9a045c15f1539 0x57c0d140af82be) (w 0x6660af83dc8173 0x3ea0d1c15f0539 0x57c07c40fb82be 0x3f60af80fc81f3))) (q (q (w 0x8ea109c15f055d 0x57c00b421d82be 0x8d60af87c8802f 0xe6a11bc15f0725) (w 0x57c1c6423982be 0x94e0af83b88477 0xf6a132c15f0801 0x57c1ef427182be)) (q (w 0x8ce0af82328537 0x582124c15f0491 0x57c135416182be 0x6f60af81bc84d7) (w 0xda2040c15f0101 0x57c058429d82be 0x1060af80408163 0x6fa154c15f0791)))) (q (q (q (w 0x57c0c741bf82be 0x21e0af8086831f 0x11202ec15f00b9 0x57c0ca404582be) (w 0x5f60af817c832b 0x7f20afc15f03f5 0x81411441fb885e 0x4660548118855b)) (q (w 0x872053c4f7014d 0x125c0b242af8a0a 0x22e27a808a82cb 0xc8a0b9cb5302e5) (w 0x13dc14e42bf890a 0x54e0a981e4853b 0x6ea0f2c2d902dd 0x7f2126c9e1049a))) (q (q (w 0x1fdc4d242c3943a 0x1843e0824b0882 0x1d2424f8305000a 0x92e24081fc80c3) (w 0xb1618283d30785 0x8140278553055d 0xecc00180b7015a 0x6ec04c81fd1746)) (q (w 0xf0c37183d707b2 0xb1438a83350936 0x1014182830d0f12 0x7f2162c061002e) (w 0xd142d382c78a3a 0x174058830b0136 0x1e24202849b037e 0x6fa02ec061002e))))) (q (q (q (q (w 0x1e24282805d015a 0xecc0cc405d80c2 0x126c02e86e30137 0xb140308405157a) (w 0xb144f084050132 0x9ac1d1806680bb 0xbc40ccc1430163 0xf8c1e28383139a)) (q (w 0x662135c0990786 0x9ac19982f305ee 0xf8c395813f0132 0xf0c24d80150706) (w 0x1402e89a5078a 0x5c20283050016 0x17616289e100c2 0xc1402e84971349))) (q (q (w 0x1b8c23f82a880bb 0xc1420289a50936 0x273435683328333 0x5c18585ee858b) (w 0xb241dd83088593 0xf1c24b80610132 0x10144d2849b0786 0x24e02e8093060a)) (q (w 0xccc15a84190131 0x1b8c049870707aa 0xf141e1849b06de 0x1742028305134a) (w 0x2b9c3fe87cc80bb 0xb341a583c3058a 0x126c00282e305e2 0xf141598231134a)))) (q (q (q (w 0x24e182805d0332 0x73c0fe80c30181 0x11c096812700ee 0x11e07f809916a6) (w 0x11ec22280d503f9 0x24c07f804707de 0x18406e8789002e 0xb14202809916a6)) (q (w 0xbc4166834b0786 0x269424d800505c6 0x6641e282b30462 0x1aca023c30500ba) (w 0x2b431886390e5a 0x2d4c1b7810f073a 0x2c203bc2d50132 0xf1413580770266))) (q (q (w 0xf5c1718099078e 0x50c08c40778786 0xf5c1f1807701fe 0x8c417182f1008e) (w 0x126c00a82b3058a 0x6644d283c50786 0xc14005800500ba 0x11e0308017080a)) (q (w 0x2c002828507cd 0x176023805905ce 0x3cc019838711c9 0x31c1ec8109077e) (w 0x11c01a8059060a 0xad2019c05d01fe 0xd6130870707aa 0x17401981bb022a)))))))) (q (q (q (q (q (q (w 0x792019c04700b2 0x126c03088310e0e 0x1c1c1ea836a80bb 0x2b404d407787b2) (w 0x24e371809901f6 0x24c2f380750be1 0x1014182800b106e 0xf5c019804d00c2)) (q (w 0x1d6023873d00ba 0x24c2f387390189 0xcc02e83d700b2 0x18400b8047009a) (w 0xbbc0d3873d080a 0x1c1c4188075065e 0x11c39e83d707aa 0x18fc1a2800080bb))) (q (q (w 0x17ba000c5930c82 0xfe41d1806701f6 0x26044e682f10286 0x26402e8033009a) (w 0x11c20280050176 0x1cac1e283830016 0x19e18283c307c6 0x1d62fa82690b19)) (q (w 0xb2403a8b430001 0x4fc03381c100ca 0x18400b83e3050e 0x174019804700b2) (w 0x2c09e84050132 0xf141e18383078e 0x1cb41534001860a 0xcc023804d016e)))) (q (q (q (w 0xf0c1e3809900ba 0x1345a88405060a 0x26402e8033008e 0x94c2f9400b880a) (w 0x11e2fd87230067 0x18400b80010016 0x3e2000c0e7080a 0x25c1fb400b81ae)) (q (w 0x16633d833f00da 0x7f202ec04d01f1 0x1cdc0fe40618db6 0x19e40a81fc80cb) (w 0x1b62fd81130cb5 0x5a03ac0ad0439 0x13fc1544093932e 0x178411985da8137))) (q (q (w 0x27b40838a408163 0xffc33f40bb971e 0x169c08885fa8183 0x5241bb40c38d0e) (w 0x1b434340c58296 0x31e068837c80db 0x5a068c5510bf5 0x17c00b40d58386)) (q (w 0x3ce0f4801681bb 0x266a062c1510189 0x16f414b8293120e 0x304088810d0b3e) (w 0xff419383fd0be6 0x43652d80168183 0x304153813b0ce5 0xf4414285d88223))))) (q (q (q (q (w 0x44614386990222 0x5a089c6270551 0x65c00b412783ba 0x4ee3f88016825b) (w 0x1d9209ec39703f9 0x5f407d413f8306 0x76c0fe414384ba 0x60e0ee81d682fb)) (q (w 0x17c2046c08d0bf1 0x1a620cbc58d00a6 0x5a0ccc69f0902 0x152c05241c18392) (w 0x194a052c0c90546 0xfb447b40c98536 0xb641a883308387 0x33601380cc8393))) (q (q (w 0x1a720ebc49d002d 0xcda0eec6970902 0x3ac00b41e59686 0x126c02f862081d7) (w 0x8c608d81fa83d3 0x169a119c3990415 0x152c2dd405980b2 0x126400b42618bae)) (q (w 0x8461088a5a84d3 0x19aa130c2610cf9 0x98a135c0ad0e9a 0x16c00b42938ada) (w 0x125c3d1830c80b7 0x93214bc353069e 0x3341c542a383d6 0x55e0ab8016819b)))) (q (q (q (w 0x48407d83f50549 0xd5414a41218936 0x1e3a14ac05f160e 0x19fa152c3f10182) (w 0x44433f40c18182 0xd5c02f82b08223 0xa9e08185d680bf 0x104c47d82f91105)) (q (w 0xd4c192880500fe 0x1d2400b407f892e 0x29e3c980a68553 0x5a047c14b011d) (w 0x5c400b406380c6 0x58e0b180168297 0x5a0b8c1c5002d 0x78c00b41c58396))) (q (q (w 0x78e0f380168397 0x5a0e6c1cd002d 0x6bc35a419b8336 0x6e60dc801683cf) (w 0x5a0f0c1e1002d 0x6dc00b42b1893e 0xad60d78788836f 0x5a162c7f5002d)) (q (w 0x27ac00b42c986c2 0xb364a680168597 0x5a167ca2f002d 0x282c00b42d193ee) (w 0xbbe4f8801685c7 0x5a178c373002d 0x281400b42f394f2 0xbf64cc801685ef)))))) (q (q (q (q (q (w 0x202a03cc079002d 0xae400b4303835e 0x9d613a80168573 0x5a122c245002d) (w 0x7400b430588e6 0x5ee0d7817a803b 0x5a184c1af0ced 0x1b6400b430b898e)) (q (w 0xc3e3d08016861b 0x5a0b7c1af02dd 0xbc00b431187ca 0x3860708016805f) (w 0x5a189c8cf002d 0x64400b416582ca 0x93e12780168323 0x5a018c031002d))) (q (q (w 0x27c00b405780ae 0xc562c88016813f 0x1120c1c183002d 0x63400b4045835e) (w 0x5d60ba8016831b 0x5a10bc217002d 0x84400b431988de 0x6be0d782a48423)) (q (w 0x5a02fc05f002d 0x7a400b4295852a 0x17e079805e802f 0x70a0f4cb590ca9) (w 0xa7433f412f825e 0x96c32a41c38902 0xd94079822484b7 0x152c0dd422584d2)))) (q (q (q (w 0xa9615983c0853b 0xdf2191c399003d 0x3fc3858109025e 0xc9e14d85f2825f) (w 0xcbe31a872d07e5 0xba02cc0590d21 0x682017c987020e 0x41e462827f0592)) (q (w 0x68615882c504e9 0x13446282c58276 0xac42f180b701ae 0x7e371801e8593) (w 0xc5413382d70079 0x147412f865a8663 0xc4e0f083128667 0x1dfc0b482770049))) (q (q (w 0x18c14781a0866b 0x7f40fc802504ce 0xcd4010877f0dc6 0xb2404c40218002) (w 0x8400f83b31746 0xcbc3204021866a 0xa41d0817e8593 0xa62fa85f10bf2)) (q (w 0xc41d0811f03d1 0xb2401485e301ae 0x193a014c0990a7e 0xa431c8685023e) (w 0x8419a801f050e 0x1aac3cb839c8053 0x2e8c0cf8915015a 0xecc5c38afd02f2))))) (q (q (q (q (w 0xa404c86e3003e 0xa4407b40298042 0xbe074802e8063 0xa1c14282c7152d) (w 0x182074c0c10efe 0x3dc148806d0a3a 0x1b8c060877f01d2 0x80c19140298052)) (q (w 0x80c3bf806081d3 0xca408640298052 0x72c188411f8052 0x5f6371817c82ff) (w 0xe842fc826b0d1d 0x1b8c04c81730e5a 0x72c3ee83c282e7 0xa2c12a89d7060e))) (q (q (w 0x1e9a0f4c19b04d2 0x157a12ac26903c6 0x19bc0ec860f09c6 0x5fc12a81690442) (w 0xb4a0b4c0290306 0x18c3ef87ff11fa 0x51c0b981d984d2 0xdbc16b82b302fa)) (q (w 0x940cd8029007a 0x94201ec41b023e 0x76400482b3048e 0x51c105817f82fe) (w 0x9408f803d01ca 0x66c37180290306 0x85a01ec2770836 0x6841e282b90656)))) (q (q (q (w 0x9fc04880e1001e 0x60c1e58107118a 0x68402e82ce8123 0xa2c0b4815080bb) (w 0x38c06b818300ba 0x24417b80e501ce 0x5f40148269007a 0x46c371820b0236)) (q (w 0x189c0bf895c8123 0xc3c01280e503fa 0x47e20d818304fe 0xfc47982dd0219) (w 0xbbc0e08163029a 0x83c10c80e11126 0x9a401e8091023e 0xf637180290306))) (q (q (w 0x6341048489040d 0x93a048c0c101fe 0xb5c0fe838b00b6 0x1224048805f0c36) (w 0x824071807901e6 0x63412b850313c2 0x1b8c01e80ff0182 0x19b201ec02904d2)) (w 0x76a02cc68700b2 0x7f202dc221019e 0xc6c07683990406 0x16e01e802300b6))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695883),(1,11946385495),(3,16107331696),(4,98967590600839),(5,85214298890254),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,72846340893923491622494343),(10,14161666199),(11,1040448076047851566),(14,8892371099300566212654),(15,131956831862906),(16,8855473097106547654688),(17,13893034119),(18,1458299),(20,131956832206894),(21,9335065932173967745138),(23,53329401225245),(24,16980115489),(25,68727395967006),(26,123708951240857),(27,16912441464),(30,126458871070766),(32,8486159875327285739638),(33,119309226369078),(34,648579372391063567),(35,138550679298078),(36,544755278406032920444406988938),(41,4169428079254035619857),(43,9597550638),(44,9298194964223037145212),(45,126458871275566),(46,4888573276064509524378099323764762),(47,1085481321864765486),(48,15436038254),(49,113809051148334),(50,8188182558),(51,113257885909039),(52,1581239),(53,11946344558),(54,1135030264285593633),(55,15100747921),(57,1013415480013291553),(58,4353823444802960932895),(59,1013431426085945377),(61,34156213151710491630100497),(63,1085491219147530400),(64,8121114734),(67,1135039060378542144),(69,4464575984431777832985),(70,4612122915422146379805),(71,74357793415438789535416454),(73,15503646766),(74,12214255649),(75,1134986279256711183),(76,1491030),(77,7718420535),(78,123707273224246),(79,113810862964782),(82,8892258490609593229343),(83,69520835231382933239742489),(84,1008892088638775327),(85,1139543211977146575),(87,66524816007200),(88,1135039057962623004),(89,123158188195873),(90,113811735363694),(91,391843406298734606),(92,67077591982135),(93,8264952087524081369121),(94,1085484072321605767),(95,9335151511563413455051),(96,15033253921),(97,1135030261064368161),(98,9298266978931558105202),(99,123707944304673),(100,864758206583799855),(102,304928395736612480356565921492215864049697),(104,1135012669683630113),(106,792727004046802990),(108,111064097464474),(110,113809185431598),(111,1204347),(116,131956831871091),(117,15503081518),(118,12281856078),(119,93468824330354),(120,6641625096038930120737),(121,132503030603822),(122,131951865233441),(123,12886179873),(124,17594266632206),(125,17594266599438),(126,17044175241230),(128,819685370898931726),(131,7600878306969340764206),(132,105563317993505),(134,16510754862),(135,105565330341918),(136,15033966698),(137,126457662586995),(138,85772108693537),(139,1139532214645751841),(140,123155772538913),(141,1007731),(142,15033966622),(143,596756618885597710709280358446),(144,4685749180629503872528556312748054),(145,4612231017210057252889),(146,15033565217),(147,132503030833198),(148,36574175471421786570547247),(150,11611234350),(151,1139534414675968033),(152,138546786869273),(157,130853494702126),(158,8188223598),(159,376371555339248588359020560409),(160,1085473624411078809),(161,274842335795276693636498268182),(162,1139534414810308722),(164,98416089710726),(165,127004801294382),(167,95117554827398),(168,99515601338502),(169,524949448326762066995364200593),(171,123158255108142),(172,16443400371),(175,131949583581231),(176,67078128787503),(178,8892371099300633321518),(179,1085481323139833991),(182,13893034107),(183,8781587041620981801007),(184,1071953479747289134),(185,8486511193484837003346),(186,702597279084978206),(187,6715299433407500779551),(188,138552290533454),(189,1035927981061693487),(191,4888630235210070409106106014908462),(193,1085493966248714286),(195,126452226809958),(198,132504104468526),(199,12214812782),(200,1071962825461866542),(202,68727396458599),(203,69518547799088997847130142),(204,138554572243055),(205,11476754478),(206,16979787809),(207,9298194954321861992519),(209,35737886392352),(210,130856045142130),(211,9298244511517264969932),(212,9335124481715419168882),(213,16913375436),(214,139103254872097),(215,123152751779873),(217,131949583581214),(218,8486367065098595188783),(219,97318256042030),(220,97318255845422),(221,105563586428961),(222,62126769504303),(223,138546384846878),(224,1071953479747092526),(225,4543561845161735315201842324365344),(226,1071953479478657070),(227,15100805277),(228,8781690624412680265873),(229,132503030800430),(230,1071950180943773742),(235,16040910894),(238,16107110511),(239,702640713820807199),(240,97318121644078),(241,132504104607790),(242,589322330480304778643488636959),(243,131956831281199),(244,626470505259867472029555777582),(245,123708950913169),(246,105565331324985),(247,4464643554372395474999),(249,3210026233039958564878),(250,76168082528838222520647708),(252,1482875),(253,131955220758646),(254,8188248174),(255,67077122220111),(256,139099765014663),(257,1499259),(261,126457662619766),(262,132506251952281),(263,12148170866),(264,132503433003054),(265,4362534944),(266,12282388594),(269,819754100241612915),(270,531454995955236886),(271,1013431425079377953),(273,116560246309013),(274,1085491215993020462),(275,702604427185627164),(276,531455546046693398),(277,72846562295386971605172393),(278,1134987379708313723),(279,9298167925027515932703),(280,131955220725875),(281,126457662619763),(282,544983387358937113),(283,63229099958319),(284,67078330368103),(285,67078129041473),(286,4169459600053044912142),(287,7748326131827590488096),(288,1139542662221308018),(289,1135039612752240809),(290,5111642644108036025401992146894894),(292,63472664173795650820104206),(293,67078129066091),(294,1085473072976502815),(297,68727396458543),(299,123158188458017),(300,1085495068646301872),(301,131954281144384),(304,8892366527523834789912),(305,544988887064903712),(306,563017031550353505),(307,98415552807026),(308,16175194158),(311,869296444452053127),(312,67078129066031),(313,1859699),(314,8781460921587948699694),(329,594273485251852517071418474528),(330,71939388234254841669623854),(331,9298244507118748688526),(332,124808731189362),(333,67078129016879),(334,8892344059007547342881),(335,544971292731113504),(336,8892267501111812153359),(337,72846082598965263324160031),(338,120960574505074),(339,8486204891525571403793),(340,16510476334),(342,806209208243904534),(343,391843407506751510),(344,16040714286),(346,16107036719),(347,9335137999664549855437),(348,72846377850447738092994606),(349,139103322063002),(350,15101214877),(351,508950743660150798),(352,139103322128538),(353,126452025442351),(354,8781582523176068431918),(355,68727396483179),(357,7121253958802983764014),(358,1040428282355720238),(360,8781442906089055207470),(366,135803847467122),(368,123709555220625),(369,1071958427549638702),(370,549504033107746863),(371,123155772473377),(372,134704335839346),(373,7600878292668978028559),(376,1099009712664231982),(377,1071984815761375278),(379,1071953479747199022),(382,1085468126920122414),(385,97866870767663),(386,869287647553724462),(388,13825630255),(389,1085494515199189038),(390,1040445324785672238),(393,1071949629778616366),(394,94018043166766),(395,16175128690),(396,1040437628204556334),(398,15973802098),(399,8892402623947329503377),(400,16577781874),(402,132506252222617),(403,67078128525342),(404,135805122560115),(406,105561103163456),(408,68310618288329974948446254),(409,76169410739455224275476535),(412,15973408882),(417,1139540462862499955),(419,544999332425162777),(428,139103389261938),(429,123709286916241),(431,1139522869333803122),(440,508960090112655377),(444,1135008273449427058),(445,15503843442),(450,72846562295391370188783792),(452,1139534411521532019),(455,123708951339123),(456,14765154418),(460,15436013683),(466,12214788211),(467,16912441459),(468,927826195432685683),(470,292764215570325529),(471,15034163352),(473,138550679920694),(475,1013430875390615666),(477,544988887400505376),(478,100615649935474),(485,819748601005752435),(487,1134990677236408344),(496,14832697501),(500,950359589014364275),(507,463918595744325646),(508,12215058455),(525,1884387),(534,14765629579),(535,16107815023),(548,100617327558790),(549,9076838535089926774950),(554,294663884419202946561789394975),(581,13825409135),(595,927847088569040953),(604,1135039613222322352),(641,123158188490785),(658,563016481593237611),(659,4353823459647710224415),(668,704545),(669,1139543211977072800),(677,132506251927705),(694,8855364996965891448886),(695,1135039612752101545),(702,1080944184179867760),(703,123705796829338),(724,8855473083357954695207),(727,1139516269646774416),(740,80273610948714),(753,391843406298734618),(769,864771402066083904),(776,436896997308817433),(781,115462546604170),(787,15436726383),(873,139103321661585),(875,4464621008333423632416),(880,1491063),(881,15436529783),(882,927841582420713487),(889,123709823385754),(903,139102114128026),(906,123709286916303),(909,1085498366040080557),(910,4353895502396998934550),(911,113261912449102),(912,7986405406),(913,12214788126),(918,123157516853302),(921,8117513196186397573151),(922,68727597850716),(923,974878),(930,105565331054656),(933,4464621008332886638617),(944,819754099772031030),(950,927847083804196911),(954,4353724365611158724633),(956,4464503914743112024095),(959,16108011631),(966,123152752181295),(970,1040445877024571527),(973,72846562344937562824073415),(978,1013416030842986649),(979,76171219038348332974309544),(983,26297051454946046162239519),(989,138546317778974),(990,105560230273079),(997,927847084542836783),(1004,139102114128051),(1007,132505379938511),(1027,1085491220020134095),(1034,13825335343),(1041,1071970524526592142),(1048,15101305032),(1052,10201784459),(1055,106115020226720),(1057,16913440980),(1061,123708816752792),(1072,67624327643168),(1073,6715263390866586460175),(1078,106114416205992),(1088,123709622419609),(1097,98968060395688),(1111,1139544862251253964),(1114,1139544862318362829),(1122,12148097178),(1126,9298023790046486437952),(1133,4543735175809403536546901261418632),(1137,131953610055734),(1155,106114214731921),(1162,698105774689484831),(1165,4464404830053214715921),(1169,16510673103),(1171,16108069068),(1180,16510755023),(1189,16175128759),(1191,100616723824797),(1198,1035908187906162799),(1199,9076870067985174831270),(1205,1135039612752363721),(1215,139103322177744),(1223,139102315413658),(1225,76473450493251992684200136),(1234,1071970524324905102),(1235,4169256924873861890073),(1239,563016481593106461),(1242,9076870067985174356103),(1243,4169459592354651783182),(1258,113259361722383),(1259,98967590625448),(1263,396364601467789343),(1264,123158188392481),(1294,15435948079),(1302,435806883542358030672054009992),(1311,1035933474257379361),(1318,15436013598),(1319,4464621031976145002543),(1320,1135039612752502985),(1321,8892393607402695819432),(1322,1085491220020134100),(1328,14765670557),(1331,1085495067505451184),(1333,131957033410728),(1334,15033630809),(1336,1035927977906790439),(1347,14094123101),(1349,508942495779250208),(1389,1040445877024596103),(1397,1071983170252562637),(1398,1013423729303625881),(1406,138553498493024),(1409,1085491220019650705),(1428,3209981192645638348817),(1433,6715092272221681606670),(1435,62871559003796005113151628),(1437,391843957598208031),(1440,62126769430560),(1443,126457662529583),(1444,355810211233259542),(1447,138548666654744),(1454,554652149037737515406745403423),(1458,1085466478256726161),(1461,131955220668463),(1469,436884901741330463),(1475,138554572234864),(1484,126456051982451),(1489,16912441374),(1493,131953610121328),(1497,79173226815504),(1498,138548129783824),(1500,869295894964707473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x16c10882030465 0xb12014c03d0052 0x231413f814900c6 0xbc201ec2b101de) (w 0x17a202dc2771086 0x82a03cc5e7053e 0xa3c00740918dc6 0x3863138060819f)) (q (w 0x253c144828d13ad 0x53619482a8828f 0x58e0a686e30225 0x1c5416982db066d) (w 0x5f61e982a482d3 0xcc4575806302d1 0xac4000803d0836 0xcc201ec02902fa))) (q (q (w 0x9a445741698336 0xb040d4842d02b2 0x60413a41a187ae 0x231409d81c1039a) (w 0x24415783b28277 0x3543d2815b07f2 0xf414182cb001a 0x68410288c50132)) (q (w 0x5a413f80ef0292 0x35601481630836 0x4ac0f683f90451 0x354122809d038e) (w 0x5240d082050dc6 0x106c0b4827f01de 0xeca04ec02902c6 0x7f406acba3016e)))) (q (q (q (w 0x264371809d009a 0x5240d0803d0c4e 0x106c0b4827f01de 0x1aa04ec02902c6) (w 0x25a077c62704ee 0xecc05b80511766 0xeca028cba302f2 0x2445d1819f0a4e)) (q (w 0xf437180ee812f 0x2fc1e140ef82c6 0x25c1eb810d0a66 0x3bc13f82dd02b2) (w 0x274002861b06de 0xa40b1803d0132 0xae412c40978dc6 0x1e603c85f8813b))) (q (q (w 0x18fc32385250c81 0x6140b840bf8c8a 0x9400f40ef8316 0xc5200fc09704fa) (w 0x9f409680e502fe 0x106c0b18097003e 0x174107811e803f 0x7c0108183013a)) (q (w 0x25c06b86e30052 0x178c175401f82c6 0x9e4035402181f2 0x196a04ec6270dc6) (w 0xccc3de411f8a3a 0x25c00f809c8257 0x25e143812e803f 0x2764eb83050229))))) (q (q (q (q (w 0x45201ec14d0079 0xa5457580e315da 0x4be15880ff0052 0x4bc0a4c0e301ed) (w 0x42201ec01f007a 0x4be07f8225053a 0x16c18283130229 0xa1c140816913ae)) (q (w 0x16e07f8283050a 0xc1408a835b02a5 0xf5402d827f1126 0xa14140817d0de6) (w 0x106c01480ff0506 0x3fc2bf802880b7 0x7c0b1805b01ee 0xf601e8090803f))) (q (q (w 0x7c01e82790049 0xc6c07480ec803f 0xdd41a1403d803e 0x8aa02dc3d70582) (w 0xa2c06783750396 0x6e425e40918582 0xc5404882970356 0x4224827f15d6)) (q (w 0xd4c00f80230562 0x80c070803d0052 0x24613d803d803e 0x18600f820300c1) (w 0x3402040cf8efe 0xa3c100828b001e 0x3944ae40418406 0x189c01182970076)))) (q (q (q (w 0xbf401e804100c2 0x9a419c83990122 0x7e00f8029019e 0x96a014c3a500d5) (w 0x7740e184810222 0x264012802911c6 0xa1401780b08077 0x1b2017c28702ae)) (q (w 0x140c05982910a4a 0x1c01d80c1005e 0x4dc182886c805f 0x12040cc81230b7a) (w 0xa1c01488e303ba 0xbc0038099025a 0xa405781dc800f 0x249c02d80bf010e))) (q (q (w 0x1e0178007071e 0x4b414282810139 0x3fc0eb829501fe 0x21400b80488077) (w 0x7c1ec82bd06ea 0x5d40828226802f 0xc6c1c78087002e 0x7c01d809701fe)) (q (w 0x1e01780070336 0x111c17a82f308c5 0x52c16f8063066e 0x75c1398007062a) (w 0x2bc12d4007803e 0x7c00380ea802f 0x1c2178028800f 0x1e13f801f01d6)))))) (q (q (q (q (q (w 0x20c41e0402984ee 0xee0658108805f 0x23141e58283001d 0xf6014801f0632) (w 0x27c0fe801711c5 0x46c01e83a50052 0x5e1d2811b03f6 0x3c06e828d0375)) (q (w 0x75c462813b0796 0xa400b803d003e 0xea007c3a50462 0x86c0f080830112) (w 0x55416682e301de 0xf400b80ff001e 0xa4003801f03ae 0x632003c01f01d6))) (q (q (w 0x75c14382430322 0x7ba007c007003e 0x15c05b85e90f76 0x113c21c81c5009a) (w 0x5e0eb810d0972 0x196c32788cd0e69 0xe9400b4029815e 0x17344d78638802f)) (q (w 0x111a01dc6450c8e 0x10dc19b403d8f36 0x6ac01e84b5021a 0x6e40db89a50602) (w 0xea01ec01f03ae 0x5944eb8289002e 0x5e04c812d04e6 0xd4c1c781ab14a5)))) (q (q (q (w 0x3c01e801714a2 0x7c003827302ca 0x7c0b289d70516 0x5e096800704e6) (w 0xea201ec1cb0add 0x122c13240418336 0x46c01486850d4a 0x275c14483a50076)) (q (w 0x10a014c12d007a 0x20c452a839f13be 0xdd404c802914a2 0x186c0f4836f0082) (w 0x66c0968007003e 0x3e0078017021e 0x17c00e828913ad 0x634097850313c2))) (q (q (w 0x4b4139800f01fe 0x1c6a007c007003e 0x3c13f4017824e 0xf141958016803b) (w 0x231409d83e91126 0x7418581d7020e 0x3ac007801f000e 0x3e13d8007803e)) (q (w 0xc342e4824b0af9 0x39c0fd811b074a 0x3c003801f01ca 0x17200bc11b074a) (w 0x39c17b8151029e 0xc3406b81d701ca 0x3c00b8007003e 0x2640108078803b))))) (q (q (q (q (w 0xbdc0e781e301e6 0x5c00380d703ae 0x7600e801f001e 0xb42010c12f13c1) (w 0x8428180f301b6 0x3fc00b818d025e 0x1c00f81d7003a 0x24c00f80eb001e)) (q (w 0xcf415f4007803e 0x5e5a08006801f 0x28fc082810b04c1 0xb0c003401d8ca2) (w 0xf3a010cb99003f 0x4c403680d10a96 0x46c01040298a36 0x50414187a68043))) (q (q (w 0xee099849703ee 0x1ef40f58b7b0cfd 0x11432983ad0b7a 0x26c24681b1102a) (w 0x1a01ec287000e 0x13fc020c11b02be 0xc9c01e81008087 0xf608d800709fe)) (q (w 0x18fc1d2829b000d 0x1a01ec03d0236 0x9c400340499692 0x13fc033800680af) (w 0x1ef45bd405b8236 0x12340d8878d0ca6 0x26405680fb0136 0xe04399405d800e)))) (q (q (q (w 0xe3c41882d3100e 0x10c04c805d14a2 0x176010805b007a 0x3ea02fc29b0221) (w 0x69c09c84370542 0x17c1a9838f00fe 0x46c24d84ff1246 0x16c04c80ad007a)) (q (w 0x10c02e80070042 0xce01985fa8087 0xf400384ff0086 0x26411b863e807b) (w 0x1a7201ec007007a 0xcb40b040438102 0x46c00380690c96 0x16e0038b41007a))) (q (q (w 0x16c0038b6b0085 0x10c4a5803c8087 0x10c1cc81128087 0x422483028087) (w 0x5b409e405b800e 0x172202ec03d0086 0x8c000805b01ca 0x10c003805d091a)) (q (w 0xe240394023807a 0x6b401180ff050e 0xa0c05d403d8046 0x14e427e82308087) (w 0xa40fe405b8046 0x1c3b68029807a 0x176011853909fa 0x7dc483883f0085))))))) (q (q (q (q (q (q (w 0x10e07f82e70152 0x10c106831f0229 0x8c07f805d050a 0xa14021405d892a) (w 0x17602e805a8087 0x124c29c84fd0051 0x8c02e82ab014a 0x84014c00700b6)) (q (w 0xf41d381fc80b7 0x1a4011853909fa 0x1c0148b4700b6 0x38c0e480d88053) (w 0x54066405b8936 0xf841698a6106ea 0x140c4f0800101fe 0x29ac3ca401584ae))) (q (q (w 0x14e427e804080bb 0x25ac00a40418046 0xd5c01e805b0602 0x140c0208029049a) (w 0x2d401080158046 0x1c00a801d0922 0x104014853909fa 0x87c20940158046)) (q (w 0x9341ab80150546 0xa4020802301fe 0xc7c03b8412802b 0x125c00a804306a6) (w 0x8c07f80290082 0x146c01e85fa802b 0x13f40d9401d802a 0x5400e80230a72)))) (q (q (q (w 0x740d7813c8043 0x16aa00ec023000e 0x45c2fd85f9027e 0x31c2a581091606) (w 0x14e42f4801d0042 0x47200ec0150046 0x10400a801d064a 0x841a385aa8043)) (q (w 0xa1c04a85f90f76 0x14e400a801d00d2 0x35c1de40158046 0x1c5a480f90142) (w 0x1c02a801501da 0x18d200ec01501da 0x3ea010c5b504ba 0x7f2011c5050dca))) (q (q (w 0x8143ba402982f2 0x7f201ec003169e 0xecc0fe4041969e 0x16e1fc80488087) (w 0x192a02fc015062d 0x2184172405b80b6 0x205402d80490042 0xfe401183f9000e)) (q (w 0x196a010c0070132 0x2054011c653058e 0x10202dc505000e 0x14140ce805b0216) (w 0x20540108539012a 0xc5c0534021800e 0x2644d385f50bf2 0x179c2d58007002a))))) (q (q (q (q (w 0x6745d180b88083 0x17a42f380410a72 0x8600388150042 0x1c1de88390605) (w 0x72020c015042a 0x19401080410292 0x1c40a80210406 0x1a742d482348043)) (q (w 0x1962020c6410b7e 0x16cc31886510116 0x16e04c81ed1516 0x17a431881210c9d) (w 0xa030c31b01da 0x1c15a82e5055a 0x19043a5864480c7 0x18403180070b62))) (q (q (w 0x7b41fc809914da 0x8418d80ed0dc2 0x6c0474061802a 0x112c0b783370722) (w 0xf5c4bf83b105b2 0x126c03081450482 0x8400a80070642 0x6c02d80408037)) (q (w 0xc6c0768099000e 0xc7200dc0150042 0x6c0108497002a 0x184416a81e48083) (w 0x17a42d986310c9e 0x99c22d801280b7 0xb9400181f91126 0x400a8007051e)))) (q (q (q (w 0xd643ef899300b6 0x287400d84970132 0x104371841b000e 0x54010831b01da) (w 0x1c42d74003875e 0xec41c282ed066e 0x106c055835907ae 0xc0a282b70a76)) (q (w 0x1040108497002a 0x164a001c19d0036 0x18fa009c33b15b6 0x6e24685bd0286) (w 0x1c064851d0ca5 0xc32d87450083 0x54010831b01da 0x1c01e82e480b7))) (q (q (w 0x3b400180990086 0x16c00a80210636 0xc6c07686e0807b 0x1860108043802a) (w 0x18401e83f90035 0x8418d80ed000e 0x1c023801500b6 0x8418d80ed0006)) (q (w 0xc9c003401b802a 0x12340c7403d9746 0xc0038b4f0b7a 0x54010831b01da) (w 0xcc00d805b0216 0x3b400380030dc2 0xe00a80210636 0x196a00dc01506f5)))))) (q (q (q (q (q (w 0xa1c00140218082 0x1060c386908067 0x1a400380550201 0x1c7c01440478006) (w 0xcc0018069008e 0x18d2014c007102a 0x1c034802902ee 0x1c8c0df40298006)) (q (w 0xcc00180690052 0xa600d8007102a 0x1b8c0038a710439 0x81438e8040808f) (w 0x2e8c0128b4f0146 0xcc01480070a7e 0x186140800880b7 0xa400fc6e3003d))) (q (q (w 0x16e02d800300d2 0xc03480330766 0x16c31e849103fa 0x1a400380290dc6) (w 0x81410e40298006 0xa414281188067 0x12c03e405b8006 0x54c17d800d01e2)) (q (w 0xb84425835b05a6 0x3fc14281150506 0xa04001805b0052 0xa1408a83b707a6) (w 0xc02d8029002a 0x1b942b683f68007 0xa631c86350c7a 0x8fa025c0750131)))) (q (q (q (w 0x5ac02e405b81ae 0xa644af89b50886 0x35c387805b06be 0x430182df0bc6) (w 0x2b45a4864b0936 0xc8401280df0132 0x7f432c8007002a 0x1c15a864f0e8a)) (q (w 0x68c3d784a680b7 0x124333405d83a6 0x126056800700ba 0x16941a8891506bd) (w 0x13402787951046 0x23c12f82df03e6 0x12424d800100c6 0x541908099015a))) (q (q (w 0x16c06f853f000e 0x10c22a871e80bb 0x16c02e823b1756 0x4a021c007056a) (w 0x37c047826306e2 0x424d86410642 0x191400a80990526 0xad4370872d03fa)) (q (w 0x4e0218639000e 0x1c15a87450045 0xdc36b8b868047 0xad401186e10476) (w 0xecc0c74023800e 0x1c15a80130046 0x129c59d401380be 0x10e09580368047))))) (q (q (q (q (w 0x1a02dc7cb000d 0xcc012405d8192 0x1c328805d02ba 0x2b40234033815a) (w 0x8143bc8025040a 0x1c50e81fd004a 0x1b8c04c80330dc6 0xe459b40338026)) (q (w 0x186c4c783c5007e 0xcfc2c9800b16ca 0x5cc1b782490676 0xa43728a1d0006) (w 0x1c00986390c6a 0x940fc80330132 0x4c31e863503fe 0x236a005c0330132))) (q (q (w 0x6240d28a610446 0xa3c3b0845b14ce 0x59c01683bb078e 0xd643ef80bd1326) (w 0x99c00b8641092e 0x106c001802503f2 0x191431c86310026 0x400a80330132)) (q (w 0x191431e82390016 0x4c0038a1d0066 0x9402182ac8017 0x287401082e5015a) (w 0x65431e4017800e 0x26400b863f0c8e 0x2e00986e30016 0x4e2f387210079)))) (q (q (q (w 0x74005c00b021d 0x124c1018064802f 0x86003801501da 0x1c00a816101d9) (w 0x2c00b80208053 0x3dc148822e8017 0xc400540178016 0x6bc00b81fc8043)) (q (w 0x14e404a8505000e 0x840df40178016 0x14e404a8505002e 0x5e003800b035e) (w 0xc00a826d06f1 0x14e427b80b28043 0x5c10181fd0016 0x2e003800b035e))) (q (q (w 0x18c42ca804f0201 0x2c00186d3000e 0x18d417f823c802f 0x12432082bb0b26) (w 0xdec18b89d504f2 0x150400a80070132 0x2c00186d3004a 0x5740254017802e)) (q (w 0x14fc00386310ca2 0xb600b8025040a 0x8c01587d91101 0x81400380ad1692) (w 0x5404c8003004a 0x26da011c00b07ae 0x15040038a4f08ca 0xba413c802e8057)))))))) (q (q (q (q (q (w 0x295444083ab116a 0x191431e802b0c82 0xd64011863f10c6 0x9400a800707ae) (w 0x5c20d80030da6 0x194a00bc02d0016 0x10c1094023823e 0x5e00b80230766)) (q (w 0x1b4c2c6891b0bf1 0x5c2f485e71746 0x5e0058003000e 0x13402787950021) (w 0x16c07d8001028a 0x1b4c00b8007015a 0x541eb83910006 0x4600586e10132))) (q (q (w 0x1b84008829b0c7d 0x6d2008c017000e 0x5c0038011143a 0x16340e880788023) (w 0x1c36980110bd2 0x57a008c00b0006 0x4d41068007002e 0x2cca015c00b0006)) (q (w 0xac0fe848d008a 0x5c00380990dc2 0x8a008c0110026 0x1c0218b87037a) (w 0x25429c850503fa 0x3dc2a582b50522 0x1c00580030022 0x51a008c01d0017)))) (q (q (q (w 0x4407b82910042 0x1cdc02b40118016 0x2c101894b0bea 0x293401440138022) (w 0x2c10180110026 0x4602985d08017 0x32009c2870015 0x312006c00b0502)) (q (w 0x241c141800d00c2 0x36001800b002a 0xc2400a83210026 0x1440fe4017800e) (w 0x2640038b6b0026 0x7600580690dc2 0x1b8400e82530185 0x1c18b8111002e))) (q (q (w 0x4c0058069002a 0x34c17c845c802f 0x1c0bd80190326 0x6600580690006) (w 0x7c400c8bb91459 0x14013826f0012 0x16001800b0266 0x2e1c0cf8055001d)) (q (w 0x7f45d1817915fa 0x2643718007168e 0x2c0348013002e 0x342aa87a68013) (w 0x240a0828303ee 0xc00381330612 0x2600b80130016 0x162006c2850015))))) (q (q (q (q (w 0x444003800904a6 0x1a400980170dc6 0x3e00d80098016 0x7e411682830009) (w 0x4c0fe800b01be 0x1a437080090002 0x1c00781e70016 0x2e1c03d83b28003)) (q (w 0x1c5da8ba30082 0xeca002c00b00d2 0x1c5da8ba31652 0x2c000801300d2) (w 0x1b8400781e703fa 0x2c03480070132 0xa000c001024a 0x2418b80130076))) (q (q (w 0x3f2007c0150016 0xb740278a8701ae 0xecc0128bb5015a 0x24e404c8013000e) (w 0x2c03480150012 0xeec01b4009801e 0x1a404c80130012 0x4006800f05ce)) (q (w 0x2342e340098016 0x26400980090bf6 0x3400782e700d2 0x17ba004c00b0002) (w 0x264003800916ba 0x3400782e700d2 0x7a004c00b0002 0x2c0348015062e)))) (q (q (q (w 0x352000c0090002 0x1c190892313aa 0x1a40378099050e 0x5400580010006) (w 0x1bc1438325000a 0x150400580030002 0x7540fa81de800b 0x2ed45d181030682)) (q (w 0x1c190892302f2 0x3d400a806f050e 0x2c192800d000a 0x1672004c0030002) (w 0x4a42cb400f854e 0x403780990b4a 0x1c00580690006 0x4c08180108027))) (q (q (w 0x1a404a8099000e 0x24007832501ea 0x34001806f000a 0x2007c00b0002) (w 0x460058003006a 0x2400781970bd5 0xc94003800501ea 0x40378099001a)) (q (w 0x4400580690006 0x1c370801100ce 0xb00d2 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h93 h94 h95 h97 h107 h109 h111 h114 h117 h124 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2573631 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1233,(R Z2458 u176 176),Z3984⟩,⟨(R u65 Z434 65),(R u94 (R u93 Z1527 93) 94),(R u63 Z2808 63),Z4137⟩,⟨Z778,(R u109 Z1880 109),(R u63 Z3035 63),Z778⟩,⟨(R u82 Z997 82),(R u98 Z2145 98),Z3794,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u94 (R u82 Z1319 82) 94),(R u34 (R u18 Z2557 18) 34),Z4025⟩,⟨Z512,(R u63 Z1562 63),(R Z2855 u117 117),(R Z4165 u124 124)⟩,⟨Z794,(R Z1982 u167 167),Z3177,Z794⟩,⟨(R u82 Z1109 82),Z2229,Z3914,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1371,Z2640,Z4046⟩,⟨Z597,(R u34 (R u1 Z1668 1) 34),(R Z2911 u128 128),Z597⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,(R u63 Z3238 63),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1168,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3937,Z1168⟩⟩,⟨⟨Z342,Z1404,(R (R Z2697 u114 114) u124 124),Z4105⟩,⟨(R u109 Z653 109),(R (R Z1794 u97 97) u107 107),Z2965,(R u109 Z653 109)⟩,⟨Z948,Z2055,(R u63 Z3269 63),Z948⟩,⟨Z1214,(R u109 Z2364 109),Z3960,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u93 Z1262 93),Z2474,Z4000⟩,⟨(R u65 Z446 65),(R u94 (R u93 Z1532 93) 94),(R u63 Z2817 63),(R Z4153 u117 117)⟩,⟨Z782,(R u34 Z1916 34),(R u127 Z3057 127),Z782⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),Z3895,(R u82 Z1007 82)⟩⟩,⟨⟨Z173,(R u82 Z1328 82),Z2603,Z4030⟩,⟨Z525,(R u63 Z1573 63),(R Z2881 u184 184),Z525⟩,⟨Z815,Z1987,(R (R Z3201 u30 30) u190 190),Z815⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2262,Z3918,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R Z296 u66 66),Z1381,Z2644,Z4065⟩,⟨Z610,(R u34 Z1716 34),(R Z2935 u185 185),Z610⟩,⟨(R u82 (R u65 Z864 65) 82),Z2040,(R u63 Z3242 63),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1179 u95 95),Z2341,Z3942,(R Z1179 u95 95)⟩⟩,⟨⟨(R Z350 u79 79),Z1425,(R Z2721 u181 181),Z4111⟩,⟨Z671,(R u34 Z1813 34),Z2998,Z671⟩,⟨Z952,Z2059,(R u63 Z3273 63),Z952⟩,⟨Z1218,Z2369,(R Z3966 u79 79),Z1218⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1271,(R (R Z2484 u111 111) u128 128),Z4012⟩,⟨(R u65 Z452 65),(R u94 (R u93 Z1536 93) 94),(R u63 Z2824 63),Z4157⟩,⟨Z786,(R u98 Z1942 98),Z3091,Z786⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3900,(R u82 Z1012 82)⟩⟩,⟨⟨Z185,Z1341,(R Z2620 u179 179),Z4035⟩,⟨Z546,(R (R Z1630 u30 30) u160 160),Z2897,Z546⟩,⟨Z819,(R Z2005 u111 111),(R u94 Z3223 94),Z819⟩,⟨Z1139,(R (R Z2273 u107 107) u124 124),Z3923,Z1139⟩⟩,⟨⟨Z309,(R Z1388 u95 95),Z2652,Z4073⟩,⟨Z615,(R u98 Z1739 98),Z2948,Z615⟩,⟨(R u82 Z903 82),Z2044,(R u63 Z3246 63),(R u82 Z903 82)⟩,⟨Z1190,Z2345,Z3949,Z1190⟩⟩,⟨⟨Z387,Z1437,Z2753,(R Z4118 u107 107)⟩,⟨(R u94 Z716 94),(R u98 Z1829 98),Z3018,(R u94 Z716 94)⟩,⟨Z962,(R Z2086 u45 45),Z3560,Z962⟩,⟨Z1225,(R u63 Z2388 63),(R Z3975 u79 79),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u93 Z1280 93),Z2499,Z4019⟩,⟨Z489,(R u94 Z1541 94),(R u127 Z2841 127),(R Z4161 u117 117)⟩,⟨Z790,(R u98 Z1950 98),(R Z3096 u188 188),Z790⟩,⟨(R u93 Z1057 93),(R Z2193 u171 171),(R Z3907 u107 107),(R u93 Z1057 93)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1366 u155 155),Z2629,Z4041⟩,⟨(R (R Z563 u79 79) u107 107),(R u94 Z1644 94),(R Z2907 u128 128),(R (R Z563 u79 79) u107 107)⟩,⟨Z823,(R Z2010 u111 111),(R u63 Z3234 63),Z823⟩,⟨Z1158,(R u109 Z2311 109),Z3931,Z1158⟩⟩,⟨⟨Z330,(R Z1393 u95 95),Z2680,(R Z4077 u124 124)⟩,⟨Z620,Z1778,(R Z2960 u125 125),Z620⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2051,(R u63 Z3265 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1210,(R u109 Z2359 109),(R Z3956 u117 117),Z1210⟩⟩,⟨⟨Z403,(R u94 (R u93 Z1479 93) 94),Z2794,(R (R Z4122 u107 107) u124 124)⟩,⟨(R Z748 u143 143),(R u98 Z1839 98),(R u63 Z3025 63),(R Z748 u143 143)⟩,⟨Z967,(R u109 Z2109 109),Z3641,Z967⟩,⟨Z1229,(R u63 Z2401 63),(R (R Z3979 u79 79) u124 124),Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1234,(R Z2459 u176 176),Z3988⟩,⟨(R u65 Z440 65),(R u94 (R u93 Z1528 93) 94),(R u63 Z2811 63),Z4138⟩,⟨Z779,(R u109 Z1887 109),(R u63 Z3036 63),Z779⟩,⟨(R u82 Z998 82),(R u98 Z2148 98),Z3848,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1322 82),(R u34 (R u18 Z2560 18) 34),Z4026⟩,⟨Z518,(R u63 Z1563 63),Z2859,Z4166⟩,⟨Z796,(R Z1983 u167 167),(R Z3198 u190 190),Z796⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2230,Z3915,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u65 Z238 65),Z1375,Z2641,Z4047⟩,⟨Z598,(R u34 (R u1 Z1669 1) 34),Z2912,Z598⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,(R u63 Z3239 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1176 u95 95),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z3938 u124 124),(R Z1176 u95 95)⟩⟩,⟨⟨Z345,Z1413,(R (R Z2699 u114 114) u124 124),Z4108⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z1796 u97 97) u107 107),Z2966,(R u109 (R u93 Z654 93) 109)⟩,⟨Z949,Z2056,(R u63 Z3270 63),Z949⟩,⟨Z1215,(R u109 Z2365 109),(R Z3962 u79 79),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1264,Z2476,Z4006⟩,⟨(R u65 Z447 65),(R u94 (R u93 Z1533 93) 94),(R u63 Z2820 63),Z4154⟩,⟨Z783,(R u98 Z1932 98),(R u127 Z3062 127),Z783⟩,⟨(R u82 Z1008 82),(R u98 Z2157 98),Z3896,(R u82 Z1008 82)⟩⟩,⟨⟨Z175,(R u82 Z1329 82),(R Z2615 u179 179),Z4031⟩,⟨Z530,Z1606,(R Z2883 u184 184),Z530⟩,⟨Z816,Z1988,Z3220,Z816⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2267,(R Z3919 u79 79),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R Z298 u66 66),Z1382,Z2645,Z4067⟩,⟨Z612,(R u34 (R Z1729 u2 2) 34),(R Z2938 u185 185),Z612⟩,⟨(R u82 (R u65 Z866 65) 82),Z2041,(R u63 Z3243 63),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1180 u95 95),Z2342,Z3943,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z351 u79 79),Z1426,(R Z2722 u181 181),(R Z4112 u124 124)⟩,⟨(R u94 Z700 94),(R u98 Z1826 98),Z3001,(R u94 Z700 94)⟩,⟨Z953,Z2060,(R u63 Z3274 63),Z953⟩,⟨Z1222,Z2370,(R Z3969 u79 79),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u93 Z1273 93),(R (R Z2485 u111 111) u128 128),(R Z4014 u124 124)⟩,⟨Z455,(R u94 Z1538 94),(R u63 Z2826 63),(R Z4158 u117 117)⟩,⟨Z787,(R u98 Z1943 98),(R Z3092 u188 188),Z787⟩,⟨Z1021,Z2175,Z3901,Z1021⟩⟩,⟨⟨Z186,Z1344,Z2621,Z4036⟩,⟨(R Z559 u79 79),(R Z1631 u160 160),Z2898,(R Z559 u79 79)⟩,⟨Z820,(R Z2006 u111 111),(R (R Z3224 u125 125) u128 128),Z820⟩,⟨(R Z1153 u151 151),(R (R Z2274 u107 107) u124 124),Z3925,(R Z1153 u151 151)⟩⟩,⟨⟨Z310,(R Z1389 u95 95),Z2670,(R Z4074 u117 117)⟩,⟨Z616,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2954,Z616⟩,⟨(R u82 Z906 82),Z2045,(R (R u63 Z3247 63) u191 191),(R u82 Z906 82)⟩,⟨Z1191,(R u109 Z2356 109),(R Z3950 u107 107),Z1191⟩⟩,⟨⟨Z400,(R Z1444 u124 124),Z2755,(R (R Z4119 u107 107) u117 117)⟩,⟨Z719,(R u98 Z1836 98),(R u63 Z3019 63),Z719⟩,⟨Z963,(R u109 Z2096 109),Z3613,Z963⟩,⟨Z1226,(R u63 Z2390 63),(R (R Z3976 u79 79) u117 117),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1285,(R (R (R Z2537 u97 97) u114 114) u117 117),Z4020⟩,⟨Z497,(R u94 Z1542 94),(R u127 Z2849 127),Z4162⟩,⟨Z791,Z1958,(R u63 Z3125 63),Z791⟩,⟨(R u93 Z1063 93),(R Z2195 u171 171),Z3909,(R u93 Z1063 93)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1367 u155 155),Z2630,Z4042⟩,⟨(R (R Z564 u79 79) u107 107),(R u94 Z1646 94),Z2908,(R (R Z564 u79 79) u107 107)⟩,⟨(R Z824 u79 79),Z2011,(R u63 Z3235 63),(R Z824 u79 79)⟩,⟨Z1159,(R u109 Z2320 109),Z3934,Z1159⟩⟩,⟨⟨Z332,Z1394,Z2692,Z4078⟩,⟨(R u93 Z650 93),Z1779,(R Z2961 u125 125),(R u93 Z650 93)⟩,⟨Z917,Z2052,(R u63 Z3266 63),Z917⟩,⟨Z1211,(R u109 Z2361 109),Z3957,Z1211⟩⟩,⟨⟨Z404,(R u94 (R u93 Z1481 93) 94),(R (R Z2802 u114 114) u117 117),(R Z4123 u107 107)⟩,⟨(R Z749 u143 143),(R u98 Z1840 98),(R u63 Z3029 63),(R Z749 u143 143)⟩,⟨Z969,(R (R Z2114 u97 97) u107 107),Z3704,Z969⟩,⟨Z1230,(R u63 Z2402 63),(R Z3980 u79 79),Z1230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R Z2460 u176 176),Z3994⟩,⟨(R u65 Z441 65),(R u94 (R u93 Z1529 93) 94),(R u63 Z2814 63),(R Z4139 u124 124)⟩,⟨Z780,(R u109 Z1893 109),(R u63 Z3037 63),Z780⟩,⟨(R u82 Z999 82),(R u98 Z2151 98),Z3866,(R u82 Z999 82)⟩⟩,⟨⟨Z139,(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),Z4028⟩,⟨Z519,(R u63 Z1571 63),Z2869,(R Z4167 u124 124)⟩,⟨Z797,(R Z1984 u167 167),(R (R Z3199 u30 30) u190 190),Z797⟩,⟨(R u82 Z1114 82),Z2233,(R Z3916 u124 124),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1376,Z2642,(R Z4048 u124 124)⟩,⟨Z601,(R u34 Z1714 34),(R Z2933 u185 185),Z601⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,(R u63 Z3240 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1177 u95 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3939,(R Z1177 u95 95)⟩⟩,⟨⟨(R Z347 u79 79),Z1421,Z2709,(R Z4109 u117 117)⟩,⟨(R u109 (R u93 Z663 93) 109),Z1799,Z2990,(R u109 (R u93 Z663 93) 109)⟩,⟨Z950,Z2057,(R u63 Z3271 63),Z950⟩,⟨Z1216,Z2367,(R Z3963 u79 79),Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u93 Z1267 93),Z2479,(R Z4008 u117 117)⟩,⟨(R u65 Z449 65),(R u94 (R u93 Z1534 93) 94),(R u63 Z2821 63),Z4155⟩,⟨Z784,(R u98 Z1936 98),(R (R Z3068 u107 107) u124 124),Z784⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),(R Z3897 u79 79),(R u82 Z1009 82)⟩⟩,⟨⟨Z176,(R u94 (R u82 Z1331 82) 94),(R Z2616 u179 179),(R Z4032 u124 124)⟩,⟨Z531,(R (R Z1628 u30 30) u160 160),(R Z2884 u184 184),Z531⟩,⟨Z817,Z1991,(R u94 Z3221 94),Z817⟩,⟨(R u82 Z1121 82),(R (R Z2270 u107 107) u124 124),Z3921,(R u82 Z1121 82)⟩⟩,⟨⟨Z300,Z1383,Z2646,(R Z4068 u107 107)⟩,⟨Z613,(R u98 Z1735 98),Z2941,Z613⟩,⟨(R u82 Z901 82),Z2042,(R u63 Z3244 63),(R u82 Z901 82)⟩,⟨(R Z1181 u95 95),Z2343,Z3944,(R Z1181 u95 95)⟩⟩,⟨⟨Z353,Z1428,(R Z2724 u181 181),Z4113⟩,⟨(R u94 Z713 94),(R u98 Z1827 98),(R (R Z3015 u114 114) u124 124),(R u94 Z713 94)⟩,⟨Z960,Z2063,Z3327,Z960⟩,⟨Z1223,Z2371,(R (R Z3970 u79 79) u107 107),Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u93 Z1274 93),(R (R Z2486 u111 111) u128 128),Z4016⟩,⟨Z486,(R u94 Z1539 94),(R u127 Z2837 127),(R Z4159 u117 117)⟩,⟨Z788,(R u98 Z1944 98),(R Z3093 u188 188),Z788⟩,⟨Z1023,Z2179,Z3903,Z1023⟩⟩,⟨⟨(R u65 Z221 65),Z1350,Z2624,Z4038⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1632 u30 30) u160 160),Z2904,(R (R Z560 u79 79) u107 107)⟩,⟨Z821,(R Z2008 u111 111),(R u63 Z3232 63),Z821⟩,⟨(R Z1154 u151 151),(R u109 Z2307 109),Z3928,(R Z1154 u151 151)⟩⟩,⟨⟨Z320,(R Z1390 u95 95),Z2671,Z4075⟩,⟨Z617,Z1746,Z2958,Z617⟩,⟨(R u82 Z907 82),Z2046,(R u127 Z3257 127),(R u82 Z907 82)⟩,⟨Z1192,(R u109 Z2357 109),Z3952,Z1192⟩⟩,⟨⟨Z401,(R Z1446 u124 124),Z2756,(R Z4120 u107 107)⟩,⟨(R Z746 u143 143),(R u98 Z1837 98),(R u63 Z3023 63),(R Z746 u143 143)⟩,⟨Z964,(R u109 Z2097 109),Z3633,Z964⟩,⟨Z1227,(R u63 Z2392 63),(R Z3977 u79 79),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1290 18),(R (R Z2538 u97 97) u114 114),Z4022⟩,⟨Z498,(R u94 Z1552 94),(R u127 Z2850 127),(R Z4163 u124 124)⟩,⟨Z792,Z1965,(R u63 Z3126 63),Z792⟩,⟨(R Z1072 u117 117),(R Z2196 u171 171),Z3912,(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1369,Z2632,Z4044⟩,⟨Z565,(R (R Z1657 u95 95) u128 128),(R Z2909 u128 128),Z565⟩,⟨(R Z825 u79 79),Z2019,(R u63 Z3236 63),(R Z825 u79 79)⟩,⟨Z1161,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3935 u117 117),Z1161⟩⟩,⟨⟨Z333,Z1400,(R (R Z2694 u114 114) u124 124),Z4101⟩,⟨(R u109 Z651 109),Z1782,(R Z2963 u125 125),(R u109 Z651 109)⟩,⟨Z935,Z2053,(R u63 Z3267 63),Z935⟩,⟨Z1212,(R u109 Z2362 109),Z3958,Z1212⟩⟩,⟨⟨Z405,(R u93 Z1490 93),(R (R Z2804 u114 114) u117 117),Z4135⟩,⟨(R Z750 u143 143),Z1850,(R u63 Z3030 63),(R Z750 u143 143)⟩,⟨(R u18 Z974 18),(R u34 Z2122 34),Z3756,(R u18 Z974 18)⟩,⟨Z1231,Z2435,Z3982,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1256 u29 29),Z2472,(R Z3996 u107 107)⟩,⟨(R u65 Z443 65),(R u94 (R u93 Z1530 93) 94),(R u63 Z2815 63),Z4140⟩,⟨Z781,(R (R Z1901 u97 97) u117 117),(R u127 Z3055 127),Z781⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),Z3868,(R u82 Z1000 82)⟩⟩,⟨⟨Z172,(R u94 (R u82 Z1325 82) 94),Z2594,(R Z4029 u117 117)⟩,⟨Z522,(R u63 Z1572 63),(R Z2880 u184 184),Z522⟩,⟨Z814,Z1985,(R (R Z3200 u30 30) u190 190),Z814⟩,⟨(R u82 Z1115 82),Z2242,Z3917,(R u82 Z1115 82)⟩⟩,⟨⟨Z275,Z1377,Z2643,Z4049⟩,⟨Z607,(R u34 Z1715 34),(R Z2934 u185 185),Z607⟩,⟨(R u82 (R u65 Z862 65) 82),Z2039,(R u63 Z3241 63),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1178,Z2329,(R Z3940 u79 79),Z1178⟩⟩,⟨⟨(R Z348 u79 79),Z1423,Z2720,Z4110⟩,⟨(R u109 (R u93 Z664 93) 109),(R u34 Z1802 34),Z2997,(R u109 (R u93 Z664 93) 109)⟩,⟨Z951,Z2058,(R u63 Z3272 63),Z951⟩,⟨Z1217,Z2368,(R Z3964 u79 79),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u93 Z1268 93),(R (R Z2482 u111 111) u128 128),Z4010⟩,⟨(R u65 Z450 65),(R u94 (R u93 Z1535 93) 94),(R u63 Z2823 63),(R Z4156 u124 124)⟩,⟨Z785,(R u98 Z1937 98),Z3079,Z785⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3899,(R u82 Z1011 82)⟩⟩,⟨⟨Z184,(R u94 (R u82 Z1332 82) 94),(R Z2619 u179 179),Z4033⟩,⟨Z541,(R (R Z1629 u30 30) u160 160),Z2888,Z541⟩,⟨Z818,Z2003,(R u94 Z3222 94),Z818⟩,⟨Z1129,(R (R Z2272 u107 107) u124 124),Z3922,Z1129⟩⟩,⟨⟨Z308,Z1387,Z2647,Z4070⟩,⟨Z614,(R u98 Z1736 98),Z2946,Z614⟩,⟨(R u82 Z902 82),Z2043,(R u63 Z3245 63),(R u82 Z902 82)⟩,⟨Z1182,Z2344,Z3946,Z1182⟩⟩,⟨⟨Z383,Z1432,(R Z2726 u181 181),(R Z4115 u107 107)⟩,⟨(R u94 Z714 94),(R u98 Z1828 98),(R (R Z3017 u114 114) u124 124),(R u94 Z714 94)⟩,⟨Z961,Z2064,Z3498,Z961⟩,⟨Z1224,Z2381,(R Z3972 u79 79),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1277,Z2488,Z4017⟩,⟨Z488,(R u94 Z1540 94),(R u127 Z2840 127),(R (R Z4160 u117 117) u124 124)⟩,⟨Z789,(R u98 Z1948 98),(R Z3094 u188 188),Z789⟩,⟨(R u93 Z1051 93),(R Z2191 u171 171),Z3906,(R u93 Z1051 93)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1364 u155 155),Z2628,(R Z4039 u107 107)⟩,⟨(R (R Z561 u79 79) u107 107),(R u94 Z1643 94),(R Z2906 u128 128),(R (R Z561 u79 79) u107 107)⟩,⟨Z822,(R Z2009 u111 111),(R u63 Z3233 63),Z822⟩,⟨Z1156,(R u109 Z2309 109),(R Z3929 u107 107),Z1156⟩⟩,⟨⟨Z329,(R Z1392 u95 95),Z2679,Z4076⟩,⟨Z618,Z1763,(R Z2959 u125 125),Z618⟩,⟨(R u82 Z910 82),Z2047,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R u82 Z910 82)⟩,⟨Z1202,(R u109 Z2358 109),Z3955,Z1202⟩⟩,⟨⟨Z402,(R u94 (R u93 Z1478 93) 94),Z2793,(R Z4121 u107 107)⟩,⟨(R Z747 u143 143),(R u98 Z1838 98),(R u63 Z3024 63),(R Z747 u143 143)⟩,⟨Z966,Z2100,Z3639,Z966⟩,⟨Z1228,(R u63 Z2399 63),(R Z3978 u79 79),Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1303 18),(R (R (R Z2539 u97 97) u114 114) u117 117),(R Z4023 u107 107)⟩,⟨(R Z510 u66 66),(R u63 Z1560 63),(R u127 Z2852 127),Z4164⟩,⟨Z793,(R Z1979 u167 167),(R u63 Z3135 63),Z793⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2223,(R Z3913 u117 117),(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u65 Z233 65),Z1370,Z2633,(R Z4045 u117 117)⟩,⟨Z595,(R u34 (R u1 Z1666 1) 34),(R Z2910 u128 128),Z595⟩,⟨(R Z827 u79 79),Z2020,(R u63 Z3237 63),(R Z827 u79 79)⟩,⟨Z1167,(R (R u109 Z2324 109) u111 111),Z3936,Z1167⟩⟩,⟨⟨Z336,Z1401,(R (R Z2695 u114 114) u124 124),(R Z4103 u107 107)⟩,⟨(R u93 Z652 93),Z1791,(R Z2964 u125 125),(R u93 Z652 93)⟩,⟨Z941,Z2054,(R u63 Z3268 63),Z941⟩,⟨Z1213,(R u109 Z2363 109),(R Z3959 u124 124),Z1213⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2806,(R Z4136 u117 117)⟩,⟨Z777,Z1852,(R u63 Z3031 63),Z777⟩,⟨(R u18 Z985 18),(R u34 Z2128 34),Z3793,(R u18 Z985 18)⟩,⟨Z1232,(R Z2456 u176 176),Z3983,Z1232⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
