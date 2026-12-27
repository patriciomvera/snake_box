import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2574159 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14027399305) (lf 141838208024582) (lf 141838208024582)) (node (lf 14429642887) (lf 136904298930377) (lf 14429642887) (lf 14429642887)) (node (lf 3959808043) (lf 1085498367919587504) (lf 3959808043) (lf 3959808043)) (node (lf 1515577) (lf 123155503644696) (lf 1515577) (lf 1515577))) (node (node (lf 900812294652502150) (lf 1712209) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 102814874558603) (lf 121510263619740) (lf 102814874558603) (lf 102814874558603)) (node (lf 279249568330465294) (lf 136905641320629) (lf 279249568330465294) (lf 279249568330465294)) (node (lf 103916399583387) (lf 1523770) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 11745222795) (lf 7718232147) (lf 11745222795) (lf 11745222795)) (node (lf 1228942) (lf 531481937547378758) (lf 1228942) (lf 1228942)) (node (lf 132503030849709) (lf 136904768684216) (lf 132503030849709) (lf 132503030849709)) (node (lf 864795044787683500) (lf 1884262) (lf 864795044787683500) (lf 864795044787683500))) (node (node (lf 12013756563) (lf 119311441649815) (lf 12013756563) (lf 12013756563)) (node (lf 1368103) (lf 136905372803273) (lf 1368103) (lf 1368103)) (node (lf 133603213615283) (lf 3178821) (lf 133603213615283) (lf 133603213615283)) (lf 178126521466952))) (node (node (node (lf 9799024774) (lf 1663114) (lf 9799024774) (lf 9799024774)) (node (lf 828746454143238280) (lf 9150562459341049888920) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 95669055742090) (lf 1990771) (lf 95669055742090) (lf 95669055742090)) (node (lf 106115288703129) (lf 105563585773596) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 11476787339) (lf 132506252353741) (lf 11476787339) (lf 11476787339)) (node (lf 103914386186389) (lf 576514084792041504) (lf 103914386186389) (lf 103914386186389)) (node (lf 131403519221903) (lf 7986896999) (lf 131403519221903) (lf 131403519221903)) (node (lf 1126003273486450858) (lf 136352327729216) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 114908697059465) (lf 117661972979858) (lf 114908697059465) (lf 114908697059465)) (node (lf 35736342732817) (lf 127008828350631) (lf 35736342732817) (lf 35736342732817)) (node (lf 106114751766673) (lf 974911) (lf 106114751766673) (lf 106114751766673)) (node (lf 532543) (lf 2031736) (lf 532543) (lf 532543))) (node (node (lf 46731190542357) (lf 118211594469526) (lf 46731190542357) (lf 46731190542357)) (node (lf 127004935774343) (lf 1117024664621220008) (lf 127004935774343) (lf 127004935774343)) (node (lf 133052988022930) (lf 95667175669776) (lf 133052988022930) (lf 133052988022930)) (lf 14228750536))) (node (node (node (lf 11208351879) (lf 14027432077) (lf 11208351879) (lf 11208351879)) (node (lf 972878684850667656) (lf 753690) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 15906250925) (lf 138005018599635) (lf 15906250925) (lf 15906250925)) (node (lf 136902151184537) (lf 105564793733166) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 112710479093899) (lf 123709085524113) (lf 112710479093899) (lf 112710479093899)) (node (lf 846763051944411276) (lf 15101296856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1071953480082866318) (lf 974951) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1548349) (lf 136353804124246) (lf 1548349) (lf 1548349))) (node (node (lf 936845489248256140) (lf 16443416787) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 53328528744465) (lf 1071984270166769830) (lf 53328528744465) (lf 53328528744465)) (node (lf 132504104607913) (lf 8658034801) (lf 132504104607913) (lf 132504104607913)) (lf 1581121)) (node (node (lf 1237015) (lf 123709622509769) (lf 1237015) (lf 1237015)) (node (lf 12416524455) (lf 16175194343) (lf 12416524455) (lf 12416524455)) (node (lf 12685090997) (lf 126453501706256) (lf 12685090997) (lf 12685090997)) (lf 127008023044231))) (node (node (node (lf 13356032135) (lf 655430) (lf 13356032135) (lf 13356032135)) (node (lf 10537361555) (lf 123709890863261) (lf 10537361555) (lf 10537361555)) (node (lf 8707709976289488486540) (lf 1126034063570387122) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 32439015923739) (lf 105565599039546) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 1171471) (lf 1080978823225868432) (lf 1171471) (lf 1171471)) (node (lf 990895282651824268) (lf 7718363235) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 62126769446959) (lf 136904835801273) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115557187741) (lf 136354475212896) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 12013707411) (lf 14832803989) (lf 12013707411) (lf 12013707411)) (node (lf 1417385) (lf 132506789404873) (lf 1417385) (lf 1417385)) (node (lf 7717953587) (lf 8657969217) (lf 7717953587) (lf 7717953587)) (lf 106115490054320)) (node (node (lf 10268893319) (lf 119311441666201) (lf 10268893319) (lf 10268893319)) (node (lf 15637881001) (lf 1974385) (lf 15637881001) (lf 15637881001)) (node (lf 7986421799) (lf 85772107743256) (lf 7986421799) (lf 7986421799)) (lf 14564270279)))) (node (node (node (node (lf 1138823) (lf 15638143177) (lf 1138823) (lf 1138823)) (node (lf 963853893275631750) (lf 123709622395033) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3154468875) (lf 1085498367919390896) (lf 3154468875) (lf 3154468875)) (node (lf 4362543129) (lf 131951596797976) (lf 4362543129) (lf 4362543129))) (node (node (lf 9597722763) (lf 7584096337) (lf 9597722763) (lf 9597722763)) (node (lf 12550627475) (lf 1843297) (lf 12550627475) (lf 12550627475)) (node (lf 279249018239107086) (lf 134706416484532) (lf 279249018239107086) (lf 279249018239107086)) (node (lf 138001394393259) (lf 123158187999296) (lf 138001394393259) (lf 138001394393259))) (node (node (lf 11745222791) (lf 133605092925651) (lf 11745222791) (lf 11745222791)) (node (lf 18143888220177) (lf 131407277777123) (lf 18143888220177) (lf 18143888220177)) (node (lf 106114751783081) (lf 16846315707) (lf 106114751783081) (lf 106114751783081)) (node (lf 864795044787683484) (lf 136355548954736) (lf 864795044787683484) (lf 864795044787683484))) (node (node (lf 14161240211) (lf 118761685926086) (lf 14161240211) (lf 14161240211)) (node (lf 3154452519) (lf 136905372803241) (lf 3154452519) (lf 3154452519)) (node (lf 133603213598867) (lf 3187075) (lf 133603213598867) (lf 133603213598867)) (lf 1679561))) (node (node (node (lf 9597689991) (lf 1679437) (lf 9597689991) (lf 9597689991)) (node (lf 972861642219094152) (lf 9150593986187708924056) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11879686315) (lf 138005152948451) (lf 11879686315) (lf 11879686315)) (node (lf 136902151184565) (lf 123155772080156) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 13624270987) (lf 123709085556881) (lf 13624270987) (lf 13624270987)) (node (lf 103914386186381) (lf 576514084523606048) (lf 103914386186381) (lf 103914386186381)) (node (lf 131403384971407) (lf 7986896983) (lf 131403384971407) (lf 131403384971407)) (node (lf 1126003273486450842) (lf 1572928) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 114910844559503) (lf 133055135768722) (lf 114910844559503) (lf 114910844559503)) (node (lf 53328528777233) (lf 1071984270166999238) (lf 53328528777233) (lf 53328528777233)) (node (lf 132504104607917) (lf 8590901310) (lf 132504104607917) (lf 132504104607917)) (lf 4362592303)) (node (node (lf 99516339626131) (lf 1777753) (lf 99516339626131) (lf 99516339626131)) (node (lf 95668787273862) (lf 16108069068) (lf 95668787273862) (lf 95668787273862)) (node (lf 12416622771) (lf 102264245534736) (lf 12416622771) (lf 12416622771)) (lf 1630279))) (node (node (node (lf 13355835527) (lf 15906611405) (lf 13355835527) (lf 13355835527)) (node (lf 972878684850651272) (lf 1810525) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12684992653) (lf 133605898215603) (lf 12684992653) (lf 12684992653)) (node (lf 864792845361676440) (lf 131953073193006) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 112710479126669) (lf 132505178546321) (lf 112710479126669) (lf 112710479126669)) (node (lf 990878240020267148) (lf 15101296848) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1071952929991475342) (lf 974935) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 35738222026781) (lf 1753174) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 936845489248239752) (lf 14832836821) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 53330676293657) (lf 1071983720075411622) (lf 53330676293657) (lf 53330676293657)) (node (lf 132503030800529) (lf 8658034785) (lf 132503030800529) (lf 132503030800529)) (lf 4722659250934311747616)) (node (node (lf 5838675991) (lf 136904298930391) (lf 5838675991) (lf 5838675991)) (node (lf 12416589993) (lf 16175194287) (lf 12416589993) (lf 12416589993)) (node (lf 16443187381) (lf 131951059927056) (lf 16443187381) (lf 16443187381)) (lf 117661167575174))) (node (node (node (lf 13745036271623) (lf 655374) (lf 13745036271623) (lf 13745036271623)) (node (lf 10537361547) (lf 123160135106764) (lf 10537361547) (lf 10537361547)) (node (lf 1433647) (lf 1099011914909499570) (lf 1433647) (lf 1433647)) (node (lf 279256166205636650) (lf 123157785346106) (lf 279256166205636650) (lf 279256166205636650))) (node (node (lf 3154255887) (lf 1080987069898653840) (lf 3154255887) (lf 3154255887)) (node (lf 10335993998) (lf 1884387) (lf 10335993998) (lf 10335993998)) (node (lf 62125695688721) (lf 136905574121688) (lf 62125695688721) (lf 62125695688721)) (node (lf 103916399599773) (lf 1835104) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 10403111059) (lf 531473140380483654) (lf 10403111059) (lf 10403111059)) (node (lf 1482921) (lf 132506789404841) (lf 1482921) (lf 1482921)) (node (lf 7718002739) (lf 8657838145) (lf 7718002739) (lf 7718002739)) (lf 12953551032)) (node (node (lf 14429659287) (lf 136903762043033) (lf 14429659287) (lf 14429659287)) (node (lf 15637749897) (lf 132507057856721) (lf 15637749897) (lf 15637749897)) (node (lf 531458844648685590) (lf 102264782405656) (lf 531458844648685590) (lf 531458844648685590)) (lf 15638012103)))) (node (node (node (node (lf 1204359) (lf 14564270217) (lf 1204359) (lf 1204359)) (node (lf 3246879176145877778452) (lf 136904298930329) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 96218878664843) (lf 1085498367650955440) (lf 96218878664843) (lf 96218878664843)) (node (lf 8120705081) (lf 1245208) (lf 8120705081) (lf 8120705081))) (node (node (lf 10403029131) (lf 6510223377) (lf 10403029131) (lf 10403029131)) (node (lf 12550627467) (lf 576514084792107088) (lf 12550627467) (lf 12550627467)) (node (lf 97318524510351) (lf 136355885252788) (lf 97318524510351) (lf 97318524510351)) (node (lf 138001260044443) (lf 126456722931776) (lf 138001260044443) (lf 138001260044443))) (node (node (lf 783705509597364358) (lf 118211795902611) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35736342732825) (lf 128108608643271) (lf 35736342732825) (lf 35736342732825)) (node (lf 106114751783057) (lf 1056887) (lf 106114751783057) (lf 106114751783057)) (node (lf 864795044787617948) (lf 1966192) (lf 864795044787617948) (lf 864795044787617948))) (node (node (lf 14161436819) (lf 118761685926038) (lf 14161436819) (lf 14161436819)) (node (lf 3154436103) (lf 1080992019110232232) (lf 3154436103) (lf 3154436103)) (node (lf 102266662445202) (lf 83572547584016) (lf 102266662445202) (lf 102266662445202)) (lf 1745097))) (node (node (node (lf 13355786375) (lf 14832771277) (lf 13355786375) (lf 13355786375)) (node (lf 972878684850667668) (lf 753746) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12684992683) (lf 138005152948435) (lf 12684992683) (lf 12684992683)) (node (lf 106115288604825) (lf 131951865233436) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 95117487743115) (lf 132505178579089) (lf 95117487743115) (lf 95117487743115)) (node (lf 121508719730843) (lf 123709890961617) (lf 121508719730843) (lf 121508719730843)) (node (lf 792729753094504590) (lf 974963) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1126003273486385306) (lf 126458199326806) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 792713258540826760) (lf 14564368595) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 53330676293661) (lf 1071984270166999206) (lf 53330676293661) (lf 53330676293661)) (node (lf 132503030833297) (lf 2056431) (lf 132503030833297) (lf 132503030833297)) (lf 516155)) (node (node (lf 954862087250813074) (lf 123709622509781) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 126455112851590) (lf 16108069036) (lf 126455112851590) (lf 126455112851590)) (node (lf 12685058227) (lf 105562780467216) (lf 12685058227) (lf 12685058227)) (lf 6912925767))) (node (node (node (lf 11208417415) (lf 14832738445) (lf 11208417415) (lf 11208417415)) (node (lf 1269787) (lf 6510321693) (lf 1269787) (lf 1269787)) (node (lf 15906349229) (lf 1126034063570518226) (lf 15906349229) (lf 15906349229)) (node (lf 1116994424494424216) (lf 136351119769646) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 112711552966797) (lf 132506252353681) (lf 112711552966797) (lf 112711552966797)) (node (lf 990895282651873428) (lf 15101264080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1450033) (lf 136905641238745) (lf 1450033) (lf 1450033)) (node (lf 106115557187765) (lf 126458870415456) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 10134659219) (lf 16443449557) (lf 10134659219) (lf 10134659219)) (node (lf 53330676293649) (lf 1908841) (lf 53330676293649) (lf 53330676293649)) (node (lf 132504104607889) (lf 8658034753) (lf 132504104607889) (lf 132504104607889)) (lf 4722659250934043246624)) (node (node (lf 10268893331) (lf 123709622509721) (lf 10268893331) (lf 10268893331)) (node (lf 11879653513) (lf 16040911023) (lf 11879653513) (lf 11879653513)) (node (lf 12685058197) (lf 136349106503696) (lf 12685058197) (lf 12685058197)) (lf 126457260597382))) (node (node (node (lf 40133852274697) (lf 5369282574) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550643867) (lf 123160135106716) (lf 12550643867) (lf 12550643867)) (node (lf 279249568330498086) (lf 1126033512673722546) (lf 279249568330498086) (lf 279249568330498086)) (node (lf 279256166205571098) (lf 131953878499386) (lf 279256166205571098) (lf 279256166205571098))) (node (node (lf 9731956875) (lf 1080987069898621072) (lf 9731956875) (lf 9731956875)) (node (lf 1261718) (lf 1982691) (lf 1261718) (lf 1261718)) (node (lf 62126769446929) (lf 136905574121656) (lf 62126769446929) (lf 62126769446929)) (node (lf 106115557138589) (lf 131956831289446) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 12013723795) (lf 531473140380385302) (lf 12013723795) (lf 12013723795)) (node (lf 1482925) (lf 136904835915977) (lf 1482925) (lf 1482925)) (node (lf 7717937171) (lf 3162371) (lf 7717937171) (lf 7717937171)) (lf 12953551024)) (node (node (lf 118207768879239) (lf 136904298930389) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400875) (lf 132506789224625) (lf 1400875) (lf 1400875)) (node (lf 531458844648587286) (lf 105563317338136) (lf 531458844648587286) (lf 531458844648587286)) (lf 14564335817)))) (node (node (node (node (lf 1204363) (lf 15638012041) (lf 1204363) (lf 1204363)) (node (lf 3246879176145877778440) (lf 8265118743802991411352) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 102815948431499) (lf 1085497268139327664) (lf 102815948431499) (lf 102815948431499)) (node (lf 66524816023577) (lf 102265050841116) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 10403045515) (lf 7583965201) (lf 10403045515) (lf 10403045515)) (node (lf 837755303000948874) (lf 576514084792107040) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 131403519221931) (lf 991351) (lf 131403519221931) (lf 131403519221931)) (node (lf 846779546229620890) (lf 131954281152576) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 97316511015049) (lf 133605092909203) (lf 97316511015049) (lf 97316511015049)) (node (lf 53328528777241) (lf 131407143526599) (lf 53328528777241) (lf 53328528777241)) (node (lf 132504104607919) (lf 1056831) (lf 132504104607919) (lf 132504104607919)) (node (lf 851282596235411612) (lf 1982578) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 15944596496403) (lf 118761685827734) (lf 15944596496403) (lf 15944596496403)) (node (lf 6912598055) (lf 1117020816129196200) (lf 6912598055) (lf 6912598055)) (node (lf 133053390684339) (lf 85771570872336) (lf 133053390684339) (lf 133053390684339)) (lf 1745101))) (node (node (node (lf 10134610055) (lf 15906513101) (lf 10134610055) (lf 10134610055)) (node (lf 7969822186296669536392) (lf 6174687258) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685025453) (lf 134706483716307) (lf 12685025453) (lf 12685025453)) (node (lf 136902151184553) (lf 1277980) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 112709673787531) (lf 132506252353737) (lf 112709673787531) (lf 112709673787531)) (node (lf 121508719730837) (lf 123709823844560) (lf 121508719730837) (lf 121508719730837)) (node (lf 1071953480082866342) (lf 7986798679) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1126002723126591642) (lf 131955757547606) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 936828446616682632) (lf 14832804051) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35736342700049) (lf 1044962122311188646) (lf 35736342700049) (lf 35736342700049)) (node (lf 106114751733905) (lf 2048238) (lf 106114751733905) (lf 106114751733905)) (lf 516143)) (node (node (lf 954862087519248530) (lf 136903762043093) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879653543) (lf 15906472108) (lf 11879653543) (lf 11879653543)) (node (lf 16443154611) (lf 123154966773776) (lf 16443154611) (lf 16443154611)) (lf 127008023060679))) (node (node (node (lf 13355901063) (lf 8707854109071898132620) (lf 13355901063) (lf 13355901063)) (node (lf 3959660571) (lf 123709890928797) (lf 3959660571) (lf 3959660571)) (node (lf 15906218125) (lf 1126034063570518194) (lf 15906218125) (lf 15906218125)) (node (lf 1531963) (lf 1425454) (lf 1531963) (lf 1531963))) (node (node (lf 918828891648401546) (lf 1008921229187940496) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 990895282651873420) (lf 123709823844560) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737416622097) (lf 136905641107641) (lf 35737416622097) (lf 35737416622097)) (node (lf 106115557187757) (lf 131956428636256) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 10403094675) (lf 16443482325) (lf 10403094675) (lf 10403094675)) (node (lf 160532187676712) (lf 136905372803303) (lf 160532187676712) (lf 160532187676712)) (node (lf 1466419) (lf 8657969249) (lf 1466419) (lf 1466419)) (lf 106115557171377)) (node (node (lf 118207768879251) (lf 136903762043081) (lf 118207768879251) (lf 118207768879251)) (node (lf 15637815465) (lf 131957436235950) (lf 15637815465) (lf 15637815465)) (node (lf 16443220149) (lf 1179664) (lf 16443220149) (lf 16443220149)) (lf 14027399367))) (node (node (node (lf 900812294115631238) (lf 573454) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 102814874558611) (lf 123160135041180) (lf 102814874558611) (lf 102814874558611)) (node (lf 279249568330498062) (lf 136905641320661) (lf 279249568330498062) (lf 279249568330498062)) (node (lf 103916399648923) (lf 136351925076026) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 9731956871) (lf 1728595) (lf 9731956871) (lf 9731956871)) (node (lf 1261710) (lf 1892455) (lf 1261710) (lf 1261710)) (node (lf 106114751783085) (lf 136905573990584) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115557073053) (lf 136354877866086) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 14161207443) (lf 119311441748119) (lf 14161207443) (lf 14161207443)) (node (lf 12081004712) (lf 136904835915945) (lf 12081004712) (lf 12081004712)) (node (lf 102816485367955) (lf 3178789) (lf 102816485367955) (lf 102816485367955)) (lf 12953518256)) (node (node (lf 14429642899) (lf 123709622493337) (lf 14429642899) (lf 14429642899)) (node (lf 3154485291) (lf 1085498367919587536) (lf 3154485291) (lf 3154485291)) (node (lf 531458844245934102) (lf 117657945423896) (lf 531458844245934102) (lf 531458844245934102)) (lf 15638077641)))))
set_option maxRecDepth 65536 in
private def p2574159 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f609d813d0721 0x4f41b4813906d9 0xda61118218827b 0x4721e5c13703a9) (w 0x4e40ea43cd81ce 0xf4614a838c879f 0xec21e9c0790181 0xefa1d8c333064e)) (q (w 0x47a1dfc3270662 0x58c00443d58202 0xf660b9832487af 0xf6e0fb81fd04cd) (w 0xe821eec16b02c9 0x3021efc3ab0372 0x1ec05e43e180f6 0xe5c020800887c7))) (q (q (w 0x6660cc817e87cb 0x71a1f3c22f0569 0xfa60ed81df021e 0xcfa1f5c13f03b9) (w 0x6141dc43ed84f6 0x4fc06f43b98746 0xfc602080be87df 0xe421f9c0750179)) (q (w 0x28c0044391839e 0xd641d443f5814a 0x52c0ee43a986a2 0x964057806e87ef) (w 0xe3a057c05502ea 0x91413241b38366 0x7f4101830487f3 0x36406e819487f7)))) (q (q (q (w 0xc0410782ee87fb 0xd8c1ae43ff860a 0x35c000835f06bb 0x7a06bc0ff0206) (w 0x55c0bd40ff840a 0xd8e070817c86bf 0x482200c0e70245 0x6140ea440381ce)) (q (w 0x101609d811e830b 0x14a203c07302f5 0x4dc1b94205840a 0x4de08d81390726) (w 0x7a2204c26d0561 0x7a2205c26d04e2 0x5cc191440d8502 0x2f2207c33b0682))) (q (q (w 0x18405e441180c6 0x105601d811e8827 0xb9220bc18102f5 0xb9619d833f01f2) (w 0x77220cc0f70681 0xd8220dc1df02e2 0x6c0f0800106ba 0x21c0348067003a)) (q (w 0x76a000c0c3010a 0x6e1ee816502da 0xac200ec2f50575 0x8bc0f44067849e) (w 0x21601e80be80d3 0xac2043c1bf0171 0x30205cc2b5041a 0x76a02dc0bf00b6))))) (q (q (q (q (w 0xac20f0c1df021e 0xad21aec2b303fa 0xd6c1d5436183fe 0xa740f3829e883b) (w 0xa7e12b8314853b 0x107e19d80f9067d 0xb42210c22b0565 0x992168c1ff03ee)) (q (w 0x84c177442384e6 0x109e111821a884b 0x7a2214c2d70609 0x1032141c28304fe) (w 0x8a4034440d84fa 0xbfc088842480d3 0x2c0104229860a 0x2ea215c05300a2))) (q (q (w 0x88410c40bb807a 0xbee17d833a885b 0x5e131801704c9 0x77a217c0d3054d) (w 0x7d4131443181f2 0x9cc1724017802e 0x10ce13982ae85cb 0x96a21ac2230549)) (q (w 0x640f9443783da 0xcea0f9c2cb059a 0x254147443985ae 0x10f604a82908877) (w 0xc5418e816f0649 0x10fe139801682df 0xa42160c1ed0581 0xb5c17f4441812e)))) (q (q (q (w 0x11160c181d48887 0xc0a223c3330695 0x43408444498426 0xa7a225c1af0356) (w 0x94418e429f849e 0xbc41a74251862e 0x98c163834e889b 0xc1408882ee889f)) (q (w 0x61c0e942ef85fe 0x74e18f8438830f 0x92217fc1bf03b9 0x194124445180be) (w 0x1540ba806c88a7 0x15605e80b3016e 0x422210c2990841 0xa4c14841098052))) (q (q (w 0x8a222bc09708ab 0x9f40e9445985ae 0x117615c82c088b7 0x117e0c5818f01bd) (w 0xa3a230c2410519 0x113400b4463812e 0x10de120843688cb 0x2f2233c03f0181)) (q (w 0x6dc0ee446980e2 0x9f4158446b8296 0x11be009826888db 0x992238c23f0519) (w 0x8fc131447380f6 0xda423ac28d03d6 0x98c02f824a86d3 0xb64165447784ce)))))) (q (q (q (q (q (w 0xa3a16cc1ef05e2 0xb2a23cc095047e 0x6f406f447b83de 0x11fe0f7826288fb) (w 0x99a240c2230555 0xf5c0d7448383e2 0x121e03482b2890b 0x76c04880af0125)) (q (w 0x2be20484868123 0x10260f281f708ed 0xaa2244c0810905 0x64075448b8446) (w 0x116200cc2cd0596 0x9bc0f4445985e2 0xb7423d427784ee 0xb2c0fc81f288f7))) (q (q (w 0x123e0c881de891b 0x10e4248c257081d 0xb84207449385ae 0x3c4075449583ca) (w 0x125e13382cf002a 0x1840b444998682 0x103a24dc1a9035a 0xc8a207c1e503fe)) (q (w 0xa4c21d432382ee 0x10de19484368877 0xc6217bc2f7069d 0xc5a18cc32102c2) (w 0xfe2229c31508a6 0x6440ed43f980fe 0xa1e1268286893b 0xf7224fc24704c9)))) (q (q (q (w 0x5b40b244a180ba 0x12960bb81da8947 0x92a023c047003d 0xa5414844a7849a) (w 0x12ae0c783408953 0x76c191c2570645 0x5dc19e44ad867e 0x5402f8008895f)) (q (w 0xa6414b81e88963 0x12d61a1844c8967 0x12de12a824d0629 0x92225cc1410261) (w 0x27405f4249849a 0x93612684508977 0x76a228c18d03bd 0x12fe0de84bd8312))) (q (q (w 0x6aa17fc14905fd 0x6f40ed44c182c6 0x3ec103842a8987 0xc8418b405380a6) (w 0x4c13340fb82c2 0x44c01b44c58182 0xe0201bc0b3016a 0x2d60c183b904f6)) (q (w 0xcea070c0e10241 0x12c413341218922 0x3c00443b984c6 0x129c133449180ba) (w 0x12c60408008894f 0x7d2263c05d0011 0x7e6134826503f2 0xb4a264c07f0179))))) (q (q (q (q (w 0xb3a169c0110026 0x1c04140e181c2 0x5406044cb8006 0x46608c80de899b) (w 0x2fa267c4cb0181 0x7241c844d18136 0x12061ab84808723 0xfba269c3590789)) (q (w 0x10c06043ef8286 0xbd407644d580f2 0xe8226bc131025a 0x6dc06f44d9839a) (w 0x69c1a1816889b7 0x89c10d44dd835a 0xc5c12883d889bf 0x104021800884a3))) (q (q (w 0x138e052800889c3 0x6a2272c2250551 0xe3a273c16b02e2 0xfd41cd44e9852a) (w 0x13b6034830489d7 0xa82266c4cd09ad 0x26426444d783ca 0x7e612381f889df)) (q (w 0x2fc03f808109c5 0x28c26444e38182 0x13c6095834e8993 0x138e26484e109c5) (w 0x6b2260c3430981 0x6b605280bf0052 0xe5a279c2f10575 0x2e415044f5839e)))) (q (q (q (w 0x69a27cc2b109ef 0x6aa27dc0bf0922 0x37a248c0bf0922 0x13f6079810b8216) (w 0x136a0d6c1ad0921 0x6840964491836a 0x6d40ed41a183ba 0xd3c0d2813289b7)) (q (w 0x13fe07a8088834b 0x69a280c03909bd 0x50c06f81b502be 0x2fa0afc125027e) (w 0x138405f45038146 0x7241d5450589ea 0x6d427381da8a0f 0x4cc096834d07de))) (q (q (w 0x49c0d041338086 0x30400a81a4824f 0x68627a80430a0a 0x30400a81270265) (w 0x141427a80430342 0x141405280090a0e 0x77c07880de802b 0x140c00a4127836a)) (q (w 0x6860f184d68267 0x77202ec05d0179 0x13a41dd41a5824a 0xd760d0835c87df) (w 0x135e27a84f10265 0x6ba093c127025d 0x5405184d700ba 0x6dc0af812689af))))))) (q (q (q (q (q (q (w 0x13d4099800709f6 0x135c05e834d0a0e 0x69200ac0150146 0x141c26b80150346) (w 0x77a00ac4f50266 0xaf41664127831e 0x8c40f441338686 0x78c11e415f8456)) (q (w 0x79c11b41a38476 0xb5c1788300834b 0xc1c17882e68463 0xd6c22242378606) (w 0x8f60c7833c8477 0x13e2119c23303d1 0x7d2173c2b104ae 0x92e1258477000a))) (q (q (w 0x3e4174c20305d1 0xb740f444458672 0x70c06e81c488ef 0xeec1a983c88387) (w 0xd4e20e83ba838b 0x8e211dc0d30475 0x7a26bc1e503ce 0xa0c1f344f18402)) (q (w 0xb8c1ff428383c6 0x13ee17a834e89eb 0x932281c40b0569 0xbc4221424d84be) (w 0x3ee1a180fa84bf 0x4ca221c07908cd 0x7f42044133869a 0x2d60e880b48813)))) (q (q (q (w 0x13d2245c3570915 0xd5c1a544f581b2 0x141e179834e8a0b 0xf3a11dc1c90475) (w 0xd2a1acc3590396 0x3c23743cf8656 0x4b6266812c88df 0xdda266c3fd03b1)) (q (w 0x7b41e04509844a 0x143606383888a17 0xcf2287c22706dd 0xa6420544a5894a) (w 0x7fc0fe83408a23 0xac407a80908a27 0x62c06f451583be 0xdea11ec33d047a))) (q (q (w 0xad228bc1cd002a 0x7340ce451984e6 0xca6194845c833b 0x49a1eac1cd07a9) (w 0xbc400c451b82a2 0x31c1b2451d85ae 0xec10d451f8196 0xb3617882cc8a43)) (q (w 0x12aa1ecc25507b1 0x12400f452385be 0x8c08c40498402 0x4f41d341198052) (w 0x5240ee4137826e 0xe9e0f6821c827b 0x44608b811100a1 0x27408bc1ad0179))))) (q (q (q (q (w 0xfce04c83f2835b 0x6b2292c09b0109 0xa1419f41b98372 0xac414b815e8a4f) (w 0x16c26780a68a53 0xcfa295c0bf099f 0x130a296c3210316 0x804182452f8316)) (q (w 0x8d415b4207840e 0x11b62368486860b 0x7a2298c18b03b5 0xc0e18183fb0426) (w 0x66a1fdc053060d 0x14ce0ad819b839a 0xacc15a82990819 0xc0e12983028a6b))) (q (q (w 0x37a116c22d0465 0x14a20a6c153029a 0x54e2108535081a 0x8ce08a810f0461) (w 0x896112822306e5 0xd9a210c2d70681 0x22a294c0cd01aa 0x6aa045c25304b2)) (q (w 0x5dc19f416182c2 0x14e619983b28a6f 0xeb619983310759 0x2ea29dc2950915) (w 0x4541ff40bb8136 0xe441a5453d8602 0x1506190833c8a7f 0xd2a180c1150601)))) (q (q (q (w 0x52c06f4543877e 0x151e1ab83c48a8b 0x4f2193c3270791 0x3441b3413d836e) (w 0x37a28fc51f06f2 0x13a424545498292 0x152e0a7812689d3 0x15361bb80d10709)) (q (w 0x153e1c180c70719 0x2c405b825900d9 0x9660df847c8163 0xffa080c1010741) (w 0x3640a882db85b6 0xbac107811088fb 0xc040ee411185da 0x80401042eb8296))) (q (q (w 0x118a026c04d00a2 0x6fc1fb4301847e 0x154604d80bc88c7 0x4da024c00b0091) (w 0x53c2a441378236 0xc661a183188a93 0xf2a28ac18d0a29 0x73c20141cb8396)) (q (w 0xb0619782c08797 0x103a0c2c1c90309 0xd540c241c983fa 0x6960f281a4830b) (w 0x7f62378013094d 0xa92201c13b07a9 0xec1d3440f844a 0x25e04b838e894f)))))) (q (q (q (q (q (w 0x121a2a9c0270089 0x2f213fc2b104fe 0xe9a243c0c10aa6 0x10aa1d3c03b044e) (w 0x7a102c2b5040a 0x13c40494207840e 0x6fc1f54093856a 0x10ae23f81e887d7)) (q (w 0xdea23fc0d106d9 0xdf2278c39901a6 0x3fc044447f88fe 0xf6418d40ff811a) (w 0x354069836487b3 0xe24065836c8aa7 0x140fe40cb8a52 0x9b4126816e83fb))) (q (q (w 0xc7c172452984e6 0x7260e4823885cb 0x100a0fac1fb03e9 0xe541cf83c30076) (w 0x3241b241fb86ea 0xe56040846686eb 0xd9a1cfc03907a9 0x127a1b3c0c5019e)) (q (w 0xdd41bc43c380fe 0x100e16b848c86eb 0xb5c16680ef09e9 0x90c21f42cd8a3a) (w 0xc6a21fc27303a6 0x1312233c24f04ae 0x7dc131448d8102 0xe7e09d839e893f)))) (q (q (q (w 0x5a262c0a50109 0x6141e444f5849e 0xdd61b38374830b 0xd2a22ac09508a9) (w 0xd441e2451d864e 0xcec18682628aab 0x12c22abc1ff03ee 0x115405e84b180fe)) (q (w 0xe6422083888ab3 0x98c0f5821c8ab7 0x13e41108039049e 0x87622a82b5017e) (w 0x73c0fd85550a85 0xc441658557072e 0x8e40ff81f704c6 0xa6415a83f100d2))) (q (q (w 0x1564042821d052e 0x7ee1a1834d08aa 0x4e009800f04cd 0x8620ffc0970521) (w 0xeec149850908ea 0x12341e180088433 0x7ec14e82190a4a 0xdbc1cf839683f7)) (q (w 0x26c29283f109a2 0x156a10cc3b70012 0xc0c2598135030a 0xa4c156827304e2) (w 0xeec0fd8343069a 0xea40d98186830b 0xeac1e483850966 0x9d413981cd078a))))) (q (q (q (q (w 0x6141dd81fb04e2 0x61e062838e830b 0x9c413a83850966 0x7ec0c283bb0756) (w 0x9c425981fe830b 0x8760fd81b38526 0x130c25f83390515 0xc0c0a8823981be)) (q (w 0x118c0f1820d0452 0xd3410e829d0536 0x6160c281fb04a6 0x2f403f80810431) (w 0x6cc14e8291012a 0x6160fd8293030a 0xe427083d5072d 0x10f405e80bf00fe))) (q (q (w 0xd3418181350526 0x94c151829b041a 0xf1210cc18503f6 0xa4c10c821d886a) (w 0x61420e81fb04d6 0x118c07b82388433 0x78c1a682290606 0xa74129829b041a)) (q (w 0x114406f42398546 0xb2e17f84bf0a92 0xa2c297854b01bd 0xa8c11282ff0596) (w 0xa4c11c8547054a 0xa6c0f1829d04d6 0x7ec12981850546 0x6161a183a10432)))) (q (q (q (w 0x12ca0fdc301002d 0x13d4150421987ce 0x6840c280b9089a 0xa9621f84f88473) (w 0xa6a11cc2190471 0x10e20f1c1e303ca 0x33c1b742cb8642 0xdda180c5530702)) (q (w 0x5a1cfc5090a42 0x614149844d08e2 0x112211cc23903c6 0x123c02943a9841a) (w 0x84c1068155060e 0x4ec1e54053842a 0xa6423b833a8277 0xc3c24c43cb852e))) (q (q (w 0x12cc21582dd03de 0x107614b82990796 0x10d619d82c50629 0x10660c78419024d) (w 0x98a20ec4fb0839 0x95e1278257086a 0x11ea0ffc29303fd 0x10d61a0849705ea)) (q (w 0xe3a21fc3690775 0x7ee14981a103f6 0x10741e483510a39 0xf140e6818503fe) (w 0xf14149843f0472 0x15541e441ff8472 0xe5c01c813a86a3 0x2404d83f109a2)))))))) (q (q (q (q (q (q (q (w 0xf6c1e083c50102 0x91c14b815f06ee 0x12cc15a81f704c6 0x4ee0ff823903f6) (w 0x1c420080e70331 0x2f401c801307ca 0xcc41478095017e 0x91c1e081cd0526)) (q (w 0x4ec0f18017047e 0x614226413b83fe 0x146c23180de8333 0x7fe23c80bc83f7) (w 0x4ea11cc2ff01bd 0x10f405e41b38366 0x78c149828b00f6 0xa2e0d9813b04a6))) (q (q (w 0xa2c13d842f0709 0x9ac14983ab06a6 0xa3e09d81b30776 0xa4c29781fb0439) (w 0x141c1cf8396843b 0x61410e854700a6 0xa6c147828b04d6 0x94c0d9829d0776)) (q (w 0x11041c540538276 0xc0423f83a28277 0xf241aa83aa8367 0xa2e27c829c843b) (w 0x614145824f08c9 0x14a40ff428b8342 0x94c22682bb02de 0xa740c282930516)))) (q (q (q (w 0x24262836483ff 0xd9a145c0c50192 0xde400480a5010a 0xfc1ba428b8516) (w 0x132414580810182 0xa3e02983a08517 0x8de11b8431060d 0xd4419380150695)) (q (w 0xa920ffc28f03fe 0x7fc14e81a104e6 0x9cc12b82e4854b 0x6840c282a509f2) (w 0x68614e81ff04e6 0x7fe17880d905b5 0x141a03ec07d0905 0x13941b64257830a))) (q (q (w 0xa961eb844a853b 0x95c1df821d0a7d 0x9cc10c42db8332 0x2d40e5836e8433) (w 0xcd4183814d054e 0x8fc00b831504d6 0xd4c15d80fb051a 0x132401f8008816b)) (q (w 0xe8c14e8525017e 0x95c1498397016a 0x84c106835303c6 0xaec14f82190536) (w 0xa3c0d0809d0332 0x6ca05ac18505b6 0x4240d784c70a4a 0x45c05e81bb0102))))) (q (q (q (q (w 0x2741f180b5017e 0xb6c147821904ae 0xf8a05ac1850342 0x9d415a414d813a) (w 0x6140dc828e8333 0x147205ac1a1016a 0x61427d821d0722 0xb740f7843483c7)) (q (w 0xf2c215830f0966 0x7be14b829904e6 0x113a106c18509f5 0x2840584219830a) (w 0x27c26040a18012 0x85413d83190142 0x204134409f84ee 0xe8410c809f03e2))) (q (q (w 0x27e02981a103c6 0x8fc189843b0355 0x14c0c283a1013e 0x2860f5821e813f) (w 0x4240d7831304c6 0xe840c280bf0072 0x149420741ab80a6 0x9ac1dd84c90012)) (q (w 0x6ec05683530356 0x6840f783a1013e 0x78c1498053016a 0x11bc05f41ab841a) (w 0x6ac001844b0626 0x14c1d0809f015a 0x27e10681850342 0x122c278827b06d1)))) (q (q (q (w 0x6b40d5c39d0736 0xaa20f5c29303de 0x14941dd82250366 0x2fc08481af07ae) (w 0x4260dd8353029a 0x37c1dc82df059d 0x6ec084800303e2 0x6ac07d81eb015a)) (q (w 0x382084c29303de 0x149406f813705be 0x2f4152803904c2 0xe441cb80fb017e) (w 0xb7c07482ce81c3 0x6ec07081f101be 0x3ec08481ad015a 0x7bc106809f0356))) (q (q (w 0x14c0c2829303c6 0xe8204fc0b50342 0x14c0c2809f0372 0x4ac242409f8342) (w 0x27425d83f10086 0x14c1d082f7069e 0x6140d080b5013e 0x27e26983aa80a7)) (q (w 0x2b61278253002d 0x92a05ac5470775 0x3860298017015a 0x12aa008c01101d9) (w 0xd1412d40e985c6 0x924126841081db 0xd14039825c8213 0x114c19080de8257)))))) (q (q (q (q (q (w 0x7b4135812a830b 0x68612f83b30782 0xe120d5c3d50731 0x103410982850342) (w 0x68628c846d056a 0x2f408c8061014d 0x5ac0e184a10182 0xaec14f84670686)) (q (w 0x107c19f82fb05fa 0x12cc18f845b0676 0x68411782ad00d2 0xc1a08cc46d078e) (w 0x68606c80f3084a 0xc6c00d84a10825 0x10e419f824f0576 0x11b408c82e709f2))) (q (q (w 0x46423183c70686 0x46429680e901be 0x13da00dc34f078e 0xa7c029818508c6) (w 0x3a400d834d09e6 0x6e1e3846d0232 0xc8419b81e101bd 0xd3c279851b08a6)) (q (w 0x9cc13e83c70232 0x1424340e98036 0x5b418d8249049a 0x51c25981db07d2) (w 0xcd419c81df02aa 0xd0c22c82290576 0xf1c08c80e9069a 0x6c156828104e6)))) (q (q (q (w 0x7b4095401b88da 0x47e1a3811e81d3 0x64a095c00f03f9 0x12c4060417382e6) (w 0xc0c15a418589a2 0x6b617984b88327 0x10a20ddc2210555 0xaf420141c385e2)) (q (w 0x1d603a800883c7 0x3e40a881a103bd 0x1040d641eb83be 0x73400a8398835b) (w 0x46412080ec839b 0x87413983b304d6 0xecc2858353013e 0x78c1a9821d04e6))) (q (q (w 0x9cc04f81190612 0xf02076c353043a 0x46407682f1086e 0x9cc1d9826b013e) (w 0xca2076c353043a 0xf041d9822905aa 0x46418482af0926 0x87404f80ed06a6)) (q (w 0xb5c22e83c083c7 0x87408c834505aa 0x7be1a9809f0766 0xf020fec42d03c5) (w 0x7bc0fe81ed03e6 0xc240f1822f057a 0xd4c10e809f0232 0x10b415741e38766))))) (q (q (q (q (w 0x7b407683090242 0x78c17883c10766 0xd4c10e809f0232 0x48416a82c08243) (w 0x78c17883c10572 0x87404f81190766 0x124c056412186a6 0x48424a8069015e)) (q (w 0x3b41a981190612 0xd4c15a809f043a 0x139c24d409f81da 0x3b604f834a815b) (w 0x15208cc3b10695 0x12cc13f412189ae 0x5c425741e38506 0x7ce162833a83df))) (q (q (w 0xd140ea81790239 0x62c2a0411d8692 0x75601d84de82f3 0x5ce19d81730681) (w 0x460988011025d 0x4cc15e80f10031 0x13f40ed4019869a 0x84405940f183ba)) (q (w 0x7f622a82b28263 0x83601c8221017e 0x846149843d017d 0xd4210ac53506a1) (w 0xa94191421984e6 0x4a407b833d0996 0x6dc06f845f024e 0xd3404f8117036a)))) (q (q (q (w 0x45e05e800f06a2 0x45c094c4410739 0x84410c838d0526 0xd4414282b3042a) (w 0x8840fe8221056a 0x86415a4117876e 0x4ce099834e83fb 0x4cc074c0e90779)) (q (w 0x49c07780f707d2 0x9ac1d7809f031e 0x8460f0809e8267 0x3a613580e9075d) (w 0xe7200cc3430031 0xe4c074801907aa 0x111404f8135027e 0x7740db812881d3))) (q (q (w 0x37c108834f01d2 0xa4c04f81fd0266 0xa141c18215071a 0xe72074c2b3056a) (w 0x62c0ed81b508ae 0xe3415980e9013e 0x88408b8351042a 0xa9a074c3b7041a)) (q (w 0x143c1db411787de 0xb40264129844a 0x4ec1cd40038006 0x10341a0402d87de) (w 0x4ee0a381de8267 0x27a0fec2f108f9 0x4140d6420d88be 0x6b60e783cc820b))))))) (q (q (q (q (q (q (w 0xaaa001c0d90005 0x3e40d041cf86ae 0x856195825c8343 0xd4210cc3430549) (w 0x124404f420d841a 0x87e17882cc843b 0x48a117c30f04c5 0x4541fd41238076)) (q (w 0xd7411b423f8226 0x52c0ee811508c6 0x2c601180b08483 0xddc1d983a70781) (w 0xebc25383bc8493 0x926124837301d2 0x3ae07580ef03fd 0x822077c33106e1))) (q (q (w 0x434097402b8056 0x92e19883c083ff 0xc920ddc1bb042d 0x734076425584aa) (w 0x73606882aa81db 0xe2c1d180c906dd 0x2c06040c98196 0xc7c0f4400b80f2)) (q (w 0x32e09482aa80f3 0x7e2114c34d0451 0x62c26d41f9800a 0x8c410781c284af) (w 0x8ee11d838484b7 0xdf212ec1fd0a89 0x3361bc8381019a 0x582062c0c50715)))) (q (q (q (w 0x14c1584161836a 0x286050826884bf 0x86c11084330251 0xecc029832705f2) (w 0x98619683c70666 0x7a424480eb05a1 0xbc40d2820f04ee 0xddc28481cc81d7)) (q (w 0x8ec1d541a5868a 0xe141dd81a502aa 0x4d413d827304d6 0x69619383330766) (w 0xecc0d2825b04ed 0x141a0d2c3270666 0x7a407582d90616 0x8c40e1825b045a))) (q (q (w 0x7dc11782d881d7 0x70e17882ef03d2 0x974187847302e5 0x3cc16b82cb0872) (w 0x50406f41738842 0x10840798173043e 0x13b407540f38596 0x6940e9843901e6)) (q (w 0xccc1d9832705ae 0x3ae178832d078e 0x9dc0e981c30871 0xc6a079c2d704b6) (w 0xc7c132833f0942 0x3ac1e041418486 0x90c00b40eb8662 0x5a0b9c1e504de))))) (q (q (q (q (w 0xd1408b4017893e 0x32e1a280ca834b 0xc9c13980eb04d6 0x45a0e1c3330766) (w 0xd1400481c30a4a 0x1fc040827304d6 0x70e19983b3064e 0xc5c1a682d30011)) (q (w 0x30404d809902ca 0x18418d4165817a 0x30401380a7048e 0x65c0b281cd817a) (w 0xcb41e3824b0386 0x68a0b2c3330766 0x2ac17682170096 0x76c0ef802b037e))) (q (q (w 0xcdc0d280bd0182 0x14c13b827302ca 0xc9c0e180eb04d6 0xcb41e383330766) (w 0xc8429781cc8057 0x70c19381970056 0xccc1d9832d078e 0x9a4188834e8057)) (q (w 0x692025c2c50586 0x26c02240ab84d6 0xfac17f80bd0182 0x9a411e81f10156) (w 0x12c13983110616 0x92c19381c30056 0xccc1d9832d078e 0x45c01a80868157)))) (q (q (q (w 0x91c187806d047a 0x2ac1a782c704d2 0x9dc029804b02f2 0xf1c1a281c30056) (w 0x9cc135824b065a 0xecc193826f04f6 0x12041e8402b8666 0x9ac0758345054e)) (q (w 0x12e07580ca806b 0xd4139826b0176 0x70c19983b3064e 0xfc08881ba80db) (w 0xd14004804b0066 0xd4139826b01d6 0x9dc036820900a6 0xecc19683c7064e))) (q (q (w 0x4540dd40878666 0x2cc05b806b0382 0x65c1a2804b0066 0x14c015827304d6) (w 0xd404c806d0412 0xecc043832704ee 0xae19683c70666 0xecc19382730775)) (q (w 0xe3a015c02b0666 0x241f2853b09a2 0xf0c24480eb078a 0xecc015824b0236) (w 0xce19683c70666 0x5040f480b90775 0xcc17a847b032e 0xccc1d9832d078e)))))) (q (q (q (q (q (w 0xce01583270496 0xc4418581f304c5 0x92c193803309f6 0xecc19683c70056) (w 0xf400140338666 0xd607c853c8007 0x1452025c53101e1 0x64c159406b850a)) (q (w 0x21e234817c80db 0x2fa04cc27305d1 0x13341ff40ab8162 0x2c617981470a7a) (w 0x111a059c25f078d 0x13bc00440b786b6 0x32e29283950177 0x145c06580b706fd))) (q (q (w 0xc041c081d1019a 0x2542548380816f 0xe54004803d017e 0x1324220837a819b) (w 0xe041bc8295019a 0x132c0078044819b 0x2ba078c0bd017e 0x10f40d3411180a6)) (q (w 0x37c10e81db02d6 0x84c149823702a2 0x11ac2058069015e 0x9cc138826d06a2) (w 0x8a208ac0fd013e 0x76c14484e70406 0x94c04f81b5097a 0x5440f54117855a)))) (q (q (q (w 0xd44235811701be 0x37a08bc2ad013e 0x10f407841418a36 0x77c10880df029e) (w 0xa14149809f0236 0x59607e8115022e 0xe3c105800106ed 0x14d4206813d00e6)) (q (w 0xab413580df070a 0x27c0c78181050a 0x45408b83b30206 0x45c12b816501fa) (w 0x608a80fd013e 0x64081c4a70781 0x88411a82fd06ee 0x76c15984e7041a))) (q (q (w 0x27c06e81b50836 0x40c1bb41178236 0x7f41598221046a 0xecc1a8846b01be) (w 0x11ac06f4103813e 0xd7c0d44165813e 0x9241c2801900e6 0x59406f81b7027a)) (q (w 0x40c1428339031e 0x46c1a383450302 0xecc00081170546 0x59607e809f022a) (w 0xdca0c9c1d506ed 0x53c0c980e90a42 0x50404f82a301be 0x4541d98001022e))))) (q (q (q (q (w 0x5940ef821101fa 0x54406f4141813e 0x8440a083510327 0x408b816503be) (w 0x3f404f81150766 0x45623083c68003 0xac40348293053e 0x3e41ff834d056a)) (q (w 0x7f40a882bb03be 0xd0c08a4141813e 0x45c0ed829309ce 0x27c23580df043a) (w 0x27c23580fd0282 0x6400b41158002 0x106c0ed80ad05fa 0x27c23580df043a))) (q (q (w 0x5c0fe80e0802f 0xf9c0348053049e 0x4541d982b50562 0x407e811b013e) (w 0x12b409e820c802f 0x2e415880530392 0xd4404f83b3056a 0x5740ac80d68033)) (q (w 0x5f40bd80e301ca 0xe140398347068a 0xac425681810322 0x641a8809f078e) (w 0xd14203838480d3 0x6dc24e8019068e 0x106406f82110302 0x55c04f83510a5a)))) (q (q (q (w 0x106406f81b70352 0xd4403483430a5a 0x3f404f8001002e 0x95c06f40018202) (w 0x27c235851b002f 0x40405a81c50033 0xd0c1e340018002 0x2b625a83c680d3)) (q (w 0x37a06bc135023d 0x27c0a5815102d6 0xf72070c09f03b6 0x1052071c4a10826) (w 0x524072c377068e 0x4d404f81db041a 0x27a070c0e10002 0x38607080fd83ba))) (q (q (w 0x144c259813103d1 0x6dc07141158a6a 0x27c09381df01be 0x384071c35102da) (w 0x4540f38132822f 0x128c1f4806100b2 0x3c208ac16d013e 0x27c20c8273050a)) (q (w 0x4540cf83510236 0xd4406f814f01ee 0x27c08b81d7021e 0x172078c0e102da) (w 0x1760b38169033e 0x3840b6801b0612 0x66c1d040f781e2 0x27c06f81b7022b))))))))) (q (q (q (q (q (q (q (w 0x5b40d881570002 0xc1401b411781c2 0x5bc14f81e7096e 0xd3401a81de806f) (w 0x1840328059006e 0x5b425181c7000e 0x27c0fe82bb01b2 0x3c0888082806b)) (q (w 0x58c22880bd017e 0x45c0708035033e 0x17407b80f1013e 0x64a01ac0e102da) (w 0x5b404f8035021e 0x37a01ac0f101c2 0x71404f81fd0466 0x6c40ab8114806f))) (q (q (w 0xd405a81c50032 0x71200cc00101c2 0xcfa01ac09f0a36 0x21a02cc30d050e) (w 0x77c0c0819d012a 0xe840738347068a 0x27c0d88035043a 0x9340e6405d8002)) (q (w 0xc5c18d82e100b2 0x5dc0de81ef0a5a 0x1740eb810f01be 0x640008533078e) (w 0xaec0d8809f038a 0xd410e83a1057e 0xc6c1f6810880b3 0x37c1e381770a5a)))) (q (q (q (w 0x1640c882110a66 0xaec01a821d0742 0x71400c8001057e 0xda02cc1b1013e) (w 0x1641e082d703de 0x5e415e4037838a 0xf0202cc2d7043e 0x4d408d8059035a)) (q (w 0xdc0e2818b03b2 0x37a02cc001013e 0xdc04f803507ee 0xd34128403580b2) (w 0x14cc07c83c707fe 0x64000819507fa 0x6a00cc2bf0576 0xd400080190a66))) (q (q (w 0x48a00cc1710362 0x41a3837701ce 0x8740fe83c08037 0x25c0ce4037813e) (w 0xf040fe82590742 0x404f801b006e 0x641e0401b8362 0xf7c06f81fd08a2)) (q (w 0x77c20d81d1037e 0x2bc0814019813e 0xd406c81a1038e 0xdc12080de806f) (w 0x37a01bc035013e 0xdc247851b047e 0x27c20d81df0032 0x3f401a801b046a))))) (q (q (q (q (w 0x55409a80e48033 0x6604f80190002 0x3f400dc00101ad 0x101400c83c4806b) (w 0x61bb8001068e 0x44c10282210435 0x6c0ef8127041a 0xd4401a809f0002)) (q (w 0x12b2000c019016a 0xcfc15880b900f2 0xa141a08361013e 0xd4405a80010322) (w 0xd42000c019013e 0xec1bb401b8032 0x27c000814f006b 0x6c04f818f03be))) (q (q (w 0xcfc13984ce806f 0x14bc0bb81b50a4e 0x2fc10680df03b6 0xe400c8037013e) (w 0x29a01bc01b0002 0x54c09e81490006 0x7840c8803b06ee 0xe404f805b017e)) (q (w 0x2d401b801b0002 0x105c25640018032 0x27c1a383450562 0x3a2001c3c702b6) (w 0x6541084019844e 0x8d4036401b81be 0xe5c09d8350806f 0x2c202cc09f0002)))) (q (q (q (w 0x51c02c80f908a2 0xd4404f8001072e 0x51c20d801a80b3 0x27c000839706a2) (w 0x1d4045401b80b2 0xea41508207020a 0xdc0f184d501be 0x16420d801b04fe)) (q (w 0x7141a8814705e6 0x6e04f8001072e 0x24a01bc09f091e 0xa1424e817509aa) (w 0x4fc0a280b501be 0x64401b81470286 0x6c04f8001072e 0x5dc19f801a806f))) (q (q (w 0x6202cc09f03b6 0x51c0a283770a8e 0x86c04f8001072e 0x164139852b0072) (w 0x83426181db036a 0x50c09f80b501be 0x27c0008397028e 0x4b200cc0370036)) (q (w 0x27c0008397024e 0xd141b140598036 0x9ac10a405b868e 0xf041e381ed0006) (w 0xd3417a801d063a 0xecc001c05b025e 0x38c038805f00fe 0x6dc1d0801b0302)))))) (q (q (q (q (q (w 0x10c020800901fa 0x2d40ef820d00b2 0x7604f8001072e 0x108c1d980730005) (w 0x2400e80bd00c6 0xe8402c80430082 0x77c0c0820d036e 0x2d41c280fd01c6)) (q (w 0x6c04f8001072e 0x42001c019006e 0x77428d845f0466 0x6400d809f03be) (w 0x41cb800305e6 0x50c29b810a8007 0x27c000839703be 0xc086820d0036))) (q (q (w 0xc00d809f0096 0x774086845e8023 0xc00cc01b03be 0x41cb809f028e) (w 0x6404f40118022 0x6d429540198006 0x2d4142809f037a 0x4940ed801b0022)) (q (w 0x834001814301be 0x4405a8273027e 0xe5c00c81470036 0x464000c09f0002) (w 0x46000834a8007 0xdf200cc1f9078d 0x14bc1c7401b816e 0x62c1f68385018e)))) (q (q (q (w 0x88c0e785390642 0xaa00ec52d04d6 0x6d41f6839d0a9e 0x14bc19981db0766) (w 0x14b4190818b003a 0x55416b80ee803b 0xec0bc801d006f 0x6d4016401d864e)) (q (w 0x62c04c852f03b6 0x14e40bc852d01b6 0x741938179006e 0x152401a401d8076) (w 0xcb41e3401d803a 0xc6c1e3401d803a 0xd600082a6805b 0xaa201bc247078d))) (q (q (w 0x4223403b8002 0x12e18484088083 0xf3a02cc0fb078d 0x40e5405b8002) (w 0x17e1ec83c680bb 0x1392032c3090255 0x14c1e340018002 0x1b61e183c680a7)) (q (w 0xf1a039c219078d 0x3cc1e3407582c2 0x20e0b983c680f3 0xd2043c32d0021) (w 0x194060403584d6 0x1241e940658102 0xad40488201003e 0x7e03582850322))))) (q (q (q (q (w 0x61d1800106d9 0xe8a024c0d30189 0x6e00d80490a1a 0xfe01f850106d9) (w 0x2401e826101d9 0x11ca01fc039007e 0xaec016404984ea 0x5600a84d8805b)) (q (w 0x5402040118022 0xcb413d806c8083 0x540bf406b864e 0x24600a85048117) (w 0xa02dc01500b5 0x540434003802a 0x1d60348074802b 0x2aa043c06909f5))) (q (q (w 0xc9c0084007800e 0xe1c09e80168127 0x14bc11c40178a96 0x24c2a580c7002e) (w 0x30401c8426802f 0x741ea407f80fe 0x13409a8145072e 0x2401e80bf004a)) (q (w 0x44075838d00fe 0xe542a580170196 0x64a00bc093018e 0x9841b9807908c6) (w 0x76297832d01de 0x14bc0fd809106e5 0x147c0c28039003a 0x5e0688093002e)))) (q (q (q (w 0x7615180cd0a3d 0x5c00e80cb0a99 0x13ac0428008802f 0x761ca81970992) (w 0xc9a00bc0170775 0x14c158801104e6 0x5e00b8025802a 0x136136851100a9)) (q (w 0x1561b980c30719 0x12e259804b00a5 0x13fa03cc2750165 0x15c06f8451031a) (w 0x4202bc0270012 0xf8c013800900d6 0x24a035c3e1072a 0x4e1f0801304f6))) (q (q (w 0x1fe0ed80a901fd 0x1ec1f1805707c1 0x77202bc0170026 0xb1c022813f03fe) (w 0x95402f802d0592 0x1b41f4826904f6 0x13241f9803700c2 0x1ac00980570012)) (q (w 0x1ec1f183e1004e 0x2c023402d802e 0x5d4046808904f2 0x1ec1f0841b03b6) (w 0xb400b818901b6 0x3541da400b802a 0x4200bc3a506e2 0xfc02a402d8496))))))) (q (q (q (q (q (q (w 0x2741c280af0516 0x30405e81b300a6 0x204002800b072a 0xe40d540058026) (w 0xf541b54037826e 0xe5c09b8037019e 0xe40218385015e 0xe5406081b300a6)) (q (w 0x1400980810016 0xdb40618388800b 0x194002403786ea 0x1ec01c80a0800b) (w 0x2c05380630036 0x2c00d807b0182 0x2c00d807b017a 0xe401e80c08073))) (q (q (w 0x2c00d807b0192 0x8201fc0cb0073 0x86027805101ea 0x1544021c0050175) (w 0xfc00581b300f6 0x12c15840398072 0x93c0f4403f8816 0x11e03d804907b6)) (q (w 0x11c01bc0370709 0x102c158800b007e 0x26c018804c807f 0x13bc15b800904ea) (w 0xda018c0050532 0xda023c00b04ea 0x11c15a40378016 0x11c0188502808f)))) (q (q (q (w 0xf8c05781208063 0x11c14c803e808f 0x10c04d84d10046 0x18c02440318062) (w 0xf8405e8027014e 0xe4018803700f6 0x11cc1228008804f 0xad413a800502be)) (q (w 0x61c1d5403184ea 0x2c1598511007f 0xc60188385056a 0x140af83f90011) (w 0xe4018822b0816 0xfc1c24031804e 0x9c018800b0a4a 0xfc0338472807f))) (q (q (w 0xe4115815f0816 0xbc010403f804e 0x66415a82710816 0xc401f803d000a) (w 0x62010c039004e 0x14c023401980ee 0x8c193832d0a32 0x21403d8037017e)) (q (w 0x4401080a5017a 0x8426480050012 0x1ec1fa80bc8047 0x84002800b0036) (w 0x32c0d940058046 0x840118005029a 0x26c00340058016 0x16c1d9400784b2))))) (q (q (q (q (w 0x6e1d680108017 0x14010c0410765 0x37c0c584a48047 0x9e28d82d705d6) (w 0xf8c03d801300fd 0x4e13d84190322 0x12c4004802b0905 0xccc1d9824b0742)) (q (w 0xac1d04007800e 0x14bc12580070a46 0x4c19983b309de 0x1e19983b30196) (w 0x4400384e90789 0x9a003c3bb0126 0x1c049802d05e2 0xa1400f82b0800f))) (q (q (w 0x7e13980b28027 0x1ca013c11b0089 0x21c1cb402b8236 0xc60198396805f) (w 0xeca019c4e3072d 0x8c0034037800a 0x5400f8020800f 0xeac003801f8126)) (q (w 0xe840188010800f 0x4e4080811c8063 0xf140088031000e 0x3ac00840078046) (w 0x294003c0070063 0xf604e80068073 0x1a01fc0a3000d 0x1a40034041835e)))) (q (q (q (w 0x1160db80068087 0x1a023c107000d 0x1640034049815a 0x1361fa80068097) (w 0x1a027c4dd000d 0x53400340518992 0x15e0dc800680ab 0x1a015c02b000d)) (q (w 0x1d4003402f805e 0xce019800680b3 0x6a003c01d000d 0xcc005401d8066) (w 0x9a005c01d005e 0x3e05f80bd001e 0x7606e8045009d 0xdda013c3ef0521))) (q (q (w 0xd62017c18100ba 0x60c1c24005800a 0xeac1e2800b000a 0x42002c0310042) (w 0x55c0454031877e 0x37c023801c8067 0x2c29184890056 0xd400a805900a2)) (q (w 0x54021805707de 0x241ca8224803b 0x7401c803f0076 0x10c02b83ef0092) (w 0x14841b74009802a 0x2c00480070252 0x1401080150092 0x8c00f8093005a)))))) (q (q (q (w 0x1f402680bc800b 0x84002807b04f6 0x21401540078126 0x110c00a800b009a) (w 0x340fa4009800a 0x40178341011e 0x641f7826700de 0x1ec02a827b0106)) (q (w 0x12c0058009000a 0x6c00382bb002a 0x60038031000e 0x1c401480330081) (w 0x39c05e800f017e 0x32401b832f007a 0x1c0048001002e 0x600a80430016))) (q (w 0xa1415880530041 0x1e00a80050002 0x400880250761 0x15c0134001800e) (w 0xf8c04a80150086 0x1e01080050002 0x4c00a80790005 0x400280070012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2574159 : (runProg 5 (evenMask 217) (s2574159,get4 s2574159 0) p2574159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h62 h79 h80 h91 h95 h103 h109 h111 h117 h123 h126 h128 h184
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u209 := (R u210 Z3861 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u27 := (R (R (R Z4049 u62 62) u91 91) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u45 := (R (R (R Z4132 u62 62) u109 109) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u53 := (R (R (R Z4161 u62 62) u117 117) u126 126)
  have u37 := (R u53 (R u45 (R u39 Z1866 39) 45) 53)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u55 := (R u63 (R u53 (R u39 Z2820 39) 53) 63)
  have u61 := (R u63 (R u53 (R u45 Z3138 45) 53) 63)
  have u140 := (R Z3434 u209 209)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2574159 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1838 98),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z556 79),Z2266,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u53 Z1038 53),(R Z2907 u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1394,Z3931,Z1394,Z1394⟩⟩,⟨⟨(R Z191 u66 66),Z2011,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z652,(R (R Z2380 u109 109) u126 126),Z652,Z652⟩,⟨(R (R Z1154 u55 55) u151 151),Z2995,(R (R Z1154 u55 55) u151 151),(R (R Z1154 u55 55) u151 151)⟩,⟨Z1481,(R (R Z4064 u62 62) u126 126),Z1481,Z1481⟩⟩,⟨⟨(R u79 Z340 79),(R u45 Z2076 45),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z2615 u55 55) u179 179),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1212,(R (R Z3122 u123 123) u128 128),Z1212,Z1212⟩,⟨(R Z1548 u126 126),(R (R Z4157 u62 62) u126 126),(R Z1548 u126 126),(R Z1548 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z2205,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z917,Z2690,Z917,Z917⟩,⟨Z1268,Z3632,Z1268,Z1268⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R Z1904 u97 97) u103 103) u109 109) u117 117),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z612 u80 80),Z2273,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1072 u81 81) u117 117),Z2912,(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨Z1432,Z3946,Z1432,Z1432⟩⟩,⟨⟨(R u65 Z232 65),Z2051,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z703,(R (R Z2459 u47 47) u176 176),Z703,Z703⟩,⟨Z1165,(R u63 Z3029 63),Z1165,Z1165⟩,⟨(R Z1495 u95 95),Z4077,(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨Z386,(R (R Z2112 u97 97) u109 109),Z386,Z386⟩,⟨Z791,Z2636,Z791,Z791⟩,⟨Z1222,(R u63 Z3243 63),Z1222,Z1222⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R Z4167 u62 62) u126 126),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩⟩,⟨⟨Z472,(R (R Z2222 u111 111) u123 123),Z472,Z472⟩,⟨Z953,(R Z2699 u114 114),Z953,Z953⟩,⟨(R (R Z1285 u81 81) u91 91),Z3900,(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1944 98),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z616 u80 80),(R (R (R (R u45 (R Z2300 u37 37) 45) u47 47) u61 61) u173 173),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u82 Z1115 82),Z2955,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1439,Z4019,Z1439,Z1439⟩⟩,⟨⟨Z282,Z2055,Z282,Z282⟩,⟨(R Z718 u80 80),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1179 u95 95),(R u63 (R u27 Z3036 27) 63),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1500,Z4122,Z1500,Z1500⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z2151 98),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z795,(R Z2645 u123 123),Z795,Z795⟩,⟨Z1226,(R u63 Z3269 63),Z1226,Z1226⟩,Z1606⟩,⟨⟨Z512,Z2254,Z512,Z512⟩,⟨(R u82 Z998 82),(R u127 Z2837 127),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),Z3912,(R u82 Z1325 82),(R u82 Z1325 82)⟩,Z1792⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R u39 (R Z1979 u37 37) 39) u47 47) u55 55) u167 167),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z645 79),Z2370,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1126,(R Z2961 u123 123),Z1126,Z1126⟩,⟨Z1464,Z4050,Z1464,Z1464⟩⟩,⟨⟨Z300,(R Z2060 u103 103),Z300,Z300⟩,⟨(R Z723 u80 80),(R u53 Z2499 53),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1191,Z3117,Z1191,Z1191⟩,⟨Z1529,Z4139,Z1529,Z1529⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2161 98),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u82 Z906 82),Z2679,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u27 Z1239 27),(R u63 Z3273 63),(R u27 Z1239 27),(R u27 Z1239 27)⟩,(R (R Z1654 u95 95) u128 128)⟩,⟨⟨(R u79 Z543 79),Z2258,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u82 Z1011 82),Z2859,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u27 Z1350 27),Z3918,(R u27 Z1350 27),(R u27 Z1350 27)⟩,(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1839 98),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z562 u91 91),Z2267,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u53 Z1039 53),(R Z2909 u128 128),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u27 Z1400 27),Z3936,(R u27 Z1400 27),(R u27 Z1400 27)⟩⟩,⟨⟨(R u65 Z221 65),(R u39 Z2019 39),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u79 Z656 79),Z2435,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1155 u55 55) u151 151),(R (R Z3016 u114 114) u126 126),(R (R Z1155 u55 55) u151 151),(R (R Z1155 u55 55) u151 151)⟩,⟨Z1482,Z4070,Z1482,Z1482⟩⟩,⟨⟨(R u79 Z343 79),Z2093,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z788,Z2621,Z788,Z788⟩,⟨Z1213,(R u127 Z3163 127),Z1213,Z1213⟩,⟨(R Z1549 u126 126),Z4163,(R Z1549 u126 126),(R Z1549 u126 126)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2217 u111 111) u123 123),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z922 27),Z2691,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1280,Z3866,Z1280,Z1280⟩,(R u98 Z1735 98)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1905,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z613 u80 80),Z2275,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u82 Z1103 82),Z2943,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1433,Z3952,Z1433,Z1433⟩⟩,⟨⟨(R u65 Z233 65),Z2052,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z705,(R (R Z2460 u47 47) u176 176),Z705,Z705⟩,⟨Z1171,(R u63 Z3030 63),Z1171,Z1171⟩,⟨(R Z1496 u95 95),(R (R Z4078 u62 62) u126 126),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨Z389,(R (R Z2115 u97 97) u109 109),Z389,Z389⟩,⟨Z792,(R Z2641 u123 123),Z792,Z792⟩,⟨Z1223,(R (R u63 (R (R (R Z3247 u47 47) u55 55) u61 61) 63) u191 191),Z1223,Z1223⟩,(R u63 Z1562 63)⟩,⟨⟨Z491,Z2223,Z491,Z491⟩,⟨(R (R Z964 u81 81) u91 91),(R (R (R Z2800 u114 114) u117 117) u126 126),(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨(R u82 Z1316 82),Z3902,(R u82 Z1316 82),(R u82 Z1316 82)⟩,Z1746⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1948 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z617 u80 80),Z2329,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u82 Z1119 82),Z2958,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R Z1441 u91 91),Z4030,(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨Z288,Z2056,Z288,Z288⟩,⟨(R Z719 u80 80),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1181 u95 95),(R u63 (R u27 Z3037 27) 63),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1503,(R (R Z4123 u62 62) u126 126),Z1503,Z1503⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z2154 98),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z796,(R Z2646 u123 123),Z796,Z796⟩,⟨Z1227,(R u63 Z3270 63),Z1227,Z1227⟩,(R Z1629 u160 160)⟩,⟨⟨(R u27 Z522 27),Z2255,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u82 Z1007 82),(R u127 Z2841 127),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),Z3914,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨⟨Z146,(R (R (R (R u39 (R Z1982 u37 37) 39) u47 47) u55 55) u167 167),Z146,Z146⟩,⟨(R u79 Z646 79),(R (R Z2376 u109 109) u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1129,(R Z2962 u123 123),Z1129,Z1129⟩,⟨(R (R Z1469 u61 61) u157 157),Z4056,(R (R Z1469 u61 61) u157 157),(R (R Z1469 u61 61) u157 157)⟩⟩,⟨⟨(R u39 Z310 39),(R Z2061 u103 103),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1192,(R (R Z3118 u123 123) u128 128),Z1192,Z1192⟩,⟨Z1534,(R (R Z4140 u62 62) u126 126),Z1534,Z1534⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2191 u47 47) u171 171),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z907 82),Z2680,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u27 Z1248 27),(R u63 Z3274 63),(R u27 Z1248 27),(R u27 Z1248 27)⟩,(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨⟨(R u79 Z545 79),Z2259,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u82 Z1012 82),Z2897,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R u27 Z1364 27) u155 155),Z3924,(R (R u27 Z1364 27) u155 155),(R (R u27 Z1364 27) u155 155)⟩,(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1840 98),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z588 u140 140),Z2268,(R Z588 u140 140),(R Z588 u140 140)⟩,⟨Z1052,(R Z2910 u128 128),Z1052,Z1052⟩,⟨(R u27 Z1401 27),(R (R Z3939 u62 62) u126 126),(R u27 Z1401 27),(R u27 Z1401 27)⟩⟩,⟨⟨(R u65 Z225 65),(R u39 Z2020 39),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u79 Z658 79),(R (R Z2456 u47 47) u176 176),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1158,(R (R Z3017 u114 114) u126 126),Z1158,Z1158⟩,⟨Z1493,Z4073,Z1493,Z1493⟩⟩,⟨⟨(R Z349 u103 103),Z2094,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z789,Z2623,Z789,Z789⟩,⟨Z1216,(R u63 Z3233 63),Z1216,Z1216⟩,⟨(R Z1550 u126 126),(R (R Z4164 u62 62) u126 126),(R Z1550 u126 126),(R Z1550 u126 126)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2219 u111 111) u123 123),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u27 Z934 27),(R Z2696 u114 114),(R u27 Z934 27),(R u27 Z934 27)⟩,⟨(R (R Z1282 u81 81) u91 91),Z3895,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩,(R u98 Z1736 98)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1942 98),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z614 u80 80),(R (R (R (R u45 (R Z2297 u37 37) 45) u47 47) u61 61) u173 173),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u82 Z1107 82),Z2944,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1437,Z3957,Z1437,Z1437⟩⟩,⟨⟨Z276,Z2053,Z276,Z276⟩,⟨Z707,Z2472,Z707,Z707⟩,⟨(R Z1176 u95 95),(R u63 (R u27 Z3031 27) 63),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1497 u95 95),Z4118,(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z2145 98),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z793,(R Z2642 u123 123),Z793,Z793⟩,⟨Z1224,(R u127 Z3254 127),Z1224,Z1224⟩,(R u63 (R u27 Z1566 27) 63)⟩,⟨⟨(R Z509 u66 66),Z2250,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R (R Z967 u81 81) u91 91),(R (R (R Z2801 u114 114) u117 117) u126 126),(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨(R u82 Z1319 82),Z3903,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u39 Z1763 39)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1949 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z618,(R u45 Z2333 45),Z618,Z618⟩,⟨(R u82 Z1120 82),(R Z2959 u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1444 u91 91),Z4032,(R Z1444 u91 91),(R Z1444 u91 91)⟩⟩,⟨⟨Z293,Z2057,Z293,Z293⟩,⟨(R Z720 u80 80),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1182,Z3111,Z1182,Z1182⟩,⟨Z1527,Z4135,Z1527,Z1527⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z2157 98),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z797,Z2647,Z797,Z797⟩,⟨Z1228,(R u63 Z3271 63),Z1228,Z1228⟩,(R Z1631 u160 160)⟩,⟨⟨(R u79 Z539 79),Z2256,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u82 Z1008 82),(R u127 Z2850 127),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u82 Z1331 82),Z3916,(R u82 Z1331 82),(R u82 Z1331 82)⟩,(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨⟨Z159,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z159,Z159⟩,⟨(R u79 Z647 79),(R (R Z2378 u109 109) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1151 u55 55) u151 151),(R Z2964 u123 123),(R (R Z1151 u55 55) u151 151),(R (R Z1151 u55 55) u151 151)⟩,⟨(R (R Z1471 u61 61) u157 157),Z4061,(R (R Z1471 u61 61) u157 157),(R (R Z1471 u61 61) u157 157)⟩⟩,⟨⟨(R u79 Z328 79),(R Z2062 u103 103),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1202,(R (R Z3119 u123 123) u128 128),Z1202,Z1202⟩,⟨Z1538,Z4154,Z1538,Z1538⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2195 u47 47) u171 171),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z910 82),Z2681,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u27 Z1251 27),Z3317,(R u27 Z1251 27),(R u27 Z1251 27)⟩,(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨⟨Z547,Z2261,Z547,Z547⟩,⟨Z1023,Z2904,Z1023,Z1023⟩,⟨(R (R u27 Z1366 27) u155 155),Z3925,(R (R u27 Z1366 27) u155 155),(R (R u27 Z1366 27) u155 155)⟩,(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1841 98),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z590 u140 140),Z2271,(R Z590 u140 140),(R Z590 u140 140)⟩,⟨Z1057,(R Z2911 u128 128),Z1057,Z1057⟩,⟨Z1413,Z3945,Z1413,Z1413⟩⟩,⟨⟨(R u65 Z231 65),(R u39 Z2021 39),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z669 u109 109),(R (R Z2458 u47 47) u176 176),(R Z669 u109 109),(R Z669 u109 109)⟩,⟨Z1159,(R u63 (R u27 Z3025 27) 63),Z1159,Z1159⟩,⟨(R Z1494 u95 95),Z4075,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z385,Z2106,Z385,Z385⟩,⟨Z790,Z2632,Z790,Z790⟩,⟨Z1217,(R u63 Z3236 63),Z1217,Z1217⟩,⟨(R Z1551 u126 126),(R (R Z4166 u62 62) u126 126),(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩,⟨⟨Z460,(R (R Z2221 u111 111) u123 123),Z460,Z460⟩,⟨(R u27 Z935 27),(R Z2697 u114 114),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R Z1283 u81 81) u91 91),Z3896,(R (R Z1283 u81 81) u91 91),(R (R Z1283 u81 81) u91 91)⟩,(R u98 Z1739 98)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1943 98),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z615,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z615,Z615⟩,⟨(R u82 Z1113 82),Z2946,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1438,(R (R Z3960 u62 62) u126 126),Z1438,Z1438⟩⟩,⟨⟨Z277,Z2054,Z277,Z277⟩,⟨Z716,(R (R Z2482 u111 111) u128 128),Z716,Z716⟩,⟨(R Z1177 u95 95),(R u63 Z3035 63),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z1499 u95 95),Z4120,(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z2148 98),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z794,(R Z2644 u123 123),Z794,Z794⟩,⟨Z1225,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z1225,Z1225⟩,(R u63 (R u27 Z1571 27) 63)⟩,⟨⟨(R Z510 u66 66),Z2252,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u82 Z997 82),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),Z3909,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z1780⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1955,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u45 Z628 45),Z2368,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u82 Z1121 82),(R Z2960 u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1447,(R (R Z4033 u62 62) u126 126),Z1447,Z1447⟩⟩,⟨⟨(R Z296 u66 66),(R Z2059 u103 103),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z721 u80 80),(R (R Z2487 u80 80) u128 128),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1190,Z3113,Z1190,Z1190⟩,⟨Z1528,Z4137,Z1528,Z1528⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2160 98),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2678,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1235,(R u63 Z3272 63),Z1235,Z1235⟩,Z1643⟩,⟨⟨Z542,Z2257,Z542,Z542⟩,⟨(R u82 Z1009 82),(R (R Z2855 u103 103) u117 117),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),(R (R Z3917 u62 62) u126 126),(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R u98 Z1826 98)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R (R (R u39 (R Z1984 u37 37) 39) u47 47) u55 55) u167 167),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z650,(R (R Z2379 u109 109) u126 126),Z650,Z650⟩,⟨(R (R Z1153 u55 55) u151 151),Z2994,(R (R Z1153 u55 55) u151 151),(R (R Z1153 u55 55) u151 151)⟩,⟨Z1479,Z4063,Z1479,Z1479⟩⟩,⟨⟨(R u79 Z331 79),Z2064,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2594,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1210,(R (R Z3120 u123 123) u128 128),Z1210,Z1210⟩,⟨Z1540,Z4156,Z1540,Z1540⟩⟩,⟨⟨(R u65 Z447 65),Z2200,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2682,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1267,Z3488,Z1267,Z1267⟩,(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨⟨(R u79 Z551 79),Z2262,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u53 Z1027 53),(R Z2906 u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R u27 Z1367 27) u155 155),Z3929,(R (R u27 Z1367 27) u155 155),(R (R u27 Z1367 27) u155 155)⟩,(R u98 Z1837 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2574159 ok2574159)
