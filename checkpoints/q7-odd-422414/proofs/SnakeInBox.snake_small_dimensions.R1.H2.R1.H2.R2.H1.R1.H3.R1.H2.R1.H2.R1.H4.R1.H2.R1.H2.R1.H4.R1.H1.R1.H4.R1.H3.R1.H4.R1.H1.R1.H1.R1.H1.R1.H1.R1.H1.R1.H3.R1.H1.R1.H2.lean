import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2521806 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 97318524510375) (lf 1080987069898670284) (lf 3260675)) (node (lf 5570256915) (lf 12685058197) (lf 1117015867253227720) (lf 3440961)) (node (lf 6107389979) (lf 106115557187765) (lf 1612345848116297766) (lf 3449251)) (node (lf 10847144912192706764806) (lf 1646729) (lf 132506722107568) (lf 133053121708086))) (node (node (lf 11208351879) (lf 62126769446953) (lf 118211795902611) (lf 3522841)) (node (lf 117108257235091) (lf 12282380438) (lf 1810525) (lf 3260753)) (node (lf 88521223397517) (lf 11806492703664571351088) (lf 66528037642313) (lf 1245208)) (node (lf 7046832169) (lf 5436448843) (lf 2007157) (lf 131954281152576))) (node (node (lf 10403045515) (lf 63225610018867) (lf 14295916693) (lf 3309863)) (node (lf 3691175943) (lf 94300641405253634983526424) (lf 121510733389981) (lf 3375457)) (node (lf 1318945) (lf 47834058006599) (lf 1117024664621220008) (lf 102264782405656)) (node (lf 10994520702001000833034) (lf 44535523139599) (lf 1693423836756607080) (lf 123159932829786))) (node (node (lf 5301723147) (lf 133602945163411) (lf 15101255893) (lf 3424565)) (node (lf 1253401) (lf 12550824091) (lf 1843297) (lf 3359083)) (node (lf 123156108116120) (lf 963883583378350214) (lf 15906472108) (lf 123155772080156)) (node (lf 12684992683) (lf 53331750412365) (lf 1056863) (lf 12684992683)))) (node (node (node (lf 9799024774) (lf 792729753094504590) (lf 50033618231379) (lf 3350935)) (node (lf 14161191059) (lf 1499191) (lf 1794139) (lf 3178821)) (node (lf 102814874558603) (lf 103916399599773) (lf 127558852821190) (lf 3219847)) (node (lf 127005875314855) (lf 6107537483) (lf 64329148424243) (lf 117660227125306))) (node (node (lf 13356032135) (lf 106114751783085) (lf 133605092909203) (lf 3408159)) (node (lf 99516339658901) (lf 35737953558581) (lf 6241869909) (lf 3359063)) (node (lf 8117414157133615939732) (lf 106115557105825) (lf 13282196226605859799080) (lf 1523770)) (node (lf 15637749927) (lf 14027432139) (lf 7852679221) (lf 119860592590926))) (node (node (lf 13624369291) (lf 63225610002451) (lf 16443482325) (lf 3359023)) (node (lf 100615582834835) (lf 33539064487963) (lf 1008927827197329564) (lf 3514795)) (node (lf 4362346521) (lf 56630151012359) (lf 199018853187626) (lf 119856968712216)) (node (lf 102816082649227) (lf 12322848423588720623686) (lf 16712114409) (lf 136354072559706))) (node (node (lf 9961593105863866925062) (lf 1089973376620322962) (lf 16711950551) (lf 3506487)) (node (lf 10268893333) (lf 35738222026805) (lf 12987084341976450596896) (lf 3375473)) (node (lf 1482921) (lf 5436416071) (lf 62129454063665) (lf 136349911810076)) (node (lf 15906250925) (lf 62128917192783) (lf 1056865) (lf 15906250925)))) (node (node (node (lf 1543626759) (lf 96218677297294) (lf 50033618214931) (lf 3547567)) (node (lf 12013756563) (lf 30239992635415) (lf 12765570287955624935450) (lf 3342661)) (node (lf 120409073868939) (lf 864795044787683484) (lf 127558852591782) (lf 3441021)) (node (lf 127005875298439) (lf 12175256455500821782538) (lf 1666395090623021106) (lf 131953878499386))) (node (node (lf 1812062219) (lf 132504104607919) (lf 1089990970819895442) (lf 3522847)) (node (lf 1237015) (lf 66524816023607) (lf 6510321741) (lf 3539287)) (node (lf 2214813711) (lf 106115489988768) (lf 136904835915977) (lf 1785946)) (node (lf 1400875) (lf 14832771277) (lf 136905641320661) (lf 133054732320846))) (node (node (lf 112710479093899) (lf 11289920815357093109778) (lf 1540282755446358038) (lf 3506479)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 6510338127) (lf 3342691)) (node (lf 53328528777241) (lf 12027736550504451858438) (lf 925805) (lf 133051108442136)) (node (lf 1417261) (lf 114912858267791) (lf 1794235) (lf 136354475212896))) (node (node (lf 113259295359110) (lf 7852171315) (lf 16711868569) (lf 3359035)) (node (lf 1269787) (lf 33539064504349) (lf 123709823778976) (lf 3359091)) (node (lf 30239724216359) (lf 7047028745) (lf 13577380161131920359472) (lf 102266795671606)) (node (lf 1433647) (lf 123709085573325) (lf 8658034753) (lf 1433647)))) (node (node (node (lf 4764917767) (lf 35737416622121) (lf 12470512451469814947858) (lf 3277077)) (node (lf 1220629) (lf 1396146124410372118) (lf 14698569931) (lf 3359055)) (node (lf 981886983751221386) (lf 35738222010417) (lf 62129454243913) (lf 3441023)) (node (lf 3288670247) (lf 120410416439435) (lf 16309313747) (lf 117660629778496))) (node (node (lf 5033385995) (lf 1080961229026328744) (lf 6241820693) (lf 3309861)) (node (lf 5838675991) (lf 66524816023605) (lf 123709890978005) (lf 3490139)) (node (lf 1288081172622163990) (lf 1745097) (lf 132506789159081) (lf 1982578)) (node (lf 32438747488267) (lf 14832738445) (lf 134706416484532) (lf 126458199326806))) (node (node (lf 112161729912970) (lf 102816485367955) (lf 14430134423) (lf 3162419)) (node (lf 963853893275631750) (lf 12685107379) (lf 778331) (lf 3457383)) (node (lf 123705863938201) (lf 127008023109831) (lf 7584194637) (lf 105563585773596)) (node (lf 4094042157) (lf 114363102478478) (lf 1711438234930479196) (lf 133057014022256))) (node (node (lf 1812127763) (lf 93091568025198314593337364) (lf 16711950537) (lf 3522875)) (node (lf 3959644179) (lf 4362575925) (lf 1884387) (lf 3342709)) (node (lf 56628540203047) (lf 13490512009) (lf 132506990739664) (lf 119858981978166)) (node (lf 1360113478899417126) (lf 132506252353743) (lf 3162371) (lf 1360113478899417126))))) (node (node (node (node (lf 1138823) (lf 97318524510351) (lf 1080987069898670280) (lf 3285391)) (node (lf 5570453523) (lf 16443220149) (lf 1008923978503880856) (lf 3506497)) (node (lf 85232590957988797898440714) (lf 106115557187757) (lf 1612345848116068390) (lf 3506553)) (node (lf 100617059377319) (lf 1663051) (lf 1085497268139327664) (lf 136351656640566))) (node (node (lf 13355835527) (lf 11215908654132681343016) (lf 133604958691475) (lf 3244315)) (node (lf 99516339626131) (lf 100617260679318) (lf 53332555817045) (lf 3162451)) (node (lf 121508719730843) (lf 11806492703664571351072) (lf 66528037642281) (lf 1277980)) (node (lf 7046897705) (lf 6241755211) (lf 8121131123) (lf 133053792796736))) (node (node (lf 11476787339) (lf 63225878454323) (lf 1810645) (lf 3326247)) (node (lf 5838659591) (lf 94300641436780481642561560) (lf 123709890928797) (lf 3408225)) (node (lf 2214830105) (lf 56630687899719) (lf 7315480619) (lf 105563317338136)) (node (lf 102816082665643) (lf 44535523106831) (lf 13872528070710125199416) (lf 126458467762266))) (node (node (lf 3154239495) (lf 837769598330101906) (lf 16711868629) (lf 3359031)) (node (lf 10330428900450345598996) (lf 12550758555) (lf 12987084341976450695248) (lf 3391851)) (node (lf 123158188531864) (lf 1035941177416278150) (lf 1974385) (lf 126454307012636)) (node (lf 15906218155) (lf 62127843434573) (lf 25636634718) (lf 15906218155)))) (node (node (node (lf 1105927) (lf 96768768688294) (lf 63227757764691) (lf 3449251)) (node (lf 10403111059) (lf 31339772796967) (lf 50033349713947) (lf 3195205)) (node (lf 120407060603019) (lf 106115557138589) (lf 127558852821158) (lf 3375485)) (node (lf 100617059360903) (lf 6107553867) (lf 1666395641519816786) (lf 119859250413626))) (node (node (lf 92919001325703) (lf 132503030849709) (lf 1089990970954121427) (lf 3440927)) (node (lf 117108525703317) (lf 66524279136309) (lf 6241869901) (lf 3408215)) (node (lf 8117414157133615939724) (lf 106115489988768) (lf 136905372803303) (lf 1572928)) (node (lf 11879653513) (lf 14832738507) (lf 8121131093) (lf 123159127523406))) (node (node (lf 13624500363) (lf 63225878437907) (lf 14832803989) (lf 3408175)) (node (lf 118207768879251) (lf 33539064422427) (lf 1008927827197264028) (lf 3539297)) (node (lf 6509830169) (lf 56630687883271) (lf 199018852991018) (lf 123155503644696)) (node (lf 102266259734699) (lf 12322848423588720623630) (lf 16712106216) (lf 126458870415456))) (node (node (lf 113811198697611) (lf 1482805) (lf 15101255833) (lf 3522871)) (node (lf 10805780631) (lf 35738222026797) (lf 15101305041) (lf 3457393)) (node (lf 1482925) (lf 7047028807) (lf 13577380161132188991568) (lf 100067235512366)) (node (lf 12684992653) (lf 62128917192781) (lf 1056833) (lf 12684992653)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 63227757748243) (lf 3383707)) (node (lf 14161240211) (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3162439)) (node (lf 981870491076804746) (lf 864795044787617948) (lf 127008761233574) (lf 3359103)) (node (lf 819750800968704134) (lf 120410416455883) (lf 16443662563) (lf 133053390143546))) (node (node (lf 2885804043) (lf 132504104607917) (lf 6241820755) (lf 3178789)) (node (lf 1677910035) (lf 66524279136297) (lf 6510321693) (lf 3359067)) (node (lf 2214780943) (lf 12953452704) (lf 136904835915945) (lf 1835104)) (node (lf 32438747504683) (lf 15906513101) (lf 136905641320629) (lf 136353267253326))) (node (node (lf 112711552835723) (lf 102816619602099) (lf 1540282755446259734) (lf 3522863)) (node (lf 118209782145171) (lf 1414163272302936090) (lf 794719) (lf 3359079)) (node (lf 53330676293661) (lf 118211393167559) (lf 7584194605) (lf 136349643374616)) (node (lf 3288703019) (lf 113813078204559) (lf 16242131130) (lf 131956831289446))) (node (node (lf 1204243) (lf 4094107701) (lf 16711950549) (lf 3391803)) (node (lf 3959660571) (lf 4094124085) (lf 1859683) (lf 3391859)) (node (lf 56628003282983) (lf 14027399367) (lf 132507057856721) (lf 105565330604086)) (node (lf 26941189349415) (lf 132505178595533) (lf 8657969249) (lf 26941189349415)))) (node (node (node (lf 4765048839) (lf 62125695688745) (lf 12470512453668838203410) (lf 3211543)) (node (lf 10182981059645553156114) (lf 100617327796375) (lf 14698569883) (lf 3440975)) (node (lf 1286173) (lf 35738222010401) (lf 62129454243881) (lf 3473791)) (node (lf 3825541159) (lf 113263389532298) (lf 16309313715) (lf 119859653066816))) (node (node (lf 9597722763) (lf 1080969475564863656) (lf 7852433429) (lf 3326245)) (node (lf 47832447000599) (lf 66524816023593) (lf 123709890977997) (lf 3539291)) (node (lf 1288081172622163982) (lf 1745101) (lf 136904835670185) (lf 2031736)) (node (lf 3959808043) (lf 15906480269) (lf 136355885252788) (lf 131955757547606))) (node (node (lf 112161730035853) (lf 133602810945683) (lf 14430036119) (lf 3277107)) (node (lf 963870386017198226) (lf 12685107371) (lf 6376054863) (lf 3178857)) (node (lf 123708011454621) (lf 118211393151111) (lf 7584194605) (lf 113260167282716)) (node (lf 7315267629) (lf 114363102445710) (lf 1711438234930479164) (lf 136355548954736))) (node (node (lf 3422740499) (lf 12685058227) (lf 15101141145) (lf 3350935)) (node (lf 6107127827) (lf 4362575917) (lf 1982691) (lf 3252619)) (node (lf 56628003266567) (lf 1712329) (lf 132506990739632) (lf 123157516910646)) (node (lf 1360113478899417102) (lf 132506252353741) (lf 3187075) (lf 1360113478899417102))))) (node (node (node (node (lf 1204359) (lf 97318524477583) (lf 1080987069898653896) (lf 3293443)) (node (lf 10134659219) (lf 16443154581) (lf 1117010369560772760) (lf 3522881)) (node (lf 102814874558611) (lf 106115557187741) (lf 1612345298024710182) (lf 3539321)) (node (lf 127005338443943) (lf 50033081294923) (lf 1990771) (lf 105565599039546))) (node (node (lf 11208417415) (lf 11216124826914795126824) (lf 133605361377491) (lf 3391773)) (node (lf 117108525670547) (lf 12282282134) (lf 53332555817037) (lf 3277139)) (node (lf 6936696433977169445004) (lf 11806492703664571285536) (lf 13282160193960348811304) (lf 1425454)) (node (lf 11879653543) (lf 6241787981) (lf 66528306159701) (lf 136352327729216))) (node (node (lf 13624270987) (lf 32439284424723) (lf 2007253) (lf 3162411)) (node (lf 5838921751) (lf 1531963) (lf 123709890863261) (lf 3440993)) (node (lf 4362346525) (lf 56630687948871) (lf 6644391979) (lf 113259898847256)) (node (lf 96218878664843) (lf 52232104534087) (lf 1693423836756607032) (lf 131956025983066))) (node (node (lf 5301723143) (lf 1089971177462849682) (lf 14430150809) (lf 3408183)) (node (lf 10330428900450345598984) (lf 846779546229620890) (lf 12987084341976450695200) (lf 3457387)) (node (lf 160532187676712) (lf 1035945575462789254) (lf 62129722695729) (lf 131951865233436)) (node (lf 12685025453) (lf 53331750412361) (lf 1056889) (lf 12685025453)))) (node (node (node (lf 1006706695) (lf 96768768688270) (lf 63228026200147) (lf 3482023)) (node (lf 12013723795) (lf 31339772796951) (lf 12765570287955625001034) (lf 3260741)) (node (lf 120409073885339) (lf 106115557073053) (lf 1044962122311188646) (lf 3391869)) (node (lf 127005875364007) (lf 50033081278475) (lf 1666395641519816754) (lf 123157785346106))) (node (node (lf 109962438189190) (lf 106114751783081) (lf 981902380739747986) (lf 3473695)) (node (lf 954848893111279762) (lf 35737953558569) (lf 6241869853) (lf 3424599)) (node (lf 8117414155484147122316) (lf 12953551024) (lf 132506789404873) (lf 1687630)) (node (lf 15637815465) (lf 15906480331) (lf 8121131061) (lf 126457662455886))) (node (node (lf 7453250302387237781643) (lf 11289668611578937106450) (lf 1761367) (lf 3440943)) (node (lf 100615582834823) (lf 32439015923739) (lf 995415378645057692) (lf 3162467)) (node (lf 6510092321) (lf 12027664488512367419398) (lf 199018181902378) (lf 126454038577176)) (node (lf 95669055742090) (lf 12322848423588720590862) (lf 1990875) (lf 131956428636256))) (node (node (lf 113811198697607) (lf 3825639475) (lf 16711868617) (lf 3211577)) (node (lf 10805780629) (lf 35738222026781) (lf 15101304993) (lf 3482023)) (node (lf 12081004712) (lf 7047094345) (lf 13577380161132188991536) (lf 113261375242286)) (node (lf 15906349229) (lf 62128917192777) (lf 8658034801) (lf 15906349229)))) (node (node (node (lf 4764852231) (lf 35737416622125) (lf 63228026183699) (lf 3244303)) (node (lf 14161436819) (lf 1396146674501828630) (lf 14832853195) (lf 3342663)) (node (lf 981886983818403986) (lf 851282596235411612) (lf 1908841) (lf 3383707)) (node (lf 1035923583082487942) (lf 113813212455051) (lf 16443662515) (lf 136351925076026))) (node (node (lf 5033287691) (lf 132504104607913) (lf 7852433491) (lf 3195173)) (node (lf 1677910023) (lf 66524279136281) (lf 6241820701) (lf 3391835)) (node (lf 1812127759) (lf 178126521466952) (lf 136905372803273) (lf 1884262)) (node (lf 3154485291) (lf 14027432077) (lf 136905641074869) (lf 119861129461846))) (node (node (lf 112711552966797) (lf 100617462112403) (lf 12617996332616565440534) (lf 3178801)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 6376087639) (lf 3408231)) (node (lf 53330676293657) (lf 127007486189767) (lf 893005) (lf 100066027552796)) (node (lf 4094009387) (lf 114363102478534) (lf 8657936445) (lf 133056342933606))) (node (node (lf 1812111379) (lf 7852204085) (lf 15101239449) (lf 3473723)) (node (lf 6107144219) (lf 4094124077) (lf 7718363235) (lf 3424627)) (node (lf 56628540153895) (lf 1646791) (lf 132507057856689) (lf 113261912113206)) (node (lf 26941189349391) (lf 123709085573321) (lf 8657969217) (lf 26941189349391)))) (node (node (node (lf 9597689991) (lf 62126769446959) (lf 120410953392339) (lf 3375385)) (node (lf 86321931657363) (lf 100617260679318) (lf 14698504347) (lf 3457359)) (node (lf 51131384569883) (lf 35738221944865) (lf 66527500755017) (lf 3506559)) (node (lf 7046766631) (lf 119860459298954) (lf 133605898215603) (lf 123158187999296))) (node (node (lf 10403029131) (lf 1466419) (lf 1745107) (lf 3162407)) (node (lf 3691175955) (lf 66524816023577) (lf 123709890977949) (lf 3342685)) (node (lf 1288081172622131214) (lf 14228750536) (lf 1080992019110232232) (lf 85772107743256)) (node (lf 3154468875) (lf 8707854109071898132620) (lf 2039929) (lf 133055269191766))) (node (node (lf 1171471) (lf 102816619585683) (lf 118211661586583) (lf 3309875)) (node (lf 963870386017198214) (lf 12685107355) (lf 778327) (lf 3211625)) (node (lf 123708011454617) (lf 127007486173319) (lf 132507057627309) (lf 117658213859356)) (node (lf 7315365933) (lf 113813011087502) (lf 1711438234930348092) (lf 136355683172466))) (node (node (lf 5570224147) (lf 12148170901) (lf 16711950489) (lf 3375425)) (node (lf 3959644171) (lf 4362575901) (lf 1892455) (lf 3375481)) (node (lf 56628540137479) (lf 15638077641) (lf 1085497268139327664) (lf 126456051843126)) (node (lf 1360113478899384334) (lf 132506252353737) (lf 3195139) (lf 1360113478899384334))))) (node (node (node (node (lf 1204363) (lf 96218744414351) (lf 1728595) (lf 3326211)) (node (lf 12013707411) (lf 1098981675319574676) (lf 1117015867118911640) (lf 3547567)) (node (lf 120407060603027) (lf 103916399665309) (lf 128108608413863) (lf 3187075)) (node (lf 100616656707719) (lf 5302231115) (lf 64329148555315) (lf 113262180548666))) (node (node (lf 13355901063) (lf 11216124835161333661736) (lf 120410953375891) (lf 3359007)) (node (lf 117110136283283) (lf 100617260679318) (lf 6510321755) (lf 3342675)) (node (lf 8117288054694580748428) (lf 11806492703664302850080) (lf 13282196222757367775272) (lf 1490998)) (node (lf 11342766217) (lf 7315628109) (lf 66528306159669) (lf 117661569302606))) (node (node (lf 11476885643) (lf 63225878470707) (lf 1745045) (lf 3309867)) (node (lf 84023517546404981246148614) (lf 33539064487979) (lf 1008927827197329612) (lf 3490145)) (node (lf 6509830173) (lf 47834057990151) (lf 199018853187658) (lf 117657945423896)) (node (lf 102815948431499) (lf 43435743043599) (lf 1693423836756508728) (lf 133055537627226))) (node (node (lf 5301985295) (lf 1089973376486105234) (lf 15101255881) (lf 3424567)) (node (lf 88520954929301) (lf 1548349) (lf 106390194929471084095471648) (lf 3285391)) (node (lf 1417385) (lf 1646665) (lf 62129722499121) (lf 133051376877596)) (node (lf 11879686285) (lf 62127843434569) (lf 1056881) (lf 11879686285)))) (node (node (node (lf 2617319431) (lf 96768768655502) (lf 63228026216531) (lf 3514795)) (node (lf 14161207443) (lf 31339772698647) (lf 12765570287955625000986) (lf 3293509)) (node (lf 120409073868947) (lf 864795044787683500) (lf 1044962122311188646) (lf 3416479)) (node (lf 127005338427527) (lf 6107521035) (lf 1666395641519685682) (lf 126456320278586))) (node (node (lf 1138699) (lf 132503030849705) (lf 1089988771796639890) (lf 3490079)) (node (lf 954862087250813074) (lf 35737953558553) (lf 6510321749) (lf 3490135)) (node (lf 8117414157133615890572) (lf 12953551008) (lf 132506789404841) (lf 1753174)) (node (lf 1044931881915957384) (lf 13758980237) (lf 13724918087124272185396) (lf 131955220676686))) (node (node (lf 95118293049483) (lf 11289920813158069854226) (lf 1540282755446358086) (lf 3457327)) (node (lf 118207768879239) (lf 1414163272303001642) (lf 6510338139) (lf 3309923)) (node (lf 35736342732825) (lf 12027736546106405347334) (lf 1941613) (lf 131951596797976)) (node (lf 102266125508746) (lf 12322848423038629232654) (lf 1990843) (lf 133055940280416))) (node (node (lf 95667109314694) (lf 4094074931) (lf 14430052505) (lf 3277113)) (node (lf 720660063086346376) (lf 4362575931) (lf 15101206689) (lf 3539313)) (node (lf 1368103) (lf 5436416009) (lf 13577380161132188794928) (lf 136351119769646)) (node (lf 8707709976289488486540) (lf 12396716465226540220488) (lf 8658034785) (lf 8707709976289488486540)))) (node (node (node (lf 2617434119) (lf 62125695688749) (lf 12470404365078758055954) (lf 3178773)) (node (lf 7748434236364146507923) (lf 1396146674501730326) (lf 14832853147) (lf 3342667)) (node (lf 981886983818403978) (lf 1581121) (lf 66528037642343) (lf 3408255)) (node (lf 1035927981128999046) (lf 120410282221707) (lf 134706483716275) (lf 113262583201856))) (node (node (lf 2885902347) (lf 864788446912544936) (lf 7852499029) (lf 3260709)) (node (lf 3691192343) (lf 35737953542169) (lf 105180088500219139439820828) (lf 3473755)) (node (lf 1288047087359016974) (lf 1679561) (lf 136905372803241) (lf 1966192)) (node (lf 3959791659) (lf 15906611405) (lf 136355885498580) (lf 123159664394326))) (node (node (lf 94568470126730) (lf 133602945179827) (lf 14430134471) (lf 3211569)) (node (lf 819738705199775878) (lf 103916399648939) (lf 6376087631) (lf 3424615)) (node (lf 106113677893785) (lf 127008023060679) (lf 892973) (lf 102265050841116)) (node (lf 7315234859) (lf 936862535504150670) (lf 7852630109) (lf 136354877866086))) (node (node (lf 3422724115) (lf 7852236853) (lf 16711852185) (lf 3506491)) (node (lf 50031738724379) (lf 4094124061) (lf 194621209362531) (lf 3309941)) (node (lf 30239724199943) (lf 15638012103) (lf 132506789224625) (lf 117659958689846)) (node (lf 25841409253391) (lf 132505178595529) (lf 8657838145) (lf 25841409253391)))) (node (node (node (lf 10134610055) (lf 62126769446957) (lf 133605092925651) (lf 3490073)) (node (lf 99516071190675) (lf 12282380454) (lf 990912328639266970) (lf 3490127)) (node (lf 85837127663781805736280084) (lf 35737953509409) (lf 66527500754985) (lf 3539327)) (node (lf 3825606697) (lf 1679437) (lf 1099011914909499570) (lf 126456722931776))) (node (node (lf 11476770955) (lf 32439284441139) (lf 14832804051) (lf 3211559)) (node (lf 5838659603) (lf 94298575369917379513745432) (lf 121510733455517) (lf 3318163)) (node (lf 1288081172219478030) (lf 1630279) (lf 1117020816129196200) (lf 100065759117336)) (node (lf 3959775243) (lf 1695823) (lf 66528306077753) (lf 136353804124246))) (node (node (lf 3154239499) (lf 133603213631667) (lf 118211594469526) (lf 3326259)) (node (lf 963870385950048390) (lf 12550824107) (lf 778319) (lf 3342697)) (node (lf 105563922071704) (lf 127008023044231) (lf 16108069036) (lf 119857237147676)) (node (lf 11879686315) (lf 1712209) (lf 1711438234393477180) (lf 11879686315))) (node (node (lf 3422773267) (lf 16443154611) (lf 16711753881) (lf 3408193)) (node (lf 6107127819) (lf 4094009373) (lf 1612345848116297798) (lf 3424633)) (node (lf 10847144907794660253702) (lf 1908937) (lf 132506990543024) (lf 131953610063926)) (node (lf 1360112928808026126) (lf 1080978823360118984) (lf 3227907) (lf 1360112928808026126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7e392821d0e55 0xf623f0c37b0679 0x1b4a3f1c3dd06e6 0x1c5431346d38e2a) (w 0x4e43f2c67d0c4f 0x1b5c380864c8fcf 0x1fae38a867c8fd3 0x1a123f6c1010271)) (q (w 0x1c0437f46858c22 0x1e32340c6810fdf 0x184438247f18202 0xcf23f9c6310b8a) (w 0x1c54324446f88de 0x1bfc38086c48feb 0x1fde26984e88dff 0x1e3a3fcc5170b81))) (q (q (w 0x1b023fdc7c30202 0x1c4c2f147fd8c4e 0x1ffe37e86138c26 0x1b02400c7150df9) (w 0x1c5438948038e2a 0x201e2f188058d82 0x1b4c37e480989d2 0x1b4e28b87f909fe)) (q (w 0x1b62338c7150ce1 0x202e28286d98c1a 0x1922406c7ff0ff1 0x200433146498fd6) (w 0x203e1be85409003 0x1f82408c1a90a81 0x20561ed88138752 0x205e38987150dd1)))) (q (q (q (w 0x18c240cc0490011 0x5e40fc46318c22 0x20763fa86e89037 0x171240fc21d064d) (w 0x1c742f147ff8ffe 0x208e317860f1043 0xa82412c33f07b5 0x40409d48278162)) (q (w 0x205640a83dc9053 0x1cca415c1bb03f5 0xd643e1482d829a 0x1c1c32c482f8f6a) (w 0x59412786330cb3 0x20ce15882929063 0x20d61bb85070a7d 0xc8241bc39507a9))) (q (q (w 0xbcc2ed483985de 0x15ea41dc5e50b5a 0x15b241ec5810766 0xcf241fc21b0a46) (w 0x21061b9836307e6 0x210e0a580b70279 0x142a409c43d1025 0x1c3c3614845831a)) (q (w 0x1b2436348478e1a 0x1a72341c6831093 0x8d4199469d8dda 0x1a7e364869e9097) (w 0x139a333c60b0ccd 0x1c3c33f47fd8ffa 0x42c004467f8e1a 0x424004484d820e))))) (q (q (q (q (w 0x1c54359484f820a 0x19da428c6c10d67 0x1c3c33948538c1e 0x1ae242bc62910ab) (w 0x1acc385485390a6 0xccc0f2831490b3 0x1824348485b865e 0xcf242ec63b066a)) (q (w 0xd641ea485f87ea 0x217e25d885e90c3 0x11ba38cc7190bc5 0x1834327446f88ca) (w 0x45c003811490c7 0x45e1f8833c822b 0x219626f84dd0f4d 0x1712331c7150cc5))) (q (q (w 0x198c33e48678d02 0x1fce3f9813690d3 0x18ac356c7010d59 0x1aa2436c45310d7) (w 0x199c31546a98e2a 0x193c376871a90df 0x21ce0fe88718bc6 0xcc2329c6110ca5)) (q (w 0x63415348758452 0x21e6387870c90ef 0x1f42317c60f0c5d 0x21ee3bd879d0562) (w 0x59433687090c69 0x183c36384e68cdb 0x1b1e114816c8c1f 0x18dc12886030cb5)))) (q (q (q (w 0x21f634483348c07 0x18260b286090c75 0xc9231dc22d0d8d 0x72400446c78d06) (w 0x2206118832c90ff 0x1a6636087150d31 0x1aac441c70f0d69 0x21bc09b46ab891e)) (q (w 0x221e1ac83da910b 0x4da444c6d70a05 0x182c444488b8c62 0x17a42f287d08c17) (w 0x223611983309113 0x193c306862d0279 0xf54022806e8c9f 0xeac19e488f87b6))) (q (q (w 0xa7a448c4f107aa 0x21b409e489384f6 0x225e1f88890912b 0x22660c688930c75) (w 0x1ed23b6c4df0ed9 0x84244dc4dd09b2 0xd94025889d831a 0x227e03583db07b2)) (q (w 0x22863ea840f0f85 0x178c19287eb0e25 0x1e8a451c2fd0fd7 0x173c452c79b081e) (w 0x13643e448a78ba2 0x22ae28b85029153 0xb02456c4df0f65 0x130409342c18cda)))))) (q (q (q (q (q (w 0x1d8407a87c0915f 0x1ac0e4820c9163 0x22d632781fc9167 0x15e2420c8410b01) (w 0xdf429f48b78aba 0x83a1bec57f0af6 0x1d8a45cc183045a 0x1c7245dc78f01e6)) (q (w 0x208c09e471d8d92 0xdec1bf85809047 0xdec1d48404917b 0x1baa45fc3db07ba) (w 0x12b43e0460d8c1a 0xcec20246eb8ec2 0x1c5437048c18672 0xf6a461c6fd0dc3))) (q (q (w 0x6ec16948c586ba 0x1c0437a48c785ee 0xf741d4839c8deb 0x1c5437848c987b6) (w 0x15ec1d985608de3 0x14fc2c047158b02 0x233619b83b31197 0xc8a467c37d0ac2)) (q (w 0x5e43e1467f8cfe 0x1c3c33248d18ef2 0x134c39948d38de6 0x235e37e85c691ab) (w 0x17e246cc3df07b5 0x431988db8e0e 0x6d40de88dd82ca 0x23862d285c491bf)))) (q (q (q (w 0x1bf2379c70f0de5 0x6ec0ff46f18de2 0x2396035800891c7 0xe0401648e780da) (w 0x7ec3248324805b 0x17ec2fc80008703 0x17ee1b983648bf3 0x73a324c8550da9)) (q (w 0x9c1ed46d583c2 0x23ae2d1858e91d3 0x23b614b88010b8d 0x17ee1ee85fb07b1) (w 0x192a477c1df039d 0x83a339c6730e1e 0x5b2477c21111de 0xac43a948f1860e))) (q (q (w 0xc5419648f3855e 0x23d60b38169046a 0x23de3ca81bb0edd 0xb5247cc3f70679) (w 0x184433c48fb848e 0x19e62d185dc8c23 0x141247ec2b50b89 0x19c438548ff82f2)) (q (w 0x24060d281948ce3 0xad405b88850529 0x1b9637686e49207 0x79410646758cea) (w 0x69410646ed83c2 0x141432488fa920b 0x23ee12382d08c93 0x1b8a483c1bb0a95))))) (q (q (q (q (w 0x19d42a446e38e1e 0x9fc132467585a6 0x242e27a854c9213 0x7ea486c611059d) (w 0x153c2bc481d903a 0x1a2438386a2921f 0x217e25c885e8d47 0x6be1bc8377035d)) (q (w 0x1cda1bcc21d0e6d 0x15442ef49118fbe 0x245611e82a09227 0xcf248bc2b50f49) (w 0x246622f835308c2 0x117c1b1c37506c5 0x246421e833c9237 0x15442b7491988ce))) (q (q (w 0x1b5e38086d6923b 0xf7248fc2670541 0x12ec19e492186b2 0x249617b87589247) (w 0x249e012802908bd 0xf5a494c4430679 0xf52495c0210052 0x5ac11d492d86a6)) (q (w 0x15fc0d6853e925f 0x119c19e49318af2 0xd6c22f493388c2 0x24de23c833c926b) (w 0xcf249cc6f10b89 0x12e4491443f887e 0x24ee27a879e9247 0x45a49ec6e50a95)))) (q (q (q (w 0xfe41ea411787ea 0x250626b8730927f 0x5a40b582390665 0x25064a0872c9287) (w 0xcd400088db0d11 0x8fc12288dc8d13 0xff61fe833c91b7 0x121233ac1bb0ce9)) (q (w 0x172a4a2c3370676 0x5924a3c5010a2a 0x794197485d90ba 0xdec27849498666) (w 0x6be0d783649297 0x13924a6c37506c1 0xcec26546c78d8e 0x8400444c98992))) (q (q (w 0x180c0b244cb8082 0x34c06a80088c07 0x137405c8138929f 0x254e387862892a3) (w 0x13924aac5a30ffd 0x220c38b4957900e 0x256e2f1848d12b3 0xe161c2838d0d11)) (q (w 0x3cc4a8885705a5 0xa54437813c871b 0x257e0f6816c92bb 0x25862f582fd0645) (w 0x219e2f888670645 0x151a4b1c3b70ac1 0x14ac2c049658aa2 0x25a60ab832e92cf))))))) (q (q (q (q (q (q (w 0xcf235ac9530d69 0x160223dc47b08ea 0xc9c2e382130a2a 0x11cc49b4953857a) (w 0xff61fd83fc926f 0x25ae1c580f50921 0x16042bc81e912c5 0x25be0e2816c92db)) (q (w 0x117a4b8c0f30271 0x2414108497386b2 0xf6c010888e920b 0x12402083d892eb) (w 0x123c42884e492ef 0x14641f6856a90a3 0x25ee437829492f3 0x314436c86d0271))) (q (q (w 0x624297850a92fb 0x26061f284e892ff 0x1c762f1871d0d5d 0x1c5c2f1498388a6) (w 0x261e2598956930b 0x25a24c4c4a712ad 0x1c3c38b498b860a 0x1764386c5e30e1a)) (q (w 0x1a4634883348e2f 0x138a4c6c70b0bb5 0x1aba389c7131006 0x3144c146af8d92) (w 0x260e308871e9007 0x25824c7c5e305aa 0x19aa4c8c6cb0d0a 0xa5438f866b8d0e)))) (q (q (q (w 0x2ec15a89938bc6 0xf6401183d4932b 0xcba4ccc3f9132f 0x19ac14c499b82ba) (w 0xf544cb8364933b 0xa840128194933f 0x31409c49a1853e 0x205e40b85e29347)) (q (w 0xa824d2c51709fd 0x62428549a7811e 0x142c01483609353 0xd7428949ab8a12) (w 0x14244088512935b 0x26be01083da9023 0x14f24d8c10105a9 0x40424849b38352))) (q (q (w 0x1a3e3478334936b 0x16ba4dbc4d90bc5 0x67429446f78dee 0x178a4dcc4ff0a0a) (w 0x10241c247138e26 0x10263518334870b 0x178a351c6c90d71 0x31414a46b99306)) (q (w 0x26464c884e49307 0x5b235cc6b905a1 0x201427349bb8466 0xcb2402c4a7136e) (w 0x256424749b785ce 0x110c27849598bc6 0x26fe0468008937b 0xa7a4e0c52b0af1))))) (q (q (q (q (w 0x24424e1c2a1004a 0x17b43fc4911862e 0x210e26988428ff3 0x1fb247ec5ef11f9) (w 0x17b441f47ed89b2 0x1b4e2f686d2907f 0x2622363c5f70d8d 0x133c4284989899e)) (q (w 0x214619b8896899f 0x201244bc5eb1145 0x1814000480589a6 0x181e30380008c0b) (w 0x22fec5fd0001 0x180400045ff8bfe 0x180631981648003 0x592319c63502c9))) (q (q (w 0x18e40b246358c6e 0x9e6330827882cb 0xcd231bc68b0669 0x1c7c2f143358d1a) (w 0x178e38d85e28c73 0x9e2312c70f0c49 0x1b2430f42798e02 0x188634386208c3f)) (q (w 0x1a4a330c7070d99 0x1c1c31e46878e0e 0x191638386448c7b 0x18ca2fec7090bf9) (w 0x1c2431b46338e12 0x17fe37d85fe8c6f 0x2345c6e70d41 0x1b9c31a40018dce)))) (q (q (q (w 0xcd637383348c6b 0x1a3a302c6bf0c09 0x19ec321468d8d7e 0x197e33d865e8c87) (w 0x20d2303c67b0c0d 0x17ac41c467b8352 0x1a4e26e89a28d1f 0xe32350c003113d)) (q (w 0x17a44c4438d8286 0x1b2626e88028d7f 0xf3a366c5e91009 0x1a742498455026a) (w 0x1c642f188830d5a 0x59c46546e7930a 0x24c437dc56103d2 0x1c1e33885da8e03))) (q (q (w 0xc8a384c1e502d9 0x147c42e470f85da 0x184c33e471b8a3a 0x200e40b856e8e3f) (w 0x1972402c23502d9 0x8cc40248358c0a 0x227e1c9899e9073 0xf54451c0450739)) (q (w 0x7a42b048cb87b6 0x181a4c4c5790b02 0x268e09e80c3017e 0x12424e2c2fb0c11) (w 0x12b407b85df10b2 0x220c4c249c785ee 0x272e256896a9393 0x1b424e6c08f0859)))))) (q (q (q (q (q (w 0xc9a4e7c4f70c0e 0x1a042e349d18e3e 0x15e41098515064e 0x6dc42e49d38afe) (w 0x275e295896c93ab 0xa7a401c5511005 0x10a422f49d9834a 0x27761af845e93b7)) (q (w 0x277e410862f0271 0xc8a4f0c2e70661 0xd941ed471f8e3e 0x278e1ce80450006) (w 0x209a4f2c5890bb9 0x181c36f49e7847a 0x1b7636e852493d3 0x230c4b249eb8c66))) (q (q (w 0x230e2d184f50ff2 0x2096229805d1049 0x89240cc81907b9 0x5b2112c6330cae) (w 0x156442e49ed8616 0x79411c49ef8ab6 0x219a4f8c333065e 0xcc24f9c2bd05de)) (q (w 0xcca4fac2330606 0x205c2b549f78aee 0x27e629589aa902f 0x27ee07a84ad091d) (w 0x117a4d3c095134d 0xe2c4ad49fd8046 0x1c4e1f4871292b7 0xc8a4ffc6070d29)))) (q (q (q (w 0x15442ec4a0182aa 0x281629685089407 0x18dc36e435786ae 0xddc1b985788c6f) (w 0xe941d183c88dbb 0x114c03e841a940f 0xeb41cd441b889e 0x282612b816c8737)) (q (w 0x932204c4090835 0x3544ee441b851a 0xe9c1d1854693bb 0x283630486de9417) (w 0x5fa507c5a31405 0xddc2854a118c82 0x18145084a138a26 0x1ff63fe81389423))) (q (q (w 0x2250ac67d064d 0x13c250bc0cf0196 0xdfc4c44a1987fa 0x88415d868e9437) (w 0x287e17787ea943b 0xc82510c345089d 0x16ac4f782bb0442 0x288e2ef85dd0b5a)) (q (w 0x28622b5c5590ad5 0x14b44c44a2588c2 0x101c2c74a27866e 0x97c14f4a29847a) (w 0x130425f833c9457 0x28b6125858e8983 0x177a307c60f1041 0xbdc2738847908e))))) (q (q (q (q (w 0xa40c94a2f8966 0x1152518c50b0a12 0xcf2519c413017e 0x118c19e4a358a6a) (w 0x14c42844a3788da 0x14241ba89aa9473 0x11fc23b833c9477 0x110c1d887e088ff)) (q (w 0x28f617783228fc3 0x190251fc2ef0649 0x19140e04a418c0a 0x1bd42c546458c02) (w 0x9741534a438e32 0x140e28a8502948b 0x22523c2830b71 0x9740044a498082))) (q (q (w 0x2936129816c9497 0x103c5104a4f8312 0xf7c2bf471d8e3a 0x29461bd8a269443) (w 0x27b2529c0b70271 0x295e4b48a55861a 0x268252cc3030659 0xd642844a5b84be)) (q (w 0x291e523832e94bb 0x297e1ea8375133d 0x65227fc4f509fd 0xd3a530c5370a56) (w 0xd3e228844f0032 0x25ca531c04307b1 0x28404b4a6581a6 0x1bfe37f84e48143)))) (q (q (q (w 0x299e10f82210c11 0x147e28f81750a01 0x20c2534c0c50279 0x4440044a6b84da) (w 0xe0c1ec4a6d821e 0x29c6010819294df 0xcb428a82130ad9 0x1a3437b4a738b96)) (q (w 0x29d61d589288def 0x15e253bc5150a21 0x14ac4308a79875a 0x115c1ea4a7b87e6) (w 0x23e61f988f894fb 0xcf41fb85351311 0x24b61fb892c94ff 0xd6443088a307b5))) (q (q (w 0xcdc19d84809147 0x2a062a7857c8903 0x1bea541c3531195 0x29e44c446fb875a) (w 0x1bee37d893094f3 0x173446583771311 0x10fa542c3f7066e 0x196c126443f8756)) (q (w 0x17fc30a8068950f 0x117c1e9849e9513 0x2a360c889ac9517 0x2a3e0c8835d0a21) (w 0x25ca548c43d0861 0x2042049c0930116 0x28e2549c50906fe 0x6940c94a3986aa)))))))) (q (q (q (q (q (q (q (w 0x2a5e29985ca952b 0x13a42e38569064d 0x184c42487ef0cfa 0x1622b4c8210e32) (w 0x2a66093812903d6 0x113a54dc40f08a1 0x145c2b84a9d881e 0x219e2d18866953f)) (q (w 0x232a429c85305a5 0x8f414f4aa186ea 0x2a9605b895c9547 0x15e2553c61105a5) (w 0x1422554c33d076e 0xfc449b4aab8a56 0x2abe109832c955b 0x88e31986570445))) (q (q (w 0x5b2319c84709c9 0x11142dc46578602 0x8e2558c5cb108f 0x27ba559c16902d6) (w 0x26424f7c5ad0b56 0x12cc36349918966 0xaf43c146c785fa 0x2ade17b85de956b)) (q (w 0xd6c55cc43d1029 0x1fc4184abb926a 0x23c618488f0957b 0x2afe07c80fd0c0d) (w 0x2b0615c82f90645 0x2b0e10a82190c01 0x2b1607d80ff0c09 0x130e26284c30679)))) (q (q (q (w 0x2b1e17482b70645 0x2b2610a821902c9 0x2a52565c2fd0ea9 0x83254ac021040a) (w 0x1ac1ee4acd8456 0x24140cb8210959f 0x2a7420786aa95a3 0x2b4e01482108d57)) (q (w 0x142a44ac0b91129 0x10f44e64ad5830a 0x2b5e4a58484939b 0x4a256cc30b065d) (w 0x17dc4104adb820a 0x2b6e0518ada95bb 0x82a56fc1a9032d 0xc0c32b4ae1830a))) (q (q (w 0x3d426c813a95c7 0x29260458a4895cb 0x21ec573c4710e95 0xbdc33a4ae9855e) (w 0x231c33889128ceb 0x5bc0fe467185ee 0x2bb650d86fa95d7 0xf743f08041093d)) (q (w 0x2baa577c39907aa 0x5bc4764aeb8ca6 0x23b628485130a2a 0x2bc60b3822b06f9) (w 0x1bc63fc86f10b15 0x207648e81bb1039 0xf6a579c1e302d9 0x155c2ed48139026))))) (q (q (q (q (w 0x2bde213891a95eb 0xa9257cc1d511b9 0x6a40c94afb831a 0x117a57ec5090a26) (w 0x2ba43bd4ab99572 0x2bfe21e893495d3 0x2c062e881bb0f19 0x144a581c4f30a99)) (q (w 0xd6457e4b0586b2 0x6ec27a864895fb 0x5a448f464982f2 0x117a48fc2a5032a) (w 0x5cc46e4b079522 0xec4202417382f6 0x2c2e379858e9613 0xa4a586c65303f1))) (q (q (w 0x204c4b94b0f848e 0x2052409c3591242 0x2962588c43d08ae 0xd642884b138466) (w 0x117c0118362962b 0x247c01082a486c7 0x840118512962f 0xcdc1bd8a829633)) (q (w 0x2c6e17787289507 0x7e4167816f1545 0xf6a551c6530c22 0x2c761fb898906ee) (w 0x7e258fc52b0a15 0xb3a590c21302de 0x13c2591c23f05e6 0xeac1ce4b25955a)))) (q (q (q (w 0x2ca61bb8364964f 0x176a595c1ef02d9 0xdd41b24b2d8aa2 0x2cc627a858c965f) (w 0xf32599c0670e59 0x21c40ff4b35868a 0x2cde033882290e3 0x1d8259cc0c508a1)) (q (w 0x20b43954b3b85fa 0x1e1c079875a905b 0x1e440798764967b 0x2d061f483ca967f) (w 0x18e2305c60b0d35 0x2436177869b921a 0x191a5a1c0670f2d 0x82a0e0c1c10c0a))) (q (q (w 0x132c10546478daa 0x173c13244cb841a 0x8ac2654b4585ca 0x1bfe37f85c4968f) (w 0x144a5a4ca1306c1 0x70c3924b4b867e 0x2d3e1fe8580969b 0x13da5a8c30d02d9)) (q (w 0xf225a9c6090da2 0xe2c1e543c98716 0x2d5e0c582a696ab 0x2d6625384b30ebd) (w 0x1ce25adc5a30f61 0x173c5834b5d8b46 0xb940468b44960f 0x2d8627a877c96bf)))))) (q (q (q (q (q (w 0x8425b1c301065d 0x9641724b6585c6 0x8a4116816d0602 0xee402c4b678406) (w 0xcdc19c84cc8773 0x1bae5ac86ea96d3 0x83a5b4cb691295 0x142a5b5cb19031e)) (q (w 0x83a5b6c5cf09f6 0x5b25b7c01f004a 0x2dce1178b718456 0x172c4d9c37f1365) (w 0x100a5bbc84716eb 0xa7a200c401066e 0xfa427344038402 0x2dee28b856c96f3))) (q (q (w 0x106e136807b0835 0x2df619c83fd144d 0x12425bfc52b0af5 0x154440b4b818716) (w 0x6ec2a448178bce 0x2e16299850a9707 0x1404782a115bd 0xc440b58312811f)) (q (w 0x13d440585e28623 0x202e11683328627 0x127a5c3c0d30011 0x15fa5c4c4bb072e) (w 0x10c105495f92be 0xa7c04682669717 0x60c0b64b8d854a 0x2e2e5c5820e971f)))) (q (q (q (w 0x2cca5c8c33708f5 0xb6414f4b9387f2 0x6a41074b95971a 0xcdc58e4b97835a) (w 0xcdc1ce87e2963b 0x2e6e29b87149733 0x1d52529c14314a5 0x118408b4b9d81e6)) (q (w 0x1dd25d0c4f1173f 0x16841434ba380ce 0xb442ee8099047a 0x189442a8879023e) (w 0xf402c411f85ee 0x120a312c129025e 0x27325d2c3370676 0x55c56c49cd88b2))) (q (q (w 0x28fe2f58a3e974f 0x24724dac4d91369 0xc1c56d491d8bce 0x19e62f2867895b7) (w 0x2ce2489c5e71225 0x135454d4b3989ba 0x2d5e06a8b569537 0x27ea4b5c4d712d5)) (q (w 0x135c4e549fb89b2 0x20a626c88289397 0x2b02519c4dd1465 0x13745344ac18bca) (w 0x2ba618b8ae894d3 0x2de256ec4d315b9 0x17dc5004b798be6 0x214619d88509403))))) (q (q (q (q (w 0x19c238ec4d70e39 0x54c36346718bce 0x2e6e0b38b9a8d8f 0x2552406c5ed1019) (w 0xcdc44f49558bca 0x1c4e2f98712913f 0x268a44ac4dd1129 0x137c37349a389ba)) (q (w 0x274e2f889d28dcf 0x3724a9c5f112a5 0x25e206dc0db000a 0x135454e40dd8be6) (w 0x2a762688b4092f3 0x2de2583c5d1160d 0x17b45074b4189a2 0x1c4e2688712941f))) (q (q (w 0x28ba4adc4d712b5 0x13543554a2f8bd2 0x1aae2f58a1e89ab 0x2072486c5eb1219) (w 0x7c4fe481d8bce 0x1b5636a820893fb 0x2b7a50fc4f50a01 0x13925bcc0290a0e)) (q (w 0x2eae2598ba99092 0x82c5c581e3039d 0x2ebe28a8714975b 0x2ec63ae8a2f0f6d) (w 0x2ece13380050329 0x1c25dac27b172a 0xf442894bb79716 0x6340c1837c9773)))) (q (q (q (w 0x2ef600f82a49777 0x2dd25dfc0eb02c1 0x15442a44bc1831a 0x2f1602585fa9787) (w 0xa925e3c20d0e49 0x11c2654bc99782 0x142c50985409797 0x251449484f08a83)) (q (w 0x149e50685269253 0x2e32506c1a51729 0xa0c2e54bcd834a 0x172c13f82a0979f) (w 0x1f5428b87dc97a3 0x2d265a4851297a7 0x1ce25eac38b0925 0xe2c2a64bd78b3e))) (q (q (w 0x2e2c00f807097b3 0x60c14f4bdb841e 0x2f7e173888097bb 0x2f864fd88590bb9) (w 0xb925f1c3f902c1 0x1c0458be5839a 0x2fa611a832c97cf 0x28aa5f5c0d10541)) (q (w 0x1cea52dca5b034a 0x8a452c4bed8b46 0x2fc62d187d897df 0x2fce3b484ad0f91) (w 0x2b8a5fac4ad0e61 0x2b41434bf78306 0x2fe62d18782815b 0xf6a5fdc4ef14bd))))))) (q (q (q (q (q (q (w 0x9c1524bfd8052 0x61c52682a097ff 0x116c06c4c01804a 0x292600f8a489807) (w 0x30160468b6f0011 0xcba5c3cb57170d 0x845de4c0782c2 0x11a423e80d8977b)) (q (w 0x302e0c582109813 0x974172808b0541 0x303e379858c981b 0xa7a608c0d30541) (w 0x293c1524c13831a 0x1c3433c4a4f8542 0x14dc558470d8bca 0x305e1168ae0982b))) (q (q (w 0x2ac260cc10f0995 0x5741994c1b8a66 0x307e1238294983b 0x30863d681790ee9) (w 0x1cd2611c1bb0e51 0x309e3938c2582f2 0x1d7a614c255053d 0x4ec4148c2b81e6)) (q (w 0x30be2ba85ca985b 0xb3a618c52b1461 0x30d642a8c338376 0x1f0261bc4f50f85) (w 0x30aa61cc7ab0716 0x2dc3a34c2b8202 0x17bc4044747818a 0x840e7820c9877)))) (q (q (q (w 0x3d43ab4c3d8006 0x2e43c44c3f8202 0x2e43bb4c418e82 0x1dd23a3c7470e7e) (w 0x52c3994b5596aa 0x311631788289887 0x28ea623c1bb03f1 0x2c3431c4c4988b6)) (q (w 0x10cc1d28688961b 0x178a625c3690102 0x31414b4c4d8bce 0x7e40198af8989f) (w 0x8741924c5183fa 0xabc0a4832298a7 0x66c13a816498ab 0x316603387aa98af))) (q (q (w 0x16da62dc0671169 0xec5954c5d888a 0x1f7c3d040438086 0x15445c147df86f2) (w 0x317e262847a9657 0x2f824e8c2b113a1 0x2f8617e84ad0bd6 0x1a32429c8530921)) (q (w 0xaf4500468d895e 0x271617c89c49403 0x1be22b5c3eb0ad5 0x12bc3484c6194ce) (w 0x31842d74c638962 0x27142ed4c6184ea 0x1a36258868c98cb 0x2e32633c0cd0549))))) (q (q (q (q (w 0x1b3c27b4c698b0a 0x168c2d68b528d9f 0x26b60c789ac96a7 0x602293c1a30a4d) (w 0x31ae0fc81fb0026 0x1502636c01702fd 0x1822637c50b172e 0x176a638c2b30556)) (q (w 0x31aa2dfc56d0b7e 0x4e2635c6010c7a 0x1745374c738162 0x31d6372854894df) (w 0xd4263bc06b0419 0x83a1a8c6070d2a 0x255a63cc06d0316 0x2b044c0860918c6))) (q (q (w 0x184c33e86130d82 0x31f607e85f898f7 0x2e1263fc52b0b95 0x78c38a4b85830a) (w 0x2a9c31c4c8196fe 0x320e44f8a7e954f 0x1c7e269814d0e3d 0x150e2ef85430921)) (q (w 0x83a642c47307f9 0xfc444f4c8780ba 0x322e1fc89669913 0x582646c16f0411) (w 0x3042fc4c8f94aa 0x324e1f8847a9923 0x12cc1688ba90ced 0x17a426982f701e6)))) (q (q (q (w 0x40425387fc9753 0x220264ac5e909a6 0x8456f4c9784f6 0x326e31e86009933) (w 0x286229ac535169d 0x2c241ec4c9d88e6 0xdac2944b098fc6 0xcf264fc5010a0a)) (q (w 0x32862bf88bd076e 0x328e07c8245131d 0x32960ff81350531 0x329e0bb817111b9) (w 0xb3c07e82f5194a 0x194c5918ca3131e 0x328e31c86110cd6 0x32a605e80c111b9))) (q (q (w 0x180463ec0f918f9 0x324605e8c909957 0x6e40bb817111b5 0x6ec34d4cad8366) (w 0x13c426289368d37 0x18c02f8604995f 0x32862218ca09963 0x1602659ccb102c9)) (q (w 0x19455f4cb587f2 0x16042ae8a34996f 0x1fc5354a358afe 0x832535c2d3059e) (w 0x2e2c602496f92de 0x30160c68afb053e 0x32e65ba827f16ed 0x164265dc3df1011)))))) (q (q (q (q (q (w 0x73c1054cbd89ea 0x3240044cbf9716 0x33061c183d68193 0x13d44c286e30a99) (w 0x331636f8c9e9987 0x8743554cc78c12 0x332e03388289993 0x241a666ccb11591)) (q (w 0x60c5c649078716 0x29be537854a999f 0xb4a668c0b10549 0x19ce0dd882b0ce6) (w 0x334e29582311341 0x23aa66ac2b10ea9 0x20d41284cd7881e 0x336625387c8906b))) (q (q (w 0x40a66dc6bf0e61 0x2b22081c5ff0c46 0x1b410746238c0a 0x337e107872499bb) (w 0x1c9a41ac07f1069 0x129c3984ce1818a 0x3396105872499c7 0x25ee062897b0d25)) (q (w 0x1802673c34511fd 0x1940814ce98552 0x7945bf4ceb80c2 0x1b41084ced83da) (w 0x33c607a872299df 0x2202679c6930e4d 0x2cdc3964cf595c6 0x1cb41f4873699ef)))) (q (q (q (w 0x33ee31d872499f3 0x1442076c0ed050d 0x21fc3924cfd8a66 0x33fe2f387cc90ff) (w 0x172c221837f0905 0x23cc55a873e9a03 0x23cc48b8742956b 0x245e44e872491e7)) (q (w 0x340e05c80670279 0x21ca682c21d0fd5 0x17f430d4d0782f2 0xac439d40c7818e) (w 0x342613888348c37 0x1c9a685ccf91011 0x343e39d8d0d8562 0x12c1cd4d118646))) (q (q (w 0x1d9407a87c48737 0x2bae57582a49a27 0x277a68ac63115c9 0x2c45754d178202) (w 0x346e41186391a33 0x1d6a68ecce309c9 0x2e3268fc7a901ee 0x7d44144d218312)) (q (w 0x20843558aa70c5e 0xa92691c10105de 0x3143bc4d2582de 0x3ec3444d278f6a) (w 0x34ae3178ae49a53 0x183c44183a10921 0x2682696c4a5130a 0x140894d2f949a))))) (q (q (q (q (w 0x271463141138006 0xc00281189a63 0x34d608087289a67 0x49a69bc1010ee1) (w 0x1bda25fc4bf0156 0x8744e846f786da 0x18f40c04d398be2 0x17ac6914d3b9586)) (q (w 0x34162fa8d049a47 0x1c9269ec2470d71 0xac42e34d3f9666 0x15443d74d418bee) (w 0x335666a87689a87 0x35163ba82b10f65 0x31fa6a3c3e51011 0x19b41614d498b66))) (q (q (w 0x19b62d985ca8587 0x1a22294c9e90a51 0x51c3ac440b8816 0x26c60dd89b093d3) (w 0x124a2bdc1ed0af5 0x287a1c7c0ff071e 0x122c2c84d4b82f2 0x1aee68a86ba9a9b)) (q (w 0x1c8a68acc2303f5 0x3cc4634d4f828e 0x354e3ca87691aa3 0x1e426aac9870e45) (w 0x20141994d578376 0x1aee35d89ca9ab3 0x1dc26adc0670f0d 0x17cc39b4b9d973a)))) (q (q (q (w 0x357e07987229abb 0x1ca26b0cb3d13bd 0x13d45c14d5f9abe 0x2d465d38b509ac7) (w 0x1d0a6b2ca571a9d 0x1c826b3c14d0296 0x3cc4ef4d698296 0x52c0a3873c9ad7)) (q (w 0x1ca466587309adb 0x1c826b7c6cb0c62 0x1bac4ab4d7192a2 0x1da26bac4e11ae7) (w 0x12cc3b24d778966 0x35ee5f1857e9af3 0x6940d68a2b1561 0x5443ad4a2b82d2))) (q (q (w 0x5443b24d7d8e8a 0x5466be87130e9e 0x31ca389c8931719 0x3cc08f82a10c52) (w 0x4ac22580ae823f 0x2e467b4c73824a 0x208c356882499ef 0x35f605c88258e32)) (q (w 0x52c4048cf707be 0x20241ef882499ef 0x120c1aa8974904b 0x9fc2da829f11f2) (w 0x35fe63f852b1562 0x35826c0c5cf0e71 0xd1444a4d61966e 0x360e1828160912b))))))))) (q (q (q (q (q (q (q (q (w 0x2ea4196830d0eb9 0x36160b687890466 0xa9422f80291235 0x84c52a832c9b0f) (w 0x15441f4881d1762 0x1e243d387bb00ce 0x19c59e481d89c2 0x20225d8c13d0272)) (q (w 0x11b429e4d8987d2 0x79c0964d8b8b96 0xcb26c6c30d065a 0x35bc39641eb83d6) (w 0x2aba6b7c14b1a3a 0x2ccc0b088b5061a 0x1422557c1f113e2 0x15ec1964d8f8b92))) (q (q (w 0x26c4394457b8466 0x347436586110e62 0x364611e814b1363 0x223a6c9c7ed0e61) (w 0x16644084d95901e 0x16664b983591506 0xa82541c1010e61 0x1cc26c8c5cd1b22)) (q (w 0x366609c8d979a6a 0x2c468e86cb0c62 0x36466c885cd0296 0x36426cdc33b090d) (w 0xc2c1964d918b9e 0x5ac4f8823902c2 0x2abe557816d1b3b 0x28ea53dca7b146d)))) (q (q (q (w 0x207640e8d9f8a56 0x2aba6d0c45b1555 0x20746d08aaf83e2 0x5bc0f889a109c2) (w 0x2076058829f09f6 0x94004845915dd 0x12cc079867095df 0x30441ac8aee9b43)) (q (w 0x26842e9881d0e5e 0x52c07081f1053e 0x367240ecd9119ee 0x2bbe27081f118fe) (w 0x4f431688631a29 0x15dc4478d159666 0x35422d8aef1b16 0xcb42e582130e5e))) (q (q (w 0x234133827b04fe 0x52c07081f1103a 0x20760588d9119ee 0x84c1968c8f0665) (w 0x3842708b33116a 0x35ea577c0b10296 0x15cc196833314aa 0xd6452e888f0aee)) (q (w 0x33dc07081f10e5e 0x2bbc0128d9109f6 0x1384557457382de 0x5bc058814b01c2) (w 0xd646ca8a5c955f 0x15cc55781f10e5e 0x7c414f89a1004a 0x364427d881d19ee))))) (q (q (q (q (w 0x13ec582872e8ae7 0x2c40a58d14955f 0x323e085849e95df 0xd4c22e80090df6) (w 0x13a425083df111e 0x354403808d09ca 0x2bbc55785d30e5e 0x38427081f1180e)) (q (w 0xcb41098cf70296 0x234133829b1126 0x2341338d9d1b22 0x13840f8881d0ae6) (w 0x16e2274cd9101c2 0x363422f8d010892 0x141c0488087012a 0x584558816d04ce))) (q (q (w 0xa8465c89f11b3a 0x2f445584573854a 0x25d45998872903b 0x9ec19682130aee) (w 0x2984002802904ce 0x20742b9816f03e2 0x13840f882a1054a 0xcb410988728ae7)) (q (w 0xa940b782a104f6 0x15ec0b648739666 0x109c0ca845f0a0e 0x21cc1338d85000a) (w 0x52c67b81f11ade 0x13a415282a1047a 0x6ec58648739b22 0x15dc52e4aaf8f12)))) (q (q (q (w 0x644004839910c2 0x65458b8aba95df 0xcb41098aaf15de 0x5bc0f8827b04aa) (w 0x25cc0ca4aaf89f6 0x99c6c28005084e 0xa940f885d3155e 0x13a443982a1047a)) (q (w 0x99e0a58cf71b22 0xd644ba843d11f1 0x201c68e487392e6 0x2abe4aa87d8900f) (w 0x2bbe0a582671a15 0x2bbc549c3591525 0x15cc133872f09f6 0x38467b8d9109d2))) (q (q (w 0xa946ce8bb28ae7 0x38427484e10542 0x15cc0f882671b22 0x2c5c5fe891e84cf) (w 0x5a469044e9854a 0x2bbe2d185da8ae7 0x2e340d48cbb0b01 0x8d46c881690296)) (q (w 0x15446b14bfd84ce 0x1b8c39b87390e52 0x15cc5fe89850e6a 0x2c12133c2671b22) (w 0x2c4c697487390e6 0x2cdc5ad87fe97fb 0x17440a588069977 0x2abc3ed426784ce)))))) (q (q (q (q (q (w 0x2abe1bf853c900f 0x26841298cf79562 0x1cdc5ae87f89a03 0x184c37e873b0e6a) (w 0x5a40c48b949a2b 0x3052690c235065a 0x6a45ca4d6382d2 0x361627d8b049adf)) (q (w 0x145c46bc61311ad 0x26840d2832c9b17 0xd6440a4d91853e 0x2eae5d586769b2b) (w 0x11142418a851afd 0x1c52542cc7f14f6 0x59c11a8d7f8a5e 0x15fc1d688ca9b3b))) (q (q (w 0x2c126d1c35910c2 0x358c5fe4da592ea 0x36a613387209b4f 0x36863948da10e45) (w 0x231a6d5c9690e6e 0x2d4459f87651756 0x2d446d04b3f8f22 0x253259fcdab167e)) (q (w 0x35ca4a6c02708b6 0x2d464b484e10b9a 0x2d442708a551ae5 0x26c25a8c5cd1b52) (w 0x62414f823d0b9a 0x8f434d49b196a2 0x6245a8c29f0e52 0xcbc17387211aca)))) (q (q (q (w 0x26c613389b10282 0x2eae0ab8a550655 0x8f43948ba90e45 0x1d5c07a878a9acb) (w 0x2a14624881c9b43 0x142a542caab0a56 0x14542bd87151642 0x18e437e86530b82)) (q (w 0x2a143a985a30c26 0x7c43a087510376 0x295c6aa4a8589f6 0x13845428a571a9e) (w 0x2a164d8857304ce 0x99c5428b3f0e41 0x18e2542c9b10ae6 0xb9c10981bb1546))) (q (q (w 0xcbc19987571547 0x295c5428141028e 0x99c4d885730e42 0x2acc141832c84cf) (w 0x2a165bb8b8c9363 0x372590c0290329 0x19bc31a83350ab6 0x235c2d585ad057e)) (q (w 0x145c2b586fd0ff2 0x2e3215fc6130dd2 0x2dea2adc9a11766 0x1ba42b5c7370aa2) (w 0x6945a8466f8c26 0x55c4b4833305ce 0x268252bcda914ae 0x295c6a781f11aca))))) (q (q (q (q (w 0x3ac152426784ce 0xc54197832d034a 0x36a4133816902ce 0x2fc4598426794ae) (w 0x15ac39a4a578fb2 0x20e641c8332967f 0x93e1278cb10cb9 0x2d464b887ed0ebd)) (q (w 0x4d4058891505a9 0x24566168b510376 0x35ca5c6c5510e2d 0x99c270898b0ba2) (w 0x28ac0b64bb39b52 0xccc515c3010606 0x6b42854c49865e 0x262c6a74d658312))) (q (q (w 0x99e1338da91766 0x2ece222845b0905 0x1f126b9c59b1ac9 0x168c4064da99226) (w 0x5460a889569b57 0x1d6a6d6c59b1631 0x2232483c75f120e 0x7c43ef488d861a)) (q (w 0x2cd626d8b348fbf 0xe3a1e4c4d70791 0x2345f3438f89b2 0x306e0b48c1a97cf) (w 0x207a62dc4df18b5 0x13444c0481f8bea 0x260629b8cd289a3 0x14d25bdc5ed16f5)))) (q (q (q (w 0x136c68145358672 0x25f626e897c89b7 0x1c7a269c4d30ff9 0x51c5d4471f8bee) (w 0x26462f489908ffb 0x288a59bc4df166d 0x17bc2684a238bea 0x135e26b8b8089a3)) (q (w 0x2742047c095011d 0x179c40145f18be2 0x54e0a989909007 0xcbc19983011009) (w 0x295c3e9499193ea 0x15442b649d18fb6 0x195e32b832c94af 0xccc4f883011419))) (q (q (w 0x2a444fe4a0d865e 0x351c1a2840893fb 0xe9439787350e5a 0x208435789571012) (w 0x2e0613387328813 0x2c432e8cb10279 0x8f413682a1049a 0xa24521858d0826)) (q (w 0x1c6437a86390c62 0x283c08e85da9753 0x35c4669c7230aa2 0x1c2c3188b5d0e6e) (w 0x1cbc39c86130c72 0x4d40fe4d038e76 0xcfc38a84530426 0x142c284857b02de))))))) (q (q (q (q (q (q (w 0x218c27d84f50e6a 0x35c438c86ad0bc6 0x2ea65d486390c62 0x2ea26a3c0b90e41) (w 0x14543918d7101e6 0x1bf431887ff0b82 0x340c309863916ba 0x1cec5d4c72f0e72)) (q (w 0x5045c0815b02ba 0x36be2e787289a07 0x1c8c3178d7101e6 0x2e040ad815d1042) (w 0x340e39781411a06 0x35c26d8c0f30e51 0x2084317872f1abe 0x36d65bd873a9b67))) (q (q (w 0x1c8c3178db11ae1 0x17443984db19042 0x1c8c6b880f51b6f 0x56c0a088210c5e) (w 0x36c45c08d0308fa 0x340c23e815b0282 0x5b2681c72f1702 0x24a24fac9f516c6)) (q (w 0x2f326b8c94507fe 0x27c25e6c9f11566 0x18345bd4db18ae6 0x36ee21e849e9b73) (w 0x1c326decd03065d 0x36fe3e887cf0dd6 0x283668181f11419 0x340c19981f11799)))) (q (q (q (w 0x50c3914a0d941a 0x29545d48bcd8e42 0x1cec5068d031096 0x28625d4cd03065e) (w 0x128450c4dc188ea 0x1ccc23a87390e1a 0x2ea419782e704ce 0x11d639d8d03141a)) (q (w 0x2ea60b481ad1561 0x172a6e1c1f113e1 0x371613d82831302 0x3714558852b0ab5) (w 0xccc5158ba9141a 0x340c0f88475065e 0x2a6c1a287c288eb 0x2a84494455b88a6))) (q (q (w 0x20ec55e4a0d928a 0x154434d81bb05a6 0x11d66d784749077 0x36f46818aa30665) (w 0x8b4392447588ea 0x2a860c18b949457 0x28ac19681690e4a 0x13d43784aa388ea)) (q (w 0x2af60c685408de3 0x1c9455184fb1a2a 0x5046854aa388ea 0x2a1e0008a869a07) (w 0x342e46b895517a5 0x1e543b480b91ad5 0x1c926b5c7bf0ea6 0x224c5ca4daf957a))))) (q (q (q (q (w 0x30143924dbd831a 0x372644087249b8f 0x360c6e5c4751546 0xa745b780c89b07) (w 0x60c1058b8b05ae 0x360c194872515c6 0x1f3a064cdcb08ea 0x184c6aa870b15de)) (q (w 0x35dc3194aef8a9e 0x5042a78aef0fa2 0x23d419482e706fa 0x3265518dcb0192) (w 0xc2c1868aa102d9 0x11d43928dbd0192 0x7b446740c99b96 0x2a8647a863386fa))) (q (q (w 0x1c449f8be30df5 0xb5c14e8b6f035e 0x1c541058b8b0a72 0x2b8c6de81831172) (w 0x5740ad88810606 0x36f455041af8462 0x1c9411881af1b96 0x11d455180c902b6)) (q (w 0x6be44c832e8193 0x201a14ecd4f0e65 0x13ec55e45399a16 0x2bbe11883329133) (w 0x3245518d0b8e4a 0x209468140c988ea 0x1ba42b587b90f96 0x95c15080b10c26)))) (q (q (q (w 0x1c9410981410c76 0x15ae39d84750192 0x19be39a82130cdd 0x5042b5815b1ad6) (w 0x1d922b5c0c90b9e 0x16845c68791023e 0x39c2e682870dd6 0x50467d82570542)) (q (w 0x55c23a80c90b9e 0xa7a073c56b02ba 0x39c55e818d0b36 0x11d40648725045a) (w 0x261c3ab40e78652 0x3554399411f8f1a 0x35f439043298282 0x1afc20483df0e5e))) (q (q (w 0x20342d587331012 0x17343e244098282 0x15ae0a087cd0d7e 0x15ac39a84090e75) (w 0x56c6d944098b0a 0x3240a085cf0812 0x5740ab83288813 0x1c940738c050812)) (q (w 0x8a44f640e788ea 0xca6199832f045a 0xcca204c2130665 0x2fca2b5c0e70cde) (w 0x1da42a88ab70b9a 0x184c385856b0f2a 0x1c9419480c90b9e 0x1f6a337c0e708ea)))))) (q (q (q (q (q (w 0x21d22b5c66f0ad6 0x2e2c323466f861a 0x15ac0d7818d0662 0x11d42e7872501ce) (w 0x2a8444040e78192 0x6a465f456b8462 0x209638a88cf0c8f 0x20942b5830d1101)) (q (w 0x11d42e787250462 0xa9a064c0c901ce 0x6341078b6f1b5a 0x8c460248758462) (w 0x39c23a80c90e4a 0x1ba459f873a8193 0x2cb2073c2130c26 0x184c385873716ba))) (q (q (w 0x39c19682e70e76 0x11d60a1876081cf 0x2e3a4c3c5cf01cd 0x2fbc15082a504a6) (w 0xb9c41d872893db 0x20fc1098217065a 0xa242c2855116f6 0x1c2c37486390c22)) (q (w 0x67c111483b8c26 0x16b418a81d11b16 0x88e2a882e70bb6 0x88c0ad8ce30e65) (w 0x88e1738913062e 0x20fe15089cd0b3d 0x16842e6822304ae 0xccc19682e70bb6)))) (q (q (q (w 0x20ec2a88b7b0426 0x13e430986e90e16 0x1cdc39a80e7130e 0x16ac25a85d881cf) (w 0x39e073873a8447 0xcbc4a489430629 0x16ae0b48cce896b 0x20ee18682290659)) (q (w 0x334a4a1c15b0e65 0x1c2c09d873916ba 0x2ccc31c86130c62 0x1c9427d8a930282) (w 0x261e39b80c901ce 0x261c55e8d651809 0x36fa4c3c0e709f6 0x27363b0878d05ee))) (q (q (w 0x3cc33885cd0dd5 0x241a550c7610f1a 0x3cc16849078aa2 0x223a55bc2f71547) (w 0xd642cc80d509de 0x21546a845998b9a 0x1b8c4838c2d0c52 0x16645998c2d0c52)) (q (w 0x50455085cd0e52 0x261c2e7872504ce 0x166639b80c901ce 0x30142cd822d0a81) (w 0x1664483c18d053e 0x143a2ccc0e7130e 0x6240d68a4f08b6 0xcbc19981e513e2))))) (q (q (q (q (w 0x166406480e709f6 0x143e2cc80e71b62 0x166428785cf0969 0x12d40d78332896b) (w 0x1c920d7c0e70b32 0x143e0ad84b59702 0x16660d78305065e 0x1c941338943035d)) (q (w 0x39c2cc8db1035f 0x261e52a832e8b33 0x27c40c48d73053d 0x6bc2cc80e70666) (w 0x16661168c04835f 0x241c0d780e71132 0x39e39d80e7035e 0x6be2d184f5181d))) (q (q (w 0x1f2c3e78985047a 0x1c940b0826717d6 0x28a46c347cf8192 0x2ccc41180b10542) (w 0x160244cc9850de6 0x5a411a8be91ade 0x2c4c5f18d2f120f 0x168c44c4a2981ce)) (q (w 0x5740a08a290e72 0x143c3e780c90e4a 0x2612287c0e71322 0x2adc3c941af835e) (w 0x8f439a81af0ece 0x18e430888f51342 0x1d9c6a88792835f 0x12d40ad81ae8f9f)))) (q (q (q (w 0x39a25ac50f01ce 0x261a0d7c50f035e 0x12d40d780e71096 0x21cc3d541af8e76) (w 0x277c35180b112d6 0x22c437587611042 0x2cca25ac4fb0f82 0x143e02e8b93110e)) (q (w 0x2c4c41180b1149d 0xd6449f48738282 0x143c43948878706 0x99c2e88141096a) (w 0x250c06480e7035e 0x2a9a25ac72504ce 0x3cc3c689cd1602 0x99c3c6876105ee))) (q (q (w 0x141c2bd48738e4a 0x9ec203831508be 0x84c11e832d0b1e 0x1bcc68d82a1054a) (w 0x168c41180b1130a 0x1f3c28781411133 0x1f3a4b5c6390c22 0x3cc09d862910aa)) (q (w 0x36923e7c7670f26 0x21ca4e6c35907f2 0x39c0d780c912d6 0x99c4a184b50e4a) (w 0x221c3d944b58e4a 0x18a444189cb0922 0x1f245f980f515ca 0x354a443c7690ba2)))))))) (q (q (q (q (q (q (q (w 0x3cc09d862910aa 0x1da428788870f2a 0x1dbc13387d102b6 0x6bc0648141096a) (w 0x34844fa44b581ce 0x2f3444c87ce910f 0x21cc443846b0a1e 0x3240d784b5110e)) (q (w 0x12d4690898701ce 0xcf20d7c0e7035e 0x12d625c84bb16fa 0x6be39281af0e75) (w 0x2a9c07b85cd0f81 0x1e343b082f70376 0x1ca225cc72504ce 0x18e43178611122a))) (q (q (w 0x1c942e681411042 0x99c4a181af0b9e 0x231c391450f8e4a 0x36643948c2d026a) (w 0x208431c862f0c22 0x1c9425c846b179a 0x3240d785cf0b9a 0x39c287884b130e)) (q (w 0x2b8c16c8bdc835f 0x12e607381af1102 0x143e07381af0ad6 0x143c118883b1049) (w 0x12e607381af0972 0x13ec5828b1900e1 0x1c42148a648a1f 0x2e2c28788750012)))) (q (q (q (w 0x8c425c818d041e 0x32606480e7035e 0xef2073c9d91341 0x310c3a541af80a6) (w 0xb9c0d882ce8973 0x1f3e4ff834c8a1f 0x23ba439c80b02d9 0x974608487582de)) (q (w 0x22660c18b8a910f 0x1e8a48ac2611821 0x25ae3cf87a11b56 0x1d3c3a68dab0ea1) (w 0x1e2a4b5c96b057a 0xbbc50049878b9a 0x27663d087910e9e 0x14e6064896b0a71))) (q (q (w 0xaf46c5496b8b9e 0x129c3e1879b0e92 0x255c33e89d90b9a 0x14e40648d670c26) (w 0x1384416453992d6 0x271456487ea92d7 0x27664ab8c630d1a 0x27ba4fac5cf1a29)) (q (w 0x20345bd857107da 0xaec30986e90a2e 0x67c6dc49ef9b16 0xafc6c58c4d0aa2) (w 0x1afc4c342bf8f3e 0x87c560885c930f 0x12c425783ed0442 0x255c61d86ab0cfa))))) (q (q (q (q (w 0x27ba4c3c9870c26 0x261c39a8d8b063e 0x34540708289057e 0x1cdc064853913ea) (w 0x14e615e8720857f 0x1e7a4c3c14d13d1 0x2f543cb49e9829a 0xb407749ef8f36)) (q (w 0x25ae064896a805b 0x182215fc2bf0e75 0xfcc02d49f585d6 0x27fe0258a6280b7) (w 0x2762500c40f1979 0x2b042e082bb0a3a 0x1c643f785a312aa 0x246a514c6130cfa))) (q (q (w 0x8bc44c4a639522 0xcdc1d689309133 0x82a532c8cb07aa 0x1ef2550c22f0306) (w 0x1ef622887b91452 0x2a02580cc7b16b5 0x2a062e085db0a2a 0x1522596c5d119b5)) (q (w 0x6ec1ef8515121e 0x1b8c40485c109ea 0x184c2d189850dfa 0x1c943cf87850f46) (w 0x2cfe15e8cba921f 0x2cfc3a68a290ea1 0x11741ea80b101a2 0x269c48f80b10f7a)))) (q (q (q (w 0x1abc392849f080e 0xf7c4ab84a11042 0xd9c4ec47bd9012 0x145446b86fb0576) (w 0xf7c3de8ac114f2 0x19f415f890f1012 0x2cb43928cdb0c26 0x29e424f47bd8192)) (q (w 0x290c2e084070a2a 0x13d437e84a107be 0x1e7c30989571012 0x3192487c7a30b46) (w 0xdb42bc8c630a9e 0x25542e082bb0a2a 0x1bf41ef870b0b46 0xf5458049d98c26))) (q (q (w 0x2a040e88bad0cf6 0xaec412857f0b02 0xbbc35583230426 0x1c2c33e89d90f26) (w 0x1bf440483df12ae 0x6dc30449d98c26 0xd9c3c98c630a96 0x1bec15d85d70b46)) (q (w 0x29e428a88d70b82 0xf7c56089d90706 0x202433e86fd0dc6 0x243c309898512ae) (w 0xafc66d8b2d0f7a 0x269c48f47bd8192 0x336c2e687bc921f 0x269e47c83d48f7b)))))) (q (q (q (q (q (w 0x276600481051ae9 0x1e6c3e18a290f8d 0x28a606487250d7e 0xbfc20683890e35) (w 0x133c248826b0b82 0x5b43ac85a30cf2 0x1acc3cf87a30f36 0x1fbc36188790d82)) (q (w 0x2b745ac84e50d8a 0x2d1c5ac84e51092 0x1c02381091132 0x28a43de80f10192) (w 0x174c3de89d9057e 0xe26259875885ff 0x2a02206c10b1aa9 0x67c0e988310b46))) (q (q (w 0x2a9c191826d0426 0xf7c17786b90fd6 0x19f437e870b0712 0x184c08f89571012) (w 0x24039810709c2 0x29b40788289081a 0x1ef415f80c905fe 0x12402085fa823f)) (q (w 0x47c2e68cda857f 0x5560aa8720823f 0x1cec08fc96b023d 0xe26209840a85ff) (w 0x24da205c4dd0e5d 0x56c278440d8726 0x2c5c1eb44dd897a 0x24cc46a44e18726)))) (q (q (q (w 0x19e41f884e08cf3 0xd6c46a85cd000a 0x23ba1f8c40b01aa 0x19e60c584e180da) (w 0x1eb21f8c00307e2 0x137c39646b389be 0x1eba1f8c3f10d87 0x17441f847a389be)) (q (w 0x1ef626f874487e3 0x10944b5c4fb0a25 0xfc40c889dd06be 0x136439843f18816) (w 0x276626c87c2884b 0x24d21f8c3f10849 0x10c60028aff0862 0xa8a4eec00513f9))) (q (q (w 0x10922cecb050b3a 0x45c1ea49fd8b9a 0x28a646a846108b6 0x25ba540c4d90e91) (w 0x1fbc2e0496f8c76 0x1c4628b85e10e22 0x137c3d84b01941e 0x2cfe0b78b8a965b)) (q (w 0x11a445685a30de1 0x168c58046f191aa 0x136626c87c69603 0x10400480910541) (w 0xf5422b849f0123 0x24cc1c983d91452 0x118408b83f111aa 0x2354233892311aa))))) (q (q (q (q (w 0x115c0488a8a968f 0x2d1c20540919452 0x213417b875a968f 0xf141c1849f0f0e) (w 0x1bc436988c3080e 0x12842ed85a309ea 0x168c58085510e22 0x1acc3d18b2d115a)) (q (w 0xfc42f0840b168e 0x102a1e2c5d113fa 0x10941e288d508d2 0x24dc5768bfa878b) (w 0x226c46a83f9113e 0x13c450d89228d67 0x226c46a83f9113e 0xf62359c3c50d66))) (q (q (w 0x1bec25d893f0122 0xfc423484670e02 0x1acc1e288d507f2 0x95c47a816c8123) (w 0x241c52646f18b9e 0x56c15086f10ba6 0x28a41db84f10aba 0xfe42338931075a)) (q (w 0xf1446a893308d2 0x57a378c6b30122 0x2bc4bb8711825a 0x98412b8009061e) (w 0x235427883f10b9e 0x1e8e49c8b30861f 0x8f418784d90b46 0x2a0439582bd0bc2)))) (q (q (q (w 0xeec51486f10542 0x24c42ae83b7075a 0x118423389331152 0x23541fc846908d6) (w 0x2444ec86b3078a 0x2bda187c8650123 0x215c09b44d981a6 0x1d6c3c38b3d118e)) (q (w 0x1bc659984df0d67 0x209410082050099 0x2e2422c891f054a 0x5043784397872e) (w 0x137c3c346f18122 0x2cb415e886705de 0x15ac378876c89bf 0x246c05884df0e56))) (q (q (w 0xf141cb849b0216 0x13640048933115a 0x11ac3de814107e2 0x2444a085cd11aa) (w 0x15741dd85d1061e 0x13c423389331262 0x250446a83c508d2 0x24ca1cbc091061e)) (q (w 0x25041cb849b8976 0x246187809111aa 0x2441fd8933061d 0x127a048c8d5078a) (w 0x10bc187c39912ee 0x13ec422806f000e 0x244a789da872f 0x6344e643c589f6))))))) (q (q (q (q (q (q (w 0x119c1e28811160a 0xd641ed804508d2 0x2441f888d510c2 0x1e1a048c6c30816) (w 0x45a1e2c75b156e 0x11c24f43f1883a 0x2e7c36143fb91de 0x24620588d50122)) (q (w 0x13662f0867f0bb5 0x209226fc3931265 0x1cac33a876b0462 0x13d408389f30eaa) (w 0x244004873f0efa 0x19d62d180f10ba2 0x1ba33fc9030e99 0x15ae479815b0ad6))) (q (q (w 0x19d4123867f0f46 0x174446a85e10b46 0x19d6078805d0282 0x15ac05b8885183d) (w 0x235433a87830ea6 0x1740a085d10122 0x6dc38d467581e2 0x1fbc16982230b8e)) (q (w 0x18ac17b885510f2 0x4dc11f87670c52 0xad405b8903020e 0x1d443c087dd0012) (w 0x2442f086750faa 0x4de078805d0282 0x15ac2d180b70fe5 0x1dc43c987950e82)))) (q (q (q (w 0x24446a85e1026e 0x3c402e81410ba2 0x2664278830f093e 0x115c36183d911aa) (w 0x1c042a7855d073e 0x137c43083d51262 0x119c23584690d86 0xac439f413791aa)) (q (w 0x1cac17789f309b2 0x157c0f681e9065a 0x7aa111c0910a9e 0x48402b815f03ce) (w 0x137c24f8933077a 0xc3c46a846b09e2 0x5042d1822300af 0x1b0c09b846b09e2))) (q (q (w 0x2eb43b7412191aa 0x59c0f48649032e 0x127c2af833f01e2 0x137c02b899707aa) (w 0x24409087830fae 0x1b0c09b8a930ba2 0x15e46a846909f6 0x1c1402e80f11115)) (q (w 0x2dc2e383d9093e 0x1e043ee84df056a 0x17843ec875117a6 0x11ac23486c30122) (w 0xcfc369409191aa 0x137c27a85a307aa 0x15c3c787950f22 0x1b0c54980910ba2))))) (q (q (q (q (w 0x50409b846909f6 0x29f202bc8d509e2 0x102c36180570932 0x118408b88d480af) (w 0x1b0c02b840b11aa 0x22e045849e80af 0x15e2e680570849 0x1092048c0b112e5)) (q (w 0x102c46a849b00ae 0x53c3914057884a 0x4de68f82d28243 0x142c0a7c1a51735) (w 0x2b420f5cc310a56 0xe741ee42238392 0x4860908720861f 0x1dca1cfc0570c25))) (q (q (w 0x79c11d440b91e6 0x12662f58322884b 0x1f6a24dcbad0afd 0x15c06485e50bce) (w 0x137e0a2872289b3 0x12e22b5c0571041 0x15c35544b99ad2 0x184e02b89c88bc3)) (q (w 0x1d0a324c1450ebd 0x2f3233ac7590286 0x214a33fc4670986 0xe2c02b80f705ee) (w 0x1b0e02b89568d57 0x1f9a369c22b0e49 0x1bc602b8c55016e 0x131e19b8339098d)))) (q (q (q (w 0x21c20aac1550e65 0x1cca38dc05702f2 0x84c198473f8bd2 0xacc0ba82968ea3) (w 0x244c42c84d68ecf 0x1db60ad8cae8ed7 0x1c923b7c0b70ea9 0x15443e6478196ae)) (q (w 0x1ea41f487c48f27 0x2e9c33788728f47 0x25923eac1570f7b 0x5143b047d98716) (w 0x1caa3eec9870f3a 0x874190415582aa 0xb5642b82d48fcf 0xc9a3f9c1bb1605))) (q (q (w 0x15c3f54821956a 0x1dbe3b7873c8fd7 0x19d2429c2fd0ed1 0x50c3a241218242) (w 0x17ac39541438eb6 0x21664fd875a8ceb 0x123602b848d0716 0x35fa432c5e70e6d)) (q (w 0x61467e487182ce 0xd7c0c7851290e7 0x222e05b8720910b 0x226e3e981790efd) (w 0x1c6244fc5e919fd 0x2f4303471980ae 0x22b626f872a9153 0x2562461c14d0fa1)))))) (q (q (q (q (q (w 0x2d6c3d948c780ae 0x1bfe02b86fe91ab 0x4e2479cb87054d 0x15c09e413980ae) (w 0x113e02b844e827b 0x4ea272c05709c9 0x15c09f413b80ae 0x124602b8490827f)) (q (w 0x139a247c057091d 0x15c27144e780ae 0x114e02b845289c7 0x114222ac05708a9) (w 0x15c249445180ae 0xf2e02b83ca8927 0xf3a1e6c0570799 0x15c32743cf80ae))) (q (q (w 0x208e02b88228c9f 0x225a45ac0571169 0x15c4ae489780ae 0x241e02b89549207) (w 0x264a49cc05712e1 0x15c4ca494180ae 0x1ffe02b87fe92ab 0x261231cc0570c71)) (q (w 0x15c2f1495780ae 0x256602b898e8bc7 0x271a4aec05713bd 0x15c503497180ae) (w 0x261e02b8a2e930b 0x20221a7c057069d 0x15c486480980ae 0x1b1e02b86c6921b)))) (q (q (q (w 0xc4a40bc057102d 0x15c521431380ae 0x183e02b860e931f 0x294a406c0571019) (w 0x15c5aa499380ae 0x1c5e02b8716932b 0x1c324ccc0571859 0x15c35c470d80ae)) (q (w 0x17c602b85f08d73 0x31324e3c0571875 0x15c2a149c980ae 0x1a6e02b869a8a87) (w 0x3322401c0571005 0x15c65149cd80ae 0x276e02b8cc293b3 0x341a4efc0571619))) (q (q (w 0x15c0a949f380ae 0x27f602b8d2c82a7 0x348a503c057154d 0x15c69c4a1b80ae) (w 0x28be02b8aa49453 0x34f2521c0571a09 0x15c1334a5380ae 0x29f602b8d8a84cf)) (q (w 0x2e32403c057100d 0x15c2ad4a8180ae 0x2a9602b8b508ab7 0x3472553c0571b31) (w 0x15c46b4aed80ae 0x2bde02b8d6091af 0x542580c0571761 0x15c064415180ae))))) (q (q (q (q (w 0x47e02b811e8193 0x36224f7c05713dd 0x15c2b44b0380ae 0x21b602b886c8ad3) (w 0xbfa586c0571a2d 0x211c63f405780ae 0x2cb600f8c0a85ff 0x272a59ecd2b0ad5)) (q (w 0xeb44f14b478c26 0x267e1fc857f133e 0x114a4f1c1791169 0x18c45804b518d5e) (w 0x297a580c4510d62 0x2d5623483f9081a 0x98a5abc6310279 0xcb413d816d0606))) (q (q (w 0x13bc0f6857e96b7 0x8cc199832d1703 0x2e1c504883e970f 0x2e262e685cb0a6e) (w 0x5042e785cd154d 0x114435886311432 0x11f427c8b890e8e 0x1c925c6c4690e5e)) (q (w 0x27dc2784b8f8462 0x325c4af888093ef 0x7b418a495f8462 0x2d6c196857f04b6) (w 0xf6c599425b8b9e 0xcfc4158b5b80ba 0x18b4356886308a6 0x84c3948aa50c56)))) (q (q (q (w 0x1d1c4af872504b6 0x27dc0a084ef02b6 0x101c2cf85cb0a6e 0x13e45c48b8d0e5e) (w 0x173c2e6847d08d2 0xa45ff425b98fe 0x96e12d86748c5b 0x201638a88050e55)) (q (w 0x20141fe88b7126d 0x96c2e485b30bd6 0x20161198a3484b7 0x96e39c847304b5) (w 0x22de3b182f70f1d 0x101c3a38bcd1601 0xcbc42d827b0b3e 0x8c426187250e5e))) (q (q (w 0x13e42e48b890666 0x275c4b68a7514be 0x11a439c86750b9e 0x13ac23e84ed08f2) (w 0x193c415425b84b6 0x114c5ab86b089d7 0x2ff45da89a08b3f 0x1ac661088b48c9f)) (q (w 0x1d8c3c781bb0719 0x840cb438d8e9a 0x11cc2778a4690b7 0x13aa4afc5770b96) (w 0x50439487471666 0x11a423c892309e2 0x257c109847d0ba2 0x13ae5aa825b0b0a)))))))))) (q (q (q (q (q (q (w 0x1acc1c683450b3d 0xcb4599874705ce 0xff4278814102b6 0x11a45aa872f1246) (w 0x7ac275853508e6 0x161427d847d0ba2 0x1e3a1c6c72504b6 0x13ae45b88bb0ce6)) (q (w 0x1b8c16785d51705 0x6ec415864b10aa 0x1e2444a87408bab 0x19cc27a85d48ce7) (w 0x1d1405c86b28bab 0x2ccc27585d50f4e 0xcbc109814102b6 0x2684327823d065a))) (q (q (w 0x11f46b185d11b3e 0x1c9412d858509f6 0xe5c1ec44eb871a 0x14ac28584b50322) (w 0x13ac1fc8b55081a 0x13ec1c6847308d2 0x2d521c6c25b0b0a 0x23c04543979916)) (q (w 0xa842b080d9075a 0x13bc276827b0afe 0x1c4c0b68715187a 0x17441968b870666) (w 0x11a4118847d1ac6 0x126c27783328117 0xff4402408f8462 0x22c0478197187a)))) (q (q (q (w 0x16146b185d108e6 0x22e1c6823104b6 0x23e295883d126d 0x22e1c682310116) (w 0x30f21c6c1c30ba5 0x84106838d19ea 0x23e5cd808f032e 0x82c1c68cf5039d)) (q (w 0x23e5cd808f1716 0xe363148883091d 0x126e1058c990419 0x22c12d8585011d) (w 0x1ea42078858811f 0x2cd43da44eb8f4e 0x272c3ae44ed8f86 0x4ea246c48d081e))) (q (q (w 0x22c2e945d58c62 0x30c2339c25b0b0a 0x22045f346b389f6 0x300406c816d0602) (w 0x358c52682a1053e 0x12b424647899626 0x1ab42ad87b50eba 0x4f4314862b1106)) (q (w 0x1d1c4478b330d62 0x13bc597825b0e4a 0x84c045815b0282 0x1e246b186b3065a) (w 0x16140ae867308d2 0x44c5f2448d84b6 0x22c0ad848d0006 0x1ee2089c6731626))))) (q (q (q (q (w 0x2342246c77713c6 0x22d431586ad1536 0x1cc2246c48d027a 0xf6c19f886d19e2) (w 0x123402e872f1666 0x5b413f8c7f09de 0x50419682130226 0x1e243a3808b02b6)) (q (w 0x2c4c392846902ba 0x96c2c28d630ce6 0x96c2c28d6315c6 0x8c4047408b8ce6) (w 0x19cc23487890116 0x22e0ae825b0b0a 0x2db2047c39310c1 0x371a089c52b029e))) (q (q (w 0x53e1928c530426 0x77c59684fb1691 0x12360c68afb180a 0x6ba358c2551821) (w 0x3cc09d41af8aba 0xc00380d88d67 0x10cc04086888eef 0x20f60cd81f8900b)) (q (w 0x10e621c80750d11 0xdc00b819b15f1 0x4ec0fe81fb00f2 0x9cc3188653027a) (w 0x21b6213897290b3 0x7a64e081e912cd 0xc9241ec83d18d5 0x2166342832710b2)))) (q (q (q (w 0x2cc07180750271 0x2ce3f0812680eb 0x225609f86310c71 0xe7c342870b1445) (w 0x22d62f582ef0c72 0x2f2a45bc87912ad 0x1af425b48d1800e 0x1af60dd8958896f)) (q (w 0xfa43fb86990799 0x18ac3338c4e8d33 0x270654d879a92bf 0x1e924ebccef11c9) (w 0x16c02649e3823e 0x62c525405b87b2 0x144a4fbc2a50542 0xfe40f44a23831a))) (q (q (w 0x2a9620788c6948f 0x25ea57cc6b51325 0x1abc4bc497b848e 0x2cb620784929603) (w 0x124a5abc22f0e49 0x1b6427f46b58d6a 0x2e261ca804c970f 0x73c001806b1789)) (q (w 0x91c3c84b8d8396 0x132e2658724973f 0x11425d8c2110e49 0x1a8c26b486b90d6) (w 0x7740eb82d2976b 0x102e55a840a83bb 0x1c925e2c8450e49 0x1ad44144bcb96e6)))))) (q (q (q (q (q (w 0xe7c50a46b58202 0x1e3c4f98770942b 0x103c2474bd39056 0x2f5602e8822891f) (w 0x1d825eecc2b0e51 0x19d43ce878d0e1e 0x1d2c45886f097c7 0x1bc633a879d0ef6)) (q (w 0x2f96191839f0cf9 0x29840148003061d 0x2fa64348c4e861f 0xdce4d583730a11) (w 0x1e5a5f9c60d0bc5 0x2e42284bfb9a8a 0x2ffe357845497fb 0xf2a605c21d1429))) (q (q (w 0x2c2c4ab4c0f8716 0x124c1c78d289617 0xd0444184ab0952 0x1b9c4ab895b068e) (w 0x60c5db43418716 0x103c1a0438f9172 0x1b9e0ad8ad88683 0x115256cc067027d)) (q (w 0x2ede249813f078e 0x178a4c9c0f51325 0x130c6e0493d927a 0x129c2724c219722) (w 0x30c62978580985b 0x263261dc6e50bc5 0x26362a885e7073e 0x216e106885b0415)))) (q (q (q (w 0x180a04ac09504c9 0xfa43fb4c3d84de 0x31360c78cee9887 0x1432497c169125d) (w 0x1436107858107a2 0x27aa4ebc9d70421 0x56461049eb8342 0x315634f856a9843)) (q (w 0x24f2632ca9507b5 0x22944f7493d8716 0x27be1c58492914b 0x1de43ba8c6b881e) (w 0x322e45b85de98f7 0x178a64cc3ab07a9 0x308c0ff4ca390c6 0xe461d083909977))) (q (q (w 0x1c921d0c9a50f3d 0x6dc46e4cbd99de 0x4ec16980330022 0x21542b5862f12ba) (w 0x1bf44a94cc392ae 0xf8c3484cc98cfa 0x2d442b543e387ce 0x322a667c34516a3)) (q (w 0x168c38b4c8b85de 0xf6c1ba8a7499a7 0x150c169437587b2 0x18a442a888310f2) (w 0x173c3c882f71052 0x1c3e0a2870e99df 0x8ea678c23b1715 0xa0c5e04cf583ca))))) (q (q (q (q (w 0x33fe33a895699fb 0x1532324c6490f35 0x349c2294c3b9876 0xac43c24d0392f2) (w 0x26d43ab4d058f2a 0x328c0fe4d078ebe 0x4043c84ca382de 0x267431c4d158f8a)) (q (w 0x346e42d87249a2f 0x7e268ec24712b1 0xad439d4d1f843a 0x8bc5704d218e42) (w 0x3cc42b813e9a47 0x21a451e4857956e 0xdec2024ab7983e 0x176c21b85ae9a53))) (q (q (w 0xe7c38582ef1916 0xbac655813a8b5f 0x18c406082a9055a 0x18e44118a150fd6) (w 0x1802695c3170cea 0x4d464882d105d2 0x250463e8ce89a5b 0x184446d8d2d12ba)) (q (w 0x33a618b86750c72 0xab4696c06100ca 0xc941938d2b05d6 0xc5c33a839f0cfa) (w 0xa4c16383229a57 0xc5c33a8199033e 0x34be03383ce858f 0xcb269cc89f1045)))) (q (q (w 0x25ac6804d3d85b2 0x27c407580d908b6 0x97c0b68bef1626 0x7c14d825304ba) (w 0x5046048d389a03 0x358c02e80b11892 0x97c12e801f1a02 0x2ac40d68b8a9a03)) (w 0x34e614d825304be 0x19d402e80b11045 0x1cca680cd01105a 0xd4599f2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(22,6198826668829495689350),(33,71333560143779537324466315),(43,9150620989088540393569),(45,4888573282713417055802934101655691),(58,10552798648846000529427),(69,9187564039925564448897),(71,8523382168583667310797),(72,1040449725517127703),(73,1040449725315375251),(74,1089987120515678387),(80,64383048328715367900954771),(86,604178819176496170611382616210),(89,7711459685072970612876),(99,25993897478173524536410118),(100,136352395354240),(109,117659959230615),(110,13577312604388663763017),(115,1035928531555983534),(118,9002857884217955852441),(129,27202970889757340920266758),(137,1121528813870080169),(138,119859250954395),(139,123709286916303),(143,74961887142613322904313953),(144,105563586494497),(155,777492238729148972721857060906),(156,157232310468630),(157,157232310468622),(158,157232310435854),(159,157231907782670),(161,927827295346475041),(167,792351447360810974627047637024),(168,72543149938081232161874012),(169,53330676482077),(170,123158188458017),(178,222104838832168),(185,31131758528153741401669642),(215,72845898136035275971076235),(224,17531121683048928624328710),(238,1414190210337841178),(244,1121528813870252205),(245,9187564043226314096814),(273,69520134529876093897367686),(274,4132304886632685076520),(295,34456378341592113434738703),(301,1121528813466951794),(307,869295341987176495),(316,127243722429311588778786836),(334,15033663521),(351,8486466158036507517062),(352,36269877760486248263516184),(353,36270136028414079079350296),(355,6491138615640113003696900110884896),(362,1292565532004139034),(383,1121529364297343156),(391,5050916748836174194180938469269646),(392,105565801365660),(393,576523981134807078),(404,106114617442461),(410,220457719136328),(416,576523980329640015),(423,103375185313601849316196424),(424,30830781564451929039388678),(427,1085494518957662409),(433,8486470663288824971407),(441,8560329705974331482318),(442,121509995208846),(444,131945757810735),(446,9150670557827942449320),(448,316932297315451575566866841614),(450,225331384349031170059056332806),(452,34759827421229969580310534),(454,1292583676697788442),(455,62266800977621354961772678),(456,12175256457150223441930),(459,9187564039927309656240),(461,130305953980587),(463,3383424),(464,886434588447054839993682411584),(476,121507578749066),(482,11585483122077887742002),(484,1504252308690165830),(485,1504246261309063182),(486,1504246261309030414),(487,1504245711217672206),(497,1837530776011939919),(504,8302021239699354034383),(509,4462672394016633341968360865579150),(510,132506252378321),(512,131956429430990),(513,824256600223375531),(516,12953321521),(517,1116998272919207993),(518,1121520016971915467),(525,1378133375638200343),(530,1080969475564830861),(536,8929206034605582499975),(540,28110329535413350150782982),(543,121510196502728),(551,188022327492678),(552,188022327492630),(553,188022327394326),(554,1540278906820018198),(567,14430077081),(570,1008892084880678937),(573,15101165721),(575,16711778457),(576,136354475983053),(582,73148535446330701119873197),(583,12765664863547799822362),(584,1558296054712582170),(585,1558295504352788506),(588,1441187618913452064),(589,8597218666330316988586),(602,1085494518890602715),(603,123313975794438577060413468),(604,15033630753),(607,66196547657538609962229900),(608,121510733349021),(609,123709890822301),(611,123160135155913),(612,123160135155868),(613,792727003308638254),(615,38689205310399632243949594),(616,12987052816778052313120),(617,38689205310393581574504470),(618,4243165518152533065754),(619,1558296054712623130),(620,136355549552823),(621,10551929466763308433433),(622,1013430326641827997),(623,10469515297),(624,7637789812264853913735),(625,1585337444088905808),(626,1585337444088905760),(627,12987084341976316379168),(628,4908912639373555927299068930474130),(629,104580127140965141401460814),(630,827013467521006100751174983694),(639,1612351895497400390),(641,1612416766616059942),(646,596757225156504630374375481510),(647,1414234198319259698),(655,13208413748962376736809),(659,36271648864101102483046444),(660,297139463225581012236298698758),(666,1121528813467541680),(668,83571004416057),(672,9150666051479267508390),(673,940939006663066538414115741722),(685,103371644061172647355605014),(692,38690090848694059871436832),(693,3506304),(697,1089998115900416169),(701,132506721984685),(716,1040437629077020841),(718,601708682491827883464031781014),(719,391851652635869198),(725,1089973376687399081),(727,921066079282282640084342104116),(735,7708226811946639649682388093968432),(746,238046415110158),(752,35738087718944),(753,3473536),(760,544971292731113504),(764,213856219643910),(765,8486466158039661658246),(766,216055242899462),(767,218254266155014),(768,213308745809960),(769,34456525915544702910005266),(770,222652312666118),(771,224851335921670),(772,224853617901608),(773,1508763056686546982),(774,3481969),(775,576514084792041504),(776,3547451),(777,2842752),(781,136343804387383),(783,3514649),(784,3547417),(785,19646963250823611354791942),(786,66498447197157976790245524),(787,3383583),(790,13356163207),(791,3514655),(792,3547423),(793,9150670554526656102568),(794,220455571390504),(795,33853797224878442478633000),(796,3539072),(797,106114953126063),(798,3186983),(801,3350823),(802,17531343052985563827470346),(803,8597020504648110669993),(804,981890282352754721),(807,599235825281127407009559593128),(809,3547439),(811,869297544232272040),(812,3186995),(815,3350835),(816,3187043),(817,3383607),(819,3449143),(821,3547447),(822,136905507012789),(823,869290946961080477),(824,4169378524262824124442),(825,9187564039925564653697),(826,1572993),(828,7637789816663504404615),(829,136355079839911),(831,1013431426622881825),(832,3088705),(833,2892097),(834,3547457),(835,3187015),(836,3099395317538511470598),(837,3285329),(838,222657614946376),(839,1441187618846343216),(840,224306009833544),(841,1288077325875019802),(844,38689795628721391211380750),(845,576493741612089391),(846,3481935),(847,3514703),(848,64685206127272410331078795),(849,3514715),(852,3383639),(853,3394610780563317276701),(854,3449175),(855,3514711),(856,118209782390931),(857,1288061931168702478),(858,3357676757270472687630),(860,576493741612089370),(861,409870998947733518),(862,576493191252271130),(863,6510305312),(865,70375254491168),(867,53330676416541),(868,70374583222327),(870,53332421509152),(871,222109000056931),(873,132503030833198),(874,57128607958316401283940490),(875,3449191),(876,3481959),(878,132506990485703),(880,3383659),(881,3416427),(882,3481963),(883,123708011618461),(885,123159933321309),(886,103915594293390),(888,4543799551110257259754182165364768),(889,3416435),(890,3449203),(891,297140974715045566830726447156),(893,9150670554527931392200),(895,38690090862204860565487648),(896,9150670554527931400392),(899,1418704259151396924),(900,103915929870504),(902,66528171753532),(903,11806492703664504242205),(904,544751652661609759083395711116),(905,1089975026156232870),(906,132506721845420),(907,70376529690716),(908,3440768),(909,4722830383870988599310),(910,4722884453457749270607),(911,53330676514872),(927,1835137),(931,117659959230487),(936,106115489857585),(947,11437526317883373985814),(949,4169378541857157906458),(950,1121520016233603229),(951,819740904289173527),(955,117657945956491),(960,968374537145081902),(964,616567288468500581928517689496),(969,131956428611680),(977,8855419053355559501905),(990,869290946088640665),(999,25994783138088232987738118),(1002,106114617417881),(1004,1630365194092503119),(1006,123158188490785),(1007,131954280636463),(1008,1810641),(1009,113813011112078),(1010,2629919),(1011,96718788444595699669467183),(1012,2941231),(1013,576496490458251296),(1014,1288079525166710806),(1015,3449209),(1016,1008908577555570715),(1017,1630427864644411439),(1018,3383599),(1019,1585337444088807456),(1020,1693419988130340967),(1021,1035947773545725979),(1022,53330273779741),(1023,70376865300536),(1024,3088695),(1025,7583957040),(1026,28110587807869520008265734),(1027,1117025764601888824),(1028,70375254392864),(1029,106114617516192),(1030,66528239034471),(1031,1117024664621293736),(1032,9150666051479267770566),(1033,1040449725315334286),(1034,116562125701262),(1035,7584153680),(1036,7637843844463923937414),(1037,11142297321521979711530),(1038,1121529363692970134),(1039,11806425149669892284448),(1040,792356585258758943291015036960),(1041,70370891841550),(1042,74962293182680717524852908),(1043,12282380311),(1044,1288079525166710798),(1045,1360119526280519694),(1046,15033958433),(1047,8043712770668483002454),(1048,34456378341592113233592338),(1049,11437526296992653131814),(1050,34456525915544701768908806),(1051,936862535705477259),(1052,132504104632480),(1053,106114617548957),(1054,6125540257300004097690147737665578),(1055,9003105606939157389490),(1056,72846340956976084891861126),(1057,1288082823433101326),(1058,1044962122311065775),(1059,16443654324),(1060,3514721),(1061,132504104542368),(1062,120407060603014),(1063,102814874558598),(1064,1013423729370775712),(1065,1116978477548445757),(1066,3416379),(1067,265739867751890958),(1068,130870942632526845019684878),(1069,8486322025807343861928),(1070,3099395317540793450536),(1071,1013431426891784399),(1072,1040449725382910154),(1073,3481903),(1074,1966209),(1075,4464630015533013991456),(1076,2629943),(1077,157785757728790),(1078,8523382168583599734931),(1079,2547999),(1080,132506654736553),(1081,1121523314097250473),(1082,837765747488931879),(1083,1040432131183337622),(1084,3416445),(1085,9150593972441799458873),(1086,213310893555784),(1087,842267148361449518),(1088,132504104698031),(1089,3416411),(1090,1040455773166362759),(1091,118210050842771),(1092,16644833409),(1093,10200997911),(1094,1085473624679514269),(1095,936862535235518598),(1096,68009899709672679297040544),(1097,103916131229862),(1098,70370489188366),(1099,35737349390365),(1100,1085468127255666827),(1101,8855473083357954695207),(1102,1040432130981970062),(1103,16107962497),(1104,8929260079443331440723),(1105,8523377664984039940300),(1106,856727655241278098514821775386),(1107,864793938631483456),(1108,1842002485707882502),(1109,13208413754460270542886),(1110,12886179873),(1111,66196252509633430609363084),(1112,1008926173768187931),(1113,932347939015483531),(1114,4464621023177971605563),(1115,3121280),(1116,869295345141883022),(1117,1035930179346415643),(1118,16174882992),(1119,1080987069764386958),(1120,131956429463761),(1121,1117015860943790113),(1122,1040445877024571527),(1123,576511335945879578),(1124,981898531508961418),(1125,981899081869263046),(1126,74962293214230106118422696),(1127,9150670554525783654568),(1128,96768768565387),(1129,3039543),(1130,1117025762320228430),(1131,70376865202232),(1132,113812742193233),(1133,17833685210871661313736710),(1134,1918659564040838266886),(1135,1918673076490464280582),(1136,13872528070710057934904),(1137,1360119526213337102),(1138,932341339932188806),(1139,113811198722191),(1140,936862532081139847),(1141,1666398390298755122),(1142,571996609764141094017264181270),(1143,837765749099577482),(1144,103916399558813),(1145,7932924208295196278922),(1146,1085473625552003228),(1147,1116994973847191595),(1148,132505379938511),(1149,11585073225236054728730),(1150,13872496542762679066649),(1151,13208332681418425950255),(1152,1035925232752582790),(1153,2066283061724913516558),(1154,96218677321870),(1155,8121114680),(1156,1103514961828012178),(1157,1630366293939535914),(1158,35738087735338),(1159,599232500034115663481835536518),(1160,131953072807985),(1161,208914793332796),(1162,133605092679827),(1163,1040432130646196270),(1164,1013428127551553686),(1165,8486470663288824971398),(1166,202317723467824),(1167,599232499111764944048062873734),(1168,1040449725315760270),(1169,123709890977992),(1170,864776894657568827),(1171,118211594215559),(1172,74961702814824861019668632),(1173,936862535503896711),(1174,1085485721589465289),(1175,131954281717937),(1176,9150670557827942711496),(1177,15101255884),(1178,968389382498336903),(1179,16711950540),(1180,1288061931168702486),(1181,1035933475129811008),(1182,576520132038877226),(1183,1085491219147604166),(1184,576491542320398358),(1185,106113677893728),(1186,136353804820632),(1187,13208990287230585815078),(1188,12953428128),(1189,123709823721632),(1190,13826056343),(1191,118209782145162),(1192,1288077324331466777),(1193,931027632500442595833430671385),(1194,4722911466257004249113),(1195,3408000),(1196,576493191252230170),(1197,576511335945879631),(1198,70370891874326),(1199,1292580925569687590),(1200,1441187618644819997),(1201,15906611372),(1202,199019188731978),(1203,1121528813870252208),(1204,106115489833113),(1205,133056410730662),(1206,132506722214096),(1207,7121253956603356496011),(1208,4722852921662146830365),(1209,1040449725517127830),(1210,936862535235518631),(1211,114363102093451),(1212,1540294300586926150),(1213,34759827313132582266470426),(1214,391851654179455002),(1215,1085494518957400233),(1216,75264524651099022461124785),(1217,1396163716999209010),(1218,1504253408134668358),(1219,3984933613069542883357),(1220,132506722107596),(1221,106115422724249),(1222,7785553980),(1223,576524531696156754),(1224,132504104689824),(1225,1288079524898250777),(1226,100952906816085069752877070),(1227,114363102478471),(1228,10552519480646496944142),(1229,123708011675801),(1230,1950088878576943126),(1231,596756620472197869228625821872),(1232,1035928531555958952),(1233,15090724729618744590346),(1234,13208413754460270772294),(1235,1085484072322023622),(1236,1044962122311065769),(1237,8560329705974331457736),(1238,1040455772629491847),(1239,936862535235461255),(1240,1103513863054598318),(1241,131957033582759),(1242,1558296054712582203),(1243,12953452605),(1244,891425031574052344718489616454),(1245,1085473625149415592),(1246,123709354016928),(1247,98416425255046),(1248,103371201222221288014610454),(1249,12282380423),(1250,224854490456104),(1251,66526963695648),(1252,3473521),(1253,190221619159069),(1254,508942495980576800),(1255,4206317070394803175430),(1256,111834788989416825252872242),(1257,72846488431799445993488416),(1258,25390246441298028774383656),(1259,932341341542989970),(1260,4722632225487585665066),(1261,576523981134839850),(1262,1089990971020664967),(1263,576487143736950822),(1264,106114684551229),(1265,614087779804550414239657631808),(1266,114852675747837181495312435),(1267,12281339927),(1268,1035933474257379361),(1269,33853797224871843798065196),(1270,869297544702058646),(1271,1558295504352829466),(1272,1080970025119318176),(1273,4722830383871055749134),(1274,15089729419809256800296),(1275,842273747377504394),(1276,75264524642109967228846280),(1277,190221619183645),(1278,4722803382066446860314),(1279,114363102224523),(1280,13651108585133172252722),(1281,1711438234930520156),(1282,1085494518957547718),(1283,576493741612023834),(1284,1094475326778867880),(1285,199018182058061),(1286,614086269606646240061766762648),(1287,1711434386572714076),(1288,30829305680793252013359110),(1289,127008761258150),(1290,576496490189815840),(1291,118207768879242),(1292,1085491220020101280),(1293,409863304178425888),(1294,11806461204855794393129),(1295,1612351895497400358),(1296,132506990280785),(1297,1040455772025577647),(1298,1085491220020125856),(1299,132506654998729),(1300,4464621008333423632416),(1301,106114751733806),(1302,13651113095329265180691),(1303,2066283061724913541134),(1304,8560329705972183711912),(1305,1540294300318351379),(1306,9187564032779745624237),(1307,16711868620),(1308,1121523315976560841),(1309,1044962122311319758),(1310,11806492703664504242208),(1311,1441187618846277664),(1312,162179173138438),(1313,508942496047685664),(1314,842273746773524627),(1315,9187564043226247192749),(1316,10403111055),(1317,842273747645841542),(1318,842273747646120104),(1319,1040434330542112918),(1320,16175128777),(1321,4722884429816101527578),(1322,106115557032093),(1323,1657395039200673840),(1324,106115422879917),(1325,8966153550553756868782),(1326,1044962122311327951),(1327,1035945575999725770),(1328,9187564044322335940742),(1329,599232500292500697545736077446),(1330,74962293182698311858643142),(1331,1842034374364004401),(1332,1288077325875019790),(1333,6368958884011645846577117779017768),(1334,120409073868934),(1335,13356379571894910009359),(1336,819750800968704143),(1337,911199133549191299052908453996),(1338,14832722120),(1339,127006881923177),(1340,132506722107595),(1341,1121528813870309583),(1342,576527280341049400),(1343,1121528812595175628),(1344,70376529731676),(1345,14630215707),(1346,75264561576132708438302900),(1347,17531416866987303042629638),(1348,2877899250978160459782),(1349,544759813907237043329574289551),(1350,1040455772629557383),(1351,1044962121035997319),(1352,133055538421906),(1353,9150666051479267893455),(1354,100067437764751),(1355,136905574113449),(1356,66498447071048940483936394),(1357,1540294300586926102),(1358,12322934001327489499150),(1359,111225898316026437949849648),(1360,1085468127255675049),(1361,1414163272303001629),(1362,4722884447410435317786),(1363,1288149352677900310),(1364,8892375600151817486536),(1365,1121528813870399686),(1366,136904298864847),(1367,131957033582760),(1368,136905439903924),(1369,131953543487662),(1370,1116992773347090489),(1371,316947409072713743713222000662),(1372,968387732626915470),(1373,968387729405624455),(1374,74962256293718160435437736),(1375,224854087524358),(1376,1441218405574549536),(1377,1747432393037717551),(1378,222657211752454),(1379,96718788228419618550841369),(1380,1819489987075645487),(1381,819740898450972726),(1382,1085463729074946190),(1383,932356186829086859),(1384,8486322025257252274310),(1385,896312544523829383),(1386,1044962122311000233),(1387,74961702841849758124081304),(1388,1288072927291588630),(1389,8117409665079062012051),(1390,28723388481),(1391,1049465169229701254),(1392,1040428282691272873),(1393,106115557187752),(1394,1288079523354746894),(1395,1121519466946756632),(1396,8265109719003764891705),(1397,15975704609030874193934),(1398,1585386924192571424),(1399,132504104591520),(1400,9150670557827942441133),(1401,130304208887976),(1402,1711438234930085933),(1403,62266542601580736218923030),(1404,1562779309213696025),(1405,127005875363990),(1406,69823804979453883109982342),(1407,968391031765778567),(1408,1932107468168159302),(1409,576522881220599840),(1410,1040455773166624934),(1411,968382784086392978),(1412,8855446083207043825806),(1413,576524531696025650),(1414,576510784042172438),(1415,11437499272096421175334),(1416,118211661652110),(1417,132504104689837),(1418,1044962121573064870),(1419,599232499111764944048062873743),(1420,127008760782983),(1421,12482781245),(1422,132505044328590),(1423,1121528813870399654),(1424,1035937327380496551),(1425,1414162722278776874),(1426,1121520017039024288),(1427,121510666264714),(1428,1049465171377447046),(1429,1630365194092240943),(1430,12765664862997775466522),(1431,126458200121478),(1432,1666395641519857714),(1433,13824811023),(1434,12322888959833724805134),(1435,576504186167099414),(1436,188022327492663),(1437,1008892084880941117),(1438,576510782230208526),(1439,96768768434215),(1440,12987016787981905813536),(1441,927847080649941007),(1442,56826413423925238221193362),(1443,70374851731485),(1444,8523413693231168536710),(1445,127008760971335),(1446,102815948431406),(1447,1085495068646342832),(1448,70374583222294),(1449,4464639043075850993704),(1450,9187564042676491477199),(1451,132503030800430),(1452,119857237205085),(1453,114362497228815),(1454,16241336437),(1455,56826413423925238221193367),(1456,1035927977571672118),(1457,106115422920864),(1458,842269348727054478),(1459,58337570675922776699854991),(1460,1013429776415981724),(1461,1040455770549117063),(1462,127558852501670),(1463,96768768532615),(1464,1085466478122492072),(1465,132503232192687),(1466,1121530463741853863),(1467,9187568551774012211367),(1468,128106460790951),(1469,13577348635934797389872),(1470,132506655137993),(1471,1121528814205984944),(1472,8892344057359823642785),(1473,1630362445313171503),(1474,1121523315976298665),(1475,1914093070531223622),(1476,62569475095823889286135947),(1477,96768768655499),(1478,8486466158038588162219),(1479,132504104607790),(1480,15101141145),(1481,1085491219280551951),(1482,1089975025954881702),(1483,128104850071694),(1484,981898531710288010),(1485,136905372336297),(1486,837769596718465051),(1487,8855274888140710928435),(1488,1013430876867518624),(1489,927841582420713487),(1490,123159665287320),(1491,106115020071065),(1492,136905439453353),(1493,869291496381325465),(1494,1067455378080784550),(1495,132502963716201),(1496,93469629595694),(1497,9039913512398729969815),(1498,1932094823784374298),(1499,7018560560291902968519433935601686),(1500,8523413690482456576143),(1501,74962293209700666021634215),(1502,12282093703),(1503,123156108116119),(1504,9187577558970112794791),(1505,199019188731946),(1506,1044962122311065646),(1507,96768432914478),(1508,9187577558970112794774),(1509,132503232192558),(1510,10470228001),(1511,136904768463029),(1512,1121523862846480534),(1513,747785303826006048140717056014),(1514,78623671582742),(1515,1099002567986659442),(1516,1630356947285434410),(1517,927838292006977687),(1518,119859250954267),(1519,132504104591421),(1520,522467590057500701),(1521,792349332072929274772731658272),(1522,576496490458316832),(1523,6936818040514165268627),(1524,1445703312900284454),(1525,118209782366361),(1526,16643956851),(1527,106115422871725),(1528,1090003059340124272),(1529,3022976),(1530,14630494237),(1531,7121294495598079500455),(1532,1116992770998689846),(1533,9150512907648506642489),(1534,188022327492633),(1535,1932092074401251350),(1536,842273747176317063),(1537,896299898865074310),(1538,127005875372207),(1539,1008912432020816024),(1540,1121520012408012934),(1541,4722875425365424463904),(1542,846779546565165203),(1543,1504252308690165774),(1544,118209782366355),(1545,127005875388591),(1546,1121529364296925353),(1547,1040437628540108969),(1548,8080516174183870578843),(1549,136905439895721),(1550,123708011577497),(1551,11437499272096421175318),(1552,132506251927705),(1553,12482633771),(1554,126447528566823),(1555,126456051392551),(1556,100617462005907),(1557,119857236893723),(1558,1585337444088897568),(1559,1121530463809020081),(1560,1085494517749383337),(1561,1414163272303001647),(1562,1878034033922162735),(1563,1035947768780972122),(1564,1008926177123631179),(1565,70375321452586),(1566,34456636623030742931537938),(1567,102265051111451),(1568,963872585039691799),(1569,12987084350772744937504),(1570,1932094271880691726),(1571,1360119526280519718),(1572,1121502422638190752),(1573,28110587830386968389304326),(1574,1040445325121503367),(1575,1396163716999208998),(1576,6125438744705404038538038238920710),(1577,96718788444595699669393440),(1578,2744448),(1579,1819518574713471015),(1580,1008919572671488015),(1581,2914801762269296590870),(1582,16645005554),(1583,123709890470041),(1584,297140974715081595626671513649),(1585,224306882388040),(1586,7674777888649905578151),(1587,100616455266439),(1588,837770148085809267),(1589,12765664862997775507482),(1590,10847144907794660253719),(1591,74962256293718159898493070),(1592,1842038771873669164),(1593,465519862336850895076083253388),(1594,233653469462570),(1595,932341891634380939),(1596,932345739992227975),(1597,856720401243530424248489656346),(1598,213858971246598),(1599,136905574195431),(1600,9187564043776405405867),(1601,616566985831239838194300747983),(1602,136905372737745),(1603,96768768655375),(1604,8486515704233438339277),(1605,576520132105871419),(1606,792729753094307879),(1607,8117553796212875042955),(1608,213858702778378),(1609,123709085573273),(1610,3579078221850168524822),(1611,1085473625216540847),(1612,995409880751382726),(1613,162181455118376),(1614,1121528813467697312),(1615,891425031574052344718489354278),(1616,132505983910064),(1617,752171509736661006),(1618,767614100285683728870908674075),(1619,16624648692778191305195530),(1620,2029376059480614297610),(1621,2176950012070290743302),(1622,2176963526717933445159),(1623,1121520016233332893),(1624,222654258888719),(1625,1918673077040220094479),(1626,1085495068646301872),(1627,1842015682263474191),(1628,9187568551774012203175),(1629,1360189345201700878),(1630,932338592495231022),(1631,837766299459616934),(1632,936862535235256395),(1633,316930786121301579682527002642),(1634,1010267275345448851108805279782),(1635,7261399777570449922909246547361830),(1636,124528251687765580307496985),(1637,10551947481162623344672),(1638,2398310943704054120463),(1639,576517382991372310),(1640,12282282007),(1641,576527280475308124),(1642,9150404801458388541468),(1643,13651135613328006242354),(1644,1117012562409168989),(1645,14630527008),(1646,932341891634348167),(1647,96768164479022),(1648,12214525975),(1649,14630527069),(1650,96768433111086),(1651,108202661326189092844003375),(1652,1318502717786347765770225310580742),(1653,27203745788116975902408719),(1654,1121528813870096557),(1655,40380168467218199414972201510172311566),(1656,72542633514826559015665803),(1657,1288129554824822810),(1658,1080969476370210984),(1659,9187568551774012211368),(1660,131955220553809),(1661,106114953125934),(1662,75264487559446993745338535),(1663,3408064),(1664,75263897254629435650531471),(1665,103371201321337315335528518),(1666,9150449853946866901047),(1667,104580127014836859749089308),(1668,35365286342613526883942406),(1669,132504104468526),(1670,100063678832697),(1671,136351656190009),(1672,96723215973956399202271264),(1673,1080983767806246939),(1674,1080983769819512859),(1675,576490992228941846),(1676,15975704552955713871886),(1677,8486322025807008301102),(1678,4722884429266077171738),(1679,11142342363015744405542),(1680,136349642858551),(1681,1085494515534741673),(1682,12282150951),(1683,981902378725490711),(1684,131956429430988),(1685,2914878330061172637728),(1686,195614173428622344027323498511),(1687,1504245711217672239),(1688,3579087224651779645480),(1689,119859250946183),(1690,12482994203),(1691,837769592356388891),(1692,616550663598500932343286653067),(1693,2068966728099994729561739118305286),(1694,106115422904496),(1695,13825851407),(1696,13872496536165609381943),(1697,131955220652110),(1698,131956429406289),(1699,10201260055),(1700,1121529914053157045),(1701,13208386727914703872047),(1702,111829881506892948152139803),(1703,10469777441),(1705,11585672273262237646895),(1707,1080966172666880043),(1708,1085473625149374624),(1709,927843781712404495),(1710,16107184225),(1711,12483526683),(1713,136905439977641),(1714,1040455771018895529),(1718,85772108308513),(1720,614090803336724210853124243608),(1724,1080949679992873053),(1725,72846488427326089379152024),(1728,1532018),(1730,1089998117846769830),(1734,8117436682278578372756),(1735,1121531012893655238),(1736,8486371572000851640494),(1737,1288149344155074582),(1738,1040449725651345550),(1739,14631256091),(1741,1117015866649149592),(1742,132506654875817),(1743,9187564043226314358990),(1744,981886983817609243),(1745,72846304009446391815987376),(1747,616567288468572639522555617454),(1748,14020606479782770327612),(1751,74962256293718160435380270),(1754,13577920593087473442864),(1755,1531994),(1757,990912328840593562),(1760,1085491220019675289),(1761,1080970024716599343),(1762,75264524470952838343073969),(1763,127005875372078),(1764,132504104697902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521806,get4 s2521806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33de129825f19ed 0x94c5508b710415 0x33dc234848c96e3 0x2dc4129825f02da) (w 0x340469c829b0392 0xb7c108448d80d6 0x34e613387329a03 0x2cda6a8cb331045)) (q (w 0x28043d34d558cea 0x1e9e3d487b10f5a 0x25723d8c4f50f95 0x87448e4d6181e2) (w 0x1bd446487a6923b 0x13ec2898d550e32 0x2c411e8d558cea 0x9c06a8bbd0536))) (q (q (w 0x33425c825f0ba2 0x333c3db4d679496 0x359c68087249ad3 0x359e5258bbd0536) (w 0x18ec10482d70659 0x1ccc6ae826685af 0x97c3c48d5d8e4a 0x359c16b80cd01aa)) (q (w 0x94c14d8a4b177a 0x2ea44b58cf685af 0xa6c12f87891a7a 0x292c01380d5019a) (w 0x32bc1da80588f13 0x59c0a0812118e6 0x2e543928cf71aaa 0x1744680851305c2)))) (q (q (q (w 0x2c4129825d047a 0x3540668bbd0536 0x292c3c482d7004e 0x1e621dac25f09f6) (w 0x321465749c19382 0x35540a0812118e7 0x8f42e88d010e4a 0x2ef414d80b104be)) (q (w 0x1e2401380d5019a 0xb5e16b83b51496 0x3621dac1c916e1 0x35423c4ca3708fe) (w 0x2cc43e34d018162 0x208c1ca8b328f8f 0x13240f78577035e 0x3024029855d0fba))) (q (q (w 0xc058825d0f12 0x14dc0b681c70cea 0xbfc6d387251562 0x2e542e882d7076a) (w 0x14e129829b04be 0x208c02e8b891665 0x2c46048789105a 0x14c02786750006)) (q (w 0x5b40e3872505c2 0x2ac417f85371b4e 0xed4129825d04be 0x22fa027c29b05ae) (w 0x15aa029c3db09de 0x103c3e341af8cea 0x156c3d441c78b1e 0x8240d68cf683df))))) (q (q (q (q (w 0x97c558848d113a 0x724027829b04a6 0x123639283b585ae 0x130c09580510f11) (w 0x482095c0030212 0x14ec095c12b08fa 0x14c409544c98282 0x97c55884c919ee)) (q (w 0x13c16b825304ba 0xcbc4168141065e 0x3404246412b8282 0x4ae027889f0256) (w 0xb5c001825d1811 0x1e72095c2d90256 0x3ac06c448d9676 0xcb40d68cf71b0a))) (q (q (w 0x97c5588c4905b2 0xb5c095804f0006 0x4ae12e82530536 0x1ba43ef8a570e6d) (w 0x2ac428a8675073e 0x97c095872504a6 0x18e2027c04f076a 0x293c65c412b8baa)) (q (w 0x97c0b68c15054a 0x1c9212fc04f04a6 0x17bc37f42d79a72 0x1326622856a876b) (w 0x149a29dcc8503d1 0x16cc41f452786da 0x172441f455b84ae 0x175605d84528b1f)))) (q (q (q (w 0xafa37fc003057d 0x14a15fc047113a 0x1c923c4c0eb1806 0x116c59747c7831a) (w 0x239600f88e4907f 0x2f2457d85951971 0x165606482a50542 0xa6c104805d10ad)) (q (w 0x2632104c0b1047a 0x82414f8bc10b42 0xcb43ad82e703c2 0x165406482291076) (w 0x200a104c7af0f0e 0x56c3d5885799f2 0x1ebc3c389390eb6 0x84c2b5862f0282))) (q (q (w 0x5b4141832d065e 0x2c406481831782 0x14f2527c2090b2a 0x25342e5837f12d6) (w 0x8b431d8a0904fe 0x1ea252bc0c9053e 0x1eac67c8c950b9a 0x5043c3831502b6)) (q (w 0xccc19688930e26 0x2c41048a4f14ae 0x60c65f42098b2a 0x33ba52bc16d149f) (w 0x1f146898765095a 0x2f5437647658b9a 0x173427c855b14ae 0xccc0a08c050162)))))) (q (q (q (q (q (w 0x2a1259dc0c9065a 0x2cec3898bc10506 0x2cee0648c05065a 0x1e225c4cb2f1029) (w 0x16d41978b891822 0x2f041028a850506 0x324012829b031a 0x14c01387889713)) (q (w 0x1c4c046832f11ca 0x18ea389cb89053e 0x282414f8bc10b66 0x2cec11682290e26) (w 0x82606485950412 0x16561ee83a907b5 0x1c4e2e5850700a5 0x2d4439747898192))) (q (q (w 0x11140298d95067e 0x79419787890162 0xa6c07381a502da 0x18bc6af813880a7) (w 0xccc0a084458ad6 0x5b4472c32d061a 0x2cee02980b10312 0x26840b389430629)) (q (w 0x14c199832d1676 0x14e14d872504ce 0x5a44d8878913e1 0x940298169032a) (w 0x1c604873280a7 0x99c3c4c02500de 0x14e06480530e4a 0x250e3c682e71865)))) (q (q (q (w 0x11cc5de80271029 0x2cee04680c91812 0x357c0dd82d50271 0x50411e80b10e52) (w 0x1bac48942d582b6 0x99c16a87329713 0xb563928053053e 0x99c4a187930e0d)) (q (w 0x1c1e173829f047a 0x22dc2ee84a11649 0x6b42e585a10e0e 0xcbc19989f105ce) (w 0x1c94064805305aa 0x12b42e6873080a7 0x357c39b87230ce2 0x30d432542d58e52))) (q (q (w 0x56c16a4671988e 0xccc0d2870885ab 0x11a406442d585aa 0x1c8c17b86708e0f) (w 0xcbc109815b0e52 0x357c5034671865a 0xc344728c410376 0x32e40c4816d03ca)) (q (w 0x19c4173827b05aa 0x8f4152816f0e4a 0x1c1c064847d0542 0x1c94133873300a6) (w 0x224a029c2090e5a 0xa7a0c4c9f119fa 0x82612b866d1366 0x1cfa029c86500a5))))) (q (q (q (q (w 0x1cea16ac0530ce6 0x224c19746718bca 0xb5616a86708ce7 0xa7c1528b3b0e65) (w 0x13a216ac2d504ce 0x9fc5e88c7f0aee 0x95614d825504ae 0x3ac06c845b111d)) (q (w 0x29e41ec40d991f2 0x364003806f09d3 0x9463f85b511f2 0x95415080e71302) (w 0xa0c63f89a081b3 0x36606c832d04f6 0x2ef42e683f3061d 0x7b4530864f0afe))) (q (q (w 0xcb40b6857b19da 0x371419942559376 0x36612a80d9065e 0x22441db85070af1) (w 0x12d43738b69099a 0xdd4010890102da 0x8cc1fc89bd09e2 0xc3e359872284ab)) (q (w 0x12d60fe86510c5e 0x1ca425a805d09d1 0x5040ad89750cf6 0x5bc392821304aa) (w 0x364064888907f2 0x32d433d897484ab 0x32444483f904aa 0x14c39282d501b2)))) (q (q (q (w 0x65459089ae81b3 0xb4417b8d0684ab 0x266431488551106 0xc3c62042d59856) (w 0x222406444b5827a 0x212c0ad8b9b099b 0x14c06c88f5046a 0x37144dd40d98e5a)) (q (w 0x15e6425832f0666 0x193e4ae89e70d71 0xc2c328cbbf0541 0xccc440867b992e) (w 0xfcc23f46e78462 0x20ec0f6857f1af6 0x220426686e702da 0x295a373c2310666))) (q (q (w 0x8c4373816902ce 0x1c1e1188a4e8dcf 0x233c1cb858f0ba5 0x1c1c0b68c9709f2) (w 0xfe465a857f03da 0x1cb44408c050dce 0x14e02980d90462 0x364452d8ba919ed)) (q (w 0x6a455840d9865a 0xb64180816d053e 0xc0e2e784cd0606 0x303417285071031) (w 0x5ac0ef8ab10f12 0xa7c15081910472 0x77e1968ba901b2 0x207428a8bf30ad9))))))) (q (q (q (q (q (q (w 0xcb410981df009e 0x1eac3c985cf0606 0x227c39282670f9a 0xb920efc053099a) (w 0xc0419682011ac2 0x2c414f818302da 0x77c5f789ed04be 0x133444f8c490282)) (q (w 0x303460441df80a6 0x5b4180832d0402 0x13c14f81830316 0x136411ccbef13da) (w 0x211a181c1df00a6 0x25d439643979362 0x2dd42e5850709de 0x13641818c49072e))) (q (q (w 0xa920efc05303be 0x77c027c29f009e 0x14c2e7805309b2 0xc0e2e7805283bf) (w 0x294460480eb1765 0x13ec5f38c7f1556 0xc04196888101ce 0xa841818d6302da)) (q (w 0x13c589825f1802 0x14e0ef80531892 0x14c064c6710191 0x39e203844e80a7) (w 0x237a075c8bd0679 0x14dc2c041df80c6 0xe5e0c587248607 0x952266c21d1aad)))) (q (q (q (w 0x22c33a4187830e 0x9562f58a3c8117 0x30b226cc5f518a5 0x17cc621458f8bd2) (w 0x47e2f7811e8dcf 0x278a2f7c4ad0d55 0x17ac55b46ab8cea 0xafe02082be8e0f)) (q (w 0x2a02384c003111d 0x17d40a747898bce 0x17d62268d02829f 0x25ca2b4c5f70ad1) (w 0x17dc361459d8b3a 0xc5c33a83248bef 0x14ce29989a89033 0x47a40ec027107d))) (q (q (w 0x17b453e411f8b7a 0xbfe0b582fe8bdb 0x334a34cc5f30d31 0x17ac64545e58bca) (w 0xafe00182be8bd7 0xe3a2f9c5f31605 0x4c684438f845a 0x211e2958714907f)) (q (w 0x2bd2425c213190d 0x56c391488985ea 0x13b660784ec911f 0xcc2449c0b10279) (w 0x1c9245bc2290dda 0x25344b548e58306 0x7940c4816c91eb 0x626064832f0666))))) (q (q (q (q (w 0x1cbc0298ccf0e69 0x6b42e585970a66 0xa940588ba9053e 0x6242348333034a) (w 0x193a0c4c8650192 0x56c39180f305ee 0x1ca443281890282 0x14c35d8db69287)) (q (w 0xefc39187251666 0x6240ad814100a6 0x3244a1804f031a 0x195e52c86568313) (w 0x250c064823901b1 0x173c5bb40d98312 0x13c0c480d90602 0x357406cc0c91286))) (q (q (w 0x26fc5de88ee8313 0x6346098afb009e 0x2abc2e542398192 0x8e454285ab04fe) (w 0x324027829f0312 0x18ec36a832c8d77 0x1aec104804f177a 0x2406481890472)) (q (w 0x1aee14f82a5011a 0x2ddc41d898d0ec9 0xb9c141814114ae 0x81419683330cae) (w 0x16840c1886500ba 0x62411c86bb16ea 0x15444c346d58192 0x8a4376832c8ecb)))) (q (q (q (w 0x60c064820902da 0x1b540c482390d76 0x8261df88568307 0x1cdc1048d690f95) (w 0x2c410980091822 0x32e414182a1065a 0x14c432818316ee 0x32406c823916ea)) (q (w 0x60e0c486bb0316 0x2022104c0d90e65 0x82402983bf19f2 0xa0c4b7420990ca) (w 0x2dd44808205034a 0x18ec16b42398006 0xcbc19982390ce6 0x219406482090282))) (q (q (w 0x23d20c1c18301b2 0x30142cc82291412 0xefc14f82a50312 0xb5a0c4c18300a6) (w 0x21940c18189031a 0x84c38a40d981b2 0x14c0f88a6118b6 0x504027816f1802)) (q (w 0x97c15080b11892 0x60e06480d91626 0x13c06c8bf71101 0x60c39241898192) (w 0x33b442341838312 0x1ccc2f482668313 0xd143058b348413 0x58423887350e5e)))))) (q (q (q (q (q (w 0x15fc28a816f07be 0x7b42bd805d0416 0x14c41d86ed03c2 0x8c460283331102) (w 0x36406482090e4a 0xc5464b865082c3 0x1c9411883331102 0x58406c81830412)) (q (w 0xc2c1c7816c8307 0x14c1df8bbd0306 0x36410487251102 0x19ec0b6418382c2) (w 0x22040b081831172 0x82439282310666 0x2e040b6416181b2 0xccc4408161192e))) (q (q (w 0xa820c1c0d90462 0x1c400381831812 0x58402983bf071e 0x3220c1c0c9177a) (w 0x2cda0f6c0d90af2 0x22c0a080530162 0x7b411887250192 0xa92104c0d902c2)) (q (w 0x1c9459982091946 0x14c1df82130462 0x5840f680c90116 0x60c566420981b2) (w 0x82419681e101b2 0x15ac31784b483c3 0x78439283bf1666 0x50423e8053062a)))) (q (q (q (w 0x5840f6815b0116 0x824196827b01b2 0x2c4c12f40538192 0x14a11cc0c901b2) (w 0x3240b0823908d2 0x364277858080a7 0x7b6104816103da 0x8346048007039d)) (q (w 0x14dc53086570306 0x8240b080d903da 0x14c150829f004a 0x7844d041618192) (w 0x14c0c4816102ce 0x32406c8209065a 0x326404873280a7 0x2c2c37981c71141))) (q (q (w 0x5863178aa681b3 0x11d43a54183835e 0x2dc3bc41899ada 0xf409741c78e92) (w 0x1e5201ec119022a 0x21c208ac741057a 0x1ffa08cc193034a 0x6b45704193856a)) (q (w 0x4043c341e195aa 0x4044f741ed8f52 0x8e615a87c88413 0x97e4cc8da10275) (w 0x99e002800700e1 0x1f043d587931279 0x230c3d2427b913e 0xc56682877085af))))) (q (q (q (q (w 0x1dfc3d082b10fb5 0x11d61588254871f 0x19c3d744b58f92 0xf601e81288a6f) (w 0x350a227c345089d 0x15e62b8856d07d2 0x12e42bdcba70539 0x110c3f08aa88b33)) (q (w 0x194602e83ce8c17 0x1faa181c22f0605 0xf9463146579222 0x182a339c4e50fee) (w 0x95c5b9467b8a56 0x1e9235dcc051826 0x19d43d0879f153e 0x20ee30984d68dab))) (q (q (w 0x211e1a284f51349 0x22921c6c38d0271 0x2572309c6750c26 0x6ec503485799c2) (w 0x228611a8c30913f 0x1c9a452c9b711f5 0xabc3cd48b980a6 0x315427648c38e92)) (q (w 0x23d669b877889db 0xe3a480cb970e49 0xc8e33a832309b2 0x1d521a3c34708a5) (w 0x1f0a4a1cae514d2 0x1ed63e487b5108e 0x1b0a423c1490e41 0x17a45a3496f96b2)))) (q (q (q (w 0x264439b45e98e66 0x25d65a385e78bce 0x1c8407a8af91395 0x1c9c2f4897502ba) (w 0x14ac33845e980a6 0x16042a7849b12e2 0x17460783df0afe 0x1adc118869d041a)) (q (w 0x1dac26b87250e6e 0xbdc07b81b10376 0x14c2f487290bde 0x20ea2f4c4ad0716) (w 0x17a433a84ad01ee 0x68c0cd85008bd3 0x1ade23e87208bdf 0xecc4b3476b8292))) (q (q (w 0x2864416497196fe 0xa2c34749758282 0xe7c34d89df0cfa 0x1e3a4c0c2ef0376) (w 0x6ec40d498789ea 0x26661b784389323 0xf3a4d0c2030e49 0x1b439249a58d3e)) (q (w 0x26be28b8d4a9353 0x26c60a48c210e41 0x2eec10749b38e56 0x26de029872a841f) (w 0x25924ddc05302a9 0xa924e5c7cd0f62 0xbf43b1492b9256 0xf5c013892a93c7)))))))) (q (q (q (q (q (q (q (w 0x173c27d8a8c804f 0xdfe1bf853e93cf 0x1cea4f6c2131429 0x32ba4f7c73119ae) (w 0x3644ab49f1955a 0x9c00f892a81b3 0x1cc45008734804f 0x19d44ab86f30e5e)) (q (w 0x1ce42e889e700a6 0x8f44e1492b8b9e 0x62c270892b9256 0xeac4cb44e18006) (w 0x165423f43ab8762 0x270e63380290042 0x2b1c3008c7d12a1 0x1fac3a78219042a))) (q (q (w 0x254631c86851486 0x1cdc4f3c52b151d 0x2a342e684fa9403 0x253c2ce84309413) (w 0x232a2cec1910006 0x270c241833b080a 0x1674547853106ba 0x2592202c9e71412)) (q (w 0xc94500867d0dc2 0x2bc488812d05ce 0x19d45e482a304ae 0x34cc4db8a8d09e6) (w 0x11cc504859d1256 0x21440af81410756 0x11f400289e700a6 0x265c1d783830b92)))) (q (q (q (w 0x6442028937155a 0x231400f8a8f06ba 0x2a3427d8405155a 0x9543f287ec864b) (w 0xeae001867886bb 0x25441098535133d 0x18bc00582ef147e 0x19d431c8685035e)) (q (w 0x26dc397832500a6 0x10161d5872508fa 0x14c2028c410305 0x27c4090418388fa) (w 0x11f402981830282 0x1034013412188d2 0x2ab4234892b0242 0x7e00f88e8804f))) (q (q (w 0xc9400f81870549 0xb54394401f89c2 0xa8c093823d0dd6 0x173c2ad8d33015e) (w 0xebc4dd8a9109f2 0x840b183830726 0x11c4236843f00ba 0x2bfc55d8997146e)) (q (w 0x1400f80d5126a 0x7e013832500a6 0xf7c4e189bb0191 0x9c0298675003e) (w 0x9e06a8aba803f 0x88a064c0d51269 0x82a090c00300d6 0x60e0c581c30456))))) (q (q (q (q (w 0x17aa0c3c0531159 0x88e2f0860f0ace 0x31ba16acb6f0e49 0x176a192cb19031e) (w 0x13c21d7c3210aca 0x32c436744059926 0x10360dd882b1036 0x1984658871b09ed)) (q (w 0x85c10d860102ca 0x10360dd8b2b081a 0x2974582857718c9 0x9455d443f86b2) (w 0x11b65828afd14e2 0x1fb2241c5950679 0xd6424144e1816e 0x1cc42f487228907))) (q (q (w 0xd6410388c88a6b 0x204c3974567960a 0x167602e80b1018a 0x16ba2e7c83b0f55) (w 0x299c2c385af8df2 0x15445918549121a 0x18e430889c90dca 0x16ba2f4c2ef131a)) (q (w 0x1bdc2b645af94ce 0x152448685e90b0e 0x2724372860d1646 0x263421b86390c22) (w 0x15442f583a505de 0x17a41b689d48bd3 0x200c2b682ad074a 0x1a144e4860d0d1e)))) (q (q (q (w 0xbbc4c684370c72 0x2d4a2f4c5510bd6 0xb9c197460d836e 0x22345d38d588cc3) (w 0x2e444918dc08cf3 0x327425d89368d9f 0x208c3728a6e8dc3 0x328427846f78bc6)) (q (w 0x257403e84928df3 0x20ee2b586a301f6 0x14bc0c2822f0a19 0x223610087148a1b) (w 0x1012462c2b5052d 0x59c32348e982ba 0x104405f8bb68c8f 0xf7402588c89223))) (q (q (w 0x263413a8be4926b 0x32024a7ca67138a 0x55c40549518a56 0x270e1b689ea9377) (w 0x62e0c5818d023d 0x14224e2c3ad08dd 0x27264b3852b07a2 0x25745f282c91281)) (q (w 0x4fa164c3170cea 0x81439249d58202 0x279e4778724840b 0x304a4f5c5a31319) (w 0x13d43ec49f1847a 0x281c18e89de9403 0x128c252887c863b 0x28f6123890c9413)))))) (q (q (q (q (q (w 0x10324ecc1bb13b1 0x1b94123823f048a 0x18e42f189d90ca6 0x17362e68738881b) (w 0x2d22527cb5909c9 0x179c33a4a598006 0x92412088de8bcf 0x179e2f38c2294b7)) (q (w 0x19c2533c15d0e41 0x179c39f8a6f8116 0x1fa46a545e790ca 0xcfc66047e99036) (w 0x29bc199867494e3 0x2dc3a04a7d8e7e 0x2a3e1fc83d89503 0x161427d81eb184d))) (q (q (w 0x19d4029873f04b6 0x24fc3ba4a9f83e2 0x1de41c1838b067e 0x2d84370854d0a0a) (w 0x96c33a80530efa 0x19d45e7832e8a0b 0x96c3f4851502da 0x1b8c36b85050e6a)) (q (w 0x2a7c0fc864b0c9a 0x96c2c284fb03d6 0x8cc11a81f100a6 0x29f439f821314de) (w 0x7e633885e70cea 0x14fc1bb83f714c9 0x7e60fc886484b7 0xbc6178824305a1)))) (q (q (q (w 0x1cba10bc21711b5 0x19d21fbc4691536 0x7e60fc872515de 0x21940fc808b0e7d) (w 0x175c4c7408b8ce2 0x178c372854712b6 0x2b6a0fcc08b0716 0xc1c05181250772)) (q (w 0x22b21dcc16b020a 0xee60a083b90666 0xa1a282c9eb0f41 0x1c2c4f2453f98ba) (w 0x22c1cf86b9118e 0x15c418f88d68a9b 0xe7c374852107ce 0x19c09543e78116))) (q (q (w 0x22c3f3412b8116 0x192e0458af68bcf 0x208a326c08b166d 0x103c5f046718116) (w 0x103c2d1898e8ceb 0xbbc16846e18116 0x156438b473f8202 0x2442255c08b0956)) (q (w 0xe843d0455981f6 0x51e0a387648743 0x1c5e1cc84c1191d 0x347412381f71a2d) (w 0x95c39c47658116 0x16ce2d9873884af 0x16e22dbc5850b6d 0x161427d45b98b0a))))) (q (q (q (q (w 0x165e2cb873889f7 0x1ce22cdc59b0e71 0x22c19345938b26 0xc860458320864f) (w 0x1fda132c58504c9 0x22c27247e78116 0x171604585c489cb 0x17022e3c08b0b8d)) (q (w 0x22c2e145c18116 0x107e20f87388b87 0x10aa211c4230e71 0x1614217442b8b0a) (w 0x10a62148738885f 0x17622b7c08b0add 0x22c2ef45d98116 0x15b6045856c8bbf))) (q (q (w 0x139a2edc08b0bb5 0x22c27144e78116 0x177604585dc89c7 0x9a22e9c5850ba5) (w 0x16c439c42698b0a 0x98613087388b63 0x23822b8c08b0ae1 0x22c36147e98116)) (q (w 0x1fde04589408d87 0x133a411c08b12a9 0x22c36444cf8116 0xe7e045839e8d93) (w 0x18e23ffc08b0ffd 0x22c38c46398116 0x219604589568e33 0x178a2b5c08b0ad5)))) (q (q (q (w 0x22c4ac45e38116 0x2446045895c91c3 0x2b1a38ec08b0e39 0x22c1c049418116) (w 0x247e2c2891e8703 0x2c5a404c08b1011 0x22c47649558b0a 0xc4e045831291db)) (q (w 0x263a4abc58516ed 0x16145ae49598116 0x183e045860e92b7 0x2fc2269c08b09a5) (w 0x161460d495d8b0a 0x1ae604586b8931f 0x1a6a2a1c08b0a85 0x22c3f5469b8116))) (q (q (w 0x27962c28cb88fd7 0x277a4edc08b13b5 0x22c4f949df8116 0x27f604589fc93e7) (w 0x294a503c08b140d 0x16144034a538116 0x29be2c28a84900f 0x274253ec08b15d9)) (q (w 0x22c46b49d18b0a 0x546045815091af 0x243a2d5c5850b55 0x22c586490f8b0a) (w 0x27762c289dc950b 0x298a218c5850861 0x22c02b4a638b0a 0x15ce2c2857280af))))))) (q (q (q (q (q (q (w 0x208238dc08b0e35 0x22c46348218116 0x23562c288d4918f 0x216217fc58505fd) (w 0x22c55248598116 0x28560458a14953f 0x2422552c08b17a5 0x22c38749098b0a)) (q (w 0x2a9e0458d1c8e1f 0x3442554c08b1985 0x22c6674aaf8116 0xd060458340956f) (w 0x1ce2563c08b1679 0x22c61d466d8cda 0x24f6045893c95ab 0x2252539c08b14e5))) (q (q (w 0x22c5a848958116 0x2b866a4873895b7 0x193a558c5851561 0x16143d3464f8116) (w 0x2a462c28a908f4f 0x2222576c08b1615 0x156c39c48898116 0x13b604584ec8ab7)) (q (w 0x215a4b7c08b12dd 0x161430948578116 0x195e04586568c27 0x1af257ac08b17c9) (w 0x22c50146bd8116 0x64e04581929407 0x19ca264c08b0991 0x245439c46738116)))) (q (q (q (w 0x15e60458578922b 0x227a4f6c08b13d9 0x22c2e7489f8116 0x2bde0458c0a8b9f) (w 0x17a2111c08b0445 0x22c06c45e98116 0x22c1d740d98b0a 0x2562c28094875f)) (q (w 0x16ba4c0c08b1301 0x22c37b45af8116 0x20ee045883a8def 0x1ce24a7c08b129d) (w 0x22c2df46bb8d76 0xc76045831c8b7f 0x103239cc08b13b1 0x16144b5440d8116))) (q (q (w 0x27660458a4e92d7 0x14fa045c08b0889 0x343c39544458b0a 0x161627a8bd88a7f) (w 0x293e3cf879b0f2e 0x15aa57cc39f0e15 0x170a57fc4ad176a 0xabc57a4b03975e)) (q (w 0x2c361cf86fc9617 0x12b417b854305a5 0x13d463a40f781ee 0x150e3d682f78bc6) (w 0x1b9449e8c370a91 0x6c42a78b138bc6 0x2e2c56f8714962f 0x2b7e00180530462))))) (q (q (q (q (w 0x243417785870bb5 0x13d44c38adf0f3e 0x178c38586e50a92 0x73c0e5855f073e) (w 0x6c42a78b170ba2 0x153c0d8854303c6 0x127c19d842e8b0f 0x1c0f189630ac2)) (q (w 0x116c1524b17808e 0x72c27d818d1446 0x28c0964b2183c6 0x2c7c10089509647) (w 0x1e5451e878292a3 0x2cae58685c2947b 0xbbc1cf870b0bb5 0x142a59ac317062a))) (q (q (w 0x2cd4595488d911a 0x1e9251eca3d0b46 0x91c47582cf17be 0x2cd65ef85da9657) (w 0x1c2c5958bf90ee6 0x1c641cf86110dea 0x1c2c59a4b2b8c72 0x1e543c2839f0b46)) (q (w 0x223428a8a3d1656 0x127c590840712a2 0x174c4b1855f162e 0x13ec1cd81b10a9e) (w 0x78c0e580470b0e 0x1e1c49e878a8737 0x2c5e0628298947b 0x214c2ef4b21848e)))) (q (q (q (w 0xe7c385872b0bca 0x11ac05648538dd6 0x1cea056c5b710a6 0x4b4054840b11ae) (w 0x2bcc19685d1015a 0x2d2428a852f0aea 0x153c0f581190a16 0x1c001858709f6)) (q (w 0xb7c16d803f008e 0x158419d89630392 0xfe0f1839b0abe 0x1c540ff850716b5) (w 0x277c31c82130ca6 0xfc14f872502de 0x7242b0855f0766 0x78c0d8839b05be))) (q (q (w 0x286461c403f8b0e 0x17444ba8a7d02be 0x2a617182db1646 0x152c054809f0889) (w 0x15ac2f188490dca 0x254419d81b10a9e 0x15d45b5800905be 0x734446852f15e6)) (q (w 0xeec2af858709f6 0x73c16d89630ac2 0x1f22054c1e3007e 0x2a2056c7b3127a) (w 0x7344468575065a 0xb6c2af858709f6 0xfe0f1803f039e 0x100a054cc2b140d)))))) (q (q (q (q (q (w 0x1aec57988cf04ae 0x36040e581cf1132 0x209208cc1e30abe 0x2b7c3cd868f0426) (w 0x14542e3415f8f16 0x13cc0af888d0737 0x19f437e86e50a92 0x6c42a7839f0bc6)) (q (w 0x78c2af81cb039e 0x57e01f8d810b9a 0x1e5a1cdc6fd0735 0x8c451e893d0d1e) (w 0x19f41cd87150426 0x72c2e681b10a9e 0xfc0f1855f1b02 0x2fea0afc39f02be))) (q (q (w 0x24f409b439b927a 0x191c579830b147a 0x72c0d8854f0e2a 0x184417381e30abe) (w 0xfc6c085cd0c72 0x153c1cd88810462 0x78c2af81cb0362 0xfc0af81191b02)) (q (w 0x2eac17380a8826f 0x2b7c11888a11102 0xac415a879b0e92 0x46409b878b0ef2) (w 0x73c2e681b102be 0xecc2af8d810396 0x2b40f1803f0ac2 0xfc2e681b10a9e)))) (q (q (q (w 0x2b8427c855a8153 0xc0c5708af2815b 0x2a42b083b30396 0xfc6c081e30abe) (w 0x65c6178bac8233 0x16cc0e780030232 0x72c1818af3015a 0x2a42b083b31b02)) (q (w 0xfc2e681e30abe 0x20bc5c385e2807f 0x2b943b140a9867e 0x178c31886d909fe) (w 0x2c8c1dc81198c72 0xeec4b1830315e6 0xb8c004805d067e 0xd9422680a905b6))) (q (q (w 0x1c5428a8337132e 0x36040e683d90406 0xfcc4ff81cf0ba2 0x158419d83ad134e) (w 0x235a09bc03f03c6 0x464096809d0816 0x4dc39d832d12ea 0xd9422688f30152)) (q (w 0xcfc1dd833712c6 0x81c02e833b134e 0x174417189970012 0x73c16f82db1b02) (w 0xf6410187150a2a 0xfcc4ff81cd075a 0x2a60f1803f0ac2 0x1d7405888771285))))) (q (q (q (q (w 0x176208ccae5027a 0x25e43ae85a3095a 0x18a431588790d5a 0x349a08ccd810232) (w 0x20bc2cf80b110ee 0x2bcc59183b90232 0x159c4a888710e76 0xb7c27d80a909fa)) (q (w 0xb8c2e88d8105b6 0xcfc02e82030012 0xf644cb81cf039a 0xeb41dd89ff134e) (w 0x258c2b0833b07e6 0x2a601f81e30a9e 0x1e3a08cc3130ec5 0x2a42af41378626))) (q (q (w 0x57444540a983c6 0x72e28b8a1e82bf 0x7362b785270ad9 0x23620f1c6af0ad5) (w 0x352c3b8420380ba 0x352c3b9439b8f1e 0x17cc3c343b38f3e 0x1fda201c7910f1a)) (q (w 0x91c35e4445848e 0x4fe032813e89ff 0x2a6a293c3371b35 0xd4596452f83c6) (w 0x28242fc80ff0276 0x30c4e386c306d2 0x1a8c317852f017e 0x56c5d0455b8ad6)))) (q (q (q (w 0x158426289328ac3 0x1586556876c898b 0x2bb22b3c6dd1409 0x314488456f881e) (w 0x161e0e28c768aeb 0x331a2cfc17913bd 0x70c42d45d98432 0x1a0424c416782ce)) (q (w 0xa4a0e1c2b10b86 0x20b2323c29518da 0x1d9444a45998b32 0x1a3e27f87288d03) (w 0xd3a36ec86b0279 0x10f4215434f881e 0xae01580ee8ebb 0x12623b1ccd90fa1))) (q (q (w 0x2ffc2b5476d8562 0x20be19d85b6904b 0x1e6c3ac84ad0e19 0x18e4342832090a7) (w 0x141628287a48643 0x123a42dcb1b1249 0x2be4489448f895a 0x1db434184e490d7)) (q (w 0x22862a882f69103 0xcc246cc0d50861 0x11ec5e64925860a 0x211e423872a9287) (w 0x11424b1c7eb0e55 0x2c439787190d5a 0x15aa22cc459080e 0x12f4202416182c2))))))))) (q (q (q (q (q (q (q (q (w 0x265e203882492eb 0x216e42d8b1b0f09 0x139e3998ce309cd 0x1cc24eac9d50e51) (w 0x55c09349ff950a 0x151c0eb81c0940b 0x75e20687288383 0x10bc2e645478e6e)) (q (w 0x2ec2216c42d147b 0x2b443924aad82de 0x2bce61389de95cb 0x2be622d84651029) (w 0x26ee11889bb1755 0x2f5a595c1011129 0x2cc41b44f989f2 0x2be2059c05102ae))) (q (q (w 0x3a423780b30082 0xc06b80df08b6 0xc342af404180a6 0x225201ec03d077a) (w 0x48c01e40b39666 0x42c084840112d2 0x14423581570092 0x27543e0403d88de)) (q (w 0x15ac317884909c6 0x202c6a287251666 0x22bc50284a108d6 0xc2c186816d060a) (w 0x11bc0288157024a 0x37c05880e9007a 0x104029800301ae 0x1060d58332807b)))) (q (q (q (w 0x1c9206fc1571291 0x19e401e40e98166 0x14c00180d702ae 0x48e2d185c2807b) (w 0x2312092c8cd06f9 0xb9c2df40bb8176 0x55e199832f0426 0x2bd43f5843718c1)) (q (w 0x392185c98d10d6 0xdf61d280e31332 0x2cba1decc01009d 0xa3c50a440188ae) (w 0x21844e2857e886f 0x157e1768aa289c7 0x18c4193884b0279 0x118440a45bf8d0a))) (q (q (w 0x984004446186b2 0x18407f813a8cf3 0x212e27d8d80906f 0x12621a8c03906a1) (w 0x1e62457c1390fca 0x1f9419346138c26 0x108405048c58276 0xd64364872e8143)) (q (w 0x34c4364421867e 0x1f6c23a879081a7 0x133a466c7a10efe 0x25263ce879b094e) (w 0xc8e1cf867d0645 0x25a63d78bfb15ed 0x266631c806710b1 0x17c24e2c5f10e4d))))) (q (q (q (q (w 0xde63ed877f06f2 0x275639780b11025 0x9de13782770add 0x17022b7c17d128d) (w 0x304c392451d8a3a 0x145e28b85c6928f 0x2f8a502c22b1469 0x2822551c79d057a)) (q (w 0x18bc1f288371922 0x2cb62b588090d86 0x4e259acc2918d1 0x34a2437c29510de) (w 0x20b259bc3d51266 0x11c45494b3b88d6 0x12640cf8a6a967b 0x29ae34286111032))) (q (q (w 0xf0e56d83c31011 0x1812403c38f100d 0x260c14c8c5702fa 0xf4c4774b47818a) (w 0x277a5a8ca23031a 0x178c43188e3199a 0x2dc0a4870696a7 0x202c52a4b59855e)) (q (w 0x2d7625e88e896b7 0xb3a1e1c3c30ce1 0x143c1954b6985ce 0x1f94534420b8416) (w 0x317c202450f8eda 0x29454c415982b2 0x1f9619f8850814b 0x214631386c10b1d)))) (q (q (q (w 0x1e840a68b6f8d26 0x214409c4b738efe 0x1ac1bc872496ef 0x204c4b984290012) (w 0xf6003803c9703 0xee20c4c1890de1 0x2a444b943b9800e 0x206416581fa8de3)) (q (w 0x18bc34286530276 0x1c2240cc1af0c72 0x15dc1ec4b8786aa 0x63403588451716) (w 0x1cbc4cb87169723 0x284c391801b002e 0x5bc0798605160a 0x17441588e31592))) (q (q (w 0x265e31c8653005e 0x1ccc1ef882d1011 0x92c4cb8a8f07b2 0xbbc34d889f0486) (w 0x2e4439280530e56 0x1ca41cc85cd09f6 0x20b409e49978ba2 0x174029893f1723)) (q (w 0x25b25cac56b0c5e 0x2e541e8836506ee 0x247c0588459093e 0x113437f85fb00d6) (w 0x17341cc80070006 0xf464d988ac86ef 0x2c44aa46ff905a 0x15ac31786ff027a)))))) (q (q (q (q (q (w 0x14c003805d00d6 0x1d2a48fc9970b9a 0x11943f387d11546 0x18e44248685146e) (w 0x1c5c3ee80530ad6 0xf7c47c83f3083a 0x24b40298a8f07b2 0xe644cb83770e5e)) (q (w 0x1cda1bbc5d1123e 0xddc48fc72b1486 0x258a496c05310b6 0x24b439288d10426) (w 0x14c456805310b6 0x1ac48f8724925b 0x14c42d818706ee 0xf641ef8802923f))) (q (q (w 0x25b602989638fbe 0x31bc29981c519e1 0x14ce029889d031a 0x265e02985ab0475) (w 0x281a22dc45b17a1 0x5bc08c813701e6 0x6c40e289971716 0x109463b4119867e)) (q (w 0x14cc08c804d120a 0x13ec0298399159e 0x195c3d041198b9a 0xe6408c872512da) (w 0x14c42d818706ee 0x17ea08cc92d123e 0x100209bc3990006 0x1c5c22c82a5031a)))) (q (q (q (w 0xc0358acf0fc6 0x2cda212c1190732 0xe6438b833706a6 0xd4c22c890e86a7) (w 0x2e421a9c5cd0006 0x18bc3bb80b102b2 0x4dc2b5805d12aa 0x1734029800706a6)) (q (w 0xf544078508826f 0x32ea1a9c3551472 0x258c392453380ba 0x1164152816f0a66) (w 0x18e432983530e2e 0xe6427d85730e6e 0x4dc39285cd00a6 0x17441bb8119084a))) (q (q (w 0x1e1452987728233 0x11c56841378fd6 0x1ac1cc89210006 0x112c14340478232) (w 0x1c5c24f83110892 0x8bc56f841d02da 0x9a41ec87e311f2 0x71409085cd000e)) (q (w 0x248408c804715a2 0x8be03580030732 0x9a603583991611 0x9a4188c401093d) (w 0x24845678003045e 0x8be0358399008e 0x248c08b841d093d 0xe6403583d90fc6))))) (q (q (q (q (w 0x1c5446083d884d3 0x7145678b8b16f2 0x9a4117800315a2 0x1ac1cc8921008e) (w 0x1a14557422f8232 0xec418842698c72 0xc023822f067a 0x24841ec8acf0fc6)) (q (w 0x1dea023c06b0732 0x51e3b88755028e 0x3c4456885b026d 0x4642e681110216) (w 0x51a09bc8d10426 0x183c3178d790d26 0x1d1c47487330ad6 0x2f320a3c72f1222))) (q (q (w 0x51c0a08599080a 0x234409b82310c76 0x3c40858111092e 0x1ac1ec83df0232) (w 0x127a085c0470732 0x1c4608b09085a 0x11c1cc806b07b2 0x2de438a41378216)) (q (w 0x10f438b41479716 0x51c2bb888d00b6 0x173427d8119159e 0x11c2fd83d911f2) (w 0xe6408580030fc6 0x8ac2c3405b80d6 0x79c026405b80b6 0x1f846dd404d838a)))) (q (q (q (w 0x1c9c0628824845f 0x4dc491849f080e 0x11c397810b00b6 0x1ac56787e3067e) (w 0x75a023c1190732 0x1c9439387370ba2 0x23e202dc0470232 0xe6402d83d9045e)) (q (w 0x42e0018b2e80b7 0x4de0038a3d0e2d 0x12fc09b837b0e11 0xec02384b9053a) (w 0x42e085814100b6 0x49c2b0844115ad 0x25d425e8847093e 0x50402d803b0732))) (q (q (w 0x12ec23d41278216 0x49c4568bcd11d2 0x217c5c3410b8216 0x10ba093c0471246) (w 0x49c24f85cd087a 0xf52093c399000e 0x12fc09b835506f6 0x42c09384b9053a)) (q (w 0x50402d803b0732 0xc27d8afc8077 0x2a92085c0470232 0x42c31c86530812) (w 0x11c392882d0ba2 0x17340a0805b00ba 0x250a085c1190076 0x13c2093c4bd0976))))))) (q (q (q (q (q (q (w 0x42c093849f07e2 0xee1cc81410076 0x1cbc085cce10ce1 0x194c6138532826f) (w 0x174427d8afd0c72 0x11c39281190006 0x42a0ebc5cd00b6 0xec02d810b80ba)) (q (w 0xee08c81d70e5e 0x1c9a02dc0c50ce1 0x4642e687250d1e 0x11c01d811101e2) (w 0x11e12482988077 0x224a08cc7650e51 0x92434441d780ba 0x2aea117c2950fd2))) (q (q (w 0x7045ec431180da 0x1b642f141c18716 0x162414a4353943e 0x18021aac2b10b8a) (w 0x1fac50a82fb0576 0xdde1cf867d1582 0xb421ccca1b0e61 0x2442168c2cf006e)) (q (w 0x177a146c6b9051a 0x40a0eec2f503ba 0xc40728075001a 0x34252843880eb) (w 0x38c27287e706de 0x19a430f884901ca 0x28bc14a886f0062 0xdf2081c0b70296)))) (q (q (q (w 0x13943f3800d01fe 0x212407281391086 0x2dc0a5861f0c5e 0x12942c484ce801b) (w 0x17e419a825101fe 0x26c30b86190cb2 0xdc400780770876 0x9c40a580e501c6)) (q (w 0xdb41178834801f 0x1f9c07f8013094a 0x1b2c09c884309ca 0x3c30e86210c4e) (w 0x23f42e3829704e2 0x40c00687030cd2 0x1d12006c14b016e 0x1e12007c7b3056a))) (q (q (w 0x154449e4077829a 0xd144d2856a8137 0x3965cf877e81c7 0x28da081c6c10dcd) (w 0xbfc38a413992e2 0x19dc452414b8a56 0x8be5998670829b 0xf841e583a30c1d)) (q (w 0x371a128c56b0d3e 0x15c2138c2131592 0xbd610e88590dde 0xbfe0328349079d) (w 0xcd63cd81010f09 0x20a43f68065018d 0x66411240c7906e 0x17c441982e905d6))))) (q (q (q (q (w 0xd7c28943498eda 0x16640b641918322 0x546375815086bf 0xdfa1b7c66114a5) (w 0x182c53a823510c2 0x289437c846708d2 0xad42f6423587f2 0xca60a0832886e3)) (q (w 0x267431c437d979a 0xe8e33f84b886ff 0x17b4290817706a1 0xa5c03f83cd0796) (w 0x22543968737052a 0x1a7c15a88d7016e 0x113431c866b0ad6 0x11a41ef873b1666))) (q (q (w 0x13141d184f1144a 0xdf43928bcd0972 0x14c39381410e42 0xf601e800886a3) (w 0x22521bec46b06a1 0x22521d1c6811ab6 0x5bc14c43b19922 0x180463e83b0879b)) (q (w 0x6e40d9817102ee 0x18e432981fb03fa 0x6e657c88128367 0x15ea01ec0cb0079) (w 0x5b2065c35106fa 0xd42015c0cf0056 0xf61be829d007a 0xac69981e71249)))) (q (q (q (w 0x3bc0d5832a8763 0xf8602a846e879f 0xec401e83cf02da 0xd440a08129025e) (w 0xec6065837d053a 0xa741d8804114a9 0xf4077814106fa 0x5041d8830d0056)) (q (w 0x32c1be829d06a2 0xf3e426829c8763 0xf4016804101dd 0x504186802b005b) (w 0x32c1be829d06a2 0xf3c1f0802a807b 0xec401e8129025e 0xdf414e83510282))) (q (q (w 0x504016403d8196 0x3514401402d86a2 0xf6c00e80ee8083 0x1043f080cf06b6) (w 0xac10982330e6e 0xdf401e81410196 0xc341988351005a 0xa74065802d0056)) (q (w 0x761be83510282 0x5b2015c47106a1 0xbcc13c402d81be 0x32c016403d8b5a) (w 0xb61a8837d053a 0x4cc098811909f1 0x1745998b151622 0x32b4155803c8083)))))) (q (q (q (q (q (w 0x7f438c87290366 0x10431c865303f6 0x1cec10981ad034a 0x16ec04e82630666) (w 0x14c39380cb0156 0x262c00e80990056 0x202c392837d053a 0x760a08351005a)) (q (w 0x1e32015c9e90f95 0x7459d402d80ee 0x1c3200ec01d108e 0xc6c222403d85de) (w 0x16c427c404194a6 0x211c0ac88ac80ef 0x2762d185c08133 0x18e2055c3af0b85))) (q (q (w 0x33e10e80cb90b2 0x37e0d281ad0a21 0x1f9a08cc2b30b85 0x4a6631845306d2) (w 0x19ac02e88750531 0x2442097c6390ce2 0x54189413381f6 0xe456a41b38026)) (q (w 0x1b1c3e04233806e 0x1c92131c75f0f36 0x21cc39241838306 0xa761778b0a84f3) (w 0x29a2186ca9b0f91 0xc9a03ac69300ea 0xc94392431b8426 0xcc6341814e864b)))) (q (q (q (w 0x2dda1a8c7ef0b8d 0xd44315437d8202 0xd043d943518a2a 0xd5422843af8f92) (w 0xd563f786670d5a 0xec656e855b1601 0x543618c4b1011 0x114448886710062)) (q (w 0xf3e56d856b0d5e 0xda41a786871411 0x1b0c40486af12f2 0x1284361434f8ad6) (w 0xf866a2880886d3 0x1c920f7c52f03dd 0xe407143f1959a 0x113c1c480610276))) (q (q (w 0x1ab434e898507ca 0x1b0c40480c30c62 0x2adc31c87190bc6 0x5bc52c4389868a) (w 0x1fc43e043e5825e 0xe3607a838c8803 0x270435683550619 0x15cc55e430d8d5a)) (q (w 0x171c4008b0e8813 0x314542441d8a2a 0x59e1158166884b 0x1c943ef88590e55) (w 0xd043bc422b8c72 0x10be3498c7a885b 0x1f3421cc2ef0615 0x11062d785e88877))))) (q (q (q (q (w 0x29a2224cc9b0c8d 0x854535444b92be 0xbbc541864e889f 0x2b0456144518e52) (w 0xf8e30383e288b3 0x125e0ff84cd03f9 0xf0630783c10921 0x2444252c0b115f5)) (q (w 0x12ee59687708973 0x1dea1a4c2470691 0x70c0c044bf88ea 0x18fc29285a505d2) (w 0x17f436f86911586 0x86400b86070bf2 0x12ee25d878c8387 0x1c9a266c58f0801))) (q (q (w 0x2c457d85630692 0x19ac39d872b0e4a 0x2a1431c812b0cfa 0xd263948101073e) (w 0x1e943c182ef11f5 0xd2637f8348899f 0x43528ce10831 0x82426b883b0866)) (q (w 0x1943928afb0716 0x2a142648ccb0162 0x18bc41b87290202 0xd2467f856b1106) (w 0x1cfa1a4c7310dfe 0x1fb4314885513e2 0x135e0cc84488833 0x1dd220cc4a50831)))) (q (q (q (w 0x1e5c3c387b308ea 0x1e5418a890688eb 0xd261a4872c894b 0x286c20cc4190e49) (w 0x144664c88ca89f3 0x84c43b8b8b0cf1 0x1a142df83270162 0x163c3c64525831a)) (q (w 0x1ca427c872a8a67 0x269c1d6857c89f3 0x11bc109851511f2 0x1d0419385c708ca) (w 0x1b1400686850fde 0x362c781530d96 0x24fc0a9c3ad13a5 0x343c683f91266))) (q (q (w 0x1e143ca8771062a 0x101c50b8972801b 0xe541c1805d0d6a 0x228c43083db0a4e) (w 0x2c41ae43ad86b2 0x11bc20f840b12e6 0xd761d683f311f2 0x17420582131189)) (q (w 0xfe4230846b1b46 0x134a1aec10106ba 0x129c20383df0122 0x4043ce8949075a) (w 0x29e41a884e08123 0x11ac49f87210816 0x1dcc3d2809107f2 0x174c1ac800d06ba)))))))) (q (q (q (q (q (q (q (w 0x180a006c4f90692 0xc9c4c18d410342 0x1a1433587ef05f6 0x1b1444080fb0b5a) (w 0x129c5b783b50d96 0x1e54397878d0a66 0x24fc0a988ca8123 0x216c457415387f2)) (q (w 0x1aa42ea435197ba 0xd4461087411992 0x2441fc8153067e 0x1e543b88315018a) (w 0x1cbc1a485d30f0a 0x1094393409189f2 0x3404884f90e5e 0x5bc02e88e2801b))) (q (q (w 0x1cc2048c51307b6 0x5bc20e400d801a 0x320a9cb0514ba 0x12e4392400d8dfe) (w 0x1cda1a8c12b0693 0x884674435d801a 0x132425c8d3e875b 0xeb21dac7290202)) (q (w 0x1c9c13485f105d6 0xbac0dd883c875b 0x136410e82b9083b 0x1a143298725103e) (w 0xa2427e86390972 0x3439d87370202 0x1cca20fc7310e52 0x1cec29f84d38ad2)))) (q (q (q (w 0x21ba26cc41f06ba 0x1c9c23582471116 0x1cbc4bd872689c3 0x1ca4080853f09c2) (w 0x136639884d9083e 0x15ac35182090e59 0x1ca400e872f081e 0x1362104c73109b2)) (q (w 0x56442344e1905a 0x824293c18709f3 0x27ba104c4d909c2 0x1cbc29f8c1f11a6) (w 0x1ca43938247003a 0x1cbc1048727018a 0x6e2104c4d9003a 0x1cba0dcc4c900ba))) (q (q (w 0x2a1402e80c508c2 0x82439544d98992 0xed61da87308413 0x1fdc32380c11481) (w 0x87c110883b187a 0x17c43b68a290716 0x1a143ca8771062a 0x18e431888370cd6)) (q (w 0x1941d6873a89c3 0x18c441b84e10992 0xed4398872d0c72 0xd7610484fd06ba) (w 0x2e021d6c5690ef5 0xdf445f80b100da 0xde439287cd06b2 0x1b45b9872e80db))))) (q (q (q (q (w 0xd74104800d0f9a 0x1b63948101083e 0x1e0c264859d1509 0x134c0dc8ab48413) (w 0x1a444fa8aa88373 0x27f425183ed017e 0xaec3618809150a 0xdf6080887b0572)) (q (w 0x1cbc1be84250759 0xd7403682090372 0x1c9a036c729083e 0xd74394806d09b2) (w 0x1b63958731083e 0x2874503860d1319 0x40439682ef0fb2 0x33fc37186390d0a))) (q (q (w 0x1ca439b873b09fa 0x1b2006c731001a 0x340368099105a 0x1824339400d8e56) (w 0x90c160806d856e 0x216c259870c8373 0x11642f042098eae 0x28b21aec06318fa)) (q (w 0x1a44488807d0b4a 0x18043048c7d0bf2 0x18c02f82eb0de6 0xae415d83eb07da) (w 0x271c0678a4319fe 0xfa44e3437d95ee 0xba41108448875b 0xdc0ff43b585d6)))) (q (q (q (w 0x88469640378302 0xfae6958671043e 0x1c1a20fc067019d 0x3141aa4425818a) (w 0x1d5466a842486ab 0x11261248cea884b 0x1e3222cc2b115e9 0x354a104c7950412)) (q (w 0x84c60287250e1a 0x216c31c87eb0c22 0x133a259c4a10947 0x184466a80f30e1a) (w 0x82442d863915ea 0x1e32104c4b30942 0x316447144b389ca 0x1b0432984b309ca))) (q (q (w 0x5bc392839f0c72 0x13ec2968a13108a 0x1f4406283c28967 0x139425f44cf8f06) (w 0x19f43608475099e 0x12cc39784a5073e 0x1f32259c4fb06ae 0x1c2c27287d1141e)) (q (w 0x1304259839f0d82 0x826250800d0412 0x824016803d05ad 0x1174152403d8942) (w 0x227402588ee8413 0x12c02280708097 0x62c0788209093e 0x13ec0c884b91446)))))) (q (q (q (q (q (w 0xb5e00b86708323 0x92c1ae8c7d16a6 0x2b044868a071586 0x19f40dd82ef0bc2) (w 0x1944025424b873e 0x8243d5849f0706 0x6340c880f1067e 0x92c39284b91446)) (q (w 0x3401e84fb0e76 0x19ca01ec56b0d3e 0xf0c07e81351346 0x1b043d987d106a2) (w 0x6462b5862f073e 0x1c94511862d06c1 0xf439781910496 0x289a01ec72909f6))) (q (q (w 0xf41ab852d06e6 0x91c2af403d89f6 0x6463ca87830ed2 0x67c15481b70449) (w 0xbbc12a869b121a 0x1e543c182471a56 0xe7c33e84750ac6 0xaec112424b807a)) (q (w 0x168c12a8ac11112 0x3f407c81c286af 0x1934471812b04a2 0x19f4268835700ce) (w 0x194c1cf870b0d82 0x129425f85e10c72 0x158c27e84750496 0xf601e839f0cfa)))) (q (q (q (w 0x87408187f503f5 0x1f443ed88f700ce 0x1e42081c7250f66 0x92e3c3878d075a) (w 0x3e410e81c311c5 0x134440c825101fa 0x13f403383510c9a 0xe7c36086390ca6)) (q (w 0x70c1be87ae8387 0x1f3462c80ce8387 0x1c94081824b0386 0x40e01e84fb0812) (w 0x18f463e812b0c8d 0xba406081990c02 0x1db41648b0f05d6 0x1dfc1c780e50be2))) (q (q (w 0x199c1cf867d0f5e 0x13f42f980e58e32 0xc9c12383b48387 0x2fec3ba89690e3e) (w 0x199c1cf867d0386 0x70e27e80e50e32 0x17c412383b50ed9 0x70c3bd887b1452)) (q (w 0x199c39d872901ca 0x40c1cf87190cfa 0xf641684fd007a 0x170c587819d0c8d) (w 0x1ce4339864318e2 0x39612385a31112 0x1c6433389b70ee6 0xe7c36086fd0e16))))) (q (q (q (q (w 0x13f43c287a50f2e 0xf6416803d0f3a 0x32c462886410301 0xdb431b410380c6) (w 0x241c25785c10576 0x1b0c40483a50b46 0x1bf42b184fd0f1a 0x34c004419d873e)) (q (w 0x1faa069ca8d0076 0x127a081c8190206 0x2d4419f80f101ce 0x1abc01d8a230972) (w 0x34ec5a940e78ad6 0x6ec15d82b90206 0x2b6c06182550207 0x1c94048833f1466))) (q (q (w 0x13941ef84a101ce 0x194c34284fd1012 0x1abc1cf86c10c72 0x1cec0ce82890ad6) (w 0x13ec01e80d30e5e 0x270a048c733001a 0x1ffc46b81d90b4e 0xc5440485f10eda)) (q (w 0x34e27e878d0ee2 0x39e39382b102a5 0x1cbc0a9c3550e4d 0x34c38c84fb01ce) (w 0x1cec31c86850122 0x1ca2048c03d0ac6 0x8745218273083a 0x102439b872515ee)))) (q (q (q (w 0x18e432984fd0512 0x39e27d809101a7 0x39c39d81530e31 0x13ec0488a930e5e) (w 0x2cd4004403d807a 0x2a044764091831a 0x23e047835908de 0xf6395882d0079)) (q (w 0x3cc176828d0e1d 0x32073c39f0cfa 0x4f201ec03d0b9a 0x179c0bf41538182) (w 0x884300863d068e 0xe7c33e8321043e 0x24420cec56b0d5e 0x22a20e1c671196e))) (q (q (w 0xa62125c1c30182 0x2d43264251859a 0x301413887250c0a 0x1d4c4a085e10426) (w 0x3f407c87691842 0x1e543d9835101e6 0x128a05ac39f0cfa 0x3401e84a1097a)) (q (w 0x2894277895284e3 0x1bf433e846b0e42 0x83c39242cd873e 0x272107c05d1726) (w 0x1454176c39f0dfa 0x2df413882cd1356 0x2d601e84fb016a 0x9c63d9841f0fb5))))))) (q (q (q (q (q (w 0xb363c88d5b019d 0x19f409e835d1221 0xc862b5862f073e 0x238a1a3c9cd0a6d) (w 0x3e412a8103002e 0xb3419083470276 0x2d4204872504e2 0x18e433e862f0ca6)) (q (w 0xa2427e839f0ad6 0x342e689b709f6 0x356c10e81fc816b 0x6ec18e41038f22) (w 0x194c08184970262 0x15cc2a041038c72 0x1c94081827182de 0x238a081c4fb0812))) (q (q (w 0x40c5a1878504e2 0x102431c87250ca6 0x173405a84fb0dfe 0xec04840b5801a) (w 0x2d400684fb151a 0x262428a809c8207 0x1bc547409d8dfa 0x1cea138c03b0726)) (q (w 0x40c138839f013a 0x2d427d8a8d07f2 0x34a04ec00d007a 0x2764db809d09f6) (w 0x12f427883df1239 0x50437f8737030e 0x1c944db839f0dd2 0x13ec04e86ff0812)))) (q (q (q (w 0x342e6800d007a 0x1784177844e813b 0x33540738726816b 0x216c04e8af5062a) (w 0x2444224878681a7 0x46c22287f70ce2 0x3084205888b0207 0x3424480d30e4e)) (q (w 0x642069c09d007a 0x1cba08dc85b13d6 0x3140c8c88b08d6 0x1cec158810304e3) (w 0x1844466811b0e4e 0x34c1cf86390cfa 0x27401e800d0912 0x2aa2069c00d0b9a))) (q (q (w 0x157c49c826d00f6 0x1fac66a819f01e6 0x15ac317885b15ea 0x1caa08dc6390c22) (w 0x188403a40d381a6 0x3084382862b0e82 0xbf42e28355018a 0x219c2d1872f10b6)) (q (w 0x12243ca8315011e 0x3439383f909f6 0x1d604e803d01a6 0x222c14a88690931) (w 0x3cc4be408f8816 0x1cbc1ea8425067e 0x23c23d846b0726 0x1d412383f910b6))))) (q (q (w 0xf4069800d0e4e 0x222c383408f813a 0x1d40478c210816 0x1d604e803d0e4e) (w 0x1292047c09d0e4d 0x186c16442cd813a 0x1cbc04780c5059a 0x34c27d80751526)) (q (w 0x36395800d0b9a 0x1cb439b82ef0339 0x1ca411f801d0e5e 0x1c643fb8667189e) (w 0x1bfc30d80c509fa 0x3400e872f0e4e 0x3445684f9013a 0x6c72b007a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,136354945564858),(7,9150512885651294593079),(14,1761313),(15,136903090692231),(19,968387731620216967),(21,1035951072483262497),(22,1008911882129981473),(27,50184320121860138040179832348880232454),(29,14698537099),(31,15906488491),(32,34759015656392787813941270),(33,71333560143779537324466315),(35,11437499269896189689875),(37,69822956298608908667502734),(38,61057284826165919385501835),(39,136901748514982),(41,1581239),(43,1117019163707097185),(45,47832447057934),(54,7139648364731692623850642025480217),(59,9187514493733734596722),(69,102265050628118),(72,69822329095795203130835059),(73,1040449725315375251),(74,950359589014364275),(76,123708951232545),(77,62128514523178),(80,64987621918987124745617555),(82,544758000112454044295042850954),(84,1941675),(85,7708246677015707570782534862602296),(86,9187564036076602826866),(89,113252851990550),(90,1072090530805340806644345684000),(93,11437526309087280939033),(99,5800994477726347653479185850236946),(100,968389382498607239),(101,292760367212527630),(103,508942495175147534),(108,8486484122404553154610),(109,117659959230615),(110,13577312604388663763017),(111,127006882013353),(113,463918595677175822),(114,4237653430892987149470515700760331115393638432),(115,292766415063351325),(116,113261374816278),(117,132505379897520),(118,9002857884217955852441),(123,14021083914119762370589),(129,4178636939501439845161301023391766),(133,100065155407904),(137,1121528813870080169),(138,9150422813657874776121),(139,123709286916303),(140,13872496542763148828713),(141,614076294787898654868755669024),(143,1035928528602734689),(144,8486434621845811880075),(145,1693419988063158328),(146,9150670554527729844392),(147,123709890977825),(148,1010265470147006238399377178646),(149,43433863675930),(151,56221507594033043469500438),(153,50029926727699),(155,117659958247438),(156,1121528813870309552),(157,157232310468622),(158,157232310435854),(159,1288072925882269703),(161,927827295346475041),(163,72845123255674645127725195),(165,1121528813869990003),(166,129362183934674533876162586),(167,96722588789153246367678496),(168,72543814300120751296151649),(169,1288059732145324039),(170,123158188458017),(171,940945658153457409727711248441),(172,123708950945945),(175,1013416029835419671),(176,119859249938454),(178,222104838832168),(179,8892366574258851537069),(185,31131758528153741401669642),(193,8892172917275247042606),(195,12282200097),(196,554663031141388825653586690108),(197,824254950284402785),(200,123700829937687),(201,66528238559257),(215,3506368),(217,63228830932999),(220,32154374222537783313421452488313937703513482395680),(224,7342474940275581871033313390575622),(225,1842015682263515158),(227,981884784526180375),(229,13208413755560453529638),(230,7464223873909382567510261274902572),(235,157240297381920),(238,14020939676883748233242),(239,1918673076490464280591),(240,1040455770481967273),(241,343),(244,1121528813870252205),(245,9187564043226314096814),(246,981897980947316763),(247,103371644061222677013782550),(252,517967839324946511),(257,113812741693455),(258,97317987409966),(260,968389931717550246),(261,777484681836057353645084598322),(263,614091105974057025376055853071),(267,2292058378761886241077369967296518),(273,4169401060404111040544),(274,4132304886632685076520),(277,1080969475362390030),(279,113252852039702),(281,6576889867),(282,8892344071655555342496),(284,9150566894760553275417),(293,15089792469104259760138),(295,34456378341592113434738703),(296,93693927983656080322551830),(298,1441187618846343200),(299,100617462112370),(301,74962293196215708481609896),(303,10552519497145680920590),(304,100617327632498),(305,8265123235304231878704),(306,819754100241612915),(307,13825630351),(308,1116992767508578336),(312,15099944983),(315,517963990765641781),(316,1121523314097201198),(317,8855446081557708406826),(326,2213875032562933694490),(334,292766415063351321),(351,7896138809287613046923),(352,36269877760486248263516184),(353,36270136028414079079350296),(355,6491138615640113003696900110884896),(360,1414163272303001611),(362,96767157788718),(363,21442624339975),(374,8121114728),(376,11585073224685896048666),(378,34155991687204313244106766),(379,63229167198250),(383,1504258905692782599),(385,1121528812326477993),(389,4427732050174582161440),(390,8539508527291192037313336679260182),(391,1288115259294613518),(392,968387731083411591),(393,63228831383590),(394,9150449853955188408377),(397,1441249191900151840),(401,614090802119094909275252056096),(402,9150666051479267237934),(403,1441187618644951072),(404,106114617417761),(408,106696226800973937059004448),(410,981890284365807643),(416,63228026216527),(420,1040432122323795994),(423,34760380886610822994444320),(424,1040432124538388506),(425,63228898762790),(431,123156846411809),(433,8486470663288824971407),(436,14831853600),(439,7121163851618144673818),(440,544997684231462937),(442,121509995208846),(443,1747463180235702304),(444,74962256072979098611605536),(447,30239925518358),(448,19647258394225192691040270),(450,225331384349031170059056332806),(452,4243215061046969098272),(454,3394610782210772672534),(455,9150666030035837517881),(456,12175256457150223441930),(459,100616522227758),(460,981820456854478880),(461,886434588225968631786351575087),(463,413),(464,886437612163876186140134916160),(465,62266542416893019322269718),(469,932347389729431687),(471,9150566958536456036439),(472,36574249231378683204739104),(473,886434588447329560670866243631),(476,842272647932960801),(478,1121499123834781831),(480,856683827031219585549185794063),(481,436896997912608790),(482,11585483122077887742002),(484,1504252308690165830),(485,1504246261309063182),(486,1396207697397170198),(487,53332152680470),(488,132506252214305),(496,1080987069696450592),(497,34155253821952659124469766),(498,314458462066773806812717937445901841989654),(499,4464621016031213133857),(501,34155069282443335357956118),(504,1085462629361762350),(507,12618694466427324948502),(509,4462672394016633341968360865579150),(510,132506252378321),(512,1008926175781453851),(513,8855446074959296151584),(514,1013430876330262681),(517,1116998272919207993),(518,62126366842927),(524,69822218000939116713590816),(525,1378133375638200343),(527,508950192964624416),(528,127007486173239),(529,117112149532786),(532,118211661160562),(533,981902380739747955),(534,8043600134497303650358),(535,7018421890460007251477009539530778),(536,8043748803866770071667),(539,2398324453952643661847),(540,4427732050174582153248),(541,594278923130612992014096490528),(543,72846304045475188767637681),(544,297140067983800868063471394868),(549,3209985700643714891790),(552,981886985629605920),(553,188022327394326),(554,1540278906820018198),(556,544971293066715168),(557,9187523502031762809013),(560,1040455223410811022),(566,69823804979453883109982376),(567,14430077081),(573,15101165721),(575,16711778457),(576,136354475983053),(577,8523364152535823220878),(582,1008911880117026877),(583,12765664862997775097882),(584,1558296054712582170),(585,1558295504352788506),(587,91282754655765151248334862),(588,1441187618913452064),(589,8597218666330316988586),(594,9150449853955188875322),(597,63779258458189),(602,792356586586645258786186911776),(603,123313975794438577060413468),(605,554653359365487157242400866327),(608,121510733349021),(609,123709890822301),(610,1013428127551463581),(611,123160135155913),(612,50031738748942),(613,792727003308638254),(614,106393737249319368708587547),(618,4243165518152533065754),(619,51509653781110971594074648733632790567),(621,10551929466763308433433),(622,1013430326641827997),(623,10469515297),(625,72846303995931744575815833),(626,193520556802080),(627,1585390228767113248),(628,1085495067505451150),(629,104580127140965141401460814),(630,8486484176278274039822),(636,1013423728498024481),(637,1859699),(639,517946396431999002),(641,1612416766616059942),(642,9150666030031340830780),(646,8892371099300633370793),(647,36573216069578322816008206),(648,995415378376646854),(651,1693419987928932408),(654,1693419988130259017),(655,13208413748962376736809),(658,8782855341994136350596272881074208),(659,1013423728498237473),(660,297139463225581012236298698758),(663,63228026216470),(666,119857237057595),(668,83571004416057),(669,1121528813870391469),(672,9150666051479267508390),(673,8486430078658799058986),(675,131953878032431),(678,4243165518150721036314),(684,104584702257691367991533587),(688,1121520016166494365),(691,1085497268072366281),(693,428),(694,1657386792527921200),(695,108208048432992958997258247),(698,47832447057946),(700,111230030769504917283151920),(706,13355960679953819361322),(707,932341891634405515),(713,16443531378),(714,113813212414094),(715,134705409581170),(716,15033868321),(717,15235178610),(719,463901001410535466),(725,837770147750289523),(728,136905641074802),(729,136905640812658),(731,136355885252723),(732,134704402956403),(736,206716307144808),(737,1693419988130267192),(738,206716307144760),(742,1794162),(743,8265069139327850340378),(745,14631256179),(748,487304290122605574295806762269036482232358),(749,208914994790460),(750,208914994659388),(752,35738087718944),(753,424),(754,66528171884636),(756,36271943845365948663365680),(757,59379802447931),(758,66528037625912),(759,1612345298024603689),(760,544971292731113504),(761,62128917176352),(762,12618554831199376433222),(763,53332488495136),(764,213856219643910),(765,8486466158039661658246),(766,216055242899462),(767,218254266155014),(768,213308745809960),(770,222652312666118),(771,224851335921670),(772,224853617901608),(775,53332488618016),(776,3547451),(777,65894353303307921782210586),(785,19646963250823611354791942),(786,66498447197157976790245524),(791,3514655),(792,3547423),(793,9150670554526656102568),(794,220455571390504),(796,432),(797,106114953126063),(798,3186983),(802,17531343052985563827470346),(804,981890282352754721),(805,7600896313664087523350),(806,43433863675926),(807,824191721117319194),(809,3547439),(812,3186995),(815,3350835),(817,3383607),(819,3449143),(821,3547447),(822,136904768397426),(823,869290946961080477),(824,2147663886),(825,1837662168523857952),(826,4280162589091381649437),(829,1121528813870358728),(834,3547457),(837,3285329),(838,222657614946376),(841,1288077325875019802),(844,4169401053257620783118),(845,32989308665903),(847,3514703),(848,64685206127272410331078795),(849,3514715),(853,74961887183172657987985472),(855,3514711),(856,118209782390931),(857,1288061931168702478),(859,16711950360),(860,32989308665882),(861,1085494516071653490),(862,32438948847642),(863,6510305312),(865,6510313504),(868,5839044663),(870,53332421509152),(871,1085491219952566425),(873,132503030833198),(874,911198831170329078187952701488),(875,3449191),(876,3481959),(878,391858249705635854),(880,544998783407841367),(881,3416427),(882,3481963),(883,1585329197751590944),(885,123159933321309),(886,103915594293390),(888,69823509831548701609443443),(889,3416435),(890,3449203),(891,7674777839162485899286),(893,9150670554527931392200),(895,16174809121),(896,9150670554527931400392),(902,66528171753532),(904,544751652661609759083395711116),(905,616567892894593469984590274702),(906,132506721845420),(908,420),(909,463901001343385614),(910,517970588104056911),(924,32439284416559),(927,1414180315135959090),(931,117659959230487),(936,106115489857585),(942,119861130453107),(945,1117015867520909405),(947,11437526317883373985814),(949,136904297685025),(950,11806461178467179749408),(951,819740904289173527),(960,968374537145081902),(964,7785554012),(969,131956428611680),(977,8855419053355559501905),(979,916145150349553544317935140914),(984,1035951067315855456),(986,7261716725888061932480330596040783),(990,869290946088640665),(995,127005875298350),(999,25994783138088232987738118),(1002,106114617417881),(1006,123158188490785),(1007,131954280636463),(1010,1013423729370464327),(1013,35738154827808),(1017,1630427864644411439),(1019,30790016974870),(1020,1693419988130340967),(1021,1035947773545725979),(1022,53330273779741),(1026,28110587807869520008265734),(1027,9150666030035837542512),(1028,6510215200),(1029,106114617516192),(1030,66528239034471),(1032,9150666051479267770566),(1033,1040449725315334286),(1034,116562125701262),(1035,7584153680),(1037,11142297321521979711530),(1038,15436669079),(1039,11806425149669892284448),(1040,96723215973969593341706272),(1041,544983387359035417),(1042,47834259308566),(1043,12282380311),(1045,1360119526280519694),(1046,15033958433),(1047,136355885195379),(1048,34456378341592113233592338),(1049,11437526296992653131814),(1050,34456525915544701768908806),(1051,1288079526508888075),(1052,132504104632480),(1053,50032745381907),(1055,289712425718690018831466881034),(1056,72846340956976084891861126),(1057,1288082823433101326),(1058,1044962122311065775),(1059,12886147105),(1060,3514721),(1061,1859771),(1063,102814874558598),(1064,157786428891168),(1065,65893541421349664530628668),(1066,3416379),(1067,100061396860954),(1068,15975173128199684227086),(1069,105565599793213),(1070,3099395317540793450536),(1071,1013431426891784399),(1072,1040449725382910154),(1073,3481903),(1074,416),(1077,7584055356),(1078,8523382168583599734931),(1080,132506654736553),(1084,3416445),(1085,9150593972441799458873),(1086,213310893555784),(1087,842267148361449518),(1089,3416411),(1090,1040455773166362759),(1091,118210050842771),(1092,208914994389037),(1093,10200997911),(1095,123708011454492),(1096,68009899709672679297040544),(1097,157240296472590),(1098,1745010702),(1099,35737349390365),(1100,1085468127255666827),(1101,8855473083357954695207),(1102,1040432130981970062),(1103,32989308641306),(1104,63229502742570),(1107,864793938631483456),(1109,13208413754460270542886),(1110,12886179873),(1112,1008926173768187931),(1113,932347939015483531),(1114,4464621023177971605563),(1115,869290946961080462),(1116,1581110),(1117,1035930179346415643),(1118,16174882992),(1121,8043645190834743615543),(1122,2398328957551801221134),(1123,50583642456090),(1124,981898531508961418),(1127,9150670554525783654568),(1130,1117005965138223182),(1131,8121024568),(1132,8043748803868984664179),(1133,17833685210871661313736710),(1134,1918659564040838266886),(1135,1918673076490464280582),(1136,32438948806682),(1137,1360119526213337102),(1138,100616656707630),(1139,113811198722191),(1140,1013430876330533017),(1141,1666398390298755122),(1142,69823804902845401987997718),(1143,837765749099577482),(1144,103916399558813),(1145,7932924208295196278922),(1146,981886985562406939),(1147,1116994973847191595),(1148,132505379938511),(1151,13208332681418425950255),(1152,128104447197230),(1153,2066283061724913516558),(1154,96218677321870),(1155,8121114680),(1156,1103481976277581939),(1157,1630366293939535914),(1158,35738087735338),(1160,2147696662),(1161,208914793332796),(1162,118209782112370),(1163,1040432130646196270),(1164,1013428127551553686),(1165,8486470663288824971398),(1166,1657386790648553519),(1169,123709890977992),(1171,118211594215559),(1172,74961702814824861019668632),(1173,963884132261617799),(1175,131954281717937),(1176,9150670557827942711496),(1178,981898531509198990),(1179,16711950540),(1181,1035933475129811008),(1186,136353804820632),(1187,127005875388462),(1189,123709823721632),(1190,13826056343),(1191,15089945594789722652704),(1192,9187564043226314039467),(1195,9187559539073843781747),(1196,63779392733266),(1197,8121131123),(1198,1080930438875078768),(1200,1441187618644819997),(1202,199019188731978),(1203,1121528813870252208),(1204,5030631855191235327246594361122848),(1205,127006881923187),(1207,119857237205024),(1208,1121528813870227632),(1209,1040449725517127830),(1211,114363102093451),(1215,1085494518957400233),(1216,292766415063482415),(1217,1396163716999209010),(1219,1035930176594927674),(1221,106115422724249),(1222,7785553980),(1223,136904701190259),(1224,11142297323721472737327),(1225,1288079524898250777),(1226,100952906816085069752877070),(1227,72542412189929220768890995),(1228,355820107911782432),(1229,123708011675801),(1231,596756620472197869228625821872),(1232,97318255845422),(1233,15090724729618744590346),(1236,113809051148334),(1237,8560329705974331457736),(1238,1040455772629491847),(1239,108203325485551235314933807),(1240,1085491215791038497),(1242,1558296054712582203),(1243,1499200),(1244,891425031574052344718489616454),(1245,1085473624813707417),(1246,123709354016928),(1247,98416425255046),(1250,819721656997380128),(1252,75264524642109966758838415),(1253,109416642148230388211515466),(1254,508942495980576800),(1255,4206317070394803175430),(1256,111834788980404120722473010),(1258,1040445322906222615),(1259,932341341542989970),(1260,1585386926071619616),(1261,63228831416362),(1262,981902925864427635),(1263,26391433527334),(1264,106114684551229),(1265,1035913683047817277),(1266,9187559539073776672883),(1267,837760799686606894),(1269,66528171925564),(1270,97311141593120),(1271,13651707627107141738546),(1273,463901001410535438),(1275,842273747377504394),(1276,75264524642109967228846280),(1277,190221619183645),(1279,119850727112726),(1280,13355960685452182904911),(1281,208914994831452),(1282,9187564032779745616045),(1283,32989308600346),(1285,199018182058061),(1286,614086269606646240061766762648),(1287,1711434386572714076),(1288,30829305680793252013359110),(1290,35737886392352),(1291,118207768879242),(1292,1085491220020101280),(1294,11806461204855794393129),(1296,132506990280785),(1297,1040455772025577647),(1299,132506654998729),(1300,4464621008333423632416),(1301,106114751733806),(1304,8560329705972183711912),(1305,1540294300318351379),(1306,9187564032779745624237),(1307,16711868620),(1308,1121523315976560841),(1309,1044962122311319758),(1311,1441187618846277664),(1313,508942496047685664),(1314,842273746773524627),(1315,9187564043226247192749),(1316,10403111055),(1317,842273747645841542),(1318,842273747646120104),(1319,896338109720951423425948680234),(1320,16175128777),(1321,517946946456313882),(1323,6863013053119621095596),(1325,34758646685478119228637190),(1326,1044962122311327951),(1327,1035945575999725770),(1328,9187564044322335940742),(1329,569518312461471699435135221875),(1330,74962293182698311858643142),(1331,123708011454488),(1332,1288077325875019790),(1334,120409073868934),(1335,75264487744096227869229171),(1336,936862531476611143),(1337,111230362982079015997546604),(1339,127006881923177),(1340,132506722107595),(1341,1121528813870309583),(1342,193528677015584),(1343,1121528812595175628),(1345,14630215707),(1346,50031738748950),(1347,17531416866987303042629638),(1348,2877899250978160459782),(1349,544759813907237043329574289551),(1351,1085491219147604110),(1352,119860928594035),(1353,9150666051479267893455),(1354,100067437764751),(1355,136905574113449),(1356,66498447071048940483936394),(1358,12322934001327489499150),(1359,517964540790104090),(1360,1085468127255675049),(1363,517946396431958042),(1365,1121528813870399686),(1366,93468018196519),(1368,136904768389235),(1369,131953543487662),(1371,56630687948822),(1372,968387732626915470),(1373,968387729405624455),(1375,224854087524358),(1376,1441218405574549536),(1377,1747432393037717551),(1378,222657211752454),(1379,50029926785038),(1380,1819489987075645487),(1381,819740898450972726),(1383,932356186829086859),(1384,8486322025257252274310),(1385,896312544523829383),(1386,6577274922),(1388,1288072927291588630),(1389,5839044630),(1392,1121528813870030962),(1393,106115557187752),(1394,8486322022506594091054),(1395,1121519466946756632),(1396,8265109719003764891705),(1397,15975704609030874193934),(1398,63779392602162),(1399,132504104591520),(1400,9150670557827942441133),(1401,1035927973074952234),(1402,35738154893344),(1403,508942495779250208),(1405,127005875363990),(1406,69823804979453883109982342),(1407,50033080901658),(1409,113647919167146770964578360),(1410,1040455773166624934),(1411,968382784086392978),(1412,8855446083207043825806),(1414,377),(1415,11437499272096421175334),(1417,8486484121854327513130),(1419,1396163716932059174),(1420,127008760782983),(1421,12482781245),(1422,132505044328590),(1423,1121528813870399654),(1424,11437499287489785290790),(1425,66497856869814173953056908),(1426,1121520017039024288),(1427,121510666264714),(1428,1049465171377447046),(1429,50031738667022),(1431,126458200121478),(1432,1666395641519857714),(1433,13824811023),(1436,188022327492663),(1438,8855477611153751400601),(1439,96768768434215),(1440,12987016787981905813536),(1442,56826413423925238221193362),(1443,6287836686234260446678971253407754),(1444,8523413693231168536710),(1445,127008760971335),(1446,102815948431406),(1447,1085495068646342832),(1449,19647221518751443781468178),(1450,9187564042676491477199),(1451,132503030800430),(1452,517949695235383321),(1453,869298643676692637),(1454,8302021235300099137689),(1455,56826413423925238221193367),(1456,1035927977571672118),(1457,106115422920864),(1458,842269348727054478),(1459,58337570675922776699854991),(1460,1414234190802993194),(1461,1040455770549117063),(1462,127558852501670),(1464,72844680538322124993282214),(1466,1121530463741853863),(1469,13577348635934797389872),(1470,132506655137993),(1471,1121528814205984944),(1473,1630362445313171503),(1474,1121523315976298665),(1476,14020534422193027555388),(1478,8486466158038588162219),(1479,132504104607790),(1481,1085491219280551951),(1484,981898531710288010),(1485,136905372336297),(1486,837769596718465051),(1489,927841582420713487),(1490,123159665287320),(1496,93469629595694),(1500,8523413690482456576143),(1505,199019188731946),(1506,1044962122311065646),(1507,96768432914478),(1509,132503232192558),(1510,10470228001),(1511,136904768463029),(1517,927838292006977687),(1518,119859250954267),(1519,132504104591421),(1524,1445703312900284454),(1525,118209782366361),(1526,16643956851),(1527,106115422871725),(1530,14630494237),(1532,1116992770998689846),(1533,9150512907648506642489),(1534,188022327492633),(1539,1008912432020816024),(1542,846779546565165203),(1544,118209782366355),(1547,1040437628540108969),(1548,8080516174183870578843),(1550,123708011577497),(1551,11437499272096421175318),(1552,132506251927705),(1554,126447528566823),(1555,126456051392551),(1564,1008926177123631179),(1566,34456636623030742931537938),(1567,102265051111451),(1568,963872585039691799),(1574,1040445325121503367),(1575,1396163716999208998),(1576,6125438744705404038538038238920710),(1579,1819518574713471015),(1585,224306882388040),(1588,837770148085809267),(1589,12765664862997775507482),(1593,1121528813467205789),(1596,932345739992227975),(1598,213858971246598),(1599,136905574195431),(1601,616566985831239838194300747983),(1604,8486515704233438339277),(1606,792729753094307879),(1608,213858702778378),(1614,1121528813467697312),(1615,891425031574052344718489354278),(1618,767614100285683728870908674075),(1619,16624648692778191305195530),(1620,2029376059480614297610),(1621,2176950012070290743302),(1624,222654258888719),(1625,1918673077040220094479),(1630,932338592495231022),(1631,837766299459616934),(1634,1010267275345448851108805279782),(1635,7261399777570449922909246547361830),(1640,12282282007),(1642,9150404801458388541468),(1644,1117012562409168989),(1645,14630527008),(1646,932341891634348167),(1647,96768164479022),(1650,96768433111086),(1651,108202661326189092844003375),(1652,1318502717786347765770225310580742),(1657,1288129554824822810),(1658,1080969476370210984),(1661,106114953125934),(1663,3408064),(1669,132504104468526),(1670,100063678832697),(1671,136351656190009),(1673,1080983767806246939),(1674,1080983769819512859),(1676,15975704552955713871886),(1677,8486322025807008301102),(1679,11142342363015744405542),(1680,136349642858551),(1681,1085494515534741673),(1682,12282150951),(1683,981902378725490711),(1685,2914878330061172637728),(1687,1504245711217672239),(1688,3579087224651779645480),(1690,12482994203),(1697,131955220652110),(1698,131956429406289),(1699,10201260055),(1701,13208386727914703872047),(1702,111829881506892948152139803),(1703,10469777441),(1707,1080966172666880043),(1714,1040455771018895529),(1720,614090803336724210853124243608),(1728,1532018),(1734,8117436682278578372756),(1735,1121531012893655238),(1737,1288149344155074582),(1739,14631256091),(1742,132506654875817),(1743,9187564043226314358990),(1745,72846304009446391815987376),(1748,14020606479782770327612),(1751,74962256293718160435380270),(1754,13577920593087473442864),(1761,1080970024716599343),(1763,127005875372078),(1764,132504104697902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a01ec5cf0f81 0x323439240759626 0x276030813a811f 0x1f2466c81010a99) (w 0x1e3c2d1880c81a7 0xb263ca819d8f22 0x1794307855507dd 0x197c345868d0ce6)) (q (w 0x1292166c65b0cba 0x20c166824d0512 0x1bd4560851d0b1a 0x158c34288490dfa) (w 0x15ac4ac839f0e32 0x261c16486390b46 0x1632164c7950f1e 0x15220dcc8890372))) (q (q (w 0xb02166c1b70aae 0x6e60dc806d0b52 0x182439780b90251 0x8f41218c110582) (w 0x4a6144858d0bba 0x2409485a90449 0x1c6437a81f118f2 0x2d4a094c19f0426)) (q (w 0x3f407c824302e6 0x1c9447b889f0d36 0x1ecc01d812885fb 0x1c6437a82890372) (w 0x17841778af5033e 0x1e0c15482248253 0xb3417e81f10252 0x212438586e3033e)))) (q (q (q (w 0x17840698af50d5e 0x15ac1cf84f519fe 0xb2417785630fae 0x2bc465f40d3801a) (w 0x3e446e41298316 0x1c94655889e8317 0x176c2a781db0252 0x1c2c10982b90576)) (q (w 0x2c1cf85e115ea 0x2172094c2ef023e 0x22243be81b98a3a 0x12bc15882b90576) (w 0x2bd437e870b0962 0x168c177839f0bee 0xb2406985a30252 0x37463140d3801a))) (q (q (w 0xc764a785510253 0x1ba43eb87db1226 0x1f4a190c39f0e16 0x12bc0ed89eb0372) (w 0x2b042fb85db0962 0x9540cf83210b46 0x1bf438582ef0bc2 0xb24069839f0cfa)) (q (w 0x10cc42e40d3801a 0x22240cf8a0b0373 0x2bd43868ac10a3a 0x19f437e870b0dc6) (w 0x33fc17785e112b2 0x1f443e585a3073e 0x3406987b10f1a 0x6dc0ed854881a7))))) (q (q (q (q (w 0xc864458c1e8593 0x8960cf82b70449 0xa2407982f10581 0x1d4c610811b0ed2) (w 0xb2417e81f1044a 0x2bd40cf86110dc6 0x178427a863919fe 0x343eb879505de)) (q (w 0x18d215bc56301a6 0x216c32d85db0aae 0xac415d8c21049a 0x16340418907022a) (w 0x19f438586f51582 0x261c1cf871912b2 0x14542e041158b46 0x83c18742c18b06))) (q (q (w 0x30842b5862f0236 0x176c2a787210582 0x1bf43858213057a 0x168c1cf85e115ea) (w 0x34c15b811505de 0x20343c840d3801a 0x256428e81b8822b 0x76c2a887d309ea)) (q (w 0x67c15c85db074e 0x2bd438686fd0e16 0xbbc2d1839f0bc2 0x34069873b033a) (w 0x30843ac40d38e56 0x5d4419411b8e86 0x67647c83da82eb 0x33a20dcc0d30b99)))) (q (q (q (w 0x34ac0308221043e 0xade42b872e841f 0x24160c3ab0e49 0x15e02b87d085e3) (w 0x260c07f817d1069 0x1dc418a8693189e 0x34c006878f0f16 0x2c7437d8a8e82fb)) (q (w 0x30f414a42fd87f2 0x5d4300430f8ece 0xc3c0608c91106a 0x1e3207dc0ff01f6) (w 0x2dc3a086bf08d6 0x1db417d80fb1222 0x1e2c3b883151582 0x1c6433387950f1e))) (q (q (w 0x1144006839f0cfa 0x40425a40d381a6 0x31c3bc40fb91ea 0x1ec01980111512) (w 0x281c09d889f051a 0x38407d89110d72 0x34c17782550816 0x19f42b5862f089a)) (q (w 0x5f2008c451073e 0x33ca063c7951582 0x4439780c701f6 0x1c6433e862f0cce) (w 0x46228839f0ad6 0x32c42fc8ac906ed 0xe7c33e8ac100be 0x460dc8010818f)))))) (q (q (q (q (q (w 0x1caa069c05d0275 0x1a8c1e040118022 0x3ee3cb84c90ad6 0x1eca0bac82d0021) (w 0x1cbc3eb87c90e3a 0x3439a417d803a 0x6e438e87308373 0x1cb4008801d0e5e)) (q (w 0x5042028846861f 0x743978a9f0942 0x441878d970e62 0xc7c5bd430f82ea) (w 0xc563fc85ed0bae 0x2ae15c85ad0155 0xd14071848b08a9 0xd0c364883081c7))) (q (q (w 0x1cfc45a81dd0156 0x104439482ef143a 0x1c2c37e867d118e 0xc5431c8611073e) (w 0xe7c37e86e90e5e 0x34d437f8737003a 0x440dc830f0e76 0xf9c18a88b48157)) (q (w 0x7761cf86fd0dd2 0x1cda055c0ab0e61 0x4437f811503ba 0x4560dc873b0b46) (w 0x6e408a880d0f5d 0x1cec00886ff0b46 0x22b427c80ab0b9a 0xe82008c01102ea)))) (q (q (q (w 0x4439540ab9276 0xab411083268023 0x1960328152822b 0x54e1818a0502d9) (w 0x15fa0baccdb0e65 0x1afc3c541b98152 0x1afc21c87c483bb 0x142422d8ab08443)) (q (w 0x367a181c52b09f6 0x44181c30309f6 0x52e109814a861f 0x216c1984315947e) (w 0xc7e25084c11682 0xfea17ac06705e9 0x1a6402e889d0096 0xcfc1048737063e))) (q (q (w 0x14c427d818d1446 0x1f7c1c0404b8022 0x1c940338d5705de 0x5d4394830f0096) (w 0x6341f482f4831b 0x5d428a804b0e4a 0x1b2c373404b861e 0x19c39b821d10b2)) (q (w 0x12c27d88450e4a 0x2afc339404b861e 0x8261e1818d8186 0x82217ac2ef029d) (w 0x1cbc1a8839f0d82 0xbd2025c7290096 0x12c3d7839f0cfa 0x5d42e68729061e))))) (q (q (q (q (w 0xb340cf806c8097 0x1c8427a85e104aa 0x19f43608cff0dc6 0x1ca42388735073e) (w 0xc4a025c0110096 0x4ea036c3451a4a 0xe7c3608671031a 0x193a0c6c56b0c5e)) (q (w 0x63417783c3026a 0x12e394804b0e5e 0x95427a82cd0449 0x12c396418d8bc2) (w 0x12e39981750b9a 0x67e1cf867d0629 0x2d64104c4710e89 0x83c55f813a844b))) (q (q (w 0x83e2b5862f00ca 0x3f403182eb19d1 0x45427f80cf1486 0x1c9a17ac39f0cfa) (w 0x74c0c5430f8096 0x294c16882ad0552 0x34ac1778255121a 0x18e4308839f0cfa)) (q (w 0x91c2b5862f00ca 0x74e18787290317 0xc3c0e982250f0d 0x3141e741d38022) (w 0x12c0e9872f0e4e 0x1c9c0c5840283a7 0x8964a781288317 0x88c2f081150639)))) (q (q (q (w 0x62c3d687870f5e 0xe7c374867d0e4e 0xc562e681748317 0x3140b0431d83a6) (w 0x222c0b0431f8e5e 0x14c393831f08d6 0xd0e0cd8a108663 0x199c2358d210641)) (q (w 0x5fa190c7290e32 0x5fe2fe863f1666 0x3e459080130336 0x19c448886670062) (w 0x31412387f70e32 0x13f4190872f0e52 0xcc42e680530e4e 0xc84234831e8643))) (q (q (w 0x3dc3ad43319172 0xcc62e6833081ef 0x2c82190c4690641 0x1c64333824707ca) (w 0x1ca427d872f018a 0x1cbc062822f0e4a 0x14c39383310642 0x70c3608672845f)) (q (w 0x2a143e087a9073e 0x1b0426641c3845e 0x70c3c5839f1222 0x2afc04e41c3845e) (w 0xe7c36086730496 0x304399856b0c5e 0x1ea435f87aa813b 0x2760e1822f013a))))))) (q (q (q (q (q (q (w 0x2743c584bb0f0d 0x22e411780530386 0x70e1178732813b 0x1bf436080e50e75) (w 0x1c64333839f0e16 0x103411340e589fa 0x238c415817103b2 0x4ac63e86550d36)) (q (w 0x394394417180ce 0x26ec1f040e58386 0x1e1c12387ab078a 0x1ce20e1c6390c22) (w 0x70c39281d9848e 0x1e1c11780b70e8a 0x4c0bf41c381ca 0xa6401880f90566))) (q (q (w 0x70c33889110fee 0x1e1c12387190cce 0x173427e80e50f66 0x1f5439040e5813a) (w 0x11c43fe873c82ff 0x5c4392417f82fe 0x194c18b824702fe 0x15ac31780650c72)) (q (w 0x1cbc57387290e5e 0x39411780c5016e 0x3e41a1829882e3 0x1ca40bfc247183e) (w 0x19c4488864d00c2 0x18bc27e806502e2 0x5c638c86670ad6 0x31405b82090e5d)))) (q (q (q (w 0x4c599817e8387 0x19c448882990062 0x5c43c382470386 0x39427e87190cce) (w 0x27645c809d0b9a 0x71c27989bb1679 0x14c12384c90b22 0x204c02e8973080e)) (q (w 0x1ca438c86f50162 0x1742b5862f04be 0x31439780b11026 0x10c4003806f013a) (w 0x31439788130de2 0x25aa037c09d0162 0xec43680090042 0x1cbc1ac881300de))) (q (q (w 0x8604e80b1018a 0x1004037c3df1011 0x3961ac846107b6 0x1cca0b8c02102c1) (w 0x1184399406f80de 0x20220e1c67100ba 0x70c101c6710406 0xdd20e1c09d06b2)) (q (w 0x1d040ae840510be 0x91c0b787950176 0x174399812f11de 0xec38c86710cce) (w 0x108410142098e5e 0x70c04e82090407 0x151a0b8c02102e2 0x1ccc21083db07f2))))) (q (q (q (q (w 0x8404e867100ba 0x2720b8c1710e4a 0x5c401081c38406 0x826231848282e3) (w 0x5c401085610115 0x80c3994171813a 0x22e404e802102e2 0x70a0b8c5cd0043)) (q (w 0x8be45c81c3818a 0x10840b78a7711ad 0x5643a480bb056a 0x1c64488866717ba) (w 0x2a143e4822f0f82 0x1cbc0628171013a 0x70c397422f9172 0x20fc05d41c39172))) (q (q (w 0x5643a088230326 0x24443338031187e 0x70c3c687190ce2 0x31411787950f16) (w 0x22e4010809d0e5e 0x1fcc392403182e2 0x11400483111632 0x25cc43084290706)) (q (w 0x1b8c05883df1026 0x8443282031012 0x27401880219172 0x11ac26487c0808b) (w 0x2dc409872100ba 0x17407240bb8162 0x11405d86711222 0x2740b880311172)))) (q (q (q (w 0x1140b881dc808b 0x131402e825e8177 0x18bc05d878d08c2 0x5c401880450ad6) (w 0x273c56a4031813a 0xc7c45c40458376 0x27401080bb82e2 0xc405d84690e66)) (q (w 0x1d0442888428043 0x174010878b0f1a 0x28dc23484710b2a 0xc40b880bb06b2) (w 0x1b3a010c09d1172 0x138c243403182ba 0x22f44b9843d11f2 0x30840ad8a0c813b))) (q (q (w 0x11ac44540bb87f2 0x220c42a80f681cb 0x4c441540f790f2 0x504199836f0426) (w 0x14c39386390ca6 0x70e010872902e3 0x2c840b784210a25 0x70e0e187248407)) (q (w 0xd7a117c9231649 0x504199822d0452 0x70c188c021056b 0x1c6433382028387) (w 0x7439780530e4e 0x15440ab89068407 0x1e441cf86e90e16 0x13ec10181410f2a)))))) (q (q (q (q (q (w 0x28e411741578042 0x70c27d814102ae 0x2a0c1b741578042 0x8439381570282) (w 0x14bc3c541c380a6 0x14c39380c50386 0x55c010801d0e5e 0x7cc5b4832a82af)) (q (w 0x1844590882b0426 0x18e409886670ca6 0x50412383a30e32 0x1cbc0298727018a) (w 0x1ca40ab8021003a 0x5fc00d8ada82af 0xdbc33380fd1642 0x1cbc06281410e32))) (q (q (w 0x6e0298727003a 0x70e278894b07fd 0x55c01084fd0035 0x8c4105401b8e52) (w 0x2c840b781710e4a 0x1c6431c86670c22 0x91c00e872f0282 0x840abc0530e4e)) (q (w 0x173400dc7290036 0x7ce2068d1482e3 0x1141c1842107b9 0x17427e86bd048a) (w 0x31444a805f00c6 0x14c0f98726808b 0x1cbc39380450407 0x6c3928171003a)))) (q (q (q (w 0x82e188802100a6 0x3140b8820301d1 0x7439780530e4e 0xc44392820b0042) (w 0x5c454180448407 0x14c393801d0e5e 0x11601087250036 0x1b4411384f70591)) (q (w 0x5dc63e8abf0caa 0x20ac0b8c8e30332 0x1b8c31c86530262 0xc5c02280b310ca) (w 0x14c39380c509fa 0x6c010801d0e5e 0xc4439282030ac6 0x151c39340458e52))) (q (q (w 0x50a059c0530e4a 0x2d6a0a1cbdd15b2 0x5446d41778282 0x5bc14b82b30d92) (w 0x6c40df81b70422 0x1cec17382d30d72 0x225402e847d1336 0x3140a087bd17ba)) (q (w 0x1c64333801b0b9a 0x7439786390c22 0x11402980210e4e 0x2f341948020802b) (w 0x5601080b3002a 0x26f451384211121 0x14c393814107f2 0x3de07b87a88333))))) (q (q (q (q (w 0x3146108bdd15b2 0x1c942b5862f10ca 0x6642e687270e5e 0x6c022801500a6) (w 0x1cc2101c021003a 0x3144948b931656 0x504639801d0e5e 0x1734101814316fa)) (q (w 0x1c940cc856b0c5e 0x743978727018a 0x14c00a801b0042 0x840a08aef008a) (w 0x329200ac729002a 0x22e412384ff184a 0x194c38c86670376 0x85a00dc0150c72))) (q (q (w 0x6c2e640218436 0x10343e9401b8e4a 0x50e0dd871b008b 0x1140ccc7511321) (w 0x50c098889f05ce 0x1c9c0a086390ca6 0x844ef404580a6 0x1afc3e240218376)) (q (w 0x17c01087cd0287 0x1af409d80c10522 0x15ac31781f31222 0x11400d87251172) (w 0x2b4200dc0150e4a 0x1d32010c3dd15a6 0x7ce00a88bb0faa 0x16442c68435082d)))) (q (q (q (w 0x1a9c0f984f50407 0x31406080b7157e 0x3e408087190dea 0x6dc17b41f3848e) (w 0x13d42c68c570aa6 0xa64009860502fe 0x7c40f98671183e 0x3f438c86f50cce)) (q (w 0x20f9c24701f2 0x10d420b86a50ade 0x16442c68b470b42 0x1f4c4e884f5059a) (w 0x1b5c333824703e6 0x219437187190dea 0x3e407e8101002a 0x7ce45c801b0b9a))) (q (q (w 0x2d0416583910a95 0x1a5c6318da90c1e 0x1b8c1cf870b0d82 0x364a105c55110ca) (w 0x3741058abf0182 0x7cc3fd8d150aa2 0x1ba4399810101fa 0x22e42b5862f073e)) (q (w 0x11c43eb41f3802a 0x168c29181188417 0x1d3417986010416 0x80c27a87d30e5e) (w 0x6fc2fc80010d4a 0x294c1238aa703aa 0xe7c37e84890b9a 0x1f0a000c7190dea)))))))) (q (q (q (q (q (q (q (w 0x2d0403441198d7e 0x17fc303861518c6 0xd4019854a80d3 0x1b042a880dd00d2) (w 0x2194371839f0dd2 0x7c42b5862f0276 0x244406080bd0e66 0x2dc00081190286)) (q (w 0x1a4c48880bd0182 0x18bc00d873303e6 0xad400a88b90ad6 0x3c41b740018036) (w 0x5e4128871a8037 0x1cbc062813100d3 0x278450340dd803a 0x1d3208cc20d0362))) (q (q (w 0x80c27a88bb1376 0x30405b8abf0d4e 0x4041238015018a 0x2cfc14c414381f2) (w 0x199c37a8143025e 0x412382310e32 0x8340d888e08287 0x534317813b00ba)) (q (w 0x411882470286 0x1cc20a1c0530e4e 0x4040a1814d8b9a 0x6c45ef8a068287) (w 0x18bc09d805d041a 0x40a182310ad6 0x764080814c8287 0x140c420414d8e4a)))) (q (q (q (w 0x2aec1098465067e 0x1744ef87211572 0x1cb405880b70e5e 0x1a4c09d82910e6a) (w 0x53435e812b1222 0x1b5c2b5862f0376 0x53639280150e32 0x6fe12182f30d35)) (q (w 0x1ec137824f0275 0x1af444f89110c5e 0x53439341d58ad6 0x50e00080530286) (w 0x7ea0a6c00102ae 0xc5c09880dd02e2 0x1c6433381bb0e4e 0x219437186390ca6))) (q (q (w 0x66439a40dd80a6 0x194c06e889f05ce 0x158c15a87250c72 0x1c9c00a81410002) (w 0x60a6814300a6 0xec09782491511 0x6cc4c3823303e2 0x3761df878f0ce2)) (q (w 0x1f3a000c0010e51 0x4be06280c1017a 0x19c414c806314b5 0x2a720a1c7190cce) (w 0xe6030813b0072 0x1c9c030c2710001 0xb9c447832e829b 0x5bc10881b1059e))))) (q (q (q (q (w 0x1c6433382470532 0x244407986390c22 0x145a0b8c67100ba 0x1ebc3d687b3001e) (w 0x231c1c289b4801f 0x15641b384a1027e 0x3c6b881c30202 0x3140a089450e62)) (q (w 0x1abc317801d0e5e 0xe7c37e856b0d46 0x24440788a98801f 0x5c42e6413f888e) (w 0x1c9c394800100c2 0x5dc312417180a6 0x2f3408b866f088e 0x3224093847b09e2))) (q (q (w 0x173208bc01d0282 0x70c1d4849f0036 0x1abc2788b39080e 0x45c39481270ad6) (w 0x50400e872f0e4e 0x54029800102e2 0x251409f84848037 0x158426280611296)) (q (w 0x1c9c0ad84bd16ba 0x45e01d80530002 0x45c029814d0115 0x6e00d80b2822f) (w 0xfe426e8bcd022d 0x2ce000801b0062 0x1ca2081cd210205 0x222c2e6810302ae)))) (q (q (q (w 0x1224393815b18e6 0x400d803100a6 0x2e7409d41038166 0x1c943258b331116) (w 0x18bc00d803115de 0x402980b30ad6 0x57c45c40b38206 0x40c00080b30116)) (q (w 0x6c0188103179a 0xdc43ca401b8002 0xc63c787910e82 0x232449a800315a1) (w 0x348414b400380a6 0x1740018725184e 0xc43988101112a 0x18e4364866b067e))) (q (q (w 0x564262888b0e5e 0x402987270ac2 0x2442001c0150036 0x2f74029872700c2) (w 0x82018c01b0006 0x124445b8383171a 0x23a402284a10e4a 0x1a8c3988bcd0e52)) (q (w 0x31444a856b00ba 0x50400e872f0e4e 0x14c0018bdd0062 0xe00a801b0002) (w 0x402982710e4d 0x1fea010c01b02c2 0x1c940748b3300d2 0x19b2018c6390cd6)))))) (q (q (q (q (q (w 0x464116863b0a7a 0x22541b7805d08f2 0x1f54398800f0202 0x1cbc06287290062) (w 0x1c9c0ad8021003a 0x5400d800100a6 0x57c488400f8006 0x3da018c7270002)) (q (w 0x3c43287290a6a 0x2ea001c01b0006 0x3e0ad8c73098a 0x4c43fd80e303d9) (w 0x1ca2022c01d0e5e 0x2ccc39282310232 0x114030c89500ba 0x15ac35781610e62))) (q (q (w 0x56c610888b001e 0x402980150e4e 0x297a007c0030036 0x13c4288837507a6) (w 0x182022c3f9046a 0x743978727018a 0x14c00a80450042 0x3c5ee80030002)) (q (w 0x14c01840018036 0x50400d800f17ba 0x29e41ea40018002 0x1e3c47f8515067e) (w 0x2cc2001c9870736 0x3e3d687b30b46 0x1c9200ac1590e45 0x7c411b401b831e)))) (q (q (q (w 0xc60e487248043 0x1c92022c2070e49 0x614392406180d6 0x1ae100872480d3) (w 0x1c92045c2290e49 0x22cc39240b3838a 0x38e0f881948177 0x1c92074c6a10e49)) (q (w 0x241439240f78dda 0x45e0f88a308207 0x1c9208cc1f115f9 0x2d9c392412796ca) (w 0x4fe5f787248263 0x29820a6c8e70e49 0x3064392415783e2 0x5c60f88ab282c3))) (q (q (w 0x1c920bbcacf0e49 0x226439241859542 0x6560f881ea831f 0x1c920cccb850e49) (w 0x23cc39241c3910a 0x72624d8724838b 0x1c920ecc9f70e49 0x313439241eb9a46)) (q (w 0x7ce15f872483db 0x1c920fdca570e49 0x275c392420196e2 0x7860f08724840f) (w 0x1c92105c1f108d9 0x2dac392420d8a1a 0x48609087248423 0x1c9210bccdd0e49))))) (q (q (q (q (w 0x26b4392421b8d76 0x59e0b38724844f 0x1c92114c5870e49 0x265c392422d92a2) (w 0x51e0a38724845f 0x8aa026c04d0e49 0x305c39241f183e2 0x37606e87248457)) (q (w 0x1c92118cafb0e49 0x149439242358b56 0x90e5ed8724846f 0x1c92048c0910e49) (w 0x54c3924245856a 0x93e405872482a7 0x42128c01d0e5d 0x439540118002))) (q (q (w 0xa461098cde84e3 0x22b2134c28904d1 0xdd427842b59362 0xb26000882c857f) (w 0x262165c47d108d 0x1afc3cd42cf8002 0xbce1c183dc85a7 0x3ea188c6c904a1)) (q (w 0x1e743cd8335094e 0x339c3c340fb8002 0xd3c3cd431f8f1e 0xba426b43218f3a) (w 0x2bd450a8b0f05d6 0xca612386390cd6 0x1e32195c21d0ad9 0xb4000878503a6)))) (q (q (q (w 0xe4125402d8002 0x15ac34f86390c62 0x31406e86928073 0x37639786390c62) (w 0x17ac3a682250e95 0x4542a8829d0bc2 0x1cac1cf86e90cfa 0x4394873708e2)) (q (w 0x37606e81d38022 0x5fc1c181b71215 0x3f400985fb19d2 0x29a43498b2100ba) (w 0x18e43358631018a 0x45439788650dc6 0xe7c33e87370e56 0x33a427a82cc836f))) (q (q (w 0x29a434980fd02fe 0x18e43358631018a 0x243416388650dc6 0xe7c33e872b0bc2) (w 0x89612386390cd6 0x374112800b036d 0x2e00081d30e5e 0x154401c81291681)) (q (w 0x1e7c3ce87a10f2e 0xe61cf86e90d82 0x16441c38433096d 0x1ec44e585eb041e) (w 0x39c3c987cd0f56 0x219437182890316 0x1c6437a82470912 0x2c000802d0072))))))) (q (q (q (q (q (q (w 0x3f4020400b82ea 0x260c0cd8b470586 0x18e433580c51642 0xb342d4824704a2) (w 0x163443286e30b46 0x1bd427a85910826 0xb612882470e32 0xac394815501c2)) (q (w 0x1f4a005c0010016 0xa74390402b89ea 0x4008872b08fa 0x1e6a005c7290016) (w 0x1e7c3d087971402 0x1cd40a4802c8073 0x400587290e56 0x26442b28b828017))) (q (q (w 0x1e7c3d0893b0766 0x194c00087850512 0x1b8c38c86d70c72 0x1e1a016c00b10ca) (w 0xf1c1ef805d07ae 0x247424b833f0706 0x1e440bc88ff12ca 0xe7c374878f130e)) (q (w 0x1c6436b86390ca6 0xb400588650dc6 0x91c0dd890c8083 0x2c016804101bb) (w 0x3f4009817e8017 0x2c840628a690d26 0x36000800c8027 0x1cba016cb3d0e41)))) (q (q (q (w 0xb4465440138026 0x17a417783eb043e 0x418e87cd0f56 0xac412386390c22) (w 0x4a020c2ad0552 0x18c427d8041005a 0xca415786390cd6 0x2c394827109fa)) (q (w 0xca415786b68027 0x1ca4138800d0026 0xc42006c00b09fa 0x13ec590816f1696) (w 0x4e31c866b04a2 0xb639b89eb0e75 0x2e39480130015 0x10343d0400d801a))) (q (q (w 0x4e00680010f0a 0x3e417482eb194d 0x13fc34d8ca501fa 0x1ca412382f51aae) (w 0x18e432980130cd6 0xbec0e6400d801a 0x2c00640138aa2 0x362de84388017)) (q (w 0x9c400580110e6e 0x38616480418e52 0x8fc3fb847d0e8d 0x15444c6844104ea) (w 0x16f439b872b05de 0x2c14480010022 0x10400e80e10e52 0x10633e831a8017))))) (q (q (q (q (w 0x3860da82151035 0x84c0d88b9b1a35 0x91c13885e1121a 0x4400582890e52) (w 0x285417c85d881f3 0x1b5c1cf867d0932 0xab466341498e32 0x3840a482a902ab)) (q (w 0x1e144c3878f02f2 0x194c00585630002 0x5d638c86d70c72 0x5d406ec0dd0e55) (w 0x400885bd01f2 0x1bfa0bfc2c902eb 0x3e607c800b0002 0x261c18f83f90005))) (q (q (w 0x1b5c005817f0512 0x5d412880f90e32 0xe00080f901ba 0x29e206ec6d31469) (w 0x6741ec833f0a06 0xc18a40f991f2 0xe00185cc82eb 0xc3af8c210e91)) (q (w 0xa7412a828d0202 0x19f400580e705de 0x5d43948271073e 0x39e47c8c828007) (w 0xad2080c2c90005 0xc138800b0002 0xe4c1ec40038202 0x9c40cf87288203)))) (q (q (q (w 0x20b400880030016 0x2f2c4b841758002 0x29442d885b3067a 0xc005801118fe) (w 0x84c4c0417582ea 0x1ca45c1854f16fe 0x65427988650dc6 0xc005828902ea)) (q (w 0x1d020bac2710022 0x285423e82af0bc2 0x14ac29d87150426 0x9c400580030022) (w 0x19ec64e417f82ea 0x5d45be817f0282 0xe00580030022 0x259c53c8a9507b1))) (q (q (w 0x11a46cf400b8a56 0xc393417589f6 0x62e00082d282ff 0x66e02e84c90e61) (w 0x28dc1c9806f07b1 0x2a2a037c5d30022 0x240cd842706d2 0x4ec39980b101e2)) (q (w 0x1bc02e80610ce2 0x1ca431c8631003e 0x2592037c01102fe 0x5ac537419d9276) (w 0x17841098bc7039e 0x401d8737033a 0xe0c2e988650dc6 0x5fc394801f0bf6)))))) (q (q (q (q (q (w 0x88a0cfc06f0022 0x1cac39a85510252 0x3f41cf86e91346 0x1cdc31c86310276) (w 0x1cbc0cf805d0e66 0x1be394800100de 0x3f6000818b0f39 0x7ea094c1dd0f19)) (q (w 0x88421d418b8452 0x16f42e6812901fa 0x8ba037c01100de 0x245c4f38cdf0166) (w 0x184048419f8f8e 0x5fc00f8091833e 0x8220cfc01100de 0x6620dbca37066e))) (q (q (w 0x251c12b816d0b36 0x1f1c48b89e70166 0x440cf806f02fe 0x53413089468167) (w 0x1bc0bf819f0166 0x322449b406f8592 0x1bc00885d308d2 0x1bc23480108167)) (q (w 0x23245cc8364833f 0x73c1ca8936839f 0x1734160819f0bf6 0x5fc059801100de) (w 0x74e48a8008833f 0x31020eec0610582 0x18c4338825f02b2 0x1740ee819b0c72)))) (q (q (q (w 0x5fc05985cd033e 0x1bc000809900de 0x5fc16080908167 0xc640e640918166) (w 0x8dc37482fb05f2 0x18e41cf85510616 0x66e4db84fd0f22 0x66c4db84190e61)) (q (w 0x442de80910b9a 0x2460bf82c10166 0x1be04882cf00dd 0x193a048c8090f19) (w 0x216c404876101e6 0x11fc0b18091014a 0x125424e83db07be 0x29fc51b85fb06ca))) (q (q (w 0xec0048b1d0002 0xb0403780110ba6 0xfcc080409182fe 0x24603785d30122) (w 0xce408384c10149 0x174c01d82f0814b 0x310433840b382fe 0x2e4359873c81e7)) (q (w 0x3cc2b586710c5e 0x28dc0b1872f014a 0xec0008a7f08fe 0x374358816c814b) (w 0x29419d83f301ce 0x8d4048805d0166 0x5fc03780110ba6 0x1bc00885d316aa))))) (q (q (q (q (w 0x5b4369818a8123 0x73a052c06f031e 0x108c03b40b383a6 0x1dc47c815280ef) (w 0x5342e680ad04c2 0x173405680a50166 0x1bc0488011003e 0x13ec58f407782fe)) (q (w 0x1dc3e3806f0022 0x5fc03b821b02fe 0x264416406f80de 0x1bc048c00100ef) (w 0x2961ef8a7080df 0x2b640883f507b5 0x43c2833503a9 0x4a059c06f0006))) (q (q (w 0x2734138401384e6 0x2e639b872900de 0x2e605c82cf0592 0x227c65882d718f9) (w 0xbbc5648b531586 0x2403981bf0bc2 0x439481bb0e56 0x1bc008817f003e)) (q (w 0xe6409440dd8076 0x37603780dd01fa 0x2cc31c81bb0169 0x3742e680b38006) (w 0x8205ac72900de 0x291c4b384fb1aca 0x9c2010c3f916aa 0x2e405a80210732)))) (q (q (q (w 0x1bc000801102fe 0x2cc03740218e52 0x2d40088b550e52 0x2a5a037c0210172) (w 0x2b840b6897f0b26 0x5fc010806f148e 0x24405c80b50022 0x5fc02582708043)) (q (w 0x11a4025c0210002 0x1b4396406f8022 0x2c455b406d8042 0x1cbc010872d00da) (w 0x1b639a817f00de 0x44138800d0e51 0x7c2006c73700da 0x24bc634406d9666))) (q (q (w 0x8400082310486 0x246006817f0f8e 0xe7c33e8b1b029d 0x2ce006817f136e) (w 0xd2468a80910b99 0x36059817f001a 0x84006800100d9 0x1b626d8720801b)) (q (w 0x24606683970549 0x4400082cb1059 0x3ea006c00d0167 0x11c439783890b9a) (w 0x1e143cb879d0f3e 0xc3a05ac0210002 0x2d401080030002 0x1cd205ac01108fa))))))))) (q (q (q (q (q (q (q (q (w 0xe7c33e8721031a 0x1b8c00685630e52 0x27fa05cc00119fe 0x2e42e687291a8e) (w 0x1bc3978271016a 0x6bc317806c8173 0x601080010e5a 0x1bc39780b50172)) (q (w 0x1c9c27d8bc480db 0xe006852b0006 0x11f403780010e5d 0x12c03680110006) (w 0x165c4a682a28003 0x5b463f81a501be 0x11a451d817f15c2 0x4239853b169e))) (q (q (w 0x4429580210096 0x6059800d00da 0xe2b586af03dd 0x2006c2c50001) (w 0x22843eb40118ba2 0x94c00040218fb6 0x1b612c80008097 0x2037c3010001)) (q (w 0xb8400040b3860e 0x2e60888000816b 0x2066c10f0001 0xb7400040dd821a) (w 0x39e084800081bf 0x2079c2e30001 0x41400040fb860a 0x406172800081fb)))) (q (q (q (w 0x2082c00d0499 0xb6c00041079b02 0x4365a680008213 0x2018c0310001) (w 0x974000410f85be 0x4a616c80008223 0x20a6c3090001 0x229c00040bb8176)) (q (w 0x54e5718000829f 0x20b1ca450001 0x2c1c0004127824e 0x62e5af800082ff) (w 0x106a0c6cb450001 0x2db4000418f801a 0x4c609880008337 0x209fc13f0001))) (q (q (w 0x262c000419f949a 0x6be0068644834b 0x20ddcc0d0001 0x29b4000416182c2) (w 0x7364278000837f 0x20e9c8f10001 0x76400041d5910e 0x44e089800083b3)) (q (w 0x2027c04f0001 0x48400041dd8402 0x7c60068a868243 0x20fdc92b0001) (w 0x2d8c00041838306 0x8261dc80008403 0x2107c87f0001 0x292c000416782ce))))) (q (q (q (q (w 0x87e1de80008437 0x702000c84b0001 0x40c0b6400d801a 0x1f45b085908207) (w 0x23a0e0c0bd00f6 0x314534829900ba 0x20b2047c66b0c62 0x26a40134221848a)) (q (w 0x18c4069402783f6 0x239402742238c72 0x2d845fc858a844b 0x8be5c788ce8453) (w 0x168c118c4f50fad 0x8de15888c4846b 0x85c11fc0291191 0x343c19342179352))) (q (q (w 0x337c54889268487 0x1dfa123c00513ba 0x1df2125c9eb0eda 0x1df2126c1cb1066) (w 0x6c413d42539142 0x1f142c287ae84ab 0x1ed43e242578fa6 0x97620782598f52)) (q (w 0x324409786db1371 0x9860088cda84bf 0x982138cd430a85 0x1c52130c7330442) (w 0x37220b3c1670392 0x2e3c5cd81c982a6 0xcfc02e88c884eb 0x7e420a800c851b)))) (q (q (q (w 0x1e5c49d883700ca 0x178c37286390c62 0x91c5ab819e80cb 0x220c1c1830f02) (w 0x11402741f981fa 0x43410f820e848f 0x13d417f800c843f 0xa7641b800d8716)) (q (w 0x1412127c24f02d9 0x8e414b424b8496 0x71a0afc15f1326 0x15ac317813d158e) (w 0x8e645087c2838f 0x3d448880e50e4d 0x8a2151c4c50e46 0x73c207805d14d2))) (q (q (w 0x1bd42b5862f0e5e 0x72c39a42a58e32 0x17c2157c5e30db2 0xabc055816f0522) (w 0x178c36c8935067e 0xa460d882530042 0x4f456380151115 0xa8c129829100ba)) (q (w 0x1cdc11c856b0c5e 0x2b1a00ac1b104c2 0x54152429180ba 0xc40d887370472) (w 0x1d1c22940158022 0x1bc4cd42a38e5e 0x2aa157ccfb054b 0xa8c1578021138a)))))) (q (q (q (q (q (w 0x24d4109833f06b6 0x1b6400a89a9042e 0x442b585e30d5e 0x5601881b104c2) (w 0xfe417e89a10371 0x1cd200ac261002a 0x2ae2f186e51402 0x1cdc11c801504e2)) (q (w 0x24020dcc0110362 0x2e3c117871500e2 0x233c0d48cde842f 0x2842db422f8e2a) (w 0x27c173806d050e 0x20843f5816d142e 0xc4086821316ae 0x8ba050c39f0cfa))) (q (q (w 0x84c12142a384ce 0x6e410b8a4f0546 0xc408681b1041e 0x178c372839f0cfa) (w 0x1f120dcc011002a 0x2ac12b42178472 0x85c13885e30dca 0x71c3b740ab8362)) (q (w 0x71e2b5862f027a 0x5740ad822f00ba 0x33520aecd0b171e 0xc9c6108239912e) (w 0x293c1cf867d1042 0x2652121c5e30dca 0x1cbc69383df018a 0x4f401f817f0afe)))) (q (q (q (w 0x8bc16a805d0046 0x2ac0ae82430426 0x18bc34f81b9000a 0x6c408680150ad6) (w 0x71a00ac2610022 0x8e60e833302b6 0xfe572805d04c2 0x2b9401f81310011)) (q (w 0x8fc65e403f8242 0x48401f89a90157 0x28ac0cb8bb0807f 0xa943a3415d978e) (w 0x28ac548836302da 0x2c401181310116 0x18bc0ae805d027a 0x1d1c0f7408b8ad6))) (q (q (w 0xa4157817f0e5e 0x145d88bc7004a 0x8c1578746804b 0x9402e89dd027a) (w 0x18bc00a803f0116 0x44130856b0d5e 0xc9c0ac82388047 0x5bc67282131042)) (q (w 0x8f44e8872b049a 0x98412582e70202 0x19ac1cf867d0e76 0x1bd42f186d90c72) (w 0x9601180150e32 0x17c43be8a010ef1 0x9340b78ce50426 0x40411e89d1001e))))) (q (q (q (q (w 0x9401c824b05ce 0x1b6437286f50046 0x178c38c867d0cd6 0x1cec008839f0c72) (w 0x2e3c0b34023802a 0x11ac2058906804b 0xfe412d8a7914be 0x17c4032879a8053)) (q (w 0x84c5ab80290e4e 0x1cec011802502ce 0x41c0088261002a 0x8e129877e802b) (w 0x1cd2012c0f30029 0x1dfa014c7371142 0x2b9201fc78313d6 0x3c411181210156))) (q (q (w 0x960088025002a 0x10bc39381911221 0x18bc00a80f104c2 0x44012856b0d46) (w 0x6ac0d38ce4802b 0x5600a8106804b 0x211a032c2670995 0x14bc398408b81de)) (q (w 0x443938251018a 0x22b200ac107002a 0xabc5e640ab81ba 0x434100824e81bb) (w 0x4c602e813681df 0x9c2047c08f0e4d 0x9820aec2170682 0x64600a816788d2)))) (q (q (q (w 0x1cbc09b828d0d91 0x64400887270242 0xadc09a80028243 0x44234872f026e) (w 0x4860908261002a 0x41a047c08f0c71 0x1f9456d41218242 0x11f449b87470006)) (q (w 0x50413080150022 0x41c090801d04a2 0x1d7c46189608007 0x1e6c57f8758802b) (w 0x86c14f41218f2e 0x84c0b680bb11ca 0x2cc0a685050fd6 0x41c013805305ce))) (q (q (w 0x9c0ea820e8323 0x2c40b141978006 0x73c02e8045027a 0x44018820f032e) (w 0xc013856b0c5e 0x84c29c832682c7 0x40410d872b0176 0x6440ac81630e76)) (q (w 0x1a14013805304c2 0x73a0b1c0030c72 0x85c563805d03aa 0x9c0d88031041e) (w 0x41c0b187230022 0x2fac39041918006 0xb9c2828af5057a 0x24620cbc0530202))))))) (q (q (q (q (q (q (w 0xa6c081804d072a 0x86c10380bb00c2 0x9840cb804b0222 0x1cec0018107004e) (w 0xa840eb8bc6809b 0x14140d3c7eb0426 0x41c029810105ce 0x276a0d5c56b0c5e)) (q (w 0x9cc4f182bb035e 0x1fac19381d10706 0x18410981030bf6 0x86c395802f0176) (w 0x1cec02681ab0096 0x18e434281630322 0xc083802700a6 0x91c23481ce809b))) (q (q (w 0xc01382610062 0x4f405881d88207 0x18bc01381cf00ba 0x4413084690ad6) (w 0x2ea09ec003009a 0x14c080813d19ea 0x1340088103044a 0x2794103413d8006)) (q (w 0x134081813d0222 0x149c0088003020e 0x136001805304c2 0x9840e2804505f9) (w 0xc01380310436 0x2ca44d085808207 0x9c0188103039e 0x9841fc8a650006)))) (q (q (q (w 0x81440e82a68207 0x1604369819f05fa 0x2994081818504b6 0x9841fc80030022) (w 0x267c102804e8207 0x2d5401381cf08f2 0x3a209ec00304c2 0x59c09e8061163a)) (q (w 0x98402683f90206 0x8d4576404d8006 0xa2074c23d0b22 0x4f608381038362) (w 0x220b1c9ef0e5d 0x8f40b14167872e 0x2440688a628323 0x298a048c2bd0e42))) (q (q (w 0x84c67283970536 0x65c0888091142a 0x1b9401c873b003a 0x24602981070bc6) (w 0x74c5e382910e45 0xa7c3f588e50426 0x239414f40d185ce 0x1c8c059814d02da)) (q (w 0xe408080d1028a 0x14c08385e30dca 0x1bd404882590322 0x41c2f187190db2) (w 0xc0268011027a 0x94414e87b88123 0x1a7c372815d042e 0x15ac2f180110c5e))))) (q (q (q (q (w 0x1cc08386b104e2 0x6c4086821f02da 0x255a068c003044a 0x4f614f8b750506) (w 0x4020aec76b04c1 0x13a09ec107027a 0x344083813d13ca 0x24602680030122)) (q (w 0x434472806b119d 0x15fc2a7807481a3 0x1743d384ed07be 0x2f2c10d822f0306) (w 0x34414f823d0096 0x6c408680310022 0x24408387190dea 0x3203ac04d0006))) (q (q (w 0x1e6c1c588371076 0x1a7c317879f0f2e 0x362f186e50ad6 0xb9c3f582130c65) (w 0x1c0419c80ea81a3 0x1743d384ed07be 0xa6c0928bc714c6 0x4440ee8bcb072e)) (q (w 0x344080823d0096 0x1d40c28011001a 0xf4402687190dea 0x984048810700a6) (w 0x16d41fe40758006 0x1ac042857f050e 0x43c084804f0542 0x43410f816d0152)))) (q (q (q (w 0x346001822504c2 0x15ac006862f034d 0xf44026810105ce 0x984008810700a6) (w 0x24403a80d10006 0x10c2ae8936801b 0x4a41cb8bc70012 0x4440ee8bcb033e)) (q (w 0x894068800d0096 0xc130809100ea 0x2f1a021c0f3001b 0x14143f5821301a6) (w 0x49a026c56b0c5e 0x278a03ac2a71492 0xf7c19f86d51156 0x124073897702ee))) (q (q (w 0x14c26582130012 0x1cec00180270e6e 0x1d40dd804982de 0x3c4029804d05ce) (w 0x1b641cf86e9001a 0x24602180030bc6 0x740f981f9030d 0xc00680270122)) (q (w 0x3c441389108123 0x34e00180d1801a 0x3f4073816700e9 0xe406981450e46) (w 0x3402980110122 0xe600185e30dca 0x1240f9801d0099 0x14c01382070436)))))) (q (q (q (q (q (w 0x1ba4021800d01e2 0x4442f186d9073e 0x2442013c0030072 0x13aa024c39719a2) (w 0x1c8c531825915fe 0x12410d80b901ce 0x1a8c07889110162 0x4442f186d90ad6)) (q (w 0xc01c8027001a 0x974475817c8093 0x12400e82510156 0x1bd401c823d004e) (w 0x14c2f187190db2 0x9e083800d0006 0x14c01383d101a1 0x132a01cc2610006))) (q (q (w 0xe402581111796 0x340018043004e 0x440ae8612804f 0x984069801d0132) (w 0x34078800300a6 0x3405a8107004e 0x1abc2fa872e8007 0x114289400d8ad6)) (q (w 0x2a4c006833f126a 0x41c001801109f6 0x1cb404d8730804f 0x9c0d887370022) (w 0x9a40e984de804f 0x78401f81530a0a 0x404000810705ce 0x337a013c003004e)))) (q (q (q (w 0x43c013403980e2 0x10e53e8732807f 0x1c8c533815f0e4d 0x18bc197804302b6) (w 0x18e4335856b1092 0x5bc01381290022 0xc11584fb0a82 0x5041974049807e)) (q (w 0x12601381290092 0x58a026c0f50f35 0x31414c86650de6 0x1c9c27d8a930e5e) (w 0x440f0854102de 0xfc013823d0006 0x17cc43d407589f6 0xa4c2058bfb08d6))) (q (q (w 0x19ac11e8727100e 0xc2a0816f0c72 0x2c5c393409189f6 0x15040b780910e5e) (w 0x124013823d0006 0x1d431c866b09f6 0x9941338bb08123 0x1d4048816900d2)) (q (w 0x1a601f80270006 0x19ac2a0816f162d 0x8f400184fb0c72 0x1a43938251004e) (w 0x21c046808a80eb 0x1d40b4802504ca 0x9c02480690282 0x722012c107007e))))) (q (q (q (q (w 0x9e01280031b3a 0x24d201fcbe90931 0x1261ac8b05008a 0x1a666f85071269) (w 0x15fc03480451771 0x1212022c10d0e2a 0x16dc24082bf01da 0x15dc1ec839d0676)) (q (w 0x1144d0806b0336 0x2a408485670092 0x8340b680310022 0xc01284fb021a) (w 0x5b4113820f00da 0x4340128003041a 0x2d5c438404589f6 0x1d622c885280d3))) (q (q (w 0x162045c42d0ee9 0x130c5918287105e 0x1bf458140598146 0x83c086839f0142) (w 0x168c27d80030386 0x9c012872b0562 0x28451086cc811b 0x83c3bc877b0123)) (q (w 0x26e27d80030386 0x2343e880910f91 0xc402c872b0136 0x434034816d004e) (w 0x2a42b381090022 0xc0e1820f004a 0x134090405989f6 0x3d457f404d8eb2)))) (q (q (q (w 0x1dd43bc875500d3 0x1f2403487688123 0x164048808d0f66 0x1e5a02cc011008a) (w 0x48a034c79b0682 0x22c03482b1161a 0x26ac28a83af0e5e 0x2a42b380590e5e)) (q (w 0x13ec01280030022 0x9e0878045004e 0x504022cd0b0dfd 0x9e012802700b3) (w 0x11bc058840b11d9 0x54c1fc83f3013a 0xd6421f8da30e4e 0xc27d81eb0e76))) (q (q (w 0x74c03a8090811b 0x54c046873b05ce 0xe3203ac00303d6 0x1d643cd814f095a) (w 0x174556408d8022 0x234158850f007e 0x2fe433a403f818a 0xfc3b987790eaa)) (q (w 0x74c39d803f8022 0xb9c0a980750e5e 0x940f581010022 0x72203ac0270006) (w 0x9c001802503d6 0xfe44df809c8137 0x70c21f8da30176 0x1c41f8409d8006)))))))) (q (q (q (q (q (q (w 0x7ac132816d000e 0x2c448140718006 0x2f1c0a3805d02fe 0x1cac39382b113da) (w 0x5ac03680090e76 0x2740e1823d00e2 0xc013809b0022 0x1c601284fb00ea)) (q (w 0x1dcc0a780c50db9 0x286158844a813b 0x1de4054c3b10ef5 0x276397809d0142) (w 0x3084393840b0895 0x339402e816f013a 0x7ac0b68bcb07e2 0x27639d872f0006))) (q (q (w 0xc9a050c14f11d5 0x1bcc33e80a10562 0x31414c86650cc6 0x2a6054872e8143) (w 0x5bc10980a10e4d 0x1b400482070176 0x7b4397823d013a 0x23204ec73b0006)) (q (w 0x2f1a046c773018a 0xa5402e86630082 0x10606282b11206 0xfe01f808d1596) (w 0x1cbc11e873b013a 0x1a4020808a813b 0x1c4397809d075e 0x1d411e809b0022)))) (q (q (q (w 0x9402c8027004a 0x12b454f4025820e 0x106441848e804f 0x1c8c2ba80270ef1) (w 0x1660e182b6804f 0x18aa038c0f30049 0x1d634980c5061a 0x1e0c3bc80a90ee5)) (q (w 0x2203ac72f00ea 0x164004409b83da 0x3c400180cd0172 0x26a02cc4fb004a) (w 0x179204dc0fd01ce 0x1dfc3bc8551095a 0x1cbc04d87230aea 0x3c4001873b1526))) (q (q (w 0x16427d8071004a 0x1c9c07280428137 0x10bc397856b1092 0x16401280f11222) (w 0x26c2b586a30c5e 0xc0f681be8087 0x1de402087548137 0x10609d844b0c52)) (q (w 0x1cec0208d0d0119 0x37c6e480418e5e 0x7340b7805d0126 0x3c46728bc70996) (w 0x10c04d800303da 0x13a204ec02500e2 0x2865d883db0a0e 0x104462828b0e4d))))) (q (q (q (q (w 0x1cbc39d803f011a 0x1d41fc80a100ba 0x84c5c7843f039a 0x3c40f6809b013a) (w 0xc0388043004a 0x1945e3403f89f6 0x10601f8071004a 0x1f243d98aff0ed1)) (q (w 0x19604881210be2 0x17439d82370115 0x70c5d8872f0c26 0x3f407380090036) (w 0x1041098b8f00ca 0x10c27d803f00b2 0x1c401280f10006 0x1cdc2568788807f))) (q (q (w 0x734391873112b6 0xc0f6873b0136 0x22b2020c02500e2 0xc940e64043839a) (w 0x31ac39840598006 0x94400e80f109d6 0x582032c56b0d46 0x353c399806501ba)) (q (w 0x10427d807100b2 0x10a020c025007e 0xc27d8041064a 0x504022803f004a) (w 0x371a012c107007e 0x940008daf1aca 0x67c4a3403f8006 0xfc08684fb12fe)))) (q (q (q (w 0x251a020c003004a 0xfc3e3804103ba 0x960838003004a 0x3201fc1e30be9) (w 0x12401888c9067e 0x10627d80030022 0xa1c04b85b50855 0x1d1c04f804380da)) (q (w 0x10402e86710162 0x5b408480110092 0x43400184fb0332 0x2241434041804a) (w 0x116036845f0b92 0x1a145d283f70029 0xcf404887470d5e 0x28c04f856b0c72))) (q (q (w 0x1cbc0218069014e 0x5b42848531008a 0x4408684fb0332 0x5600180250212) (w 0xa1451d8457012d 0x1b400a85070b96 0x9427d819902da 0x363a00ac10d0006)) (q (w 0x2534012800309f6 0x1b400a8085050e 0x6640b68109065a 0x94086800309f6) (w 0xc402080390082 0x440064015841e 0x13ec0358513067e 0x544d08025036e)))))) (q (q (q (w 0x35141e440318006 0x1ba42bc87af0f8a 0x15ac1cf82550d3e 0x2d2400884690426) (w 0x144c28a833f0062 0x13ec00a806b0a16 0x15b200ac003004a 0x209420787c50aa2)) (q (w 0xe7c374808b018a 0x1cbc1098515067e 0x84428585130022 0xc00d82270386) (w 0x1ac104403189f6 0x7407780771692 0xc410780150282 0x9427d819902da))) (q (q (w 0x56079810d0006 0xc63788b3d01ad 0x5b407b80610011 0x5400081e1031a) (w 0x242438940398006 0x2ec4100806f0202 0x2405d80610476 0x40f0803902d6)) (q (w 0xe600a8003004a 0x4040c5809512e5 0xd6413c816d029a 0x2c9c0858b088083) (w 0x8f404781e7025a 0x13ec0f081d30202 0x438e5e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,227),(1,1884206),(5,75264524642100071154237607),(6,981902378725695558),(7,111834788935354930308956210),(8,219),(9,911160140858051884759569080368),(10,1080963977603604526),(13,127004801294382),(14,1761313),(15,136903090692231),(16,9150666050922397720618),(17,8855473083358156079146),(18,2031662),(19,65893172486464889925402650),(20,131956831313962),(21,1080990362124550243),(22,136355548913724),(24,39881525669780711870175322051213049971),(27,50184320121860138040179832348880232454),(28,594273787483456066457604874286),(29,14698537099),(30,8265123242996786757658),(31,981884782043127878),(32,338959623272863626029490881043795536666670),(33,12053451525458802276346586526449932812419767088994910774607904),(35,11437499269896189689875),(37,12282405043),(38,981897981350608960),(39,16711606438),(41,1581239),(43,9150621011631817146488),(45,47832447057934),(54,12148170899),(55,12953559221),(69,8043708257723879186486),(72,981897980679520310),(73,1040449725315375251),(74,950359589014364275),(76,123708951232545),(82,932323193627697223),(86,614090803558139193378997846158),(89,12685058205),(99,36572404331758890657112070),(100,968389382498607239),(101,292760367212527630),(103,508942495175147534),(108,8486484122404553154610),(109,117659959230615),(112,11142297327020007612461),(113,1035920284480225327),(114,123709486981143),(116,13651707633708506701906),(124,108207753141029769126404134),(125,12953559197),(128,103366039781530),(129,131956831772787),(130,1378131176279400466),(131,114),(133,100065155407904),(137,136905372786857),(138,11806425149669825126432),(139,8560329705972183662639),(140,69823804979453883109654575),(141,8892344059001573703704),(143,1035928528602734689),(148,1548467),(149,43433863675930),(151,2878016373708214689802),(152,117659959156768),(153,50029926727699),(155,117659958247438),(156,1121528813870309552),(157,157232310468622),(159,12953428014),(161,284742833499844784083408519190),(164,19940691821694616254342440043199905824),(165,1121528813869490225),(166,12684992669),(168,72543814300120751296151649),(169,12953559208),(170,487304290122605574295806784790333489512486),(171,9187564044321865908271),(172,123708950945945),(177,13651707627113785745458),(178,222104838832168),(184,131953543487535),(185,31131758528153741401669642),(186,9187564043226247184499),(196,554663031141388825653586690108),(197,6936795525814429106327),(198,6936795525814429106322),(199,168229104672791),(201,66528238559257),(202,9187564043226314096687),(205,15571148966),(206,109416273042152204662292544),(210,12953297049),(217,63228830932999),(219,1121523315238363278),(223,14698111110),(224,13651626542522639245331),(229,13208413755560453529638),(230,10537361542),(233,12684951709),(234,14429905043),(239,1918673076490464280591),(240,1040455770146414638),(244,1121528813870252205),(248,1992482575180009390086),(253,117661637206151),(256,12953493664),(257,916177787546131378791088799762),(261,69823804979453883109933103),(272,15032762401),(276,111834788935341736169455670),(278,9187564043226314006574),(280,1117019159479083107),(281,6576889867),(290,123158254698529),(296,704545),(303,59485386977857125768589656700469043210),(305,8265123235304231878704),(314,136905372475438),(315,517963990765641781),(317,8855446081557708406826),(374,8121114728),(377,113812742193227),(379,63229167198250),(382,9150670554529072275598),(385,9187564043224971927667),(393,63228831383590),(400,4543799551107785152818189871611936),(401,614090802119094909275252056096),(405,13577312604388730609711),(416,63228026216527),(423,34760380886610822994444320),(425,63228898762790),(444,74962256072979098611605536),(447,30239925518358),(455,9150666030035837517881),(463,413),(473,886434588447329560670866243631),(485,1504246261309063182),(486,1396207697397170198),(497,34155253821952659124469766),(504,1085462629361762350),(527,508950192964624416),(539,2398324453952643661847),(582,1008911880117026877),(585,1558295504352788506),(588,1441187618913452064),(597,63779258458189),(609,123709890822301),(610,1013428127551463581),(611,123160135155913),(618,4243165518152533065754),(623,10469515297),(626,193520556802080),(627,1585390228767113248),(628,1085495067505451150),(629,104580127140965141401460814),(636,1013423728498024481),(637,1859699),(642,9150666030031340830780),(654,1693419988130259017),(655,13208413748962376736809),(660,297139463225581012236298698758),(688,1121520016166494365),(693,428),(694,1657386792527921200),(716,15033868321),(719,463901001410535466),(732,134704402956403),(737,1693419988130267192),(738,206716307144760),(743,8265069139327850340378),(749,208914994790460),(753,424),(754,66528171884636),(759,1612345298024603689),(761,62128917176352),(764,213856219643910),(770,222652312666118),(771,224851335921670),(775,53332488618016),(785,19646963250823611354791942),(791,3514655),(792,3547423),(796,432),(798,3186983),(804,981890282352754721),(806,43433863675926),(809,3547439),(812,3186995),(819,3449143),(821,3547447),(824,2147663886),(834,3547457),(841,1288077325875019802),(847,3514703),(849,3514715),(853,74961887183172657987985472),(855,3514711),(863,6510305312),(865,6510313504),(873,132503030833198),(875,3449191),(876,3481959),(880,544998783407841367),(881,3416427),(882,3481963),(885,123159933321309),(889,3416435),(890,3449203),(891,7674777839162485899286),(895,16174809121),(896,9150670554527931400392),(902,66528171753532),(904,544751652661609759083395711116),(906,132506721845420),(908,420),(909,463901001343385614),(931,117659959230487),(942,119861130453107),(945,1117015867520909405),(977,8855419053355559501905),(984,1035951067315855456),(995,127005875298350),(1006,123158188490785),(1007,131954280636463),(1013,35738154827808),(1026,28110587807869520008265734),(1034,116562125701262),(1035,7584153680),(1037,11142297321521979711530),(1038,15436669079),(1039,11806425149669892284448),(1042,47834259308566),(1046,15033958433),(1052,132504104632480),(1060,3514721),(1068,15975173128199684227086),(1073,3481903),(1074,416),(1077,7584055356),(1086,213310893555784),(1097,157240296472590),(1098,1745010702),(1101,8855473083357954695207),(1104,63229502742570),(1110,12886179873),(1112,1008926173768187931),(1124,981898531508961418),(1130,1117005965138223182),(1132,8043748803868984664179),(1134,1918659564040838266886),(1135,1918673076490464280582),(1141,1666398390298755122),(1151,13208332681418425950255),(1155,8121114680),(1160,2147696662),(1165,8486470663288824971398),(1166,1657386790648553519),(1176,9150670557827942711496),(1181,1035933475129811008),(1195,9187559539073843781747),(1196,63779392733266),(1197,8121131123),(1198,1080930438875078768),(1202,199019188731978),(1204,5030631855191235327246594361122848),(1207,119857237205024),(1223,136904701190259),(1228,355820107911782432),(1229,123708011675801),(1239,108203325485551235314933807),(1243,1499200),(1252,75264524642109966758838415),(1258,1040445322906222615),(1260,1585386926071619616),(1263,26391433527334),(1273,463901001410535438),(1276,75264524642109967228846280),(1277,190221619183645),(1280,13355960685452182904911),(1281,208914994831452),(1287,1711434386572714076),(1292,1085491220020101280),(1300,4464621008333423632416),(1305,1540294300318351379),(1307,16711868620),(1308,1121523315976560841),(1313,508942496047685664),(1325,34758646685478119228637190),(1326,1044962122311327951),(1330,74962293182698311858643142),(1332,1288077325875019790),(1337,111230362982079015997546604),(1341,1121528813870309583),(1353,9150666051479267893455),(1365,1121528813870399686),(1368,136904768389235),(1376,1441218405574549536),(1377,1747432393037717551),(1378,222657211752454),(1380,1819489987075645487),(1386,6577274922),(1396,8265109719003764891705),(1397,15975704609030874193934),(1398,63779392602162),(1401,1035927973074952234),(1402,35738154893344),(1403,508942495779250208),(1410,1040455773166624934),(1419,1396163716932059174),(1420,127008760782983),(1422,132505044328590),(1431,126458200121478),(1433,13824811023),(1444,8523413693231168536710),(1456,1035927977571672118),(1476,14020534422193027555388),(1481,1085491219280551951),(1485,136905372336297),(1489,927841582420713487),(1496,93469629595694),(1505,199019188731946),(1507,96768432914478),(1510,10470228001),(1511,136904768463029),(1526,16643956851),(1530,14630494237),(1532,1116992770998689846),(1534,188022327492633),(1539,1008912432020816024),(1555,126456051392551),(1564,1008926177123631179),(1575,1396163716999208998),(1576,6125438744705404038538038238920710),(1585,224306882388040),(1589,12765664862997775507482),(1599,136905574195431),(1615,891425031574052344718489354278),(1625,1918673077040220094479),(1634,1010267275345448851108805279782),(1645,14630527008),(1650,96768433111086),(1663,3408064),(1673,1080983767806246939),(1676,15975704552955713871886),(1679,11142342363015744405542),(1687,1504245711217672239),(1688,3579087224651779645480),(1697,131955220652110),(1701,13208386727914703872047),(1702,111829881506892948152139803),(1734,8117436682278578372756),(1742,132506654875817),(1754,13577920593087473442864),(1761,1080970024716599343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x79c672816f06fd 0x1c9c2618747025a 0x8f4043804302b2 0x28e40b681d30202) (w 0x9402084fb03c2 0x1c00880150006 0x12340c440418072 0x11c4375813f0d86)) (q (w 0xfa021c02508d2 0x2f1a01fc8c9067e 0x4c401f40458262 0x7840b680430e5e) (w 0x54001804109f6 0x1e01c80070022 0x11c437586c30311 0x205201fc02508d2))) (q (q (w 0x11dc006833f0216 0x1cbc3ae809701b6 0x2cc0378281007e 0x1c036810105ce) (w 0x4400a80250072 0xe60e9818c800f 0x4b425086c30e65 0x28dc2348055007f)) (q (w 0x22a020c14d004a 0x18e43358043962e 0x1043978b4902de 0x534080823d010e) (w 0x13ec0f0803902da 0x1c00880150006 0x106458803c8073 0x212401c86eb09ca)))) (q (q (q (w 0x11a400880070ad6 0x7940224039804a 0x78401c816d0202 0x11600a800309f6) (w 0x114024c23d0085 0x19ac3978b4902de 0xc27d86390072 0xfa01cc0070022)) (q (w 0x2451b846900a2 0x5bc021403f804a 0x19ac01f872f1692 0x8f4036827d0c72) (w 0x4400180b30202 0x1c00a80390002 0x11a40a88ae8807f 0x29a4397404388e2))) (q (q (w 0x84c5e3805d0086 0x1bc02687eb0932 0x15ac317809105ce 0x102021c6390d0a) (w 0xf32020c6eb0d86 0x11a423e8b490e8e 0x10c080823d0082 0x404886390cd6)) (q (w 0x440038039007e 0x1e00a8003004a 0x24c0184039839a 0xc4013872e8063) (w 0xc27d81bf0072 0x1e8a013c00701e2 0x1bac01e860f0d7e 0x1a4c39780f108d2))))) (q (q (q (q (w 0x3c4048856b0c5e 0x1c01381bf039a 0x458c4007804a 0x2f32000c01b1762) (w 0x88404c856108fa 0x1240804027804a 0x18e4335816f03a6 0x9143ee403184a2)) (q (w 0x54c4cd8bcc8073 0xf426f804c807b 0x9c5a480310072 0x7427d81e10022) (w 0xc00a8001000e 0x31ac01e86488063 0x1a8c0e684eb0072 0x13ec01381e10ad6))) (q (q (w 0x7401880f1037e 0x54000800704a2 0x27e2000c1070006 0xfc41bd89c90272) (w 0x44c0b681e90da6 0xc08384fb045a 0x5613f8c7e800f 0x1cbc13186eb09a9)) (q (w 0x2e53d800b07f2 0x1664375896f0b9d 0x734005817504c6 0x84c00a810101e2) (w 0x5ac5e7871504ea 0x8b419f801b000e 0x13ec0088aab0336 0x9400081070a56)))) (q (q (q (w 0x1f1c02740018006 0x600180250002 0x1ec2001c2e70059 0x94439784c519b6) (w 0x1c6437a858d01b2 0x1ec42358720800f 0x94439789d90326 0x3640038b610462)) (q (w 0x40411e8bed0b1a 0x212408180110006 0x1e38c86f50ad6 0x254002891b02c5) (w 0x4040c6818b047a 0x1bd400380110006 0xa2001c1030e32 0x1c9c09b829903ee))) (q (q (w 0x2fd443540058e8e 0x1cdc07d82e70e46 0xcb40d68ab0800f 0x14f42dc85ca8017) (w 0x36340ad84c70886 0x168453940159b86 0x266c37585511406 0x301c23480048037)) (q (w 0x1638c8667179a 0x54002801b0e6d 0x8f4043800b02da 0x440038101031a) (w 0xc1cf86e90e16 0x1e82001c0010206 0xe3c627400586f2 0x1f7c57940079136)))))) (q (q (q (q (q (w 0x2e0d880030002 0x1451488a10f3d 0x1dca00ac0210046 0x763cf87a5135e) (w 0x72010c1a30655 0x400ec5e30db2 0x154401088de804b 0x6340318073002a)) (q (w 0x874173827310b2 0x1ba4012832315ee 0xc000839f0c72 0x400180050016) (w 0x199c00e80068017 0x36d439a401d8e32 0x1ba40008551043a 0x1c9c003801d073e))) (q (q (w 0x1c64333800b04a2 0x80a003c0030002 0x181c50082410d4e 0x304062812f11be) (w 0x146c0de81430382 0x5e445083130a32 0x1b643cf83b31276 0x1cc0c6400b8bc6)) (q (w 0x5e440d8c510362 0xb9c15480630026 0x290c57b811510b2 0x19f431c800b043a) (w 0x178c431839f0dd2 0x1740528ba2803b 0x24744b281f70626 0x1dcc5b08023019e)))) (q (q (q (w 0x1bcc371801d0efa 0x16f41cf86e919fe 0x9041548292803b 0x3840aa81488043) (w 0x7439b40238056 0x1e00380030002 0x296a00ecc270001 0xc4c28d82990696)) (q (w 0x1e7c1d981791142 0xab412481de804b 0x8468f829903fa 0x9410e801d189e) (w 0x1c9c1288001018a 0x199c2f186d910c6 0x1c39b801d8e32 0x1bf42e240038006))) (q (q (w 0xaac14940078562 0x147c0b240218482 0x6f40da84f50c0a 0x19c438d81c10182) (w 0x8437a85e30db2 0x9638c866702f2 0x1c041ef801109cd 0x3e458e82fd0676)) (q (w 0x178c36c856b1092 0x277c0ed8cb2804f 0x92428f88df05ee 0x19c013800f09ea) (w 0x84012805d00c6 0x1bd433385e30db2 0x3e00081790e32 0x6840de86071989))))) (q (q (q (q (w 0x27cc38d81c10182 0x140438c86f50ce2 0x962f186d902f2 0x241a007c00f0e75) (w 0x6842e14027851e 0x7f40ff88df0566 0x1cd2014c0270042 0xd446e400f801e)) (q (w 0xbdc56a81b30aae 0xe9c402402b8e36 0x7c4137870d0bb6 0x64189402d8106) (w 0x4ec119802d02f6 0x1c2c2b5862f0ce2 0x147438c86f50b1a 0x1c32016c39f0dfa))) (q (q (w 0x181c3bd826f18c6 0x17c5d182fd03e2 0x20c016805d00c6 0x1e0c5fc858d0a3a) (w 0x3c3be822916c2 0xe7c38c86fd0dea 0x313a018c0030002 0x327c1b5834d0346)) (q (w 0xd60bc88ff0a02 0xe61ef8b9309cd 0x13d4012403d87b6 0xd627a8034804b) (w 0x9b42f788df0055 0x244414b829900fe 0x352c189836b04be 0x18c033805f09ea)))) (q (q (q (w 0x16f42b18179004a 0x1c6433385e30db2 0xc01887350002 0xdac0d085288057) (w 0xc4c1a981fd0032 0xae01587268063 0xc0a088390dfd 0x5c419640038056)) (q (w 0xdac097402b80de 0x107c0978142807f 0x1bd4372800b0a36 0x352c1b581bd0e32) (w 0x5e418985e30db2 0x1600a80050083 0x218c00580411a3d 0x1c6437a85e30dca))) (q (q (w 0x8c3d0400b82f2 0x5e400285bd0016 0x178c36c886304d6 0x207c1588012800b) (w 0x1f4c3cf821d1486 0x1ba433e802b000a 0xc0008727073e 0x2e05e8046800b)) (q (w 0xd200ac06f0659 0x19c30386950dbe 0x5e42b1800b00c6 0x167c4f980330b7a) (w 0x1c6433385e30db2 0x1400780010e6a 0x17c311872a8047 0x9ac005802500c6))))))) (q (q (q (q (q (q (w 0x5e438c86670ac6 0x16f40118213002a 0x1cd40028003001e 0x802002c7270002) (w 0xc00286ff0282 0x504100801c8017 0x2c39b80050006 0x162d180068007)) (q (w 0xc4a003c0c70e75 0x178c36c8d4b007e 0x4ec02f873502f2 0x18c407889110256) (w 0x1c9c00180010c72 0x2e0db8a928007 0x18c4488869313a9 0x2c6408c400f8c72))) (q (q (w 0x7f2005c0010016 0x16c3974015886e 0x87400287da803b 0xc5c4b4839f1332) (w 0x874238874e8047 0x2e2200ac0b7002a 0x1c840d2801b05ce 0x6e1cf870b0dd2)) (q (w 0x6c68981a50e9d 0x54395801101ca 0x18bc534872f0276 0x194c33880b70ad6) (w 0x459980010c72 0xf2c25483e2802b 0x30e43e08a0f037a 0x4407287d104f6)))) (q (q (q (w 0xe7c385869f0be6 0x15ac33880c1017a 0x2574014401b8002 0x1bf4335801b0fb6) (w 0x2f431c8653073e 0x29a439786710182 0x6e000856b0c5e 0x176c08e81a50eb5)) (q (w 0x1ecc3cb87450bca 0x2dc00d8d4311aa 0x15ac31786710276 0x4011839f0e16) (w 0x5600080151666 0x19ac3d285a30051 0x18e4329839f0dfa 0x7fa00dc0c1017a))) (q (q (w 0x1439d402391be 0x1b0c3e84005873e 0xacc46f40258ec6 0x9c2e181ff0042) (w 0x4407280250b46 0x6c6ce81170a2a 0xe7c37e866b000a 0x18e43298001032a)) (q (w 0x1cbc33880c1017a 0x13ec2b5862f14d2 0x400180151666 0x13ec005801c800b) (w 0xf7c0fa86f6802b 0x1ba42a888170ada 0x145439b801b873e 0x21f200ec98f022e))))) (q (q (q (q (w 0x148425585f90952 0x256c3988249141e 0x6c00881630e76 0xe7c385806300be) (w 0x4d400e87190dea 0x13ec005805d001e 0x40018005002a 0x6a4105400b8e6e)) (q (w 0xf2007cb0514ba 0x34360805d067e 0x1cbc062839f0ce2 0x2c00884fb001e) (w 0x1c9c00180050002 0x148c69884e48007 0x290c19583ed0026 0x212410e891d103e))) (q (q (w 0x1ba431c86850ad6 0x1932002c551073e 0x2e03386391a32 0x32a006c9b70005) (w 0x1cdc000821d1666 0x2baa007c003136e 0x256200ac6311126 0xc0c001401b805a)) (q (w 0x604011401d801e 0x8610c8ac30c7a 0x8cc018816f009d 0x194c03c873509ea) (w 0x16f431c864d0256 0x1cb4000856300ce 0x760078003003a 0x2b0c302863d006d)))) (q (q (q (w 0x1632011c2191592 0x41469781ff0a8a 0x8432c8019002e 0x7439d40179586) (w 0x15ac34f80168033 0x18e432987190dea 0x2b042d1801780ce 0x2c34280790032)) (q (w 0xa2431c864d0256 0x34001800109fa 0x1fc475400b8e5a 0x19c403180c70102) (w 0x6638c86f51222 0x8603d807d15d9 0x2bd2012c063018d 0xbe432e858d031e))) (q (q (w 0x5ec0b986050b52 0x216411982150062 0x1c6437a87d70462 0x1e431c865300ce) (w 0x2162013c64d0256 0x1e431c8067002e 0x6a00bc64d0256 0x5c00dc5a309ea)) (q (w 0x19c01385a31582 0x9200bc6390d0a 0x235400d80190042 0x3400b87ad0f66) (w 0xa24000801d0016 0x2e00785630006 0x3e3e6834f0f89 0x4411e8d4d0f35)))))) (q (q (q (q (q (w 0x19c409d80b10542 0x1bd42b5862f00a6 0x2fc09940178e32 0x290c10e8012803b) (w 0xe7c37485bd15ee 0x4e27e87370002 0x13a2012c14b0029 0x44012805d0072)) (q (w 0x18e400080130a56 0xc005856b1092 0x5a44ab400d801a 0x7c000804f01c6) (w 0x2e6c071804e8027 0x18e400080150426 0x13a40ab804e802b 0x4400a805d0072))) (q (q (w 0x15ac424800d0026 0xc005801f0002 0x23ac13b81f0801b 0x30c20780ff0a0a) (w 0x1e43d287990f36 0x19c42b5862f0276 0x2bd2009c7190dea 0x2b140b282b904ee)) (q (w 0x1f1410a82190186 0x33c06587db0f76 0x19c409d80110026 0x14c2b5862f0512) (w 0x8406340138002 0x18c3df85a30032 0x1600287c0802b 0x2a4c38c86f502c5)))) (q (q (q (w 0x7c00e81f0803f 0x2bdc5218273000a 0x17c1df8289001e 0x44395801500c6) (w 0x2a4c02984fd0026 0x58a002c00109f6 0x2bdc521827303e2 0x28cc031805f0512)) (q (w 0x17400280ad067e 0x1cac00a856b0d5e 0x4c38c86f50022 0x427d8a9300a6) (w 0x3c06387da801f 0x14056833f1466 0x174031872b002a 0x2a4c2b586af0026))) (q (q (w 0x2c029800109f6 0x5a002c00d0006 0x72c0ce8bc303ee 0x1e943cf87a11276) (w 0x1b8c38c86d700a6 0x84099400f90ca 0x1c39d873112b6 0x400780cf00c6)) (q (w 0x3400287370022 0x8c06540058006 0x2fc06180c70276 0x194c2b5862f0032) (w 0x1e31c86851582 0x297428a82ed0e75 0x2ff408d400f89f6 0xc843cd840f13f6))))) (q (q (q (q (w 0xefc02987990022 0x15ac35186af09fa 0x1c3974013801e 0x400780130e76) (w 0x3400184fd0512 0xa82003c00b000a 0x32406a840701d2 0x3e0ea803b0012)) (q (w 0x4e02986ab0f39 0x18c01081f10b19 0x6c56085a30032 0x15c08f87b10f96) (w 0xa24004802f0026 0x1c6437a86390d0a 0x2bc388400983aa 0x3c4150804b0252))) (q (q (w 0x4ec50c881d08d6 0x17419d83b70776 0x119c3808a651262 0x236400483f905fa) (w 0x14c00081d5001e 0x1bd42b5862f000a 0x2c00680070e32 0x1b843db40018006)) (q (w 0x15c08f87b10f82 0x2cbc532400983f6 0x7ec008800907f2 0xc00280070002) (w 0x1cc2000c00d0016 0x400882510682 0x22b400040038e5a 0x1e4168000800b)))) (q (q (w 0xc00084f90009 0x1741794005800e 0x15ac35188950926 0x103c07a8825067e) (w 0x14c39380c50e62 0x3ec197400784a2 0x440a080070e46 0x41c00080050006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h8 h31 h55 h59 h61 h72 h79 h92 h95 h108 h117 h123 h125 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u53 := (R (R (R Z3913 u8 8) u72 72) u117 117)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have good : Claims4 f s2521806 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1156,(R Z2061 u72 72),Z3323⟩,⟨(R u1 Z424 1),(R u82 Z1331 82),(R u108 Z2270 108),Z3616⟩,⟨(R u15 Z634 15),Z1527,(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R Z941 u17 17),(R u108 (R u98 Z1840 98) 108),(R (R Z2910 u119 119) u128 128),Z4047⟩⟩,⟨⟨(R u65 Z126 65),Z1200,Z2094,Z3439⟩,⟨Z489,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2329,Z3692⟩,⟨Z699,(R Z1628 u31 31),Z2664,(R (R Z3895 u8 8) u72 72)⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),Z2965,Z4075⟩⟩,⟨⟨(R u65 Z231 65),Z1239,(R u98 Z2152 98),Z3505⟩,⟨(R u15 Z529 15),Z1418,Z2364,Z3758⟩,⟨Z777,Z1751,(R Z2699 u114 114),Z3924⟩,⟨(R Z1044 u17 17),Z1962,(R (R Z3092 u44 44) u59 59),Z4124⟩⟩,⟨⟨(R u15 Z315 15),Z1277,(R u108 Z2250 108),Z3566⟩,⟨Z565,(R u125 Z1492 125),Z2435,Z3801⟩,⟨(R (R Z825 u72 72) u79 79),(R Z1794 u97 97),(R (R (R Z2804 u114 114) u117 117) u126 126),Z3952⟩,⟨(R u82 Z1107 82),Z2013,(R u63 Z3235 63),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1176 u95 95),Z2065,Z3328⟩,⟨(R u65 Z441 65),Z1341,Z2276,Z3632⟩,⟨Z652,Z1534,(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨Z952,(R u53 Z1860 53),Z2922,Z4054⟩⟩,⟨⟨(R u65 Z130 65),Z1210,Z2106,Z3462⟩,⟨Z497,Z1395,(R u62 Z2335 62),Z3716⟩,⟨Z720,Z1646,(R Z2673 u50 50),(R (R Z3902 u8 8) u72 72)⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),(R u62 Z2972 62),Z4104⟩⟩,⟨⟨(R u65 Z238 65),Z1251,(R u98 Z2160 98),Z3536⟩,⟨Z541,Z1453,(R Z2378 u126 126),Z3763⟩,⟨(R u15 Z783 15),Z1765,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3930⟩,⟨Z1063,(R Z1979 u55 55),(R u108 Z3111 108),Z4131⟩⟩,⟨⟨(R Z323 u8 8),(R Z1287 u81 81),(R u108 Z2255 108),Z3578⟩,⟨(R u108 Z595 108),Z1501,(R Z2460 u44 44),Z3826⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),Z2878,Z3959⟩,⟨(R u82 Z1115 82),Z2019,(R u63 (R u62 Z3267 62) 63),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1181 u95 95) u119 119),Z2077,Z3339⟩,⟨(R u65 Z449 65),Z1355,(R Z2300 u61 61),Z3641⟩,⟨Z664,(R Z1549 u126 126),(R (R Z2645 u119 119) u123 123),Z3876⟩,⟨Z963,(R Z1874 u33 33),(R (R Z2938 u59 59) u61 61),Z4061⟩⟩,⟨⟨(R u1 Z205 1),Z1217,(R Z2115 u97 97),Z3467⟩,⟨Z512,Z1401,(R u62 Z2343 62),Z3724⟩,⟨(R u15 Z726 15),(R (R Z1656 u95 95) u128 128),Z2681,(R (R Z3908 u8 8) u72 72)⟩,⟨Z1023,(R u98 Z1942 98),Z2994,Z4111⟩⟩,⟨⟨Z282,(R Z1260 u17 17),(R (R Z2193 u44 44) u59 59),Z3542⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),(R u63 Z2390 63),Z3774⟩,⟨Z790,(R Z1770 u33 33),(R u62 (R u53 Z2755 53) 62),Z3937⟩,⟨Z1076,Z1991,(R u127 (R u125 Z3166 125) 127),Z4139⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u18 Z1297 18),(R u108 Z2259 108),Z3589⟩,⟨Z618,Z1506,(R (R Z2485 u111 111) u128 128),Z3833⟩,⟨Z922,(R u34 Z1815 34),(R Z2884 u55 55),Z4034⟩,⟨Z1129,Z2039,(R u63 Z3271 63),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1187,(R Z2088 u33 33),Z3417⟩,⟨Z459,(R (R Z1367 u31 31) u59 59),(R u125 Z2319 125),Z3680⟩,⟨(R Z670 u79 79),Z1617,Z2653,Z3883⟩,⟨(R u18 Z971 18),Z1893,(R u125 Z2955 125),Z4068⟩⟩,⟨⟨(R u1 Z212 1),(R Z1231 u72 72),(R u34 Z2135 34),Z3495⟩,⟨(R u15 Z519 15),Z1407,Z2356,Z3739⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1736 98),Z2692,(R (R Z3915 u8 8) u72 72)⟩,⟨Z1037,(R u98 Z1949 98),(R (R Z3016 u114 114) u126 126),Z4118⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1267,(R u108 Z2200 108),Z3553⟩,⟨(R Z560 u79 79),(R u125 Z1480 125),(R u63 (R u15 Z2398 15) 63),Z3789⟩,⟨Z816,Z1789,(R u62 Z2767 62),Z3946⟩,⟨(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),(R u62 (R Z3198 u61 61) 62),Z4162⟩⟩,⟨⟨(R u1 Z417 1),Z1311,(R u108 Z2266 108),Z3596⟩,⟨(R u15 Z630 15),(R u62 Z1513 62),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3849⟩,⟨Z935,(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),Z4040⟩,⟨(R (R Z1151 u31 31) u55 55),Z2045,Z3317,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1158,(R Z2062 u72 72),Z3324⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),(R u108 Z2271 108),Z3618⟩,⟨Z643,Z1528,(R (R Z2619 u55 55) u59 59),Z3863⟩,⟨Z948,Z1852,(R Z2911 u128 128),Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R Z1203 u8 8),Z2100,Z3445⟩,⟨Z491,(R (R Z1391 u92 92) u123 123),Z2330,Z3697⟩,⟨Z707,(R Z1629 u31 31),Z2665,(R (R Z3896 u8 8) u72 72)⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),(R u62 Z2966 62),Z4076⟩⟩,⟨⟨(R u65 Z232 65),Z1242,(R u108 (R u98 Z2154 98) 108),Z3506⟩,⟨(R u15 Z530 15),Z1420,Z2368,Z3759⟩,⟨(R u15 Z778 15),Z1754,(R u53 Z2710 53),Z3925⟩,⟨Z1051,Z1965,(R Z3093 u59 59),Z4127⟩⟩,⟨⟨(R u15 Z317 15),(R Z1282 u81 81),(R u108 Z2252 108),Z3572⟩,⟨(R Z588 u44 44),(R u125 Z1493 125),(R Z2456 u44 44),Z3803⟩,⟨(R (R Z828 u72 72) u79 79),(R Z1795 u97 97),Z2859,Z3955⟩,⟨(R u82 Z1109 82),Z2014,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1177 u95 95) u119 119),Z2067,Z3333⟩,⟨(R u65 Z443 65),Z1343,Z2294,Z3633⟩,⟨Z653,Z1538,(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨Z960,(R u53 Z1866 53),(R (R Z2933 u59 59) u61 61),Z4055⟩⟩,⟨⟨Z175,Z1212,(R Z2111 u97 97),Z3463⟩,⟨Z498,Z1398,(R u62 Z2337 62),Z3718⟩,⟨Z721,(R (R Z1653 u92 92) u95 95),Z2678,(R (R Z3903 u8 8) u72 72)⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),(R u62 Z2977 62),Z4105⟩⟩,⟨⟨(R u65 Z239 65),Z1254,(R u98 Z2161 98),Z3538⟩,⟨Z542,Z1455,(R Z2379 u126 126),Z3764⟩,⟨(R u15 Z784 15),Z1766,(R (R (R u53 Z2724 53) u55 55) u61 61),Z3931⟩,⟨(R (R Z1071 u81 81) u117 117),(R Z1982 u55 55),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4135⟩⟩,⟨⟨Z342,Z1288,(R u108 Z2256 108),Z3579⟩,⟨(R u108 Z598 108),Z1502,(R u108 Z2472 108),Z3829⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R Z2880 u55 55),Z4017⟩,⟨(R u82 Z1119 82),Z2025,(R u63 (R u62 Z3268 62) 63),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,Z2080,Z3341⟩,⟨(R u65 Z450 65),(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3642⟩,⟨(R Z666 u79 79),(R Z1550 u126 126),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨(R Z964 u81 81),Z1880,(R u125 Z2943 125),Z4062⟩⟩,⟨⟨(R u1 Z206 1),Z1223,(R u34 Z2122 34),Z3488⟩,⟨(R u15 Z513 15),Z1403,(R u62 Z2345 62),Z3733⟩,⟨(R u15 Z729 15),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2682,(R (R Z3909 u8 8) u72 72)⟩,⟨Z1025,(R u98 Z1943 98),Z2995,Z4112⟩⟩,⟨⟨Z283,Z1262,(R (R Z2195 u44 44) u59 59),Z3543⟩,⟨Z554,(R (R Z1471 u31 31) u61 61),(R u63 (R u15 Z2392 15) 63),Z3784⟩,⟨Z793,Z1777,(R u53 Z2757 53),Z3938⟩,⟨(R u18 Z1077 18),Z1997,(R (R u125 (R Z3175 u117 117) 125) u126 126),Z4154⟩⟩,⟨⟨Z406,(R u18 Z1299 18),(R u108 Z2261 108),Z3591⟩,⟨(R u15 Z621 15),(R u62 Z1507 62),Z2488,Z3835⟩,⟨Z924,(R u98 Z1826 98),Z2897,Z4035⟩,⟨Z1130,Z2040,(R u63 Z3272 63),Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1189,(R Z2089 u33 33),Z3424⟩,⟨(R Z484 u2 2),Z1381,(R u125 Z2321 125),Z3683⟩,⟨Z671,Z1618,Z2654,Z3884⟩,⟨(R u18 Z972 18),(R (R Z1901 u97 97) u117 117),(R u125 Z2956 125),Z4069⟩⟩,⟨⟨(R u65 Z221 65),(R Z1234 u72 72),(R u34 Z2137 34),Z3496⟩,⟨Z522,Z1412,Z2357,Z3741⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1739 98),Z2693,(R (R Z3916 u8 8) u72 72)⟩,⟨(R u53 Z1038 53),(R u98 Z1950 98),(R (R Z3017 u114 114) u126 126),Z4120⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1271,(R u108 Z2205 108),Z3559⟩,⟨(R Z561 u79 79),(R u125 Z1482 125),(R u63 Z2399 63),Z3793⟩,⟨Z819,Z1790,(R u62 Z2768 62),Z3949⟩,⟨(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),(R u62 (R Z3199 u61 61) 62),Z4163⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1319 82),(R u108 Z2267 108),Z3613⟩,⟨(R u15 Z631 15),(R u62 Z1515 62),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3854⟩,⟨Z936,(R u108 (R u98 Z1836 98) 108),(R (R Z2907 u119 119) u128 128),Z4041⟩,⟨(R (R Z1153 u31 31) u55 55),Z2051,Z3318,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1161,(R Z2063 u72 72),Z3325⟩,⟨(R u65 Z434 65),(R u82 Z1334 82),(R u108 Z2273 108),Z3619⟩,⟨Z650,Z1529,(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨Z950,Z1854,Z2912,Z4050⟩⟩,⟨⟨(R u65 Z128 65),(R Z1205 u8 8),Z2102,Z3452⟩,⟨Z492,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2331,Z3703⟩,⟨Z718,(R Z1630 u31 31),(R Z2670 u50 50),(R (R Z3900 u8 8) u72 72)⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),Z2968,Z4077⟩⟩,⟨⟨(R u65 Z233 65),Z1247,(R u108 (R u98 Z2157 98) 108),Z3517⟩,⟨(R u15 Z531 15),Z1447,Z2370,Z3760⟩,⟨(R u15 Z780 15),Z1763,(R u53 Z2719 53),Z3928⟩,⟨Z1052,Z1969,(R (R Z3094 u44 44) u59 59),Z4129⟩⟩,⟨⟨(R u15 Z318 15),(R Z1285 u81 81),(R u108 Z2253 108),Z3574⟩,⟨(R Z590 u44 44),(R Z1494 u95 95),(R Z2458 u44 44),Z3806⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1796 u97 97),Z2872,Z3957⟩,⟨(R u82 Z1113 82),Z2016,(R u63 (R u62 Z3265 62) 63),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1179 u95 95) u119 119),Z2070,Z3335⟩,⟨(R u65 Z446 65),Z1344,(R Z2297 u61 61),Z3637⟩,⟨Z654,Z1540,(R Z2643 u119 119),Z3874⟩,⟨Z961,Z1867,(R (R Z2934 u59 59) u61 61),Z4056⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1213,(R Z2112 u97 97),Z3464⟩,⟨(R Z507 u66 66),Z1399,(R u62 Z2339 62),Z3719⟩,⟨Z722,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2679,(R (R Z3906 u8 8) u72 72)⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),(R u62 Z2978 62),Z4108⟩⟩,⟨⟨Z244,(R Z1256 u17 17),Z2170,Z3539⟩,⟨Z546,Z1464,(R Z2380 u126 126),Z3765⟩,⟨(R u15 Z787 15),(R Z1768 u33 33),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3934⟩,⟨(R (R Z1072 u81 81) u117 117),(R Z1983 u55 55),(R u127 (R u125 Z3162 125) 127),Z4137⟩⟩,⟨⟨Z345,(R u18 Z1290 18),(R u108 Z2257 108),Z3582⟩,⟨(R u108 Z604 108),Z1503,(R u108 Z2474 108),Z3830⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1811 34),(R Z2881 u55 55),Z4022⟩,⟨(R u82 Z1120 82),Z2028,(R u63 Z3269 63),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1184,Z2083,Z3385⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u59 59),(R u125 Z2310 125),Z3651⟩,⟨(R Z667 u79 79),(R Z1551 u126 126),Z2647,Z3881⟩,⟨(R Z966 u81 81),Z1882,(R u125 Z2945 125),Z4063⟩⟩,⟨⟨(R u1 Z207 1),Z1226,(R u34 Z2125 34),Z3489⟩,⟨(R u15 Z517 15),Z1404,(R u62 Z2348 62),Z3735⟩,⟨(R u15 Z735 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2690,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u53 Z1027 53),(R u98 Z1944 98),Z3007,Z4114⟩⟩,⟨⟨Z293,Z1264,(R Z2196 u59 59),Z3545⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3786⟩,⟨Z796,Z1778,(R u62 (R u53 Z2761 53) 62),Z3944⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R u62 Z3192 62),Z4155⟩⟩,⟨⟨(R u1 Z411 1),(R u18 Z1303 18),(R u108 Z2262 108),Z3594⟩,⟨(R u15 Z622 15),(R u62 Z1509 62),(R u53 Z2499 53),Z3837⟩,⟨Z926,(R u108 (R u98 Z1827 98) 108),Z2898,Z4038⟩,⟨Z1132,Z2042,(R u63 Z3273 63),Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1191,Z2091,Z3432⟩,⟨Z486,(R (R Z1388 u92 92) u95 95),(R u125 Z2322 125),Z3684⟩,⟨Z681,Z1620,Z2655,Z3885⟩,⟨(R u18 Z974 18),(R (R Z1903 u97 97) u117 117),Z2958,Z4070⟩⟩,⟨⟨(R u65 Z225 65),Z1235,(R u108 (R u98 Z2145 98) 108),Z3498⟩,⟨(R u15 Z524 15),Z1413,Z2359,Z3749⟩,⟨(R (R u15 Z749 15) u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2696 u114 114),Z3918⟩,⟨(R u53 Z1039 53),Z1955,Z3071,Z4121⟩⟩,⟨⟨Z300,Z1273,Z2211,Z3560⟩,⟨(R Z563 u79 79),(R u125 Z1483 125),(R u63 (R u15 Z2401 15) 63),Z3794⟩,⟨Z822,Z1791,Z2795,Z3950⟩,⟨(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),(R u62 (R Z3200 u61 61) 62),Z4165⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1322 82),(R u108 Z2268 108),Z3614⟩,⟨(R u15 Z632 15),(R u62 Z1516 62),Z2594,Z3858⟩,⟨Z937,(R u98 Z1837 98),(R Z2908 u119 119),Z4044⟩,⟨(R (R Z1154 u31 31) u55 55),Z2054,Z3319,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1167,Z2064,Z3327⟩,⟨(R u65 Z440 65),(R Z1337 u92 92),(R u108 Z2275 108),Z3620⟩,⟨Z651,Z1532,Z2630,Z3866⟩,⟨Z951,(R u53 Z1855 53),Z2921,Z4053⟩⟩,⟨⟨(R u65 Z129 65),(R Z1208 u8 8),Z2103,Z3460⟩,⟨Z495,(R (R Z1393 u95 95) u123 123),(R u62 Z2332 62),Z3706⟩,⟨Z719,(R Z1631 u31 31),(R Z2671 u50 50),(R (R Z3901 u8 8) u72 72)⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z2969,Z4103⟩⟩,⟨⟨(R u65 Z237 65),Z1248,(R u108 (R u98 Z2158 98) 108),Z3524⟩,⟨Z536,Z1452,(R Z2376 u126 126),Z3762⟩,⟨(R u15 Z781 15),Z1764,(R (R (R u53 Z2721 53) u55 55) u61 61),Z3929⟩,⟨Z1057,Z1971,(R (R Z3096 u44 44) u59 59),Z4130⟩⟩,⟨⟨(R u15 Z320 15),(R Z1286 u81 81),(R u108 Z2254 108),Z3575⟩,⟨Z592,Z1500,Z2459,Z3823⟩,⟨(R u82 Z906 82),Z1799,Z2875,Z3958⟩,⟨(R u82 Z1114 82),Z2017,(R u63 (R u62 Z3266 62) 63),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1180 u95 95) u119 119),Z2076,Z3337⟩,⟨(R u65 Z447 65),Z1349,(R Z2299 u61 61),Z3639⟩,⟨Z663,(R Z1548 u126 126),(R Z2644 u123 123),Z3875⟩,⟨Z962,(R u53 Z1872 53),(R (R Z2935 u59 59) u61 61),Z4059⟩⟩,⟨⟨Z194,Z1215,(R Z2114 u97 97),Z3465⟩,⟨(R Z509 u66 66),Z1400,(R u62 Z2341 62),Z3722⟩,⟨Z723,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2680,(R (R Z3907 u8 8) u72 72)⟩,⟨(R Z1021 u92 92),(R u98 Z1938 98),(R Z2989 u50 50),Z4110⟩⟩,⟨⟨Z281,(R Z1259 u17 17),(R (R Z2191 u44 44) u59 59),Z3540⟩,⟨Z547,(R (R Z1469 u31 31) u61 61),(R u63 Z2385 63),Z3773⟩,⟨Z789,(R Z1769 u33 33),Z2753,Z3936⟩,⟨(R (R Z1074 u81 81) u117 117),(R Z1984 u55 55),(R u127 (R u125 Z3163 125) 127),Z4138⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R u18 Z1293 18),(R u108 Z2258 108),Z3585⟩,⟨(R Z612 u92 92),(R u62 Z1504 62),(R u108 Z2479 108),Z3832⟩,⟨Z917,(R u34 Z1812 34),(R Z2883 u55 55),Z4032⟩,⟨Z1126,(R Z2034 u8 8),(R u63 Z3270 63),Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1186,(R Z2086 u33 33),Z3412⟩,⟨Z455,(R (R Z1366 u31 31) u59 59),(R u125 Z2312 125),Z3670⟩,⟨(R Z668 u79 79),Z1606,Z2652,Z3882⟩,⟨(R Z967 u81 81),Z1887,Z2947,Z4067⟩⟩,⟨⟨(R u1 Z211 1),(R Z1229 u72 72),(R u34 Z2134 34),Z3493⟩,⟨(R u15 Z518 15),Z1406,Z2351,Z3738⟩,⟨(R (R u15 Z745 15) u31 31),(R u98 Z1735 98),Z2691,(R (R Z3914 u8 8) u72 72)⟩,⟨(R u53 Z1032 53),(R u98 Z1948 98),(R (R Z3012 u114 114) u126 126),Z4115⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1265,(R u108 Z2198 108),Z3546⟩,⟨(R Z559 u79 79),Z1478,(R u63 Z2396 63),Z3787⟩,⟨Z815,Z1780,(R u62 (R u53 Z2762 53) 62),Z3945⟩,⟨(R u18 Z1083 18),(R Z2006 u111 111),(R u62 Z3194 62),Z4156⟩⟩,⟨⟨(R u1 Z414 1),(R u18 Z1306 18),(R u108 Z2265 108),Z3595⟩,⟨Z628,(R u62 Z1510 62),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3848⟩,⟨Z934,(R u98 Z1828 98),Z2904,Z4039⟩,⟨Z1141,Z2043,(R u63 Z3274 63),Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1197,Z2093,Z3437⟩,⟨Z488,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2324 u111 111),Z3686⟩,⟨Z694,Z1623,Z2656,Z3886⟩,⟨(R u18 Z981 18),Z1905,(R Z2962 u123 123),Z4073⟩⟩,⟨⟨(R u65 Z226 65),Z1236,(R u98 Z2148 98),Z3500⟩,⟨(R u15 Z525 15),Z1415,Z2362,Z3756⟩,⟨(R (R u15 Z750 15) u31 31),Z1746,(R Z2697 u114 114),Z3923⟩,⟨(R u53 Z1043 53),Z1958,Z3086,Z4122⟩⟩,⟨⟨(R u15 Z314 15),Z1274,(R (R Z2222 u111 111) u123 123),Z3561⟩,⟨(R Z564 u79 79),(R u125 Z1491 125),(R u63 (R u15 Z2402 15) 63),Z3800⟩,⟨(R (R Z824 u72 72) u79 79),Z1792,(R (R (R Z2801 u114 114) u117 117) u126 126),Z3951⟩,⟨(R u82 Z1103 82),Z2011,(R u62 (R Z3201 u61 61) 62),(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1323 82),(R u108 Z2269 108),Z3615⟩,⟨(R u15 Z633 15),(R u62 Z1520 62),(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R Z940 u17 17),(R u108 (R u98 Z1839 98) 108),(R (R Z2909 u119 119) u128 128),Z4046⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2060 u72 72),Z3321,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
