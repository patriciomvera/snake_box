import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2437832 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101717107957927) (lf 860261) (lf 15369175064)) (node (lf 14161240211) (lf 12684992669) (lf 1135041811574325428) (lf 12214648886)) (node (lf 17044242358287) (lf 52232238784587) (lf 3178789) (lf 16912449648)) (node (lf 10994736873683535806474) (lf 66526426882073) (lf 3506539) (lf 10994736873683535806474))) (node (node (lf 13355835527) (lf 11511025036863824265240) (lf 66527500754985) (lf 15369207836)) (node (lf 30238650327059) (lf 1745101) (lf 14020102025498824900668) (lf 14362001475)) (node (lf 1286297) (lf 62127843434513) (lf 3522871) (lf 1286297)) (node (lf 15906250925) (lf 136904298930329) (lf 3309941) (lf 15906250925))) (node (node (lf 13624500363) (lf 32439015923739) (lf 68726792478797) (lf 10604068894)) (node (lf 7895918115861830975622) (lf 7047028807) (lf 3162371) (lf 123159664394326)) (node (lf 1384611) (lf 7852433491) (lf 3342661) (lf 1384611)) (node (lf 3691421747) (lf 68725718491165) (lf 3383707) (lf 3691421747))) (node (node (lf 10671480967) (lf 68723570860085) (lf 203417436569650) (lf 1335398)) (node (lf 10537361555) (lf 1679437) (lf 3457297) (lf 868453)) (node (lf 1384489) (lf 12617996333166656798742) (lf 3408225) (lf 1384489)) (node (lf 7852204085) (lf 1843297) (lf 9664512016) (lf 7852204085)))) (node (node (node (lf 1204363) (lf 101167352135846) (lf 1941733) (lf 136349643374616)) (node (lf 10182981059645284720658) (lf 1548473) (lf 13872528070710125199416) (lf 138550679928886)) (node (lf 10551960965571011592206) (lf 43435743043599) (lf 3326245) (lf 10551960965571011592206)) (node (lf 837764100167843978) (lf 66526963769417) (lf 3408241) (lf 837764100167843978))) (node (node (lf 13745036271623) (lf 12416639145) (lf 136904835670185) (lf 136349911810076)) (node (lf 47832447049751) (lf 1630279) (lf 139104597410012) (lf 868419)) (node (lf 15100747921) (lf 62127843385361) (lf 3391803) (lf 15100747921)) (node (lf 1450151) (lf 14765670602) (lf 3408249) (lf 1450151))) (node (node (lf 1171471) (lf 1414162721943142426) (lf 110016382146554406048989228) (lf 12214255651)) (node (lf 10330573028832560988180) (lf 14564270279) (lf 3260675) (lf 14362165334)) (node (lf 1876137) (lf 14564368595) (lf 3244363) (lf 1876137)) (node (lf 3691405331) (lf 16980353237) (lf 3506559) (lf 3691405331))) (node (node (lf 10035389090457605734408) (lf 68723570810909) (lf 8389599349) (lf 1335408)) (node (lf 102815008776331) (lf 6241787981) (lf 3211543) (lf 16643981413)) (node (lf 3825606697) (lf 118211661586583) (lf 3539297) (lf 3825606697)) (node (lf 12416622771) (lf 12987084341976450695256) (lf 138548129792016) (lf 12416622771)))) (node (node (node (lf 1105927) (lf 1515577) (lf 1612345848116297766) (lf 10940022812)) (node (lf 1237015) (lf 581699) (lf 136905574121688) (lf 12483076154)) (node (lf 87421510402190) (lf 12322848423038629232654) (lf 3309867) (lf 87421510402190)) (node (lf 3020251149) (lf 136903762043093) (lf 3506545) (lf 3020251149))) (node (node (lf 5033287691) (lf 16711622837) (lf 1630362445917470794) (lf 100066161770526)) (node (lf 100615582834823) (lf 56630687883271) (lf 1056863) (lf 15033172046)) (node (lf 319523) (lf 5839167571) (lf 3522875) (lf 319523)) (node (lf 1450033) (lf 14094516378) (lf 3539321) (lf 1450033))) (node (node (lf 43431850270727) (lf 102816351084699) (lf 70926084186217) (lf 639011)) (node (lf 17044376608779) (lf 15638143177) (lf 3416479) (lf 15033213024)) (node (lf 1026919682631073954) (lf 16443449557) (lf 3162451) (lf 1026919682631073954)) (node (lf 819754100241744018) (lf 139103322218701) (lf 86871082516496) (lf 819754100241744018))) (node (node (lf 3422740499) (lf 12685107373) (lf 8389566517) (lf 16912769148)) (node (lf 12550627467) (lf 14027432139) (lf 3440925) (lf 868454)) (node (lf 15637749927) (lf 118761685827734) (lf 3424615) (lf 15637749927)) (node (lf 16443187381) (lf 15101305049) (lf 10939990040) (lf 16443187381)))) (node (node (node (lf 4765048839) (lf 66524279136297) (lf 66528037642343) (lf 10469621788)) (node (lf 30238650343447) (lf 11953940565911115726914) (lf 1121530463204868280) (lf 12483166266)) (node (lf 1302681) (lf 53331750412361) (lf 3408183) (lf 1302681)) (node (lf 11879686315) (lf 136903762043081) (lf 3473779) (lf 11879686315))) (node (node (lf 80396297311661228071944203) (lf 9150418326558640242840) (lf 1941613) (lf 123155906297886)) (node (lf 118208171532423) (lf 13423403142) (lf 8658067553) (lf 868430)) (node (lf 1368227) (lf 14295916691) (lf 3178821) (lf 1368227)) (node (lf 1450153) (lf 68725987057741) (lf 3391869) (lf 1450153))) (node (node (lf 9961593089371192508422) (lf 103366643761306) (lf 13577380161132188794928) (lf 15033172003)) (node (lf 32437673615379) (lf 12175202411205714526218) (lf 3547567) (lf 15033303136)) (node (lf 10847144904496058220550) (lf 48934106488855) (lf 3424599) (lf 10847144904496058220550)) (node (lf 3825639475) (lf 6510338079) (lf 9664315408) (lf 3825639475))) (node (node (lf 10403111059) (lf 139100906021037) (lf 139104933028053) (lf 117659958689846)) (node (lf 10478164998020038606860) (lf 14832771277) (lf 3440927) (lf 917610)) (node (lf 1400875) (lf 48934106603545) (lf 3359083) (lf 1400875)) (node (lf 1396146674501828646) (lf 7181492323) (lf 10201186328) (lf 1396146674501828646))))) (node (node (node (node (lf 1138823) (lf 101717107957911) (lf 893029) (lf 10201382936)) (node (lf 14161436819) (lf 16980091053) (lf 2039929) (lf 12214681654)) (node (lf 1288081172555055126) (lf 44535523139599) (lf 3195173) (lf 138555109113976)) (node (lf 12550774955) (lf 66526963769429) (lf 3309933) (lf 12550774955))) (node (node (lf 11208417415) (lf 11511308765289616048152) (lf 66528037642313) (lf 10469818396)) (node (lf 47830836371475) (lf 1876173) (lf 14020102025498824769596) (lf 15033172035)) (node (lf 1286289) (lf 53331750395921) (lf 3178809) (lf 1286289)) (node (lf 15906349229) (lf 9150562459341049888920) (lf 3342709) (lf 15906349229))) (node (node (lf 15944059559947) (lf 1414163272303001642) (lf 68726792478765) (lf 10604118046)) (node (lf 7896026202252887867526) (lf 5973352521) (lf 3187075) (lf 14362124374)) (node (lf 1417379) (lf 6241853525) (lf 3211591) (lf 1417379)) (node (lf 3959857203) (lf 15101305045) (lf 3408255) (lf 3959857203))) (node (node (lf 711647915559436422) (lf 33539064438813) (lf 203417436438578) (lf 868387)) (node (lf 12550643867) (lf 5436448843) (lf 3490065) (lf 1876074)) (node (lf 3288670247) (lf 12617996332616565440534) (lf 3440993) (lf 3288670247)) (node (lf 7852236853) (lf 53332690051161) (lf 9664544784) (lf 7852236853)))) (node (node (node (lf 1335435) (lf 101167352135830) (lf 2007269) (lf 138548666662936)) (node (lf 86321931657363) (lf 1548465) (lf 13872528070710125068344) (lf 12482887738)) (node (lf 10671579287) (lf 12322848423588720623686) (lf 3309863) (lf 10671579287)) (node (lf 1417261) (lf 53332287234073) (lf 3441009) (lf 1417261))) (node (node (lf 1138699) (lf 12416639129) (lf 128108407095464) (lf 138548935098396)) (node (lf 84023517546404981246148614) (lf 56630151028807) (lf 139104597409980) (lf 917571)) (node (lf 1843353) (lf 62128917192721) (lf 3440955) (lf 1843353)) (node (lf 1400999) (lf 120960373571738) (lf 3424633) (lf 1400999))) (node (node (lf 17043571204107) (lf 103916399648939) (lf 139104127393965) (lf 12215148598)) (node (lf 14563877015) (lf 15638012103) (lf 3293443) (lf 14362214486)) (node (lf 1482925) (lf 14832804051) (lf 3359055) (lf 1482925)) (node (lf 102816619602099) (lf 16980353229) (lf 3539327) (lf 102816619602099))) (node (node (lf 7674638247921714299016) (lf 68723570745373) (lf 8121131093) (lf 16643981347)) (node (lf 10671579275) (lf 7315529805) (lf 3490073) (lf 16644874360)) (node (lf 7046832169) (lf 118761685926086) (lf 3309923) (lf 7046832169)) (node (lf 12685058227) (lf 12987084341976450695248) (lf 85772107743256) (lf 12685058227)))) (node (node (node (lf 1543626759) (lf 31339772813337) (lf 1612345848116068390) (lf 100066027552796)) (node (lf 17044108140563) (lf 614467) (lf 136905574121656) (lf 15369453626)) (node (lf 10671595673) (lf 1712209) (lf 3326251) (lf 10671595673)) (node (lf 7315234859) (lf 123709622509769) (lf 3359091) (lf 7315234859))) (node (node (lf 2885902347) (lf 12416524441) (lf 1630362445917470762) (lf 102265185058846)) (node (lf 118209782161559) (lf 98530627489893313900199942) (lf 25636634718) (lf 827470)) (node (lf 352291) (lf 5839151123) (lf 3326269) (lf 352291)) (node (lf 62125695672337) (lf 1810525) (lf 3187075) (lf 62125695672337))) (node (node (lf 43432789811215) (lf 846779546229620890) (lf 62129722695761) (lf 1335374)) (node (lf 32437673631771) (lf 1663051) (lf 3449251) (lf 15369764960)) (node (lf 1368103) (lf 14564368533) (lf 3277139) (lf 1368103)) (node (lf 837768498751226002) (lf 9298167940976408625308) (lf 10939924496) (lf 837768498751226002))) (node (node (lf 5570224147) (lf 12685107357) (lf 68727597867093) (lf 102266795671606)) (node (lf 6862900449933387776138) (lf 14832738507) (lf 3522845) (lf 917606)) (node (lf 12416589993) (lf 118211594469526) (lf 3457383) (lf 12416589993)) (node (lf 16443220149) (lf 15101305041) (lf 100065759117336) (lf 16443220149)))) (node (node (node (lf 10134560903) (lf 66524279136281) (lf 62129454243913) (lf 117658213859356)) (node (lf 47830836387863) (lf 1679561) (lf 2072701) (lf 136351925076026)) (node (lf 15100797081) (lf 44535523123217) (lf 3424567) (lf 15100797081)) (node (lf 12684992683) (lf 136903762043033) (lf 3539315) (lf 12684992683))) (node (node (lf 10403045515) (lf 1531963) (lf 68727060930667) (lf 10604027934)) (node (lf 118209782210711) (lf 1646665) (lf 8658034801) (lf 917582)) (node (lf 1400995) (lf 14430134419) (lf 3195205) (lf 1400995)) (node (lf 1450129) (lf 53332555702301) (lf 3416479) (lf 1450129))) (node (node (lf 9731956875) (lf 102816283967642) (lf 13577380161131920359472) (lf 15033720928)) (node (lf 32437673615371) (lf 12175328511995280900106) (lf 3383707) (lf 136354475212896)) (node (lf 12282306727) (lf 47834326425623) (lf 3490135) (lf 12282306727)) (node (lf 4094074931) (lf 6376054863) (lf 117657408552976) (lf 4094074931))) (node (node (lf 12013723795) (lf 139100906021021) (lf 139104933028021) (lf 123157516910646)) (node (lf 10478164998020038557708) (lf 15906513101) (lf 3473695) (lf 16643981418)) (node (lf 58827831877675) (lf 53332287348809) (lf 3391851) (lf 58827831877675)) (node (lf 1396146674501828630) (lf 106993846205060452603936802) (lf 117657945423896) (lf 1396146674501828630))))) (node (node (node (node (lf 1204359) (lf 100617327796375) (lf 958565) (lf 10201415704)) (node (lf 7748434236364146507923) (lf 16980091037) (lf 66528306077785) (lf 12214730806)) (node (lf 1288081172555055118) (lf 44535523106831) (lf 3227941) (lf 1288081172555055118)) (node (lf 102815948431499) (lf 53332287332377) (lf 3285391) (lf 102815948431499))) (node (node (lf 13355901063) (lf 12416639157) (lf 66528037642281) (lf 10469851164)) (node (lf 30238650327047) (lf 1876181) (lf 14020102025498287898684) (lf 1876035)) (node (lf 1843357) (lf 62127843418129) (lf 3211577) (lf 1843357)) (node (lf 11879669927) (lf 9150593986187708924056) (lf 3252619) (lf 11879669927))) (node (node (lf 24740957921293) (lf 1414163272303001626) (lf 68727060930637) (lf 136350046027806)) (node (lf 1253401) (lf 7047159881) (lf 3195139) (lf 15369683030)) (node (lf 1417385) (lf 7852499029) (lf 3342663) (lf 1417385)) (node (lf 32439284424723) (lf 15101305037) (lf 3441023) (lf 32439284424723))) (node (node (lf 10035389090457605750796) (lf 68723570860077) (lf 203416228479026) (lf 1335402)) (node (lf 102815008776339) (lf 6241755211) (lf 3178773) (lf 917605)) (node (lf 3825541159) (lf 119311441748119) (lf 3490145) (lf 3825541159)) (node (lf 7852171285) (lf 53332555800657) (lf 9664593936) (lf 7852171285)))) (node (node (node (lf 1335443) (lf 101167352037526) (lf 56631493189671) (lf 86871887822876)) (node (lf 954848893111279762) (lf 1515697) (lf 13872528070709319761976) (lf 117660227125306)) (node (lf 10671579279) (lf 12322848423588720623630) (lf 3162411) (lf 10671579279)) (node (lf 3288703019) (lf 66526963769369) (lf 3457393) (lf 3288703019))) (node (node (lf 1812062219) (lf 16711622839) (lf 59930565173291) (lf 10603487262)) (node (lf 118207768879251) (lf 56630687948871) (lf 139104597278908) (lf 16643981379)) (node (lf 1843345) (lf 114912656949392) (lf 3473723) (lf 1843345)) (node (lf 1400975) (lf 14765670554) (lf 3449251) (lf 1400975))) (node (node (lf 43431850270731) (lf 103916399648923) (lf 138554371768524) (lf 12482723875)) (node (lf 1269787) (lf 14564335817) (lf 3326211) (lf 136353804124246)) (node (lf 1876141) (lf 16443416787) (lf 3457359) (lf 1876141)) (node (lf 100617462112403) (lf 16980353181) (lf 83572547584016) (lf 100617462112403))) (node (node (lf 1204243) (lf 11658617006051033448476) (lf 8121131061) (lf 16644333688)) (node (lf 12550660251) (lf 7315628109) (lf 3244315) (lf 16912449637)) (node (lf 7046897705) (lf 972895731106496662) (lf 3359079) (lf 7046897705)) (node (lf 16443154611) (lf 12987084341976450662480) (lf 86871619387416) (lf 16443154611)))) (node (node (node (lf 2617368583) (lf 66524279136309) (lf 1612345298024710182) (lf 102265050841116)) (node (lf 30238247673875) (lf 680003) (lf 136905573990584) (lf 12483084346)) (node (lf 10671595665) (lf 53331750412365) (lf 3522869) (lf 10671595665)) (node (lf 4094042157) (lf 136904298930391) (lf 3391859) (lf 4094042157))) (node (node (lf 5033385995) (lf 16711622825) (lf 1630362445917274154) (lf 10603839518)) (node (lf 118208171532435) (lf 98531217821732469624815622) (lf 8658067577) (lf 1876046)) (node (lf 417827) (lf 12470386349580669698066) (lf 3350935) (lf 417827)) (node (lf 62125695639569) (lf 68725987057749) (lf 3219847) (lf 62125695639569))) (node (node (lf 43432789794827) (lf 103366643826858) (lf 13577380161132188991568) (lf 14362001443)) (node (lf 32437539397651) (lf 58829174317131) (lf 3482023) (lf 15033221216)) (node (lf 56628540153895) (lf 16443482325) (lf 3342675) (lf 56628540153895)) (node (lf 837769598262853778) (lf 6510338135) (lf 100065222246416) (lf 837769598262853778))) (node (node (lf 5570453523) (lf 16980091067) (lf 68727597867061) (lf 12214362166)) (node (lf 51131384569869) (lf 15906480331) (lf 3359007) (lf 16643981414)) (node (lf 15637815465) (lf 1777753) (lf 3539303) (lf 15637815465)) (node (lf 9002857885867424759956) (lf 15101272273) (lf 102264782405656) (lf 9002857885867424759956)))) (node (node (node (lf 10134610055) (lf 66524279119897) (lf 62129454243881) (lf 123155772080156)) (node (lf 30238247673863) (lf 1745097) (lf 68726792364093) (lf 138550948364346)) (node (lf 1302673) (lf 62128917192783) (lf 3473719) (lf 1302673)) (node (lf 15906218155) (lf 136904298930389) (lf 3178869) (lf 15906218155))) (node (node (lf 13624270987) (lf 33539064487979) (lf 62129722712141) (lf 15369224222)) (node (lf 118209782145159) (lf 5436416071) (lf 8658034785) (lf 16643981390)) (node (lf 1466531) (lf 117661972979858) (lf 3260741) (lf 1466531)) (node (lf 1466419) (lf 68725987057693) (lf 3441021) (lf 1466419))) (node (node (lf 9731956871) (lf 1548349) (lf 7852417075) (lf 1876003)) (node (lf 10404224881745549475850) (lf 13758980235) (lf 3391755) (lf 138553498501216)) (node (lf 12282290311) (lf 12617996333166656897094) (lf 3318163) (lf 12282290311)) (node (lf 7852171315) (lf 6376054815) (lf 123154966773776) (lf 7852171315))) (node (node (lf 14161207443) (lf 12685058205) (lf 139104664330421) (lf 12214640694)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 3490079) (lf 16912449642)) (node (lf 58827831861259) (lf 66526963769431) (lf 3441003) (lf 58827831861259)) (node (lf 1396146674501730326) (lf 1876069) (lf 123155503644696) (lf 1396146674501730326))))) (node (node (node (node (lf 1335431) (lf 828762948696850582) (lf 1908965) (lf 10201464856)) (node (lf 29139004497941) (lf 9298010295745849426076) (lf 13872528070710125199448) (lf 136351656640566)) (node (lf 1288081172555022350) (lf 52232104534087) (lf 3309861) (lf 1288081172555022350)) (node (lf 12550758539) (lf 66526426865689) (lf 3375473) (lf 12550758539))) (node (node (lf 13356032135) (lf 136901614297269) (lf 108807751488355205353373736) (lf 10469900316)) (node (lf 47830836371463) (lf 125358554317000) (lf 139104664395965) (lf 835651)) (node (lf 1253521) (lf 62128917192777) (lf 3326265) (lf 1253521)) (node (lf 1450155) (lf 14832787611) (lf 3375481) (lf 1450155))) (node (node (lf 918828891648401546) (lf 1414163272302936090) (lf 68727060930605) (lf 138549069316126)) (node (lf 48929945346057) (lf 14027399367) (lf 3227907) (lf 14362132566)) (node (lf 1482921) (lf 6241820693) (lf 3162443) (lf 1482921)) (node (lf 3959873587) (lf 16980386013) (lf 3473791) (lf 3959873587))) (node (node (lf 10035389090457605750792) (lf 68723570860061) (lf 2007157) (lf 917539)) (node (lf 10671579283) (lf 7315497035) (lf 3326229) (lf 1876080)) (node (lf 7046766631) (lf 119311441649815) (lf 3514795) (lf 7046766631)) (node (lf 93091568025198314593337364) (lf 106390194929471084095537232) (lf 136349106503696) (lf 93091568025198314593337364)))) (node (node (node (lf 89070240874630) (lf 100617260679318) (lf 1612345848116297798) (lf 10469269532)) (node (lf 954862087250813074) (lf 12617973936) (lf 136905641107641) (lf 123157785346106)) (node (lf 10671546511) (lf 12322848423588720590862) (lf 3244331) (lf 10671546511)) (node (lf 4094009387) (lf 123709622509781) (lf 3482023) (lf 4094009387))) (node (node (lf 2885804043) (lf 12416622745) (lf 58830516477995) (lf 10940039198)) (node (lf 118208171548823) (lf 56630151012359) (lf 139104060407996) (lf 14362001486)) (node (lf 1008893188419813520) (lf 1728595) (lf 3506491) (lf 1008893188419813520)) (node (lf 96768433111182) (lf 14765605018) (lf 3473785) (lf 96768433111182))) (node (node (lf 17043571204103) (lf 103916399583387) (lf 130307430383788) (lf 12483584058)) (node (lf 17044376608787) (lf 15638077641) (lf 3350935) (lf 138552827412566)) (node (lf 1876149) (lf 14832836821) (lf 3490127) (lf 1876149)) (node (lf 102816619585683) (lf 139103322218709) (lf 85771570872336) (lf 102816619585683))) (node (node (lf 1812127763) (lf 12685107381) (lf 8389566549) (lf 16912449571)) (node (lf 12550627475) (lf 7315496973) (lf 3375389) (lf 16913309820)) (node (lf 12416524455) (lf 118761685926038) (lf 3408231) (lf 12416524455)) (node (lf 12685090997) (lf 12987084341976316444752) (lf 10200834072) (lf 12685090997)))) (node (node (node (lf 4764852231) (lf 31339772715033) (lf 1908841) (lf 10469531676)) (node (lf 17044108140551) (lf 811075) (lf 136904768684216) (lf 12483117114)) (node (lf 1302685) (lf 44535523155985) (lf 3359031) (lf 1302685)) (node (lf 7315365933) (lf 123709622509721) (lf 3424627) (lf 7315365933))) (node (node (lf 5033517067) (lf 16711622809) (lf 1630361895557480490) (lf 117658348077086)) (node (lf 118209782145171) (lf 118210990497927) (lf 8658067569) (lf 835662)) (node (lf 811043) (lf 14430150867) (lf 3547567) (lf 811043)) (node (lf 1450157) (lf 53332555767837) (lf 3375485) (lf 1450157))) (node (node (lf 43432789794823) (lf 103366643826842) (lf 13577380161132188991536) (lf 14362632278)) (node (lf 32437539397643) (lf 58829174300683) (lf 3514795) (lf 15033253984)) (node (lf 56628540137479) (lf 1761367) (lf 3359063) (lf 56628540137479)) (node (lf 1482805) (lf 6510338127) (lf 102264245534736) (lf 1482805))) (node (node (lf 14161191059) (lf 139100906021045) (lf 112434676557187076642734132) (lf 12214452278)) (node (lf 10478020865789331144716) (lf 13758980237) (lf 3408159) (lf 16912449638)) (node (lf 15637881001) (lf 53332287348821) (lf 3309929) (lf 15637881001)) (node (lf 1499191) (lf 123709823844560) (lf 10201096216) (lf 1499191)))) (node (node (node (lf 11208351879) (lf 66524279021593) (lf 66527500755017) (lf 10469810204)) (node (lf 47832447000599) (lf 1876169) (lf 14020102025498824900700) (lf 639043)) (node (lf 1843359) (lf 53331750412305) (lf 3506487) (lf 1843359)) (node (lf 12685025453) (lf 136904298930377) (lf 3277173) (lf 12685025453))) (node (node (lf 13624369291) (lf 33539064422427) (lf 62129722712109) (lf 10604036126)) (node (lf 6715326495144419672198) (lf 5973286983) (lf 8657969249) (lf 16912449614)) (node (lf 10773348927599370633250) (lf 6241820755) (lf 3293509) (lf 10773348927599370633250)) (node (lf 32439284441139) (lf 68725718556701) (lf 3359103) (lf 32439284441139))) (node (node (lf 10671480971) (lf 33539064504349) (lf 203417436569682) (lf 835619)) (node (lf 10671595675) (lf 13691871370) (lf 3244303) (lf 1876070)) (node (lf 819747502366670982) (lf 12617996333166656897046) (lf 3375457) (lf 819747502366670982)) (node (lf 4094107701) (lf 6375989279) (lf 15369109520) (lf 4094107701))) (node (node (lf 12013756563) (lf 16980091061) (lf 1117027413064843444) (lf 15369420854)) (node (lf 1302559) (lf 44535523139655) (lf 3522847) (lf 16643981424)) (node (lf 10994520700901422022666) (lf 53332287348761) (lf 3457387) (lf 10994520700901422022666)) (node (lf 1396146124410372118) (lf 827491) (lf 10201374744) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1618e83d70615 0x1c1e1488297081d 0x1c2609881370821 0x15b2385c2cd054d) (w 0x170427a456d8b82 0x1b5420c86da89eb 0x1c3e1c686028e1b 0x1bfc36c838d0c0d)) (q (w 0x1bd438786d48e23 0x1c4e2d685aa8e1f 0x1c562d585ad0b15 0x13fc24584d90b61) (w 0x16ac2d685628e2f 0x122c2d5c3ed0ac7 0x1c6e20c84868e33 0x1c7626d85bf0965))) (q (q (w 0x16fa38fc5c10abd 0x12cc2af87218b82 0x1782392c3ed0e47 0x1742393c6f30656) (w 0x15ca394c6430656 0x1cb620a872b89aa 0x12cc390c7210b4d 0x1c2e178870a8e5f)) (q (w 0x16fc398c5c10b0d 0x1cd626c84fe8e67 0x12ca271c56709c5 0x13642e545c98b92) (w 0xfb227fc4ff0966 0x98425047378656 0xdc2130c4b508ea 0x41a23ac2c7059a)))) (q (q (q (w 0x67425547398132 0xe6c24b473b8336 0x16e42dd85608e7b 0x1d0632b800e8e7f) (w 0x159226dc4db0b6d 0x163c2a647438ace 0x153e2b3854e8a9b 0x14a2269c4d30a35)) (q (w 0x14a627b851b8b76 0x3a3a2c671001d 0x193c007465b8cb6 0xa6426785408c9f) (w 0x171425947478a12 0xf441e782a68b8b 0xf5c1ed86c0879f 0x18d41ee86ae8e93))) (q (q (w 0xf7c1ed86368e97 0x170428b474b8e96 0x1d3626b851e8a2f 0x1d3e204840b0951) (w 0x13e42acc5ad0ab1 0x17042ab475186c2 0x1d4e26984f88aaf 0x71c27e874d03fd)) (q (w 0x192e325800e8eab 0x16e23abc3cb054d 0x135c27e47598b76 0x1d6e1cd849489fb) (w 0x135e26b856507d5 0x1bbc33881b702a1 0x195c0a8475d8372 0x14e414c46578d8a))))) (q (q (q (q (w 0x102420584aa8ebf 0x1bbc33881508ec3 0x4fc26785088ce3 0x13442ca8462899f) (w 0xa3c0cc825489a3 0x9d412b450984e2 0x1d9613a82588ec7 0x4423b3c1870cb5)) (q (w 0x1dae074876980be 0x9143b6c51b0a31 0x1cfc1f7476f83fe 0x1dce0e382448ee3) (w 0x152a3bac3c70759 0x13ea2a5c55f0b82 0x1de618787778a9a 0x1dee25d84bf0db5))) (q (q (w 0x1df630584b70c0d 0x190c35d8779020d 0x1d463a881068eff 0x1af23c0c4190825) (w 0x3a3c1c64507be 0xfe432046538ca6 0x1e1e1fc86d68f0b 0x1a5431f80d30c45)) (q (w 0x1e2e27f81068f13 0x1dec36c84bd0dfd 0x9bc0e582548ef7 0x101c20584928f1b) (w 0x163626a858c8f1f 0x169c3c8c5c10af1 0x5140a582388f27 0xaa4197836c8f2b)))) (q (q (q (w 0x165e2d6859686db 0x164a2bcc7310af1 0x15e421945c18b82 0xec417982de8af3) (w 0x11a42514731875a 0x1e6626c859a8f2f 0x1e6e2ca85bb0a31 0x123226dc4db0b25)) (q (w 0x7bc12b45938b4e 0x1d642d441ef83d2 0x1e7628b85b68b53 0x14043cfc5b30981) (w 0x122a3d0c13f0002 0x11a432247a388d6 0x1e9e2dd85948f4b 0x169a3d4c33b0e61))) (q (q (w 0x1e6c0fd47ab8b82 0x4642fd47ad88c2 0x46410d85fc8f5f 0x11843cd81fe8f63) (w 0x16542dd856e8f37 0x16563d886da8adf 0x191a3d8c1190bf1 0x130400047a58f4a)) (q (w 0x11a423144c18986 0x90c3b681fe8987 0x71c0fd476d838e 0x19ec1eb86768f67) (w 0x1b6c1eb86bc8f6b 0x1afc1eb86dc8f6f 0x1eee07683ac8f73 0x44226cc4d90a61)))))) (q (q (q (q (q (w 0xef424f45318122 0x135626a851c8f7b 0x6f40e3825b0d1d 0x1ac41ea86ae8f7f) (w 0xfbc2b1848c8f83 0x158e20c848c87df 0x1f0e1eb83d90c69 0x1f0c35883df0c71)) (q (w 0x1f1623384a88f87 0x1f1e20c832b08b5 0xea43abc3c90ead 0x1d263a487c08f93) (w 0x12b23e0c35108fd 0x10e43e247cb83da 0x119c25647c588be 0x15fe2c7857e8f9b))) (q (q (w 0x15ca3e7c1ed08fd 0x9fc25644d589aa 0x15ee2dd857a8ae7 0x1f4632d83d70ca5) (w 0x12b23d7c21b0f5d 0xd3419e47d384ea 0x1f5e21c84ae8fab 0x96a3ecc4d90485)) (q (w 0xf5c35b47db81da 0xf5c3d847dd8daa 0x1ec63db85950436 0xfba2a8c5b30aa1) (w 0x151a1f7c32b0832 0x11a435f45478b66 0x1f860d884588fbf 0x12922b1c4b10ac5)))) (q (q (q (w 0xb2415c47e38876 0x1f9e1b9836f0fcb 0x15c23f4c43b08b1 0xf1415345718b5a) (w 0x8c01383728b5b 0x14843cc84648fd7 0x1fb607381108f33 0xa9a3f7c2f30759)) (q (w 0xa9a3f8c38f0726 0xfdc1b882f1058e 0x1fce1cf82a6858f 0x83a3fac7ab0915) (w 0x1eac23147f7837a 0x12023fcc4690916 0x1fee248849703e2 0x122a2d6c3c30b59))) (q (q (w 0x1f1421847fd8702 0x104c26a81fc8f8b 0x12540bb842a89ab 0x119c24447ff8922) (w 0x17c62f8800e9003 0xa64000879f0a71 0x6fc0e287a08a73 0x5060a0800e8f3f)) (q (w 0x200e248840b0ff5 0x104410884170925 0x9c412c480583fa 0x1d1e3a3813e900f) (w 0xea2404c3510951 0x1364122480b867a 0x1ae41eb86d6901b 0x16462b38590901f))))) (q (q (q (q (w 0x1252408c3c70959 0xec20bbc49102ee 0x26c08147ef8fde 0x1c84245481387ba) (w 0x1c86234848b8966 0x12a2391c72307d1 0xfc16f48158346 0x41a40bc3ad0752)) (q (w 0x10c240cc1fb0ea6 0xe743f9481b8876 0x7b40f982548fe7 0x207e0698102903b) (w 0x10641c685ab0919 0x15962c885648b57 0x164620d832708a9 0x7ea3a6c74d0ab5))) (q (q (w 0x11523a9c1030ea6 0xc641f64821863a 0x20962e184b29047 0x170a413c3bd0e45) (w 0x16e625985b90b76 0x150414c45c3893e 0x20a62db84a08a83 0x16fe2df871f07cd)) (q (w 0x172a2adc5670ab5 0x12cc124871f89b2 0x148629b85209057 0x20b625981fb0b96) (w 0x961b5802506dd 0x20be01282b906d5 0x1ffa418c37506d5 0xe541fb4833872a)))) (q (q (q (w 0x20de397871a906b 0xfda41cc0a90205 0x12ca41dc2fd05f6 0x106420747338e66) (w 0x20fe03e820a907b 0x10aa420c22d0419 0x14fc14c484382e2 0x10540b384268a7f)) (q (w 0xe544174427881e 0x16fe2df84b2908b 0x12ca423c0f10761 0x2a40fd471f8e3e) (w 0x1c7e38f82449093 0x95a425c25d051d 0x54c208484d84e6 0x21460298104909f))) (q (q (w 0x412429c2a9061d 0x12523bcc0530ef2 0x4f40e94855845a 0x11fe205847e83a7) (w 0x742240c40b0901 0x4ec0c441d1827a 0x57e09c815e8313 0x113a0eac13d03a9)) (q (w 0x101c215444f8812 0x1136204844c8857 0x1f3a3e0c40b0f81 0x4cc0c047cf8816) (w 0x1c6e25d871a8303 0xb6a15ac2910569 0xa4c16c42db8526 0x11de202847685b3))))))) (q (q (q (q (q (q (w 0xcd2224c4030891 0x4cc0bf4335852a 0x566098815882ff 0xfea159c2910565) (w 0xf6439c43fb826e 0x1cde25f87368e73 0x1f0a3d7c7af0d99 0xf7c3bc47b18f62)) (q (w 0x16ae25e85aa8ef3 0x21f7c4bf07dd 0x133400044cb8996 0x13162628000899b) (w 0x2263c4c70001 0x137401c40018992 0x1326280813e8073 0x4fa26ec503027d))) (q (q (w 0x141c09f45018a0a 0x79e28a81e6827f 0xa62281c53b0531 0x172c25942998a7a) (w 0x12ce2e384b28a0b 0x138201cc5bb0071 0x159c27544e18b1e 0x13ce29b84f289d7)) (q (w 0x14320f3c53703cd 0x16d426245078b66 0x13762da84dc898b 0x131a281c5b50a05) (w 0x169428044c78b4a 0x62c280008a03 0x132a14cc5850531 0x157429f44cb8aba)))) (q (q (q (w 0x139e29a84e68a1b 0x149a289c5350a25 0x14d429945158a6a 0x133629a84cc8a4f) (w 0x3a09cc139001d 0x4f4007413b8276 0x50e0a1800e827b 0x3a299c62f001d)) (q (w 0x19a400745358cc2 0x14ee308800e8a6f 0x3a29ec66d001d 0x174c007453f8cca) (w 0x1e0038150801f 0x542005c00b02a1 0xa5c1fd400d801a 0xd343e7415187fe))) (q (q (w 0x15761ee883887f7 0x159e00580070279 0x1d1a2c2c2c30e8d 0x11622c7c41f0842) (w 0x1ddc08245a58e66 0x68c22745b38622 0x9d425745b5895a 0x171e108884a8b77)) (q (w 0xeb22d2c43b0b49 0x172e1af80cd065e 0x40a2e9c2f10751 0xc3a308c5c909fa) (w 0x128a157c051055e 0x10e43f0462f8b72 0x19961a684ac8cc3 0x1842334c1c70ea5))))) (q (q (q (q (w 0x2441b8466d8122 0x1f3e233845e8ea7 0x160a3f0c7a708bd 0x65e0cb84490a1a) (w 0xfe438d87931035 0xcdc417444988d2 0x1e4e07683ae8b07 0x1d1a27fc4ff10a1)) (q (w 0x115241cc447088a 0x10ec22a47338e66 0x16d62da84a89097 0x71c416485788f2) (w 0x216e0f9847e90b3 0x12ba42ec2a906e5 0xad242dc4a910b6 0xc742df42b5802e))) (q (q (w 0x216c1a788088b7f 0x116c0b484889013 0x10ec24f485f884a 0xc3415a830a90c3) (w 0xba4172830a856b 0x219617a82de90c7 0xcd2433c31d0e49 0x1d6230845f00ea)) (q (w 0xc3c185803105b5 0x103c154837085b7 0xbb4172843090d3 0xbb6234886085cb) (w 0xfa226bc4d70b91 0x7ac0e8486b877a 0xa9a436c25b04b2 0x20419e486f856e)))) (q (q (q (w 0x1fc1054871875e 0x21d6197846290e7 0x21de17d82a110b5 0x20443cc2df075d) (w 0x21ee40b833d0012 0x1d7a43ec31d09ad 0xa3a16dc2db0a8e 0x1cfc2524547845a)) (q (w 0x1cfe1de826707d6 0xebc19782d30f89 0x7a40e947c5875a 0x125243fc20f041a) (w 0x124429488186ea 0xa9a429c11106e2 0x1fea1c8c3990722 0x21c41d4488386aa))) (q (q (w 0x221611b849690e3 0x109a443c285095d 0x12b2213c50d0aee 0x7422bbc47b04ee) (w 0x222612a825900fe 0x222e14e82cf0ff5 0x141e264850702fd 0x22362e2859708bd)) (q (w 0x1842447c1f30901 0xbcc41a4891819a 0x51c24042f385e2 0x26408148938856) (w 0xbf417a83a8912b 0x212e18e884a912f 0x124a44cc271051d 0xfe4207489b88ce)))))) (q (q (q (q (q (w 0x11e43ff489d8552 0x77423b489f853a 0xa9a0eec45f08ca 0x159422c485790ae) (w 0x228e28185429143 0x229621081550821 0x41a453c27504a9 0x5f421b48a98152)) (q (w 0x22b62d384869157 0x113a457c04b0981 0x159422d48b18542 0x2042459c32b0e6e) (w 0x11ec24a48b588fe 0x16062a78580916f 0x203245cc4d9048d 0x20c19e480d838e))) (q (q (w 0x22f60d084aa9177 0x22fe24983510901 0x228619588a10e6d 0x1292460c18704b1) (w 0x109441c48c384ce 0x11a434348c58846 0x36406d84cc918f 0x9640f5825a9193)) (q (w 0x34005864a9197 0x38c12c464b8cfe 0x192e003864a919b 0x233e1d780810751) (w 0x192a3a8c09b0ea1 0x5c40af464b8cfe 0x2346010837082e3 0x1fe12c807f04a9)))) (q (q (q (w 0x1f12469c7570759 0x1f8a46ac57b0f4e 0x12423b8c32b0ee2 0x224c3ff48839106) (w 0xef43b848938ff6 0x7b40e8477184ce 0xd3e1a783ac91af 0x117a2b7c56f08c1)) (q (w 0x1a3d5c71b0f56 0x8b424b48d9846a 0xd3e1a782a691b7 0x4f23f6c0b50fd9) (w 0x110c25048dd80f6 0x238619d87e691bf 0x17c030810f0fa2 0x1352471c7490f86))) (q (q (w 0x5bc24b85950e1a 0x13563e1815302be 0x119c2c587130911 0x165438684ab08b6) (w 0x6dc24b844f0f6e 0x1774190828b051a 0x12c408b811d07a6 0x6c436c86b10f86)) (q (w 0x23963df81fa87a7 0x10426a83d3035d 0xa7416583b1075a 0xae41b483670536) (w 0x24436c87dd0552 0x3ac08880bb0f6a 0x1f0c47187ed0fa2 0x6c40d743678e92))))) (q (q (q (q (w 0x1774190815308b6 0x1ec424b8417023a 0x16240ff81fb0422 0x1efc23287a70a32) (w 0x24436c86b10962 0x238c08880bb0f6a 0x203c1fc87490f86 0x171c12143698fba)) (q (w 0x166c29084d903f6 0x61c34781c708ca 0xfe41b48179034e 0x203c3ee836b065e) (w 0x44405d87b50122 0x238c3f687d101d6 0xd9e1b387490f86 0x158c2d8852111c9))) (q (q (w 0x1041c887b70b2a 0xdd41b283b10fde 0x24405d87b506ce 0x1b4c3e880eb0222) (w 0x238c3f686d90fba 0x1ee21b3c7c30e92 0x166423d858d0fd2 0x119c1a88461074a)) (q (w 0xd4c04643698962 0xdbc15b836903ea 0x1f0c3a480b906e6 0x5f40c787a0811b) (w 0x166c26c8249048a 0xfe4046832f08ca 0xa3400381d703aa 0x6c414581b70372)))) (q (q (q (w 0x2540a98155035e 0x1b4c35181fb03f2 0x203c3ee86590da2 0x17f40fb80110fda) (w 0x4742ee83210232 0x1a3c06680df038e 0xd9c05c811101da 0x1ac43e188e30e92)) (q (w 0xadc3ab40118db2 0xcbc2338373095a 0x7d61fc846508c2 0x15fc22c83011035) (w 0x10ec122852d0b1a 0x12ba180c4b104ce 0x1d5c16f88970516 0x6c418087b90f92))) (q (q (w 0x1fac1b981af056e 0xc36c86b10da6 0x71c06f861d019a 0x44407683f90d1e) (w 0x1f0c47183670172 0xc063ee880f0e92 0x6dc0dc847b000d 0x99c3dc828f095a)) (q (w 0x91410887b104ba 0x166c29084d90022 0xc0419783a708ca 0x1f7436981c707f2) (w 0x3b434780cd101e 0x2e408880df0c3a 0x1f0c471874906ce 0xc0614681ae8023)))))))) (q (q (q (q (q (q (q (w 0x443da815d041a 0x238c3a483670172 0x74c10740118f86 0x1ee21a9c7c30172) (w 0x165c21981f50876 0xfe4296852b0afe 0x1ed41b4c1c70492 0x6240a5819b06a6)) (q (w 0x1a3c00881790356 0x2e408880cd01da 0x238c3f683670006 0x1d243ee86d9101e) (w 0xda2008c7c30da6 0x1aec40781890336 0x33400186b50fba 0x2e408880ed0d16))) (q (q (w 0x1f0c03083d50d5e 0xd9e0bc801107ae 0x13640fc85c70489 0xcbc232859b0a42) (w 0x71c0a981a90fd6 0x11641d387d686d3 0x1664195808d0b1a 0x6e40fa85d9000e)) (q (w 0x46408e828d036e 0x12c412e82670d7e 0x3b434580050d6a 0x2e408880df0c32) (w 0x1f0c03083d50d5e 0x6c41fc801107ae 0x1c195808c83eb 0xa340db81b90bb2)))) (q (q (q (w 0xcbc08c811d0516 0x914295859708ca 0xda40d781b103ea 0x203c0ea83f9038e) (w 0x1a2c1b387dd0d76 0x44406680ed01be 0x1f0c00280610172 0xf541eb86af0d6a)) (q (w 0x1252046c1f70022 0xcbc23387ef0722 0x119423082110f62 0x756269859703f6) (w 0x6dc0dc847b0015 0x12ac23387ad0f62 0x206c21886bf0872 0x15f435d83b105a6))) (q (q (w 0x3ac088809103aa 0x23447187ed0ca6 0x1f7440783f90f86 0xf5c35a83d50d5e) (w 0xcac2ec41f58022 0x125c20b811d08b6 0x14840fd82110f62 0xcbc1b284650b36)) (q (w 0x9740d781b103ea 0x12c4124824502f2 0x754295858b0d76 0x194c07581110122) (w 0x1f0c04688e30fda 0x1abc3ee880f07f2 0x441eb86b507aa 0x116c0d9813e86cf))))) (q (q (q (q (w 0x176406a832b0996 0x105c08b811d0c32 0x85c1098157092e 0x7ec0ff82110f62) (w 0xd94232859b0a42 0x1a7c35984b1065e 0x2bc2fc80910ca2 0xf5c3e183d50d5e)) (q (w 0x6bc14581f486d3 0xd9c1b483b10082 0x7542c5802b0d76 0x194c07581110122) (w 0x1f0c04688e30fda 0x1abc3ee880f07f2 0x441eb86b507aa 0x7560c3886c8057))) (q (q (w 0x75434581c70055 0x238c3f6865301d6 0xf541eb86af0f86 0xae04681f70022) (w 0xdbc3f782c9069d 0x7d605a833b06e6 0x1f0c07580e70fa1 0x45c3b886188593)) (q (w 0x4e21a7c3d70962 0x1abc35a87c303ea 0xac00883d507ae 0x1f8a0fac08d0592) (w 0x71c13381ff0f3a 0xd3c1f181170c32 0x54c25885d90d76 0x17c08880910056)))) (q (q (q (w 0x23416487c303ea 0x203c00883d70d16 0xecc1c683ee869f 0x124c46a87b70f62) (w 0x1e6c0ff84670a32 0x1aec1fc816f038e 0x1afc3ee817102be 0x17640fb880f069e)) (q (w 0x2bc2fc868b023a 0x44404883d50d5e 0xac0a981f500be 0xf5c3e1808d0592) (w 0x7d400481d50022 0xae0fb808d0592 0x83c10681e906a5 0x44407682c902ba))) (q (q (w 0x1ed405d88e30fda 0xf5c35787c30056 0xeaa008c01107aa 0x71c0fc402b85be) (w 0x2be38d86da811b 0x1baa0afc3f908bd 0x228c159416f8f1e 0xb2c1b841718522)) (q (w 0xa2424a41e985a2 0xb26253888e83eb 0xdcc1b780210fc9 0x39c03e8110869f) (w 0x2408c80c286a7 0xd2c19e40c38006 0x12821b3c847075e 0x199446943698b52)))))) (q (q (q (q (q (w 0x12ba1d2c29d0792 0x54c3fb43c98896 0xf8e21d84a087a7 0x1e821f7c1eb03a5) (w 0x1182021c043008a 0xe543a544d587f2 0xab4187457d8022 0x162e190845a8b13)) (q (w 0xeba2d4c0a906bd 0x34c30c45b1878a 0x189a328c68b0c6a 0x199634c864301a6) (w 0xc323a4c4b708a9 0x12fc4104771863a 0x5fc26585108f37 0x10e41d985ba8f3b))) (q (q (w 0x6e40db80068f5b 0x6e40db85668f63 0x2c003864e8f6b 0x60c444464f8d26) (w 0x193e006864e8f6f 0x4ea3dcc1d104ad 0x2c29947bf830e 0x18f4006863d000e)) (q (w 0x12ac1aa847e8f87 0x3b412c47c9895e 0x14340da813e8fa3 0x1f5e13c8888836b) (w 0x12b425582fd089d 0x44239dc73b0fbb 0xcac35d47e580c2 0x112c25547eb863e)))) (q (q (q (w 0x18a41c685ea8fdb 0x203e002887e8fef 0x1f92410c15d10fd 0x1ea409d47e58172) (w 0x61c07687e50f53 0x228e0ae820e908f 0x1ee246ac23111b1 0x11a42f441ef83de)) (q (w 0x236615686768f73 0x1902471c3f90d01 0x9405f48e58876 0x1d5c25748e786de) (w 0x1254168884291d3 0x210c24b48eb8926 0x23ac2408351053a 0x77c174858486a3))) (q (q (w 0x127c22a819502d2 0x161625b84570942 0x115a476c31d07d5 0x9d414748ef8832) (w 0x23ce1b9874a91e3 0x23c201fc03f01e5 0x11ec2b948f5846a 0x15ce1e3857291ef)) (q (w 0xeb2317c4670c5d 0x10ec39948f981c6 0x8b41044733896e 0xfe439684b291f7) (w 0x1a6c1c085f48e5b 0x23fe08f867a91fb 0x24061be83810bf9 0x2404304837f0db5))))) (q (q (q (q (w 0x1b041c685fa9207 0xa74150832c920b 0x240c48286cc920f 0x242e0f682089213) (w 0xa3a486c4db0941 0xb2c417490f8352 0x1cac208491186d6 0xdfc30249138b32)) (q (w 0xa0c14749158dae 0x1ec0e94917836e 0x1f0a48cc20d0412 0x125a48dc2350462) (w 0x4248ec36b0596 0xd54164491f823e 0x210e20388428593 0x1fa2480c9011209))) (q (q (w 0x342b347e9896e 0x1e5e25a87968acf 0x16a23f1c4b70fc5 0x2f445145a987ba) (w 0x21461ef88509147 0x23b2454c3dd1151 0xe6448e48ed897e 0x227e152889e920b)) (q (w 0x1e72425c4bf1095 0xa941d2479d8266 0x23ae3c788ea874b 0x1c8241bc4bb106d) (w 0x12fc2df4721896a 0x217e25d885e8b7f 0x228241cc4031071 0x100446248a1897e)))) (q (q (q (w 0x163e200858e918b 0x16421eec3dd0ea1 0xf5c3b84591897e 0x1dc61eb88ec8ea3) (w 0x752176c4bb05d9 0xf5c2df41d58012 0x1cfe25c873e8b7f 0x162476c19d089d)) (q (w 0x193a48ec4c709be 0x14079464f8d26 0xfe420849218006 0x89413f828e9247) (w 0x249e19783aa924b 0x2152494c225051d 0xab437b48558fe6 0x1ec1f7492b8d7e))) (q (q (w 0x24621f7c20d0412 0xb4c1d8492d845a 0x18e409685d0925f 0x24ce18e83211263) (w 0x24d637b84190e05 0xa841a5832d07ed 0x2dc4704937853a 0x24e60a9892291c3)) (q (w 0x1ac2028c05100cd 0x14d2033c5dd0642 0x6dc3d8800b001a 0x3429e493b8372) (w 0x24f637580070016 0x5cc0db8225045a 0x24fe23486ce82e7 0x9524a0c7570959))))))) (q (q (q (q (q (q (w 0x22fc46d42018402 0x250e1e385ba917f 0x79a4a2c0b30415 0x9ac09f4087810e) (w 0x1bac23486ee83cf 0x14f42348744928f 0x251c003800b001a 0x80610081ae9293)) (q (w 0x4e24a5c1cb0acd 0x6dc44c4139801a 0x12061a684809133 0x11a4380494d9222) (w 0x25460d2828e929f 0xa3a4a9c26f0f1a 0x20f24aac2350372 0xd54449495787f2))) (q (q (w 0x256620c848886ab 0x1332466c2731199 0x133a4adc0d1019e 0xeba4aec54108e2) (w 0x1e412d495f81c6 0x15962b287e892c3 0x258e1fd83a70959 0x1f743e488b108fd)) (q (w 0x1c6619587189163 0x25963ee81f11161 0x7e00f801d0419 0x259e16782cd092d) (w 0x9522b7c56f0821 0x6843e44969839e 0x16e43cb41a19162 0x1064208496b896a)))) (q (q (q (w 0xab431a496d8f0a 0x25c64b5864492df 0x5da4b9c4b90e45 0x12e44b983750c5e) (w 0x9bc3e1825d12e2 0x18e41de801104e2 0x9cc30682750c8e 0x243648684608c5f)) (q (w 0x17c213bc27704ad 0x1c300800b001a 0x205425645f18c02 0x2c003853e902b) (w 0x1fa4b8c6e3001a 0x1c09d49738306 0x1c3294975801a 0x25de35a800d0016))) (q (q (w 0x13e244dc4171135 0x2642fd49798b2e 0x12f426b497b8152 0x34003865a92fb) (w 0x12f4392497f8016 0x17cc04d86789303 0x2c007498392f6 0x25fe369897e930b)) (q (w 0x2c00680070a69 0xb4c21a49878dbe 0xf7c2d949898872 0x1c5e38b88948b67) (w 0x7f24c5c4b70965 0x34c44a498d8152 0x5940f0813e931f 0x2642fe4991880a))))) (q (q (q (q (w 0x102c20384909327 0x12dc19085a4880f 0x19e44c18668932b 0x1cbe39784888cd3) (w 0x12824cbc3b50a19 0xed42a0499988d2 0xe24411499b8772 0x265e1dc89969047)) (q (w 0x26624cec93f0941 0x85426749998876 0x12741f542158432 0x15fc219449d88b2) (w 0x268649f8836933f 0x9cc3f183bd0c35 0xe8424a49a384ba 0x10ec4cf898a934b))) (q (q (w 0x22e645c8504934f 0x4424d4c58f0821 0x176a4d5c091019a 0x49430d47c78f8e) (w 0x265c09f49ad81a6 0x15042898180935f 0xd0c1dc82c5088e 0x1fa422d84590486)) (q (w 0x163426c872509ae 0x262c282832b01b6 0x1a8400886c10e3e 0x1c7a162c4b70d86) (w 0x12dc16289ad0e96 0x6c40dd86cb0bb6 0x1a3433c8637038e 0x144e0a981ae858b)))) (q (q (q (w 0x260c39c81ff0092 0x90c09081790bf6 0x1cd429084d90c36 0x12e438f850501a6) (w 0x19e40e380110d82 0x40c09589829363 0x1d2c122852f09fa 0x71c16289b1135a)) (q (w 0xb1634686790c6e 0xcac2c687430939 0x44360898b0b92 0x1b2c2ed8125096e) (w 0x99c30d81b10376 0x1b0425c882c893b 0xa3c09282110022 0x186c0908983093a))) (q (q (w 0x18dc162825d04ce 0xb163468679038e 0x1c6224ec58d1315 0x135a38cc6c11212) (w 0x44360832b077a 0x186c36589ad896e 0x47c08e81170bb6 0x29426042c5858a)) (q (w 0x26ce1a084769363 0x21d21a3c3470111 0x424dac3ad08ce 0x242424549b7878e) (w 0x3343b949b98022 0x165c4da84ac9377 0x26d638f85c5019a 0x19e44dec1c70e3d)))))) (q (q (q (q (q (w 0x21f643e86ae937f 0x11f443882f5089d 0x195c13f84ad095e 0x25f24e0c1b70372) (w 0xcac4e089c38766 0x6ec2ed80110d82 0x19a24e0c6cd0d96 0x4ac2fd49c58256)) (q (w 0x1d2c4e249c78436 0x271c092861b01a6 0x19e436686371382 0x4643d787189383) (w 0x1b3425d84ad08ce 0x1ebe2ed801104fe 0x176c19580111385 0x195c3d786c10d96))) (q (q (w 0x1b2c0dd81b70372 0x1a344e0811f0d9a 0x1ebe16286cf0cf2 0x176c36587cd0e31) (w 0x48414781230422 0x4416286cf050a 0x1c6636086cd097a 0xa3c108822f0cd1)) (q (w 0x12f44df47cd84fe 0x1c6430d80d30d9a 0x1a343d780110d82 0x22bc3af49bf84ba) (w 0x28405283bb020a 0x25f41c4838309fa 0xcac4c085c90c22 0x1a8411c81270bb6)))) (q (q (q (w 0x4433c86550d86 0x34c36686c1097a 0x17ec48487168473 0x119c36582390466) (w 0x1b3425e8679095a 0x1c6430d80d30f9a 0xb1436780110d82 0x26fc14782110d1a)) (q (w 0xc742d542338f5e 0x4436586c70d5e 0x4642fd86cd0436 0x1b0411986370cf2) (w 0x8e606986688467 0x19e436689c70cd1 0x49430d80d30256 0x1d2c34686370466))) (q (q (w 0x1b2a119c233023e 0x4411983b310fa 0xf1c36086cd097a 0x8ce16286cf0466) (w 0x6e40db88f70cad 0x1c5e19584d68b57 0x12fc00884ff0d5d 0x1b2c09385db0d82)) (q (w 0x1a34142861b01a6 0x13dc28d87728e33 0x19e438c85fb131e 0x186c069825d0022) (w 0x1a3416286cf050a 0x260c42c47198c6e 0x1c641478211046e 0x1a342d586790c6e))))) (q (q (q (q (w 0x1b2c36084bf0022 0x1ebe16286cf0466 0x274363815703fd 0x1dcc06b80d5099a) (w 0xe141dd8541038e 0x135c28d84d30716 0x1a8441285c50e4a 0x176c19586550d86)) (q (w 0x186c08c811d0bf6 0x1b2c25f825d050a 0x97c0da8068813b 0xe2c1c283bb01ea) (w 0x135c4da80c709c2 0x1a8441684b30e4a 0x186c25f86550d86 0x62c0e386cb0656))) (q (q (w 0x8c42ed86570bf6 0x255408b81190422 0x1ebc04e828f023a 0x16ac33c80110d82) (w 0x1a3416286cf0466 0x19e43b9868c80d3 0x1d2c4c7409d84ba 0x19e404e852f09fa)) (q (w 0x17ec092861b01a6 0x1a3431b80690256 0x8443a58668813b 0x34c04e828f0256) (w 0x1a4092861b0c6e 0xb1436782330b56 0xa0c32b409d8d1a 0x1a408f809c818f)))) (q (q (q (w 0x34c42886ae80d3 0x15a439a83cd0c36 0x6ec2ed832b07d6 0x1b2c25f89b70766) (w 0x186a04ec6370d82 0x84411b83cd0472 0x1a3404e8719051e 0x1a44db86370466)) (q (w 0x126204ec2c50d9e 0xf1c04e40f58852 0x27603482c50d9e 0x12fc08e87170bb5) (w 0x47c36580110d82 0x1a603483b3013a 0x119204ec0a11361 0xcd20dac4611366))) (q (q (w 0x9fc063423380e6 0x5442368460818f 0x18da11cc56b027e 0x8dc4d242c59306) (w 0x20942bd84368933 0x56c48c44e187f2 0x195640088108b57 0x18aa1a6c34d102d)) (q (w 0x14c454466988d2 0x1a86024878a8cf3 0x37626384ed01b9 0x13b61538429092d) (w 0x1792361c0530f15 0x1c5e3f585d9063a 0xfa4195837d0dfd 0xb2424a471987d6))))))))) (q (q (q (q (q (q (q (q (w 0x1f3625b86d88f5f 0xd5c4c1809f0bd9 0x200600589748fd7 0x150242cc04110c9) (w 0x18421dbc3bb076e 0x1004243486581a6 0xbac0cb487d880a 0x9da0cbc49f0946)) (q (w 0x2612457c00b1296 0x159a47bc007001a 0x11e424a497583da 0x2ae27480aa930b) (w 0x13a614882930b65 0x16ce35c843b0d75 0x2c003800d0a75 0x1c00685368a77))) (q (q (w 0x1aac3a349a58016 0x13b24d8c6670dca 0xcc429c44ed913e 0x6660cc88008a73) (w 0x1cf244fc2751161 0x9fc3ee473d846e 0x1c024dac14b1367 0x21424dbc4bf0972)) (q (w 0x187431c89bf81a6 0x1dc24e0c1210232 0x26b42ed49c3877a 0x26b6365861b0d9e) (w 0x27162eb80d30b9d 0x2692336c0cd0cd9 0xab437949a58dce 0x27261c6869a938f)))) (q (q (q (w 0x252c4e5c801114d 0x177c47b49cd8ec2 0x182c1c687028bbf 0x27264e485f491ef) (w 0x273e2fc86511025 0x1afa4e8c3bd0c51 0x189a4e9c619077a 0x1b3a4eac701077a)) (q (w 0x1c0a4ebc60b06fe 0x270c30349d193a2 0xdfc30149c38bd6 0x276e2d986be93b3) (w 0x277633887211279 0x172a4efc16f0acd 0x26c2e286110ab2 0x170c22984868b97))) (q (q (w 0x22ea4f0c5c50e26 0xf3447c8257074a 0x207c3fb43a581c6 0xb4c1d548bb9392) (w 0x1b2c4d086c691f3 0x1c024d0c6cd1212 0xef449a49e38e42 0x1c4c245848d0cd2)) (q (w 0x1c6c311448d8b8a 0x12344f149e58cd2 0x25da246c3e913a2 0x1c6a4bbc9a510ce) (w 0x179c39385e50f72 0x252441b86de93cf 0x72c4d2893d1296 0x2c003813893d3))))) (q (q (q (q (w 0x164e38e85928273 0x1f723e5c27f0f95 0x10642c948bd917a 0x11fc225834c93d7) (w 0xf9a1a6c4ad095e 0x27862e4874313c2 0x27b63c783511231 0x27be37c894f09a9)) (q (w 0x1bcc37b89990de1 0x27c64ea87229333 0x1cba4f9c43b0b85 0x188429d49f588d2) (w 0x279c19589d48a77 0x1c742d387230e4a 0x27dc1be89ac93ef 0xa3a4d6c48307c2))) (q (q (w 0xdfc36549f984de 0xcac31349fb8c0e 0x245436445cf8b9e 0x17d41bf868c922b) (w 0x17ac1bf861a93fb 0x2646098899093ff 0x24ea3f5c1f70fd5 0xf6c2c4493b8dbe)) (q (w 0xf661ec881e87b7 0x1ef21ebc3d71045 0x12ec47745898972 0xa7e14f888a8f7b) (w 0x141a1a4c349126d 0x12fc45945078266 0x222e09280109047 0x1c623cfc1350f3d)))) (q (q (q (w 0x8b445f43d587aa 0x9ee13d83a48e33 0x13fa1a8c78f06a1 0x12f41eb43a587be) (w 0xa7e166829e87af 0x1692166c22512a5 0x4ac4e044ff896e 0x22ce01e83668b4b)) (q (w 0x252429d843b0b11 0x23be4b889a50ce2 0x24de37f89ef0de5 0x21e24a9c32b13cd) (w 0x1cc419e834b0542 0xcac21d85e2867b 0x1ff21a5c45b08ae 0x181c37f86cb129e))) (q (q (w 0x21e60ce88008ffb 0x208a4e0c5671395 0x10ec36b49cb8832 0x121c46284a093cf) (w 0x8743898759077e 0x1c842e2882512d6 0x1ac210ec46904ce 0x27be259858d0b16)) (q (w 0x182a4b7c96f0c7d 0x67444f4a018702 0x227e13a87c90eca 0x207a13dc27b025d) (w 0x10e44a14a038136 0x281e47e868c940b 0x28262c987211269 0x282e13e82811279)))))) (q (q (q (q (q (w 0x27742f883810cad 0x9c4137893c93bb 0x8944ee893c941b 0x10ec3de49dd8422) (w 0x284619083da941f 0x2406480870d0b25 0x284e36483810c09 0x30409388b300c5)) (q (w 0x9340d7801f021e 0x82410681cf0496 0xa3c0a3815b1232 0x1c6a00fc2290372) (w 0x1c6a087c7bd0e2a 0x73c09e436986d2 0x17c086806104a6 0x159238ac1830402))) (q (q (w 0x1bec2f383d50656 0x1b6c36687030dfe 0x10ec234810e8acb 0x1b6436b86d5021f) (w 0x28244f148b38dba 0x1eae1fc87aa942b 0x285e0d889ad1165 0x1b2c32185cb0c0d)) (q (w 0x1c942d383b312a6 0x285c08b871d0e46 0x6ec0d889091166 0x1b542c38a0e8b97) (w 0x1c7436e86d90dae 0x6c42e58121135a 0x240a2e5c28f0376 0x10ec4e888a10242)))) (q (q (q (w 0x1bfc37d85e70aca 0x172c36d86cd0e06 0x159614781b10376 0x1c944f185a712a5) (w 0x172e48482110e3a 0x48c38e855f0919 0x8ac48482110b96 0x123439086dc891b)) (q (w 0x123611589090422 0x38c0a1805d025d 0x1f44100825901e2 0x254a02ec18312e6) (w 0x1c942d389d10246 0x1b6c37f871d0e46 0x15941158909091a 0x10ec2bc87bc8287))) (q (q (w 0x180c305848d87f2 0x1b3c24686c68acb 0x181a246c5650702 0x9522b2c6cb0702) (w 0x172e4f48579834e 0x1e343ae8a0f1275 0x15940d8848d02f2 0x161c0db85cb1426)) (q (w 0xe04301448d8e3a 0x11a430545658d8e 0x1064244893f0702 0x172e3fe8a090aca) (w 0x169c246828f0422 0x50c095801f0e3a 0x22644a58578891b 0x8022bcc6eb051e))))) (q (q (q (q (w 0x27743c581830092 0x191404d8579051a 0x7c24686cd0c12 0x12360a1811f0256) (w 0x1a6434a8381021d 0x1a5c2fa868d0d3a 0x15e60698812821f 0x10ec49f86470c16)) (q (w 0x26623fec7bd106e 0x1bf2450c6f704ce 0x228441b87fd08d2 0x280436747fd93ca) (w 0x284c2b287bd0876 0x204c32145658ffa 0x159436586070cca 0x161c2d385b709fa))) (q (q (w 0x43e087871d0b92 0x84438e85a70b95 0x159608781b1051e 0x1914314809b10c9) (w 0x159436686090d36 0x47c0958125091a 0x26b44bf41438286 0x1a3a246c26f04e2)) (q (w 0x1b642fe861d043a 0x26b435186590dba 0x1b6a10ec909091a 0x474484821d13ee) (w 0x278210ec1170232 0x19c44d283bd06fa 0x25fc29d86571292 0x1236139826f04e2)))) (q (q (q (w 0x1e9430585790d39 0x15964f2883708d2 0x26842b289f10db1 0x172427e85a71212) (w 0x159638e85b71332 0xefc41b85850911 0x1c344b584690876 0x1b7436c861d0dae)) (q (w 0x26b436886a30cb2 0x16dc4cc8565024e 0x159638e85870b4e 0x24242bcc97712fd) (w 0x1594090827d0502 0x87610e825d091a 0x1b6c4e885b90949 0x1bec21d8a0b0e06))) (q (q (w 0x97410e87030dfe 0x261a10ec143003e 0x12842de87130e36 0x26942f8843b0702) (w 0x25c432b89490ce2 0x123612e826f04e2 0x10ec47e846906d1 0x1a3434e86990d2a)) (q (w 0x280c3d243698d2e 0x6cc26e85250442 0x5a449f87b903c2 0x282441b887d13ca) (w 0x172427e871d0b4e 0x17142b884190e12 0xfe41ac883c82d3 0xe042f585ed103e))))))) (q (q (q (q (q (q (w 0x24fc1f186ce89bb 0x16dc0b48a1309ba 0x13f42e285710e3a 0x280c31341698b92) (w 0x1b2c292c6070c86 0x16dc27e899902d2 0x43c1b4871d0b92 0x1a6a087c25d091a)) (q (w 0x191404d8a0d10ca 0x43c36686290c12 0x494095811f025a 0x7dc00f8143043a) (w 0x24ac02983dc803f 0x191c2f4860b0d7e 0x48c311410f8d9e 0x50e39288270e4e))) (q (q (w 0x180c3118a030c7d 0x1a620b4c6c70d2a 0x191210ec6cb0a4a 0x182434d86291406) (w 0x50c36a43698d9a 0x213c10441438dee 0x11a4386872e891b 0x640b845258dba)) (q (w 0x161641e85658822 0x149636c85250db5 0x72c0ad88ef12fd 0x16e644c820b041a) (w 0xa24292871511dd 0x8441128229051a 0x2ec08b811f0b72 0x16e600f871d0b6e)))) (q (q (q (w 0x10ec23483f91219 0x4bc07188068b97 0x283c4d2468d8306 0x6e40d8893b12e2) (w 0x190c4b6863e8e13 0x9bc44882528e2b 0x2440a981a50e2a 0x1c240e5820b0412)) (q (w 0x17142b8871d0b0e 0x1a8432041a59132 0x24449b85cb035e 0x82410681bd0496) (w 0x9744cc88250f4e 0xf8a2e5c71d0b6e 0x56c4b889a51292 0xa3c12e826f0b96))) (q (q (w 0x226438e85b7034a 0x61c35081ae834b 0x1ed404880bd027a 0x82410681cf0396) (w 0x191c1fc841102a6 0x1c0437e86f7126a 0x4f62e285710dde 0x2834105866d04a5)) (q (w 0xf8e37581b91296 0xecc104824d075d 0x97450687e302b6 0xb4c0bc83e3051e) (w 0xfe421d881b0866 0x1bfc37a86fb0c8a 0x7c44c813d034a 0x15ec38e85b70b72))))) (q (q (q (q (w 0x6dc384413d904a 0x122420c8986834b 0x17e21f1c9a51292 0x1a341c681231386) (w 0x28542af85b90a4a 0x169c108822907c6 0x172e38e813d044a 0xec10188d100c5)) (q (w 0x60c138880704aa 0x69410085cb025a 0xdd42c385b9003e 0xf8c0c18271142a) (w 0x4f410882250452 0x1d4a2e5c71d0b4e 0x103c083866d8552 0x24d4323804907f2))) (q (q (w 0x80438086fd0dee 0x9c40c185cb036e 0x7c50a837507c6 0x169c28287350b72) (w 0x8442e285710e3a 0x172e09e8229044a 0x41c0378097098d 0x5fc024850f020a)) (q (w 0x206c2198201006e 0xfe421d818b0306 0x5cc322893d141a 0x1bfc37a86090df6) (w 0x172c33586ad0e06 0x15ec09e82250452 0x16e428288250e6a 0xfe42b7413d8476)))) (q (q (q (w 0x25244a586df0832 0x56c49e8971134a 0x54c0e581bd1132 0x8ac4a280b3041a) (w 0x69209ec01f027a 0x6e43ae89a5093a 0x1c3c0a14173836e 0x1ef41a589e68287)) (q (w 0x1c742c381430832 0x1a5445086228287 0x189440f864082ff 0x5fc3de843b0d2e) (w 0x141439a8143024a 0x50e38e85b70b0e 0x540d2c46b02e1 0x20f4208843d0652))) (q (q (w 0x162c22d878b08c2 0x191c2f483f90f7a 0x1bb437e86f7126a 0xd5c04880bb0286) (w 0x17142b8871d0b0e 0xca641287a7126e 0x1bf437b89351245 0xca40d4887e8697)) (q (w 0x6c400f81bd039a 0x5ce09e81730376 0x104416085450565 0x1cb4361804f1192) (w 0x1bcc2f2869907f2 0x17142b886ab0df2 0xd2a0e6c6110f16 0x1c5409a81cd0286)))))) (q (q (q (q (q (w 0x24405d832902a6 0xd5c0b9820b0412 0x6c42e285710376 0xb620a1c13d003e) (w 0x5f420e85010a92 0x115c218832502f6 0x75c4d385870afe 0x262c21d84ff132a)) (q (w 0x24f42f383f90e3a 0x1bfc37a869b0df6 0x50c33586e90e06 0x6c40dc81bb036e) (w 0x21742094143827a 0x74c0a982050106 0x18920b9c1eb1232 0x1a5c4b8881f0502))) (q (q (w 0xaf42398170839b 0x1ccc25082e9060a 0x7ae00b843b0fc6 0x73440f827d0c49) (w 0x1e2c1ff81eb0d2e 0x56c38a84110826 0x82404880bb02a6 0xd5c20c81730416)) (q (w 0x1c742db85050e6a 0x73612e85c50ae2 0x82419f81531351 0xfe40de81c3111a) (w 0x25ac25084410886 0x253c37c89370d32 0x26640e686670d56 0x17142db87a70ae2)))) (q (q (q (w 0x73612e871d104a 0x17142b881730919 0x1bf437b893507f2 0x106c3a341738e02) (w 0xfbc0a98411083a 0x11c423782e502f6 0x15fc25084a50866 0x10ec1fc85b70e56)) (q (w 0x1a6c37d871d1316 0x1ab437486ff0dea 0x9740b981cd0cd6 0x5ce00f813d051e) (w 0x50c05981a90419 0x1e920a1c01f02e6 0xdc404880bb103e 0x20f409282a90cd2))) (q (q (w 0x1a7447b83f90a4a 0x106424489f50dfa 0x141439a822b003e 0x17142b8871d0b4e) (w 0x84409e8a1506ea 0x4940bf41738286 0x5fe38e85b70e1e 0x189c22083c10b85)) (q (w 0xe1c0e181250b1e 0x24dc34c87110912 0x1c044a786f90c0e 0x5fc0b986670d56) (w 0x169c3d383e30316 0x4f438e8825142a 0x8a411582250422 0xd144ae41738286))))) (q (q (q (q (w 0x99c46184a105ca 0x1544238807482ff 0xb944cb875f027e 0x1cdc195838509ae) (w 0x48c2f381250db6 0x107420d817f0c52 0x10ec37486ad0cd6 0x16dc2af818b07f2)) (q (w 0x1e9c4c5857f0e3a 0xbfc35e41cd904a 0x10c40e68733081e 0x10ec1fc872b0afe) (w 0x1a6c37d893d1316 0x1c0c37f86f50c12 0x894115822902e6 0x4f400f83570286))) (q (q (w 0x4f63fb861c803f 0x50e1c6832b0b99 0x19940b9c8510bc9 0x73608f812d0c86) (w 0x9120f5c1470b55 0x23e2105c26701a6 0x7aa13ec0cd065e 0x69c3c642818452)) (q (w 0x802159c2750342 0x1f2444f8879021a 0x1d8447889290452 0x42c10342c184ea) (w 0x6844a58277059a 0xb0414681b70372 0x9ea085c2750ec2 0xdf44e5427b8376)))) (q (q (q (w 0x14dc29a853d001e 0x9ec05887410ece 0x61c0dd81b10216 0xb3410380790f1a) (w 0x252c0d08277051a 0x9d43b081b9036e 0x225c257400f803e 0x1f5400783c710f6)) (q (w 0xb3423e820700f2 0x68445e894b04ee 0x1d8414681b70372 0xd32007c01f04ea) (w 0x8a44e6805d078e 0x3c47889290456 0xd3a007c01f04ea 0x229c100820312c6))) (q (q (w 0x8a43e4889f10f2 0x1d8415988f11252 0x3e00f800f04ea 0x27ba02ec7170e49) (w 0x9fc494870d0362 0x1744bf86d90bba 0x47c08e81191212 0x3c140801f122e)) (q (w 0x1b6448086da8163 0x474484821100ba 0x2c608f80b10456 0xa3c0d4890b0fb9) (w 0x15e409782850217 0x7c48b81eb1212 0xa3a100c00f0162 0x80413f82078376)))))))) (q (q (q (q (q (q (q (w 0x245c0f589090af2 0xeda100c00f003e 0x59411083270a2a 0xfa423687070822) (w 0x1c6c20c89eb0e4a 0x261c4bf83f910fa 0x14ec4b889a5127a 0x15c438985c90e86)) (q (w 0x9fc08542218b8a 0x245c0f581f70442 0x25fa0fbc00f003e 0x88632b893d06fa) (w 0x9de1be87c70d8d 0x28c1db804b0999 0xf641ea8105014e 0x19142f3837b01a6))) (q (q (w 0x1ab4374869b0c52 0x1b2a025c6cd0cd6 0x12e025837d04ee 0xfe440f8359081d) (w 0x1b5c30e86390e1a 0x1a3c36086d90daa 0x9fc14781b10096 0x49c09081f70442)) (q (w 0x13f40588201018a 0x17142b885c90e86 0x245c0f584b30b1a 0x2042025c00f003e) (w 0x17c20fbc4670516 0x1f0c29d864f1406 0x1c6a063c27f018e 0xa3c2e2871303ee)))) (q (q (q (w 0x87448b81eb018e 0x13f4095812502d2 0x25c0b841f78b92 0x207c2c58387107a) (w 0x186c2ed85fb07f2 0x284c16184dd0c6e 0x100c17581f7140e 0xa3c0d887bd08b6)) (q (w 0xda40b48419018e 0x494095812d043a 0x7c48b81eb0096 0x15c42e484fd0162) (w 0x3c259858d0b8a 0xda44f581688097 0x1cdc2f04097843a 0x17243a1890113d6))) (q (q (w 0xc8c4d840c79212 0x10843d1846d0e4a 0x1bcc36c85e5083e 0x1c4c4dc8593018e) (w 0x179a063c9090b8a 0x31c37f86db0e6e 0x15e40c580970246 0x17243a184fd1212)) (q (w 0x5a420c8654812f 0x25c092821d06d2 0x89411582290512 0x13f4389804b0422) (w 0x3c00f85c90b8a 0x273c31a404b8162 0x1b2c1be86d8812f 0x84448b40b18dfe))))) (q (q (q (q (w 0x31e36a897f13d6 0x1c6c1fc846b0b09 0x5a64c389710832 0x11ac32f86a70e8d) (w 0x122c4f5842508da 0x62c48b82110b26 0xba418e832702d2 0x21f406387230e4a)) (q (w 0x31e2e285710e26 0x1b6c392831d0d79 0x9fc112810a82d3 0xa041ab80c70296) (w 0x7c0258169001e 0x1e8c236858e818f 0x245c10885930916 0x6ec02e410b8316))) (q (q (w 0xba408589a5124a 0x1c7439187250b4e 0x1aac37f86f30db2 0x3c14080c70cce) (w 0x244c232405d803e 0x8340de832f02a6 0x2cc115894506de 0x1a5c2fa83f90832)) (q (w 0x227430240c78d2a 0x42e05d811906e2 0x207c1fc809110d1 0xdd409e85ed0c0a) (w 0xaa40a98780827b 0x2cc1158371041a 0x244361817082d3 0x644be837105ca)))) (q (q (q (w 0x10440a185cd0552 0x4f41fc8123081e 0x5a42f686050bfe 0xdd41ab84190216) (w 0x13f41c48383071a 0x15c4412857b0b92 0x26cc4c3410b8b8a 0x25141b7891707f6)) (q (w 0x42c38780b30456 0x1741ba838d018e 0x3c00f804b0502 0x3341e687c4818f) (w 0x207c308861d0217 0xdc404880bb0c72 0x1e9c2b8840f0552 0x20942e284fd0af6))) (q (q (w 0x1b5c38683f90b92 0xdd4063868f0daa 0x3c00f804b00ba 0x167c1dd8298818f) (w 0xe141c581dd09ae 0x18a4304832f0656 0x45c08c836f0bce 0x1ab41ba80bb023a)) (q (w 0x4f641287a70dd2 0xaa423283d30829 0x50e1b78371065e 0x2cc308810b1175) (w 0x4f432281430122 0x13f42bd87a70ae2 0xfe42e488250b8a 0x31c37a86fb0db6)))))) (q (q (q (q (q (w 0x7c025800f0936 0x1cb2063c05d06ea 0xdc410682a902a6 0x1be438880b30456) (w 0x17406383750de6 0x24e44b8405d8096 0x119c48b85731232 0x27ac41b85710422)) (q (w 0x7c14084190b8a 0x17841d286b68167 0x2cc063c63f0f12 0x1740968125023e) (w 0xe9435e40b3801e 0x191431485e701a6 0x47c00780b30d36 0x2ce02e812d024a))) (q (q (w 0x241c22a843910b5 0x16341e383f70626 0x17409684190966 0x7e00f80b306ea) (w 0x1e9c2b880910285 0x34c41285c50c22 0x1a6c322862907f2 0x3c063801f0df6)) (q (w 0x4b4092811f0096 0x7e059837500ba 0x12e09281cd0d75 0x12a059c1250399) (w 0x17400f85c909fa 0x47c031400f801e 0x12e1e383a8803f 0xf6a02ec1831001)))) (q (q (q (w 0x1aa441c40c7863a 0x20c43f410b8cc6 0x9e4457413d841e 0x614457414384b2) (w 0x73c09d41438286 0x14da0b4c25904ae 0xeb20c2c0f101de 0x11d415c41cd879a)) (q (w 0x5a6460816883d7 0x14e20fbc083107d 0x222c49042018666 0x3b43a5421d923e) (w 0x20ec474421d843a 0x88600882a71126 0x884407824d041d 0xcdc01382b7080e))) (q (q (w 0x2f41ca836f06e2 0x1d2a10ec011043a 0xbcc2d8422b923e 0x101c19b82b7054e) (w 0x2f41ca836f06e2 0x87610e80110456 0x9de31e83df0d69 0x941b8833710dd)) (q (w 0x1ada13dc0110fe2 0x2082159c63f07be 0xade11580bd000a 0xebc451824d12c5) (w 0xa8442d889705ea 0x441e3874f04f6 0xadc11580bd043a 0x253c3fa89368573))))) (q (q (q (q (w 0x1e9426a42c18962 0x1f7c26a42c38c82 0x170416183df0d72 0x84416085630b4e) (w 0x574451820d037a 0x8743c180bd06ea 0xf7c35d421d8566 0x94418042c18c86)) (q (w 0x83c10682c7075e 0x8741b880270042 0x9dc13d82a1078a 0x2f400882b70572) (w 0x17e2013c91f0456 0x194a10ec5ed07be 0x1afa115c53307be 0x8aa13dc64707be))) (q (q (w 0x1d2c01388e1004e 0xaa419788308457 0x1c4c41e815f090e 0x16dc2de856d0b82) (w 0xade20c83f90962 0xd943f888971011 0xae600883c70e9e 0x113c0a581a30699)) (q (w 0xf1c40b833710b6 0xfdc43b81a38022 0xb0e00883c70572 0xebc07881d311f5) (w 0x20cc42182dd08f6 0x20d446d82cf10ae 0x1d3c00482c30afa 0x1d2c1158011078e)))) (q (q (q (w 0x6a4492800a83a7 0xebc078813d02b6 0x68c42d82dd0896 0xcdc00883c70e9e) (w 0x8ac01381d30fce 0x7ac1b8413d8e96 0x74c09e857d106a 0x1d2c0138011078e)) (q (w 0x74e15b82ec827b 0x1fc40f5c2dd0751 0x206a15bc01106ca 0x11542c3879107f2) (w 0x1ae2161c4b10876 0x57a167c64107be 0x161c1d485c1065e 0x11a4161845505a6))) (q (q (w 0xb3c21d84b10832 0xa7c2c188928587 0xfdc18982c30f06 0xb0415982770022) (w 0x1d2c15b82d984f6 0x8ae09e82770456 0xe543c184690f55 0xb6415bc01106ea)) (q (w 0x9c11587e7065e 0x4f413d82c10e96 0x74a013c2b3059e 0x136c0af41d388d2) (w 0x2152115c4b1093e 0x2444197822b08ce 0xf143f8843b1106 0x74c3c182770022))))))) (q (q (q (q (q (q (w 0x9ec16780270766 0x1d2c15982c1027a 0x21c2013c011023e 0xcb209ec2a105ea) (w 0xf7c319429f853e 0x7ac40b42e98d16 0x1864105868a83d7 0xf7c2e842ed8c6a)) (q (w 0xbec40442f58bb2 0x19da180c3950fe2 0xc96013863107be 0xae00480790055) (w 0x1e401582f10755 0x1d2c013836f11ce 0xa4c0bf860c8057 0x6cc200841b0266))) (q (q (w 0x10cc40d83df02d6 0x16dc17687e908aa 0x170426c858d0afe 0xcbc232859b0b32) (w 0x4b409582f50056 0xc940e384b1024a 0xfe421d831305d2 0xb0400883f5059e)) (q (w 0x1acc0b8402b8566 0x112415e82ff067e 0xd5c16181d3056e 0x6413b87f105c2) (w 0x169c2b68411107a 0x87410d83750ac6 0xc943a58011072e 0x5c616783f90832)))) (q (q (q (w 0xc1c15e84050349 0xcbc218845502be 0xae442d88f30872 0xaa400c817104f6) (w 0x17042c6883d0822 0x169c2d7856d0f22 0xfe416084190ac6 0xdd41ab84b1059e)) (q (w 0x9dc3f882e1071e 0xfdc1cb821d0436 0x1d2c00888350f06 0x9ea0afc2b3064a) (w 0xea4404832f0ff2 0x87438582fb0436 0xe5c1c787f10f06 0x442588375072a))) (q (q (w 0x5c619282770e96 0xaa0bfc5d3102d 0x20ec0d1402b8476 0x26ea0d1c01110b6) (w 0xbc411083af04ba 0x8443d941a58536 0xa9c23a89670122 0x166c29084d9034a)) (q (w 0x68c15983f908ca 0x71c0b8802b04f6 0xcdc19782cf064a 0x9dc0af874b02fe) (w 0x1d2c15b82b28057 0x126c16c82c1065e 0x57c3a5817f059e 0x69641d85ba82e3))))) (q (q (q (q (w 0x1d2c13b815f0602 0x23b445341b38022 0x15dc0e881b30b76 0x5c413d83010346) (w 0xcec013802b05d2 0x9dc3a5817f066e 0x872015c01102be 0xc94008821b0256)) (q (w 0x5c63f582c482bf 0x119c21d822b0565 0x241424a82c1065e 0xac1d9815f0f06) (w 0xb020afc21104f6 0xf1c13d83b303a6 0xb3c159802b0022 0x71c3cc87b282ff))) (q (q (w 0x12540fa81ef05d2 0x2441fc822b08ce 0xacc197833b074e 0xb0448881e90876) (w 0x9c0bf87830ff6 0x57c13d83250766 0x1fc41e182a7059e 0x441e383c504ee)) (q (w 0x1ffa008c74b0056 0x10ec085402786aa 0x4648f80108057 0x39607280e90a6d) (w 0x1c7203bc077011d 0x12d4380408f8022 0x741b8410b8976 0x12dc37f40218042)))) (q (q (q (w 0x264300415f896a 0x14c2f4417f8cfe 0x6ce02987388347 0x16fc4f984850e65) (w 0x1ffa0e9c011063a 0x2394321421d880e 0x42e08587028443 0x922115c9e70db1)) (q (w 0x12ec37c42778a52 0x12ec321427b8df6 0x12ec37942b38c8a 0xe4c1e742b78dea) (w 0x42e0af810a8573 0x1afc35c85b30865 0x8ae11586dc82bf 0xaf64db87cd0db9))) (q (q (w 0x83c45180b70275 0x40e0088102816f 0xd72083c011020d 0x441f6413b8022) (w 0xb0e00883e88583 0x422082c0110209 0x441f541098022 0xb3e00883e6858b)) (q (w 0xd8a16cc01106c1 0x441af42e98022 0xbd6008830c85db 0xc2a17dc011061d) (w 0x4418842ff8022 0xc1e008878a8603 0x2062185c0110efd 0x44391430d8022)))))) (q (q (w 0xc460088720861f 0x20b2192c011103d 0x4424543298022 0xcfe0088504865b) (w 0x20921a2c0110b89 0x442e4434b8022 0xd5600884b2869b 0x20aa15ac0110569)) (w 0x4430843598022 0xabe00882ae86bb 0x214a1afc01110c5 0x3618022))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,136351723815006),(8,95),(15,1013389090593259654),(16,118761685377159),(18,118761685926023),(19,9298280534815987663048),(21,37783101318056363772248104),(28,126033247002113479417102347),(31,7490215850328657715346),(33,16616688715103144019930474951534026758),(37,139103322128586),(40,82209907568657337390530567),(46,1026923531458666664),(51,1008885488952279121),(52,117660227911766),(58,13652112894997371207764),(59,954879131560116373),(63,103366643761299),(67,1072091135083769661873400815641),(70,1396148323836420134),(71,3383424),(75,86445059002895919177457742),(78,117570471175457090184601610),(85,118477903405421912725274630),(87,931005871208085898440947269720),(88,1117015867252408409),(89,1288153200969252943),(91,7932924208294927843466),(97,963870386486960267),(99,100949475365906288218857486),(110,163425615864559321056148537350),(114,842260551895662704),(122,9187577545777181294761),(129,157232243359766),(130,157232243359758),(131,157232243326990),(132,1288046537603203086),(133,16913465473),(135,76170222553837499367522392),(156,1026919682631073959),(157,1540279456911474758),(158,130306893594829),(159,14905419600110310195234),(160,92918531571846),(161,76472970648196653763477643),(168,194620672491619),(172,1324114368224616454),(175,1630441610150527018),(180,846779546565034118),(183,15369437304),(184,7896026205551489114135),(185,10552186190086157885466),(187,136905573990569),(191,1031424380426772503),(192,1342130966025822218),(194,102814740168816),(196,102266125508746),(203,4237315833064222388369022851401518292576829506),(204,1026919682966642856),(208,1139547057784520881),(209,9297807599670978142223),(210,9335065932173967728827),(217,86441775126610894857117713),(218,112443752373287389384572978),(230,139102315061402),(232,100067639189650),(233,316950433453541338961872126031),(234,102816552272011),(238,112443752373287389384835154),(243,1000293334364073782189368819741),(244,128107534688406),(245,14765670539),(247,6936818046562150334610),(250,136905573990589),(251,116010826260627),(256,2028456387020017684960776139390982),(259,12617973905),(261,11585118260681968443421),(266,123617129618052973334986786),(270,136905573990600),(272,86869808095262),(277,138553498378336),(281,1522263958689046551),(284,67133518578305132504567109716080394274),(304,14020088512500382261301),(315,1292565532004139034),(317,16644055146),(318,120951849705499),(320,12483748009),(332,14794739153262386675778),(335,1135044009322446992),(343,12322888955985366491143),(345,136350046101534),(346,827042477460455760500823244872),(347,16644055142),(348,9335079445721964552407),(350,16913268865),(352,1585337444088873040),(353,1585337444088905816),(354,1585337444088905808),(355,564568668109027016408521334934),(356,16443482301),(358,102816619602087),(359,12987084341976316444752),(364,1540279456911376406),(365,454634856505791655805331191643960242651202),(370,1630361895557636173),(372,1540278906820018198),(374,1540279456911474710),(377,1121520016703463627),(378,1504246261309063182),(381,1504246261309030414),(383,1504246261309063238),(384,1504245711217672206),(387,70370824732686),(389,5829675574435646717966),(390,2066283061724846407694),(391,70375254491224),(392,68727597629496),(402,1288061931101593622),(404,576491542320398358),(406,576527280542253112),(410,1522263958689046546),(414,117658080133258),(415,3539072),(418,3440768),(419,10183021592041931055122),(420,123709354041488),(421,3408000),(422,3506304),(423,118211594076303),(424,1135044007644528807),(425,116009148244110),(426,3473536),(428,576493191252230170),(430,70370824765462),(431,1504253408134668358),(432,827009236169709322316370542671),(435,7896116293487090090123),(438,972895727079022663),(456,1121521666105204940),(466,576504185093308433),(475,123314123386407213708361757),(484,1139531665762648237),(487,1139536065151606984),(491,1585333595798102089),(492,10551974491763392094230),(493,12322888959833724805134),(494,3247018808625449869326),(509,136355885244595),(515,16711983320),(531,487304290122605574901487301315249060757570),(533,15638003880),(550,16913375436),(551,15906472108),(570,118211527385238),(571,13724936103172250435636),(575,136355885252788),(576,138554908500148),(588,136905574064281),(608,14351864145614343323654),(609,1666400589724663858),(610,14499438098204019736582),(611,14647012050793696149510),(612,14315123789751604543522),(613,14942159955973048975366),(614,15089733908562725388294),(615,15089887040847405711394),(616,229255959691314),(617,3449143),(619,576514084926357584),(620,3547451),(624,4722848424660931526698),(625,3514641),(627,3350805),(628,355821206282387470),(629,3514649),(630,76473745596113478644859049),(633,3547421),(634,3383583),(638,3514655),(639,4612194984015461744688),(641,14499591248083033849922),(643,30225285546889652440727562),(644,102816686686381),(646,14942313105852063088706),(649,96768432914471),(650,3350841),(651,3383607),(653,3416379),(656,3547447),(659,3350845),(660,2580767),(664,87421510336535),(667,80273610948720),(669,810742502202245148),(671,80273610948714),(672,15052993570294320398402),(675,136901815623856),(677,2892111),(678,3481935),(679,3514703),(680,3187027),(683,3383639),(684,3449175),(685,3514711),(686,1288077325875011610),(690,487301631484064890391735115939970007236679),(691,1026919683100868776),(696,3449191),(701,3416427),(703,3481963),(704,2974031),(708,14020088509751603503133),(710,3481969),(712,13577312604388663763017),(713,4722911475605470642232),(714,9150593954294085918775),(715,3449203),(722,10552226713686711427089),(724,12617969311018801094687),(725,837770698043064489),(726,125359426871496),(730,139104597278924),(733,139104060407995),(737,4722929496601989464156),(739,11811659833),(743,702640713217220636),(751,810742502202146832),(760,810742502202212376),(791,1008910232930467870),(805,819754099772031030),(807,837768498281513018),(808,837756402579128347),(811,963869287847886934),(813,1008886590141939808),(816,13577871088677286715472),(818,837756402579406875),(822,118761684787223),(824,1135006073687965820),(828,10551929466763845296145),(865,4722789864667407892497),(898,12322934001327489499206),(903,1117015863091576921),(907,9664471121),(908,1135044010865778868),(911,4722789854223926706202),(914,576514084926324816),(915,79171683098705),(916,711647912471961630),(917,3481959),(918,4722848424660931493926),(920,14094123146),(921,4612194984016132948048),(922,3547423),(924,10551974489564368805902),(925,139104597016747),(926,136904768675993),(927,37782916796577929243353117),(929,3514721),(930,1134987379708313724),(932,13577366650333306880080),(934,2810167),(935,16980418780),(936,12322934001327489499150),(938,1292565532339650582),(939,139103523545288),(940,3416445),(941,1121530462063755417),(943,14315123807345938333762),(944,16980418748),(945,139100771729562),(946,139100771664026),(948,87421510402187),(949,102815008735371),(950,2213875031462549700630),(951,18136064257745605194104854),(952,1585329197751697487),(953,1414163272303042586),(954,139103322128538),(955,2744607),(956,2951834874649078087697),(957,16644833409),(958,138548666703896),(962,86868331618334),(963,123152215335008),(964,837756402579324955),(966,102816619602090),(967,16711983288),(969,120959836577951),(970,1116994424628682904),(971,1711436585998450748),(973,13577312604388730871887),(974,19949416044135956002979846),(975,2028404386284037923462673126735878),(976,2028404384168011861222355525255174),(979,3416435),(980,968367938464727174),(982,139100771164253),(983,1121517817747185848),(984,125356406612103),(985,1396148323836420118),(986,1026919683100909714),(987,846779546498138285),(989,120960373448863),(991,102815814008966),(992,136355885293748),(993,810742502202261534),(994,111838994896594226715123810),(996,1139547061005811892),(997,139102986346675),(999,203426093613138),(1000,103366643761311),(1001,139104597278907),(1002,134704537428114),(1003,9334894774494990540970),(1004,1950091627960090666),(1005,102816283967647),(1006,139104597016748),(1008,229255959822418),(1009,14020088508102268911676),(1010,118208171556999),(1014,1139544859902181549),(1015,14094540954),(1016,1026944424662982860),(1017,1121521666642092236),(1024,1026919682631098536),(1025,1135044010866049236),(1026,7261870236196289693586831184281622),(1027,102815948423322),(1029,990909579994415250),(1030,1950091627960131610),(1032,139104597319868),(1033,1288077324264357913),(1034,139104597278893),(1035,14765670604),(1037,13356005721448725102666),(1038,134702725243050),(1041,34155991763781452579602449),(1043,4722929486155689426973),(1044,15200693646216236204092),(1047,118761685926088),(1049,9187577552375861928136),(1050,1121520017039089872),(1051,4464634545523806421080),(1053,130307229155533),(1054,13208413754460270772294),(1056,136901479940246),(1058,1121520016703504584),(1059,118210050744479),(1060,11437373169657520209951),(1061,111225787599529900205940815),(1062,102816283861146),(1064,1288072926217846801),(1068,15906463915),(1069,1139547061006074068),(1071,113652604392412726822567977),(1072,114852675792886373922201692),(1075,4722875442960160981071),(1076,108206830817305543899406434),(1077,106390195055573523063570461),(1078,842273197286178962),(1080,120960642089162),(1081,828762947153215635),(1082,203423812059186),(1084,1067478468093370536),(1085,120960642089164),(1088,136905573728345),(1089,9298280537015480721624),(1090,136904768684185),(1091,139104060407965),(1092,846779546498138282),(1095,138554908508349),(1098,10551960978765486702617),(1099,15906521293),(1100,12550865069),(1101,136901546647657),(1106,13208413748962376736809),(1107,139100771729578),(1108,1288077325875011598),(1109,13355924648406880313355),(1110,15200693644017212915800),(1112,1139547057784520876),(1114,9335169517713907744948),(1115,1139547609419415733),(1116,4722789854223926640666),(1118,139104597016753),(1119,9298280537012527620276),(1121,114852675792881974466011165),(1122,2535600816102142132265419658395682),(1123,1116992771535577142),(1124,123615100291544634567647238),(1125,102816485294234),(1126,12550750365),(1127,14765605011),(1129,1139536064144801946),(1130,1121521663957368967),(1131,134702389682322),(1132,819711762869313590),(1134,98416425255046),(1135,114852675792886373519163437),(1137,100062739587126),(1141,136905573728423),(1142,15906472107),(1144,139100771778736),(1146,1139547607473193129),(1147,9298275989428407902297),(1149,136901480038566),(1151,100066229223478),(1154,1121514518809747640),(1155,14295900304),(1157,1103483076057931942),(1159,12617973927),(1160,128107601912018),(1162,1008923974476578905),(1163,16980050093),(1165,1121498023584841758),(1166,193138594659002634868287946758),(1168,837756402579759239),(1169,1612347497450889254),(1170,139100503318704),(1171,120959836307539),(1174,1121498574079033510),(1175,14094123083),(1176,86867861291024),(1177,711630868967972894),(1179,1666470417236099122),(1182,1116991675178483832),(1184,1139544861445783740),(1185,139104060448955),(1187,138555109974133),(1189,8412557571359201657000),(1190,9298262523165921697972),(1191,138546586230896),(1192,103366442442919),(1194,16711647401),(1195,13208413754460539248710),(1196,113643749955257346237980728),(1197,123615100178952994481725446),(1199,120959836577949),(1200,842270998262898835),(1201,9335169510015715664027),(1202,1139547057784561836),(1203,136903225057464),(1204,846779546565165203),(1205,563016480183779388),(1207,86867257647134),(1208,98967590600810),(1210,1103507265045233832),(1212,3039519),(1213,963853886832238615),(1215,1008905284121591904),(1216,544988887534731344),(1217,963870386016215063),(1218,1139547609419653304),(1220,1630433370859986986),(1222,11437373169657520111647),(1223,86441664356074460052430873),(1224,1819518574713471015),(1225,8264825944945488814103),(1226,37783101309054662545375249),(1227,122408351372412926619615298),(1229,123315045737123898500644930),(1230,7707939635849688871640516262543420),(1231,1914089222441812010),(1233,7707845544853093525944491200749654),(1234,98967590600816),(1235,4612194984015730294826),(1237,87420704088087),(1239,20771215915288153484462606280588328994),(1240,33853022344527157685223464),(1242,16980541621),(1246,4722789854223926747162),(1247,10551893426970099425297),(1248,9335079424828491792552),(1250,6862891436128740794384),(1251,61578490273863),(1252,9150422813660022513722),(1256,9298275991627162722397),(1257,1134992874514653262),(1258,1134992875521319005),(1259,9298122867041077305433),(1260,684603224963620951),(1261,16912326734),(1263,6789212565475876470904),(1270,9298280511723760181428),(1273,38690238436166247341867100),(1276,102816686710960),(1277,963853890657984601),(1278,7896044216647773003834),(1279,7895909108658951888924),(1282,139103321940077),(1288,100949475365900790123339790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2437832,get4 s2437832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2437832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6a1b1c0110e7d 0x4439242db8022 0xe1e008873286d3 0x135a1c7c0110e59) (w 0x4441b43a78022 0xf0e00888948757 0x25aa1e9c0110b85 0x4441143d58022)) (q (w 0xf8e008871e87bf 0x26521f3c011131d 0x444c043e98022 0xfb600889a687d7) (w 0x13821f7c01109fd 0x4445c43f58022 0x106e00886c28827 0x27ca20fc0111379))) (q (q (w 0x4443544218022 0x112600885928883 0x3a237c011104d 0x44433400f8022) (w 0x11ce2ad82d88023 0x5c64c181710c61 0x121631182670d29 0x19c2245c7af07ed)) (q (w 0x8c4246c9a5096e 0x8c4444449d846a 0x17224fc8f104ea 0x23c447a849f0462) (w 0x12ce35f86b50963 0x127c11881830cad 0x135636788f111ea 0x14c169804b0c8d)))) (q (q (q (w 0xab41908a1105fe 0xf1c0d2881689af 0xdd419784d70bd2 0x47c15682d905d2) (w 0x13e42ac84b7025a 0x12c20d2c4fb0a9a 0x172258c6f70dbe 0x23d424f82310ec2)) (q (w 0x41a02ec8f104ea 0x17a4323849f80a6 0x12cc26a84b1034a 0x4b40958171096e) (w 0x109a0d2c05d023e 0xc5c18d83790ae2 0x41c18583dd09f2 0x1aec02983f9055a))) (q (q (w 0x181c2f286cb0de6 0x190c35586e50df2 0x5c40968483034a 0x1d120d2c12b023e) (w 0x2c00688a7096e 0x1ec44ef8801134a 0x952185c1b9036e 0x10aa18bc1a50516)) (q (w 0x6e424a8493073e 0xc5a18dc1a5051a 0xc2c18d81ed034e 0x69414684830f1e) (w 0xc2e3f084f6834b 0x150218bc66d05f5 0x125218dc3850716 0x1f8a113c2271216))))) (q (q (q (q (w 0x7a421543798766 0xf760698104873f 0x302049c0930999 0xb12060c0030012) (w 0x1cd419f44278a96 0x65426741098212 0x12ce0e789608963 0x20ea1bcc25d06f1)) (q (w 0x160421943a38746 0xfe437d44d59422 0x136e1e3887a89af 0x214226ec9110921) (w 0x161a270c2f50eee 0x140622d84ff811e 0x26e1c0809b05d9 0xba21c0c4b70d7d))) (q (q (w 0x9e41e445058ab6 0xf26268834a84f3 0xd52268c0ed00d1 0x23c414450f8afe) (w 0x742292c43b096e 0xcac16245338106 0x14e618e82c08a6b 0xcac29a87ad08b1)) (q (w 0x1b040d286cc8a7b 0x151603484bf0976 0x49c2ed80530d5d 0xd7427e8171020a) (w 0x33431b8545069a 0x255440044d189a2 0x60c3ee81ed1162 0x152e1d989268a93)))) (q (q (q (w 0x10ec21983f90d8d 0xd542bf85490d9e 0x95c12c81790a8a 0x1b2403486c509a2) (w 0x18dc0b8841a89a3 0x1264096811f0bb6 0x268c25086c108ce 0x1b3c21d84b704ba)) (q (w 0x1a426886c904ea 0x23c2db44998d5e 0x9d436784b70932 0x267224cc06909a2) (w 0x1264366808f0b6e 0x9d436784b70876 0x1a436484d104ba 0x52c23d87dc80d3))) (q (q (w 0x1a603486ca8933 0x256a196c21b0659 0x13460828107014a 0x184a2a2c11f02e1) (w 0x49431885d5137e 0x1e822b1c11f025a 0x91c017801302f6 0xd3427e835d020a)) (q (w 0x1502123c34b0a36 0x13822b6c37706f6 0xef41d344e180a6 0x11cc1a6456f8972) (w 0xf4a2b9c2ad08e7 0xfec12b43d388d2 0xf1c13a87d3075a 0xea401f83ac8aef)))))) (q (q (q (q (q (w 0x9a413584c8807f 0x15e61fc86f884d7 0x9c40ad826f1349 0x15f40ae81688afb) (w 0x1606116810a8afb 0x5760ae81850af9 0x8320c2c95112d1 0x8b4007457d82ba)) (q (w 0x160c13a85808b07 0x3c40b4457d8afa 0x12a0b4c57d0006 0x67440382df12c6) (w 0x8a43e489a50896 0x1dec08588f104ea 0x73c3da8169001e 0x57442086e70396))) (q (q (w 0x2692025c15d041e 0x9520aec2250452 0x80c0ae818304e2 0x9d4085415d8096) (w 0x1ed40d74169801e 0x96412a86e70076 0x743d881ae8077 0x72c102803b11ba)) (q (w 0x1b9c259816904aa 0x2f419e41698096 0x8240e788dd04a2 0x12c0b481870356) (w 0x7cc4d240bd82ba 0x8240ad88eb030a 0x226402588dd0a6e 0x6ba0b4c15d017a)))) (q (q (q (w 0x252c3da89550496 0x8c00e82090396 0x1b9c44c8169000a 0x5a605e815d0096) (w 0x50c1a881f311d5 0x1b9c102815b04a6 0x39405e815d0096 0x50e0b481870006)) (q (w 0x124c3ea82c903d5 0x9640cf89a502ea 0x50c10481af0396 0x12c05d80e500be) (w 0x2400180bd02ba 0x7aa05dc169030e 0x5a40c387650902 0xb24104824d0396))) (q (q (w 0x20cc09740e582ba 0x16c13980cb0182 0x124c1688175035e 0x12c37380e5092a) (w 0x2f405d8169030e 0x22644a5404b82ba 0x824373804b00b7 0x2401d404b82ba)) (q (w 0x72c0b4804b030e 0x269201dc15d0412 0x56c44c88eb103a 0x2f40b481870076) (w 0x143c21b403b82ba 0x2ee0e383588097 0x71c1f385290415 0xb643a687b2817b))))) (q (q (q (q (w 0xa5c21886a88183 0xb4421540cb8526 0x1e3c2d5856681cb 0xec41b280268287) (w 0x1c642148367075e 0x1ec00e88dd007a 0x22fc0ba81af049a 0x159c0ad820d0286)) (q (w 0x1e3c02d401d8f1e 0x92c00e40278406 0x5140dc895511e2 0x7610181cb004e) (w 0x18e2013c31d07dd 0x1b5201ec643097e 0x212c323405b8f0e 0x1ee32086350c86))) (q (q (w 0x1b620a1c3d104f1 0xe744c2415d93f6 0x1c5c03386d882d3 0x67e19082fa830b) (w 0x89c0f680e50925 0xc9408f864281cb 0x6ae31386d90d32 0x73e4d284bb1279)) (q (w 0x1aec101c4bf0d61 0x82e1c086ba840b 0x23c2107c47b1369 0x7410641a18342) (w 0x836116801d91f6 0x1f5a0e8c7cb03a1 0x23b422782278296 0xa7423c89408497)))) (q (q (q (w 0x9462048878849b 0x14d2129c4b90881 0xa941264271897e 0x9e625f8538849b) (w 0x220a09ec2fd0279 0x92c22642c9880e 0xb4625b84208497 0x80217ec4b908dd)) (q (w 0x12f40e94201852a 0xd9624e810a83a7 0x421b3c4b507a5 0x99446f4011897e) (w 0xe763bd800e8703 0xe7400783c70215 0xf4e085800e87a3 0x50c45383fb102d))) (q (q (w 0xe7400781cf04a2 0xf4c1e885bb0fa6 0x216405b880a8287 0x72c166847d0f1a) (w 0x68205bc5bb0fa6 0x3bc05b81430452 0xf4c13a857701e2 0xa0405bc3d1073a)) (q (w 0xeb403c887281e3 0xb7a0a1c1f707a2 0xa2400684af0896 0x244678143044a) (w 0x3c41e983d10e9e 0x89414488b48287 0xe74096834907a6 0x1f2c0d482088343))))))) (q (q (q (q (q (q (w 0x11fc40a41cb924a 0xf4400781cb039e 0xd2407881a107a6 0x4b405b83d1007e) (w 0x3fc0a1839d024a 0xe74007811f0566 0x177c02987c2801f 0x9d43b089c0807f)) (q (w 0x18a425d8626816f 0x1a6425d869a81e3 0x19c08f89328287 0x277c09c82088343) (w 0x3c116848302de 0x3c11689168397 0x3c492892c83ef 0x56e14181cb02b6))) (q (q (w 0x72a0d1c1a30c8d 0x3c0fb8281041e 0x18ac25b86268397 0x2494478815a83ef) (w 0x56e007822d0a8e 0x56c0e581a90039 0x39200ec00f045a 0x7411689ed0502)) (q (w 0x396007820d11f6 0x56e18e843b06c5 0xd4447581f3121d 0x3c116801d01ca) (w 0x275c2b789fe801f 0x24031401d86d2 0x2641ae4063800a 0xa3a072c67b0bfa)))) (q (q (q (w 0x19a0d4c4af0cc2 0x212033c2f50ea2 0xab409d4085815a 0x115c18e89da8397) (w 0x77c0f341f388b6 0x7fc3a682e883cf 0x8364e386ba8413 0x89634080a90c7d)) (q (w 0xdba114c00f00d1 0xc7434c422d8736 0x16a446c822484a3 0x4ec4b782ed0276) (w 0xb0418c899a8277 0x11a429242258586 0xb0615689568503 0x1752166c43b0e91))) (q (q (w 0x2a427e867710a2 0x1dca1a4c35d069a 0x13dc28d87b30b8e 0xc921a8c4f909a6) (w 0x159420743638eaa 0x86c0078612873b 0xac40ab841487a3 0xf461e885ea8563)) (q (w 0xb8e17182eb0861 0xf4e0b681650821 0xfee34b83f90d29 0xc02204c8e30d05) (w 0xc7c1b443018a9e 0xda405786d48823 0xd9a057c08f0b4e 0x23c2af82cf08a6))))) (q (q (q (q (w 0x105609385ce859f 0x128422c81df0961 0x23140ec82388843 0x1054210843b088e) (w 0x5b4211899b132e 0x183c30f83ab090e 0xf441da84690c2e 0x23c2db85a70b0e)) (q (w 0x76625d83450b2e 0x85600782150c25 0x266c42f8421088e 0x16dc0ec838907ca) (w 0x187c04785870b4e 0x11a425d86170c1e 0x1854132821483b3 0x18a210ac60f0c3e))) (q (q (w 0x8cc0fd42658622 0x3c0ed86130986 0x14941f78195099e 0x14842cb807502a2) (w 0x2564212833f068a 0x154404785a70912 0x266c4cb875f0ad6 0x9941be838907ca)) (q (w 0x187c1da83b903b2 0x11a425d86170c1e 0x8e20a8c61d0c52 0x256421288c503b6) (w 0x111c23484bb0912 0x85411d826c832b 0x1434293819503be 0x165c22384450a82)))) (q (q (q (w 0x187c1a283d506ce 0xb4425d86170c1e 0xe2404785a708d2 0x187431484bb0706) (w 0xb3c456419582a2 0x18740a88195011e 0x4ac31484690976 0x169c4ac862282a3)) (q (w 0xf4423484bb011e 0x205a0a8c62902a2 0x190a0cac3a905e6 0x1b520ecc647070e) (w 0xa402841db93b2 0x146071884c8053 0xb4c1d9842705e9 0x1aa0efc3b1075a))) (q (q (w 0x1ae16f82f705e2 0x89a0fdc31d0add 0x6ba10ac183001e 0x24c18d423382f2) (w 0xebc1bc82588127 0x206c21982d302f2 0xdd419642398876 0xecc135879684b3)) (q (w 0x5c19783ad0982 0x26c06680d1019e 0x156c10f8103020e 0x11cc18885b70e6a) (w 0x184c047833f069a 0x96432486750cfa 0x1f4a04dc00f06ea 0x119c234860b079e)))))) (q (q (q (q (q (w 0x18041c983750756 0x180c1ca86090c0e 0x10fc0bd8432820f 0x20f41558541099e) (w 0x7841e9846b0afe 0x11241d583550ae2 0xfe408385f5068a 0x17bc30384bb0832)) (q (w 0xb841ba85ff0bee 0x17e430286010fe2 0x41e1ca86090c06 0x92a074c0e903a9) (w 0x182c4a1821f9076 0x17e420c8321070e 0x3c30381070c06 0x4b42e686090c0a))) (q (q (w 0x3c10f85ba84b3 0x17e210fc107078e 0x16b40f48091093e 0x1804164833f0e6a) (w 0x182c25b810704b2 0x4b42e68607043e 0x127a0f4c11f0bda 0x17e412cc053062e)) (q (w 0xcfc1a687350a9e 0x87c303860b096e 0x4b42e683f70626 0x41c0f4811f0bda) (w 0xebc49080be83d3 0xb4c1b8836b00fa 0x34c3bc84e10552 0x47c2f585cd0bda)))) (q (q (q (w 0x17e40838125025a 0x7a42fa800f0626 0xbe41e3829e80fb 0x42203ec07d025a) (w 0x2441e3860b096e 0x34c3bc82a906e2 0x17342f6832100a6 0x494096811f0bd6)) (q (w 0x41c2fc807d07ee 0x1f60f485f50c0e 0x17b406983a50bf1 0x4b408f85eb0b9a) (w 0x1f430484bb024a 0x1f630381e90bea 0x14f2083c4bf0c0d 0x23c084c5870abe))) (q (q (w 0x113c14d83a283d3 0x17540298676843f 0x179c02986bc84cb 0x9b613a87dc84d7) (w 0xd2432283eb0c71 0xd241d386388537 0xecc076800f00d2 0x13fc0d4429f819a)) (q (w 0xa7c076829b0162 0x3c03481850ef6 0x33423d828d0376 0x9b413a81ed04ae) (w 0x250a058c1b9016e 0x11f4058812b043e 0x6e405b826d08f6 0x3c02e89648163))))) (q (q (q (q (w 0x17613a80b1051e 0x3c02e8183044d 0x1a1425f867a80bb 0x41e08385fc8163) (w 0x7b6303809f0d09 0x1be20f4c4bf03d1 0x1264444421f897e 0x12dc2f2426d84ea)) (q (w 0x12dc342428d8bd2 0x1dea14dc00f0d12 0xa7e00782bd04da 0xb2637284b70dd9) (w 0xb3e32384b70c85 0x3c34284bb0d0d 0x4461a7811085a3 0x41a10fc21f0dad))) (q (q (w 0x102c4ba42df8232 0xbde25b860a85eb 0x1bca17cc09900f9 0x17d2189c6f7096e) (w 0x2340fe86330132 0xc6e1a88102862f 0x1a3a01cc2d70071 0x1872190c699097e)) (q (w 0x1be21a4c627097e 0xbda1a7c6fd096e 0xa6c00781ed013e 0x269425f897e85ef) (w 0xe4e08f863086f3 0xe8e36a84bf0de5 0x1a7213bc0d304ed 0xf9a1d5c699096e)))) (q (q (q (w 0x129c0fa43b592f2 0x70c12243cf87e2 0x12ec30343d184be 0x8c41bc43d38c12) (w 0xfae069835087cb 0x13b21f2c23507c9 0x11fa205c78f0722 0x12bc22781f10542)) (q (w 0x1dec09587950fba 0x1dec1e3828f001e 0x15ec502843283e3 0x1d8c06683c309ee) (w 0x207417a83f902f2 0xacc15b88bd04f6 0x4ac1e982d1023e 0x1dec0db81b9039e))) (q (q (w 0xed415941cf83e2 0x71c1fc811f08c2 0x22f413d80f108ce 0xf4c16882b7024a) (w 0x73c0a1877b0256 0xbe44bd41cf83e2 0x8401181ae83e3 0x205c23a833b017e)) (q (w 0x6741fb82a710f6 0x934257848f0896 0x3c0db83c71022 0x1d840e7812b01fe) (w 0xf1c16383ae8043 0x123c07980bf067a 0x1f74005800d08f2 0x3c01088d5016e)))))))) (q (q (q (q (q (q (q (w 0x1d8409580ff12aa 0x8609281cf041e 0x1dd40e387a710e9 0xf9c23380f309ee) (w 0x193c3ee800b001a 0x2dc2f8864b0a76 0x83c0928021122e 0x3fc4aa800f0ec2)) (q (w 0xf9a006c1cf0256 0x6dc190802187d6 0x245c11b81070132 0x2c44aa820f06f2) (w 0x8e00781cf001a 0x205a079c183053d 0x14643d38463065e 0x119c22581c70f66))) (q (q (w 0xd241e684ad095e 0x26407983210046 0x245c1088237020e 0x34058820f06f2) (w 0x360e78955001e 0x6bc08683610409 0x24404f815300d2 0x14842a687b3011a)) (q (w 0x3c058859b0b32 0xe8a011c119020e 0x123c011846107f2 0x61448b821108ce) (w 0x2c40e3811d036e 0xe644a0424d801e 0x14843d9809f00d2 0x534058859b0046)))) (q (q (q (w 0x46408389170422 0x73c0db8185001e 0x80c1064023823a 0x27c0608203855a) (w 0xe8c225839100d2 0x73c00780b10956 0xdd448b8211029a 0x103a060c119020e)) (q (w 0x1ecc28e872b0406 0xcbc1b58069013e 0x10ac1fc82cb08ca 0x30424884170746) (w 0x2c40e3824d0046 0x245c1088321043e 0x3401e8119020e 0x8e0e7800f12aa))) (q (q (w 0x13643d989ab0491 0xfe4230859b0a42 0x1cec0d683a308ce 0x8440118179038e) (w 0x87c00780b1122e 0x8e190800d007a 0x2554011849906f1 0x3cc1bc4023839e)) (q (w 0x73c4aa8023041e 0x1fcc24787ec8047 0x204401140c1829a 0x124119843281e7) (w 0xaa4207819f08a2 0x54c048817106e2 0x1cac2bf83170f66 0x166c2cc85210a9a))))) (q (q (q (q (w 0x304079846708c2 0x4ac31a863f07f2 0x73c3218211036e 0x71c1f089310c82) (w 0x18c448b82150c66 0x3c0068023023e 0x255424c87c28183 0x47c06081cf001a)) (q (w 0xb7c01e400d8046 0x30609585448047 0x32079c0531421 0x7c0d741cf8516) (w 0x4e40058007025a 0x73c1e3874f1002 0x1e006827f0506 0x1534499896f05fd))) (q (q (w 0x14b40d58103012e 0xa1412e877306a2 0x2e0e7800d04ea 0x18c19785130411) (w 0x194419e87ef055a 0x62400580cd0f12 0x21c443d82d305ba 0xa0c007806902e2)) (q (w 0x47c1f08275050a 0x3409583cf025a 0x1c11a8169039e 0x334406400b838e) (w 0xbc423183af0b36 0x65441a840b065e 0xf3c11a825d0016 0x71c2338007001a)))) (q (q (q (w 0x12a409e85b48017 0x5dc1ca800d079e 0xc6a003c0070016 0x3c415981f101a6) (w 0x4ac0068285023e 0x1dec003c1cf000e 0x1a43ad81068017 0x7e007855d07ce)) (q (w 0x1ecc2d0821308ed 0xdcc15580910a1a 0x105c20782a9040a 0x126c205849305c2) (w 0x134c296872b0906 0xd042028295065e 0x119c00f802308ca 0x71c295859708c2))) (q (q (w 0x13f410f83a307f2 0xd2412e87730a5e 0x2c1bc83e5050a 0x3413f8283000e) (w 0x10dc16b820480c7 0x6d42ce84c102fa 0x1dbc3d981310426 0x1a41588333013e)) (q (w 0x119c00f802300c6 0x165c2328461052a 0x1cac2bf84fd09a6 0x1dcc296852f0a56) (w 0x120c12e849b001e 0x71c142834907ca 0xa0c10f83a307f2 0x7e006800b000e)))))) (q (q (q (q (q (w 0x6d40bd87d90b35 0x55c260859d0992 0x120c12e849b0262 0xe8c1fc81c702c2) (w 0x9fc1418379043e 0xd2400f80d501ae 0x1c00682850016 0x132415884c080c7)) (q (w 0x1484099817b0aea 0x97403181ff0eda 0xe8c1fc81c702c2 0x27c06a80d7043e) (w 0xd2400f80d30046 0xa0c0038379050a 0x1a8a031c00d04fe 0x3d204bc6ab097e))) (q (q (w 0x1f14064875706ea 0x14642bf84eb0f4e 0x7943d9851d0a3e 0xf94202806303c2) (w 0x52410f83a307f2 0x8c04f8097019a 0xa141a4801f01a6 0xa0c003800b06f2)) (q (w 0xf6a064c00d04fe 0x18c02486b3030a 0x54c1098179035e 0x15340ff87b30486) (w 0x166c2cc852109b2 0x4741d181c704ba 0x8c04f8097007a 0xa141a4801f01a6)))) (q (q (q (w 0x8e0e7800d000e 0x8c23084670191 0x87c1d183f9038e 0xb740a04023800e) (w 0xf2c3f783af0676 0x8c034840b0fca 0x7c06680d3007a 0x2c1f2834906f2)) (q (w 0xa14141800f000e 0x2c2003c00d04fe 0xc2c082400b801e 0x21142048265065e) (w 0x5dc245846712ce 0x4b411a8069072a 0xb4408f863101a6 0x2c13f82830c96))) (q (q (w 0xa1400780070c26 0x3cc33b401f801a 0x204c27d854d0d02 0x18c4069801f0be6) (w 0x1a14096811f0baa 0x1c309800b0256 0x1e0068285001e 0x1a6434a80f30d15)) (q (w 0x47c319812d0bae 0x3413a80070642 0x1a2a005c4fb0a9a 0x4b42eb800b093e) (w 0x4ac08f863303e2 0x3c00386730642 0x2142005c00d04ea 0xfe419780cd0616))))) (q (q (q (q (w 0x119c48883af0d16 0xf3c0bb849705e6 0x2c03483950816 0x47c09686330bae) (w 0x1a5c00782350642 0x1a5413f82830c9e 0x50c0068275000e 0x1e0068275000e)) (q (w 0x47c167400b8216 0xe2006c007057a 0x13a43cf804302fa 0xeac06981bf038a) (w 0x7f412a815502ae 0xc342698135037a 0x127c02984f709f2 0xa240c5834f0416))) (q (q (w 0x7c4164821106ca 0x7dc14d800d0256 0xaf4096828d024a 0x7da00fc0070626) (w 0x82c24f812507d6 0xa3414d800d03e2 0x1c15e812b025a 0x7d44a684968047)) (q (w 0xeac0d289f9072a 0xaf4005800f0046 0x7e00f828f000e 0x1c14d83630019) (w 0x1c09282bc8047 0xeac05e810e8073 0xe541d0877d034a 0x3fc005800f06ea)))) (q (q (q (w 0xe40fb829b057a 0x34003801f0376 0x6d41fc86fc807b 0x1dcc13184cf0b46) (w 0x4c40aa851b0f4e 0x34c01180bd09ee 0x2c24181c7064a 0x7dc24681d70592)) (q (w 0x6dc0dc83130072 0xaf40f8877d003e 0x36003829b001a 0x341d5881d0929) (w 0xd9415e800b0256 0xf400381b7091a 0xeaa006c01f0372 0xa6c04c89f90042))) (q (q (w 0x241c447401f800e 0xa1c0d28835092a 0x47c3be82cf003e 0xa2c095812503ee) (w 0xd94096800b001e 0x1c15e800d0336 0x2c1f9848a803f 0x340cd8365057a)) (q (w 0xc9200fc01f000e 0x340bc81c704ee 0x340d3828e8043 0x841d5401f803e) (w 0x7c400f83650306 0x4940fb811f059e 0x1c15e829b0256 0x84167400d801a))))))) (q (q (q (q (q (q (w 0xa6c092811f03ee 0xe5403483a105ee 0x3c005800d057a 0x69400383ab000e) (w 0x2c00682bd072a 0x1f6a003c00f000e 0xd32005c7310106 0x1c280400d800e)) (q (w 0x8600383a4803f 0x121a011c0070585 0x1c2444039800e 0x18e0038458807b) (w 0x129204bc00708a9 0x1c22b40b1800e 0x32600382c4817b 0xc1a06bc0070945))) (q (q (w 0x1c18740f1800e 0x40e003832881eb 0xcfa047c007011d 0x1c1a24107800e) (w 0x43e003834a8217 0xd6209ac00706a9 0x1c1ae4139800e 0x50e00383688283)) (q (w 0xe9a0b4c007071d 0x1c1f14171800e 0x62600383f482ef 0x104a0c5c007032d) (w 0x1c20d4195800e 0x66e003841e832f 0x2ea0d2c0071185 0x1c12340bb800e)))) (q (q (q (w 0x6d600385728357 0x11ca025c0070095 0x1c00e41bf800e 0x71600383c8803b) (w 0x21820e7c0070701 0x1c19641e5800e 0x7de003822483eb 0x7ca072c00701c9)) (q (w 0x1c0d441f3800e 0x2be00380ae8353 0x10420efc00703bd 0x1c04d41fd800e) (w 0x1e00381088137 0x211c43681d50015 0x2ea084c0ed001e 0xfe44cf4203819a))) (q (q (w 0x1adc35c8205826a 0x82e04785868413 0x248a10ac12b03e1 0xecc07a421f8832) (w 0x1a3c008868a844b 0xdd411242358d32 0x89633f82b90cf6 0x1a2417e83f10cf5)) (q (w 0x8963098375044a 0x5e434182050d01 0x16ec3e08439103a 0x14340f342478fa6) (w 0xa0421183c1077e 0x1a0c342816d03ca 0x1a2433a86490cfa 0x23c2d385b70072))))) (q (q (q (q (w 0x91c34488c70622 0x1a1c112861306ea 0x5b600886768073 0xe41ca867b06ea) (w 0x81c09740398d0a 0x158c33b412f8462 0x19cc00684fd03cb 0x5b434240398072)) (q (w 0xe433d816d86ea 0x5b4060867a8073 0xe842a242078072 0x19cc1928392844b) (w 0x184c00684fd00ba 0x81c01c816d0cf6 0x3340a0839282db 0xf14176832f075a))) (q (q (w 0x342ad867f0fe6 0x81e01c806906ea 0x81c123c2fd0cf5 0x5b4344861306ea) (w 0x184c1ba8246840f 0x5b410382250d12 0xe406042078072 0x184c1ba82fc8183)) (q (w 0x23fc112c16d0d12 0x231c04d85f2848f 0x19ec06082070d0e 0x1a40b68689044a) (w 0x4ac12386310072 0x49401cc2250cf6 0x16341d981a88137 0x172060c13502e2)))) (q (q (q (w 0xcac342416d8212 0x50c01c81230baa 0xe61ba809b0cf6 0x185434581fb0d31) (w 0x27f411a409b8d3a 0x141400641a98d1e 0x30e061876a840f 0xcf2112c5330e61)) (q (w 0x10ec102424786a6 0x11c03b80fc849b 0x1eec3c981130082 0x5340a787d1022a) (w 0x10607182a50546 0x1ad41d987710dcd 0x11e3a7808f0abe 0x23c2af87710d69))) (q (q (w 0x84410d816e80ef 0x484300817f0206 0x14402081bd0f86 0xecc1de862104e6) (w 0x19c4007867f00ee 0x53c0a68149008e 0x73c4d740418dce 0x251c0e982610846)) (q (w 0x1a9432e83fd0dd6 0x1e6c013816b0b6e 0x1a4c04785870d6a 0x11c338843b0082) (w 0x1b9c0a7814d0292 0x101c1ba8278804f 0x343a186b5004e 0x3c2013c6e30dce)))))) (q (q (q (q (q (w 0x47c09587c303e2 0x19fc0a68149029e 0x10601386d3001e 0x10408f812d007d) (w 0x1b4c0a68149029e 0x2fa013c6b5004e 0xfe00780030242 0x662020c02711a5)) (q (w 0x9c2a44047804e 0x4341198248804f 0xcec32d4077819a 0x1dc3b481110fca) (w 0x54c048809f00d2 0x134c0e381f90206 0x19ec08384d90216 0x3c34781190bfa))) (q (q (w 0x1dc0d883e880ef 0x1ac408e85dd0dae 0x3b4123873081fb 0x3f400781090186) (w 0x1352061c6dd0db2 0x2c0bc86d500b6 0x8ac07e810900d2 0x177400786d70db2)) (q (w 0x12436e86b1023a 0x17c030865b021a 0x134032400b8186 0x59c09f80430996) (w 0x18c0468095087e 0x161c0eb80290f66 0x7c4bf84e309a6 0x6dc006810b011e)))) (q (q (q (w 0x1b640c281b10372 0x2c0b6868f00ee 0x18742fe85dd0d62 0x196408b8119023a) (w 0x19ec36b86d10d46 0x83c4bf400b801e 0x165410889170372 0x7e005800f0cf6)) (q (w 0x4fc36a82af0995 0x90c01980d502f6 0x7c147825d0336 0x17f42ee82170426) (w 0x196408c811d0342 0x187407f86d10d46 0x153c0058211022e 0x1b6408384d9001a))) (q (q (w 0x3c33d81c70dae 0x7e358816d0d1e 0x614292889b070d 0x1b5c34782670db2) (w 0x6140d883ee8053 0x25fc137828f0db2 0x7c36e82111132 0xa436b800b023a)) (q (w 0x165400f86dd0422 0x19ec08e81170c3a 0x1cc2014c00b001e 0x81c19780ed01d2) (w 0x27c36a86b1055a 0x2554143810900d2 0x51408b800b0b2a 0x19ec0148147003e))))) (q (q (q (q (w 0x2e08c85fd001e 0x19a00fc09901e1 0xa635885dd00a6 0x49c30e80d301c9) (w 0x264a021c00f0246 0x10c2ee81970b4a 0x19ec347800d09fa 0x7c2fe4043801e)) (q (w 0x1774029800f0cf6 0x7e358800b0c72 0x1504057846b0db5 0xb5415583750736) (w 0x256c014819f04b2 0x8427e854f014a 0x48430e800d032e 0x17740c28053003e))) (q (q (w 0x19ec36886a30cb2 0x1b5c36c800b0c72 0x7e00786d50d62 0x1b7423281bd0ec5) (w 0x16c3988239065e 0x18e4358804303aa 0x23c2db810b0b2e 0x3c005810f0af6)) (q (w 0xa606686d70db2 0x3c005863901ca 0x50200fc01f024e 0x7c03480a90052) (w 0x3c33d800b0c72 0x7e3db891a8017 0x6ec091828f025e 0x7a014c62f001e)))) (q (q (q (w 0x18bc007828f0462 0x1f0c1078646803f 0x7c0d881b707d2 0x18bc4aa86430c82) (w 0x7e31a80290ba2 0x1ca4107856f0c8d 0x255414787c30376 0x48444c860d0c5e)) (q (w 0x18e4319801f046e 0x191c1f78640803f 0x1ca42e881e90c86 0x18cc0d881bb0c86) (w 0x114c06540298c72 0x15342bf840f05fe 0xa4408581350ae2 0x1aac35382970526))) (q (q (w 0xdb423240438d3e 0x55c402404d881e 0x216442d405b814a 0x1860ed86c680bf) (w 0xf6c0f6811b0309 0x3c34240638d76 0x86411686fe80cb 0x13042648155011a)) (q (w 0x1574052802f0d96 0xf0c303814107ba 0x13f4269826304be 0x3408581770176) (w 0x1b94333806d038e 0x190c0408079019a 0x189c077869901ce 0x3c34286f301c2))))))))) (q (q (q (q (q (q (q (q (w 0xc140a140678086 0x55c2654077837e 0x2a442481ff1322 0x2439840798086) (w 0x20e03380830103 0xba2040c0670101 0xec34280a9041a 0xcec365832f0c86)) (q (w 0x256006855b0102 0x1bcc1068063040d 0xcec365832f0076 0xd4c024800d0a9e) (w 0x25408e80950102 0x49433281408077 0xec00786850152 0x5c2031c6cb0c86))) (q (q (w 0x56418a82ad06be 0x132c266850b0ada 0x3c406d805700ee 0x10c006854f0282) (w 0x40c26981ff02ca 0x1b94333806d0216 0x71c03186d90d76 0x1b2c054803b0d32)) (q (w 0x179202bc0650c86 0xf9c24f86270246 0x13f432186070132 0x1792031c685001a) (w 0x19944288065824e 0x3c03180850116 0x1aec033800d09fa 0x20c321803b0d32)))) (q (q (q (w 0x46402bc0570676 0x1b608b805680c7 0x1c0419d89050081 0x6140fe856f02ba) (w 0x86c37f80b30db2 0x13f435d80670422 0x18c303803b001a 0x1de2f2800f0d0a)) (q (w 0x1b640c2833b03bd 0x14c405986cb0092 0x19c03b87b303da 0x3427e86990d76) (w 0x18c01d810b09a6 0x189c02b800f0d0a 0xee02b811d00da 0x202bc043098d))) (q (q (w 0x10c26540018086 0x19e02184cc80c7 0x1432036c0430531 0x10c3af40778086) (w 0x20e02185408103 0x1302042c0430a05 0x10c262408b8086 0x27e02182da812b)) (q (w 0x2322057c0431189 0x10c3ce40b38086 0x32e021895a8187 0x27206ac0431335) (w 0x10c1db409d8086 0x37602180dc81c3 0x6aa072c0430315 0x10c26840e78086))))) (q (q (q (q (w 0x40e021856c81fb 0x7da086c0431239 0x10c04941118086 0x26004803e8087) (w 0x502013c275004d 0x64c061403f8152 0x248c39581348127 0x45616b88aa8227)) (q (w 0x3208dc08b0991 0x2aa097c2ad0602 0x5443134095812a 0x9a41ea40ab8c56) (w 0x6c40f986f8827f 0xef406b825d051e 0x161c20b84670dfa 0x11a0a2c08f0b6e))) (q (q (w 0x9d4478888902ea 0x4843128145116e 0x221411b875b001e 0x2431240478736) (w 0x24405683250a7e 0x714197836f004a 0x13f40238697038e 0x8dc3ad8467001a)) (q (w 0x190400786830736 0x14440c040098232 0x66c017826300c6 0x34c05280a10176) (w 0x1892012c3d907ba 0x86401e40478242 0xe0c072802b015e 0x15bc2c483bd0712)))) (q (q (q (w 0x1b84331846905fa 0x4fc04785b70b4e 0x1a0c37e8047077a 0x22c2015c6fb001e) (w 0x3c3e48889033a 0x1c37c403d84ea 0xa3c09381b10bc6 0x1a5c13a803d045e)) (q (w 0x198c0908625004a 0x464320800f0d06 0xac04781070e6a 0x49c2f140078012) (w 0x1c01f86c88013 0x3c34181190c82 0x940698046804b 0xae34b81190c82))) (q (q (w 0x2201ec1e101ad 0x134c278403f8646 0x1140ab80fb131a 0x88c26786f10bc6) (w 0x9bc4b88161024e 0x142412b808904ba 0x1b8433181bd0382 0x139c062800f0d06)) (q (w 0x11609086250a2a 0x145c454801503fd 0xf2056c0a909ea 0x7fc0b2822303ce) (w 0x2201ec0a91092 0x1dc01e4009809e 0x32427c803f09a6 0x16dc004855f1152)))))) (q (q (q (q (q (w 0x33c0658045015a 0xdf41bd81210c4a 0x1a0c370866306ee 0x46432080c5001e) (w 0xac02e86fd0d92 0x145401280cd000e 0xccc00b8066808b 0x22a42d482d9005a)) (q (w 0x15a42af87350aae 0x1bea011c0a90046 0x8c1be8045046e 0x190400786830cc6) (w 0x9400386c90232 0x1b241be80f48047 0xbbc058402d800e 0x95c044825d01f6))) (q (q (w 0x148c01e81bd0382 0x24045806309ca 0x13cc29087591152 0x3242b485610e6a) (w 0x3d41bb8103007e 0x48431280d1019e 0x1b843318023005a 0x1904062800f0d06)) (q (w 0x17437e86c90232 0x9406680070056 0x241de80468013 0x1c015805d0dfa) (w 0x7fc2068704800f 0xebc048846505a6 0x7ac0758769065e 0xaa41dd809e8013)))) (q (q (q (w 0x2e406f83710c4a 0xdba011c6e10fca 0x8c29f833b016a 0x42434b81c70012) (w 0x43c3d3800d0a9e 0x5c41d981070a42 0x6c0354009863a 0xaa41b880bf0006)) (q (w 0xeb4169833b0e0a 0x178c06681bb075e 0x1ce40d981410092 0xecc00486410132) (w 0x340b884fd0a9e 0x1bc437c86b9063a 0xe141ba800f0d06 0x18141f089150716))) (q (q (w 0x4437c4003800e 0x5a2001c6b90006 0x12a003c015002e 0x4ba004c033006a) (w 0x80402a8105006a 0x15341af83190396 0x50c05387350ab2 0x41c085813501ea)) (q (w 0x142a00bc2ad036a 0x178200dc15900c6 0x50a011c6810cf2 0x56c3424025864e) (w 0x19dc33986130d06 0xc541dc80c88057 0x1004201879a805b 0x20c1c181108067))))) (q (q (q (q (w 0x10ca01ec02d07ae 0x25a01fc17b0886 0xca022c2e3087a 0x94434540478416) (w 0x5e0818016809f 0x20bc10e832f0f9d 0x16d444b84a880bb 0x11842328467065e)) (q (w 0x198c1f6866e80d7 0x6a044c133026e 0x175a00dc1650262 0x6c0ff4097824e) (w 0x6e0e387b301b2 0x1b5a04fc4670389 0xf3444340038006 0x29c4c483ae814f))) (q (q (w 0x152c3f140a7879a 0x90411f82d308ca 0x1a04204824d1036 0x16dc3428003019a) (w 0x15ec0858597011e 0x2b60078689021e 0x2c13281230055 0x1a240568105001e)) (q (w 0xae007800d09fa 0x12b41978241013d 0xf3414281cd014e 0x3340698613013f) (w 0x29e007810f0af6 0x19c1d9810301e9 0xb9c12e8031095e 0x8140ca81890872)))) (q (q (q (w 0x78c41e8476815b 0x1194230833106b6 0xf7c08640af848a 0x1140b180170206) (w 0x70c264841d0226 0x22c033859d015e 0x28c056817d02f6 0x165c2b8808f0b0e)) (q (w 0x15ec08384d90216 0x414009849b021e 0x5e0a0800d09fa 0x2541d9804301e9) (w 0x1c412e8031095e 0x65421b843905ce 0x192433e82050272 0x4c087857b001e))) (q (q (w 0x50400684fd020a 0x78c20e811a8063 0x1194230804d00e6 0x42c2cb8571048a) (w 0x10e048810709b2 0x8f4073841d10d1 0x5ec02180710386 0x5c114803102fa)) (q (w 0x19f434084090072 0x42c2b8800f0c92 0x13f408280130122 0xac0538141001a) (w 0x3c342800b0006 0xae0908602802f 0xcd2018c0ff0f12 0x10e23284610682))))))) (q (q (q (q (q (q (w 0x2cc2aa803107f2 0x165c05480a50132 0x2240e380d90216 0x10fc0bd82048063) (w 0x6c1fc84611322 0x1ecc0ff801500c6 0x134c044803101e2 0x36406d810b0b2e)) (q (w 0x16c0004015838e 0x119c1a083350aa6 0xfc232846100f2 0x199c380893707f2) (w 0x134c0e380150de6 0x15ec08585970ae2 0xc06c80db021e 0xe7c39e4015802e))) (q (q (w 0xac242401b8dea 0x154c02183f90dee 0x2ec099817d0002 0x42c2cb819b038e) (w 0x1dc413880588057 0x15c03384df01aa 0x29404c802a8063 0x542ae81410142)) (q (w 0x5c00684fd0006 0x3fc04f8788802b 0xae066810f0af6 0xbac22980790739) (w 0x10c40b8877102f6 0xaec16983b3086e 0x1041d883ad0c1e 0xcbc2028341039a)))) (q (q (q (w 0x71c1fc846508c2 0x15c4269808f0abe 0x43c2bd810b0b2e 0x33406980d901b6) (w 0xfc04f8664807f 0x43c2bd80ff0056 0x255400d402b819a 0x58c05e401b8dea)) (q (w 0x132410c8425011a 0x6c090862307a2 0xfe421686f30c06 0x42a9804307fe) (w 0x63c099817d0116 0x66c0e380bb04ba 0x165c269808f0b0e 0x8a408384d90216))) (q (q (w 0x24405080a50132 0x54015855d0282 0xc00b800d09fa 0xe2401240018016) (w 0xbec15f80e0802b 0x13c11a877101ba 0x157c34786910d16 0x1a64006854f011e)) (q (w 0x28405280670202 0x1a5c1fd80090ce6 0x72404940178c9a 0xb4c232804b0862) (w 0xecc1d683af065e 0x1a3c339868b0ee2 0x42c2cb808f0abe 0xfec34c810f0af6))))) (q (q (q (q (w 0x1a5c00780f1000e 0x2400b80010d2a 0x4007869707f6 0x8404b4017819a) (w 0x50404c85f50d16 0x40078673002e 0x41401a87508003 0x854000401780aa)) (q (w 0x8609280008037 0x1944029812d1389 0x407f814101e2 0x79433940218042) (w 0x3427e80210036 0x8d2000c00f0002 0x10fc267401b9392 0xd0c3cd808308da))) (q (q (w 0x5445282e508c2 0x1e1400887710832 0x18fc3218645038e 0x18ec31686330c6a) (w 0x23c2c3800d0e86 0x15ec08585970ae2 0x1c1004021821e 0x137411480c706f6)) (q (w 0x11842328467065e 0x1e141ba811505ca 0x190c0e380110ee2 0x18b431986350c7e) (w 0x343a1854f0c76 0x43c2bd810b0b2e 0x105c1c381dc800f 0x120c26e8491065e)))) (q (q (q (w 0x942338074804b 0x20403685510b3e 0xd0c172805d0576 0x8d4027877106ea) (w 0x1d0c348869907f6 0x15ec0858597001a 0x82015c357021e 0x1c9c0a14007800e)) (q (w 0x1c31c402180c2 0x23da003c0030002 0x1c3a01ac0ab03f6 0x6c0e3806b07f2) (w 0x42c2cb80030232 0x6140b883b30286 0x1ada00dc007023a 0x1a2c0e3806b07f2))) (q (q (w 0xecc08585970006 0x1c08e818502e2 0xae01581a8807f 0xb4c2178203075d) (w 0xe2c0428543056a 0x76c31186030776 0x342a7806b07f2 0xd0c1d9810b0b2e)) (q (w 0x5c40158041838e 0x23c2c380330286 0x61400181170232 0xfc00d8007023a) (w 0x1a6437280408037 0x45c08c803f0036 0x6140b881430006 0x200a00dc007023a)))))) (q (q (q (q (q (w 0xfe420b805d053a 0xae3158623070e 0x11842cf84670049 0x1bdc1c583f900da) (w 0xac2b783bb0c16 0xdd41a1810b0b2e 0x50c4ea8035003a 0x71c023817113a6)) (q (w 0x6c04d89d313aa 0x61408b811902e2 0x2c0018007023a 0xcbc497804a800f) (w 0x6e085859708ca 0xf1c3c281c700d5 0x431f80010c66 0x1c08f810b0b2e))) (q (q (w 0x106449981d8803b 0x18fc32286410c6a 0x9f423240258c86 0x1e140e3819b1036) (w 0x43c2bd810b0b2e 0x99c0d283b30c82 0x191c11081250c1a 0x431986430c7e)) (q (w 0x7408f808f0b6e 0x117403a401d800e 0x154420481dd00d6 0xeec03b80810b42) (w 0xe2c1bf838d0766 0x7f40b88597070a 0x45c309867d0216 0x19dc18f81190be6)))) (q (q (q (w 0x4318811d0baa 0x126c00780070cf6 0xac2b786888057 0x19dc18f81170c26) (w 0x4318811d0baa 0x1e00780070cf6 0x3c000801d0725 0x15e43794001800e)) (q (w 0x7622189b0800f 0xae320849f0bc5 0x1aea019c23b0001 0xa40c280c102e6) (w 0x1d8c47880cd0376 0x2c0c1802712ca 0x9e000803304ea 0x229c03f88d70fb9))) (q (q (w 0x413a8027044e 0xc2407e80e0804f 0x1cd401340298ee2 0xb4c4af4027820e) (w 0x10ec1b384350766 0x6c1fc86f50dee 0x38c02881bd126e 0x42c2cb81350afe)) (q (w 0x93438140358002 0x19bc014403f8dea 0x20f420186890c8e 0x814126815f0096) (w 0x1cd4047855f07f2 0x4d42bf872b020e 0x7ec35b4015802a 0x5600a80298dee))))) (q (q (q (q (w 0x15bc025830301f9 0x190c3808007007a 0x1a1433386e50d76 0x1cd4047855f002a) (w 0xfc37f4015820e 0x2c01a80ab002a 0x201ac1790006 0x24061403d919a)) (q (w 0x12408280f100de 0x640d8818d035e 0x20f403d81f302a6 0x161c1fc8419043e) (w 0x1cac0838735011e 0x540148033026a 0x16241c1801c8013 0xf5c12988a50382))) (q (q (w 0x1c49b894f005a 0x1a1435d86f30e02 0x23c2db855f0012 0x42c2cb81350e56) (w 0x1bfc4e887708013 0xf405580090d7a 0x23c2af80030016 0x6a004c027006a)) (q (w 0x48c0de802107f2 0x4071812100a2 0x9d44aa80b6802b 0x220200cc001041e) (w 0xcec17a814303de 0x543988955030a 0x38c13980510246 0x60c0bc800b0006)))) (q (q (q (w 0x182a00ac001030e 0xf0c00dc1a3024e 0xb4c1d780cd020a 0x1dc41fc83b30096) (w 0x157c34486bf0dee 0x5e40838735011e 0x1adc0fd8622803b 0x5e400e8021849a)) (q (w 0x49c39c8606803b 0x12c2b781850606 0x1aec38080070c4e 0x6400a801d0d0a) (w 0x41c39a81790306 0x2400f800b0006 0x2003c0330002 0x2742ce401584da))) (q (q (w 0x334197814103ba 0x12c16983af0752 0x5c1fc83b30686 0x1afc37b80110ee2) (w 0x23c2af86890cde 0x4d42a681070e6a 0x46010810b0b2e 0x232c12d81d50449)) (q (w 0x26400d40178002 0xc200dc6890d7e 0x184c30f801d8142 0x1acc00e40218026) (w 0x4c01081fb0cee 0xc9c2b78622803b 0xbc21d801d0b22 0x161c2af80110266)))))))) (q (q (q (q (q (w 0x1943034011811e 0x1a1435d809910a2 0x4140a0801b0022 0xf400a8017019a) (w 0x7c001800b000e 0x2424181070e6a 0x93432340038066 0x260778000800f)) (q (w 0x2005c0e30001 0x60c000401181da 0x7612780008037 0x30a00fc1d50001) (w 0x7bc00040218066 0xa60198506804f 0x2016c8a70001 0x92c00040319112))) (q (q (w 0xd643680008067 0x201ec7bf0001 0x3a4000403f8212 0x1cc20484648003) (w 0xa020c0a100e2 0x231c22f4003801e 0x1bd2021c4090d12 0x934344404589ae)) (q (w 0x276c10440478d02 0xcf40d683528093 0x40088731002e 0x60078003007e) (w 0xe00f87a9002d 0xf1c26d883b10b5 0x9ac16085e28023 0x4b4454802301e6)))) (q (q (q (w 0x342a784fd004a 0xec02481350e56 0x4ec1ba80110086 0xcbc19c855b0b2e) (w 0xf4398800d0216 0xc034801f02f2 0xeba001c0170002 0x17a2008c3c700be)) (q (w 0xac2f385e50502 0x4ac0f8849f025a 0x9c147402384ba 0x12401281a70046) (w 0x13f42cb80110086 0x34085832f066e 0xd40bc8731067a 0x400f8003000a))) (q (q (w 0x18fc00386408007 0x1a0c0238684800b 0x160028642800f 0x117c03e81f50089) (w 0xcbc1ba8039072e 0xcc09e88971076 0xf1c3ee84af08ce 0x1782008c10b0b2e)) (q (w 0x68c2f285e3049a 0x21440f88129003f 0x3427e81050282 0x440038049000a) (w 0x5e406680010023 0x76001801d0036 0x41e381d10059 0x26001801d0012))))) (q (q (q (q (w 0x1a0c34482810d09 0x97410a80238d0e 0x3dc1e18346804f 0x63c0c8802301f2) (w 0xbc045802109ca 0x52c0eb80110266 0x10400980270062 0x33400081050282)) (q (w 0x3427e808f09de 0x2ac00e810b0b2e 0x94001800b0012 0x127c00f40038012) (w 0x124096821501e2 0x13f400c8005000e 0x40bc801b001a 0x2600b80078006))) (q (q (w 0x50408281f104c9 0x21a006c00d09fa 0x704109826908e2 0x5ac0c680370052) (w 0x1e1416683ef1036 0x190c2f689330c1a 0x190431a80050c8e 0x3431d863f0c62)) (q (w 0x161c2bf812d0256 0x54083808f026a 0x1c06680030002 0x2001c0090016) (w 0x78003023e 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h31 h55 h57 h59 h61 h80 h87 h95 h96 h97 h109 h111 h119 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u87 Z2841 87) 119) 127)
  have u117 := (R u127 (R u119 (R u87 Z2847 87) 119) 127)
  have u115 := (R u127 (R u119 (R u87 Z2850 87) 119) 127)
  have u103 := (R u127 (R u119 (R u87 Z2852 87) 119) 127)
  have good : Claims4 f s2437832 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1369,(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨(R u65 Z450 65),(R u96 Z1540 96),(R Z3016 u121 121),(R Z4044 u115 115)⟩,⟨Z735,Z1960,Z3488,(R Z4164 u120 120)⟩,⟨(R Z1046 u23 23),Z2233,Z3808,(R Z1046 u23 23)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1415 u32 32),Z2656,Z3954⟩,⟨Z524,(R u98 Z1739 98),(R Z3199 u61 61),Z4081⟩,⟨(R u96 (R u80 Z815 80) 96),Z2021,Z3579,(R u96 (R u80 Z815 80) 96)⟩,⟨(R u82 Z1115 82),Z2268,Z3848,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1464,Z2761,(R Z3976 u117 117)⟩,⟨Z560,(R u34 Z1802 34),Z3317,Z4115⟩,⟨(R u82 Z901 82),(R u34 Z2125 34),Z3641,(R u82 Z901 82)⟩,⟨(R u57 Z1239 57),Z2349,Z3881,(R u57 Z1239 57)⟩⟩,⟨⟨(R u87 Z343 87),Z1507,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4006 u115 115)⟩,⟨(R u109 Z651 109),Z1905,Z3395,(R Z4143 u117 117)⟩,⟨Z970,(R Z2195 u59 59),Z3759,Z970⟩,⟨(R u18 Z1303 18),Z2435,(R Z3912 u115 115),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3938⟩,⟨(R Z483 u2 2),(R u96 (R u80 Z1644 80) 96),(R Z3093 u59 59),Z4049⟩,⟨(R Z750 u31 31),Z1971,Z3496,(R Z750 u31 31)⟩,⟨(R Z1074 u117 117),Z2240,Z3827,(R Z1074 u117 117)⟩⟩,⟨⟨Z146,(R u96 Z1425 96),Z2693,Z3959⟩,⟨Z531,Z1746,(R (R Z3224 u125 125) u128 128),(R Z4093 u117 117)⟩,⟨(R u80 Z821 80),Z2030,Z3591,(R u80 Z821 80)⟩,⟨(R u119 (R u87 Z1162 87) 119),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3859,(R u119 (R u87 Z1162 87) 119)⟩⟩,⟨⟨Z300,(R (R Z1473 u31 31) u61 61),Z2776,Z3983⟩,⟨(R Z588 u16 16),(R u98 Z1827 98),Z3323,(R Z4119 u117 117)⟩,⟨(R u82 Z909 82),(R u98 Z2145 98),Z3665,(R u82 Z909 82)⟩,⟨(R u57 Z1251 57),(R u109 Z2361 109),Z3885,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z379 u16 16),Z1519,(R u57 Z2966 57),(R Z4010 u120 120)⟩,⟨Z658,(R u34 Z1916 34),Z3424,Z4149⟩,⟨(R u18 Z981 18),Z2211,Z3764,(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),(R Z2458 u16 16),Z3917,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z88,Z1394,(R (R Z2616 u55 55) u59 59),Z3942⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),(R (R Z3118 u123 123) u128 128),Z4057⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1984 u55 55),Z3524,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1082 18),Z2252,Z3831,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1433 96),(R (R Z2721 u55 55) u61 61),Z3964⟩,⟨Z546,Z1766,(R u63 Z3235 63),(R Z4105 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u57 Z2067 57),Z3596,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3864,Z1182⟩⟩,⟨⟨Z307,Z1490,Z2870,(R Z3993 u103 103)⟩,⟨Z620,(R u98 Z1839 98),Z3331,Z4133⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2157 98),Z3697,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1285 u121 121),Z2369,Z3897,(R Z1285 u121 121)⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1528 96),(R u57 Z2972 57),Z4016⟩,⟨(R u109 Z664 109),(R u98 Z1932 98),Z3454,(R (R Z4153 u115 115) u117 117)⟩,⟨(R u82 Z1000 82),(R (R Z2221 u111 111) u123 123),Z3787,(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R u80 Z2474 80),Z3921,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1403,Z2652,(R Z3949 u103 103)⟩,⟨Z518,(R u34 (R Z1729 u2 2) 34),(R Z3123 u128 128),(R Z4061 u120 120)⟩,⟨(R u96 (R u80 Z809 80) 96),Z2016,Z3574,(R u96 (R u80 Z809 80) 96)⟩,⟨(R u82 Z1103 82),Z2257,Z3839,(R u82 Z1103 82)⟩⟩,⟨⟨Z218,Z1444,Z2753,Z3972⟩,⟨Z556,(R (R (R Z1795 u97 97) u103 103) u115 115),(R u63 Z3267 63),(R (R Z4109 u103 103) u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z2097 109),Z3632,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z2343,Z3874,(R u96 (R u87 Z1213 87) 96)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z1497 u95 95) u125 125),(R Z2883 u55 55),Z3999⟩,⟨Z630,(R Z1874 u45 45),Z3339,(R Z4137 u120 120)⟩,⟨(R Z940 u23 23),Z2179,Z3719,(R Z940 u23 23)⟩,⟨(R u18 Z1290 18),(R u63 Z2392 63),(R Z3906 u103 103),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z443 65),Z1535,Z3003,Z4039⟩,⟨(R Z695 u16 16),(R u98 Z1942 98),Z3463,(R (R Z4158 u117 117) u120 120)⟩,⟨Z1023,Z2227,Z3801,Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),(R u57 Z2499 57),(R Z3928 u103 103),(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1370,(R u34 (R u18 Z2560 18) 34),(R Z3934 u115 115)⟩,⟨(R u65 Z452 65),(R u96 Z1541 96),Z3071,(R Z4045 u117 117)⟩,⟨(R (R Z747 u16 16) u31 31),Z1962,Z3489,Z4167⟩,⟨(R u87 Z1051 87),Z2235,Z3816,(R u87 Z1051 87)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1420 u32 32),Z2664,(R Z3955 u115 115)⟩,⟨Z525,(R u98 Z1740 98),(R Z3200 u61 61),Z4085⟩,⟨(R u96 (R u80 Z817 80) 96),Z2026,Z3581,(R u96 (R u80 Z817 80) 96)⟩,⟨(R u82 Z1120 82),Z2273,Z3849,(R u82 Z1120 82)⟩⟩,⟨⟨Z249,(R (R Z1469 u31 31) u61 61),Z2762,(R Z3977 u120 120)⟩,⟨Z562,(R u34 Z1810 34),Z3318,Z4116⟩,⟨(R u82 Z902 82),(R u34 Z2128 34),Z3644,(R u82 Z902 82)⟩,⟨(R u57 Z1242 57),(R u109 Z2356 109),Z3882,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z348 u103 103),Z1508,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4007 u117 117)⟩,⟨(R u109 Z654 109),(R u34 Z1906 34),Z3397,(R Z4144 u117 117)⟩,⟨(R u18 Z971 18),(R Z2196 u59 59),Z3760,(R u18 Z971 18)⟩,⟨(R u18 Z1306 18),Z2436,(R Z3913 u117 117),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3939⟩,⟨Z486,(R u96 (R u80 Z1646 80) 96),(R Z3094 u59 59),(R Z4053 u103 103)⟩,⟨(R u80 Z751 80),(R Z1979 u55 55),Z3505,(R u80 Z751 80)⟩,⟨Z1076,Z2241,Z3828,Z1076⟩⟩,⟨⟨Z194,(R u96 Z1426 96),(R (R Z2696 u115 115) u120 120),Z3960⟩,⟨Z536,Z1752,(R (R Z3225 u125 125) u128 128),(R Z4095 u120 120)⟩,⟨(R u96 (R u80 Z822 80) 96),Z2031,Z3593,(R u96 (R u80 Z822 80) 96)⟩,⟨(R u119 (R u87 Z1168 87) 119),(R (R u109 Z2324 109) u111 111),Z3860,(R u119 (R u87 Z1168 87) 119)⟩⟩,⟨⟨Z302,Z1478,Z2799,Z3984⟩,⟨(R u80 Z598 80),(R u98 Z1828 98),Z3325,(R Z4120 u120 120)⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z3680,(R u82 Z910 82)⟩,⟨Z1262,(R u109 Z2363 109),Z3886,Z1262⟩⟩,⟨⟨Z402,Z1520,(R u57 Z2968 57),Z4013⟩,⟨(R u109 Z659 109),(R u34 Z1917 34),Z3437,Z4150⟩,⟨(R u18 Z983 18),(R (R Z2217 u111 111) u123 123),Z3773,(R u18 Z983 18)⟩,⟨(R u82 Z1319 82),(R Z2459 u16 16),Z3918,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1397,(R (R Z2619 u55 55) u59 59),Z3944⟩,⟨Z513,(R u34 (R u1 Z1666 1) 34),(R (R Z3119 u123 123) u128 128),Z4058⟩,⟨(R u80 Z804 80),Z2011,Z3525,(R u80 Z804 80)⟩,⟨(R u18 Z1083 18),Z2254,Z3833,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1437 96),(R (R Z2722 u55 55) u61 61),Z3965⟩,⟨Z548,Z1768,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4106 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u57 Z2080 57),Z3604,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1198,Z2329,Z3866,Z1198⟩⟩,⟨⟨Z309,(R Z1494 u95 95),Z2871,(R Z3994 u103 103)⟩,⟨Z621,Z1852,Z3333,Z4134⟩,⟨Z917,(R u98 Z2158 98),Z3703,Z917⟩,⟨(R Z1286 u121 121),Z2381,Z3899,(R Z1286 u121 121)⟩⟩,⟨⟨(R u1 Z421 1),(R u96 Z1529 96),Z2977,Z4034⟩,⟨Z665,(R u98 Z1936 98),Z3458,(R (R Z4154 u115 115) u120 120)⟩,⟨(R u82 Z1007 82),(R (R Z2222 u111 111) u123 123),Z3789,(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R u80 Z2476 80),Z3923,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1404,Z2653,Z3950⟩,⟨Z519,(R u98 Z1735 98),Z3177,Z4063⟩,⟨(R u80 Z810 80),Z2018,Z3575,(R u80 Z810 80)⟩,⟨(R u82 Z1107 82),Z2259,Z3841,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1447,Z2755,Z3973⟩,⟨Z557,Z1799,(R u63 Z3269 63),(R (R Z4110 u103 103) u120 120)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z2103 109),Z3633,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z2344,Z3875,(R u96 (R u87 Z1216 87) 96)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1499 u95 95) u125 125),(R Z2884 u55 55),Z4000⟩,⟨Z632,(R Z1877 u45 45),Z3341,Z4139⟩,⟨(R u87 Z948 87),Z2185,Z3722,(R u87 Z948 87)⟩,⟨(R u18 Z1293 18),(R u63 Z2399 63),Z3907,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z446 65),Z1536,Z3004,Z4041⟩,⟨(R Z697 u16 16),(R u98 Z1943 98),Z3464,(R Z4160 u117 117)⟩,⟨Z1032,Z2228,Z3803,Z1032⟩,⟨(R (R Z1364 u31 31) u59 59),Z2511,Z3929,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1381,(R u34 (R u18 Z2561 18) 34),(R Z3935 u117 117)⟩,⟨Z455,(R u96 Z1542 96),Z3085,(R Z4046 u120 120)⟩,⟨(R (R Z748 u16 16) u31 31),Z1965,Z3491,(R (R Z748 u16 16) u31 31)⟩,⟨Z1057,Z2236,Z3823,Z1057⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1421 96),Z2665,(R Z3956 u117 117)⟩,⟨Z529,(R u98 Z1742 98),(R Z3201 u61 61),Z4088⟩,⟨(R u96 (R u80 Z819 80) 96),Z2027,Z3582,(R u96 (R u80 Z819 80) 96)⟩,⟨(R u87 Z1156 87),Z2275,Z3854,(R u87 Z1156 87)⟩⟩,⟨⟨Z261,(R (R Z1470 u31 31) u61 61),Z2767,Z3979⟩,⟨Z565,(R u34 Z1813 34),Z3319,Z4117⟩,⟨(R u82 Z906 82),(R u34 Z2134 34),Z3651,(R u82 Z906 82)⟩,⟨Z1247,(R u109 Z2357 109),Z3883,Z1247⟩⟩,⟨⟨(R Z377 u16 16),Z1509,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4008 u117 117)⟩,⟨Z656,(R u34 Z1910 34),Z3412,(R Z4145 u120 120)⟩,⟨(R u18 Z972 18),Z2200,Z3762,(R u18 Z972 18)⟩,⟨(R u18 Z1308 18),Z2446,(R Z3914 u120 120),(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1392 u95 95) u123 123),Z2610,Z3940⟩,⟨(R Z507 u66 66),(R u96 (R u80 Z1649 80) 96),(R Z3096 u59 59),Z4054⟩,⟨(R u80 Z752 80),(R Z1982 u55 55),Z3517,(R u80 Z752 80)⟩,⟨(R u18 Z1077 18),Z2242,Z3829,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1427 96),Z2707,Z3961⟩,⟨Z542,Z1763,(R (R Z3226 u125 125) u128 128),Z4099⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R Z2060 u103 103) u120 120),Z3594,(R u96 (R u80 Z823 80) 96)⟩,⟨(R u119 (R u87 Z1171 87) 119),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3861,(R u119 (R u87 Z1171 87) 119)⟩⟩,⟨⟨Z304,Z1479,(R (R Z2800 u117 117) u120 120),Z3985⟩,⟨Z618,(R u98 Z1836 98),Z3327,Z4122⟩,⟨(R u82 Z912 82),(R u98 Z2151 98),Z3684,(R u82 Z912 82)⟩,⟨Z1264,(R u109 Z2365 109),Z3895,Z1264⟩⟩,⟨⟨Z406,(R Z1521 u32 32),(R u57 Z2969 57),Z4014⟩,⟨(R u109 Z660 109),(R u34 Z1922 34),Z3445,Z4151⟩,⟨(R u18 Z985 18),(R Z2218 u111 111),Z3784,(R u18 Z985 18)⟩,⟨(R u82 Z1323 82),(R Z2460 u16 16),Z3919,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1398,(R (R Z2620 u55 55) u59 59),Z3945⟩,⟨Z515,(R u34 (R u1 Z1668 1) 34),(R (R Z3120 u123 123) u128 128),(R Z4059 u115 115)⟩,⟨(R u80 Z805 80),Z2013,Z3570,(R u80 Z805 80)⟩,⟨(R u18 Z1087 18),Z2255,Z3835,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1438 96),(R (R Z2724 u55 55) u61 61),(R Z3969 u103 103)⟩,⟨Z551,Z1770,(R u63 Z3265 63),(R Z4107 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2086 u45 45),Z3613,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1201,Z2341,Z3868,Z1201⟩⟩,⟨⟨Z315,(R (R Z1495 u95 95) u125 125),(R Z2880 u55 55),Z3995⟩,⟨Z624,Z1855,Z3335,(R Z4135 u115 115)⟩,⟨Z926,(R u98 Z2160 98),Z3706,Z926⟩,⟨(R Z1287 u121 121),(R u63 Z2388 63),Z3901,(R Z1287 u121 121)⟩⟩,⟨⟨(R u1 Z426 1),(R u96 Z1530 96),Z2978,Z4036⟩,⟨Z691,(R u98 Z1937 98),Z3460,(R Z4156 u115 115)⟩,⟨(R u82 Z1009 82),Z2223,Z3792,(R u82 Z1009 82)⟩,⟨Z1337,(R u80 Z2479 80),Z3924,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1410,Z2654,Z3952⟩,⟨Z520,(R u98 Z1736 98),Z3197,Z4064⟩,⟨(R u96 (R u80 Z811 80) 96),Z2019,Z3577,(R u96 (R u80 Z811 80) 96)⟩,⟨(R u82 Z1109 82),Z2261,Z3842,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1452,Z2756,Z3974⟩,⟨Z558,(R u34 Z1800 34),(R u63 Z3270 63),(R Z4112 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2114 u97 97) u121 121),Z3637,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1235,Z2345,Z3876,Z1235⟩⟩,⟨⟨(R u87 Z332 87),Z1500,(R u57 Z2922 57),Z4002⟩,⟨(R Z643 u45 45),(R u109 Z1887 109),Z3363,Z4140⟩,⟨(R u87 Z960 87),(R Z2191 u59 59),Z3756,(R u87 Z960 87)⟩,⟨(R u18 Z1297 18),(R u63 Z2401 63),Z3909,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z447 65),(R u96 Z1538 96),Z3010,Z4042⟩,⟨Z722,(R u98 Z1948 98),Z3465,(R Z4161 u117 117)⟩,⟨Z1043,Z2229,Z3805,Z1043⟩,⟨(R (R Z1366 u31 31) u59 59),Z2541,Z3931,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1388 u95 95),(R u98 (R u82 Z2583 82) 98),(R Z3936 u120 120)⟩,⟨Z471,Z1551,(R Z3092 u59 59),Z4048⟩,⟨(R (R Z749 u16 16) u31 31),Z1969,Z3495,(R (R Z749 u16 16) u31 31)⟩,⟨(R u87 Z1063 87),Z2239,Z3826,(R u87 Z1063 87)⟩⟩,⟨⟨(R u65 Z130 65),Z1424,Z2673,(R Z3957 u120 120)⟩,⟨Z530,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3222,(R Z4091 u115 115)⟩,⟨(R u96 (R u80 Z820 80) 96),Z2028,Z3587,(R u96 (R u80 Z820 80) 96)⟩,⟨(R u119 (R u87 Z1159 87) 119),(R u109 Z2309 109),Z3858,(R u119 (R u87 Z1159 87) 119)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1471 u31 31) u61 61),Z2768,Z3980⟩,⟨Z574,(R u98 Z1826 98),Z3321,(R Z4118 u115 115)⟩,⟨(R u82 Z907 82),(R u34 Z2135 34),Z3661,(R u82 Z907 82)⟩,⟨(R u57 Z1248 57),(R u109 Z2358 109),Z3884,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z378 u16 16),Z1510,Z2965,(R Z4009 u120 120)⟩,⟨(R u109 Z657 109),(R u34 Z1911 34),Z3420,(R Z4146 u120 120)⟩,⟨(R u18 Z974 18),Z2205,Z3763,(R u18 Z974 18)⟩,⟨Z1311,Z2456,Z3916,Z1311⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3941⟩,⟨(R Z509 u66 66),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3113,Z4056⟩,⟨(R u80 Z755 80),(R Z1983 u55 55),Z3521,(R u80 Z755 80)⟩,⟨(R u18 Z1081 18),Z2250,Z3830,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1432 96),Z2719,Z3962⟩,⟨Z545,Z1765,(R (R Z3227 u125 125) u128 128),(R Z4103 u103 103)⟩,⟨(R u80 Z825 80),Z2064,Z3595,(R u80 Z825 80)⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3862,(R (R u87 Z1176 87) u95 95)⟩⟩,⟨⟨Z305,Z1481,(R (R Z2802 u117 117) u120 120),Z3986⟩,⟨Z619,(R u98 Z1837 98),Z3328,Z4123⟩,⟨(R u82 Z914 82),(R u98 Z2154 98),Z3686,(R u82 Z914 82)⟩,⟨Z1273,Z2367,Z3896,Z1273⟩⟩,⟨⟨(R u1 Z417 1),(R u96 Z1527 96),(R u57 Z2971 57),Z4015⟩,⟨(R u109 Z663 109),(R u34 Z1924 34),Z3451,Z4152⟩,⟨(R u82 Z998 82),(R (R Z2219 u111 111) u123 123),Z3786,(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),(R Z2461 u16 16),Z3920,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1402,Z2647,Z3947⟩,⟨Z517,(R u34 (R u1 Z1669 1) 34),(R (R Z3122 u123 123) u128 128),(R Z4060 u117 117)⟩,⟨(R u96 (R u80 Z806 80) 96),Z2015,Z3572,(R u96 (R u80 Z806 80) 96)⟩,⟨(R u18 Z1094 18),Z2256,Z3837,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1439 96),(R (R Z2726 u55 55) u61 61),Z3970⟩,⟨Z554,Z1781,(R u63 Z3266 63),(R (R Z4108 u103 103) u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2091 109),Z3620,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z2342,Z3873,(R u96 (R u87 Z1210 87) 96)⟩⟩,⟨⟨Z318,(R (R Z1496 u95 95) u125 125),(R Z2881 u55 55),Z3996⟩,⟨Z626,Z1868,Z3337,(R Z4136 u117 117)⟩,⟨Z937,Z2170,Z3716,Z937⟩,⟨Z1288,(R u63 Z2390 63),Z3902,Z1288⟩⟩,⟨⟨(R u65 Z441 65),Z1533,Z2991,(R Z4038 u103 103)⟩,⟨(R Z692 u16 16),(R u98 Z1938 98),Z3462,(R Z4157 u115 115)⟩,⟨(R u82 Z1011 82),Z2224,Z3799,(R u82 Z1011 82)⟩,⟨Z1341,(R (R Z2482 u111 111) u128 128),Z3926,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1414,Z2655,Z3953⟩,⟨Z522,(R u98 Z1737 98),(R Z3198 u61 61),(R Z4079 u103 103)⟩,⟨(R u96 (R u80 Z813 80) 96),Z2020,Z3578,(R u96 (R u80 Z813 80) 96)⟩,⟨(R u82 Z1113 82),Z2266,Z3847,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1455,Z2757,(R Z3975 u115 115)⟩,⟨Z559,(R u34 Z1801 34),(R u63 Z3272 63),(R Z4113 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2122 34),Z3639,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1236,Z2348,Z3880,Z1236⟩⟩,⟨⟨(R u87 Z340 87),Z1506,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4005 u115 115)⟩,⟨(R u109 Z648 109),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3385,(R Z4142 u115 115)⟩,⟨(R Z967 u115 115),(R Z2193 u59 59),Z3758,(R Z967 u115 115)⟩,⟨(R u18 Z1299 18),(R u63 Z2402 63),Z3911,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z449 65),(R u96 Z1539 96),(R Z3015 u121 121),Z4043⟩,⟨Z724,Z1959,Z3467,(R Z4163 u120 120)⟩,⟨(R Z1044 u23 23),Z2230,Z3806,(R Z1044 u23 23)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3932,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
