import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2570995 : Store4 := (node (node (node (node (node (lf 548875) (lf 96218878664843) (lf 62128917192721) (lf 136905775554745)) (node (lf 43431850270727) (lf 63225878470707) (lf 123709622509781) (lf 3195173)) (node (lf 47832447000599) (lf 102816283967642) (lf 1859683) (lf 113260167282716)) (node (lf 1228942) (lf 127008023060679) (lf 16040714415) (lf 113262583201856))) (node (node (lf 11208302727) (lf 12685025453) (lf 133605092925651) (lf 4722929499900524331068)) (node (lf 113811198697611) (lf 16443220149) (lf 9150593986187843240136) (lf 3342675)) (node (lf 3246879176145877778452) (lf 103916399599773) (lf 131407143297191) (lf 13825064995)) (node (lf 1368227) (lf 13490512009) (lf 135805995344083) (lf 16912449603))) (node (node (lf 110512261111943) (lf 96218744414351) (lf 16443449557) (lf 1007735)) (node (lf 114910844559501) (lf 66524279021593) (lf 15101305045) (lf 9664118800)) (node (lf 12550643867) (lf 4228341815) (lf 16040960227) (lf 113261375242286)) (node (lf 30239724199943) (lf 1663115) (lf 139104664576181) (lf 126458870415456))) (node (node (lf 11476885643) (lf 62125695672337) (lf 135804116164807) (lf 8658067521)) (node (lf 10403111059) (lf 67624059232283) (lf 9298167940976408625308) (lf 102264782405656)) (node (lf 3394471143134332141580) (lf 614467) (lf 16980484301) (lf 15435874358)) (node (lf 11879653543) (lf 4058707078566841466894) (lf 7986798647) (lf 138555109113976)))) (node (node (node (lf 1335431) (lf 102816082649227) (lf 114912858284177) (lf 1121531563521933496)) (node (lf 9961448974183116652550) (lf 1089970077883973778) (lf 136904298930391) (lf 3162411)) (node (lf 10268893331) (lf 35738222026781) (lf 133056343859362) (lf 10469900316)) (node (lf 53328528777241) (lf 118211393151111) (lf 67627817787491) (lf 12885819456))) (node (node (lf 13355835527) (lf 15906349229) (lf 16309215443) (lf 139104664395965)) (node (lf 13892968591) (lf 4353710855362368126998) (lf 14832787611) (lf 3342691)) (node (lf 119307280507029) (lf 139101174472885) (lf 8781695141208057757862) (lf 15033720928)) (node (lf 827437) (lf 15638143177) (lf 1108019665061036210) (lf 126457662455886))) (node (node (lf 110512261243017) (lf 1071953480082866318) (lf 16443416725) (lf 974959)) (node (lf 7674638247921714299016) (lf 106115288604825) (lf 16980353237) (lf 113259361976336)) (node (lf 102814874558603) (lf 35738221944865) (lf 15906660523) (lf 126455514972206)) (node (lf 127005338443943) (lf 14832738507) (lf 1117027414004367540) (lf 138553498501216))) (node (node (lf 24740152582155) (lf 97318524526737) (lf 1108004270019068102) (lf 8657969249)) (node (lf 14161240211) (lf 4501284810151336230938) (lf 1843297) (lf 117657945423896)) (node (lf 103914386186381) (lf 1679561) (lf 1957999) (lf 16912449590)) (node (lf 12416589993) (lf 113813078204559) (lf 16712130775) (lf 12416589993)))) (node (node (node (lf 89070240874630) (lf 6862972516324592599178) (lf 1008921229322191048) (lf 1121530463204868280)) (node (lf 9731956871) (lf 12416622771) (lf 136903762043033) (lf 3227973)) (node (lf 118207768879239) (lf 35738221912093) (lf 4353927054535982596166) (lf 11677319203)) (node (lf 35736342700049) (lf 1035941177416278150) (lf 4501537042520553046098) (lf 13825065027))) (node (node (lf 7305658333200028598407) (lf 25841409253391) (lf 1089988771796639890) (lf 139104597278908)) (node (lf 44533509398537) (lf 35737953558581) (lf 120960373571738) (lf 3162491)) (node (lf 972861642219094152) (lf 139100905971869) (lf 1908841) (lf 16241680498)) (node (lf 1482915) (lf 1486229663507824650) (lf 2007157) (lf 138552290541646))) (node (node (lf 5033287691) (lf 35737416622125) (lf 4353854988144777773078) (lf 909375)) (node (lf 1204243) (lf 864792845361676440) (lf 16980353181) (lf 9664593936)) (node (lf 1269907) (lf 4722659250934043246624) (lf 15235375275) (lf 138550143057966)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 8121147507) (lf 133056342933606))) (node (node (lf 95118293049483) (lf 106114751766673) (lf 1108003719927611542) (lf 3187075)) (node (lf 86321931657363) (lf 103916399648923) (lf 4722803383716721328160) (lf 133051108442136)) (node (lf 990895282651873428) (lf 1630279) (lf 7449927759) (lf 117660227125306)) (node (lf 15637881001) (lf 936862535504150670) (lf 1117028513516142806) (lf 15637881001)))) (node (node (node (lf 4764917767) (lf 11879686315) (lf 1008921229187940496) (lf 1702428837122293818)) (node (lf 13892722831) (lf 12685090997) (lf 136904298930377) (lf 3244363)) (node (lf 1253401) (lf 106115557187741) (lf 128108608643271) (lf 12483584058)) (node (lf 319523) (lf 3837319128084159971336) (lf 135806129692883) (lf 15435874371))) (node (node (lf 84122371432583) (lf 4058562945234340462606) (lf 14832804051) (lf 1056887)) (node (lf 97316511015053) (lf 66524816023607) (lf 1810525) (lf 83572547584016)) (node (lf 972878684850651272) (lf 9298023808193998979228) (lf 136904835915945) (lf 11677384750)) (node (lf 98967590600866) (lf 13758980235) (lf 139104933028083) (lf 14362214486))) (node (node (lf 13624254603) (lf 35737416622097) (lf 135804250415315) (lf 2015470)) (node (lf 10134659219) (lf 1531963) (lf 123709890863261) (lf 85772107743256)) (node (lf 12550627475) (lf 12953551024) (lf 129757540335786) (lf 13825065014)) (node (lf 3825541159) (lf 1695823) (lf 7986896999) (lf 16643981424))) (node (node (lf 1171471) (lf 864788446778294416) (lf 66526963769431) (lf 3350935)) (node (lf 954862087250813074) (lf 103366643826858) (lf 123709823844560) (lf 95667980976156)) (node (lf 10335993998) (lf 56630687883271) (lf 1958095) (lf 133053390143546)) (node (lf 32438747504683) (lf 1712209) (lf 4722911483303528431672) (lf 32438747504683))))) (node (node (node (node (lf 9518817198302440800262) (lf 11745468587) (lf 123709085573325) (lf 136905641107641)) (node (lf 43433863553039) (lf 133603213615283) (lf 136903762043093) (lf 3309861)) (node (lf 47832446984211) (lf 1548349) (lf 13060754226330580041762) (lf 117658213859356)) (node (lf 10335993998) (lf 118210990497927) (lf 62129856946257) (lf 117660629778496))) (node (node (lf 13355786375) (lf 11879686285) (lf 118211795902611) (lf 4722929496601989447740)) (node (lf 11745222791) (lf 16443154581) (lf 8265118743802991411352) (lf 3318163)) (node (lf 3246879176145877778440) (lf 139100906021037) (lf 135805189808295) (lf 13825761358)) (node (lf 1400995) (lf 14564335817) (lf 135805995212979) (lf 117661569302606))) (node (node (lf 92919001391241) (lf 131403384938639) (lf 14564368533) (lf 1007727)) (node (lf 114910844559497) (lf 106115288703129) (lf 15101305037) (lf 102264245534736)) (node (lf 1286299) (lf 4228341807) (lf 16040960203) (lf 117659421818926)) (node (lf 56628540203047) (lf 1679437) (lf 139104933028053) (lf 15033303136))) (node (node (lf 13624369291) (lf 62126769446953) (lf 118211661586583) (lf 8658034801)) (node (lf 12013723795) (lf 32439015923739) (lf 6510338135) (lf 105563317338136)) (node (lf 86322065875085) (lf 680003) (lf 16980484269) (lf 917558)) (node (lf 12416524455) (lf 4058707078016750108686) (lf 7986667575) (lf 12416524455)))) (node (node (node (lf 1204363) (lf 12550791339) (lf 123709085573265) (lf 1121531563521802424)) (node (lf 9731956875) (lf 1482805) (lf 123709622509721) (lf 3326251)) (node (lf 118207768879251) (lf 68723839311931) (lf 827491) (lf 133051376877596)) (node (lf 35736342732817) (lf 127007486173319) (lf 67627817787443) (lf 133053792796736))) (node (node (lf 11208417415) (lf 1433647) (lf 14430134419) (lf 139104127525053)) (node (lf 7600842263877932630150) (lf 4353710855362368028694) (lf 14832722075) (lf 3285391)) (node (lf 119307280507017) (lf 106115557073053) (lf 9076843046387410583718) (lf 15436374118)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 1108019665060905138) (lf 13825343566))) (node (node (lf 900812294115631238) (lf 1071953480082833550) (lf 1761367) (lf 974943)) (node (lf 936845489248256140) (lf 136902151184553) (lf 14832803997) (lf 117657408552976)) (node (lf 10537361547) (lf 4722659250934311747632) (lf 15906463915) (lf 11677859886)) (node (lf 127004935774343) (lf 15906480331) (lf 1135041812513849524) (lf 16241279077))) (node (node (lf 24740957921293) (lf 106114751783081) (lf 972895731106496662) (lf 8657969217)) (node (lf 14161436819) (lf 4501284810151336165402) (lf 53332555800657) (lf 123155503644696)) (node (lf 121508719730837) (lf 1745097) (lf 7584211047) (lf 105565599039546)) (node (lf 11879653513) (lf 131405532717199) (lf 16577880295) (lf 11879653513)))) (node (node (node (lf 1105927) (lf 1417261) (lf 941365585509941392) (lf 8389615731)) (node (lf 96216999387271) (lf 12685058227) (lf 136904298930389) (lf 3260741)) (node (lf 14429642899) (lf 68723839311901) (lf 4353927054535982596134) (lf 11678277678)) (node (lf 53328528744465) (lf 1035945575462789254) (lf 4501537042520553046066) (lf 14362001475))) (node (node (lf 13745036271623) (lf 4058562945784431853606) (lf 7852433491) (lf 139104060407996)) (node (lf 2951695242168969052172) (lf 66524279136309) (lf 14765670554) (lf 3187075)) (node (lf 972878684850667668) (lf 139100905906333) (lf 66528037642343) (lf 16643981347)) (node (lf 1417385) (lf 13893214411) (lf 68727597867123) (lf 123159664394326))) (node (node (lf 5033517067) (lf 62125695688749) (lf 4353854988144777674774) (lf 778303)) (node (lf 1812127763) (lf 1116998273120764072) (lf 139103322218709) (lf 133050571571216)) (node (lf 12550627467) (lf 106115557171377) (lf 130857723248842) (lf 12482723894)) (node (lf 1035920284480454790) (lf 14027432077) (lf 8121147495) (lf 136354877866086))) (node (node (lf 95118293082253) (lf 106114751733905) (lf 1777753) (lf 3195139)) (node (lf 99516339626131) (lf 103916399583387) (lf 4722803383716452892704) (lf 136349643374616)) (node (lf 990895282651873420) (lf 47834058006599) (lf 7449927727) (lf 123157785346106)) (node (lf 15637749897) (lf 1071971074416656526) (lf 2039929) (lf 15637749897)))) (node (node (node (lf 2582715319200744800263) (lf 12684992683) (lf 1728595) (lf 2072701)) (node (lf 113811198713999) (lf 12416622741) (lf 123709622395033) (lf 3342667)) (node (lf 31338296188951) (lf 139101174472891) (lf 135805190037703) (lf 12886237248)) (node (lf 352291) (lf 14027399367) (lf 135806129692851) (lf 917571))) (node (node (lf 92918464454791) (lf 97318524510375) (lf 16443416787) (lf 1056879)) (node (lf 114908697059469) (lf 66524279136297) (lf 68725987057749) (lf 85771570872336)) (node (lf 1269787) (lf 4362592315) (lf 136904835670185) (lf 102266258800686)) (node (lf 1368103) (lf 1695947) (lf 136905641320661) (lf 133055269191766))) (node (node (lf 10403045515) (lf 62126769446959) (lf 119311441748119) (lf 8658067577)) (node (lf 10403094675) (lf 33539064487979) (lf 139103322218653) (lf 10939990040)) (node (lf 12550627467) (lf 12953518256) (lf 130857051963562) (lf 14362001462)) (node (lf 2751782921) (lf 4058707078566841499718) (lf 7986896983) (lf 16912449648))) (node (node (lf 25839664226315) (lf 1466419) (lf 53332287348761) (lf 3293455)) (node (lf 954862087519248530) (lf 103366643826842) (lf 15101296856) (lf 10469425180)) (node (lf 10335993998) (lf 118211393167559) (lf 1958063) (lf 136351925076026)) (node (lf 32438747488267) (lf 62128917192783) (lf 4722911483302723125304) (lf 32438747488267))))) (node (node (node (node (lf 1138823) (lf 12550774955) (lf 114912858316945) (lf 136904835801273)) (node (lf 43433863536651) (lf 133603213598867) (lf 119311441764505) (lf 3326245)) (node (lf 47832446984199) (lf 35738222026805) (lf 13060808269526108487714) (lf 123155772080156)) (node (lf 18143888220177) (lf 127007083520135) (lf 62129856716849) (lf 123158187999296))) (node (node (lf 10134610055) (lf 15906250925) (lf 16309199059) (lf 139104664527069)) (node (lf 13892706439) (lf 31339772796967) (lf 9150562459341049888920) (lf 3162467)) (node (lf 84122774184073) (lf 139100906021021) (lf 9076870068535266394310) (lf 14362001443)) (node (lf 1466531) (lf 15638077641) (lf 133605898215603) (lf 123159127523406))) (node (node (lf 110511187435657) (lf 792729753094504590) (lf 16443482325) (lf 1007711)) (node (lf 792713258540826760) (lf 136902151184565) (lf 16980386013) (lf 105562780467216)) (node (lf 102814874558611) (lf 4228309039) (lf 16040960171) (lf 123156980039726)) (node (lf 88859811084653856798556166) (lf 6241755211) (lf 139104933028021) (lf 133055940280416))) (node (node (lf 13624500363) (lf 62126769446929) (lf 135804116164759) (lf 8658034785)) (node (lf 14161207443) (lf 67623924949035) (lf 6510338127) (lf 10201096216)) (node (lf 103914386186389) (lf 811075) (lf 15906480301) (lf 16241279030)) (node (lf 11342766217) (lf 114912858300559) (lf 16712130803) (lf 11342766217)))) (node (node (node (lf 1335435) (lf 11745452171) (lf 123709085556881) (lf 9187586568371679461560)) (node (lf 96216999387275) (lf 4094107701) (lf 136903762043081) (lf 3350935)) (node (lf 10268893319) (lf 33539064438813) (lf 958565) (lf 136349911810076)) (node (lf 53328528777233) (lf 127008023044231) (lf 67627683438675) (lf 136352327729216))) (node (node (lf 13355901063) (lf 26941189349415) (lf 133605092909203) (lf 139104597410012)) (node (lf 1187857) (lf 4353710854812276670486) (lf 14161633435) (lf 3342709)) (node (lf 119309428007061) (lf 139101174472877) (lf 9076870068535266164902) (lf 1335408)) (node (lf 1384611) (lf 15638012041) (lf 1099011914909499570) (lf 133054732320846))) (node (node (lf 900812294652502150) (lf 1071952929991475342) (lf 52232641470487) (lf 974911)) (node (lf 936845489248256136) (lf 136902151184537) (lf 16980353229) (lf 123154966773776)) (node (lf 12550643867) (lf 4722659250934311747616) (lf 16040878283) (lf 133052584837166)) (node (lf 127005338427527) (lf 13758980237) (lf 1135043461982617780) (lf 16643981413))) (node (node (lf 42333143965709) (lf 97318524493969) (lf 1108004270019068054) (lf 8657838145)) (node (lf 15944596496403) (lf 4501284809600976371738) (lf 4722803383716721393744) (lf 126454038577176)) (node (lf 846763051944411276) (lf 1745101) (lf 7584211023) (lf 12482797626)) (node (lf 15637815465) (lf 131405532684431) (lf 16577880279) (lf 15637815465)))) (node (node (node (lf 1543626759) (lf 4094009387) (lf 1008921229322190992) (lf 8389615675)) (node (lf 113809185431687) (lf 12148170901) (lf 123709622493337) (lf 3293509)) (node (lf 14429642887) (lf 106115557187765) (lf 4353927054535982366758) (lf 442403)) (node (lf 53330676293657) (lf 1035945575865442438) (lf 4501537042520552914994) (lf 15033172035))) (node (node (lf 22541666230281) (lf 4058562945784431853582) (lf 6241853525) (lf 1139544861982818492)) (node (lf 2951695242168969052168) (lf 35737953558569) (lf 14765605018) (lf 3219847)) (node (lf 7969822186296669536392) (lf 7084401006900703232156) (lf 66527500754985) (lf 16644333688)) (node (lf 1482921) (lf 13893214411) (lf 66528306159669) (lf 14362124374))) (node (node (lf 9597722763) (lf 35737416622121) (lf 4353854987594686316566) (lf 4722915986902753198142)) (node (lf 5570224147) (lf 1116998273120764056) (lf 123709890928797) (lf 136349106503696)) (node (lf 1269899) (lf 106115490054320) (lf 130857723248810) (lf 12885426230)) (node (lf 1035923583015338118) (lf 15906611405) (lf 8121147479) (lf 138553901154406))) (node (node (lf 918828891648401546) (lf 864788446912544936) (lf 53332287348821) (lf 3293443)) (node (lf 99516339658901) (lf 102816351084699) (lf 4722803382616941264928) (lf 138548666662936)) (node (lf 990895282651824268) (lf 56630687948871) (lf 7449731119) (lf 126456320278586)) (node (lf 8560118009301034123400) (lf 1071971074416623758) (lf 4722911483303528562776) (lf 8560118009301034123400)))) (node (node (node (lf 9597689991) (lf 11611234445) (lf 12470512450370236071954) (lf 4722929499901061333084)) (node (lf 11745222795) (lf 16443187381) (lf 136904298930329) (lf 3195219)) (node (lf 48930482233367) (lf 103916399665309) (lf 135805190037671) (lf 548899)) (node (lf 417827) (lf 14564270279) (lf 134706483716307) (lf 16241279043))) (node (node (lf 92919001325703) (lf 97318524510351) (lf 14295916693) (lf 1056863)) (node (lf 97316511015049) (lf 66524279136281) (lf 68725987057741) (lf 10939924496)) (node (lf 10537361555) (lf 4362592311) (lf 128108541313192) (lf 105564793733166)) (node (lf 30239724216359) (lf 13893197963) (lf 136905641320629) (lf 136353804124246))) (node (node (lf 11476787339) (lf 62125695688721) (lf 135804250415303) (lf 8658067569)) (node (lf 12013707411) (lf 67624059232307) (lf 139103053717661) (lf 95667712540696)) (node (lf 51129237069837) (lf 106115490054320) (lf 1941613) (lf 15033172022)) (node (lf 7046832169) (lf 4058644027621966921742) (lf 7986896951) (lf 136355683172466))) (node (node (lf 43431850270731) (lf 32439284441139) (lf 66526426882073) (lf 3162391)) (node (lf 1237015) (lf 103366643761306) (lf 15101296848) (lf 102265050841116)) (node (lf 1261718) (lf 127007486189767) (lf 16040911055) (lf 138550948364346)) (node (lf 10994520700901422022666) (lf 53331750412305) (lf 136905775554793) (lf 10994520700901422022666))))) (node (node (node (node (lf 1204359) (lf 11611234443) (lf 123709085573321) (lf 1121531563521933528)) (node (lf 43433863536647) (lf 837768498751226002) (lf 123709622509769) (lf 3211559)) (node (lf 10256777027746147745798) (lf 35738222026797) (lf 16309346531) (lf 126454307012636)) (node (lf 35736342732825) (lf 127008023109831) (lf 1990771) (lf 126456722931776))) (node (node (lf 11208351879) (lf 12684992653) (lf 14295916691) (lf 139104664527037)) (node (lf 113811198697607) (lf 4353710855362368127014) (lf 14832787659) (lf 3309923)) (node (lf 101715094462613) (lf 106115557138589) (lf 9076870068535266394278) (lf 14362632278)) (node (lf 1859747) (lf 14027399305) (lf 1108019665061036242) (lf 13825253454))) (node (node (lf 110512261177481) (lf 1071953480082866342) (lf 14832803989) (lf 1007679)) (node (lf 936828446616682632) (lf 136901614280857) (lf 15101304989) (lf 9664225296)) (node (lf 10537361555) (lf 1581121) (lf 15906660555) (lf 11677769774)) (node (lf 96218610196615) (lf 14027432139) (lf 1135043461982863540) (lf 136354475212896))) (node (node (lf 15944059559947) (lf 106114751783085) (lf 135804116066455) (lf 8658034753)) (node (lf 12013756563) (lf 4501284810151336230954) (lf 6376054863) (lf 113259898847256)) (node (lf 121506572230805) (lf 11953940565911115726914) (lf 138554371571884) (lf 16643981366)) (node (lf 15637749927) (lf 131405666967695) (lf 16712130791) (lf 15637749927)))) (node (node (node (lf 1335443) (lf 12550758539) (lf 123709085524113) (lf 1121531562716496056)) (node (lf 113809185431691) (lf 7852236853) (lf 119311441666201) (lf 3178821)) (node (lf 14429659287) (lf 68723570860061) (lf 1892455) (lf 138548935098396)) (node (lf 53330676293661) (lf 963883583378350214) (lf 63228563054643) (lf 138551351017536))) (node (node (lf 13356032135) (lf 61026184060967) (lf 16309182611) (lf 139104597409980)) (node (lf 9346855575561) (lf 1515577) (lf 14765670602) (lf 3252619)) (node (lf 828746454143238280) (lf 139101174472861) (lf 9076870067985174806694) (lf 16241279011)) (node (lf 1417379) (lf 1663051) (lf 1108019114164240562) (lf 136353267253326))) (node (node (lf 1138699) (lf 1450033) (lf 4353854988144777773126) (lf 909407)) (node (lf 936845489248239752) (lf 136901614182553) (lf 14832738461) (lf 126453501706256)) (node (lf 12550627475) (lf 4722659250934311682080) (lf 16040681643) (lf 136351119769646)) (node (lf 783718705347707014) (lf 14832771277) (lf 2023543) (lf 15435956326))) (node (node (lf 86321394720907) (lf 106114751783057) (lf 1108004270018969750) (lf 3162371)) (node (lf 46731190542357) (lf 103916399648939) (lf 4722803383716721393696) (lf 10201464856)) (node (lf 990878240020267148) (lf 14228750536) (lf 7584210991) (lf 113262180548666)) (node (lf 12416524425) (lf 1071971074416656582) (lf 16577781975) (lf 12416524425)))) (node (node (node (lf 2617368583) (lf 4094042157) (lf 1008921229322158224) (lf 8255332411)) (node (lf 11745239183) (lf 16443154611) (lf 136903762026649) (lf 3162443)) (node (lf 963853893275631750) (lf 106115557187757) (lf 4353927053985891008550) (lf 1335350)) (node (lf 53330676293649) (lf 1646665) (lf 4501537041969656250418) (lf 827459))) (node (node (lf 40133852274697) (lf 4058562945784431820814) (lf 14564368595) (lf 1056891)) (node (lf 2951695242168969035784) (lf 35737953558553) (lf 14094516378) (lf 3342715)) (node (lf 972878684850667656) (lf 9298010295745849426076) (lf 136904835915977) (lf 16912769148)) (node (lf 1482925) (lf 1679563) (lf 112434676557187076642734132) (lf 126458199326806))) (node (node (lf 10403029131) (lf 26941189333009) (lf 119311441748167) (lf 2023663)) (node (lf 5570256915) (lf 1116994424494424216) (lf 139103322218701) (lf 138548129792016)) (node (lf 1532059) (lf 12953551032) (lf 130857723052202) (lf 548918)) (node (lf 1384489) (lf 14832738445) (lf 8121147447) (lf 16241279088))) (node (node (lf 918828892453707914) (lf 797232803100295312) (lf 53332287348809) (lf 3326211)) (node (lf 117108525703317) (lf 846779546229620890) (lf 123709890961617) (lf 10940022812)) (node (lf 10403111055) (lf 56630151012359) (lf 1958119) (lf 12483166266)) (node (lf 1400875) (lf 1071970524325265550) (lf 4722911483303528562744) (lf 1400875)))) (node (node (node (lf 10134560903) (lf 15906218155) (lf 14430150867) (lf 4722929499901061201980)) (node (lf 13892706443) (lf 12685058197) (lf 136903761928345) (lf 3277139)) (node (lf 3246771085906328846344) (lf 139100906021045) (lf 127008828350631) (lf 1335363)) (node (lf 811043) (lf 15638012103) (lf 134706483585203) (lf 16643981379))) (node (node (lf 110511187370119) (lf 131403519221903) (lf 14832836821) (lf 1056831)) (node (lf 114908697059465) (lf 66524816023577) (lf 68725987057693) (lf 95667175669776)) (node (lf 10537361547) (lf 4362592303) (lf 136355079848104) (lf 11677491246)) (node (lf 56628540153895) (lf 13893197963) (lf 139104664576213) (lf 138552827412566))) (node (node (lf 13624270987) (lf 62126769446957) (lf 135804250415255) (lf 8658067553)) (node (lf 14161191059) (lf 67624059232299) (lf 139103053652125) (lf 10200989720)) (node (lf 2213753419977885646860) (lf 581699) (lf 68727060930637) (lf 827446)) (node (lf 7046897705) (lf 4058707078566841499662) (lf 7986798679) (lf 138554706460786))) (node (node (lf 25839664226311) (lf 32439284424723) (lf 66526963769369) (lf 3178789)) (node (lf 30238247673875) (lf 846779546229620890) (lf 15101264080) (lf 105563585773596)) (node (lf 1261710) (lf 113812943986823) (lf 16040911023) (lf 12885450816)) (node (lf 102816082665643) (lf 62127843434513) (lf 136905775554777) (lf 102816082665643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d123f1c42908d1 0x1cf23f2c6cd04ba 0x1b123f3c25d04ca 0x1f9e3f386bf04b6) (w 0xf6a3f4c56d07b5 0x1fae1fd856d09ca 0x1fb62b5856d0f51 0xfca3f7c3a306dd)) (q (w 0x14423f8c3f70736 0x15bc3a447f38ba6 0x15cc3a547f58f9e 0xd423fac7f50ad6) (w 0x70c28b47f784b2 0x1f0429987c68ff3 0x1ff623f86ec8ff7 0x1f643e1847f0ddd))) (q (q (w 0x200620283f28fff 0x1ff43e048038136 0x9941a847fd8fa6 0x201e2838524900b) (w 0x17d2404c48f06dd 0x1ce2405c5330ba6 0xd42406c33f067a 0x15ac32a480f857e)) (q (w 0xcf415c82a69023 0x20561dd84ae9027 0x4240bc1e70a7d 0x1fba40cc02500be) (w 0x20761fa881b878e 0x207e202840906dd 0x932410c371089d 0x70c11948238416)))) (q (q (q (w 0x209e1fc84f2904b 0x20a6257859d0aa5 0x1c22415c25b06a1 0x3840bf482d8612) (w 0x602418c181105f 0x64c2794833821a 0xcf43a948358802 0x17543a148378676)) (q (w 0x178c3b348398e9e 0x175c3ad483b8baa 0xfda41dc83b0f7a 0x175c3b0481d903a) (w 0x17843e9483d8ba6 0x13ca41ec83d0ece 0xa14008483f88f2 0xc2c1a54841834a))) (q (q (w 0x211612d82329087 0x11ba010c0210099 0x1452423c39b0746 0x14cc2fd48498a66) (w 0x213614882869097 0x213e10d821f0c5d 0x1e3a428c30b0699 0x1c02429c785098a)) (q (w 0xcbc0b948558776 0x13f421b881a90af 0x12d4259885989f6 0x2176248860e90b7) (w 0x217e3c783190ef9 0x4e2430c2c30371 0x126c27f4863893a 0xcbc192876a90cb))))) (q (q (q (q (w 0x17bc32c485f90be 0x21a6087818090cf 0x1d0c435c10f02f9 0x5f4087875a90db) (w 0x21c6164813890df 0x42439c0a902fd 0x21de04e88758e4e 0x21e6245810f0261)) (q (w 0xdbc0dc849b10e1 0x1ce4054875890e3 0x21f604e801090f7 0x21c243fc7390e2e) (w 0xcec1a748718e4e 0x51c0a580109103 0x1dcc19287c89107 0x220e38c8882910b))) (q (q (w 0x1cdc0084887829a 0x222e38d80109113 0x42446c7290021 0x88419b488f8e32) (w 0x224e1ab835b1123 0x134c44ac40706dd 0x225e27d84ff09ae 0x225244cc38707dd)) (q (w 0x10ac008489b8986 0x135c20184fc913b 0x225c24d849506de 0x135c269836e913f) (w 0x228e11283589143 0x2182452c32d0c66 0xef43c048618592 0x20262428808914f)))) (q (q (q (w 0x22a621485ed08d1 0x1e92455c4c510b5 0x42456c88d013e 0x138c39387a3013e) (w 0x139c3d948af915a 0x22be45788b189ca 0xaaa44ec89d096d 0x138c3c148b3855e)) (q (w 0x100c1b748b58f0a 0x4245cc781116f 0x22f60a888bb82aa 0x12ba45fc4e70e4e) (w 0x230626284fd1036 0xdbc2e483d10c59 0x1ebc2eb87589187 0x1e0c2f18754918b))) (q (q (w 0x232638b8010918f 0xd62100c2010491 0x233619688cb84ce 0x1e0c3ad82b90f79) (w 0x2346266836e919f 0x1d743ad84790ecd 0x2356054818291a7 0x235e18a826b0371)) (q (w 0x1d0a46cc4c106dd 0x8843b8872711ae 0x236e04f817e91af 0x227c3b448dd82a6) (w 0x1cdc43048df8eb2 0x6e2470c3170636 0xc5c43048e384ce 0x922472c7530e2e)))))) (q (q (q (q (q (w 0x54c00848e78152 0xd14133873a91d3 0x23ae38c875310c2 0x6e2476c6130c3d) (w 0x1a3c1b348ef8e4e 0x68c0d282f88d1f 0x1cdc0dc48f190c2 0x23ce19683588e6f)) (q (w 0x23d6245849d1075 0x19e60d586790d09 0x1cf4342c09d02fd 0x1d54445834502a6) (w 0x4240be48f78ed6 0x23dc47dc14f11f3 0x16e430548f78ed6 0x1dac47d888a91fb))) (q (q (w 0x23a639388e891ff 0x238a480c15b05f9 0x86417c48e384d6 0xbea481c31706aa) (w 0x55c0c149058636 0x1dcc2718770920f 0x242e04f888a9213 0x1d02486c7810856)) (q (w 0x91a487c09f013a 0x2740c149118416 0x1e0248ac1531227 0xd1439e490b9216) (w 0x24661058556922f 0x4248dc5810cb1 0x15a432c491d81ce 0x24862dc85a8923f)))) (q (q (q (w 0x5f40bf811310f9 0x248e283855490fb 0x249636e80a90dcd 0x42493c15102f9) (w 0x1314259492982a2 0x24b627184f09257 0x181a431c2cd10c5 0x1e32497c5e50b72)) (q (w 0x1f1a498c6630cd6 0x23ca499c6630cd2 0x1f243a281b911c6 0xf2427e48e38e52) (w 0x111c0b580fa91e7 0x24d606c816b853e 0x59606d816501f5 0x24de18583090e1d))) (q (q (w 0x24e63ba83090e0d 0x24ee38583090ef1 0x24f637c83130ea1 0x24fe39e85750f01) (w 0x242a4a0c7130021 0x3ea4a1c8bf02a2 0x59e06d844702ce 0x3ea4a2c7230021)) (q (w 0x6840e84295852a 0x1f0c33287d883a3 0x11e43a749339266 0x8a42ab49478e86) (w 0xf442b349498436 0xb5c0f483589297 0xb5614e860105aa 0xd324a6c38b07e9))))) (q (q (q (q (w 0x6dc16b494f8626 0xa0417449518366 0x25560ab82fa92a7 0xb4a4abc15710d5) (w 0x5fa4acc1b3036e 0x294008495b80ba 0x257e089817c92bb 0x164a4b0c41f06dd)) (q (w 0x9ec17c49638502 0x259e322896292cb 0xcda4b4c38907ed 0x44c008496b8532) (w 0x17b43e8496d822a 0x17ac3dd496f8bde 0x212a4b7c96f0f6e 0xc3c17549718c7a))) (q (q (w 0x38408a88ba92e7 0xbea45dc18102fe 0x5fa4bac2910532 0x44c493497782ae) (w 0x1886187862092f3 0x25ee0e182810559 0xc33f86b30cdd 0x14c42fb497d8356)) (q (w 0x26060ab830092ff 0xaa24c1c6450b25 0x194c3228595089a 0x16cc2f387bc889b) (w 0x26164b787bf0f6e 0x3ea4c3c5870be1 0x940be49898886 0x1f4c2f787bc9317)))) (q (q (q (w 0x179c2f487b6931b 0x17a43dd498d931a 0x17b43de498f8bca 0xa4c8c98f0fba) (w 0xe4a337c6710cde 0x2c08b46718736 0x50c0bf4993800a 0x13d623f84f4932b)) (q (w 0xd5a4cbc9930305 0x5544cb49998606 0x16cc15e844c932f 0x16cc2ca499b8502) (w 0x267e0a8888c933b 0xfca4d0c2bd0555 0xbaa338c3f70ce2 0xac0c049a383ee))) (q (q (w 0x269e467834c934b 0x21424d4c43909c1 0xaaa428c6530c7a 0x68c12649ab8376) (w 0x1bca4d6c6570342 0x22ea4d7c2b70572 0xae439e49b18012 0x13943d649b38e72)) (q (w 0x13943ac49b58f8a 0x13943d749b78eba 0x13943e449b98f8e 0x55c25949bb8f62) (w 0x26fe03284b6937b 0x17e24e0c1c30555 0xf542b349c3857a 0xbb24e3c4b5138b))))))) (q (q (q (q (q (q (w 0xbb632986450502 0x18724e4c1c30471 0xc3c30f49cb8972 0x2736322863d097e) (w 0x22761dd80a51139 0x5f401281131289 0x68c272805d113a 0x11944df8010939f)) (q (w 0x60c08a8113137f 0x10c24e7c1a3139e 0x10e44e8c17d01ca 0xeec4e9c4b7096a) (w 0xbb409d89cf0f46 0x161c0fb84e309ca 0x273e072817c85db 0x1dc41dd815713a5))) (q (q (w 0x274e27184e50f46 0x27562c382ed12be 0x1ea405189c90e81 0x1e402e889d0022) (w 0x1394329864f0306 0xbb44e985ef03ee 0x22764ea81a30b0e 0x275444e8115137d)) (q (w 0x68c2c382ed13a6 0xeec0528968913b 0x1840a8876f0022 0x139432b889d02ae) (w 0x68c2c382ed13a6 0x44054896885db 0x55c03081510422 0xeec2a9821f138e)))) (q (q (q (w 0x17bc3ac889d8a12 0xbb43ad81a30cae 0xbb627184e50b0e 0x154c4b4c21f1389) (w 0x195c25b84b50b42 0x25cc38149bf8776 0x4ec0ab81431212 0x1efc3d187bb137e)) (q (w 0x7dc27286530c8a 0x1eb24b9c4e305da 0x195c4b985ed113a 0x25bc28781a309ca) (w 0x156a176c4e305da 0x1eb439883bb0a12 0x1884381489d8cae 0x55c0a184b91212))) (q (q (w 0x16842ae84b7095e 0x1e8c1dd855b0aae 0x143c44e85ed0f7e 0x191431e865712de) (w 0x188617684e309ca 0x143c4c289630eb5 0xeec2ad85010a12 0x173c39387a313a6)) (q (w 0x138c27286450cae 0x2276310858705da 0x12ca484c1a70a11 0x191431e842b1396) (w 0x1ebc2d985550aba 0xeec4dd84e50bd2 0x22742f789090ab6 0x188432b82ed0b0e))))) (q (q (q (q (w 0x25cc40c817c92e7 0x156c1dd84e50e46 0x161c44e85ef1212 0x60c310865705da) (w 0x13941dd872312da 0x17bc484855b0782 0x195c17686210b0e 0x27343804819913a)) (q (w 0x20640ab81430ede 0xeec4dd87af0b66 0x17a42f789090ab6 0xbb42728657113a) (w 0x602176c6210b0e 0xc043b94621814a 0x156a40cc27b0502 0x195c44ec06100c6))) (q (q (w 0x194c322895292e7 0x22c431087a4930b 0xbb44c287c50bda 0x27161dd83f6930b) (w 0x45401688b10f4a 0x554446865702ee 0x1d744c282ed02a2 0x1dcc382888d061e)) (q (w 0x55c0a8814302aa 0x261609d82ed0f92 0x1ca44e3c96d02f9 0x273617689851397) (w 0x274e02e805f0ab5 0x17bc2f68909139a 0x16cc22649cd8cae 0x27564e784b6889b)))) (q (q (q (w 0x1e9405283bb115e 0x261417689cd1162 0x10c44df87a4939b 0x60c23280e51162) (w 0x12d421c89cd05da 0x10c24dfc985096e 0x1194072855b0b42 0x12dc25a8439137e)) (q (w 0x26144e681830cae 0x25b445887a4937f 0x60c4df83c10776 0xbb43948985139a) (w 0x1e9427187a285db 0x26fe45883bb130b 0xd424e6c1c3046d 0x1c8c4e349d78572))) (q (q (w 0x26fc1dd83c109ca 0x27660e182a6938f 0x276e32985cf0e8a 0x26fc1e089c71395) (w 0xaf440486ea938f 0x28c01489db08d6 0x17bc3e085e90f8e 0x12b41db872912da)) (q (w 0xa040318151111a 0x1d744e381570ee6 0x272e4df85ed0f8a 0x22ea4edc02f0495) (w 0x1ca64df87291396 0x18f44e5c3090699 0x202409b49dd8ca6 0xaf400886e7003a)))))) (q (q (q (q (q (w 0x26dc4dc83b702a2 0x17a44b681810776 0x13944e38063137e 0x1c8a4dcc2af0e52) (w 0xa0415349df8776 0x28c4ec874093c3 0x5443b780110502 0x26dc4da87a902ae)) (q (w 0x173c4dc81810776 0x25b42f785ed0ca6 0x18c39484e513be 0x1842394c9bf138e) (w 0x17a43ad49b9875a 0x154a4e3c767137f 0x28c00849df8c56 0x5f40ab81510422))) (q (q (w 0x158c45d805d12da 0x24242ad85530346 0x278e2f685ef0cae 0x256a4f2c2810b2d) (w 0x179428449e780c2 0xdec20c49e98bce 0x27ae32b83f707e6 0x23424f6c2fb0421)) (q (w 0x27be25788d18992 0xe0c4f8c8bd096d 0x11940c149f388c2 0x22c44c249f58952) (w 0x56421584b69163 0x194c32789c8930b 0x21d4271888c93ef 0x22c24fcc467005a)))) (q (q (q (w 0x27e41fb89fb93c6 0x5fc0c0815502a2 0x27e639482ed0cae 0x27ee39489fb05d9) (w 0x278c457815113a9 0x1ca417689fb014a 0x42c23542ed93f2 0xa0415447299012)) (q (w 0x27e625482fc93c7 0x12ca4fdc0fd0555 0xdec46849fd82b2 0x27fe32b83f7095e) (w 0x280610d82210491 0x74c501c1e10491 0x78401581d2940b 0x281e32b8249049a))) (q (q (w 0x2512230c46113fd 0x12ba4ffc88d09ca 0xa1a504c4c9084a 0x282e31885ad0526) (w 0x42506c43b0861 0x14a2507c10d0212 0x38c0be4a1183ca 0x285613d82a69427)) (q (w 0x5f250bc303069d 0x27c4ae4a1982ae 0x18ca38bc717136e 0x13943d4495d888a) (w 0x1acc34b4a1b8f82 0x28762d987b08d2f 0x13fc44dc4c11135 0x2a44a04a1f89f6))))) (q (q (q (q (w 0x28c4a24a21814a 0x16c0a88a210e82 0x12da511c18102fa 0x2944194a258776) (w 0x28a61d580ce944f 0x28ae329863d1009 0x1e22516c31b0c61 0x2a439e4a2f84ba)) (q (w 0x1d2c12c86d09463 0x28d6115825b1467 0x25c2519c7e71465 0x55444549718c96) (w 0x28de25784b501d2 0x242419c89ed0ab5 0x10bc0d981b501d6 0x250c48581d1096e))) (q (q (w 0xdf41f980a9013e 0x130c262836f080e 0xbc51b84c70982 0x15e41dd88b50e36) (w 0x7463c184e70f02 0x101c20188d9146d 0x7441fb83ef014a 0x1e0445a83bb0af2)) (q (w 0x7520e8c78309ce 0x17342d449ed8afa 0x28ee15e878c9473 0x60a4f6c58113d9) (w 0x28fe0528a3d8056 0x11ba520c8bd02f9 0x12b40c14a4386f6 0x291e21484b6948b)))) (q (q (q (w 0x22f40c1890d096d 0x15f41c383f6921b 0x22662be88989493 0x22e63c084071171) (w 0x12ba525c4c306dd 0xc3c37f4a4d8986 0x294626084ae949f 0x294e15e85330bed)) (q (w 0x2956015802f08e1 0xfca52bc43f06dd 0x22ea52cc0a90b02 0x1c6c4f888bb804e) (w 0x2944854a5b83a2 0x107c0e8490b8f02 0x22f443e4a5d94b6 0x1b8c4d0878c94bf))) (q (q (w 0x3ec43c80fd0c1a 0x79c0f2846f0b96 0x17bc1c081b503c6 0x121c52f81d5039e) (w 0x130c26384c506de 0x1c6c329864b146e 0x10ac52e87550376 0x22ec0e88a5b0852)) (q (w 0xfda52ec1d10e36 0x1e040178a5f8af2 0x1e14272842b1216 0x29860e88a5b14ba) (w 0x27b41fb84630305 0x10ac4858a61117a 0x29743c284e50f02 0x27b60e8871b14b6)))))))) (q (q (q (q (q (q (q (w 0x25b452dc1510305 0x924032801114bb 0x7844f681d10e36 0x1c6c1c381d503a6) (w 0x60a530c02f03a2 0x298e38d802f117a 0x1e32502ca0503a9 0x29962d885b30c0e)) (q (w 0xe041b784c10965 0x25b403283b9140a 0x1e1445e8a6308c6 0x1c6c530878109ca) (w 0x298601789ed03a2 0x2984290857b03a9 0x1552290c02f0e36 0x12cc48484c50ace))) (q (q (w 0x9040d9846d0bda 0x74c1b4839d0486 0x10ac1f4839103aa 0x90e017805f0022) (w 0x120440d88f306dd 0x90c2f7838108da 0x1e144b681510856 0x17c3c0801109ca)) (q (w 0x1c6c017852107d2 0x11c2121c9ed03a2 0x90c0e8842b0226 0x1c6c4f6805f0022) (w 0x21f2290c1d10bde 0x4429081d502a2 0x27b40e8871b00be 0x148452e81d08a43)))) (q (q (q (w 0x281243ec71b0022 0x216a479c6570bde 0x1e142438469094e 0x23cc031824309ca) (w 0x14844f6887d00ca 0x27b4453871b03a2 0x13944534a0590fa 0x29760db8278914f)) (q (w 0xdbc20f848108d1 0x74438d88f30772 0x281403285210486 0x27b443e88a70f0a) (w 0x148615e89708487 0x1c6c0e888bb0485 0x90e220836e83a3 0x21f6240848706dd))) (q (q (w 0xdba453c38908e1 0xe741b748bb8932 0x27b62d9859091e7 0x5f2502c87d08d5) (w 0xf9427e8a618956 0x10ac48543e58302 0xbb445a8a6388e2 0x6041ec83e907ca)) (q (w 0x11bc1db887c87cb 0x139c3c184e50f0a 0x12ca533c3e50f02 0x11b443e8a698792) (w 0xa445e80110856 0x60402f871b14ce 0x139c3c184e50f0a 0x2902533c3e50f02))))) (q (q (q (q (w 0x29060c0871b0052 0x29ae1e484a71409 0x29ac50283c709f9 0x29be22c84fa94db) (w 0x299c5208a6b14da 0x139427387850f06 0x13ea1f2c3e50f02 0x15dc4844a4190fa)) (q (w 0x7dc535c55914cf 0x196439e87e7046a 0x194c3278a370146 0x10343c4807907ca) (w 0x10a40c084fd07a2 0xf942578a4114de 0x29b605283f69483 0x139c3c08621146d))) (q (q (w 0x29061f28a410f06 0x1394215890b0301 0xbb445a878508e2 0x10e45024a6f9482) (w 0xdba538c3cf1172 0xbb423888470872 0x29c653783cf14e2 0xfc41f7865714c5)) (q (w 0x298e1f2878114e2 0x7dc10589f70e79 0x1654140876b0ab6 0x1e343c380790b66) (w 0x27d43c589090eaa 0x10a432b85e90bde 0x21f4502846f0836 0x13943c288530986)))) (q (q (q (w 0xf94325864514c6 0x27343aa49f594de 0x15f43c387890fce 0x296403c8a310132) (w 0x130445c83f107de 0x1e0c45a84e70f02 0x194c3278a6f13ea 0xa742e549f587ca)) (q (w 0x424fbc6070c1e 0xbf401480eb00ba 0x55c25b818305f6 0x1c6c181830f0ed6) (w 0x1e0c273890a9463 0x12a4214842f0306 0xdfc273878094c7 0x12dc23688bd0f06))) (q (q (w 0x27d41ce83e50e36 0x1e2c532861e94df 0xe7c5188a6f14c6 0x130c37f836f073a) (w 0x12e442984c70982 0x27d41f286450c7a 0x292a518c4fd09d2 0x28bc11b4a638982)) (q (w 0x298a517c6530c9e 0x1c6c273878313e6 0x28ba4f9c9f507ca 0xe1c3c387550386) (w 0x28bc4a1817c945f 0x296404c873d0d8a 0x1e041f9802900f2 0xf94518865713e6)))))) (q (q (q (q (q (w 0xa451b494393ea 0x1e0c273878107e6 0x195c4a184f908ba 0x11764fa83e51462) (w 0x23624a1c2790495 0x11741cd8a41079e 0xe24486445d93ea 0x13943c083e50e36)) (q (w 0x117445a89f50f0a 0x11760aa88da87cb 0x13943c0871b12da 0x144a486c3e50f0a) (w 0x27d629889f38386 0x260c3b5827b0601 0x1e1a4b3c64b12ce 0x259c280852b139a))) (q (q (w 0xe9453287890fce 0x744329864f09fe 0x27402e873d0f16 0x16520e8c0790116) (w 0x14ae32586450502 0x118c21481d102fd 0x13041b784e910a6 0x1d5448684c310fa)) (q (w 0xf9438d896d02aa 0x24361e084b683a3 0xf04523496782aa 0x25b40e88966945f) (w 0x25b20e8c3e50e36 0xf0425a4a318e36 0x744532c1551483 0x7461f2871b12da)))) (q (q (q (w 0x181c30581f10a79 0x29c60f6860e94df 0x2432539c20d0499 0x1c6c4b68115117a) (w 0xf940e8846514eb 0x29de1dd83ee83a3 0x1e0c27383bb0f01 0x10dc45c4a7983a2)) (q (w 0xb401283f109f6 0x29e43c08a37095e 0x74445a878309ce 0xe7427f4a3787ca) (w 0xf94072890b07e2 0x130445c84c306de 0x139c3c088b5146e 0x29ee53c81d10f06))) (q (q (w 0x22f40bb802d07e1 0x29f453d84b694fb 0x1c6c51b84c11172 0x139c3c088b507ca) (w 0x74653c81d10f06 0x5dc261889507e1 0x22da1f2c4b7095e 0xe741f2471b880e)) (q (w 0x13f427f84c306de 0xd621f2ca510e36 0x12bc262833704ee 0x22f40d681af0362) (w 0x2a404c814302ae 0xf940c0817d014a 0x102c04c83f087cb 0x252c11488a287e3))))) (q (q (q (q (w 0x160405483f6912b 0x1b6e36d80109147 0x22d61ad829906b1 0x22de0da81b704ee) (w 0x32c139804d018d 0xa4c1ab48b98116 0x25f251bc84d050e 0x27ca528c27d04fe)) (q (w 0xa842e649f38a66 0x22da53dc62914f3 0x192c4f94a7d8af6 0x10e427d49f38c9e) (w 0x6b40084a7f88da 0xcdc11f8358835b 0x103446181810156 0xe8c38d845b0912))) (q (q (w 0x6c427e84fb10fa 0x50c45e84a9035e 0x107c214815502ae 0xc0429587189503) (w 0x69439887350b66 0x4446488890346 0xd5c0f482d68a57 0x8841ad471986b2)) (q (w 0x2a0e38c833712a2 0x17445b82890602 0x14ac006809d0116 0x195c4fb452b82fe) (w 0x2a141d2836e950b 0x131c26284c30a56 0x43c22d84ff09f6 0x107c2158a8102fa)))) (q (q (q (w 0x5fa22dc41b0852 0xe6c1b7452b8116 0x130432b84ff08d2 0x116c261887d0986) (w 0xe8c240836e9503 0x12bc27e84fb078e 0x2a0a22dc45b1502 0x12a427e88b71186)) (q (w 0x5f40ab81430852 0x121c2458489086e 0x244014847108de 0x116c08a81810146) (w 0xf3c27d445b8cae 0xdb425288c389fe 0x97411b4a8186d2 0x3840c04a858d96))) (q (q (w 0x2a26207836e950f 0x1d643d485210f5d 0x1ef2545c6e70f56 0x1ee43ad86e90a42) (w 0x126454584e70f6e 0x2a2427f847306de 0x13042bb857b0156 0x12dc25983c907d6)) (q (w 0x5f40bf80e50212 0x116c003800b02a2 0x13f440d84fa8a43 0x139c43a4a8b86d6) (w 0x5f40128a8d928a 0x148402f8a8b0956 0x126c08b4a8b88b6 0x15dc4f987a8951f))))))) (q (q (q (q (q (q (w 0x195c51b85a90a02 0xbf2548c7590e46 0x21845488a93862e 0x218c09c87af0b9a) (w 0xe9c07d87ab022e 0x243c54784ff116e 0x1c8c04e808b00ba 0x5f401284e7128a)) (q (w 0x10c442d84c5098e 0x14841b58a8b096e 0x27cc3db486188b6 0x28dc2d485010aee) (w 0x1ee43de85cd1526 0xe9c07d886310e2 0x126c43784ff116e 0xdac1b485210cae))) (q (q (w 0x1c9c42d84c5098e 0xd5a431c45b0e86 0x45a438c35b0442 0x274045805d10c6) (w 0x94218886110ea 0x116c290817d096e 0x1d6a430ca8b06d6 0x193c12e82370386)) (q (w 0x16c430f48638ca6 0x1edc43187b89517 0x2443a186cb0aee 0x116c431c8750146) (w 0x21840aa80790a42 0x1ea40e18758951f 0x97411b85771523 0x1d0403c86530c9e)))) (q (q (q (w 0x251404886c90146 0x1eac27381550a42 0x21845478a9389ce 0x13f41d184fa90c3) (w 0x18b254ac4c5151f 0x21c41084a978882 0x2a662ce86030ab2 0x182443881ed04ed)) (q (w 0x218a54dc65706b6 0x216c0aa80790a42 0x298c42d8a9308b6 0x126451c486190c2) (w 0x441b781a5034e 0x10dc21884c50986 0x22dc1f284fd09fe 0xfac1f3809f014a))) (q (q (w 0x195c43085810132 0x1b221f2c52108b6 0x22ca1f3c6cb09ce 0x2a643d48a9b0386) (w 0x4343ac8a830aee 0x194c32589450e46 0x1eda430c8b701fa 0x20c2bb875b139a)) (q (w 0x193c12e886109ce 0x1d0a430c3e70ca6 0x1eaa431c74109ce 0x2182541c7b909ce) (w 0x1c8a430ca830456 0x22fe507810d117e 0x2184507c5b90c59 0x12bc218857b10c6))))) (q (q (q (q (w 0x10341e883c71502 0x50c0ab852106da 0x15e445f84fd09f6 0xf940bf818102aa) (w 0x70c156486188b6 0x1eec4bd875a9527 0x192c27387710f6e 0x1d624bdc0fd0ca6)) (q (w 0x1ebc37387ad1336 0x25ec3d1876f0f62 0x150c43185a70c5a 0x12bc2bb857b0a9a) (w 0xdbc24984370882 0x13ec1d188bf10c2 0x60432b864b09fa 0xf940bf815702aa))) (q (q (w 0x1ea2430c45b0af2 0xa0415681c30aee 0x192c3b787ad0eb2 0x3f40bf81570ca6) (w 0x22fe2bc83e50302 0x25ea4cdc3a509fd 0x55c0c088bf0aee 0x22fe22d83e502fe)) (q (w 0xc3c51b8a8b0b55 0x1c0c3df877112f7 0x191431e84e70e4e 0x50c0ab85210cae) (w 0x12a426284b908b6 0x22fc1f2817f10c2 0x1c044bd87b08e4f 0x22fc39387230ede)))) (q (q (q (w 0x148432b86450c7a 0x12e42bc814302ae 0x5fc43084a9098a 0x15ec43143e587ca) (w 0xf9622d857907ca 0x116e32b853b0c0d 0x1d12290c04706dd 0x45a391c74109ca)) (q (w 0x12dc523872781ca 0x22fe1ce838e90c3 0x11b24bdc40109e5 0x12d2545c4290bda) (w 0x2a6e2668a99876e 0x12cc54ec4450b4d 0xc244404a9f884a 0x191c31b834c9543))) (q (q (w 0x23f62f288fc9547 0x13ba552c57914ed 0x2a9e322863708f6 0x182a554c4c50c61) (w 0x11b2555c60703e2 0x1f5a556c471073a 0x322557c6170852 0x248a558c3cf07ae)) (q (w 0x29a425b49238aee 0x2ace28f890894d3 0x195255ac40d09f9 0xb040914ab78ba2) (w 0x17bc28442c1806a 0x122423645098bda 0x253e330894e9573 0x195255dc6670699)))))) (q (q (q (q (q (w 0x15441804abd8cd6 0x2b060ab84b7157f 0x2b0e2b683fb07bd 0x8e01183a10099) (w 0xdba562c5e70c11 0x22ea563c49b092a 0x11fc2fd48bb8926 0x740264ac98a66)) (q (w 0x11c2565c0cf0196 0x280c1264acd870e 0xfca567c5811407 0x1952568c06300b6) (w 0x1fd43a48ad38ba6 0x2b5e2b0855295ab 0x2640c04ad9876a 0x2b762dd853e95b7))) (q (q (w 0x114a56fc3c10ab5 0x2b8e36e8ae18202 0x1d2a572c08b02f1 0x9cc1ad4ae78cc6) (w 0x2bae298851095d3 0xd5a576c4b909dd 0xdd42294aef865e 0x2bce25f84ee95e3)) (q (w 0x149a57ac6150ca9 0x6cc56e8525005e 0x141c2d385bf0ace 0x14042ad4add86da) (w 0x2be6405874a95ef 0x1fca57dc5790cb1 0x1d2c3fa8afd8a66 0x2bde10f8af695ff)))) (q (q (q (w 0x60a57fcaff0e91 0x150432c4b01813e 0x1442582c5a71607 0x2102583c5710a66) (w 0x140457f4b09841e 0x27c638989f09617 0x27c4586c5430cb1 0x2be657c8748961f)) (q (w 0x5fa588c37507b5 0x1c4c45e4b1380be 0x1cec1a08af4917b 0x11142d68841162b) (w 0x2c6627d8744962f 0x12ca58dc473128e 0x2c5e4318b17117a 0x16fc25980e70b59))) (q (q (w 0x15c458b87510992 0xeec1e087410022 0x2c3c2e785ed0e72 0x1d2438989f10a8e) (w 0x11a4016846c93e3 0x2c5e1ba8740961f 0xa41f74b1d95fe 0xfe42764b1f87e6)) (q (w 0xe2401283f69643 0xdc43f94b23914e 0x2c7c20c809507ee 0xdd45834b258a66) (w 0x177c3a58b250e82 0x12bc2228b04960f 0x11f44e14b05961a 0x2c9e0ab8b14964b))))) (q (q (q (q (w 0x218c3a485710ea2 0x12bc25983bb0e82 0x1ce42e785bf088a 0x4340be4b298bda) (w 0x2cb6157835a9657 0x1fd45838af70acd 0x12bc50484c10e92 0x17b43a1865706da)) (q (w 0x27c458285e50e9e 0x2c1e23984fa95ef 0xa1c50581b70acd 0x1d1426084b302ae) (w 0xdb4389874b0fd6 0x1d0c3a083750b5a 0x2cac5714a0b8bda 0x251c58a873902ae))) (q (q (w 0x2b8e3a187390b9e 0x2c562608b270965 0xebc2a383bb1415 0x1c5828b2915ee) (w 0x24724f8c74913e2 0x111454f84af00c6 0x15dc56e85a70b5e 0x1c4c4f885070bd6)) (q (w 0x19a445d8744923b 0x169c283874b14de 0x2b9c3a785e50b76 0x11a248ec36d123a) (w 0x18724f8cb0f0722 0x2c7c1c94a0b8b62 0x11cc276439387de 0x29ba57bca6f15bb)))) (q (q (q (w 0xf2c2574b058912 0x24741b78b2987aa 0x2cae1fd84ec923b 0x1d2c334859f15ed) (w 0x282e3348a0a95ef 0x19642a08af70b51 0x2bec3a083fb1416 0x15763a5891d0aba)) (q (w 0x29ba505c30b05cd 0xdd42274af78876 0x2cc6271844e965f 0x1a9c307850515d5) (w 0x1a540dc86a3059e 0x29bc36e83670b7a 0x11cc23b847b08ea 0x15e43a083751662))) (q (q (w 0x1d1c38987110e7e 0x177c48e841b0b0e 0x157234ac7f50e92 0x8440a686f9097e) (w 0x1c4c2ce855b00c2 0x1a541ea84b509c6 0x1d441e583c30aca 0x1d0c212836f0ac2)) (q (w 0x29bc3a2891d0852 0x1d041ba8b3108e6 0xf0c2b286950726 0x1d242ef83d10796) (w 0x106c3a284290e86 0x157648e842506de 0x185434ac1570e75 0xf541e584b50aba))))))))) (q (q (q (q (q (q (q (q (w 0x10941b785610ea2 0x15e41c9455d923a 0x251c597874115d7 0x138c1e583d10aba) (w 0x10943a1836f0bbe 0x247420d87450852 0xf4427c455d8e92 0x1084244836f07aa)) (q (w 0x2cce239844e9663 0x106c1ea83d109f2 0x2cd62bc88630e86 0x2bde1b788bb15ed) (w 0x177c2bc8b171669 0x218c5974b178e86 0x2c5c1c98741166b 0xf541e884f908e6))) (q (q (w 0x177c20d8af70796 0x24742ae8b310e86 0x16c44054af78e92 0x10a459a8742962f) (w 0x15e427c874108e6 0x1d3c2e9891d0836 0x113a598c3d107aa 0x196259ac3750ba6)) (q (w 0x1d2457b855d1662 0x2bde212836e8abb 0x19622aec91d0aba 0x15762ae8b318aee) (w 0x14e429381e30c1d 0x1a463488366966f 0x1494293802f071d 0x2cee1c5852e9673)))) (q (q (q (w 0x205e29288170a5d 0x1d044318b1b1669 0xf2c1ea83d10726 0x2bdc3a787430e92) (w 0x17ac48e86570836 0x15762ae85e50bda 0x24761fd8add13e1 0x13ba58dc4b909d9)) (q (w 0x137c37c8b358312 0x1a5259eca0f0972 0x1c8c48e46958682 0x12bc25c8afb0e82) (w 0x1d2c1b784e9076e 0x122457d89f0923b 0x283a48ec91d0e8a 0x19a43a887451142))) (q (q (w 0x2c9c5344b3f8cba 0x177c3fa836f09c6 0x2c9e39c87490e86 0x1c6c5a0c3b50725) (w 0x19525a1c36f0af2 0xedc5264b458fea 0xdbc5938745149b 0x15743a58b3f123a)) (q (w 0x2c9e4688a0e923b 0x24762ae891d0ea2 0x2cfe1fd866309d9 0x2cfc25c83b7095d) (w 0x1d0439189f108e6 0x1d2c1b7874515f6 0x1b72391c91d0e9e 0xa5c2e64b47857e))))) (q (q (q (q (w 0x1d3a5a4c5a70b5e 0x29343914b4b95fe 0x2c84575472386de 0x1fce1ba87f29643) (w 0x1d044318947167d 0xf3c2618aeb0e8a 0x1c8c1db84af0972 0x24743a7874b06de)) (q (w 0x174c33185f48e47 0x42c36e491d8a66 0x42e239847f08da 0x60409e80910021) (w 0x1be435f813f12da 0x1c4c0c7819710da 0x10fc257496d8896 0x12da59fc54d14de))) (q (q (w 0xdd43f54b4d82b6 0xebc1dd8741169f 0x169c59f865896a3 0x1d2a59fc7230b76) (w 0x1d0c1ba8b538fd6 0xebc1dd874113e2 0x11142208749095e 0x2c2c2a94b558e46)) (q (w 0x11045aa8b189617 0x12ba58cc723088a 0x10fc2d386590a9a 0x1cea391cb190e46) (w 0x14cc3f94b558682 0x1d044f8874b0e86 0x1d3c3a485690af2 0x2c642d38501167e)))) (q (q (q (w 0x13ba391c6590e46 0x13043a247f3831a 0x2c663a184e3102a 0x16fc59fc4d30c59) (w 0x1ce42e78b1496af 0x15c42ae8b3f0ea2 0x2c563a487230e82 0x2cfe27e843f09fd)) (q (w 0x2c545acc4c11029 0x213c1778210962b 0x15542a985ad00ca 0xbea5adc62f0cae) (w 0x12da5aec1410632 0x17945a54b5196a2 0x1d242f6874306ea 0x1d4457180109697))) (q (q (w 0x16b45ad897301ce 0x1c4c1ba8b4b0a02 0x17943a58b510fea 0x1c4e3a485ed0e86) (w 0x20541dd84b91641 0x251c2ae87130e82 0x17b42f28b150e8a 0x39c50947138e46)) (q (w 0x2c1c1e48b0a95c7 0x2c1e3a4874106ea 0x2c72585c8a10c59 0x12bc28083cf15d6) (w 0x1d0c3a483b70aa6 0x195c2ae871306de 0x1c8c2f2874f0bda 0x218c58c8b428e27)))))) (q (q (q (q (q (w 0x111427d4b1585da 0x2c1c4054b1d8882 0x1d2c58e836f1686 0x17943a787430e92) (w 0x17b458a87130b62 0x202e39186570aba 0x1d144a38b170e95 0x1d3c3a487131016)) (q (w 0x1c8c2f68b150bca 0x1c8c2f2874f15ce 0x1c8e2f586588e27 0x1c4e389880b8aee) (w 0x1952583c38708d1 0x16c0c04b158cba 0x1a5439c4b1782fa 0x2c862ef8b2e963b))) (q (q (w 0xd425a5c37107c1 0x2ccc4614b5b856e 0x218c1b783750bbe 0x106c21484250e86) (w 0x15e43a087490e26 0x860f280209667 0x73a06ec0dd0529 0x6840ea41cf8342)) (q (w 0xa260d2828883ab 0x74a108c1a30421 0x69414341d38342 0xa560d2884c850f) (w 0x2882426c3471465 0x69c4f44a21813e 0x28ce2228a7a93d3 0x2b32284c1a70a11)))) (q (q (q (w 0xd1434a4a7b8bde 0xec61b083b08d2b 0x16da0cdc19b03f9 0xd8c20e41fd8a1a) (w 0x6660cc81c4883b 0x14120e2c19f0a05 0x16044014503833e 0x143604e8a728a0b)) (q (w 0x210a2dbc6691069 0x238447848038676 0x210e4d68a06906b 0x265a470c7351251) (w 0x69451b48f1813e 0x25ee334897a9253 0x11324cbc5e7166d 0x17744c1444d8baa))) (q (q (w 0x26b626a84fa9307 0x114a503c3410559 0x13942794a3789c6 0x2cde33484ec959b) (w 0x2b225afc56b0a21 0x11ec5704ac98cca 0x2d862f1865495c3 0xa33ac6750005)) (q (w 0x19cc00146778cee 0x19ce33f81aa8007 0x6aa33fc6810355 0x1a4c1b341ab8d06) (w 0x1a0635b861886cf 0x1a9230cc6b10c31 0x1acc33e46838d66 0x1a2635986888cfb))))) (q (q (q (q (w 0x1a7230cc6b30c31 0x1ad400146938d6a 0x19fe35a867e8007 0xd9a348c6af0d21) (w 0x1a8c33d43678d56 0x19d635186748cf7 0x19da345c68d0d15 0x68400846778d1a)) (q (w 0x6c60d880108343 0x420d3c1a70021 0x69400841a38346 0x6be0d78010834b) (w 0x42346c71f0021 0x1cc4008469d8e56 0x1a9639680108d47 0x42355c6f70021))) (q (q (w 0x1af400846af8e6a 0x2600481b88023 0x6e2006c00d0371 0xd940e2400f801e) (w 0x7161b285028373 0x7120dcc50b0371 0x15ec28641c58a16 0x143633088028a07)) (q (w 0x2b0a358c5d71025 0x174c56446b389ca 0x1ade2f18ae08d6b 0x196235ecaf70e25) (w 0xedc2a946f79666 0x1af437b86570b42 0x1bde40587130aba 0x69238fc3410e71)))) (q (q (q (w 0x45a395c00d0012 0x21341a7472d804a 0x1cd62f086548e63 0x1142401c30b1101) (w 0x10e454e48138202 0x16a421d85ae953b 0x2b262be86589587 0xd32570c37107b5)) (q (w 0x50417d4af7857e 0x1f9c49e834e9667 0xa40168180927b 0x5fc02a816e96c7) (w 0xcac1ac4b65827e 0x36414f80f896cf 0x2da60be816f02e6 0x25025b5c4d91569))) (q (q (w 0x2db6006800f0012 0xf7a5b7c5d70ca9 0x130c27e4b71875e 0x2dd60a6873a96e7) (w 0x253c1a686f90616 0x61c0a186f896ef 0x2dde15f8b7716f3 0x2dee50783d109f9)) (q (w 0x2df6127830306b1 0x2db2582c5e91609 0x2cb25bfc2c50596 0x1c7c39d4b2d849e) (w 0x2e0641a83568e3f 0x159a5c1c43b0c61 0x154c5c2c55b043e 0x2e262b68654970f))))))) (q (q (q (q (q (q (w 0xd425c5c0270341 0x212c3a44b8d8322 0x2cbe59787489097 0x6025c7c8d909f5) (w 0x2c742594b918122 0x23641b78b8f086e 0x2e5620d844e9727 0x11b458780e11281)) (q (w 0x297e1dd8a5e972f 0x12cc07080631281 0x2e662368b0f095e 0x12b45688b1f1281) (w 0x184c5b787389737 0x2e7630b865496df 0x1d44554831b0e76 0x1d2c2b685d116de))) (q (q (w 0xc0c5bc834c96df 0xafc5bb87511552 0x2ddc5b7873c96ef 0x1b7440a84b30e82) (w 0x2e3c21b84950882 0x1d3c46c836f1726 0x25025b7c6f70e9a 0x218a5bbc7290222)) (q (w 0x13ec24084371632 0x236646c836f16de 0x1e458cc0fd0301 0xd5c110827696df) (w 0x2dbc2294b7986b6 0x2e243a54b6f87c2 0x23642498b8e9727 0x176432a48d986de)))) (q (q (q (w 0x173c2f38b44971f 0x2e7e2e1862c968b 0x17225c3c3bb170d 0x4a40b74ba18542) (w 0xa42384ba382fa 0x18b45d08632974b 0x2e9e595874a9743 0xdba5d4c10f08d9)) (q (w 0x2a5a5d5c4dd09be 0x2eb65d08a97887e 0x25b60ca896d0db9 0x2db25d7c3810a49) (w 0x2ece1648bb18586 0x201a5dac10f08dd 0x141c5a448078aee 0x141c2a94bb78bd6))) (q (q (w 0x169a5ddc5771773 0x2ef62f685bf0842 0x19da5dfc5c10b51 0xf841ed8051002a) (w 0x114c06a841c802b 0x543504bc1889e 0x113c22980d5083a 0x1c4c1cb8366802b)) (q (w 0x113c5e0841b0d3e 0x3563a6873f0e8e 0x2db21b3c1430965 0xd6c1cbc32904e6) (w 0x1cf435f88a506ae 0xec234fc18f031a 0x1a861f083db00a2 0x1a7c39e8bb30db9))))) (q (q (q (q (w 0x1ce234fc18f0312 0xdc42374bc18bae 0x10a42f68b989787 0x2f161db86bc9733) (w 0x2f1e523814b09c1 0xe0440383a908d1 0xdac5e34bc98e26 0x10a438983c106d2)) (q (w 0x2f2e10d8210978f 0x1be25bbcb7708d5 0x52c5234bcd8d3e 0x1d3c5e08b92979f) (w 0x24360ad890c9783 0x29025e8c6170e76 0xa5c2e44a4182b6 0x2f561fd874a97a7))) (q (q (w 0x5fc0be80251281 0x2dc25ebc15711f6 0x55c0c184b500f2 0x1cf42d88a2c96e3) (w 0x2f5c36e81951386 0x2c6c3208a4109e6 0x251c3a7873917aa 0x185c39d86130ea2)) (q (w 0x159a58dcbc10e9a 0x156c2ae821f06d2 0x2f5e2bb85071772 0x149a58dc80b1635) (w 0x13ca5ecc52f073e 0x55c25a4bdb87f6 0x2f7e18d82fc97bb 0x2f86318859f05f5)))) (q (q (q (w 0xdd425783af16a5 0xdac2e64b538e92 0x1d0c58d8b5297c7 0x2f9625c8ba696a7) (w 0xdd45ca894716a6 0x2f043208b1b0e92 0x2cc258dc9470e86 0x2f342794b538bde)) (q (w 0x2be42d88631064a 0x1d2c1fd8ba10ac6 0x26f420f8b530e9e 0x184c3a886170e76) (w 0x2be65e08b1b0e9a 0x25040888ae108d5 0x12cc2578159075e 0x2b86520874b07f6))) (q (q (w 0x2f362f7838d08dd 0xa225b8c64316e1 0x2fa617e8be78526 0xfec5b84beb8602) (w 0x4443a686170e76 0x1b74570842b1282 0x1d2c57c847308fe 0x1d3430b873b1482)) (q (w 0x2c6c5e086430e9e 0x38408a894095c3 0x17b4389839d08e2 0x2dc6178863295f3) (w 0x12cc257806315f1 0x2c6c57084291732 0x11b408786dc95c3 0xfec276847308fe)))))) (q (q (q (q (q (w 0x1d3421485ed0e96 0x1faa57cc4b90c2e 0x25040ac84b7075e 0x1b745bb83710706) (w 0x2f445d3847308fe 0x21b436e4b778e96 0x2ddc2548be508fe 0x184c3a888d1099a)) (q (w 0x1cec25c844b0e9a 0x2f0458d8ae115f2 0x21041804b778e9e 0xaf435a4be58706) (w 0x11a424786dd17db 0x2d242808aff06e2 0x1c4c5e4836b0e92 0x17b4214874f0e72))) (q (q (w 0x2b742344aff8e96 0x2b761fd85ed0972 0x56c52383af0fd1 0xe0c5d3810b1282) (w 0x2bfc4688add06e2 0x10a42f6874b07f6 0x12e457c873b16ee 0x2c6c5e0874f15c2)) (q (w 0x12d407484308217 0x130c1db8a4d0fd3 0x24f439e4add86da 0x1afc37c873d0316) (w 0x2b862f58806927b 0x8142b34af98e92 0x2c6e41c8b9295ff 0x2dde5eb84a7176d)))) (q (q (q (w 0x24f25d3c4730bf5 0x2d1c5d3493d881e 0x14cc49e84ff0936 0x2a3c2638b770e92) (w 0x1d2c37b836b0e9e 0x212c3a5493d8e7a 0x2bfc2a9484b8e9e 0x20e449e4aff8ab6)) (q (w 0x1d4458d86130e9a 0x4e249ec10b0e8a 0x24d61ab8137126a 0x2d1e18b820505f9) (w 0x2dba5d3cbb31269 0x2d1c5d386dd08fa 0x13fc1fc83a702ae 0x42c3a28a8f0e9e))) (q (q (w 0x212c15e873896df 0x11cc24d86dd0e9e 0x2ddc3a4837516de 0x20e43a1893d151e) (w 0xdac30a873b0c86 0x2c6c309874d0dee 0x20e608587450ea2 0x1d342e886131725)) (q (w 0x1f8a425c7510e9e 0x17b43f1c4ff0736 0x212c37b893d890e 0x20e608587451072) (w 0x23641e8836d1741 0x20e42628a8f09fa 0x20e2425c10b0e8a 0x1d1442586f7152a))))) (q (q (q (q (w 0x36407d410b8216 0x2db241cc1370272 0x12fc278484b8646 0x2dbe09d82e89637) (w 0x2cc25bbc5e70cb1 0x132c1b74b938bce 0x25a42ad44cf899e 0x4545e649698aa6)) (q (w 0x2f0608a846e9767 0x2e225e6c3fb09e1 0x1d2c5c987490bb2 0x1a3a5f7c74d0216) (w 0xf1434bc6a10d2e 0x15c45a7847706ea 0x5fa1e2c43507f6 0xbc0e7443580f2))) (q (q (w 0x1cf25f8c5270a4a 0x1a7e34f818f114a 0xa4c5f9c0eb0511 0x19642a782fd0602) (w 0x17a4588874297eb 0x12d41d78bd517ea 0x2e4c3a481570966 0x2e545a84b118216)) (q (w 0x44c4a04bf586ea 0x2f465e88b0f08da 0x60c23780791695 0x2fde31582fc9697) (w 0x4544a0820f0ab2 0x2f44253842b1696 0x55c30987510c86 0x10c25a5c6170e76)))) (q (q (q (w 0x12dc36e81830212 0xf841d7847b00f2 0x1d0c1ba8b4f17ea 0x2f442468b4a97a3) (w 0x55c32086430e96 0x1cec5c989090e92 0x23445ea84c90c2e 0x2d2e3a686130ea2)) (q (w 0x2d2c2f48bd10e95 0x1d240ab86410c86 0x132430b873b1726 0x1d34309875117aa) (w 0x190c30b873b1622 0x1d143a6810b17de 0x1234241836e9623 0x2f4603082109697))) (q (q (w 0x2fbe2a9855b0aca 0x2ebe2f38537175d 0x2fd625d847509d9 0x2fe6292839d1671) (w 0x125e24f849706dd 0x27da5fdc2cd06b5 0xf3c3f74bfd888a 0x14dc4fb47ef887e)) (q (w 0x1fa63f484ae97ff 0x18ca600c29916d9 0xdba4a4c5631292 0x183a601c6330ac2) (w 0x51c2594c05859a 0x2b5e1db8ad6980f 0x30262b183230c65 0x302e2e2831f0c61)))))))) (q (q (q (q (q (q (q (w 0xb3c36e86b70e71 0x303e1d78b4e981b 0x158431982f30ab1 0xa22608c3b71536) (w 0x304e17c82fd01ce 0x30345b64c158c4e 0x30445338658981b 0x305e1d289f694cf)) (q (w 0x13ec5884c1986d6 0x2ffe2f38bfe9837 0x1d242b88b8f0e99 0x130426188d917fe) (w 0x2e3e0858b111836 0x2e3c5ffc4c509f5 0x2ffc3a84b8f9622 0x2c443a68b8f0c26))) (q (q (w 0x22ec2448adc971f 0x2c460858b11171e 0x18ca5c7c2a10b95 0x13c260dc5630666) (w 0xdb446c4c1d832e 0xccc5b64c1f86d6 0x115c3894c218662 0x141c2bb839d17f2)) (q (w 0xe7c2344807900e 0x309621487131847 0x2f1629b8bc517ad 0x2f243a485e10e71) (w 0x179432c4bc98852 0x309e21785ae97af 0x177c3a4857717ad 0x42c2f28bc90e86)))) (q (q (q (w 0x15745934bc99622 0x30ae11486309853 0x1be4196818f0e79 0x30b614c8c2116da) (w 0x2d2a617c4cd141d 0xdba618c4291652 0x308c4684c33879e 0x1c4a611cb990852)) (q (w 0x2c440858429091a 0xedc5dd8b2e986b 0x1c4c2ae86bd0836 0x2c442398bc90752) (w 0x2d422aecc350e86 0x185439d8b9502ae 0x11cc5e487451712 0x1574403874906ea))) (q (q (w 0xf64588810b0bca 0x16aa2aecc350e86 0x1d2a597c5bd0506 0x2fd400a455d8aba) (w 0x15762ae8750802b 0x12442b08b3d0db9 0x42c23987451696 0x303259ecb110aba)) (q (w 0x283c31885630532 0x1d241ba84ed0972 0xea45ea8609100e 0xf6459e87431852) (w 0x16e423987450bca 0x1576588855d0216 0x201e5a58c31185d 0x2be259ecbc90ca9))))) (q (q (q (q (w 0x2f5a57cc37106ea 0x42c59e8b518ad2 0x11dc3484b959622 0x2be435080d50d32) (w 0x1a862c3873f0e8e 0x2be435084eb01a9 0x65c04440d58b0e 0x1454278867b002e)) (q (w 0x1445af81c50d4e 0xdd41fd8b4f07c2 0x16c44cc8622802f 0x157c39e82cd0c16) (w 0x11ec36e8697002e 0xdd4595847708ea 0x1d1c1fd8bc50e92 0x2d443a885870e7e))) (q (q (w 0x179461287430a62 0xdd41e28014802f 0x2f141fd80170e92 0x1d1c61287430e96) (w 0x17942c387110e7e 0x2f9200ac75116a2 0x210452385af0aa2 0x2c3c3898469172e)) (q (w 0x5e5cc8429178e 0x5fa028c0730189 0x63c37c8089829a 0xfec1f0807909e2) (w 0x11ec36e8c050e7a 0x1d0c5a88af91656 0x1d4430a873b002e 0x1d145e48b95002a)))) (q (q (q (w 0x42c58885e50aba 0x2d4406a40178e96 0x2e643a184bd0976 0x543a880170972) (w 0x42c3a28bc90aba 0x30b41a640159622 0x13c200bc2af0606 0x18c426886f9031e)) (q (w 0x1b74166873d002e 0x308c3a184ed08f6 0x182c555874507f6 0x17942ae85b90c0e) (w 0x5e08580151622 0x1d2a06ac2991095 0x8a46004017802e 0x5c25c8a0f0c62))) (q (q (w 0x542dc8aab0c16 0x42c58885e50aba 0x1bdc24c899a802b 0x5e08580151622) (w 0xf162838577175d 0x1f8a23ac56d1679 0x11de37b84990bca 0xf8425dc07912ed)) (q (w 0x1cec23b874315f2 0x42c00a856d0c2a 0x2c4400b875108ea 0x5c1fc84fe802f) (w 0x5458886f70932 0x13e200bc74b0216 0x16e430383a5098a 0x2c4437b84990bca)))))) (q (q (q (q (q (w 0x5600b80150216 0x1d0200bc09902fd 0x1fa2085c01515f6 0x11d65c3896906da) (w 0x2cda23bc1ed0a79 0x50c00b44eb87f2 0x64c37c86bf0abb 0xe741c9455f8312)) (q (w 0x10dc40a462387de 0x1a5e1d987e88cf7 0x842350c3b506dd 0x170c5374711843e) (w 0x23c4a0471386d6 0x24242a9408f812a 0x1f8e2b1862e8e8f 0x212e222843b1029))) (q (q (w 0x1a5a409c47b1025 0x2e7c1b7499b86da 0x6342784af991a2 0x11d61dd84749623) (w 0x3ac17d862b170d 0x1fa41088159096e 0xda41b5805d1282 0x87c1c983f3163e)) (q (w 0x2cae1dd855b0aa6 0x2dfc59ec31b06ad 0x170c179863096a3 0x2e56468836f096a) (w 0x2e542048c1d0d7d 0x185c39d8b510e7a 0x17a43a68475168a 0xf441fc855b043e)))) (q (q (q (w 0x543a083bb0aa6 0x12d25a2c65713d2 0x2d145954b51899e 0x179c32b80150e82) (w 0x1d1408589e90bd2 0x2d160848a209657 0x2e561b785611741 0x156c5cbc05d07e5)) (q (w 0x19ea5ccc579077e 0xdf41f7467b887e 0x20542158a20973f 0x8444c28940975f) (w 0x156c10f8b99163e 0x2e662bc83bb0aa6 0x205425a80e91735 0x23b25cdc3bb0af2))) (q (q (w 0x9c41cb48ed8b66 0x2ada1cbc35b06ae 0x13ac5cc4bc58fea 0x1d1400a87410e96) (w 0x19e2275c10b0a12 0x2f1212fc25f04c6 0xc6c5c042638bde 0x158c278896d0e7a)) (q (w 0xeec5cc855307f2 0x184c30b87510e76 0x195c00a874104c6 0x13ac23f86dd0a12) (w 0x2cac3a7874d0e8a 0x6fc28942638216 0xc6c17c41bf8a6a 0x13b42c1861c89d7))))) (q (q (q (q (w 0x3f451145358b66 0xeec1f7837108a6 0x13b41fc86570e82 0x1d3c3a685d1002a) (w 0x98c4a387430216 0x26ca131c7451656 0x295a1cbc2af072e 0x10bc04745838792)) (q (w 0x100425b83f30d7e 0x1cec276815707f2 0x15e41dd8ad50c2a 0x18763a580150e82) (w 0xd5c1ac82711069 0xe7c1f748358636 0x26ce1df83f292db 0x2b562bc808f1282))) (q (q (w 0x1084595c5bb0b4d 0xfd41bf8ad49703 0x2b562bc808f0812 0x2e662178159096d) (w 0x23c1b783b51001 0x128a047c57915aa 0xed41f74801886e 0x2b56216846c87df)) (q (w 0x2bae1b483b515d5 0x12861b4836d0941 0xfdc5e2c06302fd 0x2f261498286978f) (w 0x1d425eac2850601 0x17944a3874f0c3a 0x98c08585eb0bda 0xe5c2fd461d8e8a)))) (q (q (q (w 0x251c2e784010d7e 0x1d243a585330bda 0x2cdc2f2874f0bd6 0x17942f689470e96) (w 0x1d14131810b0c3a 0x98e1388bb08217 0x12a1cbc27b0b2d 0x209c5cd461d817a)) (q (w 0x1d043a2810b0972 0xe2c1fb4b37802a 0x2ec621384b29737 0x2f9622880fd02f9) (w 0x12e40a183bb0969 0x42c3a884bf0df2 0x300600a87410e8a 0x2c1a603c42f180d))) (q (q (w 0xe1c2f7846f01ca 0x14e4167860e981b 0x2ebc1fb4c1d8bce 0x15f408584b90776) (w 0x308e00a8741070e 0xfd2510c1511441 0x288445e838b104e 0x106c259857d0e8a)) (q (w 0x543a0810b0972 0x1d045108be4917b 0x543a0857d07ea 0x1d3461187430bb6) (w 0x1d0c2ed8821117a 0x209c45e874d1846 0x179c56448218e8a 0x1d146118821128e))))))) (q (q (q (q (q (q (w 0x27aa410c0150e82 0x212c506808f175e 0x3a410882f30c62 0x196425a855b12e6) (w 0x20541dd8ad71292 0x300400a87410972 0x23e08588211212 0x23a179c3d106dd)) (q (w 0x23e00a87410af2 0x42c25c84291029 0x208600a8741011e 0xcd2413c5eb1591) (w 0xb1c16680d50452 0x182c36e86311842 0x17942dc8a0f1556 0x1d0c239894708f6))) (q (q (w 0x30040478821166e 0x23e08584b90e8a 0x50c4ca8b4502f9 0x1b7206ac55f0dba) (w 0x20245da426384c6 0x208609e817a8abf 0x1d0434f80d50df1 0x42c25c8745002a)) (q (w 0x13f2047cc01011e 0xe7453b40d5898e 0x307c38d84c311b2 0x13f400a8741011e) (w 0x1d040478c1f0e36 0x130c34b410b802a 0x1c6c08584fe8d2f 0x543a0808f183e)))) (q (q (q (w 0x122426187e8811f 0xdec234410b9176 0x15e4047469f8852 0x2e5200ac0150e82) (w 0x131427e408f9142 0x23662e2860a917b 0x22824a4c44506dd 0x25ce27f84fd0932)) (q (w 0xaa24f5c5c10c61 0x17a432c4a0d81fa 0x2cde334874a9443 0x19743a54b45802a) (w 0x2ebe0758430972b 0x1d145ca88bd0ea1 0x1fa25dac015168a 0x22ec2448493078e))) (q (q (w 0x2f94573874e97cb 0x13145da83a30dee 0x2d143a28b950ea2 0x100c45d4ae7802a) (w 0x2cde59b8744968b 0x1d425dac4c109f5 0x183a5cac015172a 0x2cdc00a4be58596)) (q (w 0x2b9c5ff8b94802b 0xa741ab4015802a 0xd5c2228b8e966f 0x5540bf4b958c16) (w 0x1c7a60fc08b1803 0x308e5b68c21862a 0x1fca2e5c4410b95 0x1c7c18c86f9097e))))) (q (q (q (q (w 0x1be23f9c2730d7e 0x1fcc5b64c25831a 0x1d4431f835b0442 0x1fce00a8c2108e6) (w 0x1be4610c3190e3d 0x1d143f983569853 0x9c42db86be8fe7 0xb3418b86dd06b2)) (q (w 0x543f9871f16fe 0x1fce23987450e96 0x12fc35f840109d9 0xc645b686f904e6) (w 0x1ce41a0873b062a 0xd6c11080150c7e 0x30b63a2835708e6 0x144a617c5070b51))) (q (q (w 0x30b43a54c318a02 0x12e40968174985b 0x10042db84ed0dba 0x2db413882230d7e) (w 0xd045ae873a986b 0x18fc61a82910e72 0x541ac81e908e6 0x193431f85fa986b)) (q (w 0x30de1578473002a 0x6340c482630d7d 0x30d437c84bf09de 0x5431f835903d2) (w 0x18fc476426388e6 0x14cc4058748986b 0x12fc61a874d186e 0x98c1818c210df2)))) (q (q (q (w 0x1fcc3a78c2d002a 0x98e3a287510e96 0x308a1e6c3cd00e9 0xd6c110861103da) (w 0x9cc611474986ae 0x18fc27684010d7e 0x541ab835b0442 0x308e25f8c288fe7)) (q (w 0x1c7c27883191849 0x2db413986bf0802 0x88431f87490542 0x1d2600a835706b6) (w 0x6040f580bd16f1 0x11fc36e810f026e 0x1fcc3a4874f128e 0x541ad83571846))) (q (q (w 0x18fc27740bd8e96 0x1d1405e87508e93 0x2dd437c40bd84c6 0x1b7439c81890682) (w 0x9c40bf8b6d0586 0x10043a086bf0132 0x7a427784ed07f6 0x1fce00a863f06b2)) (q (w 0x2dd638f831716fd 0x2645b682270195 0x1afc36e87410592 0x6340c483f907f6) (w 0x308437c84ef09da 0x18fc3f983530532 0x88c0b947f3802a 0x9da58ecb7f163a)))))) (q (q (q (q (w 0x26540b982230172 0x1be41ac81e90286 0x1fcc25c84bf1846 0x13c23f9c74b002a) (w 0x1b7435f84010326 0x18fc5bf82cd04e2 0x10f407d4c21802a 0xa400e846b0262)) (q (w 0x6040a081531282 0x1cec087886d11f6 0x1b7416187390682 0x1d3c4a3847f08f2) (w 0x12fc58e86f890db 0x2dd41ac8c210972 0x1d2c00a87f310da 0x98c3a28751017a))) (q (q (w 0xac07281a0817b 0x1d2e56085ae84c7 0x23223f9caed0969 0x55c3a9486d827a) (w 0x1d4a58ec61515db 0x2ca610c6fb1542 0x16dc36f406980d2 0x11c41f484b69847)) (q (w 0xafc3b343e98856 0x30a608786de984b 0x30a2616c20b0601 0x13a43b388d308fe) (w 0x30de283855a9853 0x207261cc26f0495 0x229c1c4846f086e 0x21b609f886c8713)))) (w 0x30ee23d84e309e5 0x1d6a61ec20f0601 0x42408986df08f6 0x3106132834e987f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,95663820357678),(11,13892796561),(16,109962371203209),(17,109412682498185),(40,6494033123002691993736),(52,24180287482403236169760779),(68,12550643854),(71,9335169527060629192904),(94,9298167925580694798382),(106,15101198493),(110,116560246309013),(133,9187568543526802849994),(178,954867036932235413),(179,121508115734677),(181,121508719665298),(204,10847144907794660253702),(205,1342104577746755594),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(220,23757373539),(223,36574359970396518425747497),(226,23757471843),(231,95668787273862),(232,12885680192),(233,126455112851590),(234,126455515504774),(254,13724936103172250435636),(256,8781442908839042203787),(264,837765199746654346),(289,134704738697416),(303,123616834470152191827386402),(305,116009685147786),(323,102266662445202),(324,133052988022930),(330,102266997989522),(352,36573252854964684002082833),(362,1112523810752897176),(374,16577724511),(377,130306356682952),(435,14765670557),(452,74357719524866509396623495),(457,71939572733229025648525512),(459,6604483882421463040082),(472,181424519471114),(482,1121529913381937353),(486,914325292021031050),(498,131406740594783),(499,963883579619401744),(500,74356870938581184680190095),(503,1071971074416681158),(504,1013423729169449105),(526,1522279351851835410),(538,1261583),(550,309521584070567438007627341874),(557,9187577558422571786409),(558,1695883),(560,76473671750585440714416270),(570,9298249015116489736399),(571,128108541313201),(587,136903761952921),(592,1117015867454570701),(605,1531919),(615,14832697501),(629,1139516821147631786),(634,38690090776633718060875801),(641,11745411211),(642,932357836364963985),(644,16577749207),(646,562985691509096496),(656,954875282531164297),(661,10335953035),(666,174245343525708220499559552772610842132568),(686,13892821137),(687,1108003719524958361),(705,121510599155912),(731,4169401061505165893649),(741,1135041812513890484),(780,1751968433023369274),(782,7379494858986439647366),(784,13892763783),(785,71939572746743123132670154),(823,14351864145614343323654),(824,71939572733228475556675718),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,14564368591),(830,3186967),(831,14499591230488700059682),(832,1837536825943408698),(833,3187043),(834,11745312907),(836,3186987),(837,3350827),(838,80273610948675),(839,14315123807345938333762),(840,14647165200672710262850),(841,3219795),(842,95667914006583),(843,8929237559253554290893),(846,1035908187906162790),(847,9076892577736236327113),(848,116562125742280),(849,1089951383434608754),(850,80273610948720),(853,702641815480746012),(855,1116972981198831736),(856,544971292731129894),(857,508960089509019662),(858,4464621029226963206169),(859,3579091736498079719449),(862,1094486873060261934),(877,684627416971264024),(891,1094498417932353582),(904,1067455377946534026),(905,9335174032859615396053),(907,1008886590477164598),(908,1116998823077904536),(909,123709286916303),(911,102266258841646),(913,16309403879),(915,963886328935800966),(916,7933045819780329840787),(917,810746350761476242),(918,963853893275631759),(920,52593586392026088043151392),(922,38690127728674708889518135),(923,1135006073687965820),(931,1090001967546941642),(932,3579091739248066813984),(933,1108019113090310322),(1009,139104597016749),(1010,8264925050529462878257),(1011,864786795631353905),(1012,1089992070465749194),(1013,508960089509019718),(1014,126457662546031),(1015,14832836817),(1016,1071970524325290126),(1017,61056436064227560790884384),(1018,15436464239),(1019,38688024583651682209234961),(1020,35667370426252419142180911),(1021,9150621011627119288416),(1022,9150621011629736509529),(1023,1117015863091658841),(1024,8265118743802924302488),(1025,4722929468561154244640),(1026,38689795484596856347164689),(1027,1139547611231625431),(1028,119311441690777),(1029,1990887),(1030,11677474879),(1031,38690090632502035163119641),(1032,38690127764709004070862910),(1033,35666890770368059538858009),(1034,14765670607),(1035,74962477686174994006606022),(1036,67706118485021866007650355),(1037,119311240405195),(1038,8781627576767011668110),(1039,116562259992721),(1040,86321730314382),(1041,1071959527396786318),(1042,33249260347934903160397866),(1043,16309346511),(1044,9039999101684854522058),(1045,38689795484596856347287584),(1046,702623118883528763),(1047,10134642830),(1048,1204366),(1049,10268819591),(1050,9334921798839721664636),(1051,12482781247),(1052,65289816507438526236926088),(1053,16644751479),(1054,16644882551),(1055,38690090776634818042658848),(1056,1094477525801844870),(1057,9113727496545490886798),(1058,34156212980577554080808998),(1059,1108003719860527254),(1060,36574359983911165934223398),(1061,16443416783),(1062,95667175825457),(1063,139104596893867),(1064,4612113896130075885600),(1065,995401079087431744),(1066,111610899841052),(1067,9335043399328464060556),(1068,123709823803595),(1069,15101296794),(1070,9187586561773468582041),(1071,851266649557827642),(1072,8966027431620168048774),(1073,963883581632667694),(1074,123709018415257),(1075,15973802199),(1076,14429659278),(1077,14429667481),(1078,86322065752118),(1079,84672663699510),(1080,12953518253),(1081,13892968602),(1082,963850593868234838),(1083,7895994673756424421462),(1084,1013428123927216264),(1085,78620316319790),(1086,123709622509772),(1087,657604169670508590),(1088,4722659249834732945440),(1089,837755852756664378),(1090,8264992611671437213754),(1091,86322065752122),(1092,1134987379708313724),(1093,864771402066083904),(1094,1008886590141939808),(1095,837749804301860922),(1096,9298010295745849467036),(1097,9298028310144627409052),(1098,138554371612865),(1099,139103322177743),(1100,1040449725382910154),(1101,123709890896079),(1102,130857051578507),(1103,139103322103961),(1104,139103322218696),(1105,113813011087535),(1106,139102986444973),(1107,9076766473647597731975),(1108,133605160050886),(1109,16980385946),(1110,8264798949191549976654),(1111,8265105195616082903135),(1112,123159665295455),(1113,6825826766117115576342),(1114,12953493680),(1115,106115020210320),(1116,515043509754826765136007618694),(1117,136904298930380),(1118,16980386000),(1119,977398780709625990),(1120,1139534415347220690),(1121,15101264077),(1122,136353267245134),(1123,117660630048832),(1124,80273610948662),(1125,106115489980589),(1126,139101174358189),(1127,1117010368217661497),(1128,16980353224),(1129,1117015867252219958),(1130,113811198787734),(1131,64684652643872754857623598),(1132,9335174032858675609781),(1133,13892796555),(1134,13893066891),(1135,1013394037120024630),(1136,1116977929001156728),(1137,67706967152371985896177710),(1138,7121294494496553648182),(1139,1071970522580246698),(1140,7896048721899956518998),(1141,58337533818464525743546426),(1142,4722929499351238279228),(1143,963869287847886934),(1144,117661636952203),(1145,119311240364231),(1146,123709622001783),(1147,7084238848719030050874),(1148,10336018579),(1149,12550611091),(1150,1139547611231617208),(1151,7084238850922750935098),(1152,103366643761291),(1153,869297544769192109),(1154,1139516821147631770),(1155,12550586510),(1156,16242229475),(1157,864771402401169472),(1158,14094393483),(1159,78624410157102),(1160,1071959527463968934),(1161,96217603424395),(1162,102816082477195),(1163,864786790262235191),(1164,1071986467243778223),(1165,16510476463),(1166,544999334170386520),(1167,2015343),(1168,9335174032860487893170),(1169,133606502359210),(1170,684625763676569624),(1171,1228947),(1172,106115355795602),(1173,139103322128538),(1174,4722803382616874156064),(1175,1139547611231748312),(1176,136352327802993),(1177,16644833409),(1178,8154433764214355206280),(1179,1134992872366907451),(1180,8486340029205837258813),(1181,8929061886975671803965),(1182,133605764030665),(1183,927847088032440384),(1184,783706608773414958),(1185,589317493596317650356737802382),(1186,927821796849270862),(1187,9150548926544216793134),(1188,134705007132872),(1189,138554371612844),(1190,8781690624962771140743),(1191,4611978786491785805853),(1192,136351858401432),(1193,36876480528639309231087642),(1194,12617998514),(1195,14429937817),(1196,136352328261805),(1197,11476877451),(1198,1139545411738575036),(1199,14429667475),(1200,118211661627592),(1201,36876591452328370553446455),(1202,103366643761203),(1203,1720459),(1204,1135037963149484234),(1205,9298010295746184970396),(1206,8781699632162026373321),(1207,135797337276502),(1208,4464621029226829250616),(1209,139104932864208),(1210,102816753819802),(1211,1532046),(1212,1761427),(1213,4169401061505165950993),(1214,2028404384168011861222355525255174),(1215,8596759265629327753272),(1216,12550815914),(1217,4280162592940209135666),(1218,118211057508499),(1219,1117028512710705267),(1220,977380085656101010),(1221,10335936647),(1222,135797739929686),(1223,136905774481494),(1224,135797740027990),(1225,117657945956491),(1226,1286286),(1227,9187550532427432263849),(1228,12953518141),(1229,1089992070465708237),(1230,37783433413511580656222258),(1231,1008891537944264800),(1232,36574359754197344006119446),(1233,6309335946452093329434),(1234,11208343687),(1235,5030567478075590503226951418216480),(1236,9298167940976341516444),(1237,6161743979463638966294),(1238,123709555384477),(1239,1116976274834137143),(1240,14429569159),(1241,1071971074416165003),(1242,1089994268951330911),(1243,123159127515190),(1244,9187577545777181294729),(1245,1135030265225117791),(1246,14765670587),(1247,136905774252086),(1248,35667111987164711735386134),(1249,38690090871222504912248857),(1250,130855776862350),(1251,135797739798582),(1252,33249260347934903093248014),(1253,38688024583653332080656413),(1254,33249260347934903160397838),(1255,14161232019),(1256,1089988771796639898),(1257,130857051480203),(1258,13557252243),(1259,38690090632502035633012768),(1260,35667111987164711735410735),(1261,8781546492180361756807),(1262,3505174140419945267229),(1263,9335124482267993948349),(1264,35667554709024130099240998),(1265,35667554709024130099240982),(1266,36876591447815424003498039),(1267,1400971),(1268,16712130787),(1269,1139544311153000629),(1270,37783433413511580656353362),(1271,139102315430088),(1272,74357424381469331744735432),(1273,36574175471427834958241839),(1274,70424282919606135317520431),(1275,76171514222288910174322900),(1276,995411528743608490),(1277,5571448169104933314598),(1278,120960373448851),(1279,8265069166818728394847),(1280,1071960626908471438),(1281,1071952929991499918),(1282,8302003222551595630742),(1283,4353697344013394558998),(1284,139104530112714),(1285,37783433161279211439538218),(1286,5571448169104933314610),(1287,1139547611231781084),(1288,71939646596776409152430217),(1289,12013748371),(1290,6604465837232668205094),(1291,6973445756352802979872),(1292,1532054),(1293,1035951073422786655),(1294,9298086821201158496334),(1295,15101264079),(1296,16712057047),(1297,10066968622),(1298,14094557338),(1299,13892788359),(1300,8006823787225169404044),(1301,4169392038360845123601),(1302,1139544860908855483),(1303,133605092442251),(1304,968379483135492160),(1305,136355885326525),(1306,79169199677487),(1307,4353868498943659786262),(1308,623996742277540348791583310002),(1309,9150449786876590481433),(1310,91819556847751),(1311,113810661916807),(1312,14765482123),(1313,9076770979996004589718),(1314,116012101058702),(1315,133605092835482),(1316,1040449725315760270),(1317,123709890920648),(1318,15101214925),(1319,7084252354570109820987),(1320,16616688732438838669006218255830958086),(1321,316949224417054773988259455001),(1322,1108003719927357575),(1323,121510599164104),(1324,114363102478511),(1325,10067533966),(1326,864790646137094288),(1327,13893157006),(1328,14832722070),(1329,15101305032),(1330,1802379),(1331,9335160519861038850235),(1332,14094540954),(1333,1090002517302526122),(1334,1071970524325265543),(1335,9187586568371545243848),(1336,9187586552975295127721),(1337,1071952929722843275),(1338,968389381491712064),(1339,130855844044998),(1340,1135043461982617789),(1341,1040449725517127830),(1342,131404593012880),(1343,9076811512942943707286),(1344,1117016417008984216),(1345,117661569515615),(1346,4340792216068984735397028978540558),(1347,10403078286),(1348,1013426478418329745),(1349,133605160050838),(1350,7896134285344537362527),(1351,15101296841),(1352,1035941169227751463),(1353,35667111987164161644027926),(1354,16980385993),(1355,139104060383445),(1356,14765629594),(1357,16980222106),(1358,1108019114164330709),(1359,1108019114164265114),(1360,4722659249284238802973),(1361,553978492321464352),(1362,13960339654),(1363,4538335941879778246681),(1364,139104597319868),(1365,1121531563521802409),(1366,1108003719927636118),(1367,968389926616694843),(1368,8154384215269987958920),(1369,133056142303399),(1370,123709823754385),(1371,38690127778220902934364222),(1372,9187586557925178097814),(1373,4464404833902378024992),(1374,36876591438814822623879230),(1375,1022428728394137754),(1376,124808664146098),(1377,1108019114164265138),(1378,1121530463204991160),(1379,123709622419609),(1380,16510673103),(1381,62871522110316104501043340),(1382,4722803380417381130272),(1383,932341341543014542),(1384,1071971074416271499),(1385,38690127778218153685532734),(1386,9076892577736235860115),(1387,139104194674893),(1388,1139541562776740045),(1389,13892763793),(1390,133056008208589),(1391,130857051701387),(1392,133606233923782),(1393,1466515),(1394,84672462856331),(1395,977376782959755310),(1396,106115221495953),(1397,1035945575999725773),(1398,10402349110),(1399,139101174431901),(1400,35667112131297494145032214),(1401,38690238350587407785787421),(1402,38690238445171796456489019),(1403,38690090632502035968426009),(1404,1139547610761756872),(1405,2015439),(1406,4464621033075656900678),(1407,9298230994119433994427),(1408,113809789468811),(1409,16510722275),(1410,9187577553475373555912),(1411,9076838534540707905743),(1412,1094477525802115206),(1413,1139544861982859464),(1414,16510722251),(1415,1108004270019068039),(1416,38689205319407381120262161),(1417,13624361099),(1418,37783433399998032659595326),(1419,1228939),(1420,1163287),(1421,38690238350587407248916509),(1422,85220540768310),(1423,1071971074416656519),(1424,3800452665933491224655),(1425,74357719524868162489761927),(1426,38690090871222504845139993),(1427,1139547611231781064),(1428,15906521293),(1429,9187586567821520969938),(1430,12952477745),(1431,9187586567820447015093),(1432,2015463),(1433,103366643826845),(1434,38689205319407381657133081),(1435,134703127953589),(1436,609138438975003871660595593416),(1437,74357719596934552620417159),(1438,139101174456504),(1439,15101239504),(1440,71939572733229025648550088),(1441,8486515701484525052104),(1442,1121520016837714127),(1443,106115422855322),(1444,76171477328801312108347602),(1445,136903762043084),(1446,115462278439051),(1447,4169428084752130891850),(1448,111064097464474),(1449,1892567),(1450,837765192430837806),(1451,1139544312227045589),(1452,123709354033359),(1453,38688024583651132520529945),(1454,106115422896285),(1455,4353940565334864707654),(1456,38690127728669760617431095),(1457,1630343),(1458,120956816359563),(1459,106114684657821),(1460,8117522241875204046988),(1461,123708816728209),(1462,810743601982406702),(1463,5719040136093387677746),(1464,9335115471767922434203),(1465,15101198541),(1466,75262753565505164088434734),(1467,16712057063),(1468,869295894830579856),(1469,9335174031210012442829),(1470,12952510513),(1471,9187347845151943131182),(1472,9187586567821520986325),(1473,1139531666299707580),(1474,9298231000168224358602),(1475,1135037963149369548),(1476,38690127764709003466760254),(1477,91819019985034),(1478,38688024583651682276286481),(1479,1135041812513849533),(1480,10067517575),(1481,2040039),(1482,623997044508990746100739088568),(1483,8781587041621250498699),(1484,133604220297363),(1485,8781690624412679782535),(1486,38689980177243965640654907),(1487,8781690624962771632329),(1488,9335169527061367455956),(1489,8117544759873340907660),(1490,9076766473643772469383),(1491,547234786479624204836165189678),(1492,1108004270019068057),(1493,139103053611165),(1494,9335169527061367455961),(1495,1089988771796639923),(1496,120960574505107),(1497,127008090284167),(1498,15101264085),(1499,9298276039463368556754),(1500,1094505567174320330),(1501,133606502359242),(1502,1139544311555875029),(1503,9335160520411197120690),(1504,1108004270018969735),(1505,1108004270018576455),(1506,13624262795),(1507,1071970524056371339),(1508,103916332540050),(1509,851282595832750218),(1510,38689795628729639025369120),(1511,1094492920508293259),(1512,837765199746654363),(1513,1117027414004367539),(1514,1094477525197996179),(1515,16712098030),(1516,9076870067985174831270),(1517,38689795628729638756933664),(1518,14765605051),(1519,1139516821147566234),(1520,76473524199153047258488986),(1521,1135043461982527668),(1522,9187586561773535764649),(1523,133053592002706),(1524,8929066403223441719442),(1525,1089973925570625682),(1526,4464621029226963197977),(1527,71939425118740739381379227),(1528,74357719601440902301991080),(1529,133055068405939),(1530,38690238350587407719112784),(1531,9335119975917305544858),(1532,609138438975003871660796985550),(1533,136902151110809),(1534,623997044509004268445567262936),(1535,16980386008),(1536,1163403),(1537,1139531666232508604),(1538,9187586561773535764633),(1539,133605428011155),(1540,139102986395821),(1541,1139547609687875765),(1542,1040450275608486035),(1543,7489887057315329925199),(1544,1139534965304303803),(1545,1089974476467503274),(1546,76473598085222827482841258),(1547,623997044508990743351691714761),(1548,76171514222288909100523721),(1549,139102986281117),(1550,1121523315305160857),(1551,1187979),(1552,56220806572727744059539488),(1553,45943350546417413804965905),(1554,1116928445541433369),(1555,1108019114163978387),(1556,1116975727226069046),(1557,1139544862049927341),(1558,102816284008602),(1559,1108019665061077170),(1560,8375353294700285845542),(1561,121510263660744),(1562,4612231017210392862780),(1563,1094505566838538410),(1564,8781519470032237764750),(1565,4722803379867624931353),(1566,102816283836555),(1567,680124364347875382),(1568,38689795484596856615600145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570995,get4 s2570995 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570995 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3a621c6150ea5 0x9543394c4584b6 0x13541b7425184a2 0x17645ce425589b2) (w 0x311e0ab84b6973b 0x312617e82930601 0x312e007800d1191 0x1d8a626c14d05f9)) (q (w 0x15a453b4c4f8ada 0xe741d18c4f0eb2 0x31460048c4a94ef 0x314e22084370b4d) (w 0x15b43ac856907dd 0x315e33d836e98ab 0x1d8c2b6875918aa 0x24c1254c5594ee))) (q (q (w 0x316e10582fc98b3 0x1ce262ec50718a5 0x23243b180a70ade 0x12d440e805b01d2) (w 0x15a433d83bb102a 0x313c3ac8c550fde 0x544084818298ab 0x28605083f698bf)) (q (w 0x2b3e56781d30499 0x147e2ad851f0499 0x1d8a62ec5eb18b9 0x1962630c7610ad6) (w 0x266a631c5530a36 0x31961ea83870a0e 0x1584632880b08e9 0x31841c383b518c6)))) (q (q (q (w 0x932631c56918aa 0x318c62b4c65805e 0x10fc5254c5794ee 0x12d407484ae9497) (w 0x319e0e4852698c7 0x19642f78b63071d 0x1d642b8876114ee 0x29de2b48c5518ae)) (q (w 0x2d8e21f84370965 0xbe262ac0a907e9 0x2f842594c578506 0x2f86268814d064a) (w 0xd6a634c40b09f9 0x31b61398c6b8592 0x312e19583271895 0xc9c637c2c306ad))) (q (q (w 0x31ce1388b6698e3 0xfcc1fa83c911e5 0xc9c1ab48f38cae 0x32c0f5802298eb) (w 0x11ec4e34023818e 0xc9c62849c788fe 0x36c0ba4c778656 0xeb45654c7982e6)) (q (w 0x45a63dc0cf03e6 0x2e12233c02d08ce 0xdba5c2cbb90a0e 0x15dc62e8bf90752) (w 0x21046134bb98a0e 0x16f42d44bf99192 0x7241234c278506 0xc5c18a8c5098fb))))) (q (q (q (q (w 0xbf407382f898ff 0x5c411380749903 0xffc3604c8382de 0x2b444644c858ec6) (w 0xb246284c8781c2 0x195c4884c898586 0x322e0dd824c9223 0x12ca646c2ed0cb1)) (q (w 0x2ff43034c8f91a2 0x324614b828897fb 0x11ba649c5310a25 0x14ba64ac46904c6) (w 0x940d24c979356 0x10fc2594c9981c6 0x260e2d989829937 0xdba64ec151096d))) (q (q (w 0x44c52d4c9b9936 0x327e15b834c94b7 0xce2650c6530c7a 0xc246504ca38526) (w 0x329615b82a89943 0x692653c1151119 0x10e46194ca981c6 0xe6c619c4b7096a)) (q (w 0x169c14b82869957 0x5544ff4cad8b5e 0x296c0c0817f022a 0x25e44ff4caf9162) (w 0x22c4657809d0146 0x32ce1ce83909963 0x16ba65ac47108da 0xa5c2d74cb78852)))) (q (q (q (w 0x16ba65cc4290b4e 0x32e62148cb9050e 0x32c664685811961 0x329265dc20917d5) (w 0x1d2a652c64b0ca6 0x5444ff474b9082 0x29a464d4cbd82aa 0x32fe0dd82ac9937)) (q (w 0x33060d181a10499 0x73a5e3c09f178d 0x73e292852f03ce 0x2a82650c1871941) (w 0x330e12c8aa18316 0x2e324cfc155133d 0x5f408486eb056e 0x22b43ae86530c7a))) (q (q (w 0x1b3412c83d9014a 0x5fc65887450132 0x25362be894c971b 0x6040868ca10dd5) (w 0x267c3b98705014a 0x2e343ae81570286 0x106c28089e4971b 0x291c25b855b136a)) (q (w 0x331645886450c96 0x1c140488cc30d99 0x55c0a18cbd0ee6 0x330e65887450c7a) (w 0x291c4da88191949 0x1bac4ff805f00ba 0x4540878113136e 0x32bc661817d01fa)))))) (q (q (q (q (q (w 0xa2240ccb8d1162 0x2e3617e8301062a 0x33140e185770f81 0x1d143278653046e) (w 0x1f943e14cc39962 0x27fc0458cb10fcb 0x5f40898caf022a 0x26dc03c8cc31162)) (q (w 0x17c5238b8d0ee6 0x32bc08a89ff00ba 0x1e14458817d0226 0x7a41ab4cc39032) (w 0x2294662c35904ee 0x32c4181830f1376 0x156c38885529377 0x26ee4dd82e88e23))) (q (q (w 0x10a44da89b70502 0x24401484710952 0x32f40bb87730e0a 0x330c09d81570286) (w 0x191432988b1195e 0x206640c878505da 0x294446899f13a9 0x22c640c83bb013e)) (q (w 0x6041fb802d133d 0x15e41dd88b102fe 0x2a4c50d48199032 0x2e343b782810aee) (w 0x1d044a289b500ba 0x22bc52387170af2 0x192c32984b701ca 0x3f440c84e51962)))) (q (q (q (w 0x27fa457c17d004a 0xfac02f87a30226 0x138c0be8025115e 0x26ea457c81909ca) (w 0x1c5c14086450ca6 0x11c42548429136a 0x1dbc38080910052 0x138c17687a3197a)) (q (w 0x55c09d881909ca 0x22bc0bb81510286 0xc043b748af8af2 0x32944da827b0502) (w 0x1b9c02f805d148e 0x9408789450e2e 0x22bc0e8817d01fa 0x13942bc87a312f2))) (q (q (w 0x1cc238bc81909c6 0x1c04048818f0612 0x55c0a18cbd0ede 0x22bc0e885790e2e) (w 0x139465886530c7a 0x1b6a38bcc8d1032 0x14ba398c6e90226 0xdc428b4819870e)) (q (w 0xfdc65583f2915f 0xbb457d8cae9163 0xe1c0e742ed8e2e 0x26d61dd855a8e2f) (w 0x2d6a4dbc25d0d85 0x93c11949bb84b6 0xd94285897c93ab 0x27fe0e185148a17))))) (q (q (q (q (w 0x286e1d4839f08dd 0x2e3a646c083046d 0xa46594b8f8c52 0x1562652c47108da) (w 0x32ae1db84b507aa 0x32be01380290a5d 0x11c423683811935 0x22be0e188ae8703)) (q (w 0x326e0a880e50305 0x32c60a184d10969 0x2d3421884390969 0x32f631e88809967) (w 0x10c2226c2810899 0x70c3e04cc38872 0x3326086888c998f 0xdac2648b83191d))) (q (q (w 0x332e03c81829707 0x8da666c4d50e35 0x4044d04ccf80f2 0x3346052894c9343) (w 0x25ca12cc259069d 0x2d1427e4cd3968a 0x8e01183f0968b 0x203a1f8c13f02fd)) (q (w 0x25f2407c6530c7a 0xa1a033c06700d6 0xf24149855905de 0x1ae2b0862d0c5e) (w 0x18bc25382ef0ab1 0x18ac4fc4cd58c5a 0x18c417884b493f3 0x151432c42f193f2)))) (q (q (q (w 0x335458682f10a8b 0xdbc1d48609052a 0x16a42d380eb00d6 0x1ae2f28c530b72) (w 0x1cac2b183230c5d 0x182c55582950522 0x16a42d380eb00d6 0x156a035c5e50b72)) (q (w 0x2bd2178c5550796 0x2ac425a49f98cba 0x2bd61ba83e09563 0x2ac266ac7e70469) (w 0x8cc11c884d00f2 0x1d8c3c487cf0386 0x130c2514ab18fea 0xdbc08a810d096a))) (q (q (w 0x33545584cd78752 0x14f40f681f306de 0x24403c87f50752 0x17946298cd70306) (w 0x5437b82ec9563 0x1d5237bc3a91562 0x1bdc406c80d122e 0x2c241778355076e)) (q (w 0x18140fb820b05ea 0xa1c0f68c5306de 0x3ac1d4853d036a 0xbbe2f285a90b4e) (w 0x1d7217ac66917b5 0x32ac1b746f7998e 0x245e2f28c530752 0x3ac0da8157050d))))))) (q (q (q (q (q (q (w 0x14f417789170b52 0xbbe1d485e50b4e 0x55c5258a991175 0x2a6617689178932) (w 0x2ac61db84c30969 0xbbc30489170529 0x17942d385a901d6 0x15941028558922f)) (q (w 0xedc25182cf0e56 0xdbc2b2c29106d2 0x2c825edc0eb052a 0xd144ec4b2188e6) (w 0x1d6c3a18cc78bc2 0x204a66ac2af1642 0x1d843768cd78bc6 0x1d6266cc7b70f82))) (q (q (w 0x336466a8741198e 0x9ec1dd86590af6 0x1b9a663c2af0836 0x178457d87a51026) (w 0x2b9a409c7590f46 0xd1405e49d993b2 0x1d6c2f089d9101a 0x15e466c88131642)) (q (w 0x127c6638aff0af6 0x10a448b856517b6 0x314c20d827b00d6 0x182414a8a99055e) (w 0x16a42d380eb05de 0x5040be40bd8bca 0x2d1c165872a85df 0x202c05e45658522)))) (q (q (q (w 0x204e33587da817b 0x8142ad8b0d0aa9 0x182c148872b052a 0x169c07580bd1556) (w 0x169a48bc5e50b52 0xdd41f149d98852 0x4c254cc7ab0f9e 0xb4419080dd021a)) (q (w 0xf042b282fd034a 0xa443958205095a 0xbf22b2c0eb052a 0x15641148ae782ae) (w 0x29bc1b583ad0aca 0x1cac10289170aee 0x2aac30382950522 0x169c07580bd0c16))) (q (q (w 0x282a05ec5e50b52 0x15ec53945658c2a 0x1b4c137878a922f 0x3400486a29417) (w 0x9ac133800894e7 0x34004888e95ff 0x2c861a0888e961b 0x5fc086809d10fe)) (q (w 0x6025edc22b02fa 0x33560868cc78146 0x554590cb211191 0x336e5ed8cd519b3) (w 0x2d5266ec15111f1 0xd0c39c4b55868a 0x74a472cb5511ca 0x337e12482450afe))))) (q (q (q (q (w 0x240d181a1048d 0x27466f4ce1801a 0x6944c04ce38412 0x335467181a319cb) (w 0x16c5c54ce391f6 0x338a5c5c249048e 0xd145b64ce38592 0x338c1ac8c7f062e)) (q (w 0xd62671c2c90586 0x2f6a472cce311ca 0x336c4724bdb91f2 0x23945ed815119c6) (w 0x3c58648e599c6 0x3224133873897b7 0x3202671c3410686 0x4240a78179047a))) (q (q (w 0x2740d282f699cf 0x339c66a817f047a 0x338c475835302ae 0x8645734ce791ca) (w 0x3222675cb6d19d3 0x339c675834519d2 0x23941a98ce311d6 0x2e2a472c2c90586)) (q (w 0x3c67048eb9902 0x23ae47582fc99c3 0x222a671c1591715 0x335447b4ce78146) (w 0x239440687550682 0x4240a7818291cb 0x27405181b091ef 0x339e04e8ce699d3)))) (q (q (q (w 0x33ae0a781531115 0x1d52676c3fd09e1 0x141c2974cef8682 0x1e1c1ba878299e3) (w 0x33d62f585ed19e7 0x1daa67bc5070a4d 0x14cc6184cef99de 0x33ee14c82f899f3)) (q (w 0x33f60f481e3048d 0x172267fc3231825 0x30ac316495d92ba 0x3406101824c9857) (w 0x80c681c5630aa9 0x28c0c14d058af6 0x42443f817e9a0f 0xcf419f817d021a))) (q (q (w 0xa4467d4d0991ca 0x7a40f1824499f7 0xcf419d8aec9a17 0x171a472cd0911ca) (w 0x10043d5495d92ba 0x53c4464aed87fa 0x223a684c77302a6 0x62436e4d0d82aa)) (q (w 0x11fc36c4d0f8df2 0xd40334d118e1a 0x11b430185aa9a27 0x20de41b8cee9a2b) (w 0x33be051809d1641 0x2c36586834118a1 0x16da68bc9a519bd 0x45466c4d1988fe)))))) (q (q (q (q (q (w 0x6040bf811319b3 0x28c4bc887e9a37 0xd041a187391a36 0x28c0f181d29a37) (w 0x210a68ec249048e 0x44c08a8b2100c2 0x33ba68fc18102fe 0x347e68f8d2192f2)) (q (w 0x2aa2691c5ed0cb1 0x4f44af4d258532 0x44c08a8d0c9a4f 0x2d54690818102fe) (w 0x5d268dcd1b0ea6 0x348626c84fd07a6 0x337a65ac42d1969 0x53c4af4cdf9a16))) (q (q (w 0x25c04e801092bf 0x4546834d0b8146 0xb1416580089a0f 0x339c19e887e9a53) (w 0x346a695c22b0146 0x25dc68d4d2d8416 0x34c60ab8d1a9a5f 0x34c40be8ca90601)) (q (w 0x34b469780a3013a 0x55c6834d2d9a36 0x14b62bb852c9a0f 0xb14628834516fd) (w 0xa40c14b7f8596 0x1940d14d2f822a 0x25041a288c89a63 0x287650e87ac9283)))) (q (q (q (w 0x2862699c4730bf1 0x17417e4d35822a 0x346a69bc15302fe 0x21841444d359a6a) (w 0x17c47289750602 0x54c0be817f00ba 0x257c6968d351282 0xd143a148619a36)) (q (w 0x326417d49758eb6 0x264c0ab8c9982fe 0x18ba69ac86111ca 0x194c3a44d398b72) (w 0x3341e980768e93 0x16b43b24d3b818a 0x12e45198551186a 0x1d9c4fe84b70602))) (q (q (w 0x32a43b48b7f01ca 0xc0c18d8317022e 0x5fc4c98d35004a 0x2184406815702fa) (w 0x1a5634a8b7f91ca 0x28cc61a85ad0e99 0x3944fe8ac10972 0x45c654874f0ea2)) (q (w 0x941818b750636 0x5f40bf89931a6a 0x21845bf83450d2a 0x2e3234ac80d11ca) (w 0x20344a0874f80ba 0xeec57480aa8ea3 0x1d4400580e5096e 0x5f40bf80250d2a))))) (q (q (q (q (w 0x203418a831716da 0x16b42f28be296eb 0x29a42a8874b0d7a 0x3941428b9917aa) (w 0x5f40bf80250016 0x32ac2b385588d7b 0x2e9a3a5c05f00ba 0x13841b78ac70092)) (q (w 0x11cc305894696ff 0x130c3a2818d0e92 0x10e42d1859f16fe 0x12d45a686bf0972) (w 0x17402f808b0602 0x2dd435e8941022e 0xc5c18a86f916da 0x9434a880d0632))) (q (q (w 0x168e225817d02fe 0x291a35ecd371931 0x25043a886bf80be 0x5f40bf802512be) (w 0x2d342d2874a8e93 0x17402f87510602 0x5fc18b80250016 0x5f435e880d0636)) (q (w 0x2ac0728a248ea3 0xd6c13987511192 0x25d42d1834518fe 0x9435e87490636) (w 0x1a54406817d02fe 0x1a5604186c08b47 0x4ba2d1c1570b45 0x43401e81371312)))) (q (q (q (w 0x1d4605189768e93 0x168a4a0c31506ad 0x82c67d47518ea2 0x26260f5812e928f) (w 0xc025b6c15302fd 0xd6c04e823d034a 0x168c4728d2b02ae 0x30b25bac97711f6)) (q (w 0x32a40be4b7f829e 0x2f8e0a78b7f174f 0x2dd42d1809d0db6 0x53c0bf4c7f8ea2) (w 0x2dd45b686da9933 0x31fc64c8c7f0ea2 0x5c41eb80748ea3 0x34b408b4b6d82da))) (q (q (w 0x4642d180a302fa 0x208a3a8c17f0ea2 0x55c3a848238af6 0x2dd6105855a8ea3) (w 0x60463fc02b1045 0x32ae0808a369933 0x34ae31882d506ad 0x1d42696c47b146d)) (q (w 0x53c50985a316fe 0xb2c1ad45a38ea2 0xc544a383568ea3 0x2a262068a88928f) (w 0x34d6012802b0495 0x34f61e0814b0969 0x105620a8369082d 0xd5220bc3251899)))))))) (q (q (q (q (q (q (q (w 0x7841ae4d3f8636 0xc7c317435d83c6 0x5342594d418b8a 0x35161d4853e9a87) (w 0x2b82302c60503e2 0x149a6a3c3a9073a 0xeec1f94d498a72 0x102c04d83f29a97)) (q (w 0x353647281328137 0x353e3bd847d0dc1 0x347e3ad85ef1a3d 0x35463b3847d0dbd) (w 0xd0439c82d91a3e 0x12ac4b44d1f8686 0x34a457f83570652 0x33040158d010496))) (q (q (w 0x6040bf899301c2 0x179c48485e90cae 0x2bd443d4d298bca 0x13ec1fc8d2900f2) (w 0x1b7c4e3875d09fe 0x179c4df87610eaa 0x194423987391a3e 0xd041a1833b0ca6)) (q (w 0x18a430f876895eb 0x314413383590606 0x181c16582c50b62 0x191c31f83a50c1e) (w 0x347e27f84fb0972 0x104a694c57f14dd 0x28046a9c0a9012e 0x314413383591a52)))) (q (q (q (w 0x1114555860b058a 0x13fc27d8d1f06de 0x346c3ad4d1f9186 0x347c3ae847b1a37) (w 0x1ce419d875508e6 0x34a61a082d90686 0x346a6aac3a50a7d 0xb6436f8d291aa2)) (q (w 0x1baa57acaf50682 0x1f1a68dc47908fa 0x346e68d86f308f6 0x34a63d9847f0dd1) (w 0x230c27d83a51291 0x15ec32c494989fe 0xdac1b684129aaf 0x2ff44fb84f91ab3))) (q (q (w 0x5440aa81a093ef 0x346c69487bc97fb 0x1b9c23d87a29a53 0x130c1dc84b09ab7) (w 0x11a41cf89f08773 0x1bc423d87c49abb 0x99c19683549abf 0x358e02e82469ac3)) (q (w 0x4e461489b90095 0x314414f82a11a9a 0x335447284730eba 0xd6c135826704de) (w 0xb6439c883706ae 0x2bd447283410686 0x30a61d3804a9373 0xd6c49a826b04de))))) (q (q (q (q (w 0x335441b84ff09f6 0x26e439c8d4d91ca 0xd041a182d908e6 0x358c12549b995ea) (w 0x7b40f3824a95eb 0x35962f285ae9ac7 0xd5a65bc5ed196d 0xe7c3074d67859a)) (q (w 0x28da6b4c5e908d2 0xcf43c14d6b86ea 0x15fc3914d6d8eb6 0x35c625c84b29adf) (w 0x1a4434581a90335 0x12f41d886990d36 0x18545fa84ed00a6 0xd841b98655046a))) (q (q (w 0x19a427283df07c2 0xfec3ac405387f6 0x9cc62841a98ec6 0x131c42d43b184e2) (w 0x1a2e43e84fe897b 0xd3a348c0f50271 0x292a34cc309031e 0x139c3ad869b890e)) (q (w 0x4344644bf585da 0xf941764d738212 0x2e3e2228b8e87cb 0x246202cc0590799) (w 0x179449043cd8af6 0x26e2c0809a9233 0x200a490c5e51701 0x15e41f748038cc2)))) (q (q (q (w 0x1cae007872a87df 0x31f2476c65b11d9 0x4345c84b818afe 0x20662be881898fb) (w 0x6fa586c00f1619 0x17b465c41bf8bae 0xbd627282f49973 0x13d2285c19f0a15)) (q (w 0x19a45e644f58cca 0x35a62468d689aeb 0x2b3a35bc4e30d6d 0x10fc4794acf8b02) (w 0x26ee19e89ba91e7 0x2c9238bc57d0e2d 0x6d43a44b258bc6 0x22e600288b88e93))) (q (q (w 0x2d0255bc65b156d 0x19a45c44b4186d2 0x35de330861e9713 0x11d257bc66515ed) (w 0xcfc11a44758af2 0x2d6e19e8b5a9af3 0x1d2a19dc33b0ac9 0x139c227456580b6)) (q (w 0x35ee33284f28e97 0x20aa085c4930215 0x17ac5dc4d7d867e 0x14d632785349773) (w 0x14a64bc5d7192d 0x17bc58340538ade 0x309e2f28c26960f 0x335a40cc5ef1031)))))) (q (q (q (q (q (w 0x17b434f4cd789c6 0x35d62728d748d3f 0x30425c3c579170d 0x1fbc4794c11899a) (w 0x2e162bb8b8491e7 0x26ea65dc00b1975 0x17bc38b49bb8cd6 0x1d2600387488e2f)) (q (w 0x2e2255bc613156d 0x197c58d44e589ca 0x2bde0ca8af69637 0x35f2533c4cd14cd) (w 0x18ec29a4b898cd6 0x1d642ef8af08a6b 0x35f62bf85810ec2 0x28e25e9c59b17a5))) (q (q (w 0x945d24a399586 0x26e1dd809a974b 0x2bf26bbc3131aed 0x13146314afd8ad6) (w 0x114420d8c9c9aff 0x312a64ec6530c9a 0x23941ad835704d6 0x64c0c686df0df6)) (q (w 0x26e4329863f09e6 0x25c36080a3106e 0xd0416c83430e72 0x239401581169897) (w 0x21842bd835b0496 0x6040bf80e106b6 0x2c6a6c1c8371b03 0xca437d8769031a)))) (q (q (q (w 0x194c472835718ee 0x9ac586826f0d82 0xd041a1873904ce 0x1d8c61182d9106e) (w 0x26e4329826f0d82 0xb641a18739106e 0x345c1224c238682 0x36162bd824a9a2f)) (q (w 0x1ce441b8c231b01 0x312c1a082d90686 0x2db2611c3410eba 0x2c19380f3027a) (w 0xebc4dc8c9c81e7 0x3f4328865307be 0x2db61a081130eb6 0x2d405980331a25))) (q (q (w 0x93c3af87150eae 0x1bec0c280d10516 0x99c1358b0d01e6 0xb6441b826f0d82) (w 0x1e41a083430e72 0xf0c20940b59062 0x3bc54784fd0d1e 0x5840af80370972)) (q (w 0x19c1868185016e 0x1d7c38a87570ce6 0xa2c13786c1049e 0x20dc133826b161a) (w 0x33bc0bf813b07b2 0xd041a18739016a 0x347a01bc2d91846 0x5863ad89bf0912))))) (q (q (q (q (w 0x3bc347839906e6 0x47c03681df0ece 0xd405b81230582 0x1d5c4dc866f006e) (w 0x3f4127875f0e2a 0x308c05a8cef0302 0x1b040c2807d0102 0x1ce416c883704de)) (q (w 0x57a01ac3410686 0x48405782af1332 0xd40768185023e 0x3f413786c11372) (w 0x5fc09d88370302 0xd0c39c80b519de 0x30d201ac2d90682 0x1da425c8765061e))) (q (q (w 0x1d8455484af170a 0x2a0422883750836 0xa74162875b0ece 0x194c326835710c2) (w 0x99c1358b0d1372 0x1bec41b818101fa 0x1ce416c8cef132a 0x30d201bc3410686)) (q (w 0x2e1425787650972 0xdd4540841b0ec2 0x26e4326844b08a2 0x1da4181818101fa) (w 0xf7c1d780370652 0x265437d803507c2 0x2d4328865319de 0x9ac5868c230dbe)))) (q (q (q (w 0x20dc1a1873904ce 0xde1a0876705b2 0x60401b8cd90eb5 0x1b7c05a8cef02fe) (w 0xd0416c83430e72 0xdd45bb8760806f 0xf8401b81611afa 0x3f44ca86fb006a)) (q (w 0x194405a8cef0302 0x1ce441b89b90ca6 0x1b7c16c8c230686 0xeec45140358682) (w 0x19342298371006f 0xd0c39c89b90ca6 0x1b60c080fd0682 0x2f1c0308387159d))) (q (q (w 0x1b43ad81151642 0x16040c0817f1062 0x1ce401a875910f6 0xd616c83410686) (w 0xa7c097810919b5 0x33541ab849b0096 0x2c3401a88e51a9a 0x20dc137826704d6)) (q (w 0x308c1a083430e72 0x2db4677403585b2 0xd46c1887b00f2 0xd041a1873905b2) (w 0xd46c18cef124e 0xd0416c83430e72 0x1b61dd88b0806b 0x1d7427f88f309f9))))))) (q (q (q (q (q (q (w 0x1b043b186590802 0xfe42c0824b04de 0x360c1378c8480fb 0x20dc03e87590103) (w 0xd0416c83430e72 0x20401a407d806a 0xb6441b83430e72 0x321c0bf40818682)) (q (w 0x16041fa802f0302 0x1ce403e80810eb2 0xd41fc83410686 0x21ec04b8c8480fb) (w 0xd0c39c803500fa 0xff436b40358682 0xff4380407d8f62 0xc3c47640818d76))) (q (q (w 0x2d635481c4815f 0x1f5205bc3750e95 0x28da076c7b106ea 0xfec566411f81fa) (w 0x5860c486fe82bf 0x14fa0efc0611715 0x5f2186c52717b2 0x1934578434181ce)) (q (w 0x2741f843438ca6 0xe660a888d486e7 0x15542a980650421 0x19410c82108787) (w 0x1822347c9231776 0xffc3d247158542 0x25c0c0475f8d9a 0x1554178856690f7)))) (q (q (q (w 0x26e619a86309333 0x344dfc00f1981 0x2b36133826b15fe 0x24006800f0d5d) (w 0x141df867095e3 0x2db604e8c009643 0x2e2e3dd85b30f7d 0x18c2611c0fd0305)) (q (w 0xa745544c3589a2 0x321646886309897 0x18ca643c0e105f5 0x3c0d34c9d898a) (w 0x68266cc009001a 0xffc3d64cdb801e 0x16cc3eb4d138da6 0x276c1fb4d1f8fb6))) (q (q (w 0x16cc3b349db814e 0xb2c13583549a9b 0x36061d2853c9afb 0x1d6a6c1c61109f2) (w 0x27a432c4d519aa2 0x14f41d2896c9b0f 0x276e32b89da92db 0x195c5cdc0a71735)) (q (w 0x82c2bd88ea9b13 0x363618c8c4c9b17 0x2c3a4ecc5ed13b1 0x219a6c7c5ed0852) (w 0x12fc6ba48678afe 0x24e049824c9b23 0xbda535ca6b0aad 0x13ba6c9c319028a))))) (q (q (q (q (w 0xe7452b4d959a52 0x156a52bc46d08e2 0x8942aa4d978af6 0x106c6b84d999332) (w 0x36761358b809b37 0x183a1c9c3bb0725 0x179c29c8ac50b96 0x7ac49a45cb8596)) (q (w 0x3672562c35b09f6 0xc7c17d4d9d8416 0x1840328a469b3f 0xd42d186e09b43) (w 0x139c55286e69b47 0xdf45524da58dd2 0x13fc1764da786de 0x36a41ce8da49b53))) (q (q (w 0xbb426184c106de 0xbb4261868a9b4b 0x3696176889b1b4a 0x281408a89670e61) (w 0x16cc6bb4a058dd2 0x27dc1f286f30dc6 0x12a40be84650cb2 0x1b6432284b9140a)) (q (w 0xe9426286f5098e 0xe6c45486f11512 0x130c43e84c106de 0x1b9c27386e905da) (w 0x130c43e8da91b4a 0x1b9c27386e905da 0x45439849f79b4a 0x15b449247318896)))) (q (q (q (w 0x3c36d49258ade 0x68a502c009001a 0x25126d2c00f0012 0x36ae007800d0012) (w 0x526d6c03505d5 0x16e4304471f8e3e 0x206c3f44daf8bca 0xd41a287529b63)) (q (w 0x254e30b89529b67 0x1eb26dac31b0c5d 0x17843e84db78106 0x70c2f085149b73) (w 0xa042ee82a89b77 0x3c004888c9b7b 0x6340084dbf801a 0x62435c4dc18d56))) (q (q (w 0x15c03a4dc3831a 0x27826e2c17502e2 0x27826e3c0350bba 0x3400849e1806a) (w 0x372e04183de9b93 0x3400780090d39 0x29ce0078a729b9b 0x373e3b381c30fa5)) (q (w 0x10a45348a570965 0xe7c1d488a89ba3 0xe6c1d188a89ba7 0x27e601a89f89bab) (w 0xd2a174c03505d1 0x16242894dd784b6 0x285650a82f88b13 0x340a6ecc283177d)))))) (q (q (q (q (q (w 0xc0c6eb4d03840a 0x376e0e189a09baf 0x377635481c50a25 0x34c6efc27f0559) (w 0x14e45f24de1806a 0x378e01a865497cb 0x37963df8c350e05 0x379e2ee85e30f75)) (q (w 0x127430589490c1d 0x37a617686549293 0x2fe1d380bf0095 0x37ae51a87e70f11) (w 0x37b633586670fb1 0x122c38184d9158d 0x37c613783589bdf 0x1564608857b17a1))) (q (q (w 0x168c3b74df38aa6 0xf9432c4df5806a 0x37e622084a49bef 0xf826fdc27106b1) (w 0x352a6fec3750ae2 0xeec3d14d4b8af2 0x380609f88749bff 0x38040bf4e0399aa)) (q (w 0x1af635e817c9c03 0x7e41194e058282 0x2cee0e68b3a9c0f 0x19e2704c0970111) (w 0x5a705c2bb0566 0x51443a4e0d8282 0x383e5ec836e828b 0xd2a708c13d11f1)))) (q (q (q (w 0x2e2c4b14e138606 0x258e3df86150f76 0x17846f385070f6d 0x385e04b817e9c2b) (w 0x318a70cc20d0491 0x4fc2954e1b8776 0x387e1dd8b1e9c3b 0x21d2710c3191c09)) (q (w 0x154425b4e238146 0x3522712c42f0b5a 0x15ec2838d498392 0x38a601a834c9c4f) (w 0x378a715c30b0cc2 0x155a716c6610c2a 0xd46f44e2f876a 0x38c620584fe9bd3))) (q (q (w 0x135627d84d51511 0x2dac5638e3389fe 0x210c09d89a29c6b 0x2ca4d1c18102fe) (w 0x268a033c37700ce 0x38ac3c14377806a 0x384438149a38ee2 0x21d40c8818b0dd2)) (q (w 0x25c051809d0d96 0x38e603088749c6f 0x21d40c38cd50dd1 0x3844ca81550e06) (w 0x268c71b818102fe 0x17946ab49a38f06 0x268c71ec8cf1c77 0x208608488209347))))) (q (q (q (q (w 0x28c04e8cdd10e9 0x7dc12782489c7f 0xa0471f833b1006 0x38ac15b86e90f76) (w 0x1e0c2bd875b0ee2 0x5fc09d82e89c83 0x1d6c1408e371c87 0x1dc418586150ee2)) (q (w 0x39063dd87831c82 0x390265fc0fd197d 0x34d471c49a39346 0x1c0a71cc0e10492) (w 0x6440c586e91c06 0x38dc0c0817f01c2 0x2dbe5b7817e9c07 0x23ba71bc32b11dd))) (q (q (w 0xd641ad832b0592 0x78c4774e4198e2 0x2a0414d8dc49c8b 0x131c638832718ea) (w 0x39262018b409c8f 0x1ee2725c1bb048d 0x99c4774e4d93f2 0x393e7208c7104d6)) (q (w 0x391a34bc36d0d2d 0xc9c71b4e47858a 0xa9c10d8e4a9c6f 0xd641ad82af12d6) (w 0x39460fb8dac9c97 0x394e2b58d6f0f6d 0x38fe09d8e3f02fd 0x74c66e850310e9)))) (q (q (q (w 0x268c1358d6f19aa 0x1ef46948d7a9cab 0x200272bc7b305da 0x182c30485ab0752) (w 0x395c2f285bd058a 0x1962400c7b30802 0x3cc674857b06ee 0x99c477826f0c2a)) (q (w 0x19a72ccd6f04d6 0xebc28083dd037e 0x3441ff85571332 0x2a411e8ce90f46) (w 0x1c943da879300f2 0x1edc3dc828b049e 0x2644540856706ee 0x186c3ad86590bca))) (q (q (w 0x39643818d6f0b0e 0x99c4778e531002 0x1ee413786cb04d6 0x1dc44d18e550c2a) (w 0x33a44ca40678af6 0xc3c381837781e6 0x23bc137877100ce 0x19e4d1826b04ce)) (q (w 0xf762de82c50c15 0x281c43a81bb0a05 0x289c0c080fd0212 0x14a2400c7a30152) (w 0x36241268d550aa2 0x45c233802b19a2 0x2e4c40088310302 0x1edc2b4875b0cb2))))))))) (q (q (q (q (q (q (q (q (w 0x15b43d180a90ad6 0x268c400c26b0f72 0x19c3dd82811bce 0xba26c4c7710eb6) (w 0xb1463a4e3f9c7e 0xdde1bb88ee9cb3 0x14044f489830f79 0x99c30d823d1332)) (q (w 0x27e45b78df707ca 0xd41bb8703061e 0x9ac133826f0c2a 0xa046f389a30f72) (w 0x1dc43ad80670f76 0x394c3dc40679b12 0xd47208e4a9307 0x15b43dc4b6f8c36))) (q (q (w 0x39126c4c0a90f46 0x22d46c4824b1402 0x268c6c4c35906b6 0x3472722c56900ce) (w 0x355c729c6570bd6 0xd641ad83370436 0x19c45a861b1c82 0xff472b4e5b9346)) (q (w 0x131c0b74e578f66 0x2a040be807501b2 0x21d409e8e571cbb 0x2a405186cb0f46) (w 0xb2c57a824b012e 0xd6c71b832b03c6 0x394c32c4e5f86b2 0x397c729c3370436)))) (q (q (q (w 0xd6c1ac88b50c36 0x396e4d180671cb6 0x1ee43db865d0e69 0xd472d83e50afe) (w 0x268c3b886150eb6 0x185471f47359c8a 0xc0c3b887bb0502 0x397c7254e5b86b2)) (q (w 0x1eec140861b006a 0x1cd472d8de70ee2 0x19e3ad89a300ce 0x392e1f28b150f71) (w 0xd439a8de700ce 0x268c3b886150eb6 0x192440040679c8a 0x260c3dd82811b12))) (q (q (w 0x15a44d1875b0ee2 0x1ecc7238c748e6b 0x1ba40c281930e06 0x9bc36580671caa) (w 0x268c135826711de 0x260e66e8ce89003 0x21d450380611915 0x5fc0c0883101fa)) (q (w 0x1c0a4c1ccd51306 0x1b2c374818506ee 0x8fc1878e4286ef 0xddc63889830e06) (w 0x20043dd8de70502 0x9ac137826711de 0x268c3b886150eb6 0x3904729437780ce))))) (q (q (q (q (w 0x200645a835b06b2 0x64c09e8e5d0f65 0x25c05186cb10ea 0x78c1658af50496) (w 0xd641ad8e370656 0x25c36549838dd2 0x1c0c19b81851402 0x20044c1c6e91306)) (q (w 0xddc45a83590c36 0x20062bd89a300ce 0x186c4c18b6f0ee1 0x19c1bb88b506b2) (w 0x1eec1408de71346 0x392c3b8875b1002 0x1d6c01a88011bce 0x1cd44d187710c2a))) (q (q (w 0xdde0dd86b080cf 0x1ba239ac403158d 0x25c4ca4801993e 0xa4447749838d96) (w 0xd641ab826b04ce 0x1e8c72b86ca95eb 0xa4c571828696df 0x19e4d1806715ea)) (q (w 0x13ea4bfc5b112fd 0x25bc61749a3958e 0x268a617c5330f6e 0xf445634c8b8ac2) (w 0x1a663368698993f 0x21d20fec43303f9 0x33744ca8cd500be 0x42443b44339962)))) (q (q (q (w 0x1efa43bc17d02fe 0xd440080670866 0x10ce3c1875b0ee2 0x3802400c66b0f71) (w 0x260a6c4c82119aa 0x1e0c40084331c06 0x27409e88748867 0x21de66a8d8910ee)) (q (w 0x260e0c08e3902fd 0x5f40c0813d1c45 0x37a630b8de89b13 0x362409e80d902e1) (w 0x2654051809d10ea 0x5d2219c4330606 0x13f454480c10886 0xd44a940c189f6))) (q (q (w 0x13f424a8a8892a7 0x388e3d98d8989f6 0x5fc25980250e4d 0x269a393c13b02fa) (w 0x1c0c18480351c76 0x38de3c187710866 0xa0471f872705d1 0x1d6c71b87bb0c2e)) (q (w 0x1dc421987030612 0x16e43184e378f06 0x38ee40087829c73 0x63c3658e230dd1) (w 0x38ec71b8e03030e 0x10ce21987030f06 0x20424d3c9a70f05 0x173c4c7898d0c2e)))))) (q (q (q (q (q (w 0x380e2f980350cb2 0x2f362c08bcd0f45 0x1ecc0c789a71c06 0x269e3c1803505da) (w 0x1ecc0ca82ed1b29 0x37a26cac7830dd2 0x173c4c7898d0ad6 0x36545e686590be6)) (q (w 0x1ecc37481950f72 0x1dc426d887705da 0x12e43c180670f7e 0x269c3dc48778866) (w 0x1c0c18484330972 0x13143c1877110ee 0x200421980670f7e 0xabc1ab44338f06))) (q (q (w 0xca459b863090ef 0x1ba40c984f4934f 0x12e436584011c9e 0x13d4588870289eb) (w 0x1ecc20089a70972 0x99c13588ef05da 0x1ee4331826f0d96 0x312c1ab44f58f7a)) (q (w 0x99c477832909ea 0x10cc03387bf04d6 0x269e14e863089eb 0x2dba588c32906aa) (w 0x260c16480970152 0x260e19688ef06b6 0x260c2bf86b50f6d 0x6243de82bd0f72)))) (q (q (q (w 0xcb44778c6b0dd2 0x1c0c27a875b1622 0x10cc03387bf065e 0x13d421983590f66) (w 0x2a046a98d849307 0xcb44778c6b03c6 0xd6c1ac8a8f09fa 0x19c3df8983116a)) (q (w 0x2cd24c1c4f50866 0x1c0c63586e91a52 0xca4196832f11de 0x1ecc33282ed0972) (w 0x185c3dd4b118f7a 0x1efc5888358966b 0x260c27a843300ce 0x19c3df8983098a))) (q (q (w 0xcb43a888ee89eb 0x2e4c3db49838652 0x2dbe19688ee9623 0x23bc165853b0c21) (w 0x1264194832d0c52 0x9ac47746299142 0x260e194832d1306 0x23bc5e6c2c506ad)) (q (w 0x34e26becd7d04ce 0x185c3dd8d858ac6 0x260c6be83589b2b 0x19c3df843309ea) (w 0x17842b9865480cf 0x96c4014433806a 0x263457d87a289eb 0x1d0c2b985751307))))) (q (q (q (q (w 0x15bc3dc4d7d8be6 0x145a701c7431bd3 0x19f40838019038a 0x9f413f82510d06) (w 0x70c15382ab13c2 0x38b43df4107806a 0x20ec70182ed0cfb 0x388e3b880670f06)) (q (w 0x378613f8de105d1 0x7ec0fc808712f9 0x8cc11b82b50562 0x70c6f080350a1a) (w 0x38de30a830b0bc2 0x38b63db85e11c59 0xd428682a50465 0x185430f433b8676))) (q (q (w 0x183a71dc30b0cc2 0x125c1b78e3f8a6e 0x12e40a184b5076e 0xabc38186e91c76) (w 0x200c286818f032a 0x1ee2401ce2d0bce 0x16ec4018e2d84b6 0x379c70a80bd0b62)) (q (w 0x1d0c3df8d7d0cfa 0xbb43d98e230eb6 0x19f63c180670ee2 0x34c35481fb0ced) (w 0x254c0dc82e70382 0x258c14089e113c6 0xd439287930f76 0x1432069c7bf0c2a)))) (q (q (q (w 0x1efc3c187431c5a 0x200e467877100ce 0x38c433a807f0d95 0x7e43d182370356) (w 0x378419d8e3703f6 0xd439287b50f26 0x70c2f0830b0c2a 0xac415b86e9093a)) (q (w 0x38b43df850d056a 0xadc4a486e88677 0xcec4c6850d055e 0x17cc3df875b1c5a) (w 0x1e0c33e8e031006 0xcee3b880670e86 0xa9a33ec035054d 0x19244f04803837a))) (q (q (w 0xd4173422f845e 0xaee15d88028c93 0x1b2a401c6151b59 0x130c45d425784ae) (w 0x7040de8a5093c7 0x254a6bec1f903f6 0x37a432a4e15861e 0x1edc07e8a929c47)) (q (w 0x2942549c80b02fa 0x21d4009809104ae 0x5f40c0805b02a2 0x95e39287b50f26) (w 0x21d415e810d0dd1 0x3f407081550556 0x265271bc18102fe 0xb8c4e44e3b80f2))))))) (q (q (q (q (q (q (w 0xd44058a930f6e 0x5fc03c813b1bd2 0x2cb415542e38276 0x5f403c80fd046e) (w 0xd44fd4a9382fe 0x1edc0e1883b0ee2 0xabc03387430eb6 0x95c19d824f06b6)) (q (w 0x1dc43df861505d2 0x95e03387430eb6 0x294433b80b5037d 0xd471b40b584fe) (w 0x7ec0fc8257199e 0x202c3db81c31b5a 0x1ef46f48615006a 0x1d0c3df883b05c6))) (q (q (w 0x6fe3b8875b00ce 0xd6c12bc0fd1165 0x8cc03c824f0302 0xb6c15342e38472) (w 0x202c3db81c30466 0x20ec3a18de9006a 0xd64127875b10ee 0xcec3b881bf0606)) (q (w 0x37dc72641bf80ce 0xb8a596c5e51bd2 0x22ec27f4e41806a 0x2cb659687be9c87) (w 0x13f427f84d91175 0x391e40587b69c8b 0x1d6c0df8b2d0bc2 0xcec3b880670e86)))) (q (q (q (w 0xba409d8a92837f 0x70c2b980351527 0x1eec1408de7165b 0x37a45494e4b8eb6) (w 0xa046f38615006a 0x142a549c7bf0f76 0x7ec0fc82b301ae 0xb9c06989630b2a)) (q (w 0x379c30a803505d2 0x2e2c3df87bb0502 0x392c54981bd0382 0x1ef43df875b0c2a) (w 0x35e0a1817c81a7 0xc3c43b8703141a 0x1efc01a80d30606 0x1d6c3dd82811bce))) (q (q (w 0x1efc30a8b2c81a7 0x1d6c3dd82811bce 0xcec3b88743037e 0x6fc0698b1100ce) (w 0x19c3a187710676 0x27840e18b108a17 0x142c1818357055e 0x6fc3dd8de701a6)) (q (w 0x1d0c3ad87710676 0x41c1a540d380ce 0x1784336803515ee 0x38b41a541078ae6) (w 0x1ef44678106837f 0x1e0c3d987250f6a 0x140403541078eb6 0x179430485310a26))))) (q (q (q (q (w 0x17842b981c30b72 0xbb4219433b8eb6 0x10ce3ad87b30cda 0x127c24b8561164d) (w 0xabc15b88fd0dd2 0x185c3dd8e2d0696 0x1dc401a81070866 0x34c03387430eb6)) (q (w 0x41e3d987830cda 0x6fa219c0671c05 0x1d0c3b881bf806a 0x142e3d9866d00ce) (w 0x142a2cac22d0695 0x1aa285c783119e 0x28363db89638a0e 0x7f42cb4a9381a6))) (q (q (w 0x1a0c35681b90b26 0xac40fec6730cf2 0x16541534597856a 0xa0417381f90b2e) (w 0x1ed454987bb1bce 0x1d6c3b880350e4a 0x34c30d80670e86 0x16562f987b30cda)) (q (w 0x165430b89630f75 0x1dc408387b70a16 0x149a083c78301a6 0x15dc28385a912fe) (w 0x10cc32a450b8bd6 0x20ec3368595806a 0x1dc417687b30f06 0x19e60e186b08b2f)))) (q (q (q (w 0x15dc283837717b1 0xdbc33c87b712de 0x18c431985bf0ac2 0x185c16e87bb09a2) (w 0x1d0c3ad87bd0b2e 0x1c0c18180d300ce 0x1e0c3b881070612 0x165e2688e3886ef)) (q (w 0xd42cb8de71c45 0xc0c3d9866d05da 0x1eea2cbc3090e06 0x165c30b8de50b72) (w 0x41c181830906ee 0x1d0c3ad87710f06 0x41e069861b00ce 0xdde03c813b1845))) (q (q (w 0xca41968c6b11dd 0xabc15e86e906aa 0x8e412783770556 0x15cc01a82eb0466) (w 0x14cc3dc45978386 0x15cc00c85150cf3 0x71433c85128033 0xaac70586a90a2b)) (q (w 0x7ec0fc80b50032 0x1c943da87930b2e 0x2d60e18573006a 0x7e4159801912f9) (w 0xaec15382ad03f6 0x1c943da879305ce 0x2d200cc1c3006a 0x378400c80b58502)))))) (q (q (q (q (q (w 0xca45b740198386 0x6e42da85928567 0x1dc215dc6a70356 0x199441d82ed0b2a) (w 0x1ee22cac7b30f7a 0x1e471b425384a6 0x70c3de80350472 0x1d0c41d864305ca)) (q (w 0xb963ad877100ce 0x1d6c0e1883b0cf9 0xb943b880670e86 0x382c6ee42e58b2a) (w 0x1ed411982530b2f 0x16d60e180350e4a 0xb942da81f90b2d 0x1c943da81c30cf2))) (q (q (w 0x1ef403387430eb6 0x165430b86431076 0xdf43d142e58ee2 0x1d0c0098087039e) (w 0x2146ff871086fb 0x94c1be8a51009e 0x1ed43c982390466 0x1d6c3b880350e4a)) (q (w 0x2b0c1b780670e86 0x34c2bb8ad704f6 0x1acc3d1404f8a0e 0x1edc4b78b3084a7) (w 0x1dc430b82e506fb 0x361447742e58b2a 0xcec16282cb0566 0xebc1dd82528677)))) (q (q (q (w 0x12d4315835484a7 0x8dc127825314d6 0x4ec1bb82af03ee 0x254c4f082e7055a) (w 0x70c19d87bb0502 0x15bc3ad80350bc2 0x1ecc0838a0d0f72 0x1dc4033874301a6)) (q (w 0x379c32a425385ca 0x1d6c3b8803504a6 0x19c3a1856f05da 0x94e3d987b90cd2) (w 0xb2c1598d9511dd 0x324c6d742e7858a 0x14043db81c305ce 0x185c3dd806b12c6))) (q (q (w 0x1ee42b782530c82 0x1d0c3ad877105ca 0x94e08380d300ce 0x85e01a82171c0d) (w 0x1952172c5870a29 0x17842b987b90cd2 0x1d0c3ad8771006a 0xcee3d982ed00ce)) (q (w 0x16c42fb81dd009d 0x8cc13d85070b52 0x1dc401a80670e86 0x16544b180d2809f) (w 0x378a0eec33b0f6e 0x37a417687710cd2 0x1ecc3dc80670e86 0xcec0ee8de68677))))) (q (q (q (q (w 0x1aa417241dd8eb6 0x70c10b82a71c16 0x1d6c01a87250f6a 0x19c3a1837d0f76) (w 0x94c16e86410c86 0x85e3b881dd0c2e 0x23f46d783a911a1 0x85c3de82e71c72)) (q (w 0xc0c0ee86170f76 0x34c3b8810704a6 0x6fe33381be820f 0xb6c2b98e2d0465) (w 0x1ac40df81c3006a 0x233c0df41dd8386 0x19c3a187bd0f06 0xd41a541bf8ee2))) (q (q (w 0x2f640dd804e842f 0x15dc283856106de 0x10cc4b782db0cce 0x20ec46781dd0f6e) (w 0x18cc03387430f7a 0x1c0c26d86310b7e 0xc0c08387830612 0x1d6c14087bb037e)) (q (w 0x383a027c0d30ee2 0x15dc2f585070b7e 0x94c2c987ba84a7 0x6f433986830372) (w 0x1c943da86b10376 0x18c42b085b10f6e 0x13c26d81dd0c66 0xc1c18483050e06)))) (q (q (q (w 0x1e0c46781bf0606 0x19c3a1875b0ee2 0x20ec3de810701a6 0xbac1bb82aa809f) (w 0x6e601a8239006a 0x6ec0e1850b0f6d 0xd7447741bf8f76 0x2efc2d485630c4e)) (q (w 0x25bc283850b1246 0x1d6c3dd80190f6e 0x9ec0df81b903ee 0x1ee20dcc75b0502) (w 0x6e60dc81bf8cc6 0x37da0eec2e30eb5 0xb8e0e18de312de 0x6e416d803503ba))) (q (q (w 0xd620dcc75b0502 0x6fc0dc41dd93aa 0x1eda0dcc83b0f7a 0xa043dd880b016a) (w 0x2d416d8e40816b 0x1dc421981b9054a 0x34c03387430eb6 0x2d6027883b0f7a)) (q (w 0x1d6c40580190f6d 0xd417182a68033 0x21dc0df85870eb6 0x1dc421980190606) (w 0x1ef406980670e86 0x6605a804f1076 0x1d6a0dcc4c50e4d 0x2eb20dfc83b0cfa)))))))) (q (q (q (q (q (q (q (w 0x131427e84fb193e 0xaec07f8674854b 0x19240fd81f90552 0xd439287b50f26) (w 0x1eec41d87bd0eb6 0x312c47740ff8dd2 0xd5c1ac895103d2 0x6f415280ff0606)) (q (w 0x1d6c0df81c30382 0xa9437440ff8e86 0x2d400c80ff057a 0x1d6c3b887bd009e) (w 0x6608380d300ce 0x31e431a85c501f1 0x124c69083d307a2 0x391427d88bb093a))) (q (q (w 0xc0c184870309b6 0x2d645084fa809f 0x1d0c7168801042d 0x12745ff404f809e) (w 0x1e0c02782b70dd2 0x34c033875b0ee2 0x2aa2027c019020e 0x3fe2dc82cb0566)) (q (w 0x12640dfc5611615 0x16e407f88fd1176 0x13c00c810701a6 0x359c31484fa81ff) (w 0x180c27d42a7893a 0x6e44a942b38c62 0xaee3dd875b054e 0x70c3db898d0a59)))) (q (q (q (w 0xe941cd89e10376 0xc0c1ab82b31142 0x379c4b985f30576 0x254a159c7bb0eb6) (w 0xd5c0dc82bb8606 0x1eec15382b3055e 0x1dc400c804f01fe 0x34c03387430eb6)) (q (w 0x18dc10b4019820e 0x70c723404f9c5a 0x1eec03387430eb6 0x3fe3b880190c2e) (w 0x3fc02782dd0d61 0x1e0c3ad87bd119e 0x19c3a187710032 0x1ac5818a0e809f))) (q (q (w 0x185c3dd804f131e 0x1dc400c80d3098a 0x16c4617404f820e 0x19e3dd85f90bf6) (w 0x39c5548329050d 0x18dc2fc80670b62 0x185c02787b90c82 0x34c08387710032)) (q (w 0x19e42d84fb08e6 0x2304196859d1be5 0x2c2c3198ac71036 0x13ec54784fd16ae) (w 0x185c3dd8c8b10b6 0xaf403340ff898a 0x1ba4262875b0f7a 0x41c00c804f01fe))))) (q (q (q (q (w 0x22ea033c77101a6 0xb9c50788fd0ac2 0x1eec262804f00ce 0x34c08380190c2e) (w 0x18445840198ee2 0x2e72027c55b13a6 0xa643174067806a 0xea423b40d3853a)) (q (w 0x321207fc8fd1b5e 0x158412941078a6e 0x85e03c81808373 0x13ea129c4b91ae9) (w 0xace20682a79176 0xb6e27e89e309fd 0x103454488bb1769 0xacc27e42e385b6))) (q (q (w 0xacc20788a08567 0x50c42d42e592e6 0x4ae09580c685cf 0xd32175c18b0e05) (w 0xff449643078572 0xcee27784790f5e 0xce21aec8ed0ec9 0xdde17d83010436)) (q (w 0xdf61af836308a9 0x24a219c3750ff1 0x169405e40938416 0x14ec30744778b3e) (w 0x29c126450b86de 0x164e2ba87a48a2b 0xcec27784790da9 0x1c34040883e8677)))) (q (q (q (w 0x1f8403e883e8b2b 0xcee19d8595097e 0x2bb436483fb0da1 0x15d42b987a88b2b) (w 0x16d632e87c28b2f 0x18a62f185df0ec1 0x1b7a33cc2690491 0x1b8a33ec9af184a)) (q (w 0x3692341c9af1476 0xb1c30546a7801a 0x158471746ad8b8a 0x1a8635085528e4b) (w 0x20aa393c5731399 0x15bc3d547b58572 0xae436047f98aea 0x20c36248018daa))) (q (q (w 0xc4c3ed483f8f02 0x184c3dd48778e12 0x25be1ba89fe925b 0xd3a4bec1f71af1) (w 0x19b441543118622 0x5160a4814492ff 0x21da0a4c07302e5 0x3722415c34d1056)) (q (w 0x1dda43bc009001e 0x1eb24c6c7db0c2a 0xccc0a449cd8c2e 0x132c07b816e8293) (w 0x3d419881708997 0x275618486ba81eb 0x25123dac6670f69 0x65c35d49e1821a)))))) (q (q (q (q (q (w 0x16f430549e3831e 0x11e42fd4a0d858e 0x10ca51dc66d0572 0xa0c17d44338bc6) (w 0x5e604881789527 0x2bb63528ac3821a 0x1eba585c7ef02dd 0x4e2588c7590572)) (q (w 0x17843ad4b2d81ee 0x1aaa314c6290f6e 0x2dbe0068009001e 0x2f6a5c5c18f1ae9) (w 0xd3a5cec3330662 0x4fc5724bbf867e 0x2400786a495cb 0x63c3804c23801a))) (q (q (w 0xdbc2b086a0984b 0x30be29d836e8d43 0x1822285c7130a15 0x185c3b54c4b8b7a) (w 0x322e10c86a698f3 0x3400785dd0d45 0x1d82649cc510012 0x1d922ecc5dd0bb2)) (q (w 0x2f6a64fc5d91b72 0xca466c4d7984e6 0x197c3ed4d85865a 0xca46374d958cd2) (w 0x6d40db82769b4b 0x26de4db87769b73 0x37263d5825d0d91 0x37762d18db30e3d)))) (q (q (q (w 0x37865ed86150e6d 0x379630b86150fbd 0x37943be86130ef1 0x37a61e081ac9bcb) (w 0x1bb26ffc3171bf5 0x1f3a701c6df0bc2 0x11fc3d74e0b86ea 0x11fc3bd4e0f8dce)) (q (w 0x38b635384ea9c47 0x38be37481930d95 0x370c36c81930d75 0x28140c48b6e9b87) (w 0x39061968dfa9c6f 0x391661b821f1775 0x1efa711ce230dc1 0x308a723c6f508f6))) (q (q (w 0x9cc3a84e4b84e2 0x383c1fd87fe9c9b 0x1ffe27484ef09e2 0x1c02707c47b0dd9) (w 0x1c22727c6e70312 0x1ea2729c6ef0312 0x1b9c3d787ab0d6a 0x5cc22380f89cab)) (q (w 0x1cac48c417382da 0x314c29d84a2888f 0x2eba72bcdaf11fa 0x13446a182fb1706) (w 0x52c258414d829a 0x1eb41fe86d2975f 0x1f6c55b87d69cb7 0xe1c2374e5d8fb2))))) (q (q (q (q (w 0x340048cda9cbf 0x1f8e19687e299b7 0x20761c3857d1039 0xcb42b1895d0fc5) (w 0x39862e984e492bb 0x9da731c3fb0dcd 0x2cd43b84e65844a 0x2904661890c9ccf)) (q (w 0x39ae0d1855a9cd3 0x12da736c6130e6d 0x1fa24d4c4b51352 0x39be1b683b712d2) (w 0x20603e84bf0101 0x39c6377847b0f71 0x1c0a739c13f11b5 0x84273ac6d908f6))) (q (q (w 0x22c5e24e7793ce 0x394c2728e4e978b 0x39ee0aa8dd09cf3 0x31406583a70099) (w 0x32e02f80aa809b 0x2fa6dbcdb70da5 0x8ac6f540bf803a 0x2f962f38be49bd7)) (q (w 0x30da398c10f0e61 0x15dc7224c378aee 0x392e1398e4a9c8b 0x21725cec3251739) (w 0x139c6fe485d8bd2 0x389e2f38e269bfb 0x257228ac5810a29 0x17b473d495d836e)))) (q (q (q (w 0x321e0718c869cf7 0x2c82079c1b701e5 0x6d42e54b218af2 0xe4e2bc83928b97) (w 0x3742562c2c91589 0xcfc3fb4dd18bda 0x39f62eb8a3a8fef 0x39a2219c5710865)) (q (w 0x175c4d04e698016 0x35f60ce8d7c9343 0x25ba393c3450e4d 0xd143da496f8ae2) (w 0xe062f783808f6b 0x8d22fcc6650bf1 0xcfc1a54e7f8aea 0x275e19e89d69d03))) (q (q (w 0x8e20cec19d14a1 0x174c2fd4239868a 0x536192814c94a3 0xcea741c4ab05f9) (w 0x184c58a433b89c6 0x141c2f585a689c7 0x37763298ddc962b 0x2cba62ac58118a9)) (q (w 0xd46de4b2f8bca 0x24e2bd80929b7b 0x3062734ce691bc9 0x177c4b74c198746) (w 0x14d6321853492df 0x275a34cc0350d31 0x15846f946678cce 0x1aac0c486da93af))))))) (q (q (q (q (q (q (w 0x87e10f86a69be7 0x1b82716c72b1c59 0x37f2742c6c30326 0xdd43b74e878106) (w 0x185c3614e898eea 0x1b82746c6d31d17 0x3a463788e8f8c2e 0x1292749ce1d1119)) (q (w 0x2a0420984ff167e 0x3a5e1878dac9d2b 0x29ca74ccd4f0ee1 0x13f274dc317062a) (w 0x2b1c27f4e9d9b62 0x3a861ff8dfc9d3f 0x1dd43b78ea38106 0xdf43c94ea58d86))) (q (q (w 0x13fc5148aca86fb 0x2b2e11489989453 0x1dca753c4c51149 0x1eaa3b8c77108f2) (w 0x1fb63f687cf0ae2 0x1a8a754c5b30de9 0x15ec2aa4eab98c6 0x13fc61481389d5b)) (q (w 0x232e19588ca9853 0x1af2757c6130fb5 0x34443824eb182ae 0x293443e89f09a23) (w 0x10a42574eb38852 0x2a2443e8a7e9d6b 0x15ac3ba4a7f881a 0x15ac3e04eb78eee)))) (q (q (q (w 0x11e46df4eb98f86 0x29ca75dc8ef15e2 0x1dd275ecbdb0c2e 0x3b063e88ebf8c2e) (w 0x3b0e3b986170f89 0x1dda762c62b0969 0x3b263eb8ec78c2e 0x1f643dc84790f85)) (q (w 0x3b3630b877a9d97 0x2cd43b84ecf8fba 0x1dc67618ecf08f2 0x68a59ac26b06b5) (w 0x15ac3e94ed181c2 0x23470c4ed38fb2 0x38660d18998811b 0x6bc038814b02e5))) (q (q (w 0x92410e804c80e3 0x3b561fd8dfc8297 0x1b6c76bc2bf1711 0x1b1276cc88b0d4a) (w 0x55425a4edb8326 0x17e276fc3bd1dbb 0x65c68542bf857e 0x6543704ee199ce)) (q (w 0x15ac34e4ee38ed6 0xeec6cb4ee58d4a 0x318a774c20b1dcf 0x5f2775c3bb12d2) (w 0xc947024eed829e 0x53c0a086aa9ddf 0x56c0ac86a49de3 0x27364e6876e9de7))))) (q (q (q (q (w 0x1c4276dcedb0dc5 0x222a77ac3bb0af2 0x153432c4ef782a2 0x15ec1068ade9df3) (w 0x3bee2c083f695bf 0x1616279858506a1 0x195277ec6170edd 0x134425945858b0a)) (q (w 0x3c0627a87e09dff 0x1aba046c57b0119 0x1945cb4f039c3a 0x3c166798780972f) (w 0x3a22496c92d0f7d 0x19c2744c0ed0c2a 0x16ba783c06300b6 0x1ec2784c0e701d2))) (q (q (w 0x65435c4f0b8c2a 0x63c7784f0d832e 0x1aaa778cceb02a6 0x6343624f0f831e) (w 0x26e24f1c9e30dfe 0x30cc55249b99856 0x24dc65e4c2b8776 0x32f61858dac9867)) (q (w 0x3c461dd85791161 0x297c388838b1211 0x3c4e00283bb0af2 0x23ce63488f31c61) (w 0x27763be89dd0e1d 0x2c020dfc369037d 0x2a46604b0182aa 0x8040064f158b02)))) (q (q (q (w 0x27543614201959a 0x32ca4eac34d1456 0x2ec2515c00b02b6 0xf2c3f44bb182a2) (w 0x203c37343cb86da 0x1ef427387ae901f 0x139c40787ae9967 0x3c5e60c8412901f)) (q (w 0x2756329863d13a9 0x12d278cc4fd05d9 0x26ca1dec3bd15a2 0x69c40c49b3813e) (w 0x30361c38c0d192a 0x12d278dc42b13f9 0x12ba065c57f0196 0xf445d64f1d8782))) (q (q (w 0x13ec78fc48910fa 0x3c8e20f8b069e43 0x34ce325863d1a65 0x2932792c2af1b79) (w 0x242222cc87d08b2 0x270c4fb4f279726 0x192c31e8473158e 0xe74552464b85da)) (q (w 0xc4c758877c9387 0x1ae2794c303126e 0x4545c84f2b8316 0x3cb609e8b689723) (w 0x23c43e84291499 0x61c4a74f2f8902 0x3cc615e8653129f 0xbb25facbf50eb1)))))) (q (q (q (q (w 0x3c666d48f190d36 0x5f2799c10f10f5 0x298c27e4f358952 0x203a79cc2ed1e6f) (w 0x32843b7480f84ca 0x3cf627387b09e77 0x3cfe0c381910d75 0x3d060d281b11471)) (q (w 0x3d0256ac11315a9 0x3cac36c4f41834e 0x1b440c886ee9e57 0x3d0656a8f409e87) (w 0xc3270cc1af1c31 0x33440d0c1a1035a 0x38627a2ccd1034e 0x168425b4e19834e))) (q (q (w 0x1efa2d0c3c113a6 0x139c3804f3d9e7a 0x88c03b4f478e06 0x1eec27387ac9e93) (w 0xda43258bf49e97 0x2f567128bd48c97 0x94712c1171952 0x5fc0be8a331326)) (q (w 0x2a0a7a6c1570d7a 0x139c4b8c7a912e2 0x19642f58f4d0032 0x21944fb82bd08e6) (w 0x2a3c6598da917ea 0x2fd678c82ed1e72 0x2fd47a585b30c95 0x3ce41768da9151e)))) (q (q (q (w 0x2a5478c8f3d1966 0x3cf2325cf3905da 0x131c4fb8f47129e 0x13fc5478487098a) (w 0xf9443281d10cfa 0x3ce417686530c96 0x2a5665481828c97 0x425fac67d06a1)) (q (w 0x289c3574f198322 0x3ce44e18da89e9b 0x78c1ad464b8c96 0x1d6c27387589b53) (w 0x1b9c27386e89e73 0x642738f3a9e9f 0xb6c3254f3b9e72 0x19146bb42db85da))) (q (w 0x4cc0f780be8c8b 0x13dc087886910f2 0x11aa325c2db05da 0xb6c17684f71e6a) (w 0x35de27d82ec90f3 0x3d46176848b09f5 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,95663820357678),(11,13892796561),(12,14362820694),(16,109962371203209),(17,557135889458902941634789490828),(26,516155),(27,13893157039),(38,53198934853679317580349574),(39,1071980970021306507),(40,6494033123002691993736),(41,170160791865559531420650877358519016087566),(44,111611974123661),(51,4722884457306845331515),(52,24180287482403236169760779),(53,139104933011682),(54,130855776501902),(56,56826155128963164049391750),(62,9298086833846011830353),(64,76169927396920719559073873),(68,12550643854),(70,96768768483467),(71,9335169527060629192904),(73,842269348726972551),(77,123708951093393),(80,8781582535272575656075),(87,4612231017210392829981),(90,139103322177736),(91,4353895520541424107599),(94,136905574211810),(95,114910240563337),(96,8302025728453292302481),(101,591805162361989734864121880710),(105,139104060121269),(106,15101198493),(107,1286294),(110,116560246309013),(118,9298194954321929101383),(121,869294244422115472),(122,9335043392731394293913),(127,9335174031210347692209),(131,9335174031760305217724),(133,1121529363223486666),(143,5571448188348534546502),(149,65591900248762061748813964),(162,7896048723000072126550),(164,9335043388333347782801),(165,4827649293459813953034050209955974),(166,1139543760994525341),(175,4722875442959758254112),(176,7084252339176946802713),(178,954867036932235413),(179,121508115734677),(181,121508719665298),(185,56826155056903920744022156),(188,84672462856327),(204,10847144907794660253702),(205,1342104577746755594),(206,2028404386284037923462673126735878),(208,614092617205145550898492162182),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,113256207884342),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(220,9335156016812308357286),(223,139104597319885),(226,23757471843),(231,74357719596934552016502918),(232,12885680192),(233,126455112851590),(234,126455515504774),(238,58337607267607619496656934),(239,8781442908837834277003),(254,1382812280044769598609393984000422480145874978),(256,71938207521027039251513483),(264,837765199746654346),(267,1228815),(271,130304208887976),(279,34760712756848120325087279),(284,4058531420036948869134),(289,134704738697416),(296,117269494144196338226946082),(297,995357646566055968),(298,123709890822301),(299,6825975415691614281766),(300,38688024583653881232490513),(303,123616834470152191827386402),(305,116009685147786),(323,102266662445202),(324,133052988022930),(330,102266997989522),(338,1139547061408768153),(339,136904298954956),(345,136904298954897),(349,851243555451494426),(351,36574359997414816984080409),(352,36573252854964684002082833),(362,1112523810752897176),(365,1704031),(369,16711950481),(370,139104932864145),(371,15101296797),(372,549472143847866394),(373,7895909072372920229905),(374,1835103),(375,12550643862),(376,130857051988138),(377,130306356682952),(378,508960090113040416),(387,38690090632502035968614432),(390,74962477686174994006343846),(392,38688024583647284028506141),(413,5111781300645142238344178762965024),(416,12013715603),(417,3800425643785434161174),(430,8928787148155472281654),(435,14765670557),(441,11745337483),(443,76169411027718040785748122),(446,963835197752107030),(448,1040449725516693654),(452,74357719524866509396623495),(457,1035945575999725768),(459,6604483882421463040082),(460,113811198754963),(472,869293696008462390),(476,1013425378637856907),(478,1071977671553573003),(481,8781713152855103619244),(482,1121529913381937353),(485,1090001416717254861),(486,129755929600175),(494,9187586567820849717429),(498,16040599647),(499,963883579619401744),(500,74356870938581184680190095),(503,114363102503110),(504,10537255051),(522,123159329751184),(523,139100771664029),(526,1522279351851835410),(537,3800470679781707800623),(538,1261583),(547,76473745663672969002844328),(550,309521584070567438007828676663),(556,135804787302615),(557,9187577558422571786409),(558,1695883),(560,76473671750585440714416270),(563,1112498519569260690),(570,1135040162172682447),(571,136905506840755),(587,136903761952921),(592,1117015867454570701),(605,1531919),(606,15100780698),(613,959353042628714636),(615,14832697501),(618,1013428677441200273),(625,37783285812534644101070910),(626,4501537040870077489214),(629,1139516821147631786),(634,4612194960923368480800),(641,11745411211),(642,932357836364963985),(644,16577749207),(645,626472924587507460705424441513),(646,562985691509096496),(650,932341341542989959),(655,71939609572669027589111950),(656,954875282531164297),(661,10335953035),(662,1108013067185733798),(666,309521584070648515997811310680),(674,16510722219),(686,13892821137),(687,1108003719524958361),(690,1135031362455199883),(705,121510599155912),(706,174244844984060350260004697923757833388064),(708,304568917292938266871140769830),(713,1008919573678522415),(714,113259362132049),(715,126457662529583),(720,9113786077974189170827),(721,1531967),(730,123153960378464),(731,4169401061505165893649),(741,9298280542513239957673),(748,15436013683),(764,4464643554371925901368),(770,15638143161),(780,1751968433023369274),(782,7379494858986439647366),(784,13892763783),(785,71939572746743123132670154),(788,15436791927),(802,4612208488217139748893),(804,549472143847866410),(805,995413725417734239),(819,544971292731113504),(823,14351864145614343323654),(824,71939572733228475556675718),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,8781438404139701903502),(829,14564368591),(830,136349642924089),(831,14499591230488700059682),(832,1837536825943408698),(833,1116998270905163831),(834,11745312907),(836,3186987),(837,123709488234700),(838,80273610948675),(839,8966180596340978229422),(840,7969822201690302128264),(841,3219795),(842,648561780674912271),(843,1089994819244777677),(844,436884901942657053),(845,123709890961623),(846,1035908187906162790),(847,1094493471136932041),(848,9335124482267390009544),(849,1089951383434608754),(850,80273610948720),(851,98967590625448),(853,702641815480746012),(854,9335174032858675585177),(855,1116972981198831736),(856,544971292731129894),(857,508960089509019662),(858,4464621029226963206169),(859,436896997308817433),(862,12617998490),(863,1094492917286953099),(877,684627416971264024),(891,1035951066040360999),(904,8781668103664690380938),(905,9335174032859615396053),(906,9187586561771723751605),(907,8523413693780991524998),(908,1116998823077904536),(909,123709286916303),(911,102266259095598),(913,16309403879),(914,1139541561501655210),(915,463901001410535438),(916,7933045819780329840787),(917,98968060395688),(918,963853893275631759),(920,118207634554904),(922,1013429227197423769),(923,1135006073687965820),(931,1090001967546941642),(932,828755250638954631),(933,4353827965996922167366),(935,73147133372155319469334667),(936,136902151110825),(943,8265069165717538734161),(952,74962330049162661013184601),(986,4464621008333423632416),(1009,139104597057709),(1010,1008901983707070513),(1011,864786795631353905),(1012,1089992070465749194),(1013,508960089509019718),(1014,15436726383),(1015,14832836817),(1016,1071970524325290126),(1017,61056436064227560790884384),(1018,15436464239),(1019,4722659247634904252433),(1020,13825335343),(1021,9150621011627119288416),(1022,9150621011629736509529),(1023,614080524773645482245093031968),(1024,1116971876787626000),(1025,562982942729912346),(1026,38689795484596856347164689),(1027,1139547611231625431),(1028,119311441690777),(1029,1990887),(1030,12886327359),(1031,5030547658945150379218541473955857),(1032,38690127764709004070862910),(1033,138547123159105),(1034,14765670607),(1035,74962477686174994006606022),(1036,1040455773166624934),(1037,119311240405195),(1038,8523373161384681005198),(1039,116562259992721),(1040,86321931640974),(1041,102816082608270),(1042,33249260347934903160397866),(1043,16309346511),(1044,9039999101684854522058),(1045,623968932629455880021015388192),(1046,702623118883528763),(1047,10134642830),(1048,1204366),(1049,10268819591),(1050,9334921798839721664636),(1051,12886425663),(1052,65289816507438526236926088),(1053,16644751479),(1054,16644882551),(1055,7600923328665922953231),(1056,1094477525801844870),(1057,9113727496545490886798),(1058,34156212980577554080808998),(1059,1108003719860527254),(1060,36574359983911165934223398),(1061,16443416783),(1062,95667175825457),(1063,139104596893867),(1064,4612113896130075885600),(1065,995401079087431744),(1066,111610899841052),(1067,9335043399328464060556),(1068,123709823803595),(1069,15101296794),(1070,1121523864993988761),(1071,851266649557827642),(1072,14429921343),(1073,963883581632667694),(1074,123709018415257),(1075,15503909039),(1076,14429659278),(1077,14429667481),(1078,86322065752118),(1079,84672663699510),(1080,12953518253),(1081,13892968602),(1082,963850593868234838),(1083,810742502202146832),(1084,995413728437649503),(1085,11745280145),(1086,123709622509772),(1087,657604169670508590),(1088,4722659249834732945440),(1089,837755852756664378),(1090,8264992611671437213754),(1091,86322065752122),(1092,1134987379708313724),(1093,864771402066083904),(1094,1008886590141939808),(1095,837749804301860922),(1096,9298010295745849467036),(1097,9298028310144627409052),(1098,138554371612865),(1099,139103322177743),(1100,1040449725382910154),(1101,123709890896079),(1102,130857051578507),(1103,139103322103961),(1104,139103322218696),(1105,113813011087535),(1106,139102986444973),(1107,9076766473647597731975),(1108,133605160050886),(1109,16980385946),(1110,8264798949191549976654),(1111,60148413452881787332517935),(1112,1071970524324905102),(1113,6825826766117115576342),(1114,12953493680),(1115,106115020210320),(1116,62871522186868501603516555),(1117,136904298930380),(1118,16980386000),(1119,977398780709625990),(1120,1139534415347220690),(1121,15101264077),(1122,136353267245134),(1123,117660630048832),(1124,80273610948662),(1125,106114617548957),(1126,139101174358189),(1127,1117010368217661497),(1128,16980353224),(1129,1117015867252219958),(1130,113811198787734),(1131,64684652643872754857623598),(1132,9335174032858675609781),(1133,13892796555),(1134,13893066891),(1135,1013394037120024630),(1136,1116977929001156728),(1137,67706967152371985896177710),(1138,12416393279),(1139,1071970522580246698),(1140,7896048721899956518998),(1141,8781496958631842013354),(1142,563016481593065532),(1143,963869287847886934),(1144,117661636952203),(1145,1112512816911360142),(1146,123709622001783),(1147,102814606057614),(1148,10336018579),(1149,12550611091),(1150,1139547611231617208),(1151,7084238850922750935098),(1152,103366643761291),(1153,869297544769192109),(1154,1139516821147631770),(1155,12550586510),(1156,16242229475),(1157,864771402401169472),(1158,14094393483),(1159,78624410157102),(1160,1112491924110303398),(1161,96217603424395),(1162,102816082477195),(1163,96218408665227),(1164,1139547611231699122),(1165,16510476463),(1166,544999334170386520),(1167,2015343),(1168,1121529913046393045),(1169,133606502359210),(1170,684625766025912344),(1171,1228947),(1172,106115355795602),(1173,139103322128538),(1174,1135040161366630486),(1175,1139547611231748312),(1176,136352327802993),(1177,16644833409),(1178,8154433764214355206280),(1179,1134992872366907451),(1180,8486340029205837258813),(1181,8929061886975671803965),(1182,133605764030665),(1183,927847088032440384),(1184,106115422945461),(1185,589317493596317650356737802382),(1186,927821796849270862),(1187,106115422920879),(1188,1121531562246471833),(1189,138554371612844),(1190,1040445877024571527),(1191,4611978786491785781273),(1192,136351858401432),(1193,517946946456313882),(1194,12617998514),(1195,14429937817),(1196,136352328261805),(1197,11476877451),(1198,1139547061408506029),(1199,14429937811),(1200,118211661627592),(1201,139104933011687),(1202,103366643761203),(1203,1720459),(1204,1135037963149484234),(1205,9298010295746184970396),(1206,8781699644256654278824),(1207,3837386685927263756335),(1208,569517103203227855270399557688),(1209,139104932864208),(1210,117659421818943),(1211,1532046),(1212,1761427),(1213,4169401061505165950993),(1214,6309281904905026920462),(1215,34155733365231638236487712),(1216,12550815914),(1217,963836297800761422),(1218,118211057508499),(1219,1117028512710705267),(1220,6789199049178161004692),(1221,10335936647),(1222,138550948356208),(1223,136905774481494),(1224,135797740027990),(1225,117657945956491),(1226,1286286),(1227,9187550532427432263849),(1228,1135037963149082794),(1229,1089992070465708237),(1230,37783433413511580656222258),(1231,123155705282656),(1232,4464503913093844484121),(1233,123709823746201),(1234,11208343687),(1235,1139531664621772981),(1236,9298167931629888307354),(1237,6161743979463638966294),(1238,123709555384477),(1239,1116976274834137143),(1240,14429569159),(1241,130855844044939),(1242,130857052004522),(1243,837748699420827695),(1244,76473561092630749182853276),(1245,4169256924873861890073),(1246,14765670587),(1247,589313866818858806467603021958),(1248,35667111987164711735386134),(1249,119310971953353),(1250,130855776862350),(1251,1112442440247590937),(1252,33249260347934903093248014),(1253,38688024583653332080656413),(1254,1089984372004577358),(1255,14161232019),(1256,1089988771796639898),(1257,130857051480203),(1258,460560848034297685017696337952),(1259,9335070427526318096539),(1260,134156727894231),(1261,9113623928597871190151),(1262,623978000606386388388121346080),(1263,9335124482267993948349),(1264,7600747692134249873486),(1265,864776900026572833),(1266,36876591447815424003498039),(1267,1400971),(1268,16712130787),(1269,1139544311153000629),(1270,37783433413511580656353362),(1271,139102315430088),(1272,74357424381469331744735432),(1273,36574175471427834958241839),(1274,70424282919606135317520431),(1275,121506236194840),(1276,4612217505313207337019),(1277,5571448169104933314598),(1278,120960373448851),(1279,35667370430758767548620847),(1280,1071960626908471438),(1281,1071952929991499918),(1282,810742502202212376),(1283,4353697344013394558998),(1284,139104530112714),(1285,8929021365024385925136),(1286,9187586567820849619097),(1287,1139547611231781084),(1288,71939646596776409152430217),(1289,12013748371),(1290,465521978325794411181884497958),(1291,6973445756352802979872),(1292,1532054),(1293,1108013615867830422),(1294,9298248997517256466510),(1295,15101264079),(1296,16712057047),(1297,10066968622),(1298,14094557338),(1299,13892788359),(1300,68009751991583457846370444),(1301,1089988771125354635),(1302,1139544860908855483),(1303,133605092442251),(1304,968379483135492160),(1305,136355885326525),(1306,79169199677487),(1307,4353868498943659786262),(1308,76171477328801312108085426),(1309,36574359943371621388525623),(1310,91819556847751),(1311,113810661916807),(1312,14765482123),(1313,9076770979996004589718),(1314,116012101058702),(1315,133605092835482),(1316,1040449725315760270),(1317,123709890961608),(1318,15101214925),(1319,7084252354570109820987),(1320,4722911475606074622008),(1321,316949224417054773988259455001),(1322,1108003719927357575),(1323,9076793497994342793366),(1324,114363102478511),(1325,14429610126),(1326,864790646137094288),(1327,13893157006),(1328,14832722070),(1329,15101305032),(1330,1802379),(1331,1139545961896976571),(1332,14094540954),(1333,133056746307754),(1334,1071970524325265543),(1335,9187586568371545243848),(1336,9187586552975295127721),(1337,1089970077414260850),(1338,968389381491712064),(1339,14563532854),(1340,1135043461982617789),(1341,1040449725517127830),(1342,131404593012880),(1343,9076811512392784724113),(1344,1117016417008984216),(1345,117661569515615),(1346,4340792216068984735397028978540558),(1347,10403078286),(1348,123709286916241),(1349,133605160050838),(1350,7896134285344537362527),(1351,15101296841),(1352,1035941169227751463),(1353,1094478076094881946),(1354,806229005225246854),(1355,139104060383445),(1356,569514681883551200008930410510),(1357,16980222106),(1358,1108019114164330709),(1359,1108019114164265114),(1360,4722659249284238778385),(1361,553978492321464352),(1362,13960339654),(1363,4538335941879778246681),(1364,139104597319868),(1365,1121531563521802409),(1366,1108003719927636118),(1367,968389926616694843),(1368,15101173914),(1369,133056142303399),(1370,123709823754385),(1371,4612231017211601076286),(1372,9187586557925178097814),(1373,4464404833902378024992),(1374,36876591438814822623879230),(1375,1022428728394137754),(1376,124808664146098),(1377,84672664182919),(1378,1013428676367556761),(1379,123709622419609),(1380,16510673103),(1381,9298231000168224235690),(1382,8781519472781755277454),(1383,8486434615247936536710),(1384,1071971074416271499),(1385,38690127778218153685532734),(1386,1108019113493192851),(1387,139104194674893),(1388,1139541562776740045),(1389,13892763793),(1390,133056008208589),(1391,15168037003),(1392,133606233923782),(1393,1466515),(1394,86321730297995),(1395,12617998506),(1396,106115221495953),(1397,1035945575999725773),(1398,5682286305719610327152),(1399,139101174431901),(1400,1116991675178483832),(1401,38690238350587407785787421),(1402,7896075761641877528662),(1403,4464548950739855573017),(1404,1139547610761756872),(1405,2015439),(1406,544997684231815238),(1407,869293696008708231),(1408,13892763787),(1409,16510722275),(1410,9187577553475373555912),(1411,1040450275608510671),(1412,1094477525802115206),(1413,8006828266634064593036),(1414,837768498281513023),(1415,1108004270019068039),(1416,1117005962520567865),(1417,13624361099),(1418,134156727935186),(1419,1228939),(1420,1163287),(1421,4612122919273658318877),(1422,85220540768310),(1423,1071971074416656519),(1424,1035945575932084363),(1425,74357719524868162489761927),(1426,4722911482202070376473),(1427,1139547611231781064),(1428,15906521293),(1429,9187586567821520969938),(1430,7969952807728763314312),(1431,1121529911972421813),(1432,2015463),(1433,103366643826845),(1434,106115221545129),(1435,134703127953589),(1436,609138438975003871660595593416),(1437,74357719596934552620490887),(1438,139101174456504),(1439,15101239504),(1440,8781686124661746294989),(1441,8486515701484525052104),(1442,1121520017039106255),(1443,106115422855322),(1444,76171477328801312108347602),(1445,136903762043084),(1446,115462278439051),(1447,4169428084752130891850),(1448,111064097464474),(1449,1892567),(1450,102266258841655),(1451,1139544312227045589),(1452,123709354033359),(1453,4722659247085215547417),(1454,106115422896285),(1455,4353940565334864707654),(1456,38690127728669760617431095),(1457,14564368538),(1458,120956816359563),(1459,106114684657821),(1460,8117522241875204046988),(1461,123708816728209),(1462,1433739),(1463,810742502202245148),(1464,9335115471767922434203),(1465,15101198541),(1466,1071980969685639343),(1467,16712057063),(1468,869295894830579856),(1469,9335174031210012442829),(1470,12952510513),(1471,102816284008595),(1472,1040428282691272873),(1473,139102516641946),(1474,1135040712263958730),(1475,138553633398988),(1476,508942495779250208),(1477,4169401060405050613789),(1478,8929093429219252453522),(1479,134706416558269),(1480,14429593735),(1481,2040039),(1482,623997044508990746100739088568),(1483,1071971074416402571),(1484,133604220297363),(1485,8781690624412680052871),(1486,1139514620849135674),(1487,8781690624962771632329),(1488,9335169527061367455956),(1489,8117544759873340907660),(1490,1108003719927160967),(1491,98416626581638),(1492,1108004270019068057),(1493,139103053611165),(1494,9335169527061367455961),(1495,990907380299702411),(1496,14765695123),(1497,127008090284167),(1498,15101264085),(1499,9298276039463368556754),(1500,8966158070648139268300),(1501,133606502359242),(1502,1139544311555875029),(1503,4722659249833994739744),(1504,1108004270018969735),(1505,1108004270018576455),(1506,13624287371),(1507,130855776862347),(1508,103916332540050),(1509,851282595832750218),(1510,136902151209141),(1511,1094492920508293259),(1512,837765199746654363),(1513,1117028513717321907),(1514,9003105585495996055699),(1515,16712098030),(1516,9076870067985174831270),(1517,837768498281513018),(1518,14765605051),(1519,1139516821147566234),(1520,139104529899677),(1521,842269347451846790),(1522,1121523315305357481),(1523,133053592002706),(1524,8929066403223441719442),(1525,1089973925570625682),(1526,4464621029226963197977),(1527,71939425118740739381379227),(1528,74357719601440902301991080),(1529,133055068405939),(1530,74959009202801907127943200),(1531,9335119975917305544858),(1532,74357904041835846471565366),(1533,136902151110809),(1534,11208450182),(1535,16980386008),(1536,1163403),(1537,1139531666232508604),(1538,9187586561773535764633),(1539,133605428011155),(1540,139102986395821),(1541,1139547609687875765),(1542,74357461274957478961954950),(1543,7489887057315329925199),(1544,139103389196475),(1545,1089974476467503274),(1546,76473598085222827482841258),(1547,623997044508990743351691714761),(1548,9298280544713001541833),(1549,139102986281117),(1550,1121523315305160857),(1551,1187979),(1552,56220806572727744059539488),(1553,98967590600816),(1554,7600761173241754034209),(1555,1121529913046163637),(1556,557138306461838821665126088838),(1557,113812876869786),(1558,102816284008602),(1559,1121524414548639913),(1560,8375353294700285845542),(1561,76168082447750338074509344),(1562,139104597016733),(1563,133606166577322),(1564,8781519470032237764750),(1565,4722803379867624931353),(1566,102816283836555),(1567,680124364347875382),(1568,38689795484596856615600145),(1569,102262970998838),(1570,38689795484596856615723040),(1571,14094516411),(1572,102816485294234),(1573,9187586567821923385525),(1574,103366643761309),(1575,7449731126),(1576,98967590600758),(1577,1108019114164297941),(1578,114363102445743),(1579,1094478076094881962),(1580,8781442908838572466311),(1581,103366643802266),(1582,133606166700245),(1583,10268860558),(1584,15435948086),(1585,14765605011),(1586,8781546491630270398599),(1587,74357719601440902301999273),(1588,123709823770769),(1589,106114684625049),(1590,106114214731921),(1591,106115490029721),(1592,106115020071065),(1593,106114483200145),(1594,106115221594269),(1595,869298643206905910),(1596,864793391291850816),(1597,8597119583838369095820),(1598,10268844167),(1599,842269347720315015),(1600,103366643761299),(1601,66498447057536491931697290),(1602,139104597115068),(1603,103366643605651),(1604,869296444452053046),(1605,98967926169768),(1606,33248374904215516744040465),(1607,139102315413658),(1608,134706416214162),(1609,1089970077414260855),(1610,9076770979995400331402),(1611,40878588655868441953462502933706235926),(1612,102816082411655),(1613,14161174670),(1614,139104060448956),(1615,16242229367),(1616,3505174140419878133785),(1617,9298023808193931870364),(1618,74357424376962983069401231),(1619,8265109701964690702432),(1620,98416425255046),(1621,35666890743346460969328665),(1622,9076892583233458749586),(1623,9076870067985174356103),(1624,16980197533),(1625,1117010369157464159),(1626,609139950058419345058776113286),(1627,133605831139506),(1628,1094498968694898834),(1629,1089973925906169995),(1630,4612235493320014774298),(1631,6161892629038070423602),(1632,8781438389294415822982),(1633,1089992620221554834),(1634,869298093853868176),(1635,11745280135),(1636,8264830478787793731680),(1637,10335993871),(1638,1013431426220679325),(1639,5276264235128024588326),(1640,127007553347719),(1641,1139547610023665871),(1642,11745304711),(1643,436896998114123801),(1644,124806650757288),(1645,98967590600871),(1646,1253523),(1647,6826088037025628405894),(1648,8781460923787441963176),(1649,8781492448984833540251),(1650,842266598605668486),(1651,864787345521631296),(1652,99517547561103),(1653,864793943195304000),(1654,38689205319407381053177873),(1655,837765747757408319),(1656,9076892589831937900710),(1657,8486466149785069477952),(1658,9113786052680387977280),(1659,9076892589832005279910),(1660,68611004906682929195573286),(1661,102816753819818),(1662,1071958427885191337),(1663,9335142475223274987690),(1664,1071952930192801934),(1665,1139541562776576173),(1666,139103388950701),(1667,118210050777223),(1668,1008891537675518010),(1669,96217066496016),(1670,837754752641056826),(1671,6420169582762187407393),(1672,9150593952648576835612),(1673,8929151952371149840465),(1674,616568497468111685797872550038),(1675,792729753094520974),(1676,4464621025928226742289),(1677,1117015863091470423),(1678,8781686108716679946410),(1679,1135040155125457008),(1680,1013422628717961364),(1681,16309403863),(1682,1139544861244334261),(1683,14429692051),(1684,1117015867252736089),(1685,9335165011364226236568),(1686,4353868498392762753046),(1687,118210855911559),(1688,111611907031174),(1689,977347647378284600),(1690,1071953480082710663),(1691,12617998475),(1692,1139547611231781052),(1693,53199082445646305766228104),(1694,14765236363),(1695,1139516821147680944),(1696,1139547610761617589),(1697,120960373448861),(1698,136355079987368),(1699,133606166700233),(1700,75264709141078651300077737),(1701,13960339598),(1702,1116961434917298230),(1703,9150422813659485626426),(1704,1117010365533331510),(1705,941364485729673359),(1706,136355079921832),(1707,2015407),(1708,117112015798416),(1709,7896134288640320413774),(1710,74357535124984718876623054),(1711,8929233021562488823895),(1712,1139516820946280621),(1713,1071984816164249742),(1714,1121529913046352050),(1715,136902151209113),(1716,1121514518809747640),(1717,35667112144808293027143702),(1718,117660629778495),(1719,16309346479),(1720,14094123101),(1721,84122774093878),(1722,508960090381475872),(1723,14765719647),(1724,58337533795946528882434106),(1725,4464548966684519170080),(1726,247607957310063223079140941863),(1727,139103322062995),(1728,128108541386920),(1729,616567892525631574062749122728),(1730,1139535513248047272),(1731,16712057059),(1732,123709823328401),(1733,103366643810479),(1734,106115422830749),(1735,133605160050823),(1736,4612194978516896579613),(1737,7121285483450149871763),(1738,16912490593),(1739,124258371362986),(1740,1135037963149123754),(1741,10335526995),(1742,1040437629345456297),(1743,1139513522210095258),(1744,133605092581515),(1745,10201063448),(1746,139101174407321),(1747,1040448076115468492),(1748,106114684625063),(1749,927840490828922958),(1750,549472143847800858),(1751,1139547611231748280),(1752,8929215042904819138769),(1753,12482764847),(1754,1139544861982597307),(1755,8929151952371149299727),(1756,99517682008208),(1757,4058752127206894788655),(1758,517946396499173398),(1759,1008905284121591904),(1760,47153494062834282639663137),(1761,702645114417979425),(1762,66498447197157976588845200),(1763,517946396499173414),(1764,927820693310414895),(1765,33248928387619565565501457),(1766,1035926881885814886),(1767,1117019159478525991),(1768,133605092442262),(1769,133606300901577),(1770,133605092892873),(1771,57126467852216594332057647),(1772,9335160520411197169845),(1773,299617156619161784526542594073),(1774,1425471),(1775,35665599340639317773172755),(1776,9297996781647895527547),(1777,4722915986902753198139),(1778,138554706968699),(1779,133055269232695),(1780,111611772813446),(1781,105562780344367),(1782,16644055105),(1783,8302030247994227081244),(1784,106115489980561),(1785,47153715432770366409023521),(1786,13825065023),(1787,16510361695),(1788,9150688561780017922200),(1789,106115489964177),(1790,463918595744325646),(1791,106115422855313),(1792,7895913608963064643670),(1793,126454038716440),(1794,12617998493),(1795,33247747701406211737231398),(1796,102816082534545),(1797,1035889492785487943),(1798,113812004118673),(1799,8486186877131357364311),(1800,10537345171),(1801,6973445756352803045424),(1802,4612203964823819755546),(1803,11745312913),(1804,1135037957780095110),(1805,14765645971),(1806,10537279627),(1807,130855844044935),(1808,12953542813),(1809,9150422813660022513722),(1810,4949509646834531403560874140582022),(1811,1121529913381609641),(1812,4722659249834733010976),(1813,562985691509096480),(1814,9334921798841533825192),(1815,7895891089862395871265),(1816,123709555335313),(1817,123709554925713),(1818,123705595469969),(1819,54408008319310178454085665),(1820,1139547611231649980),(1821,1286159),(1822,8966081495707960393785),(1823,9187586561223780016312),(1824,139101174341777),(1825,136904298856652),(1826,133606166577325),(1827,9298122867041077305433),(1828,8781686130709462900941),(1829,869293696008462448),(1830,136902151053457),(1831,7600761203479598972961),(1832,770182610516664346),(1833,702645112270495777),(1834,74961887246206007857758264),(1835,42041886295829223657404390413010542744),(1836,136902151151773),(1837,8929151952371149709393),(1838,76171477310714887801651262),(1839,9076838534540707881110),(1840,36876702119275416791932990),(1841,7600743167640612773912),(1842,1067450430144184464),(1843,1089988770051088470),(1844,1135040161366761595),(1845,8781668103662005731462),(1846,9297969755651815989363),(1847,9298249015116489736397),(1848,963853890657984601),(1849,13892821131),(1850,7895909108658951888924),(1851,102266259734699),(1852,510078449900901346236191719457),(1853,133605092409483),(1854,4464580493531110973495),(1855,2914864813214439653390),(1856,4722659249834531618863),(1857,995407130697097386),(1858,6862873421734660751393),(1859,3800421136337515962385),(1860,76170813065839330475040839),(1861,837748703783444496),(1862,1089973374069727248),(1863,837753101829955608),(1864,1089973374606598168),(1865,8264848490437457002592),(1866,74961702814823761507975312),(1867,4612235490020338933786),(1868,9150548933144977547322),(1869,8929093430319905046642),(1870,8929237562552424775892),(1871,123709018439833),(1872,4169428079254035374094),(1873,4169428079254035619857),(1874,569514684613822455750634979375),(1875,139103321989293),(1876,9297843626821280489496),(1877,8929215034653381017714),(1878,129757540114602),(1879,138546720432240),(1880,1540283),(1881,74357904059871140869947592),(1882,133605428486346),(1883,126456320352314),(1884,126458870489184),(1885,74961665921321318558793817),(1886,8929061900173704495227),(1887,1035930177131929702),(1888,1089997566144110694),(1889,1089994267609227360),(1890,1139541011410165914),(1891,102262836715632),(1892,133053390217328),(1893,1117015867252408409),(1894,1116994970424639603),(1895,1117025760978100344),(1896,770200758566076550),(1897,136354877866095),(1898,4169428084752130891790),(1899,4464621008332886638617),(1900,475414919653802221417068355616),(1901,7084234350619175419937),(1902,14765605003),(1903,14765645963),(1904,7084337934513203847201),(1905,7084387477404552478753),(1906,1035908187906162799),(1907,124258706907306),(1908,124258707005615),(1909,1135037963149369491),(1910,12550586515),(1911,16980074653),(1912,7084391982655930638369),(1913,102814740168816),(1914,1017927327722881162),(1915,864776349868408896),(1916,16510640331),(1917,932356186829086862),(1918,927843786075037774),(1919,139102315061402),(1920,623996737628375285744263356448),(1921,9150292205975515480184),(1922,8486466157489234174016),(1923,71939572733228472402534534),(1924,1108019114163789971),(1925,1135020364050055227),(1926,684626314707607585),(1927,47153494035810483368894497),(1928,13892796558),(1929,8929156479064548163719),(1930,932341339932147846),(1931,623997044508990739502998323344),(1932,44131105699797613446176793),(1933,120960708993171),(1934,14765670539),(1935,76473487328187847724949713),(1936,9335142496116680614097),(1937,1040450275608535247),(1938,833229156942012438),(1939,16712089827),(1940,1134992872366907421),(1941,5756068777309939965976),(1942,8117522241875069788300),(1943,9335169517714243510472),(1944,37783396402900701840384025),(1945,118209245290641),(1946,14832787606),(1947,15101198536),(1948,117661569376310),(1949,64685132245662791037591577),(1950,1135024767666978911),(1951,702640711069343769),(1952,623996742277540343294226153606),(1953,684626315714240545),(1954,614092617205145541006981218442),(1955,963883580424708124),(1956,918831641232777354),(1957,1089988771393192031),(1958,9150517389805241843832),(1959,963883580156272664),(1960,120960708714591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570995 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e42228b071609 0x45c0c04b058912 0x19143844f539062 0x3d5617684b9098e) (w 0x25aa7abc1550d45 0x3d661ad835912a2 0x13145318dd51831 0x3d6e2f482ed05b6)) (q (w 0x36f2226c44d0edd 0x17b46fb4f5d8202 0x3cfc40780189ebf 0x2a246ea8a8307ce) (w 0x13044fb82db14c6 0x3d52407c2ed098e 0x347e3ec87db1a3e 0x3d1a698c1151a61))) (q (q (w 0x3cfc4ea4f3b9e76 0x27dc16d8a891a3e 0xbb426084c70cfa 0x11f44b8480f901e) (w 0x6465984e7057a 0x25c67af880b1e72 0x21e42aa8d3112d1 0x113243cc9790a12)) (q (w 0x32cc7a584e7057a 0x113679c8f3d0032 0x298c1cd889510f1 0x37dc1f282ed05b6) (w 0x203c0e88971089a 0x16c432243e593ee 0xe946fb860703a2 0x1d44670464585b6)))) (q (q (q (w 0x8f410188b5101f 0x5fc2aa80250156 0x12ac1e0889502fa 0x27a479d896903a2) (w 0x298c54486450cae 0x131c7ad8f3d1e8e 0x13dc4fb83e50982 0xf9616d82ed0972)) (q (w 0xf0443e8d8f1e81 0xbb475a85ed076e 0x32cc7988f3890f3 0x275617382ec92e3) (w 0x104c4f9826f10c5 0x24a42d685011506 0x11043d48151084a 0x2a0442d8a8f094a))) (q (q (w 0x7446bb8f591016 0x3ce416d82ed12e2 0x3cf44ea8f471966 0xf9443c801909ce) (w 0x21e61f288791e9e 0x1dec37e8f291575 0x3cfc4ee865310a2 0x13ec0a184811512)) (q (w 0xf9416d82ed10b6 0x214633e8879089a 0x37da4b8c0df01f1 0x27760e88d7708b2) (w 0xf94176844d10a2 0x34cc27d444d90f2 0x1bcc2d982ed0cfa 0x3d3c37a86f113ba))))) (q (q (q (q (w 0xf941768879089a 0xbb424484fa889b 0x194c15b894e90a3 0x3ce42f28df703a2) (w 0x3d3c42889d51e8e 0x11341f288511e7a 0xa9e56e82a690f3 0x113443c82ed10a2)) (q (w 0x54c29543e587ca 0x375421489f0889b 0x3892428c2db0bda 0x28cc01288511326) (w 0x3ac40be817f1016 0x55c16d82ed09ee 0x109440d8d7690f3 0x55c43c84b3096a))) (q (q (w 0x68a43cc3e505b6 0x253e5f38301041e 0xc04544820b0155 0x944a7800b01c6) (w 0x1304758817d02fe 0x216c0ab82db05da 0xbb443c89dd82ae 0xc0c740487987ca)) (q (w 0x298c3228f4693e7 0x191617684b9098e 0x1534180859f0179 0x191425984b50a9e) (w 0x2ac445d88511e7a 0x2e4c2f2865902ae 0x27741f282ed10f2 0x2bea1f2c2ed07ca)))) (q (q (q (w 0x2d62322c3e50bda 0xeec5c28b43084a 0xf9420384030c8a 0x60a322c2db05da) (w 0xe2c52f4851814a 0x318c70c80a510f3 0x2e1c4848a631dbe 0x100c2bc86450776)) (q (w 0xb6c17683e5080e 0x6c2322cf5107cb 0x192c23581670052 0x6040be805b0952) (w 0xbb4245810f19ba 0x2efa322c3e50c8a 0x218c2638f470316 0x1a1425a87e707ce))) (q (q (w 0x18f40aa8c1f0782 0x191454181d105da 0x3d1c0c58c328c7b 0x1f9c1f3817d0286) (w 0xf9463e810d19aa 0x139c3b78df703a2 0xf9e3228a830032 0xc2c1f3863d1289)) (q (w 0x1dbc79e8df703a2 0x3374322801909ce 0x16840bf43e787ca 0x333a2d0c65702aa) (w 0x288c0c08dc91522 0x16844a28c7d021a 0x337432786530bd6 0x4dc14d81668c7b)))))) (q (q (q (q (q (w 0x2514086817d0262 0x298c21883a712ce 0x2b7456384fb0982 0xb6c66e83e70c7a) (w 0x6427382ed07ca 0xa6c07d43e78c8a 0x256231ec131026e 0x4e42cf8ca30c0e)) (q (w 0xc046fb83a5074e 0x16842638a6302d6 0x2a34520890d041e 0x5f4563810d129e) (w 0x55c75888fb1562 0xf9416d864507ce 0x289c70c43e785da 0xeec44d8edf18c6))) (q (q (w 0xbb41f283e70af2 0xf442a943e585b6 0xbb479082da87cf 0x375475945a187ca) (w 0x191617682db0bda 0x3ce46fb8ca103a1 0x2aa45e485ac83a3 0x16fc2128a090a8e)) (q (w 0x7442f284a516ae 0x54400c84e70ede 0x2a3c27d885b02ae 0x19147a789d51e8e) (w 0xbb41f284c51016 0x275c10d8a6a83a3 0xf9426285a08b7f 0x1dba2d0c1d105da)))) (q (q (q (w 0xaf427381011b7a 0x22ec0ab8cb30032 0x3d2c56e84fb10b6 0x13142d08f391e9e) (w 0x139e0e882ed07ca 0x275c2d0c21b0ab1 0xf440df86330b3a 0x356420988c11036)) (q (w 0x362454784fb10b6 0xf9426282db03a2 0x2b7445d41d185da 0x3d4415382a48c8b) (w 0xbb426281d109ce 0x19ec27d41d187ca 0xf940e884c50e36 0x3caa0e8c2ed05b6))) (q (q (w 0x61c37e42a79e7e 0x74432a42db8dc2 0xf96341875485db 0x139e331865b0fb5) (w 0x192e014802508dd 0x193e32d865d0fb1 0x1b22329c5ed15a9 0x19563d28781032e)) (q (w 0x13ba341c1d113f1 0x9cc06744ef83a2 0x218e08a8ca88fcf 0x33b2460c2bd192d) (w 0x644366494f83a2 0x1b5a4eacf0d0dd6 0x7443d8807d1b96 0x1e042b8878680fb))))) (q (q (q (q (w 0x27de20784fe93bb 0x1d624fcc1d11bc5 0xa52504c7a90bc2 0x19843c44a8381c6) (w 0x14642d34a8d8cba 0x17843b145198c0e 0x29c43a84ad58f9e 0x17843604a718596)) (q (w 0x139e27387e09687 0x1d42278c1d109e1 0x20c0084c3384d6 0x32860418726992f) (w 0x39647268c731b99 0x2cd61648b349967 0x24c64988ded0f11 0x38a23ffc1d10ffd))) (q (q (w 0x19b43c44ccf8612 0x3b6c3c24ced8cd2 0x198c3d54d1f93aa 0x198c3e74d318f5e) (w 0xffc36a4d338fa6 0x121c4504d778cc6 0x309661287809b97 0x1ae2416c82d0f11)) (q (w 0x61c0c586db089a 0x54c2958f3e9bc7 0x378e6f186d90d56 0x4540c08091054d) (w 0x31126f1c95f1bc6 0x193c2734ded867e 0x1b3c0e186c089cf 0x31660e68c588c9f)))) (q (q (q (w 0x21aa6fbc1ef0189 0x7dc73f4e258282 0x3b6e33e8e809c53 0x26ea6a4c57f1a91) (w 0x1eac3ac86e7032a 0x1e3a76fc7a50f02 0x23aa409ca8d1026 0x2a361a6824f0606)) (q (w 0x10e621c843f13e1 0x21124dbc9b71941 0x70c3b14ca19522 0x16745374f0d8f9e) (w 0x36542da87c89e43 0x43c65281808b6b 0x1b146f58c8c9b2b 0x2a365468350991b))) (q (q (w 0x1f0a612cc250f49 0x1f0a794c709031e 0x39543d24f2b8f6a 0x22de45b87189cab) (w 0x23ac141826b0e55 0x1cae18d820b09d6 0x111a07fc1e901fd 0x28743d7444799b2)) (q (w 0x175c2ee87dc943b 0x1d942e887669e63 0x7442274f399e62 0x13ce0e884f2889f) (w 0x13b22dbc1d10b6d 0x74422944ed83a2 0x11560e8845488a7 0xf7a228c1d108a1))))))) (q (q (q (q (q (q (w 0x7441f043df83a2 0xf6e0e883da87c3 0x25ea1f1c1d107c5 0x74455b497b83a2) (w 0x2d860e88b60956f 0x19a58dc1d11635 0x74400a406783a2 0x2a660e88a98802b)) (q (w 0x34626bdc1d11af5 0x74438f4d1983a2 0x138e0e884e28e3f 0x2b4a55ec1d11579) (w 0x7444084ad383a2 0x39760e88e5c9023 0xdf2579c1d115e5 0x7442c2437d83a2))) (q (q (w 0x7460e887f28b0b 0x113a3f9c6690fad 0x4042294f3b8836 0x3cfe1d783da9e7b) (w 0x3d06383830f0ee9 0xf7a1eec5e507b9 0x9c0e94f47875e 0x3d3e1ba84529e97)) (q (w 0x3d4616582c519c1 0x3d56611865d0e6d 0x304a7adc2cb058a 0x34fe69f831b058a) (w 0x1b4a7afc64b1819 0x1bc420287d70b6e 0x12242488b4b0f8a 0xeec44c8f3108e6)))) (q (q (q (w 0x3d7a202cde7193e 0xeec5248405013e 0x101664f8de70b9e 0x5f40748bb30d45) (w 0x173c0878ba9162e 0x3cc46f38491193e 0x1c2c25f84f09ebf 0x3d8e14e82d09ec3)) (q (w 0x60408a81130d45 0x44c7ab4f6587e2 0x3d5e0c0817f022a 0x1a8c0aa80cb0cb1) (w 0x32e7ab89790972 0x11cc244897b0f89 0x173c05680cb0c96 0x3d5c7988405193e))) (q (q (w 0x24435140cb9bce 0x32c3698c9f983e 0x32e6f389791eae 0x1eb27abcd750f89) (w 0x32e06584051aea 0x2ffc27d8c1914c5 0x1f14202c48909fe 0x3cc46f385cf0196)) (q (w 0x3d9e26384fa8197 0x61c3e2870b0912 0x173c2024f69832a 0x324a202cf311bce) (w 0x1c2c72c8e4d18e6 0x1f140c981890da6 0x32c7b4878b080a 0x379c7af86f11e62))))) (q (q (q (q (w 0x2c1438d40cb8fae 0x131c3854405880e 0x324e1fc84f0960b 0x13ca50dca1b0a79) (w 0x32c3b24de79cb6 0x5f409e86a28197 0xd2a798cae518fa 0x19d40d582b1060a)) (q (w 0x6f40e081f903f6 0x6ae19e8237046a 0x1b4a0e0c56f05d9 0x63c38581971e62) (w 0xbb2182c1950de2 0xf0465846758196 0x10c27afcde51e63 0x387435144cb8996))) (q (q (w 0x1b4c1828109021a 0x63c0cb86f10e16 0x11e42764305832a 0x172c3e846658cca) (w 0x93c1108a730e4e 0x2fec72c835715de 0x3da633287dd059a 0x2d9407b8431175d)) (q (w 0x1d943dd8f690972 0x1d3472d86f1021e 0x27404f805f0326 0x38741f886d300f2) (w 0x3de182878b0016 0x396e08681090d45 0x64c3698c9f1329 0x3da607b8e5b0de2)))) (q (q (q (w 0x3dae0b680b906b1 0x1f7c6f2865f05d9 0x32c7b58319065e 0x25c3a68575068a) (w 0x1d940bf80170f5a 0x1b4c7b480d901c2 0x3dc72d86f10326 0x70207bc3050f16)) (q (w 0x307c72d43058cd2 0x6240c686f10da6 0x29ca07bc0f70e16 0xb0c5394f6984e6) (w 0xd6c7b6c2c91ed7 0x3dc607b817c9edf 0x327a7b9c3f90cc9 0x1c2c0c686d302a2))) (q (q (w 0x3dc7b881810286 0x5f409e8c9e81ef 0x3da41ad4f718302 0x5b27b4cc7318ea) (w 0x1de27bac0b906a6 0x1f7c18c87d70d06 0x15d47ba8359065e 0x327c3a687ad01b2)) (q (w 0x32c0bb80970132 0x3667b889951ed2 0x1f127b4cd431bc9 0x2b3206ac0f701aa) (w 0x45c6e28d35064e 0x1c6c41881810886 0x1fbc2c080a90806 0x30cc5394f719196)))))) (q (q (q (q (q (w 0x3a527bac8cb1cb2 0x1a8a7b8c3a31ee2 0x27405183d31e5a 0x3dc47b2887d0902) (w 0x36407b87c51eea 0x2da2796c0d50fde 0x21f424083d30286 0x3543f780f70f8a)) (q (w 0x2d940a18c829ecb 0x1f1454084a50886 0x3541d187ef01ee 0x29aa06ccf6501b2) (w 0x3e4690832b1cee 0xf4c5b4813d0282 0x22ec24983c707a2 0x1fbc07b87c51cb2))) (q (q (w 0x35606c8f2d01aa 0x13ec07b84c70f89 0x35607b87c501aa 0x36601a85a30ef1) (w 0x6143698bb51511 0x1f1437880d50e16 0x36433a40f981ee 0x19d44de8de48ceb)) (q (w 0x2a2407c87ef086e 0x61436980f70f8a 0x15b437880d50e16 0x3a6a07cc61b0f5a) (w 0xeac35e80770fce 0x292c0ab8c1f0986 0x6143698de51bfe 0x13fc06a86f10e16)))) (q (q (q (w 0x1f9e07b87c509fa 0x3e43f3856d0ce9 0x2d8207cc7ad0c36 0x292e3dd876501b2) (w 0x1f1427f84fd1b96 0x12045254f2d81ee 0x3cb454484d309f6 0x61436980f70f8a)) (q (w 0x15b437880d50e16 0x327c6fb4a4b8fbe 0x307c5d8835b00ee 0xca418d8ebd04e6) (w 0x134c27d84410c62 0x3dc3e28a89081a 0x1c2c0c286d31c82 0x292c45e80d50de2))) (q (q (w 0x3dc3e280f90fbe 0xb943ef40f98f5a 0x1f14331865d0fba 0x264c7a2440d81ee) (w 0x20443e8881d0afa 0x8a525c0cb01b2 0x292c45d83c907ae 0x60459f84c50fce)) (q (w 0x38c463488f31062 0x103407c80990816 0x61436980f70f8a 0x1f5c37880d50e16) (w 0x36b46be82368047 0x1eb46db857505d2 0x30a206ac79d0f96 0x4c207cc133021a))))) (q (q (q (q (w 0x2b1a1ebc4fb02ce 0xf5c206c48b15ba 0x5f40d981b7017e 0x3dc3e281810046) (w 0x1f9c4328f368fcf 0x1f9e01180f70f8a 0x15b400a890f0401 0x6cc0db85690ade)) (q (w 0x1f141528e688403 0x804176802301ee 0x198c3f3810f1cb6 0x32c47282cd0fba) (w 0x80643887d70046 0x2d923f3c1531879 0xcdc563812909b2 0x1a1413b8db9158a))) (q (q (w 0xd6c3f381550a56 0x3db41ab810917ce 0x396c07b87c50402 0x3dc3e282a50046) (w 0x30c07c48658046 0x13fc562893502d6 0x424432849d09f6 0x8047b6835706b6)) (q (w 0x3e607b87c50046 0x13fc56280bf1269 0x7430e486589f6 0x23ce539829f025e) (w 0x6d40f58165025d 0x219424d849511e6 0xd5c07c818102fa 0x1f141008f6d06b6)))) (q (q (q (w 0x298a011c02301ee 0xf4453540f9881e 0x80634187de82cb 0x1b4a432c7790196) (w 0x1c2c24d818b13ee 0x3dc3e284db1142 0x2c12479c0230f16 0x1e2c07b87c50316)) (q (w 0x307c487c6d30046 0x96c0d587649497 0x53c03c874d0ef2 0x6040be887b01a2) (w 0x15b45258e5b0d46 0x1984397879d0f96 0x23cc3ef890f18fa 0x38c20d5c0230f16))) (q (q (w 0x60472d80570256 0x1eb404c840b02fe 0x243c07b87c50356 0x6ae2b682ec8257) (w 0xae43b246618f5a 0x4ae09587d691e7 0x1f120efc00b03bd 0x243e09580f71b12)) (q (w 0x62c38583d31745 0x13ec563890f0da6 0x1e2c07b87c50256 0x3dc3e284fd0046) (w 0x62c38581430256 0x8c3c5890f0da6 0x243e0728c9e8257 0xcfc3bc8e090e99)))))))) (q (q (q (q (q (q (q (w 0x39441224a4b806a 0x1de409d86a30056 0x21ec7048e1701c2 0x1c2c0c886d3012e) (w 0x93c09586f1030e 0x916011878b0692 0x9143a6825b0fad 0x1f5a122c0230f16)) (q (w 0x1b4c52580cb157a 0x1bc40c3870b0322 0x15a4011878b0256 0x1f5c33581c08693) (w 0x6443698a4b0196 0x4ac37881870e16 0x3025d1c0230f16 0x1f7a060c4db0662))) (q (q (w 0x9b453980c10a1a 0xac69a82b71a02 0x3843bc86a30eca 0x25c43d8e091c2e) (w 0x9141a48ba3002a 0x1b4c0c3870b1496 0x1e2c09586f10322 0x30607b87c50046)) (q (w 0x4ac37881871609 0x3dc3e280230f16 0x1bc09f816e848b 0x3da40a18efe8693) (w 0x10dc1a480c11497 0x91427e8a890886 0x61c369870b1c66 0x1e2c09586f10322)))) (q (q (q (w 0x8e07b87c50046 0x292a060c2f50f89 0x243c0bf40f7886e 0x379a095c14105de) (w 0x2b1c5b442458c6e 0x4ac02c82450f8a 0x3da425a83bb076e 0x11cc0118e05064a)) (q (w 0x381202cc0f70282 0x30202cc0590642 0x206c3d687d709fa 0x1646f28cb10776) (w 0x16607b84730046 0x2af2060c56114d5 0x17bc1c840f7867e 0x18ca122cba908d6))) (q (q (w 0x107c1b785610b7e 0xc8646884af096a 0x1f5a1a4c4f90f89 0xfec1a443919712) (w 0xc4c6f6434987f2 0x3061da80c08b7f 0x270a07bc56f01ed 0xfe41ed43b58746)) (q (w 0x270e7508788921f 0x1b12525c3ff07c1 0x168c3b549c39386 0x15fc5bb4abd806a) (w 0x28ae02f8a2a960b 0x33a5d1c2990c61 0x23ba61ec221044e 0x2b72680c0191816))))) (q (q (q (q (w 0x3cfc2574de78b0e 0x3400489be9bef 0x1f0c3358784801b 0xb1c35349bf99da) (w 0x38fc4844ced859e 0x12644df4e3193d2 0x17942d34e3f9262 0x3cb603c83de8b4f)) (q (w 0x3cde37181010ea9 0x254a1f2c67d07c9 0x2a2427e467d8612 0x135c2448e9c9e8b) (w 0x38fc498849306de 0x2dea7b2c813137e 0x24c4249836f09ae 0x3d9440989bf1c7e))) (q (q (w 0x15845078adc8927 0x2dee26d84fa9263 0x26fc2498bff1025 0x204e6ab80148927) (w 0x349205ac9f70169 0x3ec09849bf8b8a 0xc8c1028ae69a4b 0x3d9624982ec9c7f)) (q (w 0x3da61b788d11761 0x1e143b989cb0e09 0x203400a49cb8926 0x370c4ea8784901b) (w 0xd430b82ec9ee3 0x82c65087409eeb 0x190c3238ca183ee 0x304a7bbc6170ede)))) (q (q (q (w 0x3ddc75687411bae 0x1dbc6a08647055e 0x30926ebc7ad0c2e 0x32842aa4f7789f6) (w 0x14ec6eb860f0cae 0x1eac3c084931b56 0x2be46a086430c8e 0x1eb430b876f1822)) (q (w 0x3a0c2ac4c1180d6 0x30441028c090646 0x1ac3d686170ede 0x182c67d8daa9823) (w 0x12ac2ad865708b6 0x116e2b1862511a2 0x320422d8c910c61 0x185c3b782fd05f2))) (q (q (w 0x1eaa22dc06b0f5a 0x2442622c647188a 0x33f430881ed03ce 0x195c7bb8c450e82) (w 0xc9418f8dab1556 0x116c181862b0c4e 0x185c3b787810926 0x30442b1806b0f5a)) (q (w 0x1eb430b876f1942 0x191c3d5878100d6 0x2a4428941e78c86 0x14043d486410c86) (w 0x24467098d3888b7 0x244222dc53108b5 0xd42488c2af0c8e 0x38e44df84d1184a)))))) (q (q (q (q (q (w 0x24442b18cd90532 0xabc32387810926 0x152468e491183e2 0x25c0644c118af6) (w 0x34e40698cd9044e 0x93c13286c91822 0xe9422d87411222 0x16e40f88a6f075a)) (q (w 0x27a448488fd125e 0x79e3d5878103ce 0x116e2e28cfb0c15 0x171418f81070c0d) (w 0x38fc3b741078bce 0x79c4b187ad0c2e 0x30462628ede9223 0x384c31985491825))) (q (q (w 0x96c32384931822 0x185c3b787810f56 0x307430782af0f5a 0x24446d58539132e) (w 0x1eb430b876f020e 0x2c143a0857712c6 0xbb2083c1e70bce 0xe6c29241e78bbe)) (q (w 0x2c443c045259672 0x1d0632e87b08a73 0x1e0a33cc2030cf1 0xbae18a831d05d6) (w 0x6143c18c6f0dd1 0x23ec43a431d8316 0x21d2488cc7d1c3a 0x6447d8c7d089a)))) (q (q (q (w 0x2444374444d8dd2 0x1132488c7b3032a 0xc54758444d830e 0x27f2588c019132f) (w 0x21d406780e501f2 0x5f4295809100ee 0x1d4454081ef02fe 0xc6438181890f66)) (q (w 0xd6c16486e906b2 0x37fc58888ef04e6 0x2440624b398032 0x54c0a7807710ea) (w 0x6243d98a811672 0xb240f787030dd2 0x1d441ac835b0632 0x37fc58888ef04e6))) (q (q (w 0x11343c14b118032 0xc0c76d444d9622 0x96c43a8c870e86 0x38cc3a180911176) (w 0x22429582ef16d6 0x124c3dc8e091c6a 0x1c0c58887830032 0x11343818141089a)) (q (w 0x113438189110032 0x113658880190f06 0x63438188211c01 0x11343d98e2f0d96) (w 0x2c4618c82fc9223 0x21d402d805d0032 0x6343818e111222 0x38bc36581970f06))))) (q (q (q (q (w 0x62488c44d0f66 0x2444086817d0282 0x1ecc0c68e2f0e06 0x62488c44d0d96) (w 0x2ce6086817d02ae 0x640a0898b0111 0x2ce437481850e06 0x1c0a044c44d0d96)) (q (w 0x1ba46458185189a 0x113436582cd058a 0xd641ab81e90032 0x23ec48088749673) (w 0x1c6464580190112 0x2ce41ac835703d2 0x5f407981169203 0xb0c18e8703028a))) (q (q (w 0x113436583571202 0x2ac218ec0190112 0x2b1443a8ac702a6 0x23bc0c286e911f6) (w 0xc6417583170e06 0x11343658019063a 0x2d92175c0891222 0x21d47b38def0252)) (q (w 0x1c0c0a288fb02fa 0x1e0c0c8818b0dd2 0x244404482eb0032 0xb4a044c44d0d96) (w 0x2c2a0a2c603053a 0x3c40b742eb8176 0xdac1d18d2481e3 0xc7614c871482df)))) (q (q (q (w 0x9d60da81b704e9 0x13c2226c38b0345 0x99c47546cb8802 0x312a38ac1ff062e) (w 0xa41c74875858a 0xc5418b88ee91d7 0x20ec5c986289203 0x181c7b1860e9223)) (q (w 0x1b2e33486ca9617 0x2a8a59ccc8b15cd 0x91a551c6bd0606 0xd5a608c2491e96) (w 0x23a40bf4c459202 0x3112474c8f718fa 0x62622c35b04e6 0x2e224bbc07912ee))) (q (q (w 0xc6c3df4c4b8112 0x1e0c12d8726989b 0x6462287430eb6 0x31341ab4c4592ee) (w 0x2a12626c4930cba 0x1d6c0e18977188a 0x25de3a1856f12ea 0x1eec542c61305d9)) (q (w 0x24444bb87b71016 0x31343a1856f12ea 0x55c4554c458032 0x6462287bf189b) (w 0xc161828742988b 0x55c5c988cf1545 0x24440448347060a 0xc1600c87b712ea))))))) (q (q (q (q (q (q (w 0x25dc1828b3d0f05 0xc1662287b30032 0xc14551c92d05d9 0x202c62287b30cd2) (w 0x1d0c2b789751222 0x24b2182c9770f6e 0x126c4fb4977898a 0x31be6c488a1188b)) (q (w 0xc141578c4b0e85 0x324618d8eb09897 0x312e00c8c4b0f06 0x772650c31b06b1) (w 0x7763a1856f12ea 0x24443db880b1545 0x19743a1856f12ea 0x1d6c0e18c4b0f7e))) (q (q (w 0x7760ee8aa38e86 0x25d44888a150eb5 0x2a8c00c8305055e 0x28620eec1dd03ee) (w 0x1d6c1558a1581fa 0x6415789751222 0x2adc3dd4aa3860a 0x2a8c0e187b71016)) (q (w 0xd4c48087510f7a 0x25d43ad801903ba 0x1efc18287430ade 0x2e243c141dd9896) (w 0x1d0c18282af03ba 0x15ec54641dd8112 0x1d0e04483058416 0x640ee87bb1c7a)))) (q (q (q (w 0x1ef63c18d6d0926 0xf362b083b70799 0x25d67568e3115f1 0x2a36305845b1829) (w 0x23bc680831f1d05 0x15ec411824903c2 0x6410589e91b2e 0xfe44bb84f89547)) (q (w 0x1e435983df0f66 0x27a46cb83af1546 0x125c4ba8563151a 0x15b4176820b079a) (w 0x35b424981dd1222 0x1ba446782af0b0e 0x643c1875b056e 0x25d64f48ee6879b))) (q (q (w 0x170c67f8c2f11dd 0x25d4305845b0c1e 0x161c0ee820b0182 0x1e8c06084970032) (w 0x1ba446782af079a 0x82c3c1875b056e 0x3060ee80190b0e 0xbb42b6856b1305)) (q (w 0x124c48880c1125a 0x1d6c15c85871ada 0x1452060c7bd0f06 0x3043a143cd839a) (w 0x7742498d6d0f06 0x198c52940c18032 0x26442b58cf88e87 0x1cac6ab87b71332))))) (q (q (q (q (w 0x82c48885871016 0x3040ee857b0e2a 0x3674484472b8032 0x82c18d89011332) (w 0xbe23adc57b0e2a 0x1cac3ad820b15ea 0x30600c81dd0182 0x235c4778c8119d1)) (q (w 0x208c38a824704d6 0x8ac16c820b0af6 0x3040dd801903ba 0x36bc50b8c128e2b) (w 0x302c68081e903da 0x35b424980891812 0x91c12787150f06 0x3040dd80190416))) (q (q (w 0x3662395c1dd0af6 0x6410582471b0e 0x7742bd80c10376 0x18ac2558c5a8183) (w 0x15ec10585550ab6 0x12ac4f48d568957 0x640ee80c10e56 0x30446783048183)) (q (w 0x1c542498d6d0f06 0x306044801903ba 0x2aea0eec2bd0bf1 0x15cc41244ab8572) (w 0x30606087b88e2b 0x1cae3b386630ec5 0x1d6e01a85a30ea5 0xd641ab81e91915)))) (q (q (q (w 0x197e32f8af28f47 0x358c6aa47bd8ed2 0x209632b8b930a52 0x2a432b802d1389) (w 0x932467c0a90302 0x2a432b8acf0a46 0x148e46780a914be 0x83446bc1511191)) (q (w 0x195c03688cf0a46 0x280c0e9406d8152 0x30044644523849a 0x3082418c831119f) (w 0x124c3aa818702ae 0x93c08686df02fe 0x195c37d88311a6a 0x4ec58e8e9691df))) (q (q (w 0xca42628d2a9203 0x208c3a989010ed2 0x9340fb88ef15fe 0x195c086802b1a6a) (w 0x60437d817f1062 0x20c61a38f649047 0x208c051809d11ad 0x1d842f5835c91df)) (q (w 0x13143b4830f1e9e 0x1d642e7885b0972 0xd763b3817d01fa 0x35441ae8c2d0ea5) (w 0x35cc65486fb00da 0x23bc0be81130182 0x208c051809d1192 0x13fc1fc83e086bb)))))) (q (q (q (q (q (w 0x15c41ba845308e6 0x3041ae85e70ec2 0x173c0be80fd0226 0x232403c806d0eb2) (w 0x23bc41180a3013a 0xd740a184bd06bb 0x208e334876286bb 0x57c3b148ef89e6)) (q (w 0x1bec36f8189138e 0x307c0c089951ae6 0x208c0368759012e 0x23ba0afc35d0eba) (w 0x1d740af86c107fa 0x1b6036875906ba 0x337466a887f1329 0x64c0c686df0df6))) (q (q (w 0x208e1ae875d0456 0x337466a887f119d 0x208c03689c70dbe 0x1d74115815f0d82) (w 0x21b40be406d86ba 0xd7605189b082bf 0x160a411c0fd10f5 0xe761f983f5073a)) (q (w 0x1314531849909cd 0x124a1fac4fd09fe 0xfe41fa458390e2 0x121c79743f58f86) (w 0x21fe051824c90e3 0x233e3bd82b90ed5 0x1d943c587b50fb9 0x1f9c1078be891df)))) (q (q (q (w 0x5365f0814c9203 0x166417d8a330965 0x371a2ccc5e50b36 0x17744fc459b855e) (w 0x24b62f58cf69223 0x13ba4bac47d1e79 0x13146f2497788f2 0xd3c16f87149307)) (q (w 0xefc1068d968e2b 0x271632e87d69363 0x334067805500ed 0xa463181ac938f) (w 0x2a946a583bb077a 0x13e1dd804e942f 0x1f5a529c93b1bd9 0xa745394a8d8ad6))) (q (q (w 0x2a8e1ac835703d2 0x320a579ca9b06dd 0xdbc21e8e690256 0x37946a18b51076e) (w 0xbd2095caf3099e 0x2eac2594af388f2 0x2c76192817095eb 0x1d3405181c70499)) (q (w 0x2f862a585431bda 0x2f8457c877105e9 0xcc4199878b1d7a 0x1eb40b88303065e) (w 0x1a8c58e83bb0fae 0x1f1421e80230c6e 0xdb47b48059135a 0x2eac57a812b1962))))) (q (q (q (q (w 0x19420b8f5e8257 0xf7a095ccb10256 0x11943eb83491996 0xebc26880590c86) (w 0x2f0477f83bb0f5a 0x50c77f89610706 0x32c41db84d100b2 0x51c2158efe80b3)) (q (w 0x13ca02cc0590d46 0xdac4e841478ee2 0x16602c8eff0256 0x162095c3751bed) (w 0xfec3bb40598286 0xdbc1fc8b3f1d86 0x2b5c28487e88663 0xd2632b836d076e))) (q (q (w 0x212c50b8b9d0c61 0x195c1fc83310ede 0xcc6268834906de 0xec789826d0189) (w 0x2c7c27d8419012a 0x18c44438169173a 0xeec425867b096a 0x13441a4836f0cae)) (q (w 0xd241738410812b 0xafa062c09509a2 0x3b3c09c8e911c46 0x19042d885c30892) (w 0x7ac0f4861b10be 0x2cb474842bf973a 0xafc3088ecf15ee 0x134432384f91d86)))) (q (q (q (w 0x7a430d885f0606 0xafe5ce81ed03d6 0xafe15f814316c5 0x223c01d8f2d0199) (w 0x10f421383af1906 0x190c0a18eff096a 0x16430b8b9d09a2 0xcc415f80950ede)) (q (w 0x185c062834906de 0x2e0a01dc4d100b2 0xd241b7803b0286 0x1344601403b89a2) (w 0x134421d8366812b 0x25626880950c62 0xdc41ba88170ee9 0x399c3b8876f0e96))) (q (q (w 0xeec2a385431556 0x106c21b841f135a 0x13443208eff096a 0x3165ce86270286) (w 0x39f215fc43b0c59 0xafc77f42e78a62 0xec26880c50286 0xee02c8617012a)) (q (w 0xec1b781431535 0x39406f81348077 0x125c167885d0862 0x14ec1b583690092) (w 0x3161b58ba1012b 0x325432581150061 0x1042f483831696 0xdac1b4888f0862))))))))) (q (q (q (q (q (q (q (q (w 0x3b0c66b87528063 0x3b8c6f6404196f6 0x10424c8ec30eee 0x191c31b8d57002a) (w 0xdd435b40419d22 0x2dec3ba87531d86 0x399c02085ff0bce 0x18b45d080310856)) (q (w 0x217c197830306d6 0xeec3b7841b0c36 0x3bfc0628e91096a 0x185c01d8b9d0286) (w 0x5c2018c4d100b2 0xc431940418286 0x1344020403189a2 0x172415180310c4e))) (q (q (w 0x1fc2062c03b06d6 0x397a06fc3bb0af2 0x134454742a38bde 0x17a45a5864a857f) (w 0x12d43f487f1110e 0xdac1b483bb0af2 0x1044b88efe8663 0x134401d836b0286)) (q (w 0x3142e280310c4e 0x1dd40958e668083 0x125c1678c1d1ad2 0x1dbc1fd8041012a) (w 0x3af415f8ec30662 0xda432180c50b8a 0x1ddc268803b1836 0x10661a80590c2e)))) (q (q (q (w 0x3163218f2d1405 0x3b3c1a582b91ae5 0x3b8c03c809502f6 0x5412d8ded07be) (w 0x2a3c76183fb018a 0xc0c197885f173a 0x152c2a1876f0082 0x32c477f83af0776)) (q (w 0xec01887770286 0x18dc26880590c2e 0xc630d86430c8e 0x331201dc4db09f9) (w 0x1552020c4d31512 0x23a02cc65713d2 0x2cca062c4950936 0x162c592412b864a))) (q (q (w 0x14cc6dd42bf8c6e 0xcc62bc86a0864b 0x13ca1b3c63706a1 0x191c1b343df88f2) (w 0x62466e86f486cf 0x2dd220bc7c90e1e 0x1fd4176443b8af6 0x119623d86b88893)) (q (w 0x126e2778d9b08a1 0x162e37a86130de1 0x225a2ffc5db0195 0xf1c0b2462799a6) (w 0xbb419f8abc82cb 0x39c43e146a18926 0x212e2ff84528e97 0x1e3a42ec1951cc5))))) (q (q (q (q (w 0x1f0a42fc7db04b6 0x1f0a2cac5950ebe 0xc4c35d475f8ade 0x225e6878744910f) (w 0x20424b0c20b1d59 0x18543ea48118ba6 0x2e243bb49718eea 0x2746137835a935b)) (q (w 0x1882501c47b1955 0x54450bc88f005a 0xd425b8c4702aa 0x55450b4af59146) (w 0x326c2d180351162 0x2a4451858115ea 0x2a454388729163 0x37d41dd88b0942f))) (q (q (w 0xd42d1873a9163 0x1cee3ad88b1068a 0x3c1a458c8bb0c1d 0x77c4394a87800a) (w 0x2bc20efc58104de 0xd6a57acc230cc6 0x1d043d54af783da 0x2bc432d87368e83)) (q (w 0x27164e287de8cb7 0x33fa394c42b0e51 0x56c3514af1836e 0xdac2e18c84963b) (w 0xdac20f8c8e965b 0x2cfe2f38d489667 0x22f42208f1f1d39 0x2fcc2594b6389f6)))) (q (q (q (w 0x272a5bac15705f6 0x169a4e5c647154e 0x160447345a78b72 0x24b62bb892c91cf) (w 0x26ca050c5810141 0x19ac6f649b38af2 0x2e762bf8c589707 0x292a5d5cf5b0925)) (q (w 0x15fc6334a4b8ada 0x21262b588489783 0x26721e5c3d50795 0x19ac2df499d8ba2) (w 0x211619f88448b7f 0x2a62474c86911d1 0xd0c39d4a998fda 0x275e1db89d68687))) (q (q (w 0x13ca5f0cad71cdd 0x15e47754be98cd2 0x27262b989c89807 0x20c221cc36b0871) (w 0x177c7a74831806a 0x5be1d3816e9813 0x312027c579009d 0x198c56940c5893a)) (q (w 0x1c60db807095a7 0x91228cc5e50a31 0x2c4804245821e 0x20ae19f882a9203) (w 0x1612605c5e51cad 0x6cc0a545858cda 0x19b655e8c8c8297 0x35219fc33f0e29)))))) (q (q (q (q (q (w 0x124c1a740d5806a 0x15ec1244715868e 0x2eac2734c158416 0x21d62f288749757) (w 0x2672424c5d31091 0x15bc422499d8c26 0x20463318810908b 0x2722606c5ef1819)) (q (w 0x15bc56949c9868a 0x21c6244887095a7 0x3c7a0a5c2690295 0x15d4336426989ee) (w 0xcfe31b833e8cdb 0x2260dc5ed1d65 0x16b260ec2c90586 0x3362610c5af0b32))) (q (q (w 0x1d72191c323063e 0x69a617c76305ea 0x37442388151071a 0x30d621485ed1cf6) (w 0x240a625cc710f45 0x207464a490392a2 0x20646578387000a 0xbcc1f948198e2e)) (q (w 0xc0c32442f38fe2 0x319e0ab885a98b3 0x1b421facd7707e9 0x27aa646c6d50cc6) (w 0x28041ac49eb8652 0x1540b94a0184ce 0x1ddc331877a82e7 0x331604186d0992b)))) (q (q (q (w 0x13cc7238b1b1ce9 0x1f2430a87729997 0x13cc04084ee99a7 0x335e54185aa8103) (w 0x146267bcee30ee5 0x175c17645198b76 0x2f040f68b8099f3 0x2f061018c109703)) (q (w 0x16ba5a1cb430d9d 0x33ee2f6842d050a 0x1f62467c8cf0ea5 0x33fe3b187890572) (w 0x1f62680cb890f85 0x343e3d787c705ea 0x1dd22e6c4410b99 0x283a68ec7530bc2))) (q (q (w 0xf82692ce390452 0xc4c3be4d2b87f6 0x2f5249bc9370dfa 0x12da5eac159050a) (w 0x156a661c4b51986 0x270210fc553043e 0x60c3aa83e501fa 0x214c7a2455b957a)) (q (w 0x55477b4d438f0a 0x354655e8f649a93 0x6046a4802d006d 0x1e1a01bc0a902fe) (w 0x20926b1c7890ad6 0x1eaa11dc5510476 0x4047484d699c16 0x35b6239849708a6))))) (q (q (q (q (w 0xa6475e82cb0669 0x1d4c30b87649aef 0x35b63208d6c9b0f 0x361c4f4865717c2) (w 0xeec4e68d9b86ea 0x179c76085e90182 0x17a46cd80c09b77 0x1fa26cdc5e71d82)) (q (w 0x195c33d86230fde 0x36ee6dd85e90bce 0x366e6dd8d9b1399 0xdb41db84cd0fd1) (w 0x35b62258de51ada 0x35b41ba8b310fa1 0xedc1904d6d9b36 0x2d4c5a5848d1212))) (q (q (w 0x399c6b687649b77 0x1dd26b6cde51b76 0x190451b83751726 0x134469e80309b77) (w 0x15845a54dd79bca 0x10dc03087e914d6 0x37b61e084af096a 0x15843198bcb14d5)) (q (w 0x4046dd4bcb876e 0x2d2c24b8e671d22 0x35b430b8d8708e6 0x13346f68bca9adb) (w 0x22ec6b68ec29b77 0x366c6f28d571b76 0xdbc6ab8dba9adb 0x35b44e6867b076a)))) (q (q (q (w 0x19626b6cde51b36 0x379426685790692 0x1846ab8bca9b37 0x29ac26683491536) (w 0xd261db8de50ac2 0x35d40118f751dc5 0xe7c55289cd1d92 0x321476184b9074a)) (q (w 0xa6416289bf0c62 0x18dc35688d90c0e 0x17146b686410c86 0x36943b546ad9bca) (w 0x1bf40c4818f1d22 0x375c6f280230c2e 0x35d455289cc9797 0x3a426f6c3a5073e))) (q (q (w 0x37b430882c7154e 0x18c464284b91d92 0x17a47338d6d0b8a 0x32166f286ad1796) (w 0x6d44e683bb12d9 0x25b635685e70cae 0x714354825f069d 0x190c32386370a22)) (q (w 0x1f2c3c583750c82 0x16342884ded8e5e 0x3a4409a80fd08aa 0x14f41d68ded0d6e) (w 0x14c44b683751d92 0xca414f82990c22 0x190c5e58c850606 0x171414581b50c82))))))) (q (q (q (q (q (q (w 0x3b046b68de51b0e 0x1ab42f48e670bce 0x260c4df8d82826b 0x1ab42f381351d86) (w 0x35b46f281b50b8a 0x35b44c184fa826b 0x3af457b83348517 0x2be459685631aee)) (q (w 0x375c1a48de506de 0x213c2aa4511826a 0x16362b186570bfa 0x286c2158115035d) (w 0x2d3c06085fd9aba 0x3b2453583af0782 0x158c4e68ec11d86 0x17f2356cde51d7a))) (q (q (w 0x32474645fd840e 0x3266fe80790106 0x322c10e85fd1cce 0xfec00a858d0d5a) (w 0x2a9475e89cd1a0a 0xeb429d89091d82 0x144429b83a5073e 0x3794323828b1d86)) (q (w 0x87676481351ada 0x1daa145c6411405 0x1e2a288c6fd1716 0x14422c6c02314a6) (w 0x375c31b858d0c2e 0x37942628ec30972 0x273476483590a23 0x191c10180151916)))) (q (q (q (w 0x3af42b1821b0c66 0x3bd22c6cde5026a 0x81c101858d1e4e 0x322103c1351d7a) (w 0x31f411082270b2a 0x144458584f90c66 0x273410e8ec91ada 0x191c68280151d82)) (q (w 0x399c1d0839b1212 0x81c53583bb072a 0x3af42b18af91662 0x3261a48de5026a) (w 0x3a44262828b1d85 0x3241968c050c66 0x158c10e8d6d1cce 0x361c6f281351d7a))) (q (q (w 0x27ec23640c986e2 0x3241c181af0856 0xd2457c8d6d0c82 0x158c1038a6b0782) (w 0x242468280150386 0x191c09a8ebd1bca 0x3265988ec11b0e 0x6bc19681111615)) (q (w 0x11a4253842b0c66 0x260c27c422788de 0x2d3c1ed8ec307f2 0x27341ba83af0c86) (w 0x89c73383958776 0x35b45988ec10192 0x29ac1e0821d1d92 0x4d475e8563040e))))) (q (q (q (q (w 0x1e2a064c2af1bca 0x183a113c76b0c2e 0x158c10380590192 0x4d46b68de51d7a) (w 0x144400a4059843a 0x18cc57d8d57139a 0x52064cde50c8e 0x4d63238d5712fe)) (q (w 0x13e420788051d19 0x191c31b81351d86 0x8c30b82da826b 0x180409a42079bae) (w 0xabc6b68ec90c62 0x6cc6bb8b2d06de 0x81c1a48de51bae 0x16416782cb044e))) (q (q (w 0x181c31280c8826b 0xb2c10e8ec91ada 0x375c02c81b31aee 0x399a064c1351bca) (w 0x3b0c06485e9154e 0x81c09a84b9098a 0xb3c1658e91044e 0x20e202ccde500b2)) (q (w 0xe542a940498092 0x1fa2064cde50c4a 0x3b0473380c9072a 0x179c4f485e90b86) (w 0x16430786110cae 0x35b46f28ec9043a 0x326621876880b3 0x204a09ac6150f1d)))) (q (q (q (w 0x113a103c6470106 0xe56320821d9d12 0x6d418e89630a79 0x14044fa43a18bca) (w 0x1794581806a8a23 0x163602c8d3900b2 0x111c16584d10669 0x170e31580d300b2)) (q (w 0x6424c82af1395 0x30f47b845fd891a 0x17f41a686e28c03 0x170c199832d0c02) (w 0x127c1d184990756 0x234425c86470c6e 0xe8e2c682af0606 0x214c5528d75020d))) (q (q (w 0xd3430d84b90f12 0x1b32083c6470c6e 0x278c38287850316 0x13140838c3d0b87) (w 0xe7c1d282af0606 0xcb4199892f075a 0x16e41d18aab088e 0x234431580d30bca)) (q (w 0x23f2069c58d00b2 0x34c6d781078752 0x1b82069c05911a2 0x52199c6f50c2a) (w 0x190c3238d5713fe 0x6474480c90c82 0xe7c6e98971154a 0x17942988537074a)))))) (q (q (q (q (q (w 0x4d21cfc0d300b2 0xe8e1998cf7032a 0x16363c483fb0f01 0x3a2400c848d1151) (w 0x17f602c837115c2 0x1dba300c3c1179d 0x34ac3ed46079e16 0x1dda312ccd30c86)) (q (w 0x190c31286151a56 0x1adc199462599a6 0x138471d86248d5b 0xe7c2fe836b06d2) (w 0x183a312c0d30c0e 0xe7c4588625076a 0xe7e02c85e506d2 0x14f407381b5050d))) (q (q (w 0x1094222860d0b56 0x141c2f2836f1352 0x15e41dd8969099e 0x291c768846c8c1b) (w 0x155c58f8b970852 0x18341ea83cf15d6 0xeec4b485070bca 0x54470c460d8af2)) (q (w 0x2c7c5238ad10c4b 0x141c30687ef0c46 0x1641dd857912d2 0x1a62311c0d3073e) (w 0x224a34cc78f10be 0x1a64276847307ba 0x191c31b857b002a 0x1c3c4c683fb00b2)))) (q (q (q (w 0x2f5c02c46998c2a 0xe7c25c84cf0d32 0x34c311860719a6 0x334c6ba898c8d33) (w 0x307c0d848058c0e 0x1b0c4498cdd18fa 0x6240c6876b0666 0x133c37e8805031e)) (q (w 0x12e466986230d32 0x29ba311c39f01a6 0x109421f8445162a 0x133c02c85e509c2) (w 0x345221fc0d314c6 0x291c70c80e101ce 0x2c7c2ab84291b42 0x2eec2f285790726))) (q (q (w 0x1a6616683328727 0x35d40c781890f1e 0xf541e783930c0e 0x334c311843f076e) (w 0x1642678a630e1e 0x34c30a898d0972 0xcac6fd86d68727 0xb2c19987370326)) (q (w 0x35a1eac2c5059a 0x27cc0b6443f824e 0x385c00a825b087e 0x1b5c39b814300e6) (w 0xe8c0cb82cf058e 0x191c31b83d50f1e 0x35d466982af131a 0x13846698615131a))))) (q (q (q (q (w 0xe7c1b583690972 0xe7e06986070726 0xffc6fe893d0031 0x17944fb86d7040e) (w 0x181c30a898d00b2 0x25c41c9839f0932 0x621c9c0d31726 0xe7e1b88e891152)) (q (w 0xe4c02c85e515f5 0x2942178e188727 0xf562bc809f144a 0xf5239bcd750c0d) (w 0x15e404f80a50c4a 0xf564c680590e6e 0x12e431b8c931a95 0xf5439b80d319a6))) (q (q (w 0x34c669898d0972 0x62434c876a87ab 0x31cc6f04625831e 0xb1416682cb1d0a) (w 0x14234cc6250dfa 0x424110888f0116 0x1cc098816d021a 0x1b0c6f08045087e)) (q (w 0x65c24f82cf058e 0x50c34c876b0746 0xf5431286fd099e 0x188c0698cd30726) (w 0xe942fe8a4a808b 0x27dc361860709fe 0x1b0c57d8607040e 0x263402c85e513ee)))) (q (q (q (w 0x11453184c31176 0x29b2022c39301a6 0x1461b88e890af2 0x1ce086801d0301) (w 0x5540d78051089d 0x12bc63184b50836 0x6423980450c82 0xedc02c8e450922)) (q (w 0x11476e4051892e 0x2dc30340d3876e 0x3bec1b8844e858f 0x106c3208395014e) (w 0x389c02283b7095e 0x6406981ad00b2 0x1141db8c631bc2 0x25c457582c681a7))) (q (q (w 0x19040028211186e 0x872108c3b70032 0x18402d8c371a96 0x1643208211035a) (w 0x106c25a8c630032 0x84602283b7095e 0x106c2ab85790729 0x8765e880591776)) (q (w 0x12d4069821107a2 0x1140288de1095e 0xedc248801908e6 0x87425a4051892e) (w 0x250a069c045095e 0x3bec29e802f10ea 0x69c1ca80a70a0a 0x1142578c630836)))))))) (q (q (q (q (q (q (w 0x154c02c8bbb036a 0x34c2bd8557041a 0x34e1db81b707a2 0x25c2108c5070729) (w 0x2de20d8641016e 0x181c02283b7095e 0x141c23b85a8843b 0x1642de85e5043a)) (q (w 0x124400c8051095e 0x11424b83b708e6 0x2c7c1de81b0843b 0x34c631821d0af2) (w 0x125c00c83b700a2 0x11cc0228491093e 0x2eec2a28c3680a3 0xdbc25184031682))) (q (q (w 0xeec2bc83b50cf6 0x16f405e40d38bca 0x293420d8211043b 0x11cc1b4836d0946) (w 0x164028844b01a6 0x2ee474486ac8423 0x334c028844b01a6 0x32402c82111176)) (q (w 0x22ec05b8a4c8423 0x112c069860708e6 0x87a05bc05900a2 0x15dc2838bef167e) (w 0x22ec55883b7016e 0xa1a05bc21100b2 0x109422085ab1762 0x8442f280b70946)))) (q (q (q (w 0x16402280510896 0x8461fd898c816f 0xea42fe86b70191 0x34c05b849919a6) (w 0x14419980590896 0x1b0c30a86d680a3 0x3ad41db8b4a816f 0x11402c80510032)) (q (w 0x3840d385ae80a3 0xf0423684b31952 0x34e75a8429161e 0x6427c8b4f19a5) (w 0x11430383af01a6 0x1642f283bb12e2 0xebc321890f00a2 0x1441dd839f0c0e))) (q (q (w 0x263402c850700b2 0x13e41088cd2843f 0x11432183db07f2 0xeec30383af00a2) (w 0x3a2429b85fc8423 0x11402880d30032 0xdbc10880590bca 0x179410f8b2b0423)) (q (w 0x87e1dd83b700b2 0x16410f84250421 0x12ba108c3bb076e 0x11ec10886411e76) (w 0x144069801919a6 0xccc02c85e5008a 0x1bf430a870e843f 0x181c1038a4a858f))))) (q (q (q (q (w 0x2a2438d898d016e 0x87c27c84af084a 0x1642f2804500a2 0x7340d1421f8422) (w 0x2e1444e8bef0a5e 0x17942bb8507186e 0xfdc0528e18859f 0xe7c2bc8a870727)) (q (w 0x84425a8c63059e 0x144069821f06e2 0x87e02c85e5008a 0x154a1c9c5790725) (w 0xdfc01482f31e42 0x15e454383931c32 0x10942f2805101a6 0x11463184b5095e))) (q (q (w 0x37821bfc0590422 0x13c22643938362 0xdfc2838c37059e 0x84463184b500b2) (w 0x81c6fe42cf808a 0xdfe01c8130840f 0x31f405b8595040d 0x144069801909f6)) (q (w 0x164022821f0bca 0x2e4c4b882cf0c0e 0x6b40d7839280a3 0x1141088c6300a2) (w 0x81e2f28a0c80a3 0x11425a815500a1 0x151c65840518422 0x3494165833500d6)))) (q (q (q (w 0x16450781b51c72 0x302a108c051008a 0x2d2c45d82111606 0x17942dc8aab092e) (w 0x1640288a0f0ac2 0x41c1d04211808a 0x8442238299063a 0x1140288d251c72)) (q (w 0x1f3a022c0590bca 0x1e02028c7ab1bfa 0x20f202cc7871812 0x3ad406983b71696) (w 0x2d2c6c741078b9e 0xf0407181a5107a 0x4ec5238dd114d2 0x16c42d5827b05d2))) (q (q (w 0x10a408384b90c3e 0x41e31c85cf0c2a 0x11cc23c8d8f0031 0x36246228a628423) (w 0x1a2c43e84d4843f 0x179453742cf96d6 0x2b1c02488a08727 0x134c26d81b50592)) (q (w 0x37f4364404989ae 0x14cc4b743958d9e 0x17b42e4862e873f 0x4dc14d81308743) (w 0x9cc29089c68747 0xf562dc8aaa877b 0x111a201c32f0e31 0x355427f443f87aa)))))) (q (q (q (q (q (w 0xa0437d444d9a8a 0xa745d144a3933a 0x1b5463787c689a7 0x61c0c5818f0de6) (w 0x1f1c0cb86d489ab 0x14160038cb489b7 0x19ca290c2c51281 0xac415a82511c0e)) (q (w 0x7ec04289c884a3 0x40e0818dde8a8b 0x2ca2fecac717fd 0x2ce20086cb02ba) (w 0x23f41ea8299088d 0x141c784415d9c72 0x1084242846c8533 0x1bac0c786e2888f))) (q (q (w 0x61c38244858db2 0x189625c86ca8c47 0x19ee33d83b506dd 0x289234cc25509f9) (w 0x1e04485842f02a2 0x1cde35987888d5b 0x291c2148ba51a91 0x32bc12080aa900b)) (q (w 0x30dc283805d0a5e 0x33d44028f050aee 0x1e41f083d906e2 0x1e1436283fd0c86) (w 0x23fc01280d68483 0x1b8c268878f0c2a 0x17c4a781930b86 0x12e424986c50482)))) (q (q (q (w 0x2b0461042418f0a 0x28c46e848059082 0x12dc1d787369027 0x22c4458d49085e) (w 0x1e1403c82410122 0x124c0f387868483 0xf8a0f3c783157a 0x1ab403c880b19e6)) (q (w 0x35bc4ee4737875e 0x1ab41ec8737127e 0x15dc2f5852e8e6f 0x20e44e187869073) (w 0x222c01380290122 0x1e439b84b7085e 0x1d5239bc6ad0f06 0x28c00a87870866))) (q (q (w 0x20e6003890b157a 0x20e2427c4c50481 0x1439b85010a0e 0x143c0f348398f06) (w 0x33c2429c3d9127e 0x1e1c42fc5770bd6 0xa405188531143 0x214e3568d49004e)) (q (w 0x15dc28389d30e6d 0x1cdc4ee81e68e6f 0x1cde35683d910a6 0x2e946a486bf1025) (w 0x156235fc4290bda 0x34dc2d28ca30452 0x1e3c30a876b0fce 0x12d4120884f098e))))) (q (q (q (q (w 0x1ab402e805f096e 0x1daa114c6bf0e6e 0x20144278135826a 0x8a4445842f0966) (w 0x1afc39b86ad1072 0x17f45478e948453 0xffc6fe88a08483 0xa404886c50f12)) (q (w 0x1e0c1148d49004e 0x9e03c86ad0d7e 0x8a621485ed1749 0x145a356c8411859) (w 0x57228bc1c30ae6 0x173c6a8415d9a4a 0x1afe2f787870ae6 0x173c24985890be9))) (q (q (w 0x70c2b985e90f1a 0x1e2c3aa85ef0f0e 0x14cc3c445898bda 0x1e1c2f4878d0b12) (w 0x43c2ad45898bde 0x1e1c2f485cf0306 0x242a2adc1570bde 0x156e1ec855b12be)) (q (w 0x350a2fac6571369 0x255c59986e308fe 0x89c2c4878f02ae 0x1e3433686bf0c26) (w 0x70c2f6878b0bd2 0x1e043aa85ef0f0e 0x156c7ba876a844f 0x173c2498573044e)))) (q (q (q (w 0x17b43c585ef0f0e 0x156e18a8a92844f 0x36b22c4c31518ad 0x28235fc2e91afa) (w 0x30341c383bf877e 0x31746a3836e870f 0x1e0c24983de8e6f 0x50c4c589948f07)) (q (w 0x204e23c8d7a900b 0x4c241cc13b1e21 0xf7c3e0484f886e 0x213a1efc7b70fa6) (w 0x15e470f484f887a 0x22862bc89b490a7 0x22a607280e11449 0x2122458ca7f09fd))) (q (w 0xdc435b48ff86ea 0x250660f86aa8d6f 0x138a4a1c1b514b9 0x7c418649578ba2) (w 0x7cc29f41f18a4e 0x14cc73e41f3875a 0x1c1c1c38700875b 0x293c56b0ada))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,8781460923237484789902),(7,98967590600851),(8,657604719695413264),(10,11677450286),(11,13892796561),(12,14362820694),(16,109962371203209),(17,16241279009),(19,133603548848192),(24,9335142474671975383163),(26,516155),(27,113812339810368),(29,139103322112157),(32,626465670110157981007266300076),(34,16711630971),(36,9335065932722179743897),(38,53198934853679317580349574),(39,15168299147),(40,8486430077008122347534),(41,170160791865559531420650877358519016087566),(44,69520835551139058686623766),(51,576523981604839483),(52,24180287482403236169760779),(53,139104933011682),(54,16577323062),(56,6936754980772191027334),(57,10268778631),(62,623984044792762612013450477615),(64,623984045235574551670631890976),(68,14362001441),(70,96768768483467),(71,9335169527060629192904),(73,842269348726972551),(74,9187568535829147361433),(77,123708951093393),(80,932356186829086859),(87,4612231017210392829981),(89,279803767100653159093612191758),(90,139103322177681),(91,1135009370343432208),(94,136905574211810),(95,114910240563337),(96,1753174),(98,1139543761732968601),(100,138550948356150),(101,16241320050),(105,1108019113761636567),(106,329427561721328968968299800909627850612762),(107,1286294),(108,16241279039),(110,116560246309013),(111,13893181582),(118,9298194954321929101383),(120,8117274542246364078220),(121,869294244422115472),(122,9335043392731394293913),(123,549504033309073455),(124,123709890896017),(127,9335174031210347634857),(129,35666521691356002297102355),(131,73450730012205276104982587),(133,1121529363223486666),(143,5571448188348534546502),(149,139100771729565),(154,1135012671696887872),(162,1103501218603802792),(163,41210976767118297758225683717888278560),(164,9335043388333347782801),(165,71937543406702542388838534),(166,139102583742621),(174,9335174032860487844056),(175,86321730207798),(176,7084252339176946802713),(178,133054934393002),(179,121508115734677),(181,121508719665298),(183,63173790476715710720688274),(185,465519862226156918735029526667),(188,84672462856327),(204,10847144907794660253702),(205,1342104577746755594),(206,2028404386284037923462673126735878),(208,614092617205145550898492162182),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,113256207884342),(213,4722915986902954401854),(214,92918531571846),(215,95117554827398),(216,99515601338502),(220,9335156016812308357286),(223,139104597319885),(224,4722915986902954262575),(226,23757471843),(231,74357719596934552016502918),(232,7453178230496528367648),(233,126455112851590),(234,126455515504774),(238,36574359997414816983998489),(239,932351237483012235),(243,8486466149787955478592),(248,74962477686174994006483110),(249,16644907145),(254,1382812280044769598609393984000422480145874978),(256,76171255391340749206175803),(259,1121529912375025817),(264,8965955363578688839769),(267,1228815),(270,136905506963637),(271,15100747921),(275,1112507318345924655),(276,133605092352135),(279,34760712756848120325087279),(284,4058531420036948869134),(285,5010327163573976785170319663259790),(288,626472621581244268856678645904),(289,134704738697416),(290,65289927305010855409819782),(296,528136512374640449199211136474513553014818),(297,995357646566055968),(298,123709890822301),(299,6825975415691614281766),(300,38688024583653881232490513),(303,123616834470152191827386402),(305,116009685147786),(308,9335142496116479287505),(314,105565264421038),(323,102266662445202),(324,133052988022930),(325,4538335939129858514969),(330,102266997989522),(332,1108019114499334291),(337,1040450275608486038),(338,1139547061408768153),(339,702645114417717281),(345,136904298954897),(349,851243555451494426),(351,37178933583177474428526617),(352,36573252854964684002082833),(355,1135009371148738588),(359,123709487816849),(362,1112523810752897176),(365,6862891440529069260833),(369,16711950481),(370,139104932864145),(371,8596727727235715833911),(372,549472143847866394),(373,65591937160266257146192015),(374,576527830432464958),(375,12550643862),(376,130857051988138),(377,8781717648759559110798),(378,508960090113040416),(386,56523739003906202853113888),(387,38690090632502035968614432),(390,74962477686174994006343846),(392,38688024583647284028506141),(398,1121531562716274869),(400,9335142496666100777160),(401,1139535512979595432),(402,36574175502955779451183151),(408,1139534964767449288),(409,1135009370880303128),(413,5111781300645142238344178762965024),(415,304564381902401096526481186848),(416,12013715603),(417,463919145969770518),(420,133054665801851),(430,14429839495),(435,553978492052963360),(441,11745337483),(443,76169411027718040785748122),(446,117655663566870),(447,7969682573058819367047),(448,1040449725516693654),(451,8523368657784717828230),(452,74357719524866509396623495),(456,8928737577770829602848),(457,9187577560622534688968),(458,69520835334965726346870798),(459,6604483882421463040082),(460,113811198754963),(462,8781645593914367402126),(463,36574175471421786570547247),(464,626472622392973066244095180980),(465,972877035583225992),(470,36574175471427284665638967),(472,869293696008462390),(474,14564319433),(476,1013425378637856907),(478,524949448326762068645235622033),(479,113812742463627),(481,8781713152855103619244),(482,1121529913381937353),(485,133056813514957),(486,1040445325121503367),(490,9335174032860487811241),(491,68010047157495888950247560),(493,495439944778072134),(494,1121529912375124149),(495,614087780985281643245237567520),(496,495439944778039310),(497,495439394686681102),(498,136352327991353),(499,1071980970155548874),(500,74356870938581184680190095),(503,114363102503110),(504,10537255051),(506,9150233649831222059087),(513,9335169500119573962904),(514,9187491980133980053711),(518,133056008233113),(522,123159329751184),(523,9298167905237917990945),(526,1522279351851835410),(537,3800470679781707800623),(538,1261583),(540,9076834033689859629262),(541,124258371461295),(543,76473745677193116149776556),(547,9076892577186345853078),(548,8486285970618488635454),(550,136355080052904),(551,531473140380483654),(552,531473140380483606),(553,531473140380385302),(554,531472590289027094),(556,135804787302615),(557,76473745677178270796652714),(558,1695883),(560,76473671750585440714416270),(562,5608458770086332391440),(563,1112498519569260690),(570,1135040162172682447),(571,136905506840755),(578,8265006121922442043416),(585,1572993),(587,136903761952921),(589,381324222079993291746180333590),(592,1117015867454570701),(593,47152719195987747535282204),(597,4464404833902378016800),(605,1531919),(606,15100780698),(613,599227664330706584631615045772),(615,14832697501),(617,139102986379445),(618,9335169459979681013789),(621,9150593946049359388705),(625,4612217506412920422462),(626,4501537040870077489214),(627,16913465473),(629,1139516821147631786),(630,576514084792107088),(631,576514084792107040),(632,576514084792041504),(633,576514084523606048),(634,4612194960923368480800),(641,11745411211),(642,74357904059865642707370131),(644,16577749207),(645,626472924587507460705424441513),(646,562985691509096496),(648,70428304345846849644978223),(650,932341341542989959),(651,4353895526037841174575),(652,75264598429080764441837767),(655,71939609572669027589111950),(656,136902151200949),(657,8781686103218718883974),(658,609138438975003871660595617998),(659,534855083191151626089638256668),(661,10335953035),(662,1108013067185733798),(666,309521584070648515997811310680),(668,1117005970171084857),(674,3800385095994014294027),(685,1094480824873951386),(686,13892821137),(687,1108003719524958361),(690,1135031362455199883),(705,12349448321),(706,2474746159650508610282520186388512),(708,1094480824873951402),(709,1135040157205880856),(710,927847082864812096),(713,1008919573678522415),(714,123159127916625),(715,126457662529583),(716,1112523814443901082),(717,833229156942012454),(720,1062973770430914733),(721,1531967),(723,1139547611231699154),(730,16913268865),(731,508960090112598033),(735,4612194960922563051549),(737,1008911880117420065),(741,9298280542513239957673),(742,1135043461982658740),(748,15436013683),(762,135804854329514),(764,4464643554371925901368),(766,139103322079385),(767,16241320023),(768,133605092466827),(770,15638143161),(771,1135020368278282318),(774,41875732788922726355432490011169603768),(780,1751968433023369274),(782,7379494858986439647366),(784,13892763783),(785,8264843959344669401113),(786,995357646565670929),(787,139104932864207),(788,15436791927),(798,65289816381322892860866696),(802,1121529363223486678),(804,549472143847866410),(805,1108004270018519175),(807,1035907082286850064),(809,133605160050835),(810,8265069192107898028065),(813,9298276004824792498305),(815,563003285641101341),(816,599225243416750193356695281726),(818,544988887400505424),(819,544971292731113504),(822,7084198286085813821478),(823,14351864145614343323654),(824,71939572733228475556675718),(825,14315123789751604543522),(826,1089941486756053102),(827,15089733908562725388294),(828,1071952930192629902),(829,14564319436),(830,4243043903368260198426),(831,14499591230488700059682),(832,1837536825943408698),(833,563014832191553595),(834,11745312907),(836,3186987),(837,123709488234700),(838,80273610948675),(839,8966180596340978229422),(840,7969822201690302128264),(841,3219795),(842,648561780674912271),(843,1089994819244777677),(844,123709018407069),(845,123709890961623),(846,1035908187906162790),(847,1094493471136932041),(848,864758206584176687),(849,1089951383434608754),(850,80273610948720),(851,98967590625448),(853,702641815480746012),(854,8965959889170763694214),(855,1116972981198831736),(856,544971292731129894),(857,508960089509019662),(858,4464621029226963206169),(859,896269657999597593),(862,12617998490),(863,2474701579602850766449388749643802),(869,508960090381090833),(877,684627416971264024),(891,1035951066040360999),(904,8781668103664690380938),(905,9335174032859615396053),(906,292768064666468384),(907,8523413693780991524998),(908,1116998823077904536),(909,123709286916303),(911,12483674158),(913,16309403879),(914,1139541561501655210),(915,463901001410535438),(916,968386083359498387),(917,16644055094),(918,963853893275631759),(920,118207634554904),(922,1013429227197423769),(923,133606166700236),(925,639039),(928,138552290582606),(929,36574359997423614083653657),(931,1090001967546941642),(932,828755250638954631),(933,1008923974476628057),(935,73147133372155319469334667),(936,136902151110825),(941,516150),(943,123152752181295),(952,74962330049162661013184601),(961,64684615444095851909611552),(977,106115490021547),(986,4464621008333423632416),(990,9297595910695604715549),(1009,139104597057709),(1010,1008901983707070513),(1011,12550815883),(1012,1089992070465749194),(1013,508960089509019718),(1014,15436726383),(1015,14832836817),(1016,1071970524325290126),(1017,133049564938337),(1018,15436464239),(1019,4722659247634904252433),(1020,13825335343),(1021,9150621011627119288416),(1022,9150621011629736509529),(1023,74961001559282895781855264),(1024,1116971876787626000),(1025,562982942729912346),(1026,1286279),(1027,1139547611231625431),(1028,119311441690777),(1029,1990887),(1030,12886327342),(1031,75264413790483447813628076),(1032,549505682576826430),(1033,544988887064903712),(1034,14765670607),(1035,74962477686174994006606022),(1036,609138438938087859467591475374),(1037,119311240405195),(1038,8523373161384681005198),(1039,116562259992721),(1040,86321931640974),(1041,11745239063),(1042,611612203211930283137240973454),(1043,16309346511),(1044,9039999101684854522058),(1045,76168082596369125576400928),(1046,864776897878794299),(1047,10134642830),(1048,549504033107746875),(1049,10268819591),(1050,9334921798839721664636),(1051,12886425663),(1052,13892698139),(1053,16644751479),(1054,16644882551),(1055,7600923328665922953231),(1056,1094477525801844870),(1057,9113727496545490886798),(1058,508942495175229478),(1059,1108003719860527254),(1060,544997684231585830),(1061,1089919494174326806),(1062,95667175825457),(1063,959382729375531144),(1064,113809789468807),(1065,13960339591),(1066,111610899841052),(1067,9335043399328464060556),(1068,123709823803595),(1069,15101296794),(1070,62265288029311899844223009),(1071,133606166544550),(1072,14429921343),(1073,118209513709706),(1074,9298248986521670393966),(1075,15503909039),(1076,14429659278),(1077,14429667481),(1078,86322065752118),(1079,84672663699510),(1080,139103322185943),(1081,13892968602),(1082,1121529913448865973),(1083,810742502202146832),(1084,127007485706375),(1085,11745280145),(1086,123709622509772),(1087,1071952929991475335),(1088,4722659249834732945440),(1089,837755852756664378),(1090,8264992611671437213754),(1091,5756032738067560767504),(1092,1134987379708313724),(1093,864771402066083904),(1094,1008886590141939808),(1095,837749804301860922),(1096,9298010295745849467036),(1097,9298028310144627409052),(1098,138554371612865),(1099,8264925057129149480993),(1100,1040449725382910154),(1101,123709890896079),(1102,130857051578507),(1103,139103322103961),(1104,15168299178),(1105,113813011087535),(1106,139102986444973),(1107,9076766473647597731975),(1108,13892771987),(1109,16980385946),(1110,8264798949191549976654),(1111,60148413452881787332517935),(1112,9076811512942943191185),(1113,6825826766117115576342),(1114,12953493680),(1115,9150454358653791305872),(1116,62871522186868501603516555),(1117,136904298930380),(1118,16980386000),(1119,977398780709625990),(1120,40878588655868441953462502933638881302),(1121,15101264077),(1122,136353267245134),(1123,117660630048832),(1124,80273610948662),(1125,106114617548957),(1126,139101174358189),(1127,1116998273186873401),(1128,16980353224),(1129,1117015867252219958),(1130,113811198787734),(1131,85221413273654),(1132,9335174032858675609781),(1133,13892796555),(1134,13893066891),(1135,1013394037120024630),(1136,1116977929001156728),(1137,67706967152371985896177710),(1138,12416393279),(1139,113811266068650),(1140,842257252689756246),(1141,963883583378350223),(1142,563016481593065532),(1143,74962329904992492456370208),(1144,117661636952203),(1145,1089937637928083513),(1146,123709622001783),(1147,102814606057614),(1148,10336018579),(1149,12550611091),(1150,1139547611231617208),(1151,4464621029226292305958),(1152,133053457580171),(1153,9150454358104304099480),(1154,1139516821147631770),(1155,12550586510),(1156,16242229475),(1157,864771402401169472),(1158,14094393483),(1159,941312800562167878),(1160,4722915985253485469751),(1161,96217603424395),(1162,102816082477195),(1163,96218408665227),(1164,1139547611231699122),(1165,16510476463),(1166,544999334170386520),(1167,2015343),(1168,1121529913046393045),(1169,133606502359210),(1170,684625766025912344),(1171,1228947),(1172,106115355795602),(1173,139103322128538),(1174,133606233923750),(1175,1139547611231748312),(1176,9335174021314072199373),(1177,16644833409),(1178,8154433764214355206280),(1179,1135009371148263485),(1180,8486340029205837258813),(1181,8929061886975671803965),(1182,133605764030665),(1183,927847088032440384),(1184,702641815950508060),(1185,105565264421008),(1186,927821796849270862),(1187,106115422920879),(1188,1121531562246471833),(1189,138554371612844),(1190,1040445877024571527),(1191,4722803382616336891921),(1192,136351858401432),(1193,517946946456313882),(1194,12617998514),(1195,4612231017211802533950),(1196,136352328261805),(1197,11476877451),(1198,1139547061408506029),(1199,14429937811),(1200,129757540212911),(1201,139104933011687),(1202,103366643761203),(1203,1720459),(1204,1135037963149484234),(1205,9298010295746184970396),(1207,3837386685927263756335),(1208,1135033562417815654),(1209,139104932864208),(1210,4464643538427195088921),(1211,4722911471757045719072),(1212,1761427),(1213,508960090112655377),(1214,6309281904905026920462),(1216,12550815914),(1217,1089994819714367611),(1218,118211057508499),(1219,1117028512710705267),(1220,6789199049178161004692),(1222,138550948356208),(1223,136905774481494),(1224,135797740027990),(1225,117657945956491),(1226,1286286),(1227,12953542837),(1228,1135037963149082794),(1229,1089992070465708237),(1230,563016481592983602),(1231,123155705282656),(1232,4464503913093844484121),(1233,123709823746201),(1234,11208343687),(1235,1139531664621772981),(1236,9298167931629888307354),(1237,6161743979463638966294),(1238,6862481561285327970336),(1239,1116976274834137143),(1240,124258706907275),(1241,13960339595),(1243,460557219744052684357022113809),(1244,76473561092630749182853276),(1245,4169256924873861890073),(1246,14765670587),(1248,35667111987164711735386134),(1250,138554706501746),(1254,1089984372004577358),(1255,14161232019),(1256,106115221545105),(1258,1008889889078911009),(1259,1139534964297400475),(1260,134156727894231),(1261,9113623928597871190151),(1262,1035941176878686272),(1263,9335124482267993948349),(1264,7600747692134249873486),(1266,36876591447815424003498039),(1267,1400971),(1268,16712130787),(1269,1139544311153041589),(1270,37783433413511580656353362),(1271,139102315430088),(1272,74357424381469331744735432),(1275,123709555286161),(1276,576527830432464955),(1278,120960373448851),(1280,1071962825931726990),(1282,810742502202212376),(1283,4353697344013394558998),(1284,126457662595150),(1285,8929021365024385925136),(1288,71939646596776409152430217),(1289,12013748371),(1290,1531927),(1291,13892968595),(1292,1532054),(1294,9298276038911934242894),(1295,15101264079),(1296,16712057047),(1297,10066968622),(1298,14094557338),(1299,13892788359),(1300,68009751991583457846370444),(1301,1089988770118361227),(1302,1139544860908855483),(1303,133605092442251),(1304,968379483135492160),(1305,136355885326525),(1306,79169199677487),(1307,4353868498943659786262),(1308,76171477328801312108085426),(1309,36574359943371621388525623),(1310,91819556847751),(1311,113810661916807),(1312,14765482123),(1313,9076770979996004589718),(1314,116012101058702),(1315,133605092835482),(1316,1040449725315760270),(1318,15101214925),(1319,7084252354570109820987),(1320,4722911475606074622008),(1322,1108003719927357575),(1323,9076793497994342793366),(1324,114363102478511),(1325,14429610126),(1327,13893157006),(1328,14832722070),(1329,15101305032),(1330,1802379),(1331,1139545961896976571),(1332,14094540954),(1333,133056746307754),(1336,1121531561642565801),(1337,1089970077414260850),(1338,968389381491712064),(1339,14563532854),(1340,1135043461982617789),(1341,1040449725517127830),(1342,131404593012880),(1344,1117016417008984216),(1345,102266997989527),(1346,4722929497701970985022),(1348,123709286916241),(1349,133605160050838),(1350,133048558280807),(1351,15101296841),(1352,1035941169227751463),(1354,806229005225246854),(1355,139104060383445),(1356,8486430077008122298382),(1357,16980222106),(1358,1108019114164330709),(1359,1108019114164265114),(1360,4722659249284238778385),(1361,9039994573342993907826),(1363,4538335941879778246681),(1364,139104597319868),(1366,1108003719927636118),(1367,968389926616694843),(1368,15101173914),(1369,133056142303399),(1370,123709823754385),(1371,563016481593212990),(1372,9187586557925178097814),(1373,4464404833902378024992),(1374,12885426239),(1375,1022428728394137754),(1376,124808664146098),(1377,84672664182919),(1378,1013428676367556761),(1379,123709622419609),(1380,16510673103),(1381,9298231000168224235690),(1382,8781519472781755277454),(1383,8486434615247936536710),(1384,1071971074416271499),(1385,4501550551669362114607),(1386,15436013680),(1387,139104194674893),(1388,1139541562776740045),(1389,13892763793),(1390,133056008208589),(1391,15168037003),(1392,133606233923782),(1393,1466515),(1394,86321730297995),(1395,12617998506),(1396,106115221495953),(1398,5682286305719610327152),(1399,139101174431901),(1400,1139543759182471338),(1401,4464621025927757422624),(1402,1116991675178483841),(1403,128106058154153),(1405,2015439),(1406,544997684231815238),(1407,869293696008708231),(1408,13892763787),(1410,16711999663),(1411,1040450275608510671),(1412,1094477525802115206),(1414,837768498281513023),(1415,1108004270019068039),(1416,869297543829495962),(1417,13624361099),(1418,134156727935186),(1419,1228939),(1420,1163287),(1421,563003285104230429),(1422,8929066390027691409522),(1424,1035945575932084363),(1425,74357719524868162489761927),(1426,4722911482202070376473),(1427,1139547611231781064),(1428,15906521293),(1429,9187586567821520969938),(1431,1121529911972421813),(1432,2015463),(1434,106114617516185),(1435,134703127953589),(1436,846779546363895976),(1437,74357719596934552620490887),(1438,139101174456504),(1441,126453501845520),(1442,1121520017039106255),(1443,106115422855322),(1444,76171477328801312108347602),(1445,136903762043084),(1446,115462278439051),(1448,111064097464474),(1449,1892567),(1450,102266258841655),(1451,1139544312227045589),(1452,123709354033359),(1453,4722659247085215547417),(1454,106115422896285),(1455,4353940565334864707654),(1456,4722915982503162921015),(1457,1139545412141326556),(1458,120956816359563),(1459,106114684657821),(1460,8117522241875204046988),(1462,1433739),(1463,810742502202245148),(1464,9335115471767922434203),(1465,15101198541),(1466,1089992068720713908),(1467,16712057063),(1468,869295894830579856),(1469,139103322177693),(1470,12952510513),(1471,102816284008595),(1472,9076838540035581362345),(1473,508942496047685664),(1475,138553633398988),(1476,508942495779250208),(1478,8929093429219252453522),(1479,134706416558269),(1480,14429593735),(1481,2040039),(1482,623997044508990746100739088568),(1484,133604220297363),(1485,8781690624412680052871),(1486,1040428282691068039),(1487,8781690624962771632329),(1488,9335169527061367455956),(1491,98416626581638),(1492,1108004270019068057),(1493,138550881648769),(1494,9335169527061367455961),(1495,990907380299702411),(1497,127008090284167),(1498,15101264085),(1499,9298276039463368556754),(1501,133606502359242),(1502,1139544311555875029),(1503,4722659249833994739744),(1504,8781686103768810496168),(1505,1108004270018576455),(1506,13624287371),(1507,130855776862347),(1508,103916332540050),(1510,136902151209141),(1513,1117028513717321907),(1514,134156727574675),(1515,16712098030),(1516,9076870067985174831270),(1517,837768498281513018),(1518,14765605051),(1519,1139516821147566234),(1520,1090001966875721933),(1521,842269347451846790),(1522,1121523315305357481),(1523,133053592002706),(1524,508960090113048608),(1525,1089973925570625682),(1526,4464621029226963197977),(1528,74357719601440902301991080),(1529,133055068405939),(1530,74959009202801907127943200),(1531,9335119975917305544858),(1532,74357904041835846471565366),(1533,136902151110809),(1534,11208450182),(1535,16980386008),(1536,1163403),(1537,138553633398931),(1539,133605428011155),(1540,463919145969901590),(1543,7489887057315329925199),(1544,8781686103768810471592),(1545,1089974476467503274),(1546,102816149790862),(1547,623997044508990743351691714761),(1548,9298280544713001541833),(1549,8966153571446625517768),(1550,869296444452053127),(1551,1187979),(1552,8966135548799899549850),(1553,98967590600816),(1554,8265069192108703334433),(1555,1121529913046163637),(1556,557138306461838821665126088838),(1557,113812876869786),(1558,102816284008602),(1559,1008854700344655904),(1560,8375353294700285845542),(1561,136902151102633),(1562,1094501718279512214),(1563,133606166577322),(1564,8781519470032237764750),(1565,4722803379867624931353),(1567,680124364347875382),(1568,38689795484596856615600145),(1571,14094516411),(1572,102816485294234),(1573,869298093652418713),(1574,16980385979),(1575,7449731126),(1576,98967590600758),(1577,1108019114164297941),(1578,114363102445743),(1580,851247403742150698),(1581,103366643802266),(1583,10268860558),(1584,15435948086),(1585,14765605011),(1586,8781546491630270398599),(1587,15101296827),(1588,123709823770769),(1589,106114684625049),(1590,106114214731921),(1591,139103321661585),(1592,106115020071065),(1593,106114483200145),(1594,106115221594269),(1595,869298643206905910),(1596,864793391291850816),(1597,8597119583838369095820),(1598,10268844167),(1599,842269347720315015),(1600,103366643761299),(1601,66498447057536491931697290),(1603,103366643605651),(1604,869296444452053046),(1605,98967926169768),(1606,136349106577424),(1607,139102315413658),(1608,16980123835),(1610,136351925149754),(1611,44131105699797614385815567),(1612,102816082411655),(1613,14161174670),(1614,139104060448956),(1615,1089951383904444530),(1616,139101174456496),(1617,9298023808193931870364),(1618,74357424376962983069401231),(1619,8265109701964690702432),(1620,98416425255046),(1621,35666890743346460969328665),(1622,9076892583233458749586),(1623,9076870067985174356103),(1624,16980197533),(1625,9187514482735061278822),(1627,133605831139506),(1628,1094498968694898834),(1629,1089973925906169995),(1630,4612235493320014774298),(1631,6161892629038070423602),(1632,8781438389294415822982),(1633,1089988771125084306),(1634,648579924294492175),(1635,11745280135),(1636,8264830478787793731680),(1637,623986463087249809726000201760),(1638,1013431426220679325),(1639,4722659249284775673885),(1640,127007553347719),(1641,1135030263882932320),(1642,11745304711),(1643,74357941011897835161329815),(1644,124806650757288),(1645,98967590600871),(1646,1253523),(1647,6826088037025628405894),(1648,8781460923787441963176),(1649,8781492448984833540251),(1650,842266598605668486),(1651,864787345521631296),(1652,99517547561103),(1653,864793943195304000),(1654,1121498023584948377),(1655,837765747757408319),(1659,8265006138415116664865),(1660,4722915988552020377655),(1661,1094498968694907027),(1662,1071958427885191337),(1663,136352327663673),(1664,8264573726323993075744),(1665,1139541562776576173),(1666,139103388950701),(1667,118210050777223),(1668,1008891537675518010),(1669,96217066496016),(1670,837754752641056826),(1671,9150593980134220038176),(1672,9150593952648576835612),(1673,8929151952371149840465),(1675,792729753094520974),(1676,544997683828563985),(1677,1117015863091470423),(1678,126456320417850),(1679,1008911879848984609),(1680,1013422628717961364),(1681,16309403863),(1683,14429692051),(1684,1117015867252736089),(1686,4353868498392762753046),(1687,118210855911559),(1688,136353267327054),(1689,136354877939814),(1690,1071953480082710663),(1691,12617998475),(1692,1139547611231781052),(1693,53199082445646305766228104),(1694,14765236363),(1695,76473745659151227903410346),(1696,1139547610761617589),(1698,136355079987368),(1700,105563519238208),(1701,13960339598),(1702,1116961434917298230),(1703,9150422813659485626426),(1705,941364485729673359),(1707,2015407),(1708,117112015798416),(1709,7896134288640320413774),(1710,74357535124984718876623054),(1711,8929233021562488823895),(1712,1139516820946280621),(1713,126456723005504),(1714,1121529913046352050),(1715,136902151209113),(1716,1035941171509780551),(1717,35667112144808293027143702),(1719,16309346479),(1720,14094123101),(1721,84122774093878),(1722,508960090381475872),(1724,58337533795946528882434106),(1725,544988887132012576),(1727,139103322062995),(1728,128108541386920),(1730,1139535513248047272),(1731,133053390217270),(1732,123709823328401),(1733,103366643810479),(1734,106115422830749),(1735,133605160050823),(1736,4612194978516896579613),(1737,7121285483450149871763),(1738,9076834030390989144217),(1739,124258371362986),(1740,1135037963149123754),(1741,1089984923035975803),(1742,1040437629345456297),(1743,1139513522210095258),(1744,133605092581515),(1745,10201063448),(1746,139101174407321),(1747,1040448076115468492),(1748,106114684625063),(1749,927840490828922958),(1750,549472143847800858),(1751,1139547611231748280),(1752,8929215042904819138769),(1753,12482764847),(1754,1139544861982597307),(1755,8929151952371149299727),(1756,99517682008208),(1757,76473745659164423250985134),(1758,517946396499173398),(1759,1008905284121591904),(1760,47153494062834282639663137),(1761,702645114417979425),(1762,66498447197157976588845200),(1763,517946396499173414),(1764,927820693310414895),(1765,1139534415615697111),(1766,1035926881885814886),(1767,1117019159478525991),(1768,133605092442262),(1770,133605092892873),(1771,133053390495867),(1772,9335160520411197169845),(1773,299617156619161784526542594073),(1774,1425471),(1777,7932942210597533524001),(1778,138554706968699),(1779,123709421101171),(1780,111611772813446),(1781,105562780344367),(1784,106115489980561),(1785,47153715432770366409023521),(1788,9150688561780017922200),(1789,106115489964177),(1790,463918595744325646),(1791,106115422855313),(1793,126454038716440),(1794,12617998493),(1798,113812004118673),(1799,8486186877131357364311),(1800,10537345171),(1802,4612203964823819755546),(1803,11745312913),(1804,1135037957780095110),(1805,14765645971),(1806,10537279627),(1808,12953542813),(1809,9150422813660022513722),(1810,118210050629785),(1812,6309142291667310993422),(1813,562985691509096480),(1814,9334921798841533825192),(1819,54408008319310178454085665),(1820,1139547611231649980),(1821,1286159),(1824,139101174341777),(1825,136904298856652),(1827,9298122867041077305433),(1828,8781686130709462900941),(1829,869293696008462448),(1830,136902151053457),(1831,7600761203479598972961),(1832,770182610516664346),(1833,702645112270495777),(1834,74961887327300491655364664),(1836,136902151151773),(1837,1089955232597753970),(1838,9298276038905625952318),(1840,36876702119275416791932990),(1842,1067450430144184464),(1845,8781668103662005731462),(1846,9297969755651815989363),(1849,13892821131),(1851,102266259734699),(1852,510078449900901346236191719457),(1854,4464580493531110973495),(1855,2914864813214439653390),(1856,4722659249834531618863),(1858,6862873421734660751393),(1859,3800421136337515962385),(1860,76170813065839330475040839),(1861,837748703783444496),(1862,1089973374069727248),(1863,837753101829955608),(1864,1089973374606598168),(1865,8264848490437457002592),(1866,74961702814823761507975312),(1867,4612235490020338933786),(1868,9150548933144977547322),(1869,8929093430319905046642),(1871,123709018439833),(1872,4169428079254035374094),(1873,4169428079254035619857),(1874,569514684613822455750634979375),(1875,139103321989293),(1876,9297843626821280489496),(1877,8929215034653381017714),(1879,138546720432240),(1880,1540283),(1882,133605428486346),(1883,126456320352314),(1884,126458870489184),(1885,74961665921321318558793817),(1886,8929061900173704495227),(1887,1035930177131929702),(1889,1089994267609227360),(1890,1139541011410165914),(1891,102262836715632),(1893,1117015867252408409),(1894,1116994970424639603),(1897,136354877866095),(1898,4169428084752130891790),(1899,4464621008332886638617),(1900,475414919653802221417068355616),(1903,8265069192108434898991),(1904,7084337934513203847201),(1906,1035908187906162799),(1908,124258707005615),(1910,12550586515),(1911,16980074653),(1912,7084391982655930638369),(1913,102814740168816),(1914,1017927327722881162),(1916,16510640331),(1917,932356186829086862),(1918,927843786075037774),(1919,139102315061402),(1920,623996737628375285744263356448),(1921,9150292205975515480184),(1922,8486466157489234174016),(1924,1108019114163789971),(1926,126451353772071),(1927,47153494035810483368894497),(1928,13892796558),(1930,932341339932147846),(1931,623997044508990739502998323344),(1932,44131105699797613446176793),(1933,120960708993171),(1934,14765670539),(1937,1040450275608535247),(1938,833229156942012438),(1940,1008892085954682913),(1941,67704310442866373541879840),(1944,16979828875),(1945,118209245290641),(1946,14832787606),(1947,864774697177841687),(1948,16644980855),(1951,914291202865094726),(1952,8486340029207381065789),(1953,684626315714240545),(1954,123709823811729),(1955,914291202865094670),(1956,918831641232777354),(1958,9150517389805241843832),(1959,4353895520541424082966),(1960,75264413790486196592697516),(1961,117657945882758),(1962,1135006073687965825),(1963,73148276741502573050716192),(1964,76171477090079192420417688),(1966,4243142982560129671193),(1968,599210131844018519090729189408),(1971,15101264029),(1972,139101912760467),(1973,73147133363158017295720562),(1974,8929093428119875035250),(1975,8929093423172072710258),(1977,941318849084227671),(1978,576525631207882811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570995 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290410583cd0d55 0x14fc25186fc8a7f 0x1c1c40a841b18c6 0x15ac37c870110aa) (w 0x12e44ab856f0ada 0x44429344a38e1a 0x1be438087070546 0xbb42b7856d0ad6)) (q (w 0x11cc68884790e06 0x184c38685d10cc6 0x14d417645278e0a 0x198c38284a30a4e) (w 0x128e38686130ba2 0x106c5ac871b1b4d 0x1a5c23a85010b22 0x255c38645278b0e))) (q (q (w 0x15bc48d86f88a6b 0x1c1c2b687010bde 0x186c293453f8ad6 0x1c042d986130ba2) (w 0x149e2b587070ada 0x149a2aacacb0aa9 0x1c3425185350a7e 0x13f439a84fa8947)) (q (w 0x45408986ae8a4f 0x5440ab8cb88a6b 0xbf229fcdd1186a 0x12cc65689d91466) (w 0x28cc2d545918852 0x55451745d19792 0x20f42eb853f0a6a 0x178c06085dd0196)))) (q (q (q (w 0x1cc40c980108a6b 0x2ea234bc113022a 0x173c0c48e030922 0x1be641e85e30182) (w 0x182a381c48909fd 0x10844f8473599ae 0x13b2210c36b0906 0x2d2c1db8eb50972)) (q (w 0x1ea41fd863908e6 0x32c41e8ad50bc2 0x21562f180c10bba 0x138430086530d39) (w 0x27c46ae8369125e 0x173c42a8d8f01a6 0x178c0608429107a 0x17843e085dd0196))) (q (q (w 0xf3c568869c90ab 0x15e440a8a251152 0x2a2c6c7869f06de 0x1be432f491b8852) (w 0x1f5475a84cf0e0e 0x12345a588070766 0x20f442a891b08e6 0x32c2f180c10852)) (q (w 0xece2f087c10bba 0x16ac541860d1029 0x16ec38984211516 0x173c1d9836b0906) (w 0x304214883d05b2 0xece2ee80cb0bc6 0x34c2638f41020d 0x2ae439a85b90faa))))) (q (q (q (q (w 0x173c21483b30912 0x177406585e30182 0x41e2f0883d05b2 0x69c216811314f5) (w 0xece40e80a5013e 0x4540898155034d 0x2d2c214853f14d2 0x177406581070a6a)) (q (w 0xe02210c5e30182 0x10a465c81510226 0x14fe2be8818899f 0xb6421084cf020d) (w 0x178c06085dd0196 0xdbc28c84688843 0x383c3e045199696 0x1a14051888e8c1b))) (q (q (w 0x2d543ad46f982fe 0x14162f685048e27 0x25c1258da903a5 0x1dda0e9c00704de) (w 0x4041a147359d42 0x1bac4d087c6900f 0x97c18848158eba 0x1cbc15882b50ce6)) (q (w 0x97e32386370f96 0xabc12f8b3d0f15 0x186434087650046 0x534385861b05b2) (w 0x5363ee85e9008a 0x1eb43a68e870da5 0x1f4423a896113ee 0x263c51089e91176)))) (q (q (q (w 0x298c26186570bce 0x5fc08a8b1c84bf 0x1d3c35142b18302 0xac450c8177004a) (w 0x6ac3eb42b192be 0x15546cc8d8a856b 0x21fa188c20b0af6 0x54c0d34475839a)) (q (w 0x3a6c64082fd08ea 0x2424105857b1b3a 0x53c35146198622 0x28c04e86a28c8f) (w 0x1d3e0718eec8d03 0x2f9c144829106ad 0x312c588474f8e9e 0x11e432f48198632))) (q (q (w 0xc6462582f6903b 0x31f458e817e85ef 0x28aa42ac8fb193e 0x5f40bf8e5b021e) (w 0x2a241de487f82ae 0x9435188a90156 0x5f40bf8e9b0982 0x1f9c0ab895518ce)) (q (w 0x2a043a78b5d1206 0x1f7a481c87f0562 0x55c38589050cbe 0x240c3e2847f16ba) (w 0x21fc378874f0fba 0x1b2c57486d290ff 0x3a6c3ef82cb097e 0x55c4aa870b120a)))))) (q (q (q (q (q (w 0x97c60c46cb96ba 0x31345318b470ace 0xfe427d88c302ae 0x18145bc425f89fe) (w 0x6ec275852d0b96 0x8d411b85e703ee 0x1c9c42587d106e2 0x15bc3a7876501b2)) (q (w 0x1f5c3a686d304ba 0x1eec171825f08e6 0x21fc36587c50562 0x97e50a87d70e9e) (w 0x97a158cbcd0f45 0x2b1212fc4bb0046 0x1afc15544bb893a 0xd641ad8303055e))) (q (q (w 0x36dc05980d48d7f 0x29cc13987d70da6 0x1c2c1818329049e 0x3db4577835706b6) (w 0x2ce0118765114a 0x17c02a84cb175d 0x201464f80ab10d6 0x12fc38589950286)) (q (w 0x1d3466e80b30fbe 0x2ce25c825f0ef2 0x3964539832b00e1 0xb1446c4071900a) (w 0x2c6c3ef88a514e6 0x25e453880710e16 0x11fc3dd87dd1322 0x11cc05986f11abe)))) (q (q (q (w 0xf6427884f30972 0x1c63f9802309d2 0x1f5a059ccdd0d45 0x1c603880d587f6) (w 0x1a8c53581551d89 0xca475e87491bd2 0x375c66e8f6d06ae 0x12fe6f2804512ba)) (q (w 0x11fe23f802305e9 0x39dc25f86f10fae 0x379402287dd12ba 0x36c2038c25f00e2) (w 0x362427d8d590916 0x131410044bf89fa 0x15d41ec80cb097e 0x34ea100c7790fae))) (q (q (w 0x7bc0f1852911d6 0x19641ad85f10c0a 0x3af42a1854704e6 0x10dc19484af1e3a) (w 0x2aa4316841310fa 0x22f4547808f09f6 0x375c1a488a516c6 0x12fe6f280451306)) (q (w 0x104c08082730d7d 0xca41e587bb14e6 0x2aa4316813b04d2 0x2a3c452885b09f6) (w 0x1e742628b63117a 0x1d9406c80cb0f96 0xf2c4e282ec8797 0xf6425f87790aea))))) (q (q (q (q (w 0x80437880cb01b2 0x1d3412f80710f8a 0x8060278ef480e3 0x5441e5c8a902f9) (w 0x297c05286a30997 0x2424284851b11e2 0x1eb412f8afb0402 0x1a8a12fc11900e2)) (q (w 0x1bc45138cdd08ba 0x1c603887ad04be 0x97e1dd88531d55 0x1d32302c2b70ec9) (w 0x1c43c580230722 0x1c43c586f10c0a 0x131c2df870a8723 0x1c43c587d70046))) (q (q (w 0x103427d87df0e9a 0xe442068bff0722 0x18167a384b6881b 0xe4463e8c1f0165) (w 0x1de4702870a8167 0x1e2c181830b0626 0x964369439180e2 0x124c3a680d90166)) (q (w 0x966038878b0046 0x8c47743918722 0x2dd235fc74d00e2 0x1afc31880450b8a) (w 0x10040e084f10972 0x124c06c80cb0fae 0xc0c20680230f8a 0x1b4c1c887df04b2)))) (q (q (q (w 0x1c63a680710166 0x355a059c7f30ce9 0x3641a888f3029a 0x9943f9802300e2) (w 0x208449d414d8166 0x26cc66886a311ee 0x15ac3d687d10152 0x536038814d0ada)) (q (w 0x2cd41ab88cd1ed5 0x31427f425980e2 0x9643c5814d0f8a 0x34dc351414d8606) (w 0x3145bd893b11f6 0xe4618182590f16 0x26c42818ab3178d 0xe4420a8a170d46))) (q (q (w 0x15ec369814d19aa 0x24ea0a6c7d700e2 0x21ec72d88551c3a 0x1c412c878b029a) (w 0x34dc49d414d8606 0x205a1c8c3031c3a 0x2e4c204823b0aa2 0x1eb43e88c551146)) (q (w 0xc4176856d0ad6 0xac049824d1276 0xe443518d35005a 0x124c3c5818101c2) (w 0x32c6f880971c2e 0xc0c038857b01b2 0x2d6c3b240318fae 0x1b4c3eb82650cd6))))))) (q (q (q (q (q (q (w 0x326435140938046 0x1c462d814f0d02 0x11347ab87ac829f 0x152c412852914b2) (w 0xac2f8824d0a92 0x1a043518467022a 0x8c3eb80710af6 0x1f144c182ec8477)) (q (w 0x1eb423e856d12f6 0x8ec0898a170f76 0x8c03880d90196 0x198c25c86d30de2) (w 0x1a0211dc7d70fba 0x8ec0be818102a2 0x29cc318862f058a 0xd6446681e905aa))) (q (q (w 0x24c3c58d5706ae 0xc41818071029e 0x355a018c14d0de2 0x1a1444e89090a3a) (w 0x1c42bd80310a06 0x264c44e89128063 0x355c29188670a3a 0x83428180050af6)) (q (w 0x11fc3ee4093813a 0x1544412414d808a 0xf344a686591df6 0x15ec053838b039a) (w 0x8ee62d8778829f 0x2dfa16acbed0fb9 0xe4603886a31952 0x1c41c880a318fd)))) (q (q (q (w 0x54c0058bea8723 0x82603883910412 0x1e2a1c8c34f0f15 0x1a4c3434307860e) (w 0x11361048864881b 0x19fc001826100d1 0x17c428781990d0e 0xb0409180331aae)) (q (w 0x8ac3e5879d0e5e 0x1eec23e802300e2 0x25c3698d130fba 0x34437880fd00e2) (w 0x9f4155811300f2 0xaf407e80cb0552 0x1de406c87dd0de2 0x662001c82f0412))) (q (q (w 0x3bc0ed841d081a 0x143c090812308a2 0x4543dd85f108fa 0x32c28186a30026) (w 0x1f7407e80710456 0x375c6ab870b0376 0x1bc4104802300e2 0x32c33186608027)) (q (w 0xc00980d90fba 0x32c154827f0556 0x1f7437882bd01fa 0xe104877901b2) (w 0x4e03888670fa1 0x297c1dd838b0e8d 0x1c2019c57b014e 0xe7427f40698152))))) (q (q (q (q (w 0xc3408180814f 0x3463b2807101e6 0x95420380a9014d 0x15ec0688d211b8a) (w 0x1f5c53982c50536 0x1c2c133826b1eda 0xc3c1ac83571be2 0x29e03888030606)) (q (w 0x29c068ccbd0f15 0xad43d640a78c2a 0x271430a80d90196 0x252c01940ef8c36) (w 0x34f4631825f0d46 0x186c03884b90776 0x3d8430d89c509e2 0x99c50587d70802))) (q (q (w 0x1f1430d89c500e2 0xce1a380ef014e 0x29ca053c06901dd 0x92c0e488cb116a) (w 0x1c40778581014e 0x3a5c38540a78066 0x3042053c615014e 0x22d419b81b30436)) (q (w 0x29ca090c07106b2 0x92c1ac83271b52 0xb640908b6700d2 0x1c407785810c36) (w 0x185406880a70066 0x364018834e8067 0xcc3ef878b0926 0xca45514069849e)))) (q (q (q (w 0x99c53980330fbe 0x2aa4034807104d6 0x9ac1338a730652 0x96437840a780e2) (w 0x282c3eb8d1901a3 0x18c42e287dd068e 0x9ac1338a730652 0xcc3ef807100d2)) (q (w 0x282c3eb87c50c4a 0x29c0388069068e 0x1a601987df00d2 0xb52053c0311b59) (w 0x3be3b287d1008a 0x4ec03882e10475 0x38ac3bc41218606 0x8c03880d9060a))) (q (q (w 0xc6c6c541238572 0x51a0ccc0710c32 0x1143f984e90046 0x1a8c1cd8728828f) (w 0x3bc56f83210de2 0xfe40a38b530a12 0x1c41dd89db1bca 0x6646ab8a591b36)) (q (w 0x3be03883bb0fae 0x25740a68f6f0de1 0x1f5c0cc8de5008a 0x3be05980ef0f5a) (w 0x1fcc01188f3199d 0x375c022870b0fba 0x3bc3c580b30ef2 0x51e5f98a2481df)))))) (q (q (q (q (q (w 0x1eb41fd8bf30c09 0x1e46168293028e 0x362c60a820b19c6 0x1f5c038857b01de) (w 0x2b41a78a0a81df 0x1fcc011807101b2 0x2b618180ef049e 0x8840da831504f1)) (q (w 0x29cc1358390828f 0x8c03880d9028e 0x884181824f0fe6 0x82c57380ef015a) (w 0xca406840ad80e2 0x99c1358a73029a 0x3641a7878b0fae 0x93c3f9802300e2))) (q (q (w 0x2cc0568de501de 0x486059812101a3 0x48406882df00d1 0x1de407780b30046) (w 0xbc28a40b3815a 0x54403486a303ee 0x228c788883902aa 0x2cc3d683bb0152)) (q (w 0x1c407780ad0ef2 0x2acc6cb40ad8046 0x9341dd80b39146 0x2b42b480710152) (w 0x1eb42b687d681a3 0x7dc05680d101df 0x191a034c02300d2 0x1eb43e888d5079a)))) (q (q (q (w 0x82c3eb856d0ad6 0x1c41048915015a 0x1c4054883881a3 0x486068877900d2) (w 0x4843d680d509e5 0x42408987bb1abe 0x3563f984e90046 0x1c406a88d501dd)) (q (w 0x1de4034813b015a 0x1a040bf40d581a2 0x1de4034813b01aa 0x1f7a034c07101a2) (w 0x1de441c8033014e 0x7dc32180230416 0x1c405680a911ce 0xce05680ef00d2))) (q (q (w 0x4e3dd850f0025 0x1f12034c4891a89 0x4c225803315ba 0x32c33d8660814f) (w 0x1a0a056c66301b2 0x2b450f87ad0ada 0x1de401987c50196 0x1f5c5c987dd014e)) (q (w 0x902056cde50fbe 0x1c42fe800310f6 0xcc3e284c50896 0x13c28d80a08007) (w 0x53c1dd8d7f0d46 0x2b46ab87650006 0x1f1403880a71726 0xe3eb80130066))))) (q (q (q (q (w 0x8c06c831b060d 0x198c00187650062 0x4e3eb8b930fba 0xbe460982971551) (w 0x1f14038820b0026 0x1f72009c0030066 0x27143ef8b930246 0x1c400986190f16)) (q (w 0x2982001c7650006 0x1f142628969089a 0x15ec00189090066 0x1f1454787d700e2) (w 0x379417640138066 0x17c422c84fa8047 0x298c03880031aae 0x4c2f980330f8a))) (q (q (w 0x13e41ba890e8063 0x17d41d788bb0f5a 0x82c21d899105e2 0x1f44022865914c6) (w 0x1c42bd80031212 0x1f1401887dd0026 0x32c24982ed0066 0x1914308404f81b2)) (q (w 0xd5c18e82a10bd2 0x99c29e8a73058a 0x4c001807104d6 0xcc3e280310fba) (w 0x80c7a84013809e 0x15ec001835b1822 0x1f74009875100e2 0x1f44546804f0062)))) (q (q (q (w 0x5cc0bf40038006 0x1b9c2b686ee8027 0x23c754891c8063 0xfbc22b8a4c8067) (w 0x1b9c38d86e710fa 0x198c528404f8902 0x121c60d40718a66 0xa027c04f07b2)) (q (w 0x11cc02786f30066 0x12243768481090e 0xbb2019cb530dde 0x1cc450c404f8bba) (w 0x29e52380028143 0x174056ca4717d5 0x54c005817f00be 0x375453140a18142))) (q (q (w 0x541c386e68197 0x15ac2b7856d0dda 0x3565238e9081a3 0x1bb461b804f0005) (w 0x213436f80d50e4e 0x27402d805d0dba 0x300403c805f0116 0x1bbc019800501a2)) (q (w 0x28437184931b46 0x346398817c809f 0x2a2c74840d5809e 0x3be2e7883081b3) (w 0x48602787310301 0x192c23680e90db5 0x354090892501de 0x1b84027873101b2)))))))) (q (q (q (q (q (q (q (w 0x1b8c37780330142 0xc4456986dc809f 0x162c5a986ed1212 0x13ec6d180cb0dde) (w 0x28601986f309fe 0x3a9c38c89470081 0x13ec27f80a10636 0x38b2020c04f0066)) (q (w 0xac45388ea708b6 0x17a402780330636 0x37fc50240a18082 0x32c5ca8f17058a) (w 0x13fc4618a71080a 0x1042f4804f0066 0x10601984fb0142 0xcc027c0cb09f5))) (q (q (w 0x35601984fa8143 0xf3c2f484c51e2d 0x3644fb8a6281b3 0x13fc01980a101aa) (w 0xcc27f40d58066 0x3a420284fa81d3 0x1c6a06ac03301aa 0x2ed2074c0331e46)) (q (w 0x32fc29640ef8066 0x17bc1cd83a5108e 0x48446184128243 0xc14080ef1512) (w 0x1043708da30066 0x1b7c06a86f30bae 0x13e019804f01d2 0x15ac05080670005)))) (q (q (q (w 0x104370804f0dda 0x35437986ef0cc6 0x1bba019c03309fe 0xa020c6dd0ade) (w 0x4f40d1404f90be 0x349c36d40a1827e 0x2b9206ace1d1722 0x1ac00140e99326)) (q (w 0xd1c2ae848481df 0x8b4324412193aa 0x34a2091c2811b8e 0x37f402986ed1726) (w 0x1b746d1885d04b6 0x1b7c37485e31c2e 0x265403c81210dce 0x1b6c0728eff0dea))) (q (q (w 0x5f44ea80e9100a 0xd1c24286eb0286 0x275424280d50dde 0x134442b4053868e) (w 0x51e65b80028243 0x1bca0a6c3bb1491 0x2d4420d8537133a 0x1bb42f7852d096e)) (q (w 0xf840dd81c306e2 0x17743708281055a 0x15d437a8003171a 0x1b740908a4707fa) (w 0x15402f86e701fa 0x27c02e817d0d0a 0x26540a186db00f2 0x35435c880512f2))))) (q (q (q (q (w 0x1b8c6d186df0dd6 0x25e436d40d580a6 0x3546e18c1f1722 0x37c402040d58dd6) (w 0x5ce4a980028083 0x99c716820b0b11 0x38b20cccca104d6 0xc6c1ac826b128e)) (q (w 0x76c0ff8af083b7 0x19a43ae41998332 0x3a1c3d241db8ec6 0x16543a287c10d9a) (w 0x82637b881483ff 0x21440d280eb1449 0x8b60ab89551602 0x8ee37781010ec5))) (q (q (w 0x2aa120c29112a9 0x5f40bf8993004a 0x9664e08dcc84ab 0x14212fcb450e81) (w 0x1461ec86d10106 0x2e3c3088d8109fd 0x1b42130c49306ae 0x1d8a13cc6d70cba)) (q (w 0x1bd213ec7690cba 0xd0414a427f8cba 0xd6424942919506 0x1f5432e87ce852b) (w 0xad66fe80c0852f 0xa160c5af0005 0x19a43b942d58e46 0x67432442df8eee)))) (q (q (q (w 0x163c6b2800285c3 0x9fa182c41b0a02 0x9fe13e823b0202 0xc1e61186691b7d) (w 0xc86499813b1155 0x124c1a0cb3715e9 0x9c41398306869f 0x19a43e743878926)) (q (w 0x2f5c00143918f82 0xcb41948af48737 0x179c130439d8926 0x1264283853c84c3) (w 0x6d443a83dd043a 0x32c60b43ef8926 0x13fc57d843914c6 0x17a42448b9309f6))) (q (q (w 0x25cc27b843e8803 0xfbc2a087e30c5a 0x1ac2f285b917ae 0x206c08543ef8926) (w 0xb9431384fb1ab2 0x42e1f784c5117a 0x13ec12f84731e9d 0x3a1c3a0425f8c72)) (q (w 0x390c13c83f90e36 0x130c260849913ee 0x30413f825f14c6 0x2e4c08582970802) (w 0x9e633186ee84bf 0xa13fc8b306ad 0x324424942979016 0x6dc1a78aa887df)))))) (q (q (q (q (q (w 0xd3e12f84e7073a 0x97c1a7839d0e31 0x160c32d44018926 0x97c1a782d70802) (w 0x100612f84e6869f 0x22da13cc2790de5 0xd3c115829504e6 0x5ca202c25f0926)) (q (w 0x7840f6892d0642 0xc0c39583ef192a 0xd3c200825f080a 0x124c792835a83c3) (w 0x30400181010e56 0xfbc64a8b531016 0x97c0f0872b04f2 0x1fc11b41e18802))) (q (q (w 0x93c139819d191a 0xaf41ad879f0f9a 0x18ec31c82ab055e 0x70c0eb84930c7e) (w 0x36b40fc81fb0e56 0x70c31c8637140e 0xc0c39581e11a66 0x1c6418d8c950642)) (q (w 0x97c1a781b50926 0x10a4652419d8802 0x5cc69185ed0af2 0x3f408080c10302) (w 0xc6c64a8321033a 0x78424987190606 0xd3c0da84010e56 0x5ce12f827904be)))) (q (q (q (w 0x12427d848b0569 0x34c41fa8c8d0106 0x139c6378493113e 0x67669984e902e6) (w 0x75e273839d0529 0xd641158e651939 0x31bc249819d073a 0x25720cec17309ce)) (q (w 0x75c13b8e650d1e 0x5cc637822b0926 0x75e273819d07de 0x31440d85611775) (w 0x2a3c27d8d5906de 0x6740eb804909fa 0x5cc2738c6f113e 0x5ac09940498926))) (q (q (w 0xe9c0258007003e 0x13ec27f89350186 0x12746b38bfb158a 0x124c0b98049059a) (w 0xb2c1628306803f 0x7b418340498926 0x2d2c061c8d90c1e 0x16d42b185610092)) (q (w 0x16d20b5c5e9003e 0x34fa061c0490186 0x5ce3f185b9040a 0xc0b98dc705bd) (w 0xabc02487e30b72 0xe440e185b506aa 0x124c00f81db1726 0x6764eb8a9a82e7))))) (q (q (q (q (w 0x75e2f48b4b0a15 0x15840ce8b271211 0x12418381d706d2 0x16d4249832d0652) (w 0x6ba0cecb93003e 0xf0458780ab14b6 0x30c10c8a6b094e 0x17144688387091a)) (q (w 0x5ac31786331a72 0x17a457d819d02e6 0x30e00f85b50456 0x19a4028c0510f55) (w 0x9c40b5c59503fe 0x30c060801f0456 0x166c1aa41738926 0x24240e1820102e6))) (q (q (w 0xb7c0ed822b0722 0x1f8c2dc80031922 0x7c2da8493065a 0x14441c841739726) (w 0x18e44b1806b1b5e 0x1242da81db0c76 0x5aa035c01f02e6 0xd6c19483870402)) (q (w 0x3244060822b06ae 0x12424985b50186 0x1ac484801f02e6 0x7e00f89331726) (w 0xa54133826b0681 0x124c31f801f002a 0x122035c9331552 0x124c1ab806b0216)))) (q (q (q (w 0x18fc00f8015119a 0xc8472840498926 0x18dc64a835b19fa 0x15ec670831b0606) (w 0x18fc00f8015065a 0x1ae24980490652 0x124194832d101d 0x542bd806b0926)) (q (w 0xc1a035c63f003e 0x1ac135839d0216 0xcb431f801f002a 0x12624980490652) (w 0x124c5fd806b89ce 0xa7c66a8c288187 0x16d47aa849d1ace 0x30c135826704de))) (q (q (w 0x18fc00f8015059a 0x30e03580490926 0xf74305826109f5 0x124c1ab82a100d6) (w 0xf1c07284b08217 0x298c0a884fd02fa 0x42c24c88bb19d2 0x9ac1338f551756)) (q (w 0x18fc00f80150b6a 0x5ae03580490926 0x3d4c0158a7d0499 0x42c244816b0302) (w 0x9bc2da8f551756 0x7c00a826b04ce 0x1ac02484930c7e 0x1d4468b40c38186))))))) (q (q (q (q (q (q (w 0x124c31f801f002a 0x18e44d5416b80d6 0x5ce024863f04fa 0x3f40b9857b048d) (w 0x7c00a835b055e 0x6bc49384930c7e 0x2eac0b580a3013a 0x18fc00f801506b6)) (q (w 0x30e06180490926 0x322a0b5cd6f0005 0x2eac1ad826b0216 0x18fc00f80150436) (w 0x1242da80c30926 0x30c03584930562 0xd6c10d8baa8217 0x30c0248493052a))) (q (q (w 0x21d46b7853c82e7 0x99c2da86a70932 0x18fc00f801504d6 0x30c03580490926) (w 0x22ec56e81730216 0x1ac08585b50912 0x3364188401f8092 0x99c13583150093)) (q (w 0xd5c120804880d7 0x126135826700d6 0x1ae3ac83b10d29 0x45a061c3531d61) (w 0x5fc1398091001e 0xc5c0ab825502fa 0x46402480c306ae 0x7c1764049932e)))) (q (q (q (w 0x42e28280028187 0x3cda0b9cc2d0029 0x1b8a0cec10100a6 0x64c36d41d780a6) (w 0x6ae00f81aa83b7 0x1b0a0f0c01f1221 0x1dbc5ed808304e6 0x2ce20fcc31b065a)) (q (w 0x35e2120c35703d2 0x1dbc04186c31bf6 0x7e60fc824103f2 0x962120cc971289) (w 0xd5c2bb82af020e 0x39dc5ed83371332 0x5fc0c0815701fa 0xd1403c822b132a))) (q (q (w 0xb640fc8cd900d6 0x193c0418a9083f3 0x96666287aa848f 0x2d0c12fc9230005) (w 0x95c1ab42618bba 0x1e449182470302 0x20c13083450442 0x9c410c81b700d6)) (q (w 0xd142714257844a 0x9e600f8f7484ef 0x95c6098e8d0381 0x864112808304c2) (w 0x1ac1a282590442 0x95e00f8271036e 0xa344ae85f303f9 0x8c413b82e10f62))))) (q (q (q (q (w 0x36f415681d90386 0x304c3b789cd0502 0x1fe410981b70006 0x1e9c3c8834504b2) (w 0x1b2403d807f0e42 0x248c123827e80f7 0x1e458c834500f6 0x1ac1108219044a)) (q (w 0x1ee1388257036e 0x1ec2ee825f1411 0x89410c806b04ae 0x16dc373407b836e) (w 0x124412c86c90f4a 0x2f9413984730912 0x76672c8e4e80ff 0x36ac0fec5070439))) (q (q (w 0x23142f180c100fe 0x1fe03d87591412 0xea40da81fd0a79 0x20f20fec87507ba) (w 0x37320fec1fd1016 0x9cc66c81f9099e 0x20c4058b4283f3 0x178406081f900fe)) (q (w 0x1ec0fe806b0bc6 0x1d740c48be880f7 0x22e4239806907f2 0xc7402b860b0752) (w 0x1b7c07088c90542 0x5fc5c8818106ae 0x31d443486fb0ec6 0x20c0da82c50d82)))) (q (q (q (w 0x1774060875900d6 0x1ec0018f390bfe 0x8a02bc0790b9e 0xb141ab83150652) (w 0x15c1158ddd0ff2 0x7c5424023803e 0x1a650e85f880af 0xa03dc01f19f1)) (q (w 0x17b4001407f8852 0x7f62f2800283f3 0xa109c2830005 0x170400142198b7a) (w 0x8862d48002843b 0xa112c5ab0005 0x141c00142318b5a 0x97e2c385c884af))) (q (q (w 0xa130c8410005 0x167400142718b4a 0x9f600f835084ef 0xa2213fc01f0695) (w 0x7c27942838b0e 0xa3600f84ee8513 0x17ea14ac5b90005 0x7c2fb42b5803e)) (q (w 0xb86212800285bf 0xa176c5870861 0x10b40014307885e 0xc762cf80028637) (w 0x13b2190c01f09e1 0x7c30f4337803e 0xd2e2f580028683 0xa1a7c5870b8d)))))) (q (q (q (q (q (w 0xa1400143518b76 0xd3600f834c850b 0x24221a9c01f1101 0x2a7c00143558b0e) (w 0xe465a48002870f 0x2d821cecb090005 0x2d5c00143a9803e 0xfbe5db800287bb)) (q (w 0xa1fac5871741 0x2b840014401977a 0x101e00f8b24880b 0xa206c01f13f1) (w 0x2484001441d953a 0xf161e28002884b 0x1fa2214cbbb0005 0x161c533442d8b0e))) (q (q (w 0x10c62c38c18885f 0x23a21ccb990005 0x161c5d6408f8b0e 0x19e00f80668877) (w 0xa226cc530005 0x301c00144518d3e 0x116665c800288af 0xa05ec0bd0005)) (q (w 0x161c5c6445b984e 0x12162c38cba88ff 0xa249c01f1541 0x161c5c744b197f2) (w 0x138e48c8002899f 0xa273c01f1d01 0x363c00144ed9472 0x13c669c800289df)))) (q (q (q (w 0xa279c5870b95 0x209c00145059a46 0x142e59780028a0f 0xa287ccad0005) (w 0x2c9c00145119b42 0x14766e880028a2b 0x29aa294cdd90005 0x161c152452d8b0e)) (q (w 0x14de71c8002854b 0xa2c1c8fd0005 0x30dc001458992c6 0x6e60dc80028b1f) (w 0xcea2cdc01f0fed 0x7c3ff433b803e 0x167e00f8bbe8b3b 0x39722d2c01f14a1))) (q (q (w 0x161c4ae45a98b0e 0x16b658a80028b57 0xa2d7c5871bc9 0x24f400145b59836) (w 0x16e62c38be08b6f 0x3b0a2ddc5871455 0x161c75e45bd8b0e 0x74600f81d08b83)) (q (w 0x1dc2134c58704d1 0x3c2400145c58b0e 0x17262c38f388b8f 0x2fd22e5c01f129d) (w 0x3ad400145e5803e 0x17b632980028bd7 0xa23bc4770005 0x169c00140ff81fe))))) (q (q (q (q (w 0x17c62c389828b4f 0xa2fac01f199d 0x7c61d45f7925a 0x16662cc80028bf3) (w 0x266a2fdc5871201 0x161c04a45ff8b0e 0x183e00f8976812b 0x332a24dc01f0935)) (q (w 0x161c0b24611803e 0x18662c38bea82cb 0x31230fc58716c5 0x161c2c540c58b0e) (w 0x20600f80808b17 0x20aa312cc210005 0x2cac0014637803e 0x18ee2c38cc28c73))) (q (q (w 0xa1a4c5870691 0x34c001443f887e 0x18fe4f5800281a7 0x3102322c5871b0d) (w 0x20a40014647803e 0xf561ea80028c93 0xa329c5871bad 0x180400142118422)) (q (w 0x196e67d80028c03 0x36ea32ecbd50005 0xe4c00146618b0e 0x156e2ad80028727) (w 0xa14cc2990005 0xecc00146638e6e 0x9e01380028767 0xf7a2e8c5d10005)))) (q (q (q (w 0x7c0e043df803e 0x7e00f84488383 0xa224c5190005 0x1ab4001415d82ba) (w 0x19a654580028a33 0x2fca223c4470005 0x161c25f466b8b0e 0x16462c88002897f)) (q (w 0x2ca114c2290005 0x32c00140b38b0e 0x3662c380d88197 0x8a001c2070005) (w 0x161c03440238b0e 0x81e40086c480d3 0x2642c3c13d0b85 0x1d8a33ac18102fa))) (q (q (w 0xcf455e467f923a 0x1a063f680c2867b 0x30a343c5b10681 0x186428c468f8bba) (w 0x257c0ab8d070416 0x1a4e15b834c8a33 0x14660ab86850a31 0xe060a8842b0701)) (q (w 0x1404e820d0a45 0x172406145238af6 0x1a7e25c828c8d2b 0x57a351cb911d25) (w 0x624146415f9ae6 0x1ae655b87688d5b 0x1d7235fca770d29 0x124424486df0d5a))))))))) (q (q (q (q (q (q (q (q (w 0x1ab637d84730972 0x372c3ae84730d3d 0x1d5441a86c08d97 0x6240c7818d0dbe) (w 0x186c6e5875d0d96 0x1b4e0c4865e8d97 0x1ab43b386cb0d71 0x1d72356c6fb14ee)) (q (w 0xff414446cb851a 0x1d6c53b8ab68dbb 0x17a421746e98ece 0x1d740c487bd1696) (w 0x11cc24884890dbe 0x2ad4360442f8df6 0x23c35c46f1830a 0x1d6c53b84870902))) (q (q (w 0x19fa35cc42f0ece 0x1c2e3b384731a9a 0x1da451685b10cfd 0x19fe3b384730e16) (w 0x202436f8ed70ec5 0x1d62385c7550ece 0x1d8c5f483fb0662 0x1da4385836906da)) (q (w 0x19fc3aa818f0dd2 0x1d841aa86b90eba 0x146400a842f16a6 0x1d6c37d84730d5a) (w 0xda4244808e8663 0x172413c442f86da 0x1d4c53b84890cff 0x1d6c35f46ad8662)))) (q (q (q (w 0x9e235cc3310c8a 0x1afe198875314ee 0x2d2c19888670cc1 0x1ef435f85d90d72) (w 0x1d7437d84730312 0x124433f46618d5a 0xcc43a986610dbe 0x17fc33d433194ee)) (q (w 0x11cc3b182f50eb2 0x23222ffc4b90662 0x198663e8cdd183e 0x6240c686df0d82) (w 0x17fe37d85ff0cff 0x1bec239867f0519 0x133421645ff8bfe 0x1b02356c36d076e))) (q (q (w 0x29dc06146b998de 0x12bc21b842c8d7f 0x176c3ad86be885b 0x260235fc3310182) (w 0x10dc17680eb0a96 0x379c45d89bd0876 0x131421686bf0c8a 0xbb619885ff0eba)) (q (w 0xc0c1878eb10ea5 0xbb402b87688bff 0x1d6c19880c10bb6 0xf4c5b4433194ee) (w 0xbac64143d386de 0xdb424084431326 0x13f40bf817d07a6 0xbae0a184c7151e))))) (q (q (q (q (w 0x1d547268c7706b1 0x25c125436d832a 0x9b60e4857f04da 0x2322221c4b90641) (w 0x1afe5c88d271c3a 0x624374c4d10df5 0x1c86262875c8e17 0xec2385c6df0e16)) (q (w 0x32241ad83570652 0x63439047239c82 0x1c8638587230d82 0x63c0c586b90eb9) (w 0x1ae439087548d73 0x35ca374c6e90e16 0x1c2e0bd80c700de 0x24443680f11191))) (q (q (w 0x2ee0bf80bb0116 0x2ee05d8c7d10d9 0x4bc31881e90289 0x58c0b48d7306fe) (w 0x31c385806f10da 0x1be05d8723019a 0x1bc045809102bd 0x52407a8c5080df)) (q (w 0x1bc01c804310da 0x1c8c3aa40398dd2 0xe601c86fb0d72 0x2d7c14885010461) (w 0xec41ba853306b6 0x20ec2d6863f0ec2 0x110421b80c11922 0x1d8c3b382ed10fa)))) (q (q (q (w 0x2d455a8f450eb2 0x1d543ae8c6905ca 0x1ba437d81870312 0xec2037c0390dbe) (w 0xcbc5778359134e 0x1d741758b7a8177 0x1ba405d8755032a 0xe603780390dbe)) (q (w 0x180c14e812d0805 0xcbc27d86311a42 0x1b7c4528c8880df 0x64c037875c8177) (w 0xe436086e90176 0x90c318406f95de 0x3361978a8f09f6 0x3343ae81930175))) (q (q (w 0x1b043748aef00de 0x206c658406f8072 0x1b7c27e8b7b092a 0x1d540cb81910eba) (w 0xe436086e900de 0x37f414b876080df 0xd6c59a873900d6 0x3044528c8918a2)) (q (w 0xfe4176848b1b4a 0x149c46f84fd09f6 0x62c36f875d0eaa 0x1bc37d8185031a) (w 0x186c37480390d82 0x1ae5ee80c88073 0x1b7c1e388f50186 0x230c37884fd14ee)))))) (q (q (q (q (q (w 0x1be37d80390eb6 0x1bc05dc67f0eb9 0x26f47ac406f8df6 0x13ec7a284370072) (w 0x1b7c0c4875d0566 0x702066c6fb0cc2 0x9bc02487390192 0x12043b1883b019a)) (q (w 0x3d1463484fb0566 0x198436f81890eba 0x33637d80390eb6 0x63436f89a30eb9) (w 0x1bec06686c1030a 0x2ec37d406f80de 0x1ba066c21f0177 0x390a078c0bb0986))) (q (q (w 0x2ec03780f581f2 0x103c1de40f981e2 0x254416b8a630982 0x1bc1ad88b501f2) (w 0x3e607880cd0176 0x20ec02486830ea5 0xe43b487630ade 0xeac24380c70132)) (q (w 0x307c4fb840f1e92 0x1b7c05d806f14c6 0x9bc39c80f1019a 0x1bc07880f501f2) (w 0x2fc41940498176 0x13fc49a83a70096 0x12e25d849d059a 0x6040bf81551ae5)))) (q (q (q (w 0x12436081850dbe 0x130c74f40c78df6 0x12436081850dbe 0x33637d806f0176) (w 0x17c6fe84290ec1 0x22540b78d7311da 0x226c2ff8cdd0eb2 0xe43b480c114c6)) (q (w 0x1e402587670972 0x2fc49a82c307f2 0x1fbc06380bb158a 0x61436f806f019a) (w 0x12e37d80490d82 0x112c08783d710dd 0x2fc49a82c30096 0x31c06687ef158a))) (q (q (w 0x12436081850dbe 0x12605d86fb00de 0x1b040c3821f0dbd 0x1d540c7875d0316) (w 0x4ba024c6fb0092 0x31ac5b281eb1ae6 0x12e024835718ee 0xcac0ba822306b1)) (q (w 0x12e024804b1912 0x206c3ac806b0355 0x149c3b1849511ea 0x65c3ae84fb09fa) (w 0xe43ad804b0eaa 0x1d72025c6610d82 0x1243aa8197098e 0x1ae02586610d82))))) (q (q (q (q (w 0x198402484c70829 0x27c6b9406f8096 0x10641d38131132a 0x33343f783cf0092) (w 0x12c330804900de 0x2ee26c8e9e80df 0x289c43688db1191 0x101205fc0491c22)) (q (w 0x3a8445f876109e6 0x19943b181390ece 0xb2463581ed03d6 0x1e402a816d18ee) (w 0x4fc1f8886f10d6 0xff425c8039000a 0x2ec3ae80bf0eb2 0x124025806b00de))) (q (q (w 0x35a025c6610d82 0x124025806b9ae6 0x1ae03580488097 0x1b040cb8f670eb9) (w 0x12c0be81290cc2 0x34f2037c049027e 0x49c0378755126a 0x4fc0be81250252)) (q (w 0x12e025804900d6 0x1247b3804905d6 0x9b40e0873880d7 0x20ec3ad88110ec2) (w 0x32463b87670d7e 0xec41b687190632 0x6543aa81930d82 0x12c36f806b0eba)))) (q (q (q (w 0x1be3b180390092 0x1b7c0ca88b50ea9 0x5b205dc06f0096 0xa6c0a189950172) (w 0x1d54360832718ea 0x1d740ca81930176 0x1bc02586df0092 0x12e0a184bc8093)) (q (w 0xc42024c06b0091 0x114061406b84ae 0x1e3426a870c80df 0x2ee26d878c8173) (w 0x1dca05fc18b0021 0x31e3b586fd031e 0xa32066c5f50e01 0xd1406140f19c46))) (q (q (w 0xd40cc877481eb 0x496742877281f3 0x349c70e8b911115 0x4b60898ca68253) (w 0x1e12098c1950c45 0x4c60eb813102c2 0x225a09cc4d1098a 0x37c4729813f8382)) (q (w 0x207c73c41458652 0x185c0a28e37077a 0x177464886fd006a 0xdac1b481890072) (w 0x4e426884c51c82 0x6ac3e1414591a2 0x5261de84090f4a 0xca46f8813f0f85))))))) (q (q (q (q (q (q (w 0x234426681491b7e 0x1dcc2de80350992 0x390401c85dd1922 0x134426281450272) (w 0x307c4bc888c827f 0x10406141459722 0x3dcc37940419b46 0x38dc1398751077a)) (q (w 0x132426680410652 0x3540448c911d1e 0x12e4720813f0dd6 0x134426280390bba) (w 0x61438240418272 0x4e66e186cd0dd6 0x10626884c50082 0x5f40bf805f1991))) (q (q (w 0x4ec09fccdd0c76 0xc0c60e83568293 0x18f424b82e90b56 0x4fc4cf810d007e) (w 0x132446884cd19ba 0x32443b982810b7a 0xe601c80410292 0xb3416185ab1b7d)) (q (w 0x59c4c4413f8592 0xd6c19683291b7e 0x43c0be813f06ae 0x2dba01cc0410072) (w 0x370209fc877031a 0x59c097810902aa 0x27c2ca83368293 0x5f40bf81091b82)))) (q (q (q (w 0x7ac49a84730292 0xcb4194813f0e92 0x10425c835706b6 0x1b0a0a4c5c30072) (w 0x4fa0afc6fd031a 0xb2416682c30b56 0x1042e180390292 0x186c41a4039898a)) (q (w 0x5261948dbe827f 0x1f043c3818f0e0d 0x1b540c5870c82c3 0x2af4714861882c7) (w 0x37ac03c802702ae 0x242c0488ce70e7a 0x17c30c858e82cf 0x59c4458ceb00ba))) (q (q (w 0x5a4393878682d3 0x222c0458deb0eaa 0x1e4673873d02ce 0x5a6024869e82cf) (w 0x51c2e380e30a39 0x29a20b6c1f908b2 0xe442618b2916e2 0x51c03f848910fa)) (q (w 0x5b20b7c1f9089a 0x23220bac07f137a 0x29a45a584ef121a 0x5b40a3828500fe) (w 0x11cc0b786ca8333 0x1240ad84b109de 0x5be25c816d03f2 0x1d74277847302d1))))) (q (q (q (q (w 0x10740cc8391098a 0x16420b4c1f900fe 0x6640b488c90a22 0x7e40b68147050a) (w 0x30ba0b4c17502de 0xe0c1c687590b6a 0x7e40248471114e 0x454277847300fe)) (q (w 0x17ac259806311ae 0x1a6c365416f80fe 0x5bc25c84730092 0x3840aa88c882df) (w 0x19a4282854d014e 0x3860b4816f09de 0x2740518ee11119 0x5be2b6877682d3))) (q (q (w 0x1eba0bac5b3080d 0x30bc3ac406980d2 0x3d743b941998092 0x54c24241e98eba) (w 0x7b6787888a83d7 0x4444681971115 0xf601e812e8447 0x1b32121cd5b0f49)) (q (w 0xda4010428d88ca 0x52c0268d3b00ee 0x2032010cb9d0496 0x7ac5f1404d9922) (w 0x15fc105847519ca 0x2cea026c04d03d6 0x285c78a41eb8afe 0xc0450986188537)))) (q (q (q (w 0x197a14ec20b02ae 0x377400a42b388f6 0x1b8214ec29d05cb 0xba601a877b02ea) (w 0x1dca176ccdd0df1 0x24ac25c80390b96 0x1d407281210966 0x385c0be86f90d86)) (q (w 0xba43be86ad0126 0x1cec38f801905da 0x49436e4093806a 0xd4361873b0ee6) (w 0xd404987528623 0x1c7c2bf883716ee 0x353c1884093853a 0x2840104311806a))) (q (q (w 0x9b45ce808d0492 0x862bf826f012e 0x2a3c26281750ef9 0x6439d83d91d2a) (w 0xd43a9877b0dc2 0x20dc00c80210622 0xdb60a88d0c8623 0x24c188837f99aa)) (q (w 0xd438f857f16ee 0x38543864093853a 0x24dc527878e853b 0xe0e181827e8623) (w 0xe4615c84790b09 0x68c0d383010401 0x94054809f1952 0x24dc3b543a781ca)))))) (q (q (q (q (q (w 0x7f40ae43118622 0x41e0838d1c82bb 0x5fa1d5c5e308a9 0x115406043a7874e) (w 0x106c07e837108c6 0xe9c0bb8a5e8763 0x3041d588c882ef 0x5dc1b88463005a)) (q (w 0x106c07e83a702aa 0x194c061417781ca 0x8cc1238234874f 0x98c0c142478b2e) (w 0xd5c13581488757 0x27b20a4cd6106b6 0xa8a1dec36306ca 0xef2151cb0702ee))) (q (q (w 0x185c4f243bd8c26 0x1db41e3c36306ca 0xd941af8516879f 0x101e3cc85e1080b) (w 0x1e64204cafd0f3d 0xd941af834b03fa 0x10664b286b0882b 0x106e2f082d50f31)) (q (w 0x1e6c07ac56f01e9 0xae41c18eb0883b 0x1e6c12d83450f3e 0x10a620287988707) (w 0x1dfc2ee83831726 0x11061cd83838e7e 0x1e6c1b2835f15f9 0x14c414782de889b)))) (q (q (q (w 0x6ec0de85f70ce6 0x1a2420c871d0f2e 0x40fb82150336 0x11343cc82b905b2) (w 0x1b92000c3030e7e 0x9ec09b82a9023a 0x11cc2d682210762 0xd2c16f82b50b62)) (q (w 0x7c429881f304ae 0x8cc0dd804f0bee 0x96c2b783450002 0x95c1a582b90f36) (w 0x1cfc3cf844d0f32 0x1e6c12d834504fe 0x9f439f879f0572 0x1904220879f0572))) (q (q (w 0x1e6c3bf825b068a 0x1cfa000c3830e7e 0x13a07ac79b01ea 0x68c353838d0396) (w 0xdbc178820f040a 0x116c1e284250cb6 0x175c2f1879f0f26 0x4203825701ea)) (q (w 0xf8a000c73f0706 0xd7c08ec157086a 0x1e443cd856f06c2 0x1cfc20287990afa) (w 0x15dc3cc419b8002 0x6000819b0bc2 0xd7c2bc811d0f21 0x4763cd856f06c2))))) (q (q (q (q (w 0x1b1c05a8dcb09f9 0xf6c041879507f2 0xd841af83e30fd6 0x1a320cdc79b0ade) (w 0x1fc21c8b4d1646 0x107430981f90776 0x6f608e8c910f42 0x6f42eb8a210f3d)) (q (w 0x105432c41bd823a 0x15c08e81cb8f36 0xd140de87930bc6 0x32443d0879b0ade) (w 0x1152000c0010e7e 0x178c1b1835f142a 0xef428240578f26 0x28843cf819b0f42))) (q (q (w 0x177420d419b823a 0x43c880570336 0x1c0a000c73f023a 0x1fac1ed879507f2) (w 0x175c3cf836106be 0x15e39f879b0ade 0x1cfc0b682570851 0x15c1e3800100ae)) (q (w 0xf3a02bc0010eda 0x178c07a411d8002 0x1e5207ac0570f26 0x113c239847917fe) (w 0x1e4c2f1836306be 0x11430a879f0f42 0x43b6805701ea 0x3d612b820080af)))) (q (q (q (w 0x1e4439f84050f32 0x476000811d00ae 0x14fa0cdc0df13dd 0x1e4c15184830766) (w 0x41c2ee85e30a6a 0x1e44000811d0b9e 0xed4228400180ae 0x15e03f83bb13de)) (q (w 0x72a08ec0450811 0x20dec0010b02 0x6f41aa83cf1dd2 0x4411837c837b) (w 0x1e642b5840c8397 0xd7c3b6811d0f36 0x4763cd879906ca 0x47608e85190001))) (q (q (w 0xf6c1ff81cb0d8d 0x1e642b5836106be 0x4740de87910f36 0x474115804c823b) (w 0x1db430987a10002 0x336c186404d8c2e 0x16242948d031702 0xd2c2bf806b0416)) (q (w 0x13416a406b84ae 0x136000811d0afe 0x6f601a85a30ed9 0x30b41e6815b0d19) (w 0xe5c000811d0416 0xf3c026836306ca 0xdf407e83988397 0x2a408e814d0002)))))))) (q (q (q (q (q (q (w 0x72e0e5814d8002 0x15b402681bd0185 0x1363cd81cb0f22 0x95c0b68b1906f9) (w 0x408e804d00d6 0x26c40f5868c80d7 0x95c1a58001029a 0x1aa026c11d009a)) (q (w 0x1e442b683e300f2 0x1e6c1b0835f009a 0x1e644338792809b 0x402685e10bc6) (w 0x13618483528003 0x214a000c0010ead 0x15e45c383bb07ce 0x4760ab85ae80d7))) (q (q (w 0x5362aa85090cb1 0x38c3358a571e35 0x195c1808c490c32 0x55c1db85af029a) (w 0x5362d78ae70b5e 0x5344c2811d0c31 0x4540bc414d8b5e 0x6f650c85ae82f3)) (q (w 0x6f408a81131111 0x184c2d7814d041e 0x6f65c48ec6829b 0x72e1dd846107ed) (w 0x18620f5c4a714ad 0x85c08981570346 0x185c089888e842b 0x38c2a783008467)))) (q (q (q (w 0x8ca147c159130a 0x85c08a8217042a 0x10407885bc842b 0x43c53284b90be2) (w 0x53430b8045042e 0x2fdc29640f1842a 0x3c4107815b1482 0x3c60a682150782)) (q (w 0x8564828bd31b69 0x96c3b18f0d0471 0x17a410a822706ce 0x29a10ac6430bde) (w 0x2e4478142178776 0x6cc5e042339a4e 0x1be3f6806e8473 0x1d8c36881970ccd))) (q (q (w 0x13b2151c7d90f12 0x2ad443e42d584ae 0x34c526887c85bf 0x11c2178c1f900fe) (w 0xc260fc838d00fe 0x19ba1a2c5770a09 0xd4e0008087010a 0x1fd41a3883d0d41)) (q (w 0x8ac00f43478456 0xd7e28c8ddc803f 0x131445e826909f5 0xd861358b0c84d3) (w 0x35841ab835b0652 0xd7c4308ddd06c7 0xd3c2bd8a2086cb 0x2bdc29e42a18542))))) (q (q (q (q (w 0x17a4305848d0c12 0x33ba1a7c86710c2 0x1d0a1b3c86919ba 0x1ddc326877b0b66) (w 0xd43ba86e10ea6 0xdf4150834e86fb 0xd41b2877d10ce 0xd5c6ee835f06ce)) (q (w 0x16cc0ee42a190c2 0x194479f8d9683bb 0xca4158434f8e76 0x25d46d286e086bf) (w 0x1d4c326835f0ef6 0x9bc36183ff069e 0x1cec06080f906ea 0x36cc0db809306aa))) (q (q (w 0x324438980350eee 0x6de19483590542 0x1b841a7ce99100d 0x2c3407c826b18d6) (w 0x36cc06085ab0126 0xa8464887530e26 0x2c32049c1b7006a 0x1c4c2bd82390ea2)) (q (w 0x34141b0435f9922 0x24c5bb835506be 0x3244389857b036e 0x1c4c13383608127) (w 0x1c4c4728362836f 0x159c79f855286bf 0xd543ba85b906ea 0x1b0c1ff857b1726)))) (q (q (q (w 0x19441ad826704de 0x24c3bb87130e76 0xd8601a82a10182 0x30404982e90ef9) (w 0xba601a87530542 0x1df41b081750ef5 0xa8406086e10126 0x2c32049c0350ea6)) (q (w 0xb1416581b70472 0x24c2bd82e916ee 0xdfc17640938e26 0x168c01a87130126) (w 0x24c0b587128127 0x1cd406041758b46 0x1b0c0bf897900f2 0x1cec1b68e1903a6))) (q (q (w 0x15ec0ba85230eea 0x6de01a85a30e26 0x4540608e990685 0x1dd466a818101fa) (w 0x24c2bd839b02ea 0x1c4c0db80a3006a 0xd3c06041758b46 0x1b843a9836310c2)) (q (w 0x5ac07c803506be 0x5d42d187130126 0xb141658b0c806b 0x5d44668363006a) (w 0x114a01ac5a30e26 0x152c1fa409381fa 0xd419e875a81f3 0x1eda0bac0c3006b)))))) (q (q (q (q (q (w 0x177c28941b78c1a 0x2041fe828c8543 0x1d2c0e8428d8c22 0xaa2162c7c30896) (w 0xa3c32c42a9806a 0x261478d8a9b03d6 0x3abc48686a502b2 0xbfc315852c83d7)) (q (w 0x83c0ad8a410782 0x3abc0f5842b0d4a 0x83e03f890c83d7 0x85a147c5790e49) (w 0x7ac10786a502b2 0x85c089810a842f 0xb0412b820f0d4a 0x13a085c1eb00fe))) (q (q (w 0x7ae184802b071a 0xa62107c26f0f11 0x3b1c06142178696 0x17743b14299806a) (w 0xc1c12b86248583 0x2c00382c104c2 0x1ee2165cad502a2 0x1d8c2f184210bda)) (q (w 0xb0616082cb0eee 0xb2e0a881130a39 0x7f411282910c15 0x1c243ed830f0d0e) (w 0x29a4263892b1176 0xc1c0a884b30972 0x2aa148c0450eee 0xe6c725823f07d6)))) (q (q (q (w 0xc2c3c4899506b2 0x1f6c27083410606 0x16c422282950432 0x12dc534800b000e) (w 0xc1c0a884b30972 0x8645d382248433 0x544183800b000e 0xa440fe80450eee)) (q (w 0x302414b87ce8433 0xc1c0a88a250f56 0x1ee466e86ef08fa 0x5440be80fd0fb2) (w 0x189210cc2190596 0x8640038261157e 0x2c0a88307096e 0xa4601a85a88433))) (q (q (w 0xb2e5ef854b1b69 0x7d4676828b0ddd 0x35a40ea859f049e 0x545c9853b0ec6) (w 0x1d8a0eac0350f72 0x7543ec81f58956 0x8141818c23008e 0x1c18082fb1b3e)) (q (w 0x172c3688789191e 0x12e4757892b0f86 0x28943d58c2d13fa 0x11e01a821902a2) (w 0xc040fb854b0429 0x42c07885e919fe 0x12dc16584c9008e 0x864757800713fa))))) (q (q (w 0x5445718c2d002a 0xd40fa4015806a 0x1f6404a82c4808f 0x13a418184a7008e) (w 0x12d42a5862c808f 0x1ee410c8047012b 0x2a6c213836f0856 0x131404a404782a2)) (q (w 0x25402387c2812b 0xbec6cf82051846 0x32443c48ae30602 0x8647578151002a) (w 0x2547948788802b 0x5418089050256 0x8647578ae302a2 0x2b)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,1121515066619011186),(4,98967590600839),(6,8781460923237484789902),(7,98967590600851),(8,657604719695413264),(9,56826155056903920744022155),(10,1098981123281608816),(11,13892796561),(12,14362820694),(15,1035894992423862319),(16,8523265052999565901969),(17,616556406365087991601199177743),(19,105562713768000),(24,113259899117592),(25,123709487775768),(26,63),(27,113812339810368),(28,9335047882586253582369),(29,139103322112157),(30,6789163011584847675527),(32,1139532211961094177),(34,16711630971),(36,442401),(37,1843357),(38,292766414593589277),(39,127006881923186),(40,69520835334979470712504367),(41,1008889883777048600),(43,139102651015282),(44,69520835551139058686623766),(51,63229301415995),(52,5111781300643740155173144609013816),(53,138553633398919),(54,16577323062),(55,9187514489883832795198),(56,544997684231733304),(57,10268778631),(61,549505682375163959),(62,623984044792762612013450477615),(63,14430134386),(64,76169927396920719559032864),(68,14362001441),(70,96768768483467),(71,9335169517713907843187),(73,680108420825276486),(77,123708951093393),(80,94018781536390),(83,118211057238130),(86,7933009781635583000722),(87,4612231017210392829981),(89,7637861869859160514675),(90,139103322177681),(91,1135009370343432208),(92,9335169499568207233057),(93,9150593972439249518625),(94,136905574072434),(95,44131105699797613446176797),(96,1753174),(97,67078129041470),(98,1139534415346737267),(99,8265006138415385100321),(100,138550948356150),(101,1013431426623348850),(102,62265435445620908900155424),(104,118207835881496),(105,1108006469109473394),(106,1008924524231794712),(107,1286294),(108,616562149795901969203138265203),(110,116560246309013),(111,13893181582),(112,14429339702),(116,963856642121801867),(118,9298194954321929101383),(119,139104932872306),(121,869294244422115472),(122,1040445325859733618),(123,549504033309073455),(124,76473708666594335116320883),(127,9335174024059965218930),(129,35666521691356002297102355),(131,126456320417847),(142,138548867981427),(143,5571448188348534546502),(144,1139516819134169228),(145,302092128416821739677337133103),(146,8264979098125117898785),(148,968379483538202688),(150,1008924524165546080),(152,1008911880117485601),(154,1135012671696887872),(156,1008892088639684641),(159,1139516821147426961),(162,123159731904608),(163,124259243802738),(164,9335061413728785653856),(165,71937543406702542388838534),(166,138552894513267),(167,127007485976711),(174,1139547609688113266),(175,6862891436133170233377),(176,8486511185786510819361),(177,9150287701274698194977),(178,114912723812467),(179,864793942591397952),(180,8265006132367400755233),(181,15503581298),(182,124259243868274),(183,102262031114298),(185,842270997188427822),(186,8188248174),(187,14161666199),(188,118207835938951),(204,123159127457846),(205,1139526168338841742),(206,67706930132738514058747927),(208,614092617205145550898492162182),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,113256207884342),(213,549504033309188158),(214,92918531571846),(215,95117554827398),(216,99515601338502),(219,8486511197880870289497),(220,9335156013513370288242),(222,56219589029072084207525920),(223,139104597319885),(224,549504033309048879),(226,23757471843),(229,9335165021261307437198),(231,74357719596934552016502918),(232,909811793634459680),(233,8781686113114659119249),(235,1008911879848075288),(236,616556406365087977856096124961),(237,45944568216195854193926161),(238,309521584181337979942137683993),(239,932351237483012235),(240,549502383840256055),(243,8486466149787955478592),(244,67706708605181393281417241),(245,127008022519922),(246,58034195383254618657792033),(248,74962477686174994006483110),(249,16644907145),(252,16577650802),(254,16712130674),(255,69521499697023389839130711),(256,124258706997422),(259,1116998270368292880),(260,614087780985002402475147771951),(263,797233351043711040),(264,6862796847897752903769),(265,102816485367922),(267,127003996086386),(268,9865937008),(270,139104664068210),(271,15100747921),(272,1108019663919792242),(273,67706930105748257946779681),(274,1108019662846050418),(275,1112507318345924655),(276,118207097659506),(278,113812071473302),(279,34760712756848120325087279),(280,1099002567986659442),(281,1117010915625148536),(284,1071983166963966125),(285,83570400616471),(288,62265066808017147323080719),(289,8265105228602035347534),(290,65289927305010855409819782),(291,69520835334951980304293930),(296,528136512374640449199211136474513553014818),(297,995357646566055968),(298,7896134300738774040720),(299,15504007282),(300,927820695592099855),(303,1117027411990839411),(304,842271545871089778),(305,116009685147786),(308,139103322169459),(310,127005338443921),(312,124808731189362),(314,105565264421038),(315,134705409843314),(316,64878904459323),(318,292768064398032928),(319,292768064666533936),(321,98968060182643),(322,102816350888050),(323,102266662445202),(324,53332220182560),(326,343041848581133682446881382027504432832544),(327,139102114128042),(328,1135043453257646190),(330,139104933027954),(331,1892466),(332,837734409595388014),(333,113811198656646),(334,614065412204740100496329990170),(336,4058752127208774098982),(337,9150449830860746924080),(338,1139547060267327603),(339,702645114417717281),(340,531455546046693398),(344,136902151209131),(345,4612122915422146371609),(346,545000433077911608),(349,851243555451494426),(351,37178933583177474428526617),(352,9865977968),(355,1135009371148738588),(359,123709487816849),(362,76171477328794711951294578),(365,6862891440529069260833),(367,1013430877001801873),(368,14295916658),(369,16711950481),(370,1425454),(371,8596727727235715833911),(373,123709622034584),(375,12550643862),(376,123709823836274),(377,8781717648759559110798),(378,508960090113040416),(379,7121285483449277431961),(386,1121494170394583091),(387,14161174642),(390,74962477686174994006343846),(392,1135012671697158205),(397,118211661160562),(398,134704335839346),(400,53332488618016),(401,1139535512979595432),(402,36574175502955779451183151),(408,119307481538614),(409,1135009370880303128),(411,53332488683600),(413,623996740801408964639542927392),(415,304564381902401096526481186848),(418,15503908978),(419,1117019159612891183),(420,112712425103475),(421,16577781874),(422,292768064666533920),(424,136905641074802),(425,14351922699557398528015),(426,15436898419),(430,14429839495),(438,102264984354874),(441,11745337483),(443,76169411027718040785748122),(448,127008022642835),(451,1108009767442530418),(452,74357719524866509396623495),(456,20273181399470013918718412642582978592),(457,9187577553474769453170),(458,69520835334965726346870798),(461,16712056946),(462,842271548085682290),(463,36574175471421786570547247),(464,626472622392973066244095180980),(465,972877035583225992),(467,6862895925440354828350),(468,549499633517707319),(469,950351340932022410),(470,36574175471427284665638967),(476,1013425378637856907),(479,113812742463627),(481,8781713152855103619244),(482,1121523315238314098),(485,13892796563),(489,66498742439654141279289496),(490,9335174032858675486834),(491,68010047157495888950247560),(494,1139540463198052466),(495,74961887327304886346448928),(496,495439944778039310),(498,136352327991353),(500,74356870938581184680190095),(503,9298276032865023705202),(504,10537255051),(512,1139534964968824946),(513,9335169500119573962904),(523,9298167905237917990945),(534,990911229396074611),(535,9335065930524633178227),(536,9298280544710786883699),(537,3800470679781707800623),(540,111063224967282),(541,9335169523761758806131),(543,76473745677178270326816882),(545,121502545084448),(547,9076766475293241294962),(548,616568497025389828030118559858),(553,531473140380385302),(554,531472590289027094),(555,120956816351346),(558,1695883),(563,1112498519569260690),(570,1071983716652630151),(571,136903359094898),(575,7121285479051029528691),(585,292766414593564689),(587,136903761952921),(589,46547997923662166885662742),(592,1117015867454570701),(593,74959156763271189135605788),(597,4464404833902378016800),(607,8301962680807891886195),(613,1695891),(615,134705007009907),(617,139102986379445),(625,1139547610090455154),(626,4501537040870077489214),(627,292766964886405167),(629,1139516821147631786),(630,76171477328791963172225138),(632,1139547610761625714),(633,9298280536463375671411),(634,4612194960923368480800),(641,11745411211),(642,15973671026),(643,15503843442),(645,1121511768487010418),(646,562985691509096496),(647,9076816013242089488498),(650,1139547610761724018),(652,14429937839),(654,118207835979890),(655,71939609572669027589111950),(656,136902151200949),(657,15436472459),(658,609138438975003871660595617998),(661,10335953035),(662,129755929460851),(666,16643973175),(667,1139547609687883890),(668,1117005970171084857),(674,3800385095994014294027),(685,869297544567668850),(686,13892821137),(687,1108003719524958361),(690,1135031362455199883),(705,1139547609419415666),(707,8265006121372351594529),(709,1134990677236408344),(710,927847082864812096),(711,127007150391410),(713,1008919573678522415),(714,123159127916625),(715,126457662529583),(716,1112523810685534322),(717,292764765259038737),(718,9150512885652569948192),(720,1062973770430914733),(722,544992736429408312),(723,1139547610090717298),(725,1139547058120007795),(727,138550948356211),(730,8486515702033878155378),(731,123709488177266),(732,1071980970491093107),(733,963873134192189555),(734,1008908579367706720),(735,4612194960922563051549),(736,6862999537922155176051),(737,1008911880117420065),(738,74961665921324613804908633),(740,16643973235),(742,1135043461982658740),(744,614092616577861656461911933042),(748,15436013683),(754,9150269643441586962464),(757,120960709116018),(758,118761685409906),(762,292766415130460189),(763,127558852329586),(764,436896997979717657),(765,102814673100915),(766,139103322079385),(768,118208037216370),(770,7748326125779135619086),(771,1135020368278282318),(775,544988887400505376),(780,842266599142604915),(782,7379494858986439647366),(783,1139545411000434803),(784,13892763783),(786,8338874180054748971122),(787,139104932864207),(788,15436791927),(795,9297861610429370196000),(796,9187586558474799693938),(797,963881381267652723),(798,65289816381322892860866696),(799,1139531664957284466),(802,102262836715574),(803,4169256928723025002513),(804,9039976582586132152434),(805,1108004270018519175),(807,1035907082286850064),(809,102265118482547),(810,8265069192107898028065),(814,134152969150578),(817,127008157302898),(819,544971292731113504),(820,118761685434482),(822,7084198286085813821478),(824,71939572733228475556675718),(826,8265073695707928616993),(827,15089733908562725388294),(828,1071952930192629902),(829,14564319436),(830,4243043903368260198426),(832,1035941172181123134),(833,563014832191553595),(834,11745312907),(837,123709488234700),(839,549502383840280631),(840,7969822201690302128264),(841,2398355985748178763801),(842,1116959785515597886),(843,7932780074412939157537),(844,123709018407069),(845,123709890961623),(846,1035908187906162790),(849,8265109705263225643104),(850,80273610948720),(851,98967590625448),(853,702641815480746012),(854,139102583890035),(855,1116972981198831736),(856,544971292731129894),(857,508960089509019662),(858,4464621029226963206169),(859,896269657999597593),(862,12617998490),(873,563003285641076761),(877,684627416971264024),(891,1035951066040360999),(892,837765748294303802),(897,136904298914000),(904,8781668103664690380938),(906,292768064666468384),(907,8523413693780991524998),(908,1116998823077904536),(909,123709286916303),(915,463901001410535438),(918,963853893275631759),(920,118207634554904),(932,828755250638954631),(936,136902151110825),(943,123152752181295),(961,64684615444095851909611552),(977,106115490021547),(986,4464621008333423632416),(1010,1008901983707070513),(1011,12550815883),(1014,15436726383),(1016,1071970524325290126),(1018,15436464239),(1020,13825335343),(1021,9150621011627119288416),(1022,9150621011629736509529),(1026,1286279),(1028,119311441690777),(1032,549505682576826430),(1033,544988887064903712),(1036,869297542957056153),(1037,119311240405195),(1038,4612231007314452414493),(1039,116562259992721),(1040,86321931640974),(1046,864776897878794299),(1049,10268819591),(1054,16644882551),(1055,7600923328665922953231),(1057,9113727496545490886798),(1058,508942495175229478),(1060,544997684231585830),(1063,959382729375531144),(1064,113809789468807),(1065,13960339591),(1068,123709823803595),(1069,15101296794),(1073,118209513709706),(1075,15503909039),(1076,14429659278),(1077,14429667481),(1080,139103322185943),(1081,13892968602),(1083,810742502202146832),(1084,127007485706375),(1085,11745280145),(1086,123709622509772),(1089,837755852756664378),(1090,8264992611671437213754),(1091,5756032738067560767504),(1092,1134987379708313724),(1093,864771402066083904),(1094,1008886590141939808),(1095,837749804301860922),(1096,9298010295745849467036),(1097,9298028310144627409052),(1100,1040449725382910154),(1101,123709890896079),(1103,139103322103961),(1104,15168299178),(1105,113813011087535),(1106,139102986444973),(1108,13892771987),(1110,8264798949191549976654),(1111,60148413452881787332517935),(1112,9076811512942943191185),(1114,12953493680),(1115,9150454358653791305872),(1117,136904298930380),(1118,16980386000),(1120,40878588655868441953462502933638881302),(1123,117660630048832),(1124,80273610948662),(1126,139101174358189),(1127,1116998273186873401),(1128,16980353224),(1129,1117015867252219958),(1134,13893066891),(1136,1116977929001156728),(1137,67706967152371985896177710),(1140,842257252689756246),(1142,563016481593065532),(1148,10336018579),(1151,4464621029226292305958),(1155,12550586510),(1163,96218408665227),(1167,2015343),(1170,684625766025912344),(1172,106115355795602),(1173,139103322128538),(1176,9335174021314072199373),(1179,1135009371148263485),(1180,8486340029205837258813),(1183,927847088032440384),(1184,702641815950508060),(1185,105565264421008),(1186,927821796849270862),(1188,1121531562246471833),(1193,517946946456313882),(1194,12617998514),(1196,136352328261805),(1197,11476877451),(1199,14429937811),(1203,1720459),(1204,1135037963149484234),(1205,9298010295746184970396),(1207,3837386685927263756335),(1208,1135033562417815654),(1210,4464643538427195088921),(1212,1761427),(1213,508960090112655377),(1214,6309281904905026920462),(1216,12550815914),(1219,1117028512710705267),(1220,6789199049178161004692),(1222,138550948356208),(1226,1286286),(1228,1135037963149082794),(1231,123155705282656),(1232,4464503913093844484121),(1234,11208343687),(1236,9298167931629888307354),(1238,6862481561285327970336),(1239,1116976274834137143),(1243,460557219744052684357022113809),(1244,76473561092630749182853276),(1245,4169256924873861890073),(1246,14765670587),(1255,14161232019),(1256,106115221545105),(1259,1139534964297400475),(1262,1035941176878686272),(1263,9335124482267993948349),(1264,7600747692134249873486),(1267,1400971),(1268,16712130787),(1271,139102315430088),(1280,1071962825931726990),(1282,810742502202212376),(1288,71939646596776409152430217),(1291,13892968595),(1295,15101264079),(1296,16712057047),(1297,10066968622),(1298,14094557338),(1299,13892788359),(1300,68009751991583457846370444),(1304,968379483135492160),(1305,136355885326525),(1306,79169199677487),(1307,4353868498943659786262),(1309,36574359943371621388525623),(1310,91819556847751),(1311,113810661916807),(1313,9076770979996004589718),(1314,116012101058702),(1318,15101214925),(1322,1108003719927357575),(1323,9076793497994342793366),(1325,14429610126),(1327,13893157006),(1329,15101305032),(1330,1802379),(1332,14094540954),(1338,968389381491712064),(1340,1135043461982617789),(1344,1117016417008984216),(1348,123709286916241),(1351,15101296841),(1352,1035941169227751463),(1354,806229005225246854),(1355,139104060383445),(1356,8486430077008122298382),(1357,16980222106),(1363,4538335941879778246681),(1366,1108003719927636118),(1367,968389926616694843),(1368,15101173914),(1371,563016481593212990),(1373,4464404833902378024992),(1376,124808664146098),(1377,84672664182919),(1379,123709622419609),(1380,16510673103),(1382,8781519472781755277454),(1383,8486434615247936536710),(1387,139104194674893),(1388,1139541562776740045),(1389,13892763793),(1393,1466515),(1395,12617998506),(1398,5682286305719610327152),(1399,139101174431901),(1401,4464621025927757422624),(1405,2015439),(1407,869293696008708231),(1410,16711999663),(1416,869297543829495962),(1417,13624361099),(1419,1228939),(1424,1035945575932084363),(1432,2015463),(1434,106114617516185),(1442,1121520017039106255),(1443,106115422855322),(1445,136903762043084),(1446,115462278439051),(1449,1892567),(1454,106115422896285),(1462,1433739),(1465,15101198541),(1469,139103322177693),(1470,12952510513),(1473,508942496047685664),(1476,508942495779250208),(1480,14429593735),(1481,2040039),(1485,8781690624412680052871),(1486,1040428282691068039),(1487,8781690624962771632329),(1497,127008090284167),(1505,1108004270018576455),(1506,13624287371),(1516,9076870067985174831270),(1517,837768498281513018),(1518,14765605051),(1526,4464621029226963197977),(1528,74357719601440902301991080),(1534,11208450182),(1535,16980386008),(1537,138553633398931),(1540,463919145969901590),(1543,7489887057315329925199),(1550,869296444452053127),(1551,1187979),(1554,8265069192108703334433),(1556,557138306461838821665126088838),(1557,113812876869786),(1558,102816284008602),(1560,8375353294700285845542),(1561,136902151102633),(1564,8781519470032237764750),(1567,680124364347875382),(1571,14094516411),(1572,102816485294234),(1574,16980385979),(1575,7449731126),(1576,98967590600758),(1580,851247403742150698),(1583,10268860558),(1584,15435948086),(1585,14765605011),(1586,8781546491630270398599),(1587,15101296827),(1588,123709823770769),(1589,106114684625049),(1590,106114214731921),(1591,139103321661585),(1592,106115020071065),(1593,106114483200145),(1596,864793391291850816),(1597,8597119583838369095820),(1598,10268844167),(1603,103366643605651),(1608,16980123835),(1613,14161174670),(1617,9298023808193931870364),(1620,98416425255046),(1621,35666890743346460969328665),(1623,9076870067985174356103),(1624,16980197533),(1625,9187514482735061278822),(1632,8781438389294415822982),(1635,11745280135),(1640,127007553347719),(1641,1135030263882932320),(1642,11745304711),(1645,98967590600871),(1646,1253523),(1647,6826088037025628405894),(1648,8781460923787441963176),(1659,8265006138415116664865),(1664,8264573726323993075744),(1668,1008891537675518010),(1669,96217066496016),(1671,9150593980134220038176),(1677,1117015863091470423),(1679,1008911879848984609),(1683,14429692051),(1684,1117015867252736089),(1686,4353868498392762753046),(1687,118210855911559),(1691,12617998475),(1696,1139547610761617589),(1700,105563519238208),(1701,13960339598),(1705,941364485729673359),(1707,2015407),(1708,117112015798416),(1709,7896134288640320413774),(1713,126456723005504),(1716,1035941171509780551),(1717,35667112144808293027143702),(1720,14094123101),(1722,508960090381475872),(1725,544988887132012576),(1730,1139535513248047272),(1734,106115422830749),(1736,4612194978516896579613),(1737,7121285483450149871763),(1738,9076834030390989144217),(1742,1040437629345456297),(1746,139101174407321),(1749,927840490828922958),(1756,99517682008208),(1758,517946396499173398),(1759,1008905284121591904),(1760,47153494062834282639663137),(1761,702645114417979425),(1763,517946396499173414),(1764,927820693310414895),(1765,1139534415615697111),(1766,1035926881885814886),(1767,1117019159478525991),(1773,299617156619161784526542594073),(1777,7932942210597533524001),(1779,123709421101171),(1781,105562780344367),(1784,106115489980561),(1785,47153715432770366409023521),(1788,9150688561780017922200),(1790,463918595744325646),(1791,106115422855313),(1794,12617998493),(1798,113812004118673),(1800,10537345171),(1802,4612203964823819755546),(1803,11745312913),(1804,1135037957780095110),(1805,14765645971),(1808,12953542813),(1809,9150422813660022513722),(1810,118210050629785),(1819,54408008319310178454085665),(1821,1286159),(1824,139101174341777),(1827,9298122867041077305433),(1828,8781686130709462900941),(1830,136902151053457),(1831,7600761203479598972961),(1833,702645112270495777),(1834,74961887327300491655364664),(1836,136902151151773),(1840,36876702119275416791932990),(1842,1067450430144184464),(1845,8781668103662005731462),(1846,9297969755651815989363),(1849,13892821131),(1854,4464580493531110973495),(1855,2914864813214439653390),(1859,3800421136337515962385),(1860,76170813065839330475040839),(1861,837748703783444496),(1863,837753101829955608),(1866,74961702814823761507975312),(1871,123709018439833),(1873,4169428079254035619857),(1874,569514684613822455750634979375),(1879,138546720432240),(1880,1540283),(1883,126456320352314),(1884,126458870489184),(1885,74961665921321318558793817),(1887,1035930177131929702),(1891,102262836715632),(1893,1117015867252408409),(1894,1116994970424639603),(1897,136354877866095),(1898,4169428084752130891790),(1900,475414919653802221417068355616),(1903,8265069192108434898991),(1906,1035908187906162799),(1911,16980074653),(1912,7084391982655930638369),(1913,102814740168816),(1916,16510640331),(1917,932356186829086862),(1918,927843786075037774),(1919,139102315061402),(1920,623996737628375285744263356448),(1922,8486466157489234174016),(1926,126451353772071),(1928,13892796558),(1930,932341339932147846),(1932,44131105699797613446176793),(1940,1008892085954682913),(1941,67704310442866373541879840),(1944,16979828875),(1945,118209245290641),(1946,14832787606),(1947,864774697177841687),(1953,684626315714240545),(1954,123709823811729),(1958,9150517389805241843832),(1960,75264413790486196592697516),(1964,76171477090079192420417688),(1971,15101264029),(1972,139101912760467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570995 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e01a857502e5 0x2560a88ae305f5 0x132c3d580470185 0x3c601a82c102a2) (w 0x12ca085c0350d25 0x8640788015099e 0x2a62078c151012a 0x2f745c98079075e)) (q (w 0x10ac3dc84cb1936 0x109c00a825f099e 0x864757831f01e2 0x54402380c3012a) (w 0xd426587ab0582 0xb0414c401595c6 0x1a02023c219002a 0xd41d44095806a))) (q (q (w 0x8ec1c087b88187 0x132c02387ed01fa 0x3c415e8dbc81e3 0x543bb82190dde) (w 0x1fb45c987d90ec6 0x54447c84cb008e 0x11e2fc86ee802b 0x12aa078c0351bb5)) (q (w 0x135c27e412b806a 0xd411b41738d16 0x7d601a823483ab 0x1c5210ac03504f9) (w 0xd413f4219806a 0x8de01a82aa846b 0xab212fc0350699 0xd455d427d806a)))) (q (q (q (w 0xa2e01a8ab684ff 0x19da14cc03509c9 0xd44d040018002 0xab601a8e7e8557) (w 0x3982160c0351021 0xd42f242c5806a 0xba601a88c08597 0x1ea176c0350c8d)) (q (w 0xd4081407b806a 0x94601a82508207 0x128a0e0c0350381 0xd40d54309806a) (w 0x82601a82088357 0x91a18fc0350d29 0xd41c84247806a 0xd0601a83a6867b))) (q (q (w 0x1ba1a1c0350d1d 0xd400f406f806a 0x1fc5898b4c803f 0xd600a8ef30d4a) (w 0x14721a6c11502f9 0xd601a8157022a 0x18e21a7c1f9088d 0x178c081435f83fa)) (q (w 0xd860fe83d48207 0x25d21b1c57b0cf1 0x7f421f43658baa 0xdf62f488b086cf) (w 0x3c211cc57b0471 0x15ac19240f18ba6 0xdfe2f483a0864b 0xcf21c1c5df1ad5))))) (q (q (q (q (w 0x2c009433d8baa 0x117470d8e6a8027 0xe36631845d034e 0x97a1c8c04502e9) (w 0x391c1c143978606 0x1efc37a81010f7e 0x4240aa88888707 0xb9466a818102fe)) (q (w 0x37f403c83fd1d0e 0x1da41c187bf07fa 0xe662cb81748707 0xe8636781930dd9) (w 0x1b9a0edc1db0021 0xe321d3c7af057a 0x1b221d4c8530776 0x3c521d8c0970152))) (q (q (w 0x1b2450b8e73134a 0x15b436843b38762 0x4646e183b3076b 0x2840bf43b38326) (w 0xf6445a89dd173a 0x28604b85690492 0x33821dec1c90f9d 0x92405083bd0406)) (q (w 0xecc04b81950ad2 0x5fa050c56d0ae2 0x28437f87070042 0x4642b8856d041e) (w 0xecc04b81950312 0x2b6c0158f148143 0x393c50b81df0057 0x6540c481190dfe)))) (q (q (q (w 0x285c739802a83bf 0xac0e687ec8057 0x78c7a882d68057 0xac0a5835b116a) (w 0xae04b856904de 0xac0a5c0370f01 0x4641d980a103be 0x15b40a5402b832a)) (q (w 0x25c125826f041e 0x53c1d040a18ad2 0x39cc78a86d10ad6 0x370c0c986c9142e) (w 0x4640ca802b0142 0x64c01580a1076a 0x15743d5402b832a 0x394c172856f0aea))) (q (q (w 0xac172856f0232 0xac172856f0da2 0x4f41e5402b8326 0x286739802b0db6) (w 0x38440d388190401 0x201405081431ce6 0x15ac0a786ec8143 0x60478a810d0dde)) (q (w 0x39cc05080a9142e 0x31c467040a18056 0x92c12481c90406 0x4f46388acc827b) (w 0x60209ec7ed0ad2 0xb942ba83f113c2 0x4f6018813d1042 0x7264a2856d0d49)))))) (q (q (q (q (q (w 0x27604e80a319ba 0x27604e87f905c9 0x4f404e89250ddd 0x21da04ec02b0142) (w 0x163a050c32b064e 0x18c03089170166 0x289c50b88731b82 0xb9436786c90762)) (q (w 0x1b442b7856b0ada 0x147a09ec09d1b86 0x370403183bf00c2 0x289c0548a1710e6) (w 0x15b417287070e02 0x634384856f0ad6 0x15a404e8dc3027a 0x15b40a582e480c3))) (q (q (w 0xa6a04ec7890ade 0x4209ece73144e 0x170c1b9880519ba 0x4408486748297) (w 0x1b242e18e73144e 0x75c0a582e50aea 0x52e27480610056 0x24fa0efc0d70b85)) (q (w 0x4244458e7306e6 0x52c0cb81df021a 0x13a403081d70b86 0x42443d40618056) (w 0x3ca42b68c248297 0x92612b850e841f 0xb9404b8995041d 0x13a4030809d0ff2)))) (q (q (q (w 0xa6e04c83f0841f 0x5414d88790d49 0x26409e82e50ade 0x8345e280b2827b) (w 0xa5c00681b10a06 0x285c1b1826d19aa 0x4f4794856f05ca 0x13a401581d7013a)) (q (w 0x15a410780610132 0x1bbc6b48364827b 0xa6e262863e841f 0x82c6ce8c491cd9) (w 0x4762d7811d168e 0x17cc2b680690f49 0x177408e807b057a 0x476089838080d3))) (q (q (w 0x82e3ed856d0f61 0x12dc0b6805f034d 0x50c4ca88051c42 0x250216bc97900fe) (w 0x25e416b8dc31722 0x25e44a043278312 0xd8e6e1832b9722 0xe0657784d30805)) (q (w 0x1ec36a43b18082 0xecc03d82328767 0xac02483b1029a 0x6241b183270326) (w 0x371c08d827c8467 0x38da08dc2810bba 0x393437e8dff0a42 0x1a9c6c68bda864f))))) (q (q (q (q (w 0x6241938e5918e6 0xd02193c2331c9a 0xb5c1b1c2d90bba 0xcac193802b0092) (w 0xfc434b43278312 0x177416b432b8302 0xa04327827c8763 0x484050812509e6)) (q (w 0x3f402a801316ba 0xb5c0be81db0506 0xb941d88143100a 0x3964693832b1a16) (w 0x13a402483271b86 0x46a009c2330326 0x177413c40558386 0x13a400980d48143))) (q (q (w 0x35601986ea8027 0x223208dcd270d45 0x349c739812d0c42 0x1f043f2872683b7) (w 0x163a119c2e50092 0x1243b9823306c6 0x17c02e80790236 0xdcc172857502fe)) (q (w 0x1e940a1817d025a 0x174588801303b6 0x50c0be817f025a 0x14ac446412d8026) (w 0x2e4416c895f1a12 0x6140a286cc83b7 0x4c06a812d0e0a 0x2d46e582de825b)))) (q (q (q (w 0x1dec145877c828b 0x2d4c02a869c8467 0x25e41b681a702da 0x2e4400980d50092) (w 0x15d4050816c80ab 0x2640d3888f128a 0x1540be817f0226 0x5f202acb910092)) (q (w 0x68c0ab898110c6 0x1545c8895f05af 0x61437e4055983e 0x14d40ba42df8d86) (w 0x1b440c28708864f 0x1b5416086ce8657 0x2dc1e484891132 0x5cc34584fd09fe))) (q (q (w 0x1c6c2408a1e8763 0x1c1a1d8c3b10767 0x122444c870d0582 0x13f427f82c70792) (w 0x6141d981730d16 0x4c06a832b0762 0x1a2a160c055025a 0xa5c38343b196e6)) (q (w 0x97438787270612 0x10bc2f543b38106 0x13dc40d83b3076b 0x1c0435d848910fa) (w 0xeca1dec3b11ab2 0x13ec065803901b2 0x1aec38083b1077a 0xb0402a812d0092))))))) (q (q (q (q (q (q (w 0x1b5c05786d48763 0x12e4065803901b2 0x22421d9c4fb09fe 0xef645b8f591b72) (w 0x372c0b9881b0769 0x1204244887d077a 0x8ac1d881850766 0x35402a82df025a)) (q (w 0x35419582c10026 0x3d9a02ac0550026 0x4b402a817385d6 0x1b5c0c2870e80ab) (w 0x55c1a682d68583 0x17c23f80a685af 0x55c0bf82d700ba 0x1b5202ac05512be))) (q (q (w 0x298a053c70d030a 0xc2216bc5e90862 0xb5c053832b015e 0xb7c06580410582) (w 0x154172851902e6 0x12e427f801301aa 0x13f2009c12d09f6 0x35609680130d36)) (q (w 0xb940c0845f1aad 0x7e216bc01300aa 0x121c2408d57011e 0x8f42ab408f8912) (w 0xb5c0478f59047e 0x21f406a881b07a2 0x5cc00984810912 0x1541728519025a)))) (q (q (q (w 0x25ac10d8cde8027 0x9bc04b82cf028a 0x4c5c889d11be2 0x4b402a82e50a32) (w 0x1563fc81748027 0x23e38783090e11 0x13fc06ac0cb09f5 0x177404a412d8916)) (q (w 0x86e07e8236828b 0x2211ec56f04f1 0xf60888c1d007a 0xfb4008831b08e1) (w 0x7e40878869144e 0x8fe11480aa8223 0x22340c684df0d55 0x444238855f0636))) (q (q (w 0x21a402d8a2707da 0x7e4096850510d6 0x8fa088c013021e 0x21a402d81110af6) (w 0x446282801310d6 0xf460e8aef01f5 0x2bec055403d800e 0x229431f8d57007a)) (q (w 0x43c0fc834f0222 0x4c435886900b6 0x1c9c5be8952807b 0x1c5c275869d111e) (w 0xb940d381a30506 0x31ac164898881f7 0x3ea06dc0db001e 0x21a402d8079144e))))) (q (q (q (q (w 0x1d2207dc86b0276 0x2ac60e800915de 0x16c08780db01f6 0x2294004c86b10d2) (w 0x295c732837e81f7 0xcb426f84dd06b2 0x2425480390366 0x43c435804901f6)) (q (w 0x3ee01e80131b4a 0x35c6e08269133d 0x3ec4668cd501b6 0x21a402d810f007a) (w 0xf60098da510d6 0x2d4c12787270d39 0x51c4a9830306b2 0x36c0d3888f050e))) (q (q (w 0x2e4409f8e4105ca 0x1246d2803d10f6 0x21a402d8079021e 0xf6009886b0276) (w 0x36c0d381a5028d 0x69427640db80b6 0x8a443440fb834e 0x21ac06d88688223)) (q (w 0x36e0098111021e 0x17b424885cd0449 0x36c0d7831b01ce 0x21ac434805b0222) (w 0x36e00981f9007a 0x4bc24780730c39 0x22d41ab829f0266 0xb0c0da810f10d2)))) (q (q (q (w 0x36e06d80e78026 0x1aac0ab8e1506d9 0x36c44480d70276 0x16c4bc8049007a) (w 0x4c087886b10d2 0x44648f828a80b7 0x177408885ef0731 0xa743bd4111829a)) (q (w 0xf5a088c13b0222 0x35c387412d8916 0xf436b87c9031a 0x16c00e812d1722) (w 0x21ac08780e710d2 0xb34088412f8026 0x21ac0ab81431126 0x28c172810f0c42))) (q (q (w 0x39c02d812f10d2 0x124009803d01b6 0x170c08a80d68027 0x77a01ec0130122) (w 0x740488013025a 0xf202dc11502fa 0x45402d83a30916 0x65c3e0401d803a)) (q (w 0x5d201ec7870d9e 0x740c0405b820e 0x154172401d822a 0x17740c080a3014a) (w 0x36e0f581150092 0x347c67b8091120d 0xd140a6861710e2 0x4540098bb301b6)))))) (q (q (q (q (q (w 0x3cd427d40db803a 0x13f2073c11508d6 0x37ac0fa81f702ca 0x347c43e80790d36) (w 0xb942cb80e70026 0x28c01480a51a3e 0x36c00e80130122 0x1b140c286fe8053)) (q (w 0xa40c040db854e 0x1a6c1784029822a 0xa45c88d1f0cd2 0x760098115003a) (w 0x29a014c1c303a9 0x2a2406c82c111da 0x12e4260889b0196 0x29e01984fb09fe))) (q (q (w 0x3d141dc82a71115 0x29c240887d0d36 0x5cc4958979003a 0xc44009817d021e) (w 0x24ac0be810f02e6 0x19f40b640a78026 0xdb40d386ab0092 0x4ec0aa81431a92)) (q (w 0x25e400e8013014e 0x1aac33e8048814f 0x5540a18d4906da 0x25e400e80130276) (w 0x342065c0a700fe 0x25e400e86ab030e 0x21ac60f82a681a3 0x307c36240d181a2)))) (q (q (q (w 0x222c4358033030a 0x7400980d10dfe 0xf4c34c403392f2 0x34643584c7151e) (w 0xca06cc10f01ad 0x29c20f80cb01a2 0x65439880d68067 0x74009888d1116)) (q (w 0x164a053c03312f2 0xb940eb83630056 0x124300845d06e6 0x4c05380d919ee) (w 0x7b444640a78066 0x170c087817b0116 0x7400980a70262 0x267a045c03312f2))) (q (q (w 0x22c0aa814303da 0x7400989790066 0x22e40f83f28067 0x4cc02181b105a5) (w 0x91421e884f0846 0x4c205840f1512 0x43c245837d003a 0x5d2021c48b09fe)) (q (w 0x5dc23440a78ad6 0x34609d82ba8197 0x2b206cc3030469 0x17c02e803312be) (w 0x2b6019815302fe 0x6bc0c888691409 0x4405581b1035a 0xcc4af888b0a32))))) (q (q (q (q (w 0x378a008c01d0026 0x257c4458043059e 0x4400e80130066 0x3c643984011815a) (w 0x237444582ef1c1a 0x4c019895f0022 0x10c05f40ad803a 0x222c0568de30d56)) (q (w 0x74009801111ba 0x5f2008c03312be 0x170c08781db1de2 0xcc00e80130262) (w 0x654094401d8022 0x38940eb8d1f0236 0x4c0198011003a 0x4e43189808023))) (q (q (w 0x8da00ec1b101f5 0x11cc5e14033856e 0x1e042c682f507c2 0x5407b80110f0a) (w 0x2b650b82e48087 0x2fe05481770301 0x39e215811308d9 0x6da07dc1010551)) (q (w 0x9ec182411186ea 0x46e0e1843304fa 0xba2094c4b9154d 0x1f62096c2570d6e) (w 0xb841af412f9712 0x4fe13382388267 0x51e3d482f50f9d 0x5d20a9c2990f51)))) (q (q (q (w 0xc0c10c41659ac6 0x125c2b0851482f7 0x18a40ba4185893e 0x71400086a88323) (w 0x69606180888003 0x1dda0d6c3650dc1 0x620d5c76f0356 0x99410a41c59026)) (q (w 0x77e132849283b7 0x5d20f5c3650dc5 0x3c043ec41ed8b5e 0x8de188812a8453) (w 0xfba11ccc4f0eb1 0x15dc2608969094e 0x85c124423f84ae 0x95c1a5838705c2))) (q (q (w 0x13e41d28524848b 0x131456b866306de 0x92612b834b0aee 0x99e531889b173d) (w 0xb92134c57f05c9 0x3b340ba416b82d6 0xa6613c87728517 0x5d214ec3830dad)) (q (w 0x31e40ba429f9da6 0x24ac77f87048553 0xb0626282f08577 0x35d423984b901a5) (w 0xea2069c1f905ea 0x183c40984b907f2 0x290c1b742c38af2 0xb3e1a782c99012)))))))) (q (q (q (q (q (q (q (w 0x1b0c3708c6f0ef9 0x6fc13b89d685a7 0x1dec30a87e085af 0xb5e16b8a4c85bf) (w 0x18c2175c6830f1d 0x85c25942ef872e 0x1ec3bd42178a1e 0x926122824880f7)) (q (w 0x1f0a178c645063d 0x1dba182c7a50ada 0x355c172416f82de 0xc4625086628613) (w 0x9e20d2c0110349 0xc6e00880890bc6 0xcae50f8a631689 0xcb627e8a8f0825))) (q (q (w 0xd363ec856d0f5d 0x160477d8c65159d 0xd6659a8dcc869f 0x21afcb351b55) (w 0xd541004001833e 0x202406582c8833f 0x2b64200836f06f6 0x1dea065c1f90af2)) (q (w 0xad20d6c019035a 0x151c11842b5857a 0xaf6724867a8463 0x3d62164c579143e) (w 0xd8e10f82e304de 0x66a1b9c1070129 0x2fe1dd80bf0152 0x228c233810d1e29)))) (q (q (q (w 0xf641728a23142e 0x2942338a5e8337 0x132c0d38a270c42 0x2bec0cd822b0402) (w 0x5f21bdc45d0776 0xabc07e835701a2 0x3461408dc704fa 0x138c2d380eb1251)) (q (w 0x285c2918f1486fb 0x5f407e849a86ff 0x5161bd81448707 0xb9475280090031) (w 0x36942e08b3518da 0x3b342d58bed1d1e 0x11430b8ebf1d8e 0x177414c837b028a))) (q (q (w 0x3162004c37b0fda 0x110a158c2b10502 0xe1e60f8a650b2a 0xdec3f6800903d9) (w 0x25c61c40098bba 0xe6666a86ae872f 0x3bf476385c505e9 0xbd65a98b930686)) (q (w 0x2c5c66381510391 0xe963fc82e502fa 0x9ac57f800f0391 0xd5c1ad85030652) (w 0x36f413e82af0376 0x1fe417282810bba 0xbd40b783a501fa 0xdec0048b930b56))))) (q (q (q (q (w 0xa062ee81ed04d7 0x1fe417ac86705c9 0x54492817e86af 0x343a1d2ccdd02a2) (w 0x541d28d2900d2 0x1a63fc82e519ba 0x34a42ca8d7b1a1d 0x7240e68cd5072e)) (q (w 0xb941ab8b6d00d2 0xdec13582810ff2 0x260048b930aee 0x2418285dd0531) (w 0xf0431d400986f6 0xdb2034c00b02aa 0x5564bc86f906ba 0x1c620e6cb3511c5))) (q (q (w 0x295c2e8821d021e 0x24a42f58225099a 0x1fc4bc85050a9a 0xd7a10ec1f902da) (w 0xe9c72a42259b4a 0x36aa135c13f044a 0x1b9c7208c6d1b4a 0x2a444bd82ab0d92)) (q (w 0x6423c826b05ca 0x1eac3d78607043a 0xa666d283588503 0x307c3528c7d041d) (w 0x2bcc00a82890b2a 0xa0410e801908f2 0xd5e1bd800900b6 0x3aea1acc5230731)))) (q (q (q (w 0x3a8c36a8e4118da 0x369466e835905ca 0x87400c82891a52 0xd5c3e987d907f6) (w 0xdec004805b0502 0x7e403f8d9486af 0xfec5f68333038a 0xd5c16f898d12e2)) (q (w 0x16c004837b0502 0x73611581cc838b 0x7fc7208c6d1b7d 0x1baa0e6cda5039a) (w 0xdd40e6828186ca 0x1f1c30a821d0032 0x1dcc66987c10f4a 0x241bd805b038a))) (q (q (w 0x361407f8750838b 0x3fe1be854109e2 0x71608383910389 0x4082811b08a9) (w 0xdd421985450206 0xa5c0e2421d8386 0xa5c3f641c58012 0x2600481c506f6)) (q (w 0x71663e8c1f0d49 0x19141bd823902e9 0x17621acc00906af 0xd641aec5cf1662) (w 0x232461f817c86b3 0xe1c37d88050286 0x1d643ae81991b22 0xe6a0ccc7690ec6)))))) (q (q (q (q (q (w 0xa24469835f81fe 0xa5c0cc875d01c2 0xdec3ae81a906b2 0x2a40e540098012) (w 0x15e41aa89870402 0x20c12e80288333 0x1c0438486bb0e0e 0x72e69482888053)) (q (w 0x1dea12ec37506c9 0x90a15ac6e1056a 0x5d2040c081051a 0xb0415e428d99a6) (w 0x8861438220857b 0xd66262887109f5 0x187c31685430859 0x261c32c84c509f6))) (q (q (w 0x8c4257437d86b2 0xdbc6fc8a97086e 0x54416b8287158e 0x13ec547885b114a) (w 0xa6214dc4c50536 0xd6414d4299919a 0xe46004837d070f 0x13141ac89310659)) (q (w 0x241c8862705c6 0xe462db85b486b3 0xdec3f6810703d9 0x337466a8e1883db) (w 0x91a1cccb6d0af6 0xde46e4800103f6 0x14cc424896f0542 0x7ee3f681c30206)))) (q (q (q (w 0x405881050035 0x15142198dfd0e4e 0x1eac6b482590da2 0x1b5200dc1c30206) (w 0x6c0fd87af1d46 0x2c61bd83728037 0x4161cc83650665 0xaac05b821f0665)) (q (w 0x41417281c31d46 0xb7c4c68e890c0e 0x64058810592e2 0xd640f6837b0722) (w 0x14cc37740198012 0x14cc10740b181e2 0x7ee13782e483db 0x9be1648489143d))) (q (q (w 0xa863b789b70d85 0x1ba1acc1c301a2 0xcaa037c26f020e 0x62137ca1f0932) (w 0x1ea00cc00900de 0xc0c17287f912a6 0x187c318813b0042 0x1314152885b065a)) (q (w 0x2d4c6f3837b097e 0xfc31e4021852e 0x35642098805021a 0x87c5638e9f1c32) (w 0x12fc193403f99ba 0xc3c476834c8277 0xd8c19684b90416 0x4ec0b787f905ca))))) (q (q (q (q (w 0x8401f8173011e 0x15dc5a98de700d2 0x682010c37b052e 0x15ec172403f834e) (w 0x5ce10682e48277 0xb920d0c20305c9 0x28c17241c7838e 0x2ae11580aa8147)) (q (w 0xb92101c24b05c9 0x8ac3fa420b849a 0x25e04b82e4841b 0xb92054c0a905c9) (w 0x228c172424b9086 0xa9628182e4849b 0x1c42187c22b17e1 0x3304172432b8456))) (q (q (w 0x73e11581ce865b 0xb921b1ccd505c9 0x21ec172437999c2 0x26e04d82e4874b) (w 0xb921d3c22b0785 0x8ac10043a99aa6 0xec634282e48403 0xb921d9c8cd05c9)) (q (w 0x37c4172408d811a 0xee65ce82e4876b 0xb921dece1705c9 0x30b4172400d801a) (w 0xf0e43982e4877f 0x9d2036c06d05c9 0x3ccc17242758456 0xf2650082e4878f)))) (q (q (q (w 0xb9201bc03705c9 0x74c172414f829e 0x7fe11581fe83a7 0x952059c0b305c9) (w 0x9b417242558456 0xf3629182e484db 0xb921e7c47505c9 0x5a417243d19e2a)) (q (w 0x5260a482e482d3 0xb921e9cb0505c9 0x52c172413f827e 0x2fe05f82e48297) (w 0x3d2112c22505c9 0x8ac0cf40f58456 0x8ae13582e4833f 0xb92135c39705c9))) (q (q (w 0x2e6c172437f86fe 0xd3e1a782e4872f 0xb920aac15505c9 0xa6417243d596da) (w 0xe661cc82e48533 0x222172cc3305c9 0x30c410040898022 0xf6e0d2800887af)) (q (w 0xde204fc09f1641 0x7ec5fe81c70652 0x71e1de826b076a 0xcb4604810d1a35) (w 0x5fc0c0815101fa 0x1654194cdfd00f2 0xe821bcc089038e 0x71c3e082998532))))))) (q (q (q (q (q (q (w 0xca4044437986f2 0xde61bc80088653 0x8aa1c0c4d10701 0x4ec1e6813f06f2) (w 0xe7c352422b86f6 0x31f46368dab0d5e 0x390460f8cdd1b4a 0x54408f817c86f3)) (q (w 0x24408f8180873f 0x393c1ba839f1be6 0x82460f80890702 0x178c00883791a52) (w 0x6a08fc0090112 0x70c2f182a101a2 0x24044811f0037 0x1a7208fc22b06f6))) (q (q (w 0x8ae60f8cdd18fa 0x1bb40c483810e0d 0xcbc09381708543 0x50c57780d709a2) (w 0x8ac367818d0e0e 0x2408f87c10542 0x49e3f680c2823f 0x9ac04b89a51c31)) (q (w 0xb120b8c13b03a6 0x1a9444786af0c2a 0x31f4444888d128a 0xcca0e9cc1f19ba) (w 0x74c09382df0556 0x22460f81710386 0x49e08f837b0012 0x2da0e9c7ed0349)))) (q (q (q (w 0x74c66983330326 0x224093801b0732 0x6e08f837b0012 0x1f044b881530f9d) (w 0x2404485e30036 0x5c200dc11f06f6 0x4ec0e3411f879a 0x303c3b741279c82)) (q (w 0xd54068832b0eee 0x54e0e185e30736 0x2f6c76a80231169 0x3fc06887770ede) (w 0x8e0e185e302a6 0x1dcc3d280d10439 0x6c1bd81c30046 0x8e00480890bc6))) (q (q (w 0x8ac38381890dd9 0x49c01187c11966 0x2460f8e411c9a 0x8940ec40238036) (w 0x370a068c2e51b56 0x1e44ca800d1b4a 0xb9404480d11bfa 0x1bac15781e8801b)) (q (w 0x186c0448149039a 0x344006829881a3 0x165409d813f0736 0xb345778028801b) (w 0xd6436783a1031a 0x8c00681ff06be 0x2242f1837b0fda 0xac2006c01b0012))))) (q (q (q (q (w 0xe644cc812503ee 0xc2408f839b13d2 0x34022813b027e 0x692006c0090036) (w 0x342cb8009008a 0x3702006c01b06f6 0x336a00dcdc306c6 0x25c13588b50792)) (q (w 0x8e134826d03f6 0x6a014c1430241 0x1d40148dc319ba 0x6e1d980110d5a) (w 0xf6c030837b0609 0x8e004800d0046 0xecc1ea81c70035 0xa5c01185af0b7a))) (q (q (w 0x6e00682690012 0x3a3c66e8c7d111d 0x16f40af86fd0312 0x1fe41ed86170ca6) (w 0x24008837b00d2 0x3600682970036 0x440be872d02fd 0x3402480088037)) (q (w 0x3606180c08013 0x44004837d0535 0x41419340238032 0x2241bd80090046) (w 0x8400440198032 0x2200cc0190043 0xd0c14b402380de 0x6600c80450046)))) (q (q (q (w 0x84011c37b0fd9 0x2e4c01140218032 0x2200cc0190042 0x20f46308279070e) (w 0x5d2010c0190ea6 0x6463080210192 0x3a8c0604021907a 0x19c3a940238d82)) (q (w 0xa600c8c610ec2 0x1d8417183910045 0xe6c09d85790eb2 0x2400c87630052) (w 0xcc45ff40218042 0x1da2011c04b052e 0x1bec3a98023015e 0xa5c19884fb0972))) (q (q (w 0x2400c804b0042 0x845c980190ece 0x6673e80c08013 0xd540cc82010611) (w 0x41c00482a88043 0xdb41de40238fda 0x76c7478e8b18fa 0x194c0638bed1712)) (q (w 0x1dcc3ba8777014e 0x8c15c81070012 0x843f6810704f2 0x41c01087ed0516) (w 0x8e16180c08043 0x388c15a402980ae 0x1b0c00c8773078e 0x1dac3b9810703b6)))))) (q (q (q (q (q (w 0x1dec2998009119e 0xd8c1bf40578eea 0x15e004805719ee 0x244678b890ed5) (w 0x18473e808880c3 0x1dec3b5853300ae 0x243b987750eee 0x186004803680af)) (q (w 0x27bc016884f0115 0xfdc33885c300e6 0xeec0138cb10fe2 0x4404482ab0dc6) (w 0x1e1403081c30052 0x8400487870f1a 0x15e428240298af2 0x8e010802300c3))) (q (q (w 0x3caa033c107003d 0x8e05f80290046 0xeec658807102c1 0x32c2037c2b90012) (w 0x11e40378f290776 0x1fec1eb406f8112 0x1bc3e087c30dee 0x41c05f820d0046)) (q (w 0xcd431a40238052 0x207c17989430c92 0x68401782e10406 0xd3c33888d113de) (w 0x37c6a58a5f1962 0x15e400480610776 0x702017c0210152 0x1863ec825b067e)))) (q (q (q (w 0x26402988211e99 0x2ec05c8195013e 0x1f4c01780610022 0x15c01480230f8e) (w 0x1b12011c1070012 0x222c1088c7d12f6 0x2fb4371802718be 0x243c387850f12)) (q (w 0x6628280188053 0x34c1ef402f8a66 0x8c3d483fb0042 0xf340108029005e) (w 0x17d415d402f8276 0x15e196899f060e 0x1eca030c1db0d99 0x31f402b406f8502))) (q (q (w 0xdd4030806f012e 0x1f043d285050f66 0xa415c802f0ee6 0x84011813b079a) (w 0x82c2a889ee805f 0x5b408a8a55155a 0x1ddc09d81f9155e 0x31f40f640578146)) (q (w 0x15c06082890b2a 0x1a940ba80190422 0xbc3e180150f9e 0x1fb401081070052) (w 0x6609d83cd0046 0x1e142c683290f01 0xa609d80090f0e 0xd8c66e81690659))))) (q (q (q (q (w 0xbe004819500a6 0x4240be83a50b0d 0xdd40378363111a 0xa401787c10f4a) (w 0x2400c80110112 0x6609d83cd0046 0x1e462f80d30395 0x238435783070c0a)) (q (w 0x1f643e387af07f6 0x8401187ed079a 0x17d438640298032 0x1e3401480a3132a) (w 0xa600c877b0012 0xc1c62f80790c09 0x1c32017c8e10d5e 0x31f44ca86d503be))) (q (q (w 0xa44d7802f0146 0x1dec1e687ed0042 0x1ebc1fd80090f1a 0x643ec87c70046) (w 0x1f643e983fb0652 0xf3400c87c70f5e 0x1e0a00cc0230276 0x1e242c6878101a6)) (q (w 0x62014c0090f0a 0x1404457402f9712 0x2abc0b6811508e2 0x54352877703f2) (w 0x31f405887ce80af 0x30414485a50b2a 0x41c352821100ae 0x1f3c00a82b90fda)))) (q (q (q (w 0x186416812a80af 0x1ddc02b8a6509a2 0xd1c15c8009005e 0x6401180210052) (w 0x8401482b91a02 0xc92014c0190046 0x243c387891e0a 0x115c561869c805f)) (q (w 0x584268814314ca 0x2bb202bc009007a 0x1b44268814314ca 0x15c1d680151e52) (w 0xbc0cb819500a6 0x6401480110112 0x25ba017c0210046 0x1f043e187a50ff6))) (q (q (w 0x8c0148089005e 0xcfc1a340298032 0x1f6412d87d30ef6 0x10ca017c0090f1a) (w 0x21c04281030002 0xfec01780891bfa 0x1ebc3ec87d31b9e 0x64014877b0f8e)) (q (w 0xbaa000c0210046 0x243b587891ac6 0xeec0cd4019820e 0x2632010c3cd0612) (w 0x8403380239712 0x8600080190572 0x243b582eb0f11 0x843f68001020e))))))))) (q (q (q (q (q (q (q (q (w 0x1ad41cc83328053 0x334c4c689711712 0x8401482b906e6 0x289c02940218002) (w 0x83475c802b06fe 0x84000801900b6 0xb1c2ae80b68053 0xa4669818f032e)) (q (w 0xdcc00080210032 0x26341d689708053 0x22400c802919a6 0xa7a00cc0010042) (w 0x4083801905be 0x2a40a18f108003 0x8649b812a8033 0xa60838eb702e9))) (q (q (w 0x92c54b854b0499 0xec0c0871b005a 0xae054830916f6 0xac016c5f50e11) (w 0xf342b580151dca 0xbe3f68d630572 0x4aa015c02b06fd 0x1fb4017802b1272)) (q (w 0xa402d80091ac6 0x19b43c040298002 0xa2015c89f18de 0x3c140f5402980ce) (w 0x83400c87ec805f 0x16c0048d630042 0x11cc04940218052 0x30478284fb0302)))) (q (q (q (w 0x13141608037004e 0x4083800918f2 0xde0aa89868053 0x6b408c81db05a5) (w 0xdc28280c106ea 0x186c3ba87770ede 0x69c56b40378572 0xee09d83630bfa)) (q (w 0x54401d8df905dd 0x1314547885b09f6 0x185c28282b9079a 0xc2401480bf006e) (w 0xa6000813b0042 0x1b8a01bc54b095d 0xb0406082ab0056 0x243c38c790386))) (q (q (w 0x67c2bc82bc8057 0x2d46f5866680a7 0x14e015800900a6 0x31bc160820f0181) (w 0x6f4333825b146a 0xa4029802b0572 0x4d2014c0010042 0x12c11b40538012)) (q (w 0x8401480530012 0x240b240218002 0x2fc04a4029820e 0x92a02bc067020e) (w 0x18b41d28437006e 0x37e474a84a50752 0x2a3c0a8803b1502 0x131445e885b09f6))))) (q (q (q (q (w 0x2fc0088309079a 0xb6a01bc0010042 0xd2430b86530bfa 0x18cc13b85a08077) (w 0x158452683b705ae 0x8c2037c4c5037e 0x18c44dc84af0526 0xdbc6fc843707ba)) (q (w 0x13ec547806f0bfa 0x24262804b10b6 0xac01d801100df 0x40108057006e) (w 0x6404d82a68057 0x41c1cc80950033 0xa401580210002 0x6412e86068053))) (q (q (w 0x25c402983990666 0x8404480010052 0xa603380198056 0x14cc1eb8e890649) (w 0xa44b8898d0386 0x840448107041a 0x16a00cc0190056 0x1ba010c0191da6)) (q (w 0x8476682df0582 0x7a000c0190002 0x25a41c64019808a 0x512010c3bb00d6) (w 0xef2014c001008a 0x65c1b186c31106 0x1dcc3b58cf7018e 0x4ec1cd402b8012)))) (q (q (q (w 0x41c00c80010052 0x54478840018002 0xeec1cb80a907a2 0x66000857708ba) (w 0x3a3c06081290965 0xdb40a5811d1936 0x25c04683b9065a 0x85412782651d16)) (q (w 0x1dac46787770356 0xa600485770ee6 0x429a801904f2 0x11617a8000806f) (w 0x1e143c48af30f01 0x204c1a640578f1a 0xef42ca8037060a 0xb202dc0190286))) (q (q (w 0xc141a682b9067a 0x30402b805b006e 0x14d400c80290c2e 0x6602280090002) (w 0xeec0a782670719 0x5d40b780298aee 0xb600c80010a6a 0x17f474782bf01f5)) (q (w 0x233c01685af0d5a 0x6400485350ef6 0x32016c0450182 0x33201bc09d0c2e) (w 0x15b4030405b8572 0xa4025834d00b6 0x2b40a783d08053 0xdc014827880b7)))))) (q (q (q (q (q (w 0x240008535005a 0xa9200cc0450032 0x16c03181730166 0x4f418240298786) (w 0xa4004802b0142 0x2dea015c0010032 0x194c03d402d818a 0xde000802902de)) (q (w 0x62c3618c6f0465 0x5bc01b82db0dfa 0x6401480090ed6 0x6201bc02b0002) (w 0xf3a01bc0370636 0x10ec21681c90a96 0x131454784fb1ed2 0x379c03480290aee))) (q (q (w 0xe640c38030808b 0xa40088045011e 0x31bc01c84fa8053 0x12c0144031818a) (w 0x240158037013a 0x1dda00cc0190002 0x643bd876b0f6a 0x8f43c440298012)) (q (w 0xa400480190a6a 0xde6f582a28057 0x185c10a822f03c1 0xac01480190572) (w 0xac0e087d88057 0xa430b80190a6a 0xae01680308053 0x14d43b5809d04f1)))) (q (q (q (w 0x15bc1a0402d8012 0x2429a8777018e 0x1d7a018c0290032 0x14d40188279027a) (w 0xa400480010032 0x1ddc2b7807a8063 0xec2d740398032 0x3d0c0208c688077)) (q (w 0xeec31d402b8056 0xc2c091850c8083 0x15bc3fc802b0fb6 0xc401d803904f2) (w 0xa400c85350572 0x8f43ec4029805a 0x6429a80290ef6 0xa609e87848033))) (q (q (w 0xae00c816b0001 0x243b588cf1359 0x3d402b402d8056 0xac1a280c10063) (w 0xe600080190012 0x4342298371039d 0xb7413f403b81fa 0x2f640dd81750d62)) (q (w 0x15dc1228ad706de 0x6412b834b0a6a 0xe415c802d0002 0x95c10087f8805b) (w 0x1e34097802a8073 0xd4c0ea40458012 0x2f640dd82510206 0x91456b853906de))))) (q (q (q (q (w 0x1f6412d804501ea 0x1dec3c687330f9a 0x3041a58577005a 0x95c01c8009068a) (w 0xb600080190056 0xd1401680f50491 0xb600c80010056 0x5d2018c0090061)) (q (w 0x30401882b90046 0x640b58039068a 0x8e01680010a6a 0x8c3bd82290f19) (w 0x400c802d02d6 0xa1c16a40238012 0xdbc1d58bd88063 0x7425683b7195e))) (q (q (w 0xc1c11f8a650656 0x5ac011824507de 0xd2c12b8577005a 0x291200ec0190002) (w 0x85c532832b04c6 0x8e12b834b0aee 0x2f6401184b9066d 0x2b5c013858d06de)) (q (w 0xac2bb80f5048a 0x64000834b04ae 0x224004878508f2 0x7941874023803a) (w 0xd2c2bb81f30bee 0x8c3c6402d84ae 0x78c66d40238012 0x11609b83a312b2)))) (q (q (q (w 0xb9c2fb403b8076 0x65423c81d70076 0x22412b834b0aee 0x86c022403b805a) (w 0xb400485350376 0x11600080190056 0xe9c08481b90441 0x7c40da81b3026e)) (q (w 0xd2c2bb8045061a 0x640158257005a 0xe1444640458002 0x914268836f08ae) (w 0x3a4174832b076e 0x75c0ce8d1f0262 0x15dc15c803b008a 0x95c04480090a6a))) (q (q (w 0x7400883110056 0x8c00c80010696 0x434798803e80b7 0x11415781370212) (w 0x1f1c05c819503ae 0x15dc188802300b6 0x74008834b0012 0x400c802b005a)) (q (w 0x74008801900de 0x14c01481748047 0x7400480230a6a 0xec14640298002) (w 0x7400883110a6a 0x8c0b580390052 0xae00080190012 0x4dc34881090061))))))) (q (q (q (q (q (q (w 0x75c3868235055e 0x96c0ca818f0616 0x1dec3ec87c70fc2 0x8c0b5802d0056) (w 0x7400883110012 0xa400c80010696 0x299442c832a803b 0x7412283ef047e)) (q (w 0x6412b802302d6 0x45c980010aee 0xc0c12985368003 0xb8425940199706) (w 0x8e0368308803b 0x1d4c3b184f50ed1 0x4541c440298002 0x96c026402b814a))) (q (q (w 0x1d4c3b1804b0df6 0xb600080090eaa 0xdec000823905e1 0xe600083568063) (w 0xc401c83d30bb1 0x19141ae81c08063 0x401887630002 0xe600080e10063)) (q (w 0x234a011c0010045 0x6a414480290032 0x400487550eb2 0xe4011803106f6) (w 0x43ae80010ec6 0x2aa004c023005a 0x265440284b500be 0x1b8a00cc4c70286)))) (q (q (q (w 0x22011c2a701b6 0x1f52000c0010092 0xb640004009853a 0xb664880008053) (w 0x2018c2130001 0x8140004039862a 0xfe13080008077 0x2022c15b0001)) (q (w 0x55c000404d82b2 0x16e0a0800080a7 0x2030c3190001 0xbf4000406385f2) (w 0x1ae17f800080cf 0x2036c2fb0001 0xc5c000406f8602 0x1ce142800080e3))) (q (q (w 0x2014c0291109 0xe7400040759582 0x21621c800080f7 0x2043cb470001) (w 0x2b9c000408b920e 0x23e35e8000811b 0x2049cd410001 0x364c0004095990e)) (q (w 0x26e2858000812f 0x204ecdff0001 0xddc00040a18b76 0x2a67028000814f) (w 0x2056ce210001 0xefc00040af8fce 0x2ce4de80008163 0x205acbdd0001))))) (q (q (q (q (w 0x313400040b79d62 0x2ee47480008173 0x205fc5990001 0x34dc00040c38bf6) (w 0x31e6238000818b 0x2064c3230001 0x255400040cd8c32 0x34e633800081a3)) (q (w 0x206dc6250001 0x156c00040df8cba 0x3d617b800081d3 0x207dc5210001) (w 0x260400040ff9dde 0x41677880008207 0x2083c22d0001 0xd4000411982ce))) (q (q (w 0x60098000806b 0x263e480090f61 0x5fa009c105133d 0x4446ad410580a6) (w 0x18a406084550936 0x131407c84b48223 0x76260801c81f3 0x1bec3b483130431)) (q (w 0xe4a08ec7550096 0x47e544840f06a2 0x2c2017c02f0f19 0x5f40bf80a31952) (w 0x302051c0530762 0x298c25940b19026 0x862bc80208243 0x48e1e089e70a59)))) (q (q (q (w 0x114091862b00cd 0x332022c9e714ca 0x2d2c07380678346 0x14c0608b910bd2) (w 0x5f401280aa81cf 0x114073812382fe 0x11605180531536 0x44c0c180790085)) (q (w 0x28c0558a948087 0x1b8c79b8d2c81cf 0x44e22587851e0a 0x28c12d817b0129) (w 0x4964be8102812b 0x3374089809502f9 0x1142ed8067002a 0x1d8a04ac0c31726))) (q (q (w 0xc0c5c186ef0216 0x152c049828300da 0x31f4066863b0226 0x112c0518095000e) (w 0x1165c980450bb6 0x112049c6f71089 0x48c051404580a6 0x3340fb8246812b)) (q (w 0x49e06180948217 0x10a022c053008a 0x32aa021c14d0bd2 0x1f2407687691c8e) (w 0x3042ec86130b16 0x30408980f701db 0x176400a8cdd0086 0x5e407681748087)))))) (q (q (q (q (q (w 0x30c021806718fa 0x2e4c2ec80450146 0x1bc00580e68087 0x2e4c12381f7019a) (w 0x2e05180431bd6 0x2c0038deb0215 0x14c0518b930086 0x2c22e80668017)) (q (w 0x3ac03c81248087 0x179c564800a808b 0x14bc2a880cc81d7 0xe2c51f80a507ee) (w 0x2a076c57d000e 0x16fc36c40f795f6 0x18dc15b86f50dde 0x386c4ef81068217))) (q (q (w 0x300c32b88a90776 0xd54005804301ee 0x5dc512404381d6 0x10c07bc85101d7) (w 0x1a92005c0530016 0x14c021c0ed0186 0x1fe400a820d0bce 0x2e051800b0ade)) (q (w 0x4c42958cdd00cd 0x5fc01280ff0b86 0x153c32c40ed82fa 0x32a40728103018e) (w 0x9400880a100ce 0x79a07fc17d02fe 0x139a083c78f0c26 0x75c083825b056e)))) (q (q (q (w 0xc0c2f3801519ba 0x28405b80ff00ce 0x9402480110146 0x2c076817d02fe) (w 0x347c084822281ff 0x3fa083c45d0132 0x4f43e140ff80a6 0x3fc094c56f041a)) (q (w 0x1d72005c0a30016 0x1f0c3e387850f6a 0x60c25c810f0b3a 0x19402e863b016a) (w 0x2c0518067019a 0x15e005805680cb 0x15c07fc25b0595 0x28c66e80150016))) (q (q (w 0x15c4bc80c080af 0x454058405780ca 0x16343c681190306 0x7d2032c0070f0a) (w 0x3fc086818300f2 0x2c051806504b6 0x15c00380cd03ee 0x28c0bc803680cb)) (q (w 0x1943e1800b00ae 0x172411d849a806f 0x37ac12c82ac8163 0x30476580b118fa) (w 0x1943d587c3006e 0x1c05180cd03ee 0x296a01bc00b00ae 0x11740338a3107d2))))) (q (q (q (q (w 0x15e01b80a3044e 0x15c06082c3006d 0x15e3c2800b0f1a 0x28c51280451e21) (w 0x1174033801504b6 0x3dc01b80570146 0x23201bc053006e 0x2e0c0fa830303ee)) (q (w 0x11a02bc079008b 0x334442883f9021a 0x30c2f781a30182 0x14c3e18043019a) (w 0x15bc3fc8015041a 0xa201bc0a3006e 0x3b7c35987c711da 0x31c05983af0972))) (q (q (w 0x19c66e80e50262 0x28c05b80a10606 0x9403c80110016 0xdc029817d02fe) (w 0x14c00580ed0522 0x5fc0128107006e 0x4a401b805302fa 0x19a005c0a3006e)) (q (w 0x1b7a014c0cd12b6 0x90c0db847b0236 0xde06081110936 0x88a021c3cb0051) (w 0x2642e18d1f1c22 0x11740be817f004a 0x1964bc8028808f 0x104463d8a11019d)))) (q (q (q (w 0x1384139836b071e 0x2cc03a800f00ee 0x394071803914d2 0x2b4043817d011e) (w 0x19e2bb802d19ba 0x343a03ec07d0f91 0x31c1d7807d11da 0x1b464d83031ae2)) (q (w 0x1fe403380e70156 0x194694802d0186 0x2e4c051802919ba 0x167410440678016) (w 0xe46b8800f1c9a 0x28c0be808f01ca 0x1b404081fe80db 0x2c060802d015a))) (q (q (w 0x337403280670146 0x19e0058029010e 0x48c036c09102fd 0x14c0518067000a) (w 0x15e4510831e80cf 0x774376407d829a 0x1f043ea87d30ffa 0x2d4c03e857318c2)) (q (w 0x15e451085c9005a 0x19c005886b0146 0x146c1aa407d80a6 0xda42dc8afb1856) (w 0x15e401683bb1352 0x2c056806700fa 0x1b4c379406780a6 0x105c47687c70e1a)))))))) (q (q (q (q (q (q (w 0x35c40078e4d1a52 0x337407283030072 0xa4056808f0246 0xb405180c3010e) (w 0x5f40bf80250022 0x25a03ec0670016 0x4e403080f30f46 0x370445640618036)) (q (w 0x32a4030810901ea 0x1f41ec845d002e 0x2c0be817f004a 0x28a2005c05300ce) (w 0x1dc00bc1b504ea 0x32a403780a70076 0x24ac5588a8902fa 0xa44e7812106d6))) (q (q (w 0x28c005806500d2 0x19403480a30246 0x184025800a80c3 0x221c36b40438086) (w 0x472030c59b04be 0x192a032cdeb0216 0x182033c5e90912 0x11bc20f822701f2)) (q (w 0x5e4558887d08d6 0x33405180d71a5e 0x4540c18067000e 0x60c03383e50016) (w 0x186021800b022a 0x10c03680050129 0x18402180070082 0x5f40868028800b)))) (q (q (q (w 0x16002800799ba 0x1dc067840f0241 0x39341ad8a8103de 0x39405680c304e6) (w 0x21c0478039001e 0x5fc012802912f2 0x952007c00b02fa 0xa44bc800f0996)) (q (w 0x5f40bf80250146 0x3c66e8028801f 0x3e0be817f004a 0x5a014c0b90015) (w 0x48403b8339081e 0x23c0518ab10096 0x14ac654806f0076 0x9400d80e50016))) (q (q (w 0x1c002817d02fe 0x3ac0938029001e 0x3a8c3c4400582fa 0x1e3c087870d8a) (w 0x1aa002c0530009 0xc404d85490952 0x57406482d10c5e 0x3bc14a858306c2)) (q (w 0x3e76c86ae8017 0x147200bcb890069 0x14029807f14ea 0x14c0138a3c804b) (w 0x95c1b8804f039e 0x28c0898a370aee 0x30423d8f37118e 0x140fe86e3004a))))) (q (q (q (q (w 0x15dc09640298f0a 0xa43c6802f0696 0x1e1401280c11e6e 0xa63aa86e3000a) (w 0xc66f5883f0e4d 0x164239811f09fd 0x940608f37000e 0xa400280a31726)) (q (w 0x4646a4817e800f 0x30414b802e8053 0x1c3aa8005004a 0x4540d18000800f) (w 0x1fc4bc851d12ce 0x1e44be400180a6 0x96051818300de 0xa5a017c0050001))) (q (q (w 0x2e0c0514039800a 0x1060ca81d68077 0x34418180070076 0x28c08181f70126) (w 0xdc051403b800e 0x1d7201bc62900a6 0x6c01b86eb1376 0x28c003803b01c6)) (q (w 0xca01bc0fd00a6 0xdc3b186ef1e1a 0x18a400380a301fa 0xde12d80448067) (w 0xe4019805302f9 0x4400b4033805e 0xf940518007000a 0xd943ec40118066)))) (q (q (q (w 0x2e243b186ef1ad2 0xe410480410146 0xcc1f280070146 0x1f02008c0110182) (w 0x5e37587c701e2 0x2c03240338146 0x2ac402580231176 0x1c051805305c6)) (q (w 0xb2a005c0050022 0x1e05180071bd6 0x3c011ca7901bd 0x14ac03680b9016e) (w 0x14c00e80a3000e 0x1e008800b000a 0x3e036811702f9 0x2dc00e80230035))) (q (q (w 0x1c00280530172 0x3c42003c00b0022 0x14283400b804e 0x8e0e080348023) (w 0x9e0028507000d 0x2e00280530015 0x3c4404280a5034d 0x14c22e83bb0042)) (q (w 0x68c4504021800a 0x3c4404280a5034e 0xd600280530776 0x9c017803b813e) (w 0x29a42244007800e 0x140fe83c500fe 0x40c18e80b2804f 0x153c09980bd09c2)))))) (q (q (q (q (q (w 0x7fa020c54d076e 0x68c03685950642 0x12e423b80af0206 0x10405a80c7010a) (w 0x15e405680a300a6 0x30401680050736 0x1065c9802f000e 0x404276827b04f9)) (q (w 0x1402980e91df2 0x3864036833a8087 0x10c32b80bf01be 0x2b405181470386) (w 0x14c0e883c1000e 0xb401c8641000a 0xbc69480070182 0x207436c40438082))) (q (q (w 0x2b402186f50de6 0xbc00380c1005a 0x30401c80330082 0xd2019c041005e) (w 0x952019c03308ba 0x4171803580a6 0x1405181fd15f6 0x28cc06f800e8003)) (q (w 0x34c16480b704aa 0x1414b80a300a6 0xcc000802f001f 0x1401180a28003) (w 0x8e02085350002 0x4051801100a9 0x302008c0410a6a 0x4400b80530706)))) (q (q (q (w 0x14d401180c11a52 0x9a008c0a30082 0xe6c2b4800d00a6 0x354381400d800a) (w 0x340c880050912 0x36002839b0ad2 0x14d401c801f0145 0x60008011001a)) (q (w 0x3604e8e4d18a1 0x46000800501c1 0xb406082b30ed1 0x1bec36f875d0022) (w 0x5e00380ad0002 0x28c07d800d0069 0x3c00080070022 0x5a000c011002e))) (q (q (w 0x5a000c00104de 0x60088001001e 0x1cc072807501b5 0x4029801b02fa) (w 0x158c2784001800a 0xc1b083670192 0x3bc0c28001000a 0xda001c001000a)) (q (w 0x37ac10a40078106 0x3e00a81c4801b 0x460238a270025 0x1a744a280791da9) (w 0x337463e852b02fe 0x14ac44680c10002 0x3374017800f00a6 0x4e01c800118fa))))) (q (q (q (q (w 0x563aa80310f0d 0x14120803f0249 0x5e051800119ba 0x279c138862b0ab1) (w 0x3144b383c114ca 0x15c045401b815e 0x28c00d8017021a 0x37ac1068001000a)) (q (w 0xe400980a3002a 0x165401780c100a2 0x4e01c80a30026 0x2ec00785331475) (w 0x1a7446486af0052 0x2640bf845d133e 0x20f40008c7d19ba 0x13401240178072))) (q (q (w 0xa3c4f3807b034e 0x7e4065802b059e 0x15e40008005021e 0x1bc08481a28037) (w 0x1401f8001004a 0x2c00d803a803f 0x83400180171bd6 0xe00980390146)) (q (w 0x7a005c00f0001 0x463e8053183e 0xa4005c00b04b6 0x8340008c7d19ba) (w 0x1c35d400f8146 0xbb41ca40078e02 0x2a44ca830300f2 0x1e05185bf000e)))) (q (q (w 0x142009c039001d 0xbc0608009000e 0xc1068595002a 0x8405180130072) (w 0x38ec6fe40038006 0xf42e186550b2a 0xc04480110026 0x1eba001c0390002)) (q (w 0x1e3e987d91d46 0x337401481191065 0x4605c80028013 0x2400782af0019) (w 0x400281fd1292 0x3605180030072 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,152),(1,1835200),(2,115),(3,74961887246188415000371217),(4,12886155328),(5,79721975521327),(6,16711680032),(8,2072768),(12,1013423176393293871),(14,123709353574514),(22,2072769),(28,231),(31,98415552807026),(36,442401),(41,155),(45,1286299),(49,12617924778),(55,11946770586),(56,12953559213),(68,704545),(81,46),(85,7600707155339020124207),(87,1458315),(91,188),(98,1540235),(99,1720522),(107,1286294),(108,103908211359792),(110,116560246309013),(129,1458346),(130,142),(145,927826195298467887),(177,9150287701274698194977),(209,94018043199622),(215,95117554827398),(216,99515601338502),(254,16712130674),(259,1116998270368292880),(271,15100747921),(312,124808731189362),(458,69520835334965726346870798),(558,1695883),(690,1135031362455199883),(715,126457662529583),(807,1035907082286850064),(1103,139103322103961),(1151,4464621029226292305958),(1188,1121531562246471833),(1196,136352328261805),(1299,13892788359),(1368,15101173914),(1379,123709622419609),(1556,557138306461838821665126088838),(1617,9298023808193931870364),(1646,1253523),(1781,105562780344367),(1873,4169428079254035619857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2570995 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x4004800b0145 0x6cc4ac8c288017 0x4340578ca301ba 0x740be8123158e) (w 0x14c55880b70032 0xc00080050146 0x3405185970016 0xce2005c0110072)) (q (w 0x6c4037806300b6 0x117401f81a3035e 0x44005800d944e 0x2e0008cdd000a) (w 0x28c05580d90189 0x1b2447f86ce801f 0x1c02008c6d10c9e 0x62c38487071d46))) (q (q (w 0x4600880138112 0x4a00ac21f0001 0x3c1ca810d01ae 0x252427f82af07f2) (w 0x14051849d03fa 0x41403c80890002 0x22400881628027 0x81c15c80068023)) (q (w 0x4406b810d001e 0x12404481050026 0x37ac01c80010012 0x28c001800b002a) (w 0x1c44f800c800f 0x4002800319ba 0x40a003c02d0007 0x337400281a3007e)))) (q (w 0x4029817d021a 0x31c13885648003 0x1c402e805f0206 0x14c05b800102fe) (w 0x18005000e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h91 h95 h97 h109 h111 h114 h117 h120 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2570995 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1052,Z2031,Z3101⟩,⟨Z307,Z1248,Z2250,Z3489⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),Z2488,Z3949⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1780,(R u127 Z2852 127),Z4067⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1113 82),Z2093,(R Z3201 u190 190)⟩,⟨Z342,(R u82 Z1332 82),Z2270,Z3706⟩,⟨(R Z588 u140 140),Z1534,Z2639,Z3993⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),Z2952,Z4101⟩⟩,⟨⟨Z177,Z1167,(R u98 Z2157 98),(R u63 Z3237 63)⟩,⟨Z395,Z1414,(R u109 Z2356 109),(R Z3901 u91 91)⟩,⟨(R u79 Z647 79),(R u63 Z1566 63),(R u117 Z2727 117),Z4022⟩,⟨Z934,(R u117 (R u109 Z1898 109) 117),Z2998,Z4135⟩⟩,⟨⟨(R u65 Z237 65),Z1198,Z2210,(R u63 Z3268 63)⟩,⟨(R u65 Z443 65),Z1457,Z2381,Z3924⟩,⟨(R Z695 u142 142),(R u34 (R u1 Z1666 1) 34),(R u117 Z2787 117),(R Z4044 u91 91)⟩,⟨(R u82 Z997 82),(R Z1983 u167 167),(R u63 Z3036 63),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1063,Z2044,(R Z3119 u128 128)⟩,⟨(R Z321 u15 15),(R Z1285 u91 91),Z2255,Z3517⟩,⟨(R u79 Z539 79),Z1503,(R (R Z2538 u97 97) u114 114),(R Z3957 u120 120)⟩,⟨Z790,Z1790,Z2917,(R Z4075 u120 120)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1120 82),(R u109 Z2102 109),Z3222⟩,⟨(R u79 Z346 79),(R Z1364 u155 155),(R u109 Z2309 109),Z3774⟩,⟨Z595,Z1539,Z2643,Z4000⟩,⟨(R u18 Z896 18),(R u98 Z1839 98),(R Z2960 u125 125),Z4108⟩⟩,⟨⟨Z187,(R Z1179 u95 95),(R u98 Z2163 98),(R u63 Z3241 63)⟩,⟨Z402,Z1437,(R u109 Z2361 109),Z3906⟩,⟨Z652,Z1620,(R u117 Z2733 117),Z4028⟩,⟨Z950,(R u98 Z1936 98),(R Z3015 u114 114),Z4140⟩⟩,⟨⟨Z250,Z1211,(R Z2217 u111 111),(R u63 Z3272 63)⟩,⟨(R u65 Z450 65),(R Z1470 u157 157),Z2435,Z3929⟩,⟨Z705,(R u98 Z1735 98),Z2806,(R Z4049 u91 91)⟩,⟨(R u82 Z1007 82),Z1997,(R u127 Z3050 127),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1070,(R Z2058 u120 120),(R Z3123 u128 128)⟩,⟨(R u79 Z331 79),(R u82 Z1316 82),Z2259,Z3635⟩,⟨Z547,Z1514,(R Z2615 u179 179),Z3981⟩,⟨Z794,(R Z1795 u97 97),(R Z2933 u185 185),Z4079⟩⟩,⟨⟨Z139,Z1141,(R Z2114 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨Z372,Z1395,(R (R u109 Z2324 109) u111 111),Z3865⟩,⟨(R Z613 u80 80),Z1545,Z2647,Z4012⟩,⟨(R u82 Z903 82),(R (R Z1877 u45 45) u53 53),Z2965,Z4113⟩⟩,⟨⟨(R u1 Z207 1),Z1184,(R Z2193 u171 171),(R u63 Z3245 63)⟩,⟨Z406,(R Z1441 u91 91),(R u109 Z2365 109),(R Z3914 u120 120)⟩,⟨(R u109 (R u79 Z657 79) 109),(R Z1631 u160 160),(R u117 Z2745 117),Z4033⟩,⟨Z966,(R u98 Z1943 98),(R u63 Z3019 63),Z4155⟩⟩,⟨⟨Z281,Z1222,(R Z2222 u111 111),Z3318⟩,⟨Z486,Z1479,(R Z2459 u176 176),Z3937⟩,⟨(R Z720 u80 80),Z1746,(R u63 Z2823 63),Z4054⟩,⟨(R u82 Z1011 82),(R Z2006 u111 111),(R Z3068 u91 91),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1103 82),(R Z2063 u120 120),(R (R Z3149 u45 45) u53 53)⟩,⟨(R u79 Z335 79),(R u82 Z1325 82),Z2266,Z3665⟩,⟨Z565,Z1529,Z2623,Z3986⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1824 u164 164),Z2941,Z4091⟩⟩,⟨⟨Z172,(R Z1155 u151 151),(R u98 Z2148 98),(R u63 Z3233 63)⟩,⟨Z382,Z1401,Z2329,Z3895⟩,⟨(R Z617 u80 80),Z1552,Z2682,(R Z4017 u91 91)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u109 Z1887 109),Z2992,(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z1190,Z2199,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128)⟩,⟨(R u65 Z434 65),Z1447,Z2370,Z3918⟩,⟨(R u109 Z663 109),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R u117 Z2751 117) u125 125),(R Z4038 u91 91)⟩,⟨(R u18 Z972 18),Z1958,(R u63 Z3029 63),(R Z4163 u120 120)⟩⟩,⟨⟨Z300,(R Z1234 u120 120),Z2229,Z3328⟩,⟨(R Z509 u66 66),(R (R Z1495 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3943⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1766,(R u127 (R u117 Z2846 117) 127),Z4062⟩,⟨Z1025,Z2011,(R Z3094 u188 188),Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u117 Z1053 117),Z2039,Z3113⟩,⟨Z310,Z1268,Z2252,Z3495⟩,⟨Z528,Z1500,(R Z2511 u53 53),Z3950⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1781,Z2862,Z4068⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1114 82),Z2094,(R Z3203 u190 190)⟩,⟨(R u79 Z343 79),(R u82 Z1334 82),Z2271,Z3756⟩,⟨(R Z590 u140 140),Z1535,Z2640,Z3994⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),Z2954,Z4103⟩⟩,⟨⟨Z184,Z1174,(R u98 Z2158 98),(R u63 Z3238 63)⟩,⟨Z398,Z1432,(R u109 Z2357 109),Z3902⟩,⟨(R u109 (R u79 Z648 79) 109),(R u63 Z1568 63),(R u117 Z2729 117),Z4023⟩,⟨Z935,Z1905,Z3003,(R Z4137 u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z1200,Z2211,(R u63 Z3269 63)⟩,⟨(R u65 Z446 65),Z1464,(R u63 Z2388 63),Z3925⟩,⟨Z702,(R u34 (R u1 Z1668 1) 34),(R u117 Z2788 117),(R (R Z4046 u91 91) u120 120)⟩,⟨(R u82 Z998 82),(R Z1984 u167 167),(R u63 Z3037 63),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u117 Z1064 117),Z2046,(R Z3120 u128 128)⟩,⟨(R u79 Z328 79),Z1288,Z2256,Z3525⟩,⟨Z542,Z1504,(R u34 (R u18 Z2551 18) 34),Z3958⟩,⟨Z791,Z1791,Z2919,Z4076⟩⟩,⟨⟨(R u65 Z128 65),Z1129,(R u109 Z2103 109),Z3223⟩,⟨Z349,(R Z1366 u155 155),(R u109 Z2311 109),Z3823⟩,⟨Z600,Z1540,Z2644,Z4006⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R Z2961 u125 125),(R Z4110 u120 120)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1180 u95 95),Z2170,(R u63 Z3242 63)⟩,⟨(R Z403 u80 80),Z1438,(R u109 Z2362 109),Z3907⟩,⟨(R u109 Z653 109),(R Z1628 u160 160),(R u117 Z2736 117),(R Z4030 u120 120)⟩,⟨Z953,(R u98 Z1937 98),(R Z3016 u114 114),Z4147⟩⟩,⟨⟨Z261,Z1213,(R Z2218 u111 111),(R u63 Z3273 63)⟩,⟨(R u65 Z452 65),(R Z1471 u157 157),Z2446,Z3931⟩,⟨Z716,(R u98 Z1736 98),(R u63 Z2811 63),Z4050⟩,⟨(R u82 Z1008 82),Z2000,(R u127 Z3055 127),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨Z88,Z1076,(R Z2060 u120 120),(R u63 Z3125 63)⟩,⟨Z332,(R u82 Z1319 82),Z2261,Z3637⟩,⟨(R u79 Z551 79),Z1516,(R Z2616 u179 179),Z3982⟩,⟨Z795,(R Z1796 u97 97),(R Z2934 u185 185),Z4081⟩⟩,⟨⟨Z146,(R Z1151 u151 151),(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z377 u136 136),Z1398,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3866⟩,⟨(R Z614 u80 80),Z1546,Z2652,Z4013⟩,⟨(R u82 Z906 82),(R u109 Z1880 109),Z2966,Z4115⟩⟩,⟨⟨(R u1 Z213 1),Z1186,(R Z2195 u171 171),(R u63 Z3246 63)⟩,⟨(R u1 Z417 1),(R Z1442 u91 91),Z2367,Z3915⟩,⟨(R u79 Z658 79),Z1643,(R (R u117 Z2747 117) u125 125),(R Z4034 u91 91)⟩,⟨(R Z967 u91 91),(R u98 Z1944 98),(R u63 Z3023 63),Z4156⟩⟩,⟨⟨Z287,Z1225,Z2223,Z3319⟩,⟨Z491,Z1481,(R Z2460 u176 176),Z3938⟩,⟨(R Z721 u80 80),Z1751,(R u63 Z2824 63),Z4056⟩,⟨(R u82 Z1012 82),(R Z2008 u111 111),Z3071,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),(R u82 Z1107 82),Z2064,Z3177⟩,⟨Z336,(R u82 Z1328 82),Z2267,Z3670⟩,⟨Z571,Z1530,Z2634,Z3988⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z2942,(R Z4095 u120 120)⟩⟩,⟨⟨Z173,Z1156,(R u98 Z2151 98),(R u63 Z3234 63)⟩,⟨Z383,Z1403,Z2341,Z3896⟩,⟨Z618,(R u63 Z1557 63),Z2693,Z4018⟩,⟨Z917,(R u117 (R u109 Z1892 109) 117),Z2994,Z4121⟩⟩,⟨⟨(R u65 Z231 65),Z1191,Z2200,(R u63 Z3265 63)⟩,⟨(R u65 Z437 65),Z1452,Z2371,Z3921⟩,⟨(R u109 Z664 109),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R u117 Z2752 117) u125 125),(R Z4039 u91 91)⟩,⟨(R u18 Z973 18),(R Z1979 u167 167),(R u63 Z3030 63),(R Z4164 u120 120)⟩⟩,⟨⟨Z303,Z1235,Z2230,Z3388⟩,⟨(R Z510 u66 66),(R (R Z1496 u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3944 u91 91)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1777,(R u127 (R u117 Z2847 117) 127),Z4063⟩,⟨Z1037,Z2019,(R Z3096 u188 188),Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u117 Z1058 117),Z2041,Z3117⟩,⟨Z316,Z1280,Z2253,Z3496⟩,⟨Z532,Z1501,(R Z2513 u53 53),Z3952⟩,⟨Z788,Z1782,Z2869,Z4070⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1115 82),(R u109 Z2096 109),Z3220⟩,⟨(R u79 Z344 79),Z1343,Z2273,Z3765⟩,⟨Z593,Z1536,Z2641,Z3995⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),Z2958,Z4105⟩⟩,⟨⟨Z185,(R Z1176 u95 95),(R u98 Z2160 98),(R u63 Z3239 63)⟩,⟨(R Z400 u80 80),Z1433,(R u109 Z2358 109),Z3903⟩,⟨Z650,(R u63 Z1571 63),(R u117 Z2730 117),Z4025⟩,⟨Z940,(R u34 Z1910 34),Z3004,Z4138⟩⟩,⟨⟨(R u65 Z239 65),Z1202,Z2212,(R u63 Z3270 63)⟩,⟨(R u65 Z447 65),Z1465,(R u63 Z2390 63),Z3926⟩,⟨Z703,(R u34 (R u1 Z1669 1) 34),(R u117 Z2789 117),(R Z4047 u91 91)⟩,⟨(R u82 Z999 82),Z1988,(R u127 Z3045 127),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u117 Z1065 117),Z2052,Z3121⟩,⟨Z329,(R u18 Z1299 18),Z2257,Z3613⟩,⟨(R u79 Z543 79),Z1508,(R u34 (R u18 Z2561 18) 34),Z3959⟩,⟨Z792,Z1792,Z2929,Z4077⟩⟩,⟨⟨(R u65 Z129 65),Z1130,Z2106,(R (R Z3224 u125 125) u128 128)⟩,⟨Z353,(R Z1367 u155 155),(R u109 Z2320 109),Z3849⟩,⟨Z607,Z1541,Z2645,(R Z4010 u120 120)⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),(R Z2963 u125 125),Z4111⟩⟩,⟨⟨(R Z191 u66 66),(R Z1181 u95 95),Z2183,(R u63 Z3243 63)⟩,⟨(R Z404 u80 80),Z1439,(R u109 Z2363 109),Z3909⟩,⟨(R u109 Z654 109),(R Z1629 u160 160),(R u117 Z2738 117),Z4031⟩,⟨Z962,(R u98 Z1938 98),(R Z3017 u114 114),Z4149⟩⟩,⟨⟨Z262,Z1214,(R Z2219 u111 111),(R u63 Z3274 63)⟩,⟨Z460,(R Z1473 u157 157),(R Z2456 u176 176),Z3934⟩,⟨(R Z718 u80 80),(R u98 Z1739 98),(R u63 Z2814 63),Z4051⟩,⟨(R u82 Z1009 82),Z2003,(R u127 Z3056 127),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1081 18),(R Z2061 u120 120),(R u63 Z3128 63)⟩,⟨Z333,(R u82 Z1322 82),Z2262,Z3639⟩,⟨(R u79 Z556 79),Z1527,(R Z2619 u179 179),(R Z3983 u91 91)⟩,⟨Z796,(R Z1798 u97 97),(R Z2935 u185 185),Z4085⟩⟩,⟨⟨Z158,(R Z1153 u151 151),(R u34 Z2128 34),(R Z3229 u128 128)⟩,⟨(R Z378 u136 136),Z1399,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3868⟩,⟨Z615,Z1547,Z2656,Z4014⟩,⟨(R u82 Z907 82),(R u117 Z1881 117),Z2969,Z4116⟩⟩,⟨⟨(R u65 Z221 65),Z1187,(R Z2196 u171 171),(R (R u63 Z3247 63) u191 191)⟩,⟨(R u1 Z421 1),(R Z1443 u91 91),Z2368,Z3916⟩,⟨(R u109 (R u79 Z659 79) 109),(R (R Z1654 u95 95) u128 128),(R (R u117 Z2748 117) u125 125),(R Z4035 u91 91)⟩,⟨(R Z969 u91 91),(R u98 Z1948 98),(R u63 Z3024 63),Z4157⟩⟩,⟨⟨(R Z296 u66 66),(R Z1230 u120 120),Z2224,Z3325⟩,⟨Z497,Z1490,(R Z2461 u176 176),Z3939⟩,⟨(R Z723 u80 80),Z1763,(R u63 Z2826 63),Z4059⟩,⟨Z1021,(R Z2009 u111 111),(R Z3092 u188 188),Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1108 82),(R Z2089 u45 45),(R Z3198 u190 190)⟩,⟨(R u79 Z340 79),(R u82 Z1329 82),Z2268,Z3699⟩,⟨Z572,Z1532,Z2635,Z3989⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2946,Z4097⟩⟩,⟨⟨Z175,Z1158,(R u98 Z2152 98),(R u63 Z3235 63)⟩,⟨Z385,Z1404,Z2343,Z3899⟩,⟨(R u79 Z645 79),(R u63 Z1560 63),(R (R Z2696 u114 114) u120 120),Z4019⟩,⟨Z922,(R u109 Z1893 109),Z2995,Z4122⟩⟩,⟨⟨(R u65 Z232 65),Z1192,Z2204,(R u63 Z3266 63)⟩,⟨(R u65 Z440 65),Z1454,Z2374,Z3922⟩,⟨Z680,(R (R Z1658 u80 80) u128 128),Z2753,(R Z4041 u91 91)⟩,⟨(R u18 Z983 18),(R Z1981 u167 167),(R u63 Z3031 63),Z4165⟩⟩,⟨⟨Z304,Z1236,Z2233,Z3422⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3945⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1778,(R u127 Z2849 127),Z4064⟩,⟨(R Z1048 u53 53),Z2020,Z3099,(R Z1048 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z1059 117),Z2042,(R Z3118 u128 128)⟩,⟨Z319,(R Z1282 u91 91),Z2254,Z3500⟩,⟨(R Z534 u15 15),Z1502,(R u117 Z2525 117),Z3955⟩,⟨Z789,Z1789,Z2912,Z4073⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1119 82),(R u109 Z2097 109),Z3221⟩,⟨Z345,(R Z1363 u155 155),(R u109 Z2307 109),Z3773⟩,⟨Z594,Z1538,Z2642,Z3996⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),(R Z2959 u125 125),Z4106⟩⟩,⟨⟨Z186,(R Z1177 u95 95),(R u98 Z2161 98),(R u63 Z3240 63)⟩,⟨(R Z401 u80 80),Z1436,(R u109 Z2359 109),Z3904⟩,⟨(R u109 Z651 109),Z1606,(R u117 Z2732 117),Z4026⟩,⟨Z949,(R u98 Z1932 98),(R Z3013 u114 114),Z4139⟩⟩,⟨⟨Z249,Z1210,Z2216,(R u63 Z3271 63)⟩,⟨(R u65 Z449 65),(R Z1469 u157 157),(R u63 Z2399 63),Z3928⟩,⟨Z704,(R u34 (R Z1729 u2 2) 34),(R (R Z2805 u114 114) u120 120),(R Z4048 u91 91)⟩,⟨(R u82 Z1000 82),Z1994,(R u127 Z3049 127),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u117 Z1069 117),Z2055,(R Z3122 u128 128)⟩,⟨Z330,(R u18 Z1306 18),Z2258,Z3632⟩,⟨(R u79 Z545 79),Z1510,Z2594,Z3960⟩,⟨Z793,(R Z1794 u97 97),Z2932,Z4078⟩⟩,⟨⟨(R u65 Z130 65),Z1136,(R u109 Z2109 109),(R (R Z3225 u125 125) u128 128)⟩,⟨Z354,Z1394,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3854⟩,⟨(R Z612 u80 80),Z1542,Z2646,Z4011⟩,⟨(R u82 Z902 82),Z1852,(R Z2964 u125 125),Z4112⟩⟩,⟨⟨Z194,Z1182,(R Z2191 u171 171),(R u63 Z3244 63)⟩,⟨(R Z405 u80 80),Z1440,(R u109 Z2364 109),Z3912⟩,⟨(R u79 Z656 79),(R Z1630 u160 160),(R u117 Z2742 117),Z4032⟩,⟨(R Z964 u91 91),(R u98 Z1942 98),Z3018,(R Z4154 u120 120)⟩⟩,⟨⟨Z275,Z1216,(R Z2221 u111 111),Z3317⟩,⟨Z472,Z1478,(R Z2458 u176 176),(R Z3936 u120 120)⟩,⟨(R Z719 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2815 63),Z4053⟩,⟨(R u82 Z1010 82),(R Z2005 u111 111),(R u127 Z3061 127),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1087 18),(R Z2062 u120 120),(R u63 Z3137 63)⟩,⟨(R u79 Z334 79),(R u82 Z1323 82),Z2265,Z3661⟩,⟨(R Z562 u91 91),Z1528,(R Z2620 u179 179),(R Z3984 u91 91)⟩,⟨Z797,Z1799,(R Z2938 u185 185),Z4087⟩⟩,⟨⟨Z159,(R Z1154 u151 151),(R u98 Z2145 98),(R u63 Z3232 63)⟩,⟨(R Z379 u136 136),Z1400,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3872⟩,⟨(R Z616 u80 80),Z1551,Z2681,Z4016⟩,⟨(R u82 Z910 82),(R u117 (R u109 Z1886 109) 117),Z2991,Z4118⟩⟩,⟨⟨(R u65 Z225 65),Z1188,Z2198,(R u127 Z3257 127)⟩,⟨(R u1 Z424 1),(R Z1444 u91 91),Z2369,Z3917⟩,⟨(R u109 (R u79 Z660 79) 109),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R u117 Z2750 117) u125 125),(R Z4036 u91 91)⟩,⟨Z970,(R u98 Z1949 98),(R u63 Z3025 63),(R Z4162 u120 120)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1231 u120 120),Z2228,Z3327⟩,⟨Z498,(R Z1494 u95 95),Z2472,Z3942⟩,⟨(R u79 Z761 79),Z1765,(R u127 (R u117 Z2843 117) 127),(R Z4061 u120 120)⟩,⟨Z1023,(R Z2010 u111 111),(R Z3093 u188 188),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1109 82),(R u109 Z2091 109),(R Z3200 u190 190)⟩,⟨(R u79 Z341 79),(R u82 Z1331 82),Z2269,Z3703⟩,⟨(R Z587 u140 140),Z1533,Z2636,Z3991⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2948,Z4099⟩⟩,⟨⟨Z176,Z1165,(R u98 Z2154 98),(R u63 Z3236 63)⟩,⟨Z386,Z1413,Z2345,Z3900⟩,⟨(R u79 Z646 79),(R u63 Z1562 63),(R (R Z2699 u114 114) u120 120),Z4020⟩,⟨Z926,(R u117 Z1894 117),Z2997,Z4123⟩⟩,⟨⟨(R u65 Z233 65),Z1197,Z2206,(R u63 Z3267 63)⟩,⟨(R u65 Z441 65),Z1456,Z2375,(R Z3923 u91 91)⟩,⟨(R Z692 u142 142),(R u34 (R u1 Z1663 1) 34),Z2767,(R Z4042 u91 91)⟩,⟨(R u18 Z985 18),(R Z1982 u167 167),(R u63 Z3035 63),Z4166⟩⟩,⟨⟨Z306,Z1247,Z2242,Z3488⟩,⟨Z515,(R Z1498 u125 125),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3946⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1779,(R u127 Z2850 127),Z4065⟩,⟨Z1051,Z2021,Z3100,Z1051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
