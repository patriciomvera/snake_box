import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s390224 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 581699) (lf 3293509) (lf 9518817198302440800262)) (node (lf 10403111059) (lf 113813011087502) (lf 12886081552) (lf 10403111059)) (node (lf 15101075615) (lf 1810635) (lf 15436464230) (lf 15101075615)) (node (lf 1450033) (lf 130307430383788) (lf 1450033) (lf 1450033))) (node (node (lf 7305658333200028598407) (lf 98531217821732469624815622) (lf 3473751) (lf 7305658333200028598407)) (node (lf 1252047976952643590) (lf 8855446076609772716176) (lf 126454038577176) (lf 1252047976952643590)) (node (lf 1482921) (lf 15101305041) (lf 13825998926) (lf 1482921)) (node (lf 100617462112403) (lf 991349) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 7453250302387237781643) (lf 15638143177) (lf 3359083) (lf 7453250302387237781643)) (node (lf 10330573011789929414664) (lf 16443482325) (lf 1573022) (lf 10330573011789929414664)) (node (lf 7046766631) (lf 1612345848116068390) (lf 131955220676686) (lf 7046766631)) (node (lf 101167352135830) (lf 136905574121656) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 113811198828687) (lf 7315496973) (lf 3449251) (lf 113811198828687)) (node (lf 10478164998020038606868) (lf 66526426882073) (lf 1573027) (lf 10478164998020038606868)) (node (lf 11879686315) (lf 136905372803241) (lf 15435907174) (lf 11879686315)) (node (lf 136902151184565) (lf 3514795) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 1204363) (lf 630857) (lf 3490121) (lf 1204363)) (node (lf 14161240211) (lf 53331750412305) (lf 15369109520) (lf 14161240211)) (node (lf 15101075609) (lf 120960373571738) (lf 1573046) (lf 15101075609)) (node (lf 106114751783085) (lf 1657386792527724592) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 900812294115631238) (lf 127007486173319) (lf 3408225) (lf 900812294115631238)) (node (lf 118209782161559) (lf 12470386349580669698066) (lf 11678220316) (lf 118209782161559)) (node (lf 1026919682631073954) (lf 106993846205060452603936802) (lf 1876160) (lf 1026919682631073954)) (node (lf 12416622771) (lf 8121131061) (lf 12416622771) (lf 12416622771))) (node (node (lf 918820095555379338) (lf 58829174300683) (lf 3375473) (lf 918820095555379338)) (node (lf 12416393367) (lf 1540279456911474758) (lf 15033679968) (lf 12416393367)) (node (lf 12416524455) (lf 127558852591782) (lf 14362165334) (lf 12416524455)) (node (lf 66524279119897) (lf 208914994790460) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 44533509398537) (lf 14027432077) (lf 3375485) (lf 44533509398537)) (node (lf 10671579279) (lf 123709622509781) (lf 15033720928) (lf 10671579279)) (node (lf 15906250925) (lf 59930565173323) (lf 15906250925) (lf 15906250925)) (node (lf 417835) (lf 3522845) (lf 417835) (lf 417835)))) (node (node (node (lf 1543626759) (lf 1745101) (lf 3440975) (lf 1543626759)) (node (lf 29139004497941) (lf 123709085573325) (lf 85772107743256) (lf 29139004497941)) (node (lf 811043) (lf 6510321693) (lf 15033876576) (lf 811043)) (node (lf 97318524493969) (lf 132506990739632) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 9597722763) (lf 1646665) (lf 3514795) (lf 9597722763)) (node (lf 100615985488007) (lf 117661972979858) (lf 117658213859356) (lf 100615985488007)) (node (lf 127005338443943) (lf 958565) (lf 16644571256) (lf 127005338443943)) (node (lf 16443187381) (lf 1693419988130267224) (lf 16443187381) (lf 16443187381))) (node (node (lf 43431850270727) (lf 13758980235) (lf 3482023) (lf 43431850270727)) (node (lf 1269787) (lf 118211661586583) (lf 1294442) (lf 1269787)) (node (lf 15637815465) (lf 62129454243913) (lf 15369764960) (lf 15637815465)) (node (lf 101717107974297) (lf 3187075) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 14026940559) (lf 1504246261309063238) (lf 3473789) (lf 14026940559)) (node (lf 10671595673) (lf 136903762043081) (lf 1491118) (lf 10671595673)) (node (lf 97318524510351) (lf 1941613) (lf 97318524510351) (lf 97318524510351)) (node (lf 106115557138589) (lf 3326245) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 13355835527) (lf 56630151028807) (lf 3277139) (lf 13355835527)) (node (lf 954862087519273109) (lf 132506252353741) (lf 12215058456) (lf 954862087519273109)) (node (lf 1859747) (lf 1843297) (lf 1491050) (lf 1859747)) (node (lf 132503030849681) (lf 203417436569682) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 13624270987) (lf 15638012103) (lf 3408231) (lf 13624270987)) (node (lf 7895918115861830975622) (lf 16443416787) (lf 1294371) (lf 7895918115861830975622)) (node (lf 127005338427527) (lf 2007269) (lf 123159127523406) (lf 127005338427527)) (node (lf 101717107859607) (lf 136905641238745) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 113811198697611) (lf 7315497035) (lf 3473779) (lf 113811198697611)) (node (lf 10671579275) (lf 118211594469526) (lf 1425571) (lf 10671579275)) (node (lf 94569476931722) (lf 136905372803303) (lf 136354475212896) (lf 94569476931722)) (node (lf 136902151184567) (lf 3326211) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 5570224147) (lf 114912858267791) (lf 85771570872336) (lf 5570224147)) (node (lf 12953313433) (lf 8265118743802991411352) (lf 14362722390) (lf 12953313433)) (node (lf 96768768688294) (lf 7315742765) (lf 96768768688294) (lf 96768768688294)) (node (lf 103915929829532) (lf 3350935) (lf 103915929829532) (lf 103915929829532))))) (node (node (node (node (lf 1138823) (lf 614467) (lf 3342661) (lf 1138823)) (node (lf 12013723795) (lf 1712209) (lf 113259361976336) (lf 12013723795)) (node (lf 12953297049) (lf 1810587) (lf 1425514) (lf 12953297049)) (node (lf 62125695672337) (lf 1974385) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 13745036271623) (lf 118211393167559) (lf 3490135) (lf 13745036271623)) (node (lf 87421443301523) (lf 1728595) (lf 10201415704) (lf 87421443301523)) (node (lf 1482925) (lf 15101272273) (lf 14362869846) (lf 1482925)) (node (lf 98968060313746) (lf 8121131093) (lf 98968060313746) (lf 98968060313746))) (node (node (lf 15944059559947) (lf 15638012041) (lf 3391851) (lf 15944059559947)) (node (lf 10330573028832560988180) (lf 16443416725) (lf 1294403) (lf 10330573028832560988180)) (node (lf 3825606697) (lf 1612345298024710182) (lf 136353267253326) (lf 3825606697)) (node (lf 101167352037526) (lf 136905573990584) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 7600770206283894702214) (lf 15906480331) (lf 3506553) (lf 7600770206283894702214)) (node (lf 10478164998020038606860) (lf 53332287332377) (lf 14362001443) (lf 10478164998020038606860)) (node (lf 12684992683) (lf 8855486620552901755048) (lf 131956831289446) (lf 12684992683)) (node (lf 136902151184553) (lf 3522833) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 1335435) (lf 11953940565911115726914) (lf 3342667) (lf 1335435)) (node (lf 14161436819) (lf 62127843434513) (lf 126453501706256) (lf 14161436819)) (node (lf 15101075601) (lf 1810525) (lf 1491011) (lf 15101075601)) (node (lf 97318524526737) (lf 1657386792259289136) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 900812294652502150) (lf 963883583378350214) (lf 3440993) (lf 900812294652502150)) (node (lf 100615985488019) (lf 14430150867) (lf 12215091228) (lf 100615985488019)) (node (lf 1368103) (lf 15302680738) (lf 15436611686) (lf 1368103)) (node (lf 12685058227) (lf 136905641074869) (lf 12685058227) (lf 12685058227))) (node (node (lf 918828892453732493) (lf 12175328511995280900106) (lf 3408241) (lf 918828892453732493)) (node (lf 12416393365) (lf 1540279456911474710) (lf 1294437) (lf 12416393365)) (node (lf 11342766217) (lf 127008761233574) (lf 131955757547606) (lf 11342766217)) (node (lf 66524279021593) (lf 208914994659388) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 10035389073414974177288) (lf 15906611405) (lf 3391869) (lf 10035389073414974177288)) (node (lf 10671546511) (lf 119311441764505) (lf 15436374118) (lf 10671546511)) (node (lf 15906349229) (lf 1630362445917470794) (lf 15906349229) (lf 15906349229)) (node (lf 1548349) (lf 3178789) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11208302727) (lf 125358554317000) (lf 3457359) (lf 11208302727)) (node (lf 46731190542357) (lf 132505178595533) (lf 10604445720) (lf 46731190542357)) (node (lf 1368227) (lf 6241820701) (lf 1491045) (lf 1368227)) (node (lf 132503030849705) (lf 132506990543024) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 11476770955) (lf 99135754527527676485877768) (lf 3539297) (lf 11476770955)) (node (lf 118208171532423) (lf 102762974726248130400632852) (lf 123155772080156) (lf 118208171532423)) (node (lf 127005875314855) (lf 1876195) (lf 14362001475) (lf 127005875314855)) (node (lf 16443220149) (lf 1693419988130267192) (lf 16443220149) (lf 16443220149))) (node (node (lf 96217938927759) (lf 13893197963) (lf 3506545) (lf 96217938927759)) (node (lf 1946378259) (lf 118761685926086) (lf 16107421808) (lf 1946378259)) (node (lf 15637881001) (lf 57731273269289) (lf 126458870415456) (lf 15637881001)) (node (lf 136901614297269) (lf 3195139) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 14027202705) (lf 1504246261309063182) (lf 3506557) (lf 14027202705)) (node (lf 12953313437) (lf 119311441666201) (lf 1573038) (lf 12953313437)) (node (lf 97318524477583) (lf 7584194667) (lf 97318524477583) (lf 97318524477583)) (node (lf 106115557073053) (lf 3211559) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 11208417415) (lf 56630687948871) (lf 3391829) (lf 11208417415)) (node (lf 1237015) (lf 132506252353737) (lf 12886147096) (lf 1237015)) (node (lf 10773348927599370633250) (lf 193520556802136) (lf 16107618416) (lf 10773348927599370633250)) (node (lf 132504104607917) (lf 203417436569650) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 11476885643) (lf 13490512009) (lf 3424615) (lf 11476885643)) (node (lf 7896026202252887867526) (lf 14295916693) (lf 1335454) (lf 7896026202252887867526)) (node (lf 8486285992611741450374) (lf 1892455) (lf 15369617486) (lf 8486285992611741450374)) (node (lf 100617327796375) (lf 136905641238713) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 96217938911367) (lf 5167996941) (lf 3375481) (lf 96217938911367)) (node (lf 711654513434574986) (lf 1777753) (lf 1490979) (lf 711654513434574986)) (node (lf 95668988559498) (lf 136904835915977) (lf 15436914790) (lf 95668988559498)) (node (lf 101717107875993) (lf 3350935) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 5570453523) (lf 114363102478534) (lf 10604380176) (lf 5570453523)) (node (lf 15100797081) (lf 9150593986187708924056) (lf 15033811040) (lf 15100797081)) (node (lf 96768768688270) (lf 7584194637) (lf 96768768688270) (lf 96768768688270)) (node (lf 12953559225) (lf 3547567) (lf 12953559225) (lf 12953559225))))) (node (node (node (node (lf 1204359) (lf 680003) (lf 3162439) (lf 1204359)) (node (lf 14161207443) (lf 62127843434573) (lf 117657408552976) (lf 14161207443)) (node (lf 15101075613) (lf 1728667) (lf 16107552880) (lf 15101075613)) (node (lf 62125695639569) (lf 1657386792527921232) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 22541666230281) (lf 127008023060679) (lf 3318163) (lf 22541666230281)) (node (lf 100615985504407) (lf 5839167571) (lf 136349643374616) (lf 100615985504407)) (node (lf 1876141) (lf 123709823844560) (lf 15033958496) (lf 1876141)) (node (lf 1482805) (lf 958549) (lf 1482805) (lf 1482805))) (node (node (lf 24740957921293) (lf 1663051) (lf 3457387) (lf 24740957921293)) (node (lf 10330573028832560971784) (lf 9003002018649834406036) (lf 13825720398) (lf 10330573028832560971784)) (node (lf 7046897705) (lf 128108608413863) (lf 123159664394326) (lf 7046897705)) (node (lf 100617260679318) (lf 136904768684216) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 7600842263877932630150) (lf 14832771277) (lf 3187075) (lf 7600842263877932630150)) (node (lf 10478164998020038557708) (lf 53332287234073) (lf 14362632278) (lf 10478164998020038557708)) (node (lf 15906218155) (lf 9150634525732254580904) (lf 136354877866086) (lf 15906218155)) (node (lf 9150449853405299277976) (lf 3277079) (lf 9150449853405299277976) (lf 9150449853405299277976)))) (node (node (node (lf 1335443) (lf 1679561) (lf 3359055) (lf 1335443)) (node (lf 7748434236364146507923) (lf 62127843385361) (lf 131951059927056) (lf 7748434236364146507923)) (node (lf 1008893188419813520) (lf 53332555767837) (lf 13825917006) (lf 1008893188419813520)) (node (lf 132503030849709) (lf 132506789224625) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 1138699) (lf 1035941177416278150) (lf 3473761) (lf 1138699)) (node (lf 118208171532435) (lf 118211795902611) (lf 12886179868) (lf 118208171532435)) (node (lf 1324080283297005574) (lf 827491) (lf 1572970) (lf 1324080283297005574)) (node (lf 12148170901) (lf 134705476960436) (lf 12148170901) (lf 12148170901))) (node (node (lf 1171471) (lf 13893214411) (lf 3441009) (lf 1171471)) (node (lf 12416393353) (lf 1540279456911376406) (lf 1876126) (lf 12416393353)) (node (lf 15637749927) (lf 1908841) (lf 136353804124246) (lf 15637749927)) (node (lf 1405154423310975000) (lf 208914457788476) (lf 1405154423310975000) (lf 1405154423310975000))) (node (node (lf 10035389090457605750792) (lf 14832738445) (lf 3416479) (lf 10035389090457605750792)) (node (lf 87421577519247) (lf 123709622509769) (lf 16107462768) (lf 87421577519247)) (node (lf 8707709976289488486540) (lf 1630362445917470762) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 4094074909) (lf 3195173) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 10134610055) (lf 1630279) (lf 3490127) (lf 10134610055)) (node (lf 954848893111279762) (lf 132505178595529) (lf 10939990040) (lf 954848893111279762)) (node (lf 1400995) (lf 15101305045) (lf 1876150) (lf 1400995)) (node (lf 106114751783057) (lf 132506722107568) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 10403045515) (lf 14027399367) (lf 3309923) (lf 10403045515)) (node (lf 118209782210711) (lf 14564368595) (lf 126454307012636) (lf 118209782210711)) (node (lf 100617059360903) (lf 1908965) (lf 15033172035) (lf 100617059360903)) (node (lf 9002857885867424759956) (lf 1693419988130136120) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 96217938911371) (lf 113263389532298) (lf 3359091) (lf 96217938911371)) (node (lf 10537361547) (lf 118761685926038) (lf 16644292728) (lf 10537361547)) (node (lf 1400875) (lf 66528037642313) (lf 15033253984) (lf 1400875)) (node (lf 106115288719529) (lf 3260675) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 7674638247921714299016) (lf 1504246261309030414) (lf 3539325) (lf 7674638247921714299016)) (node (lf 15100797085) (lf 136904298930389) (lf 1425475) (lf 15100797085)) (node (lf 96218744414351) (lf 62129722712109) (lf 96218744414351) (lf 96218744414351)) (node (lf 105565801316508) (lf 3211569) (lf 105565801316508) (lf 105565801316508)))) (node (node (node (lf 13355901063) (lf 47834057990151) (lf 3359063) (lf 13355901063)) (node (lf 47830433718291) (lf 8265082710607389065360) (lf 117657945423896) (lf 47830433718291)) (node (lf 1482915) (lf 193520556802128) (lf 16644489336) (lf 1482915)) (node (lf 8855301943827363070096) (lf 203416228479026) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 13624369291) (lf 14564335817) (lf 3457383) (lf 13624369291)) (node (lf 13745439023113) (lf 14832836821) (lf 1425566) (lf 13745439023113)) (node (lf 8486322021408760414342) (lf 1612345848116297798) (lf 126457662455886) (lf 8486322021408760414342)) (node (lf 828762948696850582) (lf 136904835801273) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 113810124955783) (lf 6241787981) (lf 3408249) (lf 113810124955783)) (node (lf 10478020865789331144716) (lf 66526963769431) (lf 1491107) (lf 10478020865789331144716)) (node (lf 7315267629) (lf 136904835915945) (lf 16108003440) (lf 7315267629)) (node (lf 136901614297257) (lf 3449251) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 10403094675) (lf 114363102478478) (lf 11678122000) (lf 10403094675)) (node (lf 12953313425) (lf 1810643) (lf 1425509) (lf 12953313425)) (node (lf 96768768655502) (lf 7584194605) (lf 96768768655502) (lf 96768768655502)) (node (lf 12953526449) (lf 3178821) (lf 12953526449) (lf 12953526449))))) (node (node (node (node (lf 1335431) (lf 811075) (lf 3424585) (lf 1335431)) (node (lf 12013756563) (lf 62128917192783) (lf 123154966773776) (lf 12013756563)) (node (lf 12953264273) (lf 1663131) (lf 16644423800) (lf 12953264273)) (node (lf 1369121227708629008) (lf 1657386792527921200) (lf 1369121227708629008) (lf 1369121227708629008))) (node (node (lf 40133852274697) (lf 127008023109831) (lf 3375457) (lf 40133852274697)) (node (lf 118208171548823) (lf 5839151123) (lf 10604478492) (lf 118208171548823)) (node (lf 1876149) (lf 7181492323) (lf 1572965) (lf 1876149)) (node (lf 7852204085) (lf 8121131093) (lf 7852204085) (lf 7852204085))) (node (node (lf 42333143965709) (lf 58829174317131) (lf 3285391) (lf 42333143965709)) (node (lf 10268893321) (lf 1761367) (lf 14362591318) (lf 10268893321)) (node (lf 11879653543) (lf 127558852821158) (lf 126458199326806) (lf 11879653543)) (node (lf 1515577) (lf 208914994790492) (lf 1515577) (lf 1515577))) (node (node (lf 9346855575561) (lf 15906513101) (lf 3219847) (lf 9346855575561)) (node (lf 10671579287) (lf 66526963769369) (lf 15033172003) (lf 10671579287)) (node (lf 12685025453) (lf 9150666052578913616040) (lf 12685025453) (lf 12685025453)) (node (lf 499763) (lf 3522841) (lf 499763) (lf 499763)))) (node (node (node (lf 89070240874630) (lf 1745097) (lf 3408207) (lf 89070240874630)) (node (lf 15944596496403) (lf 62128917192721) (lf 136349106503696) (lf 15944596496403)) (node (lf 319523) (lf 53332555702301) (lf 14362787926) (lf 319523)) (node (lf 106114751783081) (lf 132506990739664) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 5033287691) (lf 1035945575462789254) (lf 3490145) (lf 5033287691)) (node (lf 118209782145171) (lf 14430134419) (lf 113260167282716) (lf 118209782145171)) (node (lf 100617059377319) (lf 893029) (lf 16107700336) (lf 100617059377319)) (node (lf 16443154611) (lf 2039929) (lf 16443154611) (lf 16443154611))) (node (node (lf 43431850270731) (lf 113813212455051) (lf 3457393) (lf 43431850270731)) (node (lf 7969822186296669536392) (lf 119311441649815) (lf 15436333158) (lf 7969822186296669536392)) (node (lf 12416589993) (lf 66528037642343) (lf 15033213024) (lf 12416589993)) (node (lf 106115288719541) (lf 3162371) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 10035389090457605734408) (lf 1695823) (lf 3441021) (lf 10035389090457605734408)) (node (lf 87421510402190) (lf 136904298930391) (lf 16644333688) (lf 87421510402190)) (node (lf 97318524510375) (lf 1630361895557480490) (lf 97318524510375) (lf 97318524510375)) (node (lf 499741) (lf 3309861) (lf 499741) (lf 499741)))) (node (node (node (lf 11208351879) (lf 47834058006599) (lf 3539279) (lf 11208351879)) (node (lf 954862087519248530) (lf 132506252353743) (lf 11678187544) (lf 954862087519248530)) (node (lf 1466531) (lf 15101305037) (lf 15436529766) (lf 1466531)) (node (lf 132504104607919) (lf 7852548179) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 11476787339) (lf 14564270279) (lf 3359079) (lf 11476787339)) (node (lf 118209782145159) (lf 14832804051) (lf 136349911810076) (lf 118209782145159)) (node (lf 127005875364007) (lf 1941733) (lf 117661569302606) (lf 127005875364007)) (node (lf 101717107957927) (lf 1693419987324829752) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 113810124955787) (lf 6241755211) (lf 3391859) (lf 113810124955787)) (node (lf 10671579283) (lf 118761685827734) (lf 1425443) (lf 10671579283)) (node (lf 96218878664843) (lf 66528037642281) (lf 131956428636256) (lf 96218878664843)) (node (lf 106115288719513) (lf 3293443) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1204243) (lf 114912858300615) (lf 3383707) (lf 1204243)) (node (lf 10671562897) (lf 136904298930377) (lf 13825851470) (lf 10671562897)) (node (lf 792729753094504590) (lf 7315742797) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 105565801250972) (lf 3211577) (lf 105565801250972) (lf 105565801250972)))) (node (node (node (lf 13356032135) (lf 56630151012359) (lf 3424599) (lf 13356032135)) (node (lf 47830433718279) (lf 8855378520966094717072) (lf 123155503644696) (lf 47830433718279)) (node (lf 1417385) (lf 193520556769360) (lf 1572931) (lf 1417385)) (node (lf 1466419) (lf 2007157) (lf 1466419) (lf 1466419))) (node (node (lf 13624500363) (lf 15638077641) (lf 3506535) (lf 13624500363)) (node (lf 31337759301641) (lf 16443449557) (lf 1491102) (lf 31337759301641)) (node (lf 3825541159) (lf 1612345848116297766) (lf 13825294414) (lf 3825541159)) (node (lf 101167352135846) (lf 136905574121688) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 113811198697607) (lf 7315628109) (lf 3424633) (lf 113811198697607)) (node (lf 10478164980977407000588) (lf 53332287348761) (lf 1572899) (lf 10478164980977407000588)) (node (lf 7315365933) (lf 136905372803273) (lf 16644874360) (lf 7315365933)) (node (lf 136901614297241) (lf 3482023) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 12013707411) (lf 114363102445710) (lf 12214992912) (lf 12013707411)) (node (lf 15100797073) (lf 14832787611) (lf 1876142) (lf 15100797073)) (node (lf 96218677297294) (lf 132507057627309) (lf 96218677297294) (lf 96218677297294)) (node (lf 106115490054320) (lf 3260741) (lf 106115490054320) (lf 106115490054320))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159e10082070679 0x15a60878111067d 0x9f22b5c23d0425 0x10da2b6c281046a) (w 0xd3c2ac456f88ee 0x118422f45718aa6 0x117c230844c8ae7 0xbea2bbc38b0aeb)) (q (w 0xbcc109423d847a 0x117c230842a85e7 0xed42bdc31f0af3 0x15fe1a783b08afb) (w 0x10f22c0c56f08b5 0x160e1a1843d87be 0x15fa2c2c4770891 0xa3c18f45778aee))) (q (q (w 0x162605a80ee8b0f 0x162e1ca82670721 0x10da009c0130055 0x15d41c3402b8b0a) (w 0x16160c68390886f 0x10a22c6c3590721 0xc742c7c46b08da 0x1396272800e8b23)) (q (w 0x164e27880610a19 0x10ba2cac41d0599 0x114420945978862 0x105621884148827) (w 0x3a270c4e1001d 0xf6c20144e989d2 0x14822ccc3f10416 0xbac179459b84a6)))) (q (q (q (w 0xbce09b817885d7 0x167629c806109f5 0x107220fc461083d 0x1374007441d88ee) (w 0x167e20f841089bb 0x109a2d0c275059a 0x11b423545a3883a 0x169e03080ee8b4b)) (q (w 0xf861f0842f0639 0x82a2d4c1890251 0xf6c1f845ab87fa 0x63c2d443db8236) (w 0x16a615782d487e3 0x16b608981170389 0x3a2d7c19703fd 0x11dc20645b181ae))) (q (q (w 0x16ce13a8427081b 0xb341a0843d0841 0xd2609b83488b6b 0xfc2dbc13702fd) (w 0x16413f827d045e 0xe4c0b281788b73 0xd022ddc297031a 0x133c26985bd869e)) (q (w 0x16fc015838a8b7f 0x16fe26784d3069e 0x3a26cc4d9001d 0x168429045ad8b5a) (w 0xc9c26845a18a46 0x25e0d680968b83 0x4ea0d6c5bf09a9 0x8fc1b2413b8226))))) (q (q (q (q (w 0x68a2dfc3930722 0x63c0be45c3835e 0xce41e045c5825e 0xf7c22745c7866a) (w 0x83c10882a087bf 0x113e1d083b48543 0xeda220c4770881 0x15c41c285758aea)) (q (w 0x172e114827e8b93 0xf2a22ac47708a9 0xf7423745cd8742 0xe021eec45f0796) (w 0x11941e74381866e 0x46c00083eb08bf 0x173e1d084d488df 0x10e22e8c46d08ad))) (q (q (w 0x222bc45708da 0x8ba1e7c3d1079e 0x169422543d1846a 0x174e00e827e8897) (w 0x9f22eac0d709d1 0x94c1e8c28107a2 0x17660b081588baf 0x84a2edc1f903fd)) (q (w 0x7bc1e545dd852a 0x26c07745df8622 0x15d62ba838a8bc3 0x11122f1c19709a5) (w 0x59c0bd444588a2 0x51c0bd416782c6 0x110e236844288a3 0x1362158c2b90561)))) (q (q (q (w 0xf3202ec05d00c2 0xba410942b986e6 0x179616c82d50446 0xb542f3c2370459) (w 0x88c16b45e985b2 0x9dc16b45eb85da 0x84c15a82b7064a 0x3ba15bc5eb0bca)) (q (w 0xdcc1c445e5860a 0x10ee230843a8bd7 0xc922f6c3170425 0xb622f7c2e9062a) (w 0x9f22f8c01b003e 0xc9c2c145f380c2 0x17d61e285308b07 0x84a2fbc0d701dd))) (q (q (w 0x84a174c2e905da 0x6c41d642ed85ee 0x17b20d8c3bf078a 0xc9c29645ed862a) (w 0x53c0a883c48bf3 0x5f40bf8157033a 0x17f603082808bf7 0x7140e081490275)) (q (w 0x125624a800e8bff 0x82c000845f07f9 0x117e14d821287fb 0x114a2ccc5990235) (w 0x73c1f846018862 0x18160d081c08c07 0xd9a1f8c3f10c06 0xd2c11c815303b2)))))) (q (q (q (q (q (w 0x54e09b8347037e 0x168e16685a3063d 0x117a176c2f505d9 0x15ec1db42f58532) (w 0xb6222fc34f05ce 0x11440bf457b844e 0xf401a827c88a3 0x10be300842e807b)) (q (w 0x82a23bc4770b29 0xac19e44038806 0x10c4211402b870a 0x165604d82cc8847) (w 0x1806169801d05a9 0x9ea301c21b09ed 0xf32303c27d0032 0xb4a235c46d08d6))) (q (q (w 0x8ba304c601045a 0xc92303c27b0c0e 0x404279460b85de 0x99c192460d897a) (w 0x4cc1a3426b84d6 0x112c1e3413386ba 0xf1e0a6836286bb 0xec2200c4010415)) (q (w 0xbbc30445798af2 0x16ce2d9831e8c1f 0x184627881d909e5 0x4a309c1d90785) (w 0x1fc04b40138296 0x25e08b81a280ff 0xcaa0a5c3390759 0x4540ac41198232)))) (q (q (q (w 0x4f6089813c82b3 0xd8a0adc11502b5 0xcd41b341a3866a 0xce619a83648657) (w 0x1721b1c1170b85 0x4542ec405780ae 0x806100822080bb 0x4b2101c2030495)) (q (w 0x814154410f821e 0x4460888328825b 0xfc2102c4ef0b61 0x1542fd4221801a) (w 0xaa61eb80008497 0x2194c3d90001 0xf54000436587a6 0xd9e1f5811a8003))) (q (q (w 0x46a1d6c3ed0235 0xffc105411b87de 0xf4e20482328417 0xaca119c4070465) (w 0x8ca159c46d0836 0x10c41e9423388c2 0xf561fd83e287a7 0xfa21ebc3fb07cd)) (q (w 0x119420243d987f6 0xd96233836487c7 0x21d6c4670759 0x111c1054001888e) (w 0xaa621282a88417 0xca21f3c4250801 0x44c007432987f2 0x47608e800e8227))))) (q (q (q (q (w 0x3a08ac115001d 0x12ec0074117822e 0xfae275800e87d3 0x3a1f6c4ed001d) (w 0x1c094400f89de 0x2e0058128800f 0x442006c00d0251 0x462088c32d040e)) (q (w 0xc2dc41198666 0x81e05a84f08253 0xe02126c24d0c0d 0x5a61c7839502d2) (w 0xcb61c4844b0791 0x2c006800709b1 0x14410f827487df 0xfc62d28438843f))) (q (q (w 0x9fa103c2070979 0x2ac26c43f9845e 0xf741da43fb8162 0xf762cf82c8876b) (w 0xdee1be837b0b31 0xf121bec00d012d 0x13fc1f743ff83b2 0x100605382d487df)) (q (w 0x10161c9823f0721 0xd0a053c0a705ad 0x441944407821e 0x4613a8271005e) (w 0xe6c1cc807b0259 0x9c4017820280f7 0x163c18d402f84ea 0x8e41a3412d8796)))) (q (q (q (w 0x21c0e042038696 0x10260ec81fe8653 0xc7420dc58f0799 0x25a212c31103de) (w 0x10c60e281c30352 0x15aa223c2c10361 0xf82132c2bd04ca 0xc721f0c4730506)) (q (w 0x10bc1c44461885e 0xa4e14985dc88cb 0x119e1c2842f063d 0xe12236c579063d) (w 0xbac053447387be 0xa4614882ec814f 0x11f4254828f0849 0x12f41b980fd01e6))) (q (q (w 0xc6a175c5050a06 0x13ea20dc3110836 0xafc0a542eb85d6 0xa3c23285868977) (w 0x1366055809688cb 0x4b2275c1bf0386 0xd3c2bb412d8622 0xea41d3837a89db)) (q (w 0x72e0e583b686f7 0x214089435786ae 0xe5c19e43a78036 0x12aa1d4c57f0592) (w 0x103413a44ef8622 0x3400584dc8ad7 0xa2423f45778a2a 0x15de00385768af3))))))) (q (q (q (q (q (q (w 0x3ba2c7c31f0a21 0x5fa051c0d70146 0xec22cfc17d00ba 0x18413f45b18ae6) (w 0x145628a85768b73 0x15de1db85810681 0xc722c0c14d0279 0x5e2277c0f309de)) (q (w 0xa2428841318262 0x14c2bc45c388fe 0x11fa2bcc4f10b26 0xe122ecc51b0516) (w 0x1054142827104b2 0x9662b78449087e 0xd2a142c12b02fd 0x7bc25345dd8232))) (q (q (w 0x99401a83088bf7 0x996129827b0502 0xe6213dc447077d 0xe9c16b444788ae) (w 0x6342df43a785a6 0xe340bd4457823e 0xe542c5829c8c2b 0x2b42fb4617832e)) (q (w 0x45e04181168c33 0xae2183c3070bf9 0x7bc2f583110896 0x95612a83088573) (w 0xaf617d8211057a 0x70a225c1350b3d 0x44c0bf461b826e 0x3642ea461d822a)))) (q (q (q (w 0x70c0e780968bab 0x171c2af461f838a 0xdbe122836e8c43 0x188e120823905ad) (w 0xb6416a80190bcd 0x2c405584e48033 0xc00480ba8bcf 0xae615c85488c4b)) (q (w 0x45a2f3c5e701dd 0x189e0e181bf0162 0x48408f81470bb5 0x7040df80b10276) (w 0xa5614a822e828f 0xed61d082e70769 0x25a2edc239045d 0x11423746298356))) (q (q (w 0x86c13a446f8086 0x18b614384828c57 0x119a317c28b0715 0x6240034467850e) (w 0x44c0bc4631831e 0x18ce0058007022a 0x75e0eb80f9097d 0xfa2319c00d0c65)) (q (w 0x3426680070016 0x342704635899a 0x18de29480070016 0x138231cc1d70981) (w 0x99c1c0463b80b6 0x18f61c8839504cf 0x142231fc1df0a11 0x5942df464183ae))))) (q (q (q (q (w 0xd3c297818d02f2 0xe6c22a845b0766 0x71c0cf83a1064e 0x74431b852b0a52) (w 0x19040ef853103b6 0x29427981c503ae 0x7460eb86410c72 0x4520edc0550c75)) (q (w 0x5e40be815700b6 0x4d427941df831a 0x28c07780d909c2 0xb7429140a3814a) (w 0x7bc157812d0767 0x32c2568525011a 0x76c06b80f101f6 0x6dc05180170276))) (q (q (w 0x18e41d08641014a 0x28e0e8814903ae 0x75c051863f0a61 0x190409b84f28147) (w 0x13ca065c0a303ae 0x820e8c52100c2 0x35c06c84e10452 0x8629081d101de)) (q (w 0x3bc06c859f09e5 0x9d410a85dc83a3 0x109c20681d1009a 0xc440108289063a) (w 0x33425684810a4a 0x3c407b80fb0192 0x32c051863903ae 0x28e101822a8043)))) (q (q (q (w 0x14b2064c0d703b5 0xcfa010c1d70042 0x1772065c3270ade 0x33629580a38146) (w 0x3ba0e8c3dd04e9 0xa3c2a041d780b6 0x11841c542298512 0xf7609a8430863b)) (q (w 0x16b2230c2a10be5 0xc7a31cc0b501ae 0x18e2316c5870c5a 0xabc00c463981b2) (w 0x188e31183388c77 0x16b22d9c2890b65 0x2d42c480550b52 0xb6411b82bc8c7f))) (q (q (w 0x8424081d9055e 0x1542d6806100a6 0x18e431f80b50b12 0x14840ec82bc8c83) (w 0xb6410a82370b66 0x8409b81c50116 0x2d4026863b05b6 0xaf62c4805500c2)) (q (w 0x155c1b8828b0b91 0x5d4024839502da 0xbec11e81c5041a 0x6431182ad0116) (w 0x14e416d8021038e 0x73c00681d90ab2 0xe4a00cc1d50aa2 0xcac024c211053a)))))) (q (q (q (q (q (w 0x46411b834705f6 0x5e4045816505b2 0x3400c8137038a 0x73c0ea81fd03f6) (w 0x154429280f303b2 0x8431f8641057a 0x1542d6806100a6 0x6605a86390b12)) (q (w 0x47c0a781590261 0x4dc0e281a903ca 0x84177863b0263 0x4042c4806100aa) (w 0x16b400c85a9016a 0x2d431c858900aa 0x8f604580968033 0xab602b82af0af5))) (q (q (w 0x5b415ec3710849 0x13dc01880370512 0x13ec23e84a900ca 0x1414147845e8063) (w 0x22c16c8279072a 0xab42ff86230a02 0x11f427d803100ae 0x71c1f78507092e)) (q (w 0x73c0ec80b50042 0x7f407e81fb03aa 0x6427980f30202 0x71200cc6390b12) (w 0x13cc0f281350352 0x16c0be40318042 0x7540a7814909e6 0xc4002861e80af)))) (q (q (q (w 0x19605a801900ae 0x5c156c5e50be1 0x19600c80b500ca 0x1940ec83dd09e5) (w 0x6605a8019000a 0x19602d805509b9 0x19428481fd02f9 0x242cf42fb8032)) (q (w 0x15ee08c834688bf 0x1416a85e9077a 0x2b422f8061055e 0x8542d942fb85f6) (w 0xabc16a82d905b6 0x2b428481010a22 0x11fc056c593009a 0x5ea1dec17b00a6))) (q (q (w 0x6241dec3bd00ca 0x14240f081e30a2a 0x6c156445f8032 0x55c0ba8619022a) (w 0x7840f1851508be 0x184417d80190a12 0x7bc18883b4822b 0x40428880f30956)) (q (w 0x126408a851d0a12 0x4560e380190042 0x113a059c0b303ad 0xa2c2974175838e) (w 0xab61b984d083af 0xf041e18241078d 0x83c1e383c485f7 0xafe17d814b057e))))) (q (q (q (q (w 0xed626382dd0af9 0x113e0be803702b1 0xcf217ac2f50649 0x4142fd4447888e) (w 0xbdc12682ec88bf 0x13540e181370c16 0x26c0e381c9097e 0xf6c04880c1018a)) (q (w 0x60c0c28069097a 0x11c41eb83df070e 0x131422f83c908ea 0xc4c146828b0806) (w 0x42c253849308f6 0xc9416d81050212 0x12e4266828304ba 0x1a618584cb0986))) (q (q (w 0xb6c16e83c509a9 0x7d409181f68307 0x72615683c8830b 0x7d618885910795) (w 0xe2c229859709dd 0x6040cb851b051e 0x3f423f81010a22 0xf0c0d981f883ef)) (q (w 0x93625f850f022a 0x7fc12681630779 0x4541e2834d03ee 0x40428882df0a1e) (w 0x13c428482db01e6 0x40428841f7897e 0x7dc28e82e7049b 0x7de2848499097e)))) (q (q (q (w 0x97616e82e1093d 0x97425282df0ab1 0x1514173849c84bb 0x8f60d7823c851b) (w 0x10e42e885f90735 0x184290821b0682 0x14ac1b1808701de 0x70c0cf812b026e)) (q (w 0xc4e1cf84c10382 0xf1a1dec4d90981 0xf1e19282f5047e 0xb061e182c10295) (w 0x117e11f86150345 0x4dc22f82c10649 0x18dc0ab83bd037e 0x2c405584e101d6))) (q (q (w 0xf0c1e2834d0626 0xcfa160c4c10a46 0xf2c234856f0bf2 0x4dc29583c70616) (w 0xeac0df81ef0256 0x12b429482c1035e 0xf0c1cf84c101ea 0x13aa160c3c5069a)) (q (w 0x13041608121025e 0x13840ef824a8583 0x74c31b80ab0162 0x21c21841df83ba) (w 0x77e0ef81c501de 0xc94297835f0bd9 0x105413a82830516 0x14a4193833d087e)))))))) (q (q (q (q (q (q (q (w 0x148410d852d069a 0x14ac0ef804d00c2 0x130407f84810a46 0x8ac2ee41df8582) (w 0x92c2cf805b00c2 0x3fc0ef835906b6 0x161429741df8982 0x7bc1e4837106e6)) (q (w 0xe7c1cc845508d2 0xdcc196424b8a5a 0xc4e0c0818d0a5e 0x15403080e904a9) (w 0x844141831302fa 0x9ec0d881ef064a 0xc9c294824b0546 0x15ec295839f0a5a))) (q (q (w 0x130407a84ad077e 0x83c108829e8497 0x95613d81b1064a 0x18dc0ef824b0a49) (w 0x149416081dd03a6 0x8bc18380ee83bf 0x6c412a820f00c2 0x15aa0d8c4c10a52)) (q (w 0x5ec10d8469009a 0xdc40b285210792 0xe541c88283052e 0x148c0f781b1031a) (w 0x6c61dd839f0a56 0x68a125c5fd0a41 0x18413f823f052e 0x22403e82c4847f)))) (q (q (q (w 0x117c07781570226 0xc8413a83c7009a 0xe4c0eb407d8506 0x3bc026817304ea) (w 0xc2c1e683710606 0x10542d2807d064a 0x86c1a0843f0872 0x176c0f7823f0a42)) (q (w 0x14a40d883bf069a 0x3d425685310a46 0x4ac26080ff0902 0x364089407d8a56) (w 0x75e07781b181ae 0x4dc0dc813500f9 0x7740e9863703be 0xb7c29885250582))) (q (q (w 0x7dc16d852305c2 0x3642c441dd8936 0x22c09a81db0b5a 0x6416a81c10386) (w 0xb6c26081dd016a 0xa342a641dd83ee 0x8f40e041df84ba 0x7642a6423f85aa)) (q (w 0x16b409a81c3022a 0x95607380d701b2 0xd4086819502f5 0x2bc1f480d50076) (w 0x764309823f016e 0xb7c12a84d5098e 0x127206ac2db05ce 0x70c08a81d904ba))))) (q (q (q (q (w 0x35c06c8495026a 0x1512086c49301ce 0x70c08a81d904ba 0x132407385d5026a) (w 0xd8a06ac10d01aa 0x36a086c1c1010e 0x43404080b90006 0xb8426a81d90c26)) (q (w 0x20624982db098e 0xc5c16982390425 0x43619285ef05fe 0x117c097818f02ed) (w 0xec01a810d0b6e 0x8fc05b80af07d2 0x13340ec861307fe 0x854141802a821b))) (q (q (w 0x1344169832506e6 0xd3c18283030b82 0xcfa0bbc19709a6 0x9ee2b7825d8b82) (w 0x13441b983850892 0x5dc0bd428d869e 0xec01a85b7099e 0xb520bbc10109aa)) (q (w 0x5dc06d80af0112 0x4040828081021a 0x7740fb82db01aa 0x180405783e88103) (w 0x2dc30f408985aa 0x22415783e9026a 0x111c1a784d28113 0xbf42e785c105ea)))) (q (q (q (w 0x187c10a8137099e 0x2426a84cd05ae 0x2de15582a30112 0xbd4141828d09a5) (w 0xaac26682fd064a 0x3560958137099e 0x11641a7837308e5 0xbd41cc828309a6)) (q (w 0x173c26885c1064a 0xa8c26a84cd05fa 0x36c2ee84ce81b7 0xaac05b82d101aa) (w 0x94418440b789aa 0xa2c01540d5862e 0x134c2e0834f06e6 0x88c0b484cf098a))) (q (q (w 0x85411a82250472 0xe40bf402b89a2 0x84c18a8309007e 0x135406a84cd0056) (w 0xc2206dc10b08f6 0x84c304831504a6 0x35406d81370056 0x11ec04480b705a6)) (q (w 0xb9c26384c90216 0x7dc16d84d505c2 0x124c266808103ba 0xe42db860e8057) (w 0xc941848277007e 0x35411c8213062a 0xf1a01cc3ff05a6 0x8f40df813705fa)))))) (q (q (q (q (q (w 0x133404480390556 0xe61ff861303b2 0x6fc04281350171 0xc22042c23d0382) (w 0xc2c0f4808986de 0x17040f783cb0736 0x110c2e885a509a2 0x4dc267825d0872)) (q (w 0x20c1b140b78256 0x21405b81c3037e 0x76408284a70072 0xffc1a68613073e) (w 0xf2c12f820a810b 0x7a40f3841906da 0x17442d2839b00f6 0x170419f84390886))) (q (q (w 0x6fc0958137099e 0x8fc057836309a2 0xb9416f82e3098e 0xe7c1a680850992) (w 0xac0ec861307fe 0xb6c26184cb0926 0xae04081dd03ee 0x70c02a82af0225)) (q (w 0x642c480b305aa 0xd7c0244019816a 0x184c1ff82bf0296 0x1ee1f8833e8093) (w 0xc440f783270796 0x151425885490a8e 0x155416f84a28167 0xb7c2ef8490816f)))) (q (q (q (w 0x7a4151808881ab 0xc2c193839b0732 0x35425981ef0796 0x22622185d10b4a) (w 0x35425080cb08d1 0x10e419f40d585be 0x3542a98089064e 0x184c1cf80b3016e)) (q (w 0x7dc0ef83ff069a 0x3cc095813705b6 0xb6c0fb80810032 0x2260ee802b0202) (w 0x70c0df80ab06c5 0x640ef86130112 0x77401581010102 0x77c0ec82db03ee))) (q (q (w 0xb6c01581010032 0x6604081dd03ee 0x7fc319816b0091 0x5cc0978137035e) (w 0x3bc0e181c100c2 0x18ca015c6130b8e 0xafc0cb85af02ce 0xa3c18e40498b8e)) (q (w 0x134c0c0819508f6 0x5e2040c5af03fe 0x20c04b4037806e 0x18d2044c1c3037e) (w 0x8fa059c089025e 0x13e43088613016a 0x13ec17382df0a0e 0x13cc25e84970202))))) (q (q (q (q (w 0x6616d81f70032 0x148a05bc0f909e5 0xf1429882dd014e 0xa410682430476) (w 0xb6c0e1812f026a 0x14c2053c0a50a52 0xb0c20083c30766 0x29c067807f0576)) (q (w 0x70416d80f701e2 0x842848525014a 0x3ec00c80b701f2 0xb5c26340a78032) (w 0x8ec1ff84d505ba 0xb6c08484c90486 0x29c25f84c1018e 0x4d401440b78032))) (q (q (w 0x31c05b81c3025e 0x130425e81070042 0xa605384bf0032 0x135416e82d5098d) (w 0x1fc15d82c30c26 0x1fe16d81c1019e 0x5ac1e583e10725 0x7ac0d981f90622)) (q (w 0xe7c25381970b5e 0xe7c0f581f4816f 0x31c1888080818f 0x184c05b84d3051e) (w 0xb740c184d5069a 0xa403f80a9098e 0x41c081847b094e 0x8416d81090992)))) (q (q (q (w 0x12f426084bf0032 0x7c431a4019814e 0xdc0be402983e6 0x78c0f08634806f) (w 0x26c0e084be80ff 0xcf421f8423059a 0x181c262821b0b82 0x162c1c9834d04c6)) (q (w 0xbdc16d807f032e 0x131c26682ed0532 0x1fe26084cf05de 0x5f2040c089097d) (w 0x9fa053c151029a 0xf12054c5db08be 0x168a05bc2d30472 0x84417c40c78436))) (q (q (w 0x19603284be819f 0x2da06ac5890bcd 0x171c17d40b785e2 0x3c6197837a81b7) (w 0x2a2081c12508ad 0xf7425f40a988a2 0x64080858e820f 0x12fc2848427021b)) (q (w 0x5461b985188297 0xdd428c4169884a 0x14410e827482ef 0x168c02685e08307) (w 0xddc2d541dd8b66 0x142c28c8425054a 0x26c16581df8a26 0x13402780ef079e))))))) (q (q (q (q (q (q (w 0x12ac20e84db0a16 0x52c206818301e6 0x35c0ee821700ee 0x3f423f81010a22) (w 0x78600c84bf0a12 0x14640ef8249079d 0xaca0efc4db0a16 0xc3404981e3874a)) (q (w 0x144407c84990032 0x10a407984ab0202 0x7c625f8509021a 0x2f407281e70739) (w 0x95c12d811100d6 0xaa421a85ab048e 0x144c26d850b079e 0x11fc07c849908aa))) (q (q (w 0xf5407984ab01fa 0x12fc086843307b2 0x52c20682730a12 0x2f41248518817b) (w 0x9cc0ef82cb03e2 0x77410b821b03c2 0x107400c807701ae 0x3cc25581010a22)) (q (w 0x142407e847f0306 0x2f60a5840d097e 0x1374072c1390b3d 0x86c077851701b2) (w 0x6416582c90136 0x2f4032814b083a 0x13c2088c4bf09e2 0x5141a040e581ca)))) (q (q (q (w 0x7b41b380c5027e 0x37c070804500ce 0x91c2d5830d0126 0x9c402783cf0a32) (w 0x39428b821b0b66 0x6406880d909ba 0x15bc28984db0a16 0x40428880f90932)) (q (w 0xf641eb80f30956 0x11fc0c1810d0866 0x103425f850901fa 0x13c405e80650296) (w 0x189407285168273 0x774077821b0176 0x144407c80190272 0x3f423f82c70202))) (q (q (w 0x13c405e80650a12 0x2ee08882a7097e 0x145c1a98327080d 0x77406c84dd01ca) (w 0xd9420583f3005e 0x8cc027809d0022 0x9c10b85b30b46 0x2f403280bb0412)) (q (w 0x142c27880190306 0x52c2b7840d09b6 0x3f423f80f90932 0x43421581010a22) (w 0x146a017c509097e 0x8cc1a683510c2e 0x276118826f0432 0x177a05dc1b30c65))))) (q (q (q (q (w 0x2f628e83c1073e 0xd3430b851b06aa 0x169407984ab0a22 0x8c408a826f0852) (w 0x404086802f0a1e 0x13c428484bf01fa 0x146c0a8846681cb 0x64118826f0c2e)) (q (w 0x144407e80e509e2 0x44625f85090202 0x4e61ac85cd0a39 0xc4428c83730a36) (w 0x169407984ab084a 0x9c04e85170852 0x13c400c810d0856 0x3e424c80fd08fe))) (q (q (w 0x7ac08881010a22 0xbc287811503fe 0x192013c4bf0a12 0x3f423f84f1015a) (w 0x146a032c4bf0a12 0x9c0c081970c5e 0x3f423f84f101ca 0x12fc086842d07be)) (q (w 0x24c06140278a12 0xf942d581450142 0x142c00083cf08de 0x10c023851309b6) (w 0xf9c18681e28003 0x31403c81450236 0x144000808f0182 0x1bc0368047008a)))) (q (q (q (w 0x144c26d850b0032 0x3f423f80f90932 0x3cc25581010a22 0x10cc1eb83d50852) (w 0x146c1c58027005e 0x10b41ef8181032e 0x14540d284bf021a 0x1424278818f0312)) (q (w 0xc3c0af85988003 0x23c06f80dd061a 0x19c1e7804381a6 0xf8c10085b3009e) (w 0x8c012817706ce 0x142c00c833b0002 0x3e424c851309b6 0x40428880fd08fe))) (q (q (w 0x10cc1ec80f30956 0x146c1c48027005e 0x10b41ef8181032e 0x14540d284bf021a) (w 0x1424278818f0312 0x145c1a780bc8003 0x146c1c5834d0002 0x14442788181032e)) (q (w 0xf7c07984ab0202 0x43421485a5085a 0xbc28781150a12 0x5a42884001897e) (w 0x142407984ab0202 0x4e409e4023897e 0xdc41c881590006 0x7e421283110242)))))) (q (q (q (q (q (w 0x1940be817b02ce 0x7fc0f580230a36 0xbc28781150002 0x12ac080851109e2) (w 0x43421485a501e6 0xcfa000c509097e 0x4ac28b8023864e 0xe440be834d06b2)) (q (w 0x14641b9851b032e 0x52c2b785cd0a3a 0x164c08684290b4a 0x7bc18884f10002) (w 0x404288842506e2 0x142425f80f30956 0x5fc01f805c8003 0x96141827d02fa))) (q (q (w 0x5f40ca81970bb1 0x13c428480250a1a 0x4042e140258002 0x425f850901fa) (w 0x7c1a28580804f 0x11fc1478510803f 0xbe28d80fd0202 0x9fc00f8509072a)) (q (w 0x9c28680010506 0xba00fc025097e 0x12fc284801f032e 0x93200fc00109e2) (w 0x12fc000801f0af2 0x18cc1f740018a12 0xe541c9833502d6 0xc442cb831a803f)))) (q (q (q (w 0x76428383b708c6 0x960008019038e 0x940ff81eb0835 0x3cc00c84fb0952) (w 0xe4c1b88395069a 0x12ba012c2830202 0x106a013c4790512 0x64013802f83de)) (q (w 0x1160b28158804f 0x1842f9817b007e 0x162417c8612808f 0x834108803b0672) (w 0x13e0b2838102b2 0x18cc0e781ff0366 0x5ec053813702ca 0x14619a800102fa))) (q (q (w 0xc22032c56f0681 0x7a4122839d0546 0xc2c193836d06d6 0x110c2e885a5079a) (w 0x4dc2a980230872 0x12cc0f780010256 0x8c02281788047 0x14407480550aaa)) (q (w 0xdc40128047004e 0x3cc1ca8393069a 0xa0c07c80fd0202 0x9600c802e8047) (w 0x9e0bc80370089 0xbe1db827b08b5 0x7fc0e381d909aa 0x4dc09784cf0052))))) (q (q (q (q (w 0x400c80270256 0x94253834d097a 0x73c0ff404586e2 0xa626680290c66) (w 0xa0c1c980450729 0x73c31940518046 0xbb4309406783aa 0x1be106838080db)) (q (w 0x834135807f0671 0x5ac0fc81ab0702 0x1174185846a80f3 0x83c12083b705ea) (w 0x71c0ec833909aa 0x133400c807903fe 0x129c0f78371069a 0x9c09b812f020a))) (q (q (w 0x1fe2648001097a 0x8c1c9839500a2 0x3dc00940238506 0xcc1c08075041a) (w 0x14c0bd816502b2 0x6140da4013804e 0x6ec19c80950772 0x9ac07d80f50372)) (q (w 0x18dc077820d0422 0x5ec0b2803b0702 0x4bc09b800900aa 0x74c0e04033804e) (w 0x18dc10681a10672 0x1f416040518702 0x8b41d782ed074e 0x4bc09b85290672)))) (q (q (q (w 0x13cc09a84e10156 0x173203ac0010982 0x12b40f7832700f6 0xbd429880f50616) (w 0x1d4107824106be 0x1384055805106fe 0x120414485250066 0x4bc09a852b0026)) (q (w 0x9c290812b026e 0xe541c9834d008e 0x14a426082830002 0x4e011852d09e6) (w 0x742011c0ab0c09 0x75c0be40338436 0x1304055800509e6 0x9c1c840478002))) (q (q (w 0xd0c19e812b069a 0x104421d852d064e 0x86c009804d04ea 0x130402380610a42) (w 0x80a028c52b09e6 0x4dc2ee822b0232 0xb1c023806100a2 0x4260800509e6)) (q (w 0x3bc03085e8808f 0x189c0458087026e 0x11c29181150382 0x400280090156) (w 0x1302023c4f30982 0xd3431e405181de 0xb34210843d0682 0x86c028809b00eb))))))))) (q (q (q (q (q (q (q (q (w 0x4dc295812b0032 0xec2c4852302ae 0x5ec0be813509c2 0x13cc02381db0002) (w 0xa542fe407b8982 0x1ec29040938be6 0xec01f85890126 0x5ec09b813509c2)) (q (w 0x13cc02381db02fa 0x1d2023c0010982 0x5ec0ab817d0256 0x109c1a6806480eb) (w 0x1d42a2831f0c7a 0x5ec0ab817d0256 0x109c1a680ca80cb 0x15242a2831f0c7a))) (q (q (w 0x4c00c80650436 0x5ec0ab817d0256 0xf0c067829c80cb 0x1d62df8393080a) (w 0x18cc0d9863d009e 0x3f408080650ab6 0x26c0dc80a503fe 0x5f409b80470b8a)) (q (w 0x13e0bd81570002 0x7fc032c1ab0381 0x256033863300f7 0x42c4804f01dd) (w 0x59c20485be809f 0x17140bd812502ca 0x13a204ec17d026e 0x2ac08083eb018e)))) (q (q (q (w 0x13c07780d50136 0x640be8137026a 0x13e02380130002 0xddc1d282a707f9) (w 0x140c01281ef025a 0x874213841d0596 0x12a40ee831f042e 0x404079847d09f6)) (q (w 0x26c1fd802d01fa 0x13f427a84f901de 0x4c00c804f09ae 0x13e0008589008e) (w 0x12bc012837100e9 0x3f408080f30a72 0x18cc0ff81b301f2 0x171404e813700ce))) (q (q (w 0x13c27b853b02fa 0x13e02380010b12 0x1d625884250a89 0x4050c1350361) (w 0x16b404585e8814f 0x5f2045c1150382 0x141a053c04f014e 0x24423786130396)) (q (w 0x384071839f011e 0x5b40f58311025a 0xa74108826905f2 0xe441c98405069a) (w 0x135c0238001057a 0xf6424b84f509fa 0x60c21585730866 0x6418f8427081a))))) (q (q (q (q (w 0x11f427c84f709f6 0x73c03d408f8026 0xaf41c8814d07de 0x3440098001011e) (w 0x3f407c84a909f6 0x56a03dc0e7008e 0x73c1f740918076 0x21c04b40ad83aa)) (q (w 0x7fc0de80bd8356 0x403d808f015a 0x3f407c84a901a2 0x1ee04880e7008e) (w 0x15cc1db834d0721 0x2f40ff408f8856 0x39c03d81150382 0x3cc08080470002))) (q (q (w 0x13e023804f014e 0x141c18f82bd011d 0x400c81c703b2 0x1ee25480470026) (w 0x7ac047c3a10259 0x141a048c5070032 0x10ac2b983b10742 0x13ec0098019063e)) (q (w 0x29e28380470202 0x22404b80050275 0xd641b081470356 0xaf41c8834d014e) (w 0x12a427d807b03fe 0x11c080801301e6 0xfc04940a78002 0x25401180b50c3a)))) (q (q (q (w 0x4dc04e85c502f6 0x7e4093817d026a 0x2560fd80f3013a 0x2f619a83370721) (w 0x2f4033809503fd 0x402780a7013a 0x3ac032404f808e 0x13c00081cf03fe)) (q (w 0x33c0154095808e 0x3a4075829d0116 0xce40ec80f90202 0x5e41c88405026e) (w 0x400f816302d6 0x14c02a805b00c2 0x2f404a8633009e 0x4dc2ee401f808e))) (q (q (w 0x29e20281030456 0x12ba060c3390c2d 0xb2401284b50436 0x6418f8427083a) (w 0x167401985528187 0x26404682a30186 0x6dc060820f0226 0xdc403a8027026e)) (q (w 0x3ac08a81d9014e 0x3e408080f301d2 0x254319801f03fe 0x13400980010032) (w 0x16c0308047017a 0x7e027805300aa 0x7540ff80f303f1 0x400f8121023e)))))) (q (q (q (q (q (w 0x3ac0e1401f808e 0x3cc027807b0067 0x1d600f8001008e 0x12a2046c101008d) (w 0x11c03d81ff0122 0x5ac2c6813a8123 0x19404881f9023e 0x1d40ff801701d6)) (q (w 0x3cc04684fb00f6 0x13c0238001003e 0x10ec2e08342802f 0x9d401384110256) (w 0x4c19d821b0b7e 0x19c04e804d03aa 0x11c00b84bd099a 0x1c41c9401f8002))) (q (q (w 0x5e401b816500c6 0x7c267804f826e 0x1334033809d098a 0x40238017097a) (w 0x46413c834a803f 0x4dc0bc81650726 0x13242e783b480cb 0x1fa03ac4d5052e)) (q (w 0x16fc03a8395008a 0x4c263801f00ca 0x19c04e81d5038e 0x11c00b84bd099a) (w 0xad41d3401f8002 0x9c13c829305b2 0x1942df8623072a 0xb5a022c4cd00b2)))) (q (q (q (w 0x196174829b045a 0x19426485cf0af9 0x16fc1bf8623072a 0x71c26a80130032) (w 0x19c04e801f008a 0x5c25e81d5099a 0x1140278001008e 0x19c04e81d5003e)) (q (w 0x11c00b84bd099a 0xc7c264401f8002 0x7c0028106808b 0x11200fc017097a) (w 0x18c23185bb0b2e 0xe4c1a68071076e 0x5e401b81650722 0x27400f80150372))) (q (q (w 0x400c81c700ce 0x12f426680470026 0x40a00fc01709aa 0x1160b5816305e6) (w 0x13e09b812f0b7d 0x1400a86290379 0x13c227817880cb 0x9c027c045099a)) (q (w 0x5c25e801f03fe 0xce2013c001008e 0x13c09b839500de 0x7fc0228027025e) (w 0x7c00b8001097a 0x1140278267008e 0x11c000801f03fe 0x21200fc017097a))))) (q (q (q (q (w 0x12409a8063006a 0xd841ac81b30102 0xa5c19183c50786 0x5c25e81090216) (w 0x400f81d903fe 0xd3412e4027808e 0x4ac09b8391099e 0x12f4059808902d6)) (q (w 0xc7c213856f03fe 0x6400b80270992 0x400f81d90026 0x9742674035808e) (w 0x6fc1a683590256 0xd40d981ab0782 0x132418f84270ade 0x5c0098019004e))) (q (q (w 0x400f81d903fe 0x1e42644013808e 0x5ac01484a7004a 0xe4c1b0835906e2) (w 0x7fc00b84bd072a 0x11c000801f03b2 0x20c1f440138026 0xdc0e181bf00ca)) (q (w 0x4dc06d401782fa 0x7c019817c803f 0x10ec2fc8342804b 0x148c10d82750822) (w 0x4ac09b81150a56 0x2ac02681c50382 0x1204145800103b6 0x1304030852100a6)))) (q (q (q (w 0xdcc1b6402789e6 0x9d420784430053 0xa2c026821b064e 0x18429080530902) (w 0x334019c4f30982 0x5e40aa852d0232 0x9408a81b70a46 0x9c000805b00c2)) (q (w 0x130427980130a5e 0x4dc0db82be806b 0x9c00081a10a52 0x130427981db0a5e) (w 0xd1c019852a808b 0xeec291852d0232 0x5e40448155022a 0x14bc01380010342))) (q (q (w 0x130427981db0026 0x86c0ee4027806a 0x4c02280268067 0x4d40eb84c0804f) (w 0x14b201ac4f30002 0x26c16684210b06 0x4ac00c821b006a 0x9c0be81370a56)) (q (w 0x22a022c4f30002 0x148c05a85890076 0x5ec260826f008a 0x9c0be8135026e) (w 0xf42022c4f30002 0x2ac05a84e1007e 0x13040228521006a 0x5f409a813702f6))))))) (q (q (q (q (q (q (w 0x9e2798001004e 0x7c2e281670175 0x102400984bd002e 0x401381d90c42) (w 0x2ec0124035875e 0x188420485c502ce 0x40417581d9075e 0x9c0008013006a)) (q (w 0x11630682ea806b 0x9401581b30975 0x3f408080e901d6 0xafa012c1d90812) (w 0x5c00f81370366 0x188401a8045004a 0x4c01381d90812 0x22200bc001075e))) (q (q (w 0x15c01840258242 0x138409a80b10c4e 0x130400080d901ae 0x13ca013c0ef09e6) (w 0xae00084c10142 0x13cc01580c902f9 0x86c125402b8982 0x14ac1a785b5042a)) (q (w 0x5ec0958137007e 0x148c0ed84e102fa 0x26c05880b50156 0x13cc26080010032) (w 0x5c009852f0a62 0x130401580ef006b 0x70c0108130808b 0xd402280550002)))) (q (q (q (w 0x11e27980170982 0x69c05f846f00d5 0xec41db8357013e 0xf542b984ad0936) (w 0x105c20880f501f6 0x77413a85a10a4a 0x22c1a785230436 0x137c00080190a56)) (q (w 0x148414585270a3e 0x12626084f30b4e 0x12040248137008d 0x14c02d805500ee) (w 0xd4022804d03b6 0x14bc27985310056 0x5c00980010982 0xd1c101832a8057))) (q (q (w 0x754022c119006b 0x5c00981c3008f 0x6fa024c0010056 0x12400a8117008e) (w 0x4c000817d006e 0xa2023c02b002e 0xd3c1db845b0882 0x135426785c109a2)) (q (w 0x5c009801909a6 0x86c2a24029838e 0x121c2ce828b04ea 0x13400c81010c5a) (w 0x10342cb81150056 0xd3c1db845b08c6 0x5d2024c1c70032 0x154c18f842b0ae6))))) (q (q (q (q (w 0x122c29e828b0202 0x12601580190092 0x40421385870ab1 0xa2c10d8275081a) (w 0x150c2b2854d091e 0xac00b80190092 0x155a024c115009a 0x158c10d81010b66)) (q (w 0x12424685410a96 0xa40298061022a 0x11c01580130032 0x5e40aa817d009a) (w 0x20c07583e88053 0xa40e181bf002a 0xa601b817d0002 0x15cc20f843b0751))) (q (q (w 0xa2c10d82750822 0x121c2ce85590a8a 0xde02680190ae2 0x39c05a80330a95) (w 0xce14480010032 0x152a023c0230019 0x169a024c5410c56 0x44c027c0ab01ae)) (q (w 0x15e2f9817b007e 0x121c14585390b3a 0x4040008029026a 0x18e141802b01fa) (w 0xa3c241806100ad 0xa409a8063050e 0xa0c01580fd0002 0xfc02783ec80af)))) (q (q (q (w 0x8a403085f302f6 0xa0c02b8557091a 0x401481350026 0x15e01580fd0202) (w 0x3bc045804d0091 0x24055804f01ae 0xa409b8563026a 0xc7c213840d0002)) (q (w 0x4c01581010aae 0x3ba024c0570032 0x4d42a081b10066 0x155c00081370ac6) (w 0x1624117404f891a 0xfc01d82810ada 0x154027817b00c7 0x4d4009804907da))) (q (q (w 0x4040008029026e 0x17da024c02b01fa 0x5ec03181130156 0xa409b813500c2) (w 0x24045404f8002 0xa9420140658156 0x108c1e980110592 0x10fc12c80bf082a)) (q (w 0x86c2bb83410b6a 0x154c24f85390a8a 0x15c427385350a9e 0x4603b80190ab2) (w 0x19e00c81ef011d 0x123c10d820503b9 0x2403385650a86 0x4d4032801101fa)))))) (q (q (q (q (q (w 0x40407c8049009e 0x4ac00081370056 0x15c00c80170052 0x864078838480d7) (w 0xd5c2bf834f0b7a 0x12742a385370a9a 0x15cc03584e30a66 0x10b4215856f07be)) (q (w 0x194008831f084e 0x4d409580170032 0x4040008029026e 0x12402b802b01f2) (w 0x9840214011809e 0xb41d182a90806 0x1622016c33109ca 0x22c021c0550362))) (q (q (w 0x19609b8135016a 0x14dc10c821f0059 0xfdc0c381cd00ca 0x46c1ed83ad07ea) (w 0xedc0ae8143034e 0x159c2b4838b070a 0x15bc1ef85730b7a 0x10ac19883d9081a)) (q (w 0x11b42198427085a 0x4d40958019063e 0x1512016c34f0002 0x10c2a3406b80ca) (w 0xa409b813507d6 0x9542c440438002 0xb4007854d00aa 0x4d400b806b0086)))) (q (q (q (w 0xac08080010052 0x44027804900ae 0x31c04d81d6805b 0x3c2a1855900aa) (w 0x4dc09a80190aca 0x175407740438002 0xdc10d85b50136 0x19c2b885530a72)) (q (w 0x6401682c70086 0x4d400b81370256 0x12402b80010052 0xac08080fd009e) (w 0x19425840118022 0x109c2b785bd0436 0x12d425784b3063e 0x1240278011096e))) (q (q (w 0x6408080f300ae 0x4dc095802b002e 0x15fa008c0010052 0x16940e4402d8b9e) (w 0x173c00c857f08ba 0xac0e381ff03d6 0x4dc267801709aa 0x400984d30052)) (q (w 0x133c1a7802f0022 0x4dc00884d309aa 0x400c80290256 0xaa008c0170026) (w 0x404008801305d6 0x4600884bd0056 0xe0c009c2eb09e5 0xf0200bc5050632))))) (q (q (q (q (w 0xe7c033850706b2 0x5c00c81ef025a 0x12f408084a909f6 0x13cc00881fd09e6) (w 0x5e27984bd01e6 0x13e2014c1a10379 0x189c10382650c06 0xa8c09582150386)) (q (w 0xc9c1ce833f067a 0xf04309834d0a06 0x15bc22a80670a0e 0x51c1cf8427033e) (w 0x7bc188812d0636 0x5c28084ff0032 0x3cc254860d09f6 0x12f4000819b015a))) (q (q (w 0x404009801109e6 0x44a009c4f3097a 0x94c00bc627026a 0x148400080230057) (w 0x6440c586370982 0x5fa017c0110026 0xfc2d380378372 0xc2021c5f3007a)) (q (w 0xc626080010162 0x4ac295834f0aed 0x138405581c50262 0x4c00080190062) (w 0x14c401081c70982 0x40e981a90086 0x6440c5863700a6 0x4c2dc82150022)))) (q (q (q (w 0x2c430e40498982 0x124017404f8156 0x130424085210be6 0x11c015402f8026) (w 0x12240c781890002 0x440ca847b0906 0x120c2f981fd0026 0xa1c017819508f6)) (q (w 0xa0c0098011051e 0x121c08084808057 0x11e0238016805f 0x63c080855103fa) (w 0x112c27040498312 0x7941d7807c80a7 0x6741178123046e 0x7140a48115026e))) (q (q (w 0x14c00280870382 0x16e402785a701f6 0x124290852500c2 0x44000802f0516) (w 0xac14183830026 0x65407f8524805f 0xac0098011005e 0x16d41a785f4805f)) (q (w 0x14ac054812b046e 0x5fc04d85230252 0xfc2d385890b6e 0x17cc021803d042a) (w 0x120414585210b72 0x400c852501fe 0x154001802b0506 0xbc08080438026)))))))) (q (q (q (q (q (q (w 0x16d41ff85708093 0x2a42a9812b046e 0x5fc04d85450252 0xfc2d385890b6e) (w 0x16e42f9803d042a 0x124243828b0a72 0xc02a8043032a 0x440008019005e)) (q (w 0xbe01582830026 0xfa201ec1cf0379 0x10e13e82530896 0x12602f805907d1) (w 0x10dc2bf40438086 0x6426a85cf069e 0xe1a029c0110302 0xdcc0c0806906ba))) (q (q (w 0x130401584c909a2 0xfe202bc02f0022 0x7040df801b02e6 0xf041ff81af05ee) (w 0xe7c036401b839e 0xd340d18057041a 0x419d80530036 0x18d426682830706)) (q (w 0x13441b9818f0312 0xa2c262802b0992 0x44260819508f6 0x45a00dc02f0026) (w 0xd2c0e18129003a 0x133c09b81530406 0xa0c1c181190036 0x62431a81cf099a)))) (q (q (q (w 0xa2c2628001031e 0x44260819508f6 0x172a00dc02f0026 0x68408480b90092) (w 0x73c09b81bf0386 0x760c781890c6a 0x6a029c05f0ba5 0x93c15b401b858e)) (q (w 0x5cc09a83e904fa 0x73c26681c30442 0x15e0c781890c6a 0x131c02b80af0085) (w 0x11ec14584c50036 0xbc26084c9032a 0x4400082830056 0xa140d6401b8026))) (q (q (w 0xfa40d183ff007e 0x2bc1118227059e 0x6c1c181810002 0x4c00884c1031e) (w 0x8dc192402b842a 0x400e822f0602 0x130400980530022 0x14c13f827d0056)) (q (w 0x6840df401d8026 0x74017c1730092 0x63c0c48635039e 0x130400080110026) (w 0x18d40e7802e803b 0x44009818f0312 0x131a017c4c10002 0x9f410a802b0b46))))) (q (q (q (q (w 0x74264802f04fe 0x6c00c809b00a6 0x36c0d6401d8026 0x70c0e0812b035e) (w 0x186c00d83830302 0x63c0c48635039e 0x400984c10022 0x7413f82150057)) (q (w 0x5cc0148048805f 0x18d40e7801d005e 0x44009818f0312 0x119200ec4c10002) (w 0x11ec0c08019055a 0x13040088013032a 0xd3c1e084d48053 0x4dc2bd402f869a))) (q (q (w 0xcb2021c0010026 0x41425381ef055a 0x10c267802f073e 0x18d40e7801b0302) (w 0x44009818f0312 0x130401484c90002 0x1654015402f869a 0x6401684d48057)) (q (w 0xbc1c5844d0ae6 0xb600d80110302 0x68c05b82ff0071 0x73c30582ef07fe) (w 0x131c10d802a8073 0x6419d802d0072 0x62431a83830002 0x132400984c1031e)))) (q (q (q (w 0x107400e84c50052 0x604017838b0892 0x167a00ec01b0022 0xbbc05c8003002a) (w 0x68408480450c26 0x4dc30d81bf035e 0xa4264801d099e 0x62431a81cf0706)) (q (w 0x40088013031e 0x4dc02240158982 0x4c0c783830002 0xec200ec4c10022) (w 0xe2c22685730b9e 0x6400e84cf069e 0x1354008801b0302 0x6c00c831e803b))) (q (q (w 0xa4264402b8992 0x5bc22f83ff0646 0x540df8173026e 0x62431a81cf003a) (w 0x40088013031e 0x10bc01540298982 0x184c1a683230716 0x7401481af0782)) (q (w 0x18d40e7801b0302 0x44009818f0312 0x5600a84c10002 0x187200ec5b10899) (w 0x63c318800b001a 0x6427640298312 0xae00d80110302 0x60400c801d0715)))))) (q (q (q (w 0xfaa00ec01b0022 0x624318800b001a 0x642ba402d831e 0xbe00d80110302) (w 0x156c29581cf0059 0xe60e7800c805b 0x1c005800d001d 0x6240e781d90abe)) (q (w 0x2c42184007829e 0x4c00084e1026a 0xdc077400f802a 0x36400a80130002) (w 0x540ed8161001e 0x40e986370026 0x17aa007c011029e 0x86c13a840d0892))) (q (w 0x13400d80110302 0x5400980610a42 0x148c08c80cd0a5a 0x167c00a801300c2) (w 0x3c00280130012 0x1bc015022a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,182),(3,7121276479000144109688),(5,1026919682631073931),(6,1026919682631073939),(7,1121501872747855985),(8,176),(9,174),(10,1294449),(11,6789226074074862731402),(12,89),(13,925777),(14,66528239034472),(15,75264635363083714307678375),(16,1515673),(17,828762948898119827),(18,101167352062118),(19,1116998271375687822),(20,8412584591307564245134),(21,66528239034471),(22,8486335540454650929254),(23,66528037634104),(24,1116998273120665735),(25,594259279229733383511183319057),(26,9150666051479267508390),(27,1121501872748019825),(28,68915892994512862766760083),(30,7121267470701444776086),(34,1117024664486740134),(35,564556275254132233777798439050),(39,6752296548333794738314),(40,105563452260494),(46,11879669898),(49,569514986734718517448069439622),(73,596756620066319953411897024646),(75,12081062034),(81,8523413693231168536710),(99,31133418919791602235465750),(135,161630893957126),(137,91819019944070),(140,227),(142,99515601338502),(153,1121523315976364201),(193,12322816898391328563207),(209,1080992019110232232),(216,91819892498566),(237,864787346394071183),(257,127008761258150),(328,9187505493132019638479),(336,1080987070167130256),(344,134704537428114),(348,64681700750439767429480477),(404,828762947153215635),(420,1044962120432017583),(433,16443138194),(446,1026919683100868776),(470,14499591230488700059682),(488,8486466158039661658246),(495,3481969),(502,1080944184179867760),(521,3481935),(526,3383639),(542,3481959),(546,3481963),(549,824254948606820487),(560,594278926562126282770917613712),(562,4169450602750334599185),(571,1860035030454681622),(624,105562915291270),(695,3383655),(696,9150621011627119288416),(707,1585329197751664657),(708,968374535870169230),(715,3514721),(717,111613316259918),(721,3579064714900986707990),(723,932341340804694166),(731,1040432130981970062),(739,16711983288),(747,8486466158035635101830),(753,869292046606909552),(757,1657386792460615728),(761,936862535503962271),(763,87421241942158),(777,1121530462130938039),(781,1040432681274695830),(782,788210208669253766),(787,828762947891486858),(792,8412584591307564245127),(795,105565197271208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s390224,get4 s390224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s390224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x2ac01b81730bed 0x40038531001e 0x1e00a80130022 0x169c007c0ab0651) (w 0xde0308017009e 0x4640ab81330339 0xf442f985b700e6 0xc06c82530b12)) (q (w 0x10e2908061006e 0x149407f80250339 0x464051852b018e 0xc2c4809b0a46) (w 0x58402e803b0386 0x6c00c817102de 0xe0c00a804304de 0x9600080110026))) (q (q (w 0xe2413883690685 0x10841ef8413087a 0x3bc095809b059a 0x6402a80d902fe) (w 0x6c00980110302 0x3ba024c21b002a 0x44c0b981b10156 0x1400b404d8c4e)) (q (w 0x1242954005809a 0xe0c02180250b6e 0x15406c85890a46 0x4c0008011000a) (w 0x1c298852d002a 0xc24136804a800b 0x31c2aa40258082 0x26c00d80190092)))) (q (q (q (w 0x4c02a80d901de 0xdcc2324041802a 0x122c2a985610087 0x12600881810032) (w 0x14e429f80430905 0x10e00881810032 0x12e25882b90a89 0xac402182530049)) (q (w 0x5fc024801f0082 0x62400481950b6e 0x3cc0258383000e 0x3642c480050202) (w 0x5400980550002 0x7e00881810036 0x68c17c84610145 0xd8c30983c10482))) (q (q (w 0x7c0b7803f037e 0x2400181950232 0x40407780a50b12 0x15406c8007031e) (w 0xe0c0088005002a 0x150a004c0010026 0xd242b280c70bae 0x10b41ef838b069a)) (q (w 0x15642d1831f042a 0x26c08080090a9a 0x15406c858901de 0x60400080190006) (w 0x1400d80130022 0x157c0234009802a 0x7c2e38046803f 0x1c00a80010012))))) (q (q (q (q (w 0x4c002818f0312 0x36407740058022 0x1e00a801300aa 0x7141a3833306f9) (w 0xd341a7802d026e 0x1400081c7005e 0x44009818f0312 0x5cc00780ee8013)) (q (w 0x400481c3002e 0x260088013002a 0x3e0e78023002d 0x5400080070012) (w 0x5cc01340078026 0x4c00880010386 0x141d78007002a 0x71409b852a8013))) (q (q (w 0x79401781a9069e 0x240e38021029e 0x4c0088001000e 0x168a003c005075e) (w 0x3fc1a48525042a 0xd341a7819d0a56 0x53c0f2802f0246 0xe0c0088019038e)) (q (w 0x141d7809b0036 0x2d42918013014a 0x2600a8001000e 0xe0c0228121012d) (w 0x141d78009037e 0x400a80070156 0x86c23b84488013 0x18c1a785210716)))) (q (q (q (w 0x640bf80090a56 0x26c00d80110302 0x138400981db000a 0x2d429180ab0162) (w 0x2600a8001000e 0xb2c00fc397067d 0xe2c224841d0ade 0x4dc295802b069e)) (q (w 0x6429180090256 0x6c00980110302 0x1c05a809b000a 0x7a004c0150002) (w 0x1074165856f0256 0x64003809b0892 0x154a00fc005003a 0x7c24585870202))) (q (q (w 0x4dc0048195002a 0x165c00080130022 0x15c200fc01908a6 0xd3c24585870202) (w 0x642298597003e 0x65400a8005075e 0x4c00881370012 0x17ac2b0401f8002)) (q (w 0x60400f838b069e 0x4409b80050036 0x151200fc0010026 0x114c2cb85870202) (w 0x12142a3834f0716 0x60400c8137003e 0x1c05a80050036 0x240ca80150002)))))) (q (q (q (q (q (w 0x72003c0110026 0x12200dc0050742 0x4400481950202 0x6c1a780150026) (w 0x63c0038045000a 0xe0c00283af0012 0xbe2002c0130022 0x184c2f982910542)) (q (w 0x46410180350146 0x6fc2c480a5035e 0x73c01f803b0c36 0xc02a800b02fe) (w 0x73c3184007826e 0x65c2ae83ed002e 0x2401c86268013 0x6240c7855d000e))) (q (q (w 0x1e09b8195032e 0x71401880ab0239 0x431381a903a6 0x14bc0c9818d0c6e) (w 0x260088013000a 0xd1c051838d0be5 0xfc01d85890232 0x24001805502fe)) (q (w 0x409b80070a5e 0x1e00280130022 0x43c1f983790759 0xdc41c782830306) (w 0xd340bf815506da 0xd0c19e812b0282 0x1084209843d088a 0x149c26f8019059a)))) (q (q (q (w 0x18dc0d281990902 0x142978193031a 0x148c10d80110026 0x14ac19380010b12) (w 0x26c0284009800e 0x1484004c52d0012 0x1429780130126 0x2e0008589000e)) (q (w 0x3bc02780090b35 0x2600980010016 0x2400980d70c39 0x712004c00901b2) (w 0x76c0b980ab0342 0x63431b80010012 0x4c002852f0326 0x16c22540098022))) (q (q (w 0x4c00080090006 0x73c06c80368007 0x65c2ae80610052 0x40088013000a) (w 0x175c02740098006 0x242c480ef0162 0x4c003800100c2 0xcc08085568013)) (q (w 0x158c0ca848d01de 0x65c0048541000e 0x1400880130006 0x260098055000f) (w 0x2e00681a10079 0x16c0b983ed0156 0x6240008009000e 0xc0cb855d031e))))) (q (q (w 0x1e00280110026 0x5cc076800b07d9 0x15740c7818900b6 0x3c0144009832e) (w 0x65c2ae80010012 0x1400880130006 0x600380d9000e 0x1400085e30981)) (w 0x110026 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  intro h29 h31 h55 h57 h59 h61 h62 h80 h95 h97 h109 h111 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have good : Claims4 f s390224 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1663 1) 34),Z3639,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z443 65),(R (R Z2010 u111 111) u119 119),(R Z3903 u32 32),(R u65 Z443 65)⟩,⟨(R u80 Z813 80),(R u125 (R u109 Z2310 109) 125),(R Z4028 u23 23),(R u80 Z813 80)⟩,⟨Z1182,(R (R Z2804 u117 117) u126 126),Z1182,Z1182⟩⟩,⟨⟨Z139,Z1770,Z3721,Z139⟩,⟨(R (R Z538 u15 15) u27 27),Z2063,Z3934,(R (R Z538 u15 15) u27 27)⟩,⟨(R u82 Z907 82),(R u80 Z2476 80),(R Z4067 u32 32),(R u82 Z907 82)⟩,⟨Z1264,(R u62 (R u57 Z2966 57) 62),Z1264,Z1264⟩⟩,⟨⟨Z244,(R u98 Z1839 98),Z3801,Z244⟩,⟨(R Z587 u16 16),(R u98 Z2160 98),(R (R Z3966 u15 15) u32 32),(R Z587 u16 16)⟩,⟨(R u18 Z974 18),(R (R Z2619 u55 55) u59 59),Z4110,(R u18 Z974 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z346,(R u34 Z1924 34),Z3861,Z346⟩,⟨(R Z694 u16 16),Z2233,(R Z3988 u32 32),(R Z694 u16 16)⟩,⟨(R u82 Z1103 82),Z2691,(R Z4153 u117 117),(R u82 Z1103 82)⟩,⟨Z1433,Z3337,Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1719 34),Z3658,(R u65 Z28 65)⟩,⟨(R u65 Z450 65),Z2020,Z3911,(R u65 Z450 65)⟩,⟨(R u80 Z822 80),(R (R u109 Z2324 109) u111 111),(R (R Z4035 u27 27) u32 32),(R u80 Z822 80)⟩,⟨Z1210,(R (R Z2883 u55 55) u64 64),Z1210,Z1210⟩⟩,⟨⟨(R Z190 u66 66),Z1791,Z3759,(R Z190 u66 66)⟩,⟨Z548,(R Z2086 u45 45),(R Z3943 u23 23),Z548⟩,⟨(R u82 (R Z916 u66 66) 82),Z2511,(R Z4072 u32 32),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1316 82),(R u62 Z2978 62),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1868,Z3826,(R Z295 u66 66)⟩,⟨(R u80 Z597 80),(R (R Z2191 u47 47) u59 59),(R Z3972 u15 15),(R u80 Z597 80)⟩,⟨(R u82 Z998 82),(R (R Z2645 u119 119) u123 123),(R Z4119 u117 117),(R u82 Z998 82)⟩,⟨Z1410,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z1410,Z1410⟩⟩,⟨⟨Z372,(R u98 Z1944 98),Z3873,Z372⟩,⟨(R u80 Z752 80),Z2250,Z4000,(R u80 Z752 80)⟩,⟨(R u82 Z1115 82),Z2706,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u31 (R u29 Z1458 29) 31),Z3458,(R u31 (R u29 Z1458 29) 31),(R u31 (R u29 Z1458 29) 31)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1739 98),Z3683,(R u1 Z99 1)⟩,⟨Z471,Z2039,Z3918,Z471⟩,⟨(R u18 (R u1 Z840 1) 18),(R u62 Z2345 62),(R Z4041 u27 27),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1214,(R (R Z2907 u119 119) u128 128),Z1214,Z1214⟩⟩,⟨⟨(R u65 Z221 65),Z1799,Z3763,(R u65 Z221 65)⟩,⟨Z555,(R (R Z2114 u97 97) u121 121),Z3950,Z555⟩,⟨Z950,(R u34 (R u18 Z2561 18) 34),(R Z4077 u32 32),Z950⟩,⟨(R u82 Z1329 82),(R (R Z3092 u59 59) u64 64),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z307,(R u109 Z1887 109),Z3830,Z307⟩,⟨Z618,Z2211,(R (R Z3976 u15 15) u117 117),Z618⟩,⟨(R u82 Z1009 82),Z2653,Z4134,(R u82 Z1009 82)⟩,⟨Z1423,Z3318,Z1423,Z1423⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z1979 u47 47) u55 55),Z3877,(R u80 Z388 80)⟩,⟨(R u80 Z804 80),Z2257,(R (R Z4017 u23 23) u27 27),(R u80 Z804 80)⟩,⟨Z1158,Z2753,Z1158,Z1158⟩,⟨Z1538,Z3496,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1752,Z3703,(R u65 Z127 65)⟩,⟨(R Z511 u66 66),Z2051,(R Z3923 u27 27),(R Z511 u66 66)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2435,(R (R Z4045 u27 27) u117 117),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1218,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1218,Z1218⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1828 98),Z3786,(R u65 Z233 65)⟩,⟨Z560,(R u98 Z2151 98),(R Z3961 u15 15),Z560⟩,⟨Z962,(R u98 (R u82 Z2587 82) 98),Z4105,Z962⟩,⟨Z1375,Z3111,Z1375,Z1375⟩⟩,⟨⟨Z342,(R u34 Z1911 34),Z3839,Z342⟩,⟨(R u109 Z659 109),(R (R Z2222 u111 111) u123 123),(R Z3982 u23 23),(R u109 Z659 109)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2678,Z4139,(R (R Z1074 u93 93) u117 117)⟩,⟨Z1427,Z3327,Z1427,Z1427⟩⟩,⟨⟨(R u1 Z421 1),Z1991,Z3896,(R u1 Z421 1)⟩,⟨(R u80 Z809 80),Z2271,(R Z4023 u23 23),(R u80 Z809 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u62 Z2762 62),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1551 u93 93) u126 126),Z3613,(R (R Z1551 u93 93) u126 126),(R (R Z1551 u93 93) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1666 1) 34),Z3641,(R u65 Z24 65)⟩,⟨(R u65 Z446 65),Z2011,Z3906,(R u65 Z446 65)⟩,⟨(R u80 Z815 80),(R u125 (R u109 Z2312 109) 125),(R (R Z4029 u23 23) u117 117),(R u80 Z815 80)⟩,⟨Z1198,Z2859,Z1198,Z1198⟩⟩,⟨⟨Z146,Z1777,Z3722,Z146⟩,⟨Z539,Z2064,(R Z3935 u117 117),Z539⟩,⟨(R u82 Z910 82),(R u80 Z2479 80),(R Z4068 u32 32),(R u82 Z910 82)⟩,⟨(R (R Z1286 u93 93) u121 121),(R u57 Z2968 57),(R (R Z1286 u93 93) u121 121),(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨Z249,(R u98 Z1841 98),Z3803,Z249⟩,⟨(R Z588 u16 16),(R u98 Z2163 98),(R Z3967 u15 15),(R Z588 u16 16)⟩,⟨(R u18 Z981 18),(R (R Z2620 u55 55) u59 59),Z4112,(R u18 Z981 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3120 u123 123) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z348,(R u98 Z1937 98),Z3863,Z348⟩,⟨(R Z695 u16 16),Z2236,Z3995,(R Z695 u16 16)⟩,⟨(R u82 Z1107 82),Z2696,Z4154,(R u82 Z1107 82)⟩,⟨Z1438,Z3399,Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R Z1729 u2 2) 34),Z3670,(R u65 Z29 65)⟩,⟨(R u65 Z452 65),Z2021,Z3912,(R u65 Z452 65)⟩,⟨(R u80 Z823 80),Z2329,(R Z4036 u27 27),(R u80 Z823 80)⟩,⟨Z1211,(R (R Z2884 u55 55) u64 64),Z1211,Z1211⟩⟩,⟨⟨(R Z191 u66 66),(R Z1794 u97 97),Z3760,(R Z191 u66 66)⟩,⟨Z550,(R u109 Z2091 109),(R Z3944 u27 27),Z550⟩,⟨Z917,(R (R (R Z2539 u97 97) u117 117) u121 121),(R Z4073 u32 32),Z917⟩,⟨(R u82 Z1319 82),Z3007,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z299 u66 66),(R Z1877 u45 45),Z3827,(R Z299 u66 66)⟩,⟨(R u80 Z603 80),(R (R Z2193 u47 47) u59 59),(R Z3973 u15 15),(R u80 Z603 80)⟩,⟨(R u82 Z999 82),(R (R Z2646 u119 119) u123 123),Z4120,(R u82 Z999 82)⟩,⟨Z1414,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z1414,Z1414⟩⟩,⟨⟨(R Z375 u16 16),(R u98 Z1948 98),Z3874,(R Z375 u16 16)⟩,⟨(R u80 Z755 80),Z2253,Z4006,(R u80 Z755 80)⟩,⟨(R u82 Z1120 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1500,Z3488,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3684,(R u65 Z117 65)⟩,⟨Z472,Z2040,(R Z3919 u15 15),Z472⟩,⟨(R u82 (R u65 Z859 65) 82),(R u62 Z2348 62),(R Z4042 u27 27),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1215,(R (R Z2909 u119 119) u128 128),Z1215,Z1215⟩⟩,⟨⟨(R u65 Z226 65),Z1824,Z3764,(R u65 Z226 65)⟩,⟨Z556,Z2140,Z3952,Z556⟩,⟨Z952,(R u98 (R u82 Z2577 82) 98),Z4081,Z952⟩,⟨(R u82 Z1332 82),(R (R Z3093 u59 59) u64 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z334,(R u109 Z1893 109),Z3831,Z334⟩,⟨(R u29 Z624 29),(R (R Z2217 u111 111) u123 123),(R Z3977 u15 15),(R u29 Z624 29)⟩,⟨(R u82 Z1011 82),Z2657,Z4135,(R u82 Z1011 82)⟩,⟨Z1424,Z3319,Z1424,Z1424⟩⟩,⟨⟨(R u80 Z399 80),(R (R Z1982 u47 47) u55 55),Z3878,(R u80 Z399 80)⟩,⟨(R u80 Z806 80),Z2258,(R (R Z4019 u23 23) u32 32),(R u80 Z806 80)⟩,⟨Z1161,(R u62 Z2755 62),Z1161,Z1161⟩,⟨Z1540,Z3500,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1763,Z3708,(R u65 Z128 65)⟩,⟨Z512,Z2054,(R Z3925 u32 32),Z512⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4046 u27 27),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1223,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1223,Z1223⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1829 98),Z3787,(R u65 Z237 65)⟩,⟨Z562,(R u98 Z2152 98),(R Z3962 u15 15),Z562⟩,⟨Z966,Z2594,Z4107,Z966⟩,⟨Z1381,Z3112,Z1381,Z1381⟩⟩,⟨⟨Z343,(R u34 Z1912 34),Z3858,Z343⟩,⟨(R Z665 u93 93),Z2223,(R Z3983 u27 27),(R Z665 u93 93)⟩,⟨(R (R Z1075 u93 93) u117 117),Z2681,Z4142,(R (R Z1075 u93 93) u117 117)⟩,⟨Z1428,Z3328,Z1428,Z1428⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z2005 u111 111) u119 119),(R Z3897 u15 15),(R u1 Z426 1)⟩,⟨(R u80 Z810 80),Z2275,(R Z4025 u23 23),(R u80 Z810 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u62 Z2767 62),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u80 Z1644 80),Z3620,(R u80 Z1644 80),(R u80 Z1644 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1668 1) 34),Z3642,(R u65 Z25 65)⟩,⟨(R u65 Z447 65),Z2014,Z3907,(R u65 Z447 65)⟩,⟨(R u80 Z819 80),(R u125 (R u109 Z2321 109) 125),(R Z4030 u23 23),(R u80 Z819 80)⟩,⟨Z1201,(R (R Z2880 u55 55) u64 64),Z1201,Z1201⟩⟩,⟨⟨Z158,Z1780,Z3756,Z158⟩,⟨Z544,(R u57 Z2067 57),Z3938,Z544⟩,⟨(R u82 Z912 82),(R (R Z2482 u111 111) u128 128),(R Z4070 u32 32),(R u82 Z912 82)⟩,⟨Z1288,(R u62 (R u57 Z2971 57) 62),Z1288,Z1288⟩⟩,⟨⟨Z261,Z1852,Z3806,Z261⟩,⟨(R Z591 u16 16),Z2166,(R Z3969 u15 15),(R Z591 u16 16)⟩,⟨(R u18 Z985 18),Z2630,Z4115,(R u18 Z985 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3122 u123 123) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z349,(R u98 Z1942 98),Z3866,Z349⟩,⟨(R Z697 u16 16),Z2241,Z3996,(R Z697 u16 16)⟩,⟨(R u82 Z1109 82),Z2697,Z4156,(R u82 Z1109 82)⟩,⟨Z1446,Z3427,Z1446,Z1446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1735 98),Z3680,(R u65 Z31 65)⟩,⟨Z455,Z2030,Z3914,Z455⟩,⟨(R u80 Z825 80),Z2342,(R Z4038 u27 27),(R u80 Z825 80)⟩,⟨Z1212,Z2904,Z1212,Z1212⟩⟩,⟨⟨Z194,(R Z1795 u97 97),Z3761,Z194⟩,⟨Z551,Z2094,(R Z3946 u32 32),Z551⟩,⟨(R (R Z938 u23 23) u27 27),(R u34 (R u18 Z2551 18) 34),(R (R Z4074 u32 32) u117 117),(R (R Z938 u23 23) u27 27)⟩,⟨(R u82 Z1322 82),(R (R Z3016 u121 121) u126 126),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z300,(R u109 Z1880 109),Z3828,Z300⟩,⟨(R u80 Z608 80),(R (R Z2195 u47 47) u59 59),(R Z3974 u15 15),(R u80 Z608 80)⟩,⟨(R u82 Z1000 82),Z2647,Z4122,(R u82 Z1000 82)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z1949 98),Z3875,(R Z378 u16 16)⟩,⟨Z761,Z2254,Z4010,Z761⟩,⟨Z1126,(R (R Z2722 u55 55) u61 61),Z1126,Z1126⟩,⟨(R u29 Z1506 29),Z3489,(R u29 Z1506 29),(R u29 Z1506 29)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1746,Z3686,(R u65 Z125 65)⟩,⟨(R Z507 u66 66),Z2043,Z3921,(R Z507 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z2356 109),(R Z4043 u27 27),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1216,(R (R Z2910 u119 119) u128 128),Z1216,Z1216⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1826 98),Z3773,(R u65 Z231 65)⟩,⟨Z557,(R u98 Z2145 98),Z3955,Z557⟩,⟨Z960,(R u98 (R u82 Z2583 82) 98),Z4085,Z960⟩,⟨Z1337,(R (R Z3094 u59 59) u64 64),Z1337,Z1337⟩⟩,⟨⟨Z340,(R (R Z1901 u97 97) u117 117),Z3833,Z340⟩,⟨(R u109 Z653 109),(R (R Z2219 u111 111) u123 123),(R Z3979 u15 15),(R u109 Z653 109)⟩,⟨Z1023,Z2664,(R Z4136 u117 117),Z1023⟩,⟨Z1425,Z3323,Z1425,Z1425⟩⟩,⟨⟨Z402,(R (R Z1983 u47 47) u55 55),Z3879,Z402⟩,⟨(R u80 Z807 80),Z2261,(R Z4020 u23 23),(R u80 Z807 80)⟩,⟨Z1167,Z2757,Z1167,Z1167⟩,⟨(R (R Z1549 u93 93) u126 126),Z3546,(R (R Z1549 u93 93) u126 126),(R (R Z1549 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1764,Z3716,(R u65 Z129 65)⟩,⟨Z516,Z2059,Z3929,Z516⟩,⟨(R u82 Z903 82),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z4048 u27 27),(R u82 Z903 82)⟩,⟨Z1234,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1234,Z1234⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1836 98),Z3789,(R u65 Z238 65)⟩,⟨Z567,(R u98 Z2154 98),(R (R Z3963 u15 15) u23 23),Z567⟩,⟨Z967,(R (R Z2615 u55 55) u59 59),Z4108,Z967⟩,⟨(R Z1388 u95 95),Z3117,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z344,(R u34 Z1916 34),Z3859,Z344⟩,⟨(R Z692 u16 16),Z2229,(R Z3984 u27 27),(R Z692 u16 16)⟩,⟨(R u18 Z1089 18),Z2682,Z4146,(R u18 Z1089 18)⟩,⟨Z1429,Z3333,Z1429,Z1429⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2008 u111 111) u119 119),(R Z3900 u23 23),(R u65 Z437 65)⟩,⟨(R u80 Z811 80),(R u125 (R u109 Z2308 109) 125),(R Z4026 u23 23),(R u80 Z811 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u62 Z2768 62),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u80 Z1649 80),Z3632,(R u80 Z1649 80),(R u80 Z1649 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1669 1) 34),Z3654,(R u65 Z26 65)⟩,⟨(R u65 Z449 65),Z2019,Z3909,(R u65 Z449 65)⟩,⟨(R u80 Z820 80),(R u125 (R u109 Z2322 109) 125),(R Z4032 u23 23),(R u80 Z820 80)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z2881 u55 55) u64 64),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩⟩,⟨⟨Z159,Z1789,Z3758,Z159⟩,⟨Z545,(R u57 Z2080 57),(R Z3940 u15 15),Z545⟩,⟨(R u82 Z914 82),(R u57 Z2499 57),(R Z4071 u32 32),(R u82 Z914 82)⟩,⟨(R u18 Z1303 18),(R u62 Z2977 62),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z262,Z1855,Z3823,Z262⟩,⟨(R u80 Z596 80),Z2170,(R Z3970 u15 15),(R u80 Z596 80)⟩,⟨(R u82 Z997 82),(R (R Z2642 u119 119) u123 123),Z4118,(R u82 Z997 82)⟩,⟨Z1394,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1394,Z1394⟩⟩,⟨⟨Z354,(R u98 Z1943 98),Z3868,Z354⟩,⟨(R u80 Z751 80),Z2242,Z3999,(R u80 Z751 80)⟩,⟨(R u82 Z1113 82),Z2699,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u31 (R u29 Z1448 29) 31),Z3439,(R u31 (R u29 Z1448 29) 31),(R u31 (R u29 Z1448 29) 31)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1736 98),Z3682,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z460,Z2031,Z3916,Z460⟩,⟨(R u18 (R u1 Z833 1) 18),Z2344,(R Z4039 u27 27),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1213,(R (R Z2906 u119 119) u128 128),Z1213,Z1213⟩⟩,⟨⟨(R u1 Z207 1),(R Z1796 u97 97),Z3762,(R u1 Z207 1)⟩,⟨Z554,(R u109 Z2103 109),Z3949,Z554⟩,⟨Z948,(R u34 (R u18 Z2560 18) 34),(R Z4075 u32 32),Z948⟩,⟨(R u82 Z1323 82),Z3071,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z304,Z1882,Z3829,Z304⟩,⟨Z615,Z2205,(R Z3975 u15 15),Z615⟩,⟨(R u82 Z1007 82),Z2652,Z4133,(R u82 Z1007 82)⟩,⟨Z1421,Z3317,Z1421,Z1421⟩⟩,⟨⟨(R Z379 u16 16),Z1958,Z3876,(R Z379 u16 16)⟩,⟨(R (R Z776 u95 95) u111 111),Z2255,Z4014,(R (R Z776 u95 95) u111 111)⟩,⟨Z1156,(R (R Z2726 u55 55) u61 61),Z1156,Z1156⟩,⟨(R u62 (R u29 Z1510 29) 62),Z3495,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1751,Z3688,(R u65 Z126 65)⟩,⟨(R Z510 u66 66),Z2045,(R Z3922 u23 23),(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2357 109),(R Z4044 u27 27),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1217,(R u57 Z2920 57),Z1217,Z1217⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1827 98),Z3784,(R u65 Z232 65)⟩,⟨Z558,(R u98 Z2148 98),Z3959,Z558⟩,⟨Z961,(R u98 (R u82 Z2586 82) 98),Z4103,Z961⟩,⟨Z1369,(R (R Z3096 u59 59) u64 64),Z1369,Z1369⟩⟩,⟨⟨Z341,(R u34 Z1910 34),Z3835,Z341⟩,⟨(R u109 Z657 109),(R (R Z2221 u111 111) u123 123),(R Z3981 u23 23),(R u109 Z657 109)⟩,⟨Z1052,Z2665,Z4137,Z1052⟩,⟨Z1426,Z3325,Z1426,Z1426⟩⟩,⟨⟨Z406,Z1985,Z3881,Z406⟩,⟨(R u80 Z808 80),Z2266,(R Z4022 u23 23),(R u80 Z808 80)⟩,⟨(R Z1176 u95 95),(R u62 Z2761 62),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z1550 u93 93) u126 126),Z3582,(R (R Z1550 u93 93) u126 126),(R (R Z1550 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1765,Z3719,(R u65 Z130 65)⟩,⟨Z521,Z2060,Z3931,Z521⟩,⟨(R u82 Z906 82),(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z4065 u32 32),(R u82 Z906 82)⟩,⟨Z1235,Z2965,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1837 98),Z3791,(R u65 Z239 65)⟩,⟨Z573,(R u98 Z2157 98),(R (R Z3964 u15 15) u27 27),Z573⟩,⟨(R u18 Z972 18),(R (R Z2616 u55 55) u59 59),(R Z4109 u117 117),(R u18 Z972 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z345,(R u34 Z1922 34),Z3860,Z345⟩,⟨(R Z693 u16 16),Z2230,(R Z3987 u32 32),(R Z693 u16 16)⟩,⟨(R u18 Z1094 18),Z2690,Z4150,(R u18 Z1094 18)⟩,⟨Z1430,Z3335,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2009 u111 111) u119 119),(R Z3901 u27 27),(R u65 Z440 65)⟩,⟨(R u80 Z812 80),(R u109 Z2309 109),(R Z4027 u23 23),(R u80 Z812 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2795,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3637,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
