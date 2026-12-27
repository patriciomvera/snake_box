import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2404594 : Store4 := (node (node (node (node (node (lf 155655) (lf 1396146674501828630) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 97316510998665) (lf 139101174472861) (lf 132507057856689) (lf 16912449566)) (node (lf 10404224881745549475850) (lf 6241755149) (lf 1958111) (lf 14362124374)) (node (lf 12483649674) (lf 119311441649815) (lf 3522881) (lf 12483649674))) (node (node (lf 13355786375) (lf 66524279136281) (lf 131407277777095) (lf 133050571571216)) (node (lf 10403111059) (lf 680003) (lf 134156727763122) (lf 117659421818926)) (node (lf 6936696433977169445004) (lf 183623408467982) (lf 3326217) (lf 16241279077)) (node (lf 1071953480082866342) (lf 66526963769369) (lf 3342675) (lf 1071953480082866342))) (node (node (lf 2885804043) (lf 1531963) (lf 108807751456828358694338600) (lf 133051108442136)) (node (lf 30238650327047) (lf 127007083520135) (lf 1693419988130267224) (lf 131953610063926)) (node (lf 319523) (lf 63227757764691) (lf 3178789) (lf 138554706460786)) (node (lf 62125695639569) (lf 14832722075) (lf 3162467) (lf 62125695639569))) (node (node (lf 112160656171146) (lf 1548349) (lf 139104396091597) (lf 133051376877596)) (node (lf 119307280507029) (lf 14564335817) (lf 1702428836518248506) (lf 117660629778496)) (node (lf 100067236438150) (lf 7852433429) (lf 3309875) (lf 100067236438150)) (node (lf 102816619585683) (lf 12839492372788570325020) (lf 3539313) (lf 102816619585683)))) (node (node (node (lf 1204363) (lf 101717107859607) (lf 860261) (lf 9663963152)) (node (lf 7674638247921714299016) (lf 175926223011896) (lf 1085498367919390896) (lf 12885426211)) (node (lf 12550643867) (lf 13758980237) (lf 3195139) (lf 133055269191766)) (node (lf 7315267629) (lf 999917878962176150) (lf 3227973) (lf 7315267629))) (node (node (lf 11208417415) (lf 11511308765289750265880) (lf 127008828350631) (lf 10200793112)) (node (lf 14161240211) (lf 11953940565911115726914) (lf 13724918087124272316500) (lf 11677810734)) (node (lf 8117414157133615890572) (lf 7584096337) (lf 3522833) (lf 131956831289446)) (node (lf 1450033) (lf 136903762043081) (lf 3490135) (lf 1450033))) (node (node (lf 5033517067) (lf 3959840795) (lf 136904835915977) (lf 10469269532)) (node (lf 118207768879251) (lf 1646665) (lf 136905641238745) (lf 105565599039546)) (node (lf 1315106069726691362) (lf 133605092925651) (lf 3326245) (lf 1315106069726691362)) (node (lf 132503030849681) (lf 14161633435) (lf 3457383) (lf 132503030849681))) (node (node (lf 2080514063) (lf 35738221912093) (lf 16175194343) (lf 11677319198)) (node (lf 6789122479188201341064) (lf 15638012041) (lf 8389369917) (lf 12885770304)) (node (lf 2751782921) (lf 14832836821) (lf 3506487) (lf 2751782921)) (node (lf 1515699) (lf 14832738461) (lf 3252619) (lf 1515699)))) (node (node (node (lf 2617319431) (lf 101167352135830) (lf 57731273252903) (lf 105562780467216)) (node (lf 1204243) (lf 106115557171361) (lf 7852679251) (lf 16107044899)) (node (lf 1286173) (lf 15906611405) (lf 3293443) (lf 15435874400)) (node (lf 11142049619144025096206) (lf 53332287348821) (lf 3342663) (lf 11142049619144025096206))) (node (node (lf 9740205152083657170950) (lf 16711622839) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 117108525703317) (lf 14228750536) (lf 16712114419) (lf 138550143057966)) (node (lf 157232243326990) (lf 53331750395921) (lf 3244315) (lf 16107044970)) (node (lf 62125695688745) (lf 136903761928345) (lf 3293533) (lf 62125695688745))) (node (node (lf 11476787339) (lf 103916399583387) (lf 7315742819) (lf 105563585773596)) (node (lf 118209782145171) (lf 4899528713) (lf 136904768684216) (lf 12483076154)) (node (lf 56628540203047) (lf 133605092909203) (lf 3326247) (lf 56628540203047)) (node (lf 131953275027600) (lf 120960373571738) (lf 3342697) (lf 131953275027600))) (node (node (lf 25840603750407) (lf 12953559227) (lf 1974385) (lf 14362001438)) (node (lf 7969822190145161576584) (lf 13758980235) (lf 139104664527037) (lf 138551351017536)) (node (lf 7046832169) (lf 48934106488855) (lf 3326265) (lf 7046832169)) (node (lf 1548473) (lf 1827031) (lf 3473785) (lf 1548473)))) (node (node (node (lf 4764852231) (lf 35737953558569) (lf 1612345298024710182) (lf 9664503824)) (node (lf 5570224147) (lf 106115490054304) (lf 134706483716275) (lf 100067235512366)) (node (lf 10478164998020038606860) (lf 5436399631) (lf 3482023) (lf 16643981408)) (node (lf 1360112928808026126) (lf 66526426882121) (lf 3490127) (lf 1360112928808026126))) (node (node (lf 110511187435657) (lf 12953526425) (lf 66528037642343) (lf 10201333784)) (node (lf 47830836387863) (lf 5839052807) (lf 16980582645) (lf 117659958689846)) (node (lf 106113677861009) (lf 132505178579089) (lf 3440927) (lf 133057014022256)) (node (lf 35737416605713) (lf 14967087315) (lf 3473761) (lf 35737416605713))) (node (node (lf 9887797121271134789642) (lf 103366643826842) (lf 7181262891) (lf 10469810204)) (node (lf 963870385950048390) (lf 5973286921) (lf 1024059) (lf 133053390143546)) (node (lf 100617059360903) (lf 7852433491) (lf 3457327) (lf 100617059360903)) (node (lf 12282388627) (lf 53332555767837) (lf 3375473) (lf 12282388627))) (node (node (lf 95667109314694) (lf 16980091067) (lf 1657386792527921200) (lf 868382)) (node (lf 17044376608779) (lf 5167996941) (lf 139104597409980) (lf 16241279043)) (node (lf 58827831894059) (lf 1540278906820018198) (lf 3375425) (lf 58827831894059)) (node (lf 2007189) (lf 193520556802128) (lf 3219847) (lf 2007189))))) (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501730326) (lf 1884387) (lf 83572547584016)) (node (lf 114910844559497) (lf 16980091037) (lf 1085498367919587536) (lf 11677319203)) (node (lf 10537361555) (lf 14027432139) (lf 1949918) (lf 126458199326806)) (node (lf 4094009387) (lf 122609976631447) (lf 3547567) (lf 4094009387))) (node (node (lf 10134610055) (lf 66524816023593) (lf 131407277777063) (lf 136349106503696)) (node (lf 12013723795) (lf 811075) (lf 133605831098546) (lf 11677728814)) (node (lf 8117288054694580748428) (lf 1712209) (lf 3293453) (lf 16643981413)) (node (lf 1071953480082866318) (lf 103972048106303450790821912) (lf 3359063) (lf 1071953480082866318))) (node (node (lf 5033287691) (lf 4094124083) (lf 108807751488355205353373736) (lf 136349643374616)) (node (lf 47830836371463) (lf 127008023044231) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 352291) (lf 63227757748243) (lf 3195173) (lf 138555109113976)) (node (lf 62126769446929) (lf 14967005387) (lf 3342691) (lf 62126769446929))) (node (node (lf 1171471) (lf 35738222026797) (lf 16913400045) (lf 136349911810076)) (node (lf 119307817394327) (lf 15638077641) (lf 2072701) (lf 12885688384)) (node (lf 126455515504774) (lf 14564368595) (lf 3326259) (lf 126455515504774)) (node (lf 133603213631667) (lf 16980353237) (lf 3277173) (lf 133603213631667)))) (node (node (node (lf 9799024774) (lf 100617327796375) (lf 893029) (lf 95667175669776)) (node (lf 7674638256168252850316) (lf 175926223011888) (lf 1085498367650955440) (lf 14362001443)) (node (lf 12550627475) (lf 14832771277) (lf 3227907) (lf 136353804124246)) (node (lf 4094009357) (lf 999917878962077846) (lf 3260741) (lf 4094009357))) (node (node (lf 13355901063) (lf 11511308769138242289688) (lf 131407143297191) (lf 10200834072)) (node (lf 14161436819) (lf 1679561) (lf 13724936101522781798484) (lf 131953073193006)) (node (lf 17044242358287) (lf 6510223377) (lf 3424537) (lf 133056342933606)) (node (lf 35737416622125) (lf 119311441666201) (lf 3539287) (lf 35737416622125))) (node (node (lf 10403029131) (lf 3959775259) (lf 136905372803273) (lf 95667980976156)) (node (lf 100615582834823) (lf 5436416071) (lf 136905574121688) (lf 12482797626)) (node (lf 1368103) (lf 16309199059) (lf 3162407) (lf 1368103)) (node (lf 132504104607889) (lf 122060556353738) (lf 3506535) (lf 132504104607889))) (node (node (lf 3154255887) (lf 68723839311917) (lf 16175194287) (lf 12214255646)) (node (lf 7969714099905612644488) (lf 8560262142083443769480) (lf 68727329235005) (lf 131954281152576)) (node (lf 7046766631) (lf 16443449557) (lf 3522871) (lf 7046766631)) (node (lf 1548467) (lf 16980353181) (lf 3375481) (lf 1548467)))) (node (node (node (lf 4764803079) (lf 101167352037526) (lf 1612345848116297798) (lf 9664225296)) (node (lf 1812111379) (lf 106115557105825) (lf 7852679219) (lf 16241279011)) (node (lf 33537051025429) (lf 14832738445) (lf 3326211) (lf 868448)) (node (lf 1360113478899417126) (lf 53332287348809) (lf 3359055) (lf 1360113478899417126))) (node (node (lf 84122371432583) (lf 106115288719513) (lf 1071984270166769830) (lf 105563317338136)) (node (lf 1237015) (lf 1630279) (lf 139104664576213) (lf 102266795671606)) (node (lf 88521223381137) (lf 62128917192777) (lf 3391773) (lf 16241279082)) (node (lf 35737416622097) (lf 1117012018962530504) (lf 3318163) (lf 35737416622097))) (node (node (lf 11476885643) (lf 102816351084699) (lf 7315742795) (lf 10469531676)) (node (lf 118209782145159) (lf 7047094345) (lf 1121530463204868280) (lf 126456320278586)) (node (lf 88858040197222780681601030) (lf 16309182611) (lf 3162411) (lf 88858040197222780681601030)) (node (lf 1466419) (lf 122059885199514) (lf 3309933) (lf 1466419))) (node (node (lf 2080497671) (lf 106115557187741) (lf 62129722499121) (lf 786462)) (node (lf 7969822190145161560200) (lf 13691871370) (lf 139104664395965) (lf 14362001475)) (node (lf 3825541129) (lf 1540279456911474758) (lf 3391803) (lf 3825541129)) (node (lf 2007225) (lf 53332555800657) (lf 3506553) (lf 2007225)))) (node (node (node (lf 2617434119) (lf 35737953558553) (lf 131407277777123) (lf 126453501706256)) (node (lf 3422773267) (lf 106115489988768) (lf 134706483585203) (lf 102266258800686)) (node (lf 121506840682651) (lf 183623811153990) (lf 3514795) (lf 16912449632)) (node (lf 97318524510375) (lf 66526426882073) (lf 3539279) (lf 97318524510375))) (node (node (lf 109960827576454) (lf 16711688377) (lf 66527500754985) (lf 10201374744)) (node (lf 47832447000599) (lf 98531217821732469624815622) (lf 16712114389) (lf 12214599734)) (node (lf 88521156264080) (lf 132505178546321) (lf 3473695) (lf 136355548954736)) (node (lf 62126769446957) (lf 14967087259) (lf 3490145) (lf 62126769446957))) (node (node (lf 112710479093899) (lf 103366643761306) (lf 1941613) (lf 126454307012636)) (node (lf 1253401) (lf 7047028745) (lf 942187) (lf 136351925076026)) (node (lf 127005875364007) (lf 7852466261) (lf 3506479) (lf 127005875364007)) (node (lf 16308953267) (lf 68725987057741) (lf 3457393) (lf 16308953267))) (node (node (lf 1187857) (lf 139100906021021) (lf 1657386792527724592) (lf 16107044894)) (node (lf 32437673631771) (lf 6241787981) (lf 139104597278908) (lf 16643981379)) (node (lf 90068884532266470469812234) (lf 122610110882003) (lf 3440961) (lf 90068884532266470469812234)) (node (lf 1499191) (lf 193520556769360) (lf 3342715) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 1396146124410372118) (lf 1982691) (lf 85771570872336)) (node (lf 6493974569610265067656) (lf 1581121) (lf 1085498367919587504) (lf 12214255651)) (node (lf 102814874558603) (lf 14832738507) (lf 3162371) (lf 14362165334)) (node (lf 3020251149) (lf 999917878962176198) (lf 3178821) (lf 3020251149))) (node (node (lf 11208351879) (lf 66524816023577) (lf 131407143526599) (lf 138548129792016)) (node (lf 14161207443) (lf 696393) (lf 2007157) (lf 11677769774)) (node (lf 8117414157133615939732) (lf 6510223437) (lf 3457297) (lf 16912449637)) (node (lf 1071953480082833550) (lf 136903762043093) (lf 3424599) (lf 1071953480082833550))) (node (node (lf 2885902347) (lf 4094124075) (lf 136905372803303) (lf 138548666662936)) (node (lf 47832447049751) (lf 117661167575174) (lf 1693419988130136120) (lf 136351656640566)) (node (lf 417827) (lf 12470512450370236071954) (lf 3260709) (lf 417827)) (node (lf 106114751783057) (lf 14967005339) (lf 3359079) (lf 106114751783057))) (node (node (lf 17043571204103) (lf 35738222026781) (lf 16108069068) (lf 138548935098396)) (node (lf 101715094462601) (lf 15638143177) (lf 8389566557) (lf 12885729344)) (node (lf 3288670247) (lf 14832804051) (lf 3359031) (lf 3288670247)) (node (lf 133602945163411) (lf 14832803997) (lf 3309941) (lf 133602945163411)))) (node (node (node (lf 1105927) (lf 828762948696850582) (lf 958565) (lf 100065222246416)) (node (lf 7674638256168252850312) (lf 175926222979120) (lf 1990771) (lf 786467)) (node (lf 12550627467) (lf 15906513101) (lf 3260675) (lf 138552827412566)) (node (lf 1433647) (lf 999917328870719638) (lf 3293509) (lf 1433647))) (node (node (lf 13356032135) (lf 12953526455) (lf 1071984270166999238) (lf 95667712540696)) (node (lf 46731190542357) (lf 1745097) (lf 139104933028083) (lf 133052584837166)) (node (lf 157232243359766) (lf 7583965201) (lf 3490073) (lf 136354877866086)) (node (lf 62125695688749) (lf 136903762043033) (lf 3211609) (lf 62125695688749))) (node (node (lf 11476770955) (lf 11584825526706189451290) (lf 131957033582792) (lf 100066027552796)) (node (lf 118207768879239) (lf 5973286983) (lf 136905574121656) (lf 117660227125306)) (node (lf 30239724216359) (lf 16309215443) (lf 3211559) (lf 30239724216359)) (node (lf 105564995960976) (lf 122060556353690) (lf 3211625) (lf 105564995960976))) (node (node (lf 25840603750411) (lf 68723839311901) (lf 16040911023) (lf 12482723870)) (node (lf 7969822190145161576596) (lf 1663051) (lf 14020088509751603462204) (lf 133053792796736)) (node (lf 3825606697) (lf 16443482325) (lf 3178809) (lf 3825606697)) (node (lf 1466517) (lf 139103053652125) (lf 3424633) (lf 1466517)))) (node (node (node (lf 1543626759) (lf 100617260679318) (lf 1612345848116297766) (lf 117657408552976)) (node (lf 3422724115) (lf 106115288670369) (lf 64329148424243) (lf 16643981347)) (node (lf 51131384569883) (lf 15906480269) (lf 3350935) (lf 16107044960)) (node (lf 1360113478899417102) (lf 66526963769431) (lf 3440975) (lf 1360113478899417102))) (node (node (lf 110510650499207) (lf 136902151184567) (lf 1071983720075411622) (lf 10201096216)) (node (lf 17044108140563) (lf 5839069255) (lf 16980549875) (lf 105565330604086)) (node (lf 106113677893785) (lf 53331750363153) (lf 3359007) (lf 16643981418)) (node (lf 62126769446959) (lf 977398781112287384) (lf 3375457) (lf 62126769446959))) (node (node (lf 13624369291) (lf 846779546229620890) (lf 7315742763) (lf 117658213859356)) (node (lf 819738705199775878) (lf 5436416009) (lf 1024115) (lf 12483117114)) (node (lf 88859811084653856798556166) (lf 1089988771796639890) (lf 3359023) (lf 88859811084653856798556166)) (node (lf 11289920815357025861650) (lf 1810525) (lf 3342701) (lf 11289920815357025861650))) (node (node (lf 3154370575) (lf 139101174472891) (lf 62129454063665) (lf 827422)) (node (lf 1269787) (lf 1679437) (lf 139104127525053) (lf 786499)) (node (lf 7046897705) (lf 1540279456911474710) (lf 3277117) (lf 7046897705)) (node (lf 1548437) (lf 1585320401323098192) (lf 3539321) (lf 1548437)))) (node (node (node (lf 10134560903) (lf 66524816023607) (lf 128108608643271) (lf 9664544784)) (node (lf 5570256915) (lf 106115221553312) (lf 134156727894226) (lf 105564793733166)) (node (lf 86322065875085) (lf 183623811153934) (lf 3547567) (lf 868453)) (node (lf 131403519221931) (lf 66526963769429) (lf 3162451) (lf 131403519221931))) (node (node (lf 1138699) (lf 16711622809) (lf 66528037642281) (lf 10201415704)) (node (lf 30238650327059) (lf 127008023060679) (lf 2039929) (lf 12214640694)) (node (lf 105563922071704) (lf 114912656949392) (lf 3490079) (lf 138554572243056)) (node (lf 35737416572945) (lf 14832787659) (lf 3514795) (lf 35737416572945))) (node (node (lf 112710479126669) (lf 846779546229620890) (lf 110016382146554406048989228) (lf 10469851164)) (node (lf 10330573028832560988180) (lf 14564270279) (lf 942139) (lf 138550948364346)) (node (lf 127005338427527) (lf 7852499029) (lf 3522863) (lf 127005338427527)) (node (lf 12550824083) (lf 53332555702301) (lf 3482023) (lf 12550824083))) (node (node (lf 10035389090457605750796) (lf 12953559197) (lf 1657386792259289136) (lf 16241279006)) (node (lf 32437673615379) (lf 7315529805) (lf 139104060407996) (lf 16912449603)) (node (lf 102816082649227) (lf 119311441748119) (lf 3473729) (lf 102816082649227)) (node (lf 31339772698647) (lf 1585320401323098192) (lf 3391869) (lf 31339772698647))))) (node (node (node (node (lf 1204359) (lf 101717107957911) (lf 827491) (lf 9663922192)) (node (lf 7674566190327676371080) (lf 35738222010417) (lf 8892402629997261095088) (lf 12482723875)) (node (lf 10537361547) (lf 15906480331) (lf 3187075) (lf 131955757547606)) (node (lf 4094042157) (lf 8191327264458147414166) (lf 3195205) (lf 4094042157))) (node (node (lf 13355835527) (lf 11511056563710617518104) (lf 131407143526567) (lf 85772107743256)) (node (lf 12013756563) (lf 696397) (lf 68727597867123) (lf 126455514972206)) (node (lf 8117414155484147122316) (lf 6510223433) (lf 3490065) (lf 15435907174)) (node (lf 1071952929991475342) (lf 119311441764505) (lf 3473751) (lf 1071952929991475342))) (node (node (lf 5033385995) (lf 4094124059) (lf 132506789404873) (lf 10469228572)) (node (lf 100615582834835) (lf 126457260597382) (lf 1693419987324829752) (lf 138550679928886)) (node (lf 811043) (lf 14430150867) (lf 3309861) (lf 811043)) (node (lf 132504104607919) (lf 14966939803) (lf 3424615) (lf 132504104607919))) (node (node (lf 25840603766799) (lf 68723839311931) (lf 16913375436) (lf 286750)) (node (lf 119307817394313) (lf 14564270217) (lf 8389501021) (lf 126456722931776)) (node (lf 3825541159) (lf 16443416787) (lf 3424567) (lf 3825541159)) (node (lf 133603213598867) (lf 16980353229) (lf 3342709) (lf 133603213598867)))) (node (node (node (lf 1006706695) (lf 101167352135846) (lf 1892455) (lf 102264245534736)) (node (lf 7674638256168252833928) (lf 106115557171377) (lf 7852679267) (lf 868387)) (node (lf 837755303000948874) (lf 14027432077) (lf 3285391) (lf 827488)) (node (lf 26941189316623) (lf 1777753) (lf 3342661) (lf 26941189316623))) (node (node (lf 7305658333200028598407) (lf 12416639129) (lf 1071984270166999206) (lf 100065759117336)) (node (lf 10537345173) (lf 1745101) (lf 136905641320661) (lf 136351119769646)) (node (lf 157232243359758) (lf 62128917192781) (lf 3522841) (lf 138553901154406)) (node (lf 35737416622121) (lf 136903762026649) (lf 3244381) (lf 35737416622121))) (node (node (lf 13624254603) (lf 103916399648923) (lf 136355549880520) (lf 102265050841116)) (node (lf 118209782161559) (lf 7047028807) (lf 136905573990584) (lf 12483035194)) (node (lf 30239724199943) (lf 14430134419) (lf 3309863) (lf 30239724199943)) (node (lf 131954281685166) (lf 122060556288154) (lf 3309929) (lf 131954281685166))) (node (node (lf 2080497675) (lf 11658900734477227884572) (lf 131957436235950) (lf 12885426206)) (node (lf 7969822186296669536392) (lf 7181279307) (lf 139104664527069) (lf 136352327729216)) (node (lf 3288670217) (lf 1761367) (lf 3211577) (lf 3288670217)) (node (lf 2007219) (lf 1135028616360984732) (lf 3449251) (lf 2007219)))) (node (node (node (lf 2617368583) (lf 1515577) (lf 1612345848116068390) (lf 9664462864)) (node (lf 1812127763) (lf 106115490054320) (lf 7718330451) (lf 16912449571)) (node (lf 51131384569869) (lf 8707854109071898132620) (lf 3449251) (lf 16241279072)) (node (lf 1360113478899384334) (lf 53332287348761) (lf 3457359) (lf 1360113478899384334))) (node (node (lf 110511187370119) (lf 136901614297241) (lf 1908841) (lf 117657945423896)) (node (lf 30238650343447) (lf 6912925767) (lf 139104933028053) (lf 12214362166)) (node (lf 106113677893777) (lf 62128917192721) (lf 3408159) (lf 16912449642)) (node (lf 62125695688721) (lf 1117012018828214424) (lf 3440993) (lf 62125695688721))) (node (node (lf 13624500363) (lf 103366643826858) (lf 7181459531) (lf 10469769244)) (node (lf 963853893275631750) (lf 7047159881) (lf 1024107) (lf 131953878499386)) (node (lf 88859811120682653817520134) (lf 6241820755) (lf 3440943) (lf 88859811120682653817520134)) (node (lf 12550856883) (lf 68725987057749) (lf 3285391) (lf 12550856883))) (node (node (lf 96216999387271) (lf 12685107357) (lf 1657386792527921232) (lf 15435874334)) (node (lf 17044376608787) (lf 6241755211) (lf 139104597410012) (lf 868419)) (node (lf 1400875) (lf 1540279456911376406) (lf 3350935) (lf 1400875)) (node (lf 2007229) (lf 193520556802136) (lf 3187075) (lf 2007229)))) (node (node (node (lf 11208302727) (lf 66524279136297) (lf 128108608643239) (lf 131951059927056)) (node (lf 5570453523) (lf 581699) (lf 134156727894194) (lf 11677491246)) (node (lf 121508719763613) (lf 183623811121166) (lf 3383707) (lf 16107044965)) (node (lf 131403384971431) (lf 66526963769417) (lf 3277139) (lf 131403384971431))) (node (node (lf 1812062219) (lf 136902151184537) (lf 108807456308923179341512744) (lf 131951596797976)) (node (lf 47830836371475) (lf 118210990497927) (lf 66527500640313) (lf 12214681654)) (node (lf 105563922071696) (lf 1728595) (lf 3522847) (lf 136355683172466)) (node (lf 62126769446953) (lf 14832787611) (lf 3539297) (lf 62126769446953))) (node (node (lf 112159850864778) (lf 102816283967642) (lf 110016824868412175078228012) (lf 131951865233436)) (node (lf 10330573028832560988168) (lf 15638012103) (lf 876603) (lf 12885450816)) (node (lf 127005875298439) (lf 6241820693) (lf 3277107) (lf 127005875298439)) (node (lf 16308986035) (lf 68725987057693) (lf 3506545) (lf 16308986035))) (node (node (lf 10035389090457605750792) (lf 16980123837) (lf 132507057856721) (lf 16643981342)) (node (lf 32437673615371) (lf 5436448781) (lf 1139544861982818492) (lf 14362083414)) (node (lf 11678343306) (lf 122610110881943) (lf 3506497) (lf 11678343306)) (node (lf 1396146674501828646) (lf 1859683) (lf 3416479) (lf 1396146674501828646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117a3a2c34d0709 0x70c34e445f8816 0x6d43084747836e 0xc6a305c7470c16) (w 0xa8c20947478652 0x51c20a4749853e 0xb84158474b8282 0x171630085c48e9b)) (q (w 0x15e43a7c6010a69 0x155e2f785568ea3 0x18fa3a9c6010af1 0x1d5639d87150742) (w 0x172426185190be1 0x160628e85808be3 0x146c2bf4757851a 0x17b23acc53d051a))) (q (q (w 0x1d762bd875b8bde 0x14fc262851d0be9 0x1d861d582b08ebf 0x16da3b1c6010aa9) (w 0x1d9e2f687658bde 0x1dae262876987f6 0x16d23b6c4390981 0x1dc6098876f8e9e)) (q (w 0x17b628b85ed0989 0x17223b9c6010b69 0x1d4c2aa45c98a32 0x17c62f884148ea7) (w 0x13123bac6010bb1 0x147429f47778ece 0x149a3bcc12f0a7f 0x5440c945278b7a)))) (q (q (q (w 0x1df60bb825a8ef7 0x1554097819501ea 0x84a29ac51f0a6a 0x95a2aac0cb02b2) (w 0x6d4146477f83c6 0x15642ee853a8f03 0x1e16066838a8f07 0xa341fd84bf08f9)) (q (w 0x12fe2bc85b50bb2 0x7fa0f3c1e70015 0x1e0c0974787843a 0x1e2e25684a08f13) (w 0x1e3614587510261 0x15fc3c7c5bd0b75 0x1e4e2ee85968f23 0x16662ad85bd0b31))) (q (q (w 0xfe228bc5170acd 0x41c00547958ede 0x17fc2b947978206 0xe9e1d387608ae7) (w 0x15623b0c7910515 0x18042b245598a32 0x1e6e3ae84c48f33 0x15a23cec7990af1)) (q (w 0x1e7e29e82030a36 0x14e43d0c5ef0b49 0x168a3d2c3770f47 0x145c29c45a38c02) (w 0x1ea605080d88f4f 0x1c2a28ec51d0ab9 0x157637086b9043a 0xac23d5c15b0429))))) (q (q (q (q (w 0xe5436247ad87ce 0x16d23d7c6bb0d72 0x17fc2fe47b18b46 0x146e28d853c8bfb) (w 0x1c6229ec3ad099d 0x1ece35d86e3043a 0x5242b785f90a85 0x754287855e8f6b)) (q (w 0x1614154450f8a8a 0x52428a85488f6f 0x1526154858f0a2b 0x133a3dcc4ad099d) (w 0x14c12b47bb8962 0x1d8c2da47bd84b2 0x1f060be800a8f7f 0x71c14b47c38d46))) (q (q (w 0x1f1e256849e8f8b 0x164a3e4c47d0c7d 0x1f2e2da86018c02 0x111439e47cd863e) (w 0x12b426547cf8e5e 0x1c1c22287028fa3 0x1f562e485a68fa7 0x83a2abc5570acd)) (q (w 0x1e94098456783d6 0x16562f785948faf 0x10ca2b3c15b0acd 0x69a3ecc15b08da) (w 0x78c33647db82b6 0x1a0426a84d90cfa 0x99c13286648fbb 0x1b4c132865a8fbf)))) (q (q (q (w 0x198413286d88fc3 0x1f9621c84168fc7 0x8a23acc7590261 0x1ed639182298f6a) (w 0x4c23f3c3e90245 0x196a3f4c1970f06 0x196e369867701f6 0x1fae13881d704ad)) (q (w 0x1fb606381e10421 0x1fbe17082e50915 0x1aba28cc5190bb5 0xa322edc6a1072a) (w 0xe9c1c347f18366 0x1fd61a382b08fe7 0x9621fec76707f9 0xa223fbc1e903e2))) (q (q (w 0x17dc28247f98af2 0x52400185410ff7 0x1ffe1d084c48ffb 0x20060ca87530515) (w 0x141628385050005 0x141e28f85650401 0x9642bc82610511 0x86c10e86428a3f)) (q (w 0x1b6c0bc86ae9007 0x1a6410e869c82f3 0x1df6130877c900b 0x1ffa403c2210989) (w 0xe841fe87ff8442 0x202610e828c87fb 0x13ea2c9c7750b25 0x1eb23bac4a504c2)))))) (q (q (q (q (q (w 0x202e1e587ad87c6 0x2036144879d0401 0x13ea407c1ef09f5 0xf32408c3d5094a) (w 0x7dc27b48138216 0xd9c1aa481589fa 0x98422d84fc902f 0x206e22384829033)) (q (w 0x16142cec5f70b39 0x207e25284c4903b 0x13ea410c437098d 0x6cc30f482384ea) (w 0x6340da88258d56 0x20963058824904f 0xf4a414c2210ddd 0x17bc2e3482b869a))) (q (q (w 0xa4016838c905b 0x20c61b482b0905f 0x1312419c05505e5 0x10dc26848358736) (w 0x20e625284c2906f 0x80241dc5590329 0x7c414d483d8a2e 0x1fec2c2483f853a)) (q (w 0x100a2c2c2a90006 0x78c10a47fb88da 0x210e0f1825e9083 0xfda422c26109f9) (w 0xcdc1fd47618ec2 0x21262de85de908f 0x1e12425c34d0711 0xdb424e4785874e)))) (q (q (q (w 0x213e1cb83f6909b 0x21461c682dd0711 0x2014100879d0519 0x1e7634c869d0d5e) (w 0x124c287c50f0291 0xc2c18980888927 0x4b43d1837490a7 0x13dc183846490ab)) (q (w 0x21663b783f690af 0x216e1e983050799 0x128a42ec0b90259 0x20cc1e5485f83c6) (w 0x1e9c0984833879a 0x7c426748618402 0x2196136828890c7 0x119a3cdc79b0511))) (q (q (w 0x111424548678622 0x1ec41fd48698a02 0xa62435c3770f63 0x10dc245486d826a) (w 0x7bc0fb825690df 0x21ce3b783fa90e3 0x1a41958875825e 0x21e607d812c90ef)) (q (w 0x10e41d08769098d 0x16ee42485ba8ed3 0xc6a424c1e3093d 0x80243dc3fb0f96) (w 0x21f609687a78f4e 0xddc2d2876507ed 0x21cc09645a5818a 0x21fe19484768ecb))))) (q (q (q (q (w 0x3143d2c7a50259 0x220e06286689103 0x1e6a442c32707f5 0x163c1544887842e) (w 0x1282444c3250b1f 0x3d4096488b83b6 0x223e1ea83f6911b 0xfdc2b2c7730ac9)) (q (w 0x16f42d447738402 0x224616383848b53 0x224e2df858110c9 0x1a8a2b5c5830ad5) (w 0xac1c448958bb6 0x220c1004897870a 0x11dc2dd83f49133 0x22762b582049137))) (q (q (w 0xfda448c8971121 0xa40b1489f871e 0x128a450c20f0422 0x4b2451c49d03de) (w 0x10e420948a5818a 0x16dc3d08374914f 0x22ae43184fa9153 0x127a2c4c5890551)) (q (w 0x113c21648ad8962 0x22c622284ca915f 0x13da459c57f0511 0x12c444548b5895a) (w 0x16362c682a89117 0x110a45bc7670981 0x5ae209841902d6 0xe841c480c90c59)))) (q (q (q (w 0x1f2c1fc4443871e 0x22ee03488b9863a 0x165c2ee853b025d 0x22f6034831f0b2f) (w 0x20761a2881d0551 0xf2a45fc7cd07f5 0x4341e948c186d2 0x231605c86689187)) (q (w 0xfda463c0c50401 0x229c35548939126 0x16542e348c98d4e 0x165635588c90e8e) (w 0x12122e3c27304b1 0x2a464c1a9086e 0x111424148cb8146 0x233e034812e919b))) (q (q (w 0x23461088029041d 0x20aa469c235099d 0xa14412482b87e2 0x10fe204843e904b) (w 0xaea255c40d0955 0x50c0bd42bb853e 0x1106204844082f7 0x752254c40d0951)) (q (w 0x5040a941d5828a 0x1176205845c82a7 0x55a1a2c2a10689 0x5040aa41578282) (w 0x51e0a3840082ab 0x1ed2147c28f0acd 0x103424944018d2a 0x144628880028927))))))) (q (q (q (q (q (q (w 0xa289c5130005 0x142c00145098a12 0xe28680028a17 0x522286c5410291) (w 0x15140a445418a86 0x5262a381488a87 0xaa22a2c5870551 0x17ec27042a98b16)) (q (w 0x14ce2ff853289c3 0x1492295c5ef0a55 0x16f429645258bba 0x14a62c185288a5b) (w 0x1702297c5830a5d 0x17dc2a545478bee 0x154e2fb85528a97 0x1502284c5f90a11))) (q (q (w 0x17e42a245418bf2 0x142e2f4850a8a8b 0xa2b3c5e90b11 0x175c2a140038bae) (w 0xaa62eb82a88a87 0x16c2291c5b30a45 0x16cc28845838b66 0x161e2d9858c8a23)) (q (w 0x1542290c5770a41 0x15dc2b145518aee 0x15c62bb85708ac7 0x51a289c5770a25) (w 0x124a0a3c4070546 0x1f5420942a3828a 0x124e1328288880f 0x97a2bbc05302fd)))) (q (q (q (w 0x24054858982fe 0x158628885608b17 0x21322c6c56b0401 0x165c19045b186ca) (w 0x16f623485028b67 0x4c406180bf0a25 0x12be25788b08b83 0x131a2ebc51908f5)) (q (w 0xc722eec28d0eba 0x107c10745978b2e 0x83c0af800a8bd3 0x13f22f7c1e3021a) (w 0x11a424145f784ea 0x17ee0bf88428bf3 0xe322ffc0b910a9 0x164c18d475d8586))) (q (q (w 0x22bc353459388ee 0x1f5605d83748f6b 0x213627b845b08ed 0x1dd614487750989) (w 0x168c2c088af8bd6 0x161c2e948b18b56 0x173421f445d88ba 0x28400545d38a82)) (q (w 0xacc15b87b491ab 0x28402a800a8f6b 0xe2444b83cb079a 0x2366066800a91af) (w 0x13ea46dc1d10539 0x12dc45548dd83e2 0x237e10b88649157 0x12dc470c46509ed))))) (q (q (q (q (w 0x238e07a88a4896f 0x21b2472c1d304b1 0x9c1c6486d8466 0x23a60ba843e91cf) (w 0x10f423e816d0985 0x11a4223842c887b 0x7bc12c442d857a 0x1224171848491d7)) (q (w 0x23b60fc80ee85c7 0xc82477c1cb0915 0x23c615c8377002a 0x127a479c4ab0981) (w 0x231431648f5896a 0xbec17b831a918b 0x23e60a9841891ef 0xc6c02180150a25))) (q (q (w 0x2641a24015863e 0x1312021c37306ee 0x173404cc4c111d2 0x1e3c1fd48e98a8a) (w 0x23f613f829891f7 0x159e2b385af07c1 0x16be16180cd0719 0x1d7247fc1cb0539)) (q (w 0xd3446b475d81a6 0x14542e848d787e2 0x1e463c883f69203 0xfc428149038512) (w 0x241e067884a920b 0x2052484c15f0429 0x9e427d490b8f5a 0x243e13c84f8921b)))) (q (q (q (w 0x1aa2488c1ed01dd 0x552356c6ad09b6 0xb7c21749138a9e 0x12d427b4915886a) (w 0x1ac41e58833060e 0x162248bc6a909ae 0x14fc09643c7878e 0x131442085f50166)) (q (w 0x17bc005821702be 0xf1c1e880f50216 0x19a40f184a1094a 0x9d40d4879c8bdf) (w 0xc0c27e81d30912 0x14041798307078e 0x128412784fa8607 0xc941ab88e9094a))) (q (q (w 0x21543b283f7064e 0x14e43a7875b0b6a 0xc0c1e880f5111a 0x1a942f78699018a) (w 0x135c358840f0d3e 0x19a435484df0d36 0x1a842ed86ad122e 0x2032181c4710d5e)) (q (w 0x1a6434e8805018a 0x74c0f1826104ea 0xf4402b825f04b6 0x135c3588303021a) (w 0x19a435484df0d36 0xc0e35786a10d5a 0xaac24c87b510f5 0xbb417983c710ae)))))) (q (q (q (q (q (w 0xca428085db0d42 0x3d43b243c78d56 0x1a6406283c707a2 0x1a6c26b86b10bde) (w 0x245c33486a909be 0x1abc35085db0d5a 0xf1e18186ab0652 0x4341e884b510ad)) (q (w 0x1ac43568303078e 0x1aa426f869b09ae 0x13dc24d85888607 0xf1e17983c9060e) (w 0x31434c81e31211 0x3d433488550166 0x1ac400583c7079e 0x1aa426f869b09ae))) (q (q (w 0x22c21e4c353067e 0x96a2f7c69d100a 0xdd42f7879d84ea 0x210c34c8669018a) (w 0xf2408683cf00ae 0x1ac42ed86a10d5e 0x1aa426f869b09ae 0xf263568303067e)) (q (w 0x78c3dac27904b1 0x13ec24d825890af 0xdd42f782751163 0x19a442b8699018a) (w 0xc0c19f83c9078a 0x1ab42ed86a10d5e 0x137c34d84d70d62 0x1ddc1fa43038d52)))) (q (q (q (w 0x12941078329042e 0x16f425084270d56 0xf2628181e310be 0x3d433488591149) (w 0x5540ea82048eef 0xd141ac8099087a 0x16842e8855f0a9e 0xc6428980030a22)) (q (w 0xdd4478837701ee 0x14643ad812d0262 0x14fc2b586010b46 0x16fc2da85b90b6e) (w 0xf433480c507ee 0x1ddc1e982ed05e6 0x1a0c34f83c90d32 0x12342ed86a10d5e))) (q (q (w 0x137c34d86ad081e 0x1eb416483e707aa 0x1ac418183eb0c96 0x9621acc6a909ae) (w 0x244a21ec4a109e6 0x3dc10f80730a22 0x804098820501f2 0x78c34c80c5114a)) (q (w 0x14fc2b5843d03a6 0xeec33483f70b7e 0x1abc341869f06b2 0x1ab420785db0d42) (w 0x192c1ea84df0d36 0x135c358830307d6 0x85c45943598d52 0x109c194820f11f6))))) (q (q (q (q (w 0x16f424f869d0d56 0x98427982750a06 0xfda21ec1e304b2 0x220c1ba45a19152) (w 0xca41fa85b50b46 0x10f42de86990d56 0xd6419f83b9077e 0x1ac434d830307aa)) (q (w 0x1a8435484d709be 0x1aa2181c6ad0bb6 0x10f634d835989be 0x22822e8c40310bd) (w 0x10f40f184a103e6 0x215e35683030eef 0x220e35884d70d51 0x9d412d805702fd))) (q (q (w 0x22341e888830bde 0x3141bb85ab0a7e 0x10f433488570d32 0x1a9c15b85db0d5e) (w 0x96221ec6a10606 0x169433445ef8212 0xf543bb8699056e 0x1a842ed83030d4e)) (q (w 0x127a21ec43d0d5a 0xf7c1fb45a583ee 0x215e21b88ee8eef 0x9d434e88050511) (w 0x15c421825b04c2 0x16ac2c083cf078e 0xc9c0378584878f 0xfec09788f707b2)))) (q (q (q (w 0x3444680bf07ee 0x424005864b0cd2 0x1a6c1e380f5021a 0x1a7c35286a909be) (w 0x16ac29f83530d06 0x1e842db85a70f26 0x1a9c15b833f06e6 0x1a6c13c88b0878f)) (q (w 0xf1c1e286a909be 0x10f435686af1106 0x223c35083030bb6 0xcfc1b987a10b6e) (w 0xc0c35382b7087a 0xe32181c5db0d42 0x23ec2ef43c78166 0x97c0f5825a887b))) (q (q (w 0x177e15f838a8bb7 0x100c251824f09f9 0xedc066838d0586 0xaac15783070d62) (w 0x2c354883309ae 0x1541ac869b0216 0xd3446b83cd0796 0x93e18183f10d5a)) (q (w 0x179c22f82a711e5 0x6240b685150baa 0x14643ad847d098e 0xfd444d85b90b6e) (w 0x1e54096416d8872 0x1a641108200854f 0x100a22fc1d303c6 0x128425184ef0bf2)))))))) (q (q (q (q (q (q (q (w 0xfdc2df856b08be 0xb8417280b30c5a 0xf541c2838d0756 0x20ac02b825a85c3) (w 0x12740f384f3021a 0xafc15e84030946 0xe3c17045d5869a 0x220c3d685d5070a)) (q (w 0xb861a683f10d5e 0xff435383c90d31 0x117c25084a50eda 0x16fc2db856b0eb6) (w 0xeac05983f50c5a 0xf541c2838d071e 0x11442ca43c98652 0x1a940b6889b08a6))) (q (q (w 0x1a9c21c83290d06 0x1144354416d8d56 0x20ac17685950b26 0x5b4221800b021a) (w 0xafc15e86a70872 0x138c3d683c90566 0xb8435583291106 0x1a6c356848d069a)) (q (w 0xfc412783d506b2 0xd520b6c3030d5e 0xdca127c3cf0152 0x2ac2c542e1867e) (w 0xf3a1acc3550607 0x2405483c985e6 0x83a1fac83306aa 0x1bc3fe43fd83c6)))) (q (q (q (w 0x5b60b686a28887 0x117e1f483e50561 0x84a2c5c46109ed 0xac22c9c21503d2) (w 0xac21d2c3a9074a 0xa722cac3b1075e 0xc2c3a645d5847e 0x93c1e5430b86d2)) (q (w 0x17e611f84d0849f 0xf32316c2670511 0x211414446838206 0x10dc264884c8d3f) (w 0x12e411884cc8d4b 0x161c2e7816a8d5f 0x1d3625c890c82d7 0x852402c4b90995))) (q (q (w 0xc8c434484d83c2 0x22c611884ce9153 0x9dc459c1d704b1 0x22c625888b091af) (w 0xfe2474c3530945 0x111420148f18b76 0x23ee2de840291ef 0xf2a484c0b70259)) (q (w 0x22d2489c311060e 0x116c44d491787ce 0x1eb435588b50652 0xe3c21b82e5088a) (w 0x32c0af82129137 0xfc448983a49233 0x10f4352491b869a 0xe3c22286ab0652))))) (q (q (q (q (w 0x1a960f18258887b 0x1282462c3b11189 0x237248ec4b103be 0x246c48b48dd87aa) (w 0x226434c4917874a 0x226610b81d303c6 0xdd446287ad0e99 0x168c44c84a1067e)) (q (w 0xe3c2df85b50ad6 0xfdc48b86a1095a 0x226c26684df0d36 0x220c256838f0d46) (w 0x226e354816d0d5a 0x13ec21e81f10999 0x12b4351889b07aa 0x10f60b686ad1106))) (q (q (w 0x22d423087470d55 0x104c3d682b108ae 0x2264266843705ca 0x1e4c2e484df0d36) (w 0xdcc2d585a70ad6 0x127424f833f06c6 0x10f43538403056e 0x12b435489170d42)) (q (w 0x5b4356838f1106 0x1e3c1fc44138d46 0x1a6e11e84ce887b 0x11da350c1f109f1) (w 0x7c427c845b11e2 0x10dc26786a30652 0x1ab420984ad0996 0x22d2351c16d1106)))) (q (q (q (w 0xd2c3d682b108c2 0x112c201849d0d4f 0x132c35186ab088a 0x1ab42098883095a) (w 0x12b426788dd02da 0x5b435684131106 0x104e0f188a082db 0xac2351c00501a9)) (q (w 0xe5c3ea46a986ce 0x12de25b82b08d57 0x170609780f90b81 0x4c2356c1f704b1) (w 0x1d9c1fb47478166 0x1f5606281308ecf 0x220e2c385e50951 0xa6244cc3051061))) (q (q (w 0x3441c4489b8472 0x42c1e948c586a2 0x1d5c2df48dd86a6 0x245e2c385e491e3) (w 0x1a0a48dc39507f5 0x22dc1fd468386a6 0x247e2308814916f 0x211c2ddc5bb08f9)) (q (w 0x129c3cd4847866e 0x248625c84ce894f 0x2182491c30b0995 0x12d427d4925816e) (w 0x13dc2648482924f 0x16ec1fd448388c2 0x24ae1ff84149253 0x2a184c30900bd)))))) (q (q (q (q (q (w 0x100a496c029014a 0x51a497c1a502ba 0x224a228c48f08a2 0xf7c3b0448f87be) (w 0x894362489384da 0x24ce2df83f89263 0x1aca49ac0530015 0x894481493789b2)) (q (w 0x135c35f49038742 0x3f407f85129273 0x6ac0d7850c9277 0x6ac0d78148927b) (w 0x25060f5825e927f 0x13ea4a1c0770349 0x6040d3494583d6 0xf3c05483ca928f))) (q (q (w 0x1f5e05c87d69293 0x23ca3e5c7cb0639 0x9f444d4917922e 0x253613e82989297) (w 0x17760da84390bb9 0xfda456c1df1159 0x78c38b494f8b6a 0x254626c84d50d9e)) (q (w 0x65a4a9c7ad0799 0x255e28e89558296 0x25660bb851d0329 0xe341c482dd058d) (w 0x25761a684a292b7 0x1ff2451c34d1145 0x5f42ed495f8306 0x258e0ad821292c3)))) (q (q (q (w 0xac20b0c1610869 0x58c2c94965857a 0x25a60f784f892cf 0xe2a3a9c7530325) (w 0x10d24b5c2e505be 0x16fa4b6c025004e 0xd941e7495992b2 0x21ba4b7c8c306aa)) (q (w 0x9ac2a4486f8646 0x25ce0f484cc92e3 0x25d603580750c0d 0x11324bbc2b7063d) (w 0x1f2c1fd444d85ca 0x3141ba47cb8652 0x19ec07d865e92f3 0x314430497b8dae))) (q (q (w 0x25fe1a6849c92fb 0x19ba4c0c3290639 0x714376498380ea 0x140441949858c42) (w 0x26261f88670930f 0x119a4c5c1f3093d 0x119e242848b061a 0x1b823b3c7670989)) (q (w 0x95a4c6c6e7056e 0xacc21a498f83e2 0xc4423584649323 0x264e27d84f902fe) (w 0x127a4c7c1e9131d 0xcdc3b449958ff6 0x1da623487ee866f 0xbca4cbc6010639))))) (q (q (q (q (w 0x8524ccc3d310b6 0xcac1fd499b82b2 0x267e2348402933b 0xa624d0c4ad09f1) (w 0xc4423249a384e2 0x95a4d2c4fb09f2 0x128437649a784f2 0x8c01481a49353)) (q (w 0x83c46585011357 0x113426749ad8426 0x136c33c49af899a 0x21c402982589363) (w 0xfe24d9c1ef03ee 0x1440c049b58652 0x10e423c4181834a 0x26e613a8296936f))) (q (q (w 0x1464145881908f5 0xfec2df85b90b02 0xb6400980309033 0xcac03f83fb063e) (w 0x206e234881a8063 0x26ee22284690909 0x19e24dec3eb0275 0x15408749bf89be)) (q (w 0x243e25c890e9383 0x270e4c785770fed 0x2716245846b099a 0x12e44e2844b0f59) (w 0x11fc49149c58e9a 0x19bc47883f688ff 0x13341c782170476 0x19cc1ea84b90996)))) (q (q (q (w 0x11fc4e281a90902 0x132e25c874d121e 0x19f2478c4db0cf9 0x137433e49239362) (w 0x7c43d684fa9363 0x271e4df866c938b 0xcec15844cb8996 0x272e0d487569393)) (q (w 0x65a4e6c28309f5 0x136434045998b32 0x2746155844e939f 0x19b24e9c3d509f9) (w 0xe6c31849cf939e 0x8d426849d58db6 0xe541cd863893af 0x190c1cb871893b3))) (q (q (w 0xe8431b49d993b2 0x27664ec870b0dfe 0x22424edc1ef041d 0x18f21c2c38505be) (w 0x1c5a448c713072e 0x6824eec641072e 0x17a4efc1a500a2 0x4a427e804b062a)) (q (w 0x13444ec404b824a 0x11b4281405f871e 0x278e1ea83cc93c3 0x279611f82730531) (w 0x3ca25dc4bb0561 0xca41fd49e7815e 0x165411e89e693d3 0x13e027830893d7))))))) (q (q (q (q (q (q (w 0x2332184c3f10e89 0x4d44a5474588d2 0x252e09a89e4919b 0x220a4cdc0d31335) (w 0x1fec4974883881a 0xcac035831e925f 0x8c47349e5856e 0x1f6e23687da91cf)) (q (w 0x18924f6c27f052d 0xcac30249ef8656 0x6060c081a093e3 0x105a0d0c22d052d) (w 0x52c0d24417856e 0x136438649f380c6 0x27de15b872e93eb 0x113a4fcc0230425))) (q (q (w 0x19ca227c42f122a 0x240422049fb8652 0x27f6213849e9203 0x27fe39584390e7d) (w 0x962500c31500c1 0x15dc12c4a038142 0x281613887eb0aef 0xa5a503c1e31315)) (q (w 0x282613887eb0336 0x225a2bac5430ae9 0x3dc2894a0b869a 0x4241e74a0d81f2) (w 0x28460eb8a04941f 0x97a509c5a906f1 0x75c12f4a15821a 0x9dc0eb8254942f)))) (q (q (q (w 0x69e03b81a684ab 0x84250cc0a104bd 0x286e0f183fd0052 0x20c250ec1d70421) (w 0x20c61c4838d05ba 0x10ca50fc2dd076d 0x288620187fb0586 0x9524fcc02513f1)) (q (w 0x75c50a4105820a 0x288e0ad820e84ab 0x19e24f1c33f13c5 0xc8c18f4a2589ae) (w 0x227e44f84d0944f 0x20aa356c6ad1091 0x1522514c05300ae 0xfe4180818b02e6))) (q (q (w 0x1f403f828b051a 0xe4429285790b6a 0x21dc29d874f0726 0x28ae034832b119e) (w 0x5cc16c83910a91 0xfec1fc83010316 0x1f403f828b051a 0x1d3c29285790b6a)) (q (w 0x118419e41738a76 0x83a0c5c4850916 0xfdc38b41d983b2 0x26f427d42d989b6) (w 0x118424084d30b2a 0xa5c0e5829909f2 0x1332180c27f0972 0x9d412b433d895a))))) (q (q (q (q (w 0x152613a84f8890b 0x2662180c23b0601 0x136c36a49bd8156 0x18da517c4dd145b) (w 0x1ae2518c0c5016e 0x28c6518862f0172 0x1cb23dfc7bf0329 0xf32519c6c502a2)) (q (w 0xfc41a6885b1062 0xb7c1728308946b 0xc2420e8384946f 0x28dc15888990b62) (w 0xfc41e6885b1056 0x1d43b84385869a 0x6cc145441d936a 0xc822d8c6e30c2e))) (q (q (w 0x80a190c2b700ea 0x1044af4a39818a 0xa2a020c1970326 0x86c1444193836a) (w 0x28f611a820e9477 0x2a46cc0c911b1 0xa40fb89b31406 0x7bc0f9820f0422)) (q (w 0x28fe03a87e88053 0x1bfa520c4d50e2d 0x19c3ac4a4387e2 0x158c2f34a458366) (w 0x209c30586ea8ac7 0x209e0e7808a8c17 0x1282523c1c50535 0x1fec0bf4a4983c6)))) (q (q (q (w 0x29361eb85869497 0x163a527c10d0015 0x2212528c3db07ae 0xf6c5264885873e) (w 0x294e1a98812949b 0xb1252ac0cb01d9 0xb1648a843512da 0x4ba48ac3df0ca9)) (q (w 0x3fc2824a5780ea 0x296e22284cc94b3 0xf2a52ec0fb0ca9 0x18c0d24a5f87aa) (w 0x298e235850294c3 0x2996258823b099d 0xac2533c0c10a09 0xce419d8595095e))) (q (q (w 0x7a43e244af90d2 0x116c4e9486983d6 0x14643c7847b07f2 0x16524e9c57d0afe) (w 0x133c4d084fb0622 0x137c38249a1895a 0x29ae1ce858e94d3 0x1eb2534ca690d99)) (q (w 0x1282171c4f505c6 0x1d3c0974a6d8772 0x1d3c124812c94df 0x14e4121883c94e3) (w 0x28ea41ec247025a 0x29ce484874f0af2 0x15e2493c283124d 0x13743844a7594e2)))))) (q (q (q (q (q (w 0xf9c2ca4a778d9a 0x29ee25684cf14f3 0x13ea53ec4ad09f5 0x11a42334a7f83e6) (w 0x1c0c38387d31503 0x1f4e4fa86cc8e07 0x12243f783110561 0x1fbe0fe81308623)) (q (w 0x27d610f814d03fd 0x299a52cc0fd14b1 0x6a40ca4a67817a 0x2a160a384189507) (w 0x12aa543c35d0955 0x6a40cb4a898bc6 0x1c403685109517 0x2a3e5188670951b))) (q (q (w 0x652188c3690621 0x262c1084a918f06 0x15142d683a29527 0x16b619c89c88747) (w 0x2cc3b189550425 0x2556145878d0af2 0x1c124e4c1db1141 0x26ac4654a9589ae)) (q (w 0x56c4b1820f13be 0x76c25a8a6c952f 0x1a860f986a09533 0xcf24d6c9df1359) (w 0x20da226c7b9089a 0x76c47a49df871e 0x206e19d881a9537 0x130c263835b0955)))) (q (q (q (w 0x111c19d848a86b7 0x2a7e1c787b8953b 0x83a41bc83708f9 0x23a2550c1eb03e2) (w 0x205c27b48e983ca 0x2a9605982129547 0x2aa60988aa78296 0x8d422281c71141)) (q (w 0x6cc03581949557 0x135c3a14aad8de2 0x8741444aaf8e6a 0x2ace37886c71563) (w 0x193255ac1b30ec1 0x15840ea4ab7843a 0x9dc47287868ac3 0x16fc2b581a50296))) (q (q (w 0x1a43ea48e587ee 0x14fc472866f1573 0x1b1a472c3f70b7e 0x13943cd4abb9272) (w 0x131255ec25904c2 0x15e42f5828909d6 0x2af40e987870f32 0x2af60d2814b043a)) (q (w 0x2af455fc4d70dd1 0xfec2b28a38957b 0x1bc44f78681043a 0x6940a588e5157a) (w 0x15960848aaf1576 0x4fc2b28395155d 0x1d3c0e9851e8acb 0x147e10e87d512fa))))) (q (q (q (q (w 0x70c21b84670cf5 0x19bc10e828d098e 0x14fc3ad89390faa 0x26742df85b70b02) (w 0x147c34048e580c6 0x18c47286f10d8e 0x1d3c2da899c8a3f 0x1b1433f88e58faa)) (q (w 0x2af4084851e957b 0x6e40a4451f80c6 0x6e6144828b0432 0x9ac28a81bd02e5) (w 0xfe45288a4d0372 0x1f543a785b50af2 0x1d0c33f832b0373 0x1bec39186950dde))) (q (q (w 0x147c1ca83930f5e 0x4fc1b7856500c6 0x9ae0d98808837b 0x147e145877d0329) (w 0xfec2df85810a3a 0x19ac0d980670656 0x1e3c4ce45658d6a 0x2394337477d8afe)) (q (w 0x20264ba877d04d6 0x159640481090ac9 0x159433f80671579 0xcc410c89708acb) (w 0x3140dc87590f1a 0x19fc0d980671013 0x1c8c34a86ef0e86 0xe4c1c887af0df6)))) (q (q (q (w 0x6f40b68565072a 0xa320dec13f06de 0xfea472c21d0efa 0xcac03489718ee2) (w 0x24e4472866f018a 0x1a43ac48e58352 0x1b1c340821d018a 0x23960d488e50de2)) (q (w 0x239433f80691579 0x19fc034880891cb 0x1c8c34a86ef0e86 0xe4c1c887af0df6) (w 0x6f40d488e5072a 0x2cc50e41bd86de 0x52c0c848098262 0x2cc12d821302ee))) (q (q (w 0x4bc098826101ea 0x160428e853f0516 0x5643e08a168323 0x239608487ed135a) (w 0x6cc0c885bf1339 0x239651288e502da 0x6940d181590f81 0x2394031897502da)) (q (w 0x14fc40441a38fda 0xcac03483fb0b7e 0x26b20d1c1a30cde 0x5f4082480982b2) (w 0x202640481058016 0x6442df89ef07f5 0x20240b680670366 0x1fb40d186f10d02))))))))) (q (q (q (q (q (q (q (q (w 0x15543f681048347 0x68e0d18105839a 0x1e32472c4d50dd9 0xfe418f837109d2) (w 0x6442cd85bf0656 0x20240b681b300ce 0x1d0c08283950cfe 0x1fb40d183950dde)) (q (w 0xfda082c13f037a 0x646262828909d6 0x1d3c3ad85790b6a 0x17ac0c841a38a72) (w 0x15a43cc878f0af2 0x1f544f98a388323 0x157c25381d489d7 0x26c12c800304c2))) (q (q (w 0x3d401f801703a6 0x1f544528a390402 0x68c0c88607018a 0x184c120860d043a) (w 0xe5430886250c12 0x184e13b8258894f 0x4fc404c10911ad 0x4160828623094e)) (q (w 0x15e43fb874f11c5 0x238e10b81a9051a 0x6f60de84a70c45 0x6f2253c32b07f1) (w 0xa22082c105045e 0x15e445283f7022a 0x15a43cc851b0f1e 0x26b626a86c2837b)))) (q (q (q (w 0x19724f9c21d1271 0x6a44498a1789ae 0x6440d1893909d6 0x27cc2478647072a) (w 0x122c39e49f3872a 0xa3421b84750352 0xc8c3ad8579098e 0x4b43b285390e9e)) (q (w 0xddc18c83fa88eb 0x1d3c2d1878f0faa 0x98455985790afe 0x74c23a80f504b2) (w 0x87406281bd0402 0x27cc36386650d02 0x4cc55789f3872a 0x2afc3784a1d820a))) (q (q (w 0x2fc07c8510955f 0x2ace098812f0186 0x16fc0a4853f00ea 0x224c1fb81af0356) (w 0x1a1435b864d07be 0x40255ec3950d7a 0x26c080c50b0a62 0x194c324814f00da)) (q (w 0x28e41008131025a 0x3140d18191091e 0x142e1ca8abd043a 0x19ac323821d091d) (w 0x1d62298c3950a16 0x53c288893f00ea 0x11d451c80f901ee 0x1a0410e80c5037a))))) (q (q (q (q (w 0x1c9436386970cca 0x9041ca85310dfa 0x229407b8a8c829f 0x16fc49f853f0faa) (w 0x6f61ef889307ee 0x12a255ec0750fa9 0x179c17e84ed09aa 0x86449f85150b0e)) (q (w 0xa2c1fc88650356 0x1d3c2fe85790b6a 0xe4c1c88abd0a6e 0x19fc1ef826d037a) (w 0x1a543a186630d8a 0x5b40a786fb0e46 0x4140998aaf143a 0x2c0be8254837b))) (q (q (w 0x12a63e0825e84ab 0x9562aa87ed04a9 0x19822aac0b31119 0x1bee0f185e789aa) (w 0x1e0e09887830331 0x97c0a580b302ee 0x1bec3e0c20f0422 0x179a37dc16d00ea)) (q (w 0x1bec086800b1436 0x179e12a87ed0c8e 0x128434987210ff9 0x1c407b833f0542) (w 0x4c4096837500da 0x84412c80b303ee 0x24fa37dc1d70cf2 0x1a4c39086f90a22)))) (q (q (q (w 0x2cc05f821103c6 0x4bc096806d00e2 0x43450d800a80db 0x3d4036867d111b) (w 0x168c26a84d70df6 0x6ac2df85b50a7e 0xf7c44983f7035e 0x9540b687ed0bce)) (q (w 0xc9c3e6406d872a 0x1f022f3c2b5110a 0x1bee0b6807503ae 0x1f36036868104aa) (w 0x1d0450ec4db0e6d 0x4340058a1b157f 0x1b63f6806d0f9a 0x78c3e0c0750f81))) (q (q (w 0x135439f47cd82da 0x19fc12a87cd1583 0x956099806d0e86 0x1f3639f84db0e69) (w 0x4cc0368255111a 0xcfc4d4406d8fda 0x2cc0fb837509aa 0x956378821104b2)) (q (w 0x952446c1e311c9 0x14fc44682110aaa 0xfdc2da85a30b7e 0x1bc432883df072a) (w 0x1b433782558dde 0x6f60828133037a 0x193432588e309d5 0x68c0c882410a62)))))) (q (q (q (q (q (w 0x85c1ca848f0c8e 0x1fda0c8caaf045e 0x85c062847501ea 0x1b1a23ac6f1072a) (w 0x6443408475045e 0x238c27588948323 0x85c1b786c5157a 0x1d3c3cc822f0dde)) (q (w 0x19fc432848f0af2 0x64437787430cc6 0x41409981bd042e 0x19cc034897c820b) (w 0x15e43a78ab88323 0x19cc12c82610512 0x1ecc084819103a6 0x184a0c8c6e30d76))) (q (q (w 0x1c6c0c8810912a2 0x64609f81050c2e 0xc2af84d503a9 0x80401f801701ee) (w 0x1e643ea88a51472 0x31443285790e9e 0x1a3412086bb0f66 0x1b8c32b86730dea)) (q (w 0x1f043e140038e36 0x1fb412f82110196 0x6f6117871b12a2 0x1fb410880cb149d) (w 0x6f4117871b12a2 0x4cc3398003037b 0x1832082c1050322 0xa841bc41918656)))) (q (q (q (w 0x6940b64475853e 0x6a4031814b031e 0x51404d856089d7 0x11cc17e845c8137) (w 0x117627683f90312 0x13c1d7835507a1 0x7bc0ee8127099e 0x13e13b80af03be)) (q (w 0x13a093c0690c39 0x253a027c61306de 0x13a1d7c74f071e 0x13e08481050266) (w 0x11ce06287a71149 0x13e082823d009d 0x1e32137c57504dd 0x1354399453180ce))) (q (q (w 0x102c22e455589ae 0x24742aa440b89da 0x1342276c105078a 0xfdc4da838f0f9e) (w 0xe4415b816a8ac3 0x26d42b08327064a 0x1bf425e82a707ee 0xadc3e7416b8e4a)) (q (w 0x15d63b283770652 0x1d940a883290f9d 0x13340d3838f02da 0x8140f7814b099e) (w 0x1b1c07a81d304a6 0xadc24b8378834f 0x15d20b5c56102d6 0x125e26784cd071e))))) (q (q (q (q (w 0x13b41e2891d157d 0xe3c2d044ed820a 0x12c448e84cf067e 0x16fc275889c8ac3) (w 0x133c1c783f70ec2 0x20ea2bac1d303de 0x1172309c53b050e 0xc9c19283911106)) (q (w 0x16d414583f907ee 0x14dc3a785fd0af2 0xe44441840a88bb 0xa2c1fb82ff0726) (w 0x15e42da811908ea 0x1d3c29985fd0f42 0x229415385370a72 0x102a08cc26d018a))) (q (q (w 0xe4c1c884cf094a 0x11d414583f7071e 0x17f43d085790b6a 0xbfe29b85390e9e) (w 0x25e2205c0c50ac1 0x102c2aa45338b46 0x102c1ef8a168817 0x8f449c8105009e)) (q (w 0x1654267440b820a 0x102e2058a248bfb 0x1f52325c3df0c8d 0x31403a88610c26) (w 0x133c1d787d48c27 0xebe06281ef0aea 0x15860628561157d 0xad41c9832710d5)))) (q (q (q (w 0x1d449f878c856b 0x864239457582da 0x45412c814903a6 0x2afa37ac26104d2) (w 0x3450647c183be 0xcfc1a9800b10aa 0x1cdc26d8741123a 0x15d434b86fd02fa)) (q (w 0x9640fb84cf071e 0x163c37a87c104be 0xf641ee82b50b0e 0x1a5c39286fd0ac2) (w 0x8f42bac0c50cca 0x13c276840b0d8e 0x13e2058681020a 0x8440fb80e3099d))) (q (q (w 0x662205c23704b2 0x2a276c14b008a 0x4340eb82110196 0x1f0611b86f58fda) (w 0x1f063e081d70815 0x1f52027c105009e 0xcac03483f90ede 0x13e0278aae820b)) (q (w 0x14c23e1c9b30015 0x135c38945318366 0x13e027883b8e36 0x54415b85471509) (w 0x1c542578711127a 0x14e40d481b5105a 0x1c3c03a87d50f1a 0x1c5c062826d0d1a))))))) (q (q (q (q (q (q (w 0x13540ef87168a8f 0x2741ba468d8e36 0x133c2b6838f0a0a 0x59c00b81ef0456) (w 0x80423a803f0282 0x3143ea88a5040a 0x15b625e81d3050a 0x1c3e52d8499085d)) (q (w 0xfda441c7cf0865 0xe54311488d872a 0x246a253c4a707ee 0x246a44ac66313e2) (w 0x22541ef874313de 0xca430f44a7894e 0xcac30d461f8656 0xe3c2fc861f088a))) (q (q (w 0x197230dc3f907ee 0x8140a8861b07be 0x14e43a785170b6a 0x1b0a44ec0c50faa) (w 0x25d444e88e383be 0x21a430f489d83a6 0x15b435f494f87f2 0x16d429f856b0b46)) (q (w 0x77c330456d8b7e 0x5b42b6894f07be 0x36c26b84d5113a 0x6dc3e7456d847e) (w 0xae4018843302aa 0x52c0b3872f0566 0x16d41028977063e 0x154428b85250f26)))) (q (q (q (w 0x14e429d874f0a42 0x25f41ec83dd0b1e 0x1a408282b50faa 0x1b1c31289ef018a) (w 0x15b437e87250cca 0x21c2018c0db03a6 0x544267819902ee 0x16d41fb861b071e)) (q (w 0x1f5429d874f0ab2 0x9c412c4433847e 0x233c292c0f50a43 0x6441fc85bf0a7e) (w 0x10ce4ba84330c1a 0xfe430f82710f89 0x49c3ea456d847e 0x16fc29f86bf024f))) (q (q (w 0x135c219816d0ada 0x1b1c08286248867 0x1eea219c4330adb 0x16d41fd861b871e) (w 0x27c433081270e9e 0x135c26a83df0c9a 0x6240e085148f77 0x10dc3e7887f08fa)) (q (w 0x25dc1fd838f0bf2 0x1d3c28c87930b6a 0xad43ea858f0a76 0xf641ee80c500d2) (w 0x1994363862513de 0x1eec37e87250d2e 0x4e409a80310866 0x28943404031847e))))) (q (q (q (q (w 0x238a018c0310313 0x70626b84d5024e 0x10ce3638ab90c49 0x1ebc306852510ed) (w 0x10cc26b81c1024e 0xdbc25385bf0a7e 0x4e409a80310312 0x13c093c1d70063)) (q (w 0x32c3e188d28383 0x1fb40e0821101c6 0x70602780310466 0x25d407a84a902d9) (w 0x16fc29f8131025a 0x32c10880b3094e 0x4d40e081d70422 0xc411987ed0272))) (q (q (w 0x32c49a41c1809e 0x1f74108825904ae 0x8cc3f681c104e2 0x1c3a018c04f0062) (w 0xc441d404f888a 0x77c08286c28063 0x1882082c3d509aa 0x15b408284d503be)) (q (w 0x1dca082c03107aa 0x1d0c0628395043a 0x1cca0e0c6f10d8e 0x10ce26a84d703be) (w 0x10cc254c5610d8d 0x5b2219c03107aa 0x2abc120850b13e6 0x13540ef873e8a17)))) (q (q (q (w 0x4cc21981c10a16 0x74c01883d5020a 0x13540ef867c820b 0x962082c1050d02) (w 0x239208dc11f0236 0x18c42981a90ec2 0xfdc2df853f0faa 0xfbc25489ad07aa)) (q (w 0x133c1c7836901ce 0xee409f83d5123a 0xeec12c81f704c2 0x39e01881050236) (w 0x5b208fc50b1581 0x47c3a189f3029e 0x7dc25080e7155e 0x46c1dc83bb04b2))) (q (q (w 0x1a02073c031020a 0x1284073867d09aa 0xee41dd825903ee 0x1fda073c031020a) (w 0xc407381058776 0x95208fc1d701cf 0x4fc1dd840b00da 0xc408f811b020a)) (q (w 0x1f0403641c181ce 0x47c08d8105027e 0xc407381c10cde 0xeec290812700db) (w 0x1a34036c03100da 0x7dc2508a4081cf 0x39c1dc83bb04b2 0xc6018806d0e36)))))) (q (q (q (q (q (w 0xda4036c2e50769 0x19aa073c4cf099a 0x1d44be410580ea 0x200c498862e8237) (w 0x200c4148632823f 0x28c405d8628824f 0x1d409841c186de 0x1a6a205c0b904ab)) (q (w 0x60c0ca44338972 0x131440883f68953 0x15ec2bf875b0f1e 0x88c13481488a17) (w 0x14960da87810516 0x158613c802909f1 0x13f425283d50ecd 0x1e8c3ea456d89f2))) (q (q (w 0x1a6e25c89a48d1b 0x1654219470f84f2 0xc438784610ee7 0x1404018890f0a02) (w 0x1e8e2bb82568e1f 0x21fc21b823d0999 0x6d4145857d0a32 0x1f0613c87a28f77)) (q (w 0x1f0e27e83bb04b1 0x1f760da83291031 0x20023dfc7bf07f1 0x10ca401c1b300d6) (w 0x2ad2408c74d14f2 0x23ac27d482984c2 0xfac13d810910a7 0x1b1455e867e913b)))) (q (q (q (w 0x175e2eb853a91c7 0x1cec47181b50652 0x229410e875e91cb 0xe543ee867b0d82) (w 0x22943ee867a9263 0x87414485790e9e 0x1f74360494f872a 0x13ec130894f1353)) (q (w 0x3d41dd8931094a 0x274c3c04931872a 0x19ea4a7c1b50652 0x46e10e894f0236) (w 0x12fc4d9c7630329 0x1b0403a81b50652 0x5dc0e9811b0cd6 0x19ea08dc25b04b2))) (q (q (w 0x15e43a787dd157a 0x1f761ca821d0512 0x46c13084f51352 0x116c47283951262) (w 0x100c54e82b091cb 0x128424f81a90696 0x1e8c13084f10f1a 0x31426d873f03be)) (q (w 0x1b1433f873500ea 0x13c6230816d0a02 0xeec129887109f5 0x16fc4e5808884a7) (w 0x1eb41fb80390676 0x134028880f07aa 0x874129825b02fe 0x2a0a4d4c7a3072a))))) (q (q (q (q (w 0xcec2df80890a3a 0xf543d683f70072 0x5fc0268051101e 0x1d4129825b02ee) (w 0x5b43d189a90cd6 0x13c413c804d872a 0x2112028c16d11ca 0x6d420e878d07aa)) (q (w 0x19fc39d8075018a 0xf543c842538d8a 0xe5410e87dd0512 0x1d841ea88188677) (w 0xcec36081b50652 0xe54498811b04c2 0x206c519411b84a6 0x13f40e987ad040a))) (q (q (w 0x145c13c86c50f86 0x19fc47180c50a72 0x9e42b642538d8a 0x130219dc395043a) (w 0x14743ad81951192 0x96c2df85b702ee 0xf541dd84a507ee 0x9e428084fd09f2)) (q (w 0xcec335807509e3 0x14408d8253072a 0x1244255456d82da 0x15142f185cd0132) (w 0xadc19483250552 0xddc1fd83f706ae 0x1d6c3d085b512f2 0x179c1ca85390e9e)))) (q (q (q (w 0x1bbc35a80c50faa 0x1b9436f866f1306 0x15b60b684e30ada 0x15e414482610f45) (w 0x21843ea81d30e9e 0x1aec3d98075018a 0x4fc2b686730dc6 0x1404018870f113a)) (q (w 0x75c3d1456d82da 0x11f44ef83fa8e1f 0x15f42bf85190f1e 0x15f60da83290516) (w 0x1e4637684db0dd1 0x1c4a3eec7bd03c6 0x78c407c71709b6 0x1bd637a88b29033))) (q (q (w 0x1c9a40dc8d10015 0x1bd2422c72b09b6 0x15b4280803104f2 0x26d22b6c56d045e) (w 0x1c322ddc3290b76 0x6d42dd46f5952a 0x187c30587be8b77 0x9b439e47bf82da)) (q (w 0x9dc47548b38cbe 0x1fc43f781969193 0x6cc2c0851d0a7e 0xb3616683a28fdf) (w 0xfe41fd82f707ae 0x166c2df831d063e 0x19c430a832b0fde 0x1c0437086b90e1a)))))))) (q (q (q (q (q (q (q (w 0x15b406d83f10de6 0x290c0b68975097a 0x135438442f78ada 0x5ea1d1c4cf0962) (w 0x66409784d7008a 0x154c28e853f02a2 0x6ac49e85bf0e06 0x224c1fb81a9036a)) (q (w 0x1a2c38083a3071e 0x8f403a870d07be 0x1b8435c86710caa 0x290c1d1c24107e2) (w 0x5b42b682f70266 0x1c0e2c3893e85ef 0x294440180490a25 0xc7444283f909d2))) (q (q (w 0x166c2df80bd0182 0x25d43f7832b148a 0x19c430a870b0aba 0x1bfc37086b90e1a) (w 0xfc437987010d16 0x304192858491c7 0x4c41fc80f701f2 0xe7c3a7878f025e)) (q (w 0x123c2bc857f073a 0x195403a886507be 0x1c34338870b0aba 0x1c0434586e10d72) (w 0x1924381448f8de6 0xfc424748e58cb2 0xbdc47181331486 0x24ca17bc16d0ada)))) (q (q (q (w 0x9ba471c32b0fde 0xa2c0ca82230306 0x23ae2c0851d0fe2 0x24ce17b889d027d) (w 0x15e24d4c3f10dc1 0x147402045358a6a 0x16fc05e80c103fa 0x10619483f9083a)) (q (w 0x13f4097845b0bad 0xa2c02083d5022a 0x1d44a789d30432 0xa32020c1b50652) (w 0xc9453541fd8a6a 0xf40bf825a8a6b 0x218427d8a670776 0x14343d181d303de))) (q (q (w 0x1bcc0fe81ab035e 0x1d435c868b0e02 0xf642c7486182da 0x14d41fb494f87ba) (w 0x28344a7853587f2 0x4c409788850182 0x15e42bf874f0f1e 0x1d443082610512)) (q (w 0x1c2c2ae86710caa 0x1a2c37f86e10d72 0x1a2e0b686f30e02 0x155e0cc85570f0d) (w 0x4cc40883f10d15 0xbde2b682f71266 0x84a430c3d507f1 0x1c22499c5bf12ae))))) (q (q (q (q (w 0x1c143d181e309b6 0x272e26d870492af 0x253a4abc27912ad 0x1d3c28a85b5110a) (w 0x4540fe812f0446 0x277e03a826104d2 0x3e400d8513129d 0x4bc0cb8885012e)) (q (w 0x15fc3a787630f1e 0x277c145878d0af2 0x16d444249df80ea 0x24fc09785870e9e) (w 0xf641ee8075022a 0xbdc4ab86f4822b 0x6cc47542f78ada 0xbde1f882f68adb))) (q (q (w 0x99c475c0c50a61 0x1c6c35d86170d9e 0xcac15a81b892af 0x1b4430786dd018a) (w 0x6e635986870d96 0x189455682450a61 0x1f5429d84d90ab2 0x1b1a4f8c975018a)) (q (w 0x25d40dc89f109b2 0x273c0dcca6912ae 0x5ce0d9817292af 0x1b4430787d50656) (w 0x1acc36786870d96 0x9140ca49f192ea 0x285e0d9853113e7 0x14ec26f85590c3a)))) (q (q (q (w 0x28964ba80c50faa 0x2894519c4df0d7d 0x29165348a4193e2 0x98422d87bb0cf5) (w 0x12b453e88b50996 0x4fc1f584dd0cfa 0x5b44ab8a450cda 0x5b4522867305ee)) (q (w 0x16644bb47bb85ee 0x15e446f459982a2 0x4c426b874f05fe 0x31403a83df04da) (w 0x1acc33686dd0c9e 0x136426f8736916b 0x255e3a8886491bf 0x227a45ac8df1169))) (q (q (w 0x1454369894f088a 0x1d640a68151042e 0x1b4436586870fd2 0xfe445486d2829b) (w 0x145451c894f02a2 0x5340d481af050e 0x98413480410dae 0xad436886cb0d0e)) (q (w 0x16d429c8517018a 0x10603a87d50e9e 0xfdc1fc83911111 0x6ac0d78515129e) (w 0x1d3c2da80410f1a 0x1d406287d5056a 0x1a1c36586d10c9e 0x184a020c6b30cda)))))) (q (q (q (q (q (w 0x1cca0a6c2450486 0x220615b8881153e 0x1cc439984af0e4d 0x85c32e80fb1102) (w 0x1e3414481a9036a 0x13743a78579029a 0x31403a87d509be 0x6d4265867a9103)) (q (w 0x220644089be8997 0x22d402088899466 0x237a44fc13302da 0x227c35d86cf1102) (w 0x29a43dd813302da 0x53455847bb85ee 0x15642bc8a170c46 0x3143ea853b0e9e))) (q (q (w 0x91c401488192ea 0x18343d788770496 0x29a44f888810d76 0xe543be826a9103) (w 0x19ac33f86070ce6 0xbdc534816d1102 0x27c151426b8f76 0x1d6c3d084c512f2)) (q (w 0x25f429c81ab035e 0xe5410e87d50eb2 0xa8e06286db00ea 0x15e4144821d0e69) (w 0x1f540a684df0e9e 0x1fe20a6c2a300ea 0x1d44be883d14e2 0x3140a687b30d9e)))) (q (q (q (w 0x6ac28a894e829b 0xa2414583f70446 0x4bc3a785790b6a 0x1d413280fb0bce) (w 0x1acc36287af0c9a 0x1af434286b70d76 0x4cc4e38a69029a 0xbdc0b687bb04d6)) (q (w 0x1b2426f86e8829b 0x53617b814d04d7 0xfea3bec4d70da9 0x1eee1c780e31266) (w 0x1eec3be84330db9 0x1ac19581b3046e 0xbdc0b6860f029a 0x1fe61c784328f77))) (q (q (w 0xfec1fb8327129d 0x220628d878f0b82 0x65c13481670451 0x156c2bf828b051a) (w 0x127449586d2913f 0xcf43538a5b086e 0x28b436c46a7895a 0xec4109814b0d4e)) (q (w 0x6d436b843301c6 0x1fe444085cb113e 0x7ec06d877d0dba 0x1b2c3438237097a) (w 0x1d4099864f0da2 0x29a43dd816d0cda 0x28aa2e5c14d05ee 0x136431246a7848e))))) (q (q (q (q (w 0x1eee03a89548efb 0x1c8435348a98fbe 0x29f431086930df2 0x25d44aa84dd04c2) (w 0x62c26489cc8d4f 0x6a441284330762 0x140409f83eb0d4e 0x172c46f816d046e)) (q (w 0x62e17b8a69029a 0x137413089a10fc5 0x1a9e11b807512aa 0x38c3f1c1db0421) (w 0x24ae11b87390f72 0xc8c1ea84830bf9 0x12b41c783fb07ee 0x1ccc11b85010f72))) (q (q (w 0x1972241c74f0b6a 0x24ac241812f01f6 0x6d403a84dd09be 0x237c0c581330d4e) (w 0x172c0a682f702da 0x1c4a0c5c5cb137e 0x172e367848389be 0x29ba0c5c2f70316)) (q (w 0xa2c40085790496 0x4c410b8aa68bfb 0x147429f87f1032e 0xcac1fd85bf0b02) (w 0x224c32781330c1e 0x14fc55948df80ea 0xfdc2df893f1257 0x4cc327893387be)))) (q (q (q (w 0x1a1c46f81b30c1e 0x1d41ca86d10d96 0xfec2b685be91bf 0x183c09f832b0222) (w 0x15b603a86d10d0e 0x2cc3b8c77107ed 0x1454109894f1343 0x9a410b82230296)) (q (w 0x2736145828d032e 0x122c15b8601144d 0x173421b843f0b6a 0x4542a084c707ee) (w 0x17cc2f38501050e 0x6a41ca80751102 0x4560d781ab036a 0x253c1fb892b0b7d))) (q (q (w 0x6ac0d7893f0a2a 0x22042bf855b139a 0x237c2b681330c9e 0x1b441ca80750bce) (w 0x29a436d86870d96 0x14ec2ac89f28adb 0x237e123812e8be7 0x17f44ba85f38be6)) (q (w 0x137c30e492b92ea 0x15b449581b313e3 0xbdc0b6814d0316 0x17ce03a85f29257) (w 0x17ce2f980750bf9 0x9942fec4df0cb9 0x15e4200828893e7 0x198c07d812f0e9e))))))) (q (q (q (q (q (q (w 0x161c14f80428803 0xa7e49e893f0b3a 0x103620684090981 0x50c0a280fb0499) (w 0x19741ec840d053e 0xfdc1fd82fb0bce 0x15cc3ad87a10b6a 0xe5429b85390e9e)) (q (w 0x192452c893c849b 0x30c07d86530cb2 0x137c1268131025e 0x27cc03a840109ba) (w 0x4cc2f981ab035e 0x5b406d856d1256 0x5340fd82f714d2 0x271c17b85cb0316))) (q (q (w 0x53617b826b05ee 0xa340a582170425 0xfc40a6418b832e 0x93622284d0829b) (w 0x2552114c6bd0451 0x20da17bc0670366 0x9ba1f9c38f07e6 0x77c3d144018952)) (q (w 0x133c18985948953 0x9dc46481250242 0x21a090c0af047a 0x424090408780ba) (w 0xc4e0eb88a08243 0x1ed20f6c1ed01d1 0x42c005453783ae 0x4822b9c10d0adb)))) (q (q (q (w 0xb341fd4649829a 0x23ac31142cd863e 0x8744be46538d8a 0x1f5410e81a28cb3) (w 0xe542b2860d0c4a 0x194c27488e28347 0x68c36286230e86 0x9dc0fe41a380ea)) (q (w 0x68c30a855d0366 0x22740b680750c92 0x4bc02281008347 0x30c05f85790e9e) (w 0x1576400878d0516 0x279c074838f1341 0x3640764565815e 0x159401c80330766))) (q (q (w 0x4940ee83d507ca 0x42413b80af04b2 0x404023832083bb 0x4bc0988157012e) (w 0x147429f86010332 0x152c1fb85bf0b6a 0x1d449f893d149a 0x135c526845c808f)) (q (w 0x1a543a1893f09aa 0x11d4144821d0e46 0x14e43a787a10af2 0x3143ea82b50f1a) (w 0x1143bc415780ea 0x154c1fb817b0b7e 0x24fc49e8047149a 0x1dc2023c1ab00ea))))) (q (q (q (q (w 0x24fc0238a4d0186 0x1d40ee404780ea 0x5340d1812102da 0x42446b81090fee) (w 0x8a447186048243 0x60c13684e902ce 0x65414581970286 0xbfa0a1c07503fa)) (q (w 0x181406283df04da 0x9840a1417b8c1a 0x135c0bd81b30516 0x15e429d8559097a) (w 0x1c940b941438e9e 0x18944f786fd0d2e 0x50c3a6817380ea 0x1d407a83bb025e))) (q (q (w 0xfe43c7889e82f7 0x18340c883df0366 0x1f5435e86850c9a 0x50e25e80750286) (w 0x64403e811707f1 0x149c3c7864d0c1a 0x654400855b0c26 0xf541d7411780ea)) (q (w 0x189430981838e9a 0x5dc08b81b30c1a 0x140412c825b03a6 0x5dc4a041a382da) (w 0x18920eec2611002 0x68c0ee81b304f2 0x5b40a1807502f6 0x74c0bb81168287)))) (q (q (q (w 0x50a08bc25904b6 0x9b40b9414381b6 0xa243f886050e9a 0xeec097874f0af2) (w 0x18320bdc07501ea 0x7f40e981b312fa 0x1d3c3ea41a384b2 0xa240d985790c1a)) (q (w 0x5ec0d1826103ba 0x5b403a8143042e 0xf741ec82cc8287 0x1fbc471859b0b7e) (w 0x185435c86550656 0x36c0a186f30e02 0x12f4090816d00ea 0x1b0c1ef81188287))) (q (q (w 0x247426a84d70cc2 0x65208cc0f5097a 0x5dc1ee83d90e06 0xad43a0825702d6) (w 0x2c062891d034e 0x199437e86970e4a 0xeec280874d0d8e 0x145c085810d078a)) (q (w 0x156429c882d0f42 0x4bc3a785b50a76 0x125a0b5c07501ea 0x3d436380c510e2) (w 0x1e840b5827904a2 0x1d407a812f0a72 0x4841e2811902da 0xf7c33041198286)))))) (q (q (q (w 0x140430983af09aa 0x9640ef89ad03a6 0x23920a1c25b02ee 0x11d41ef83db07ae) (w 0x14e426b87a105fe 0x3143ea82b50f1a 0x50c130893900ea 0x184c0c185748287)) (q (w 0x5dc12c81d30a02 0x2044363416b84b6 0x15d4363416b82d6 0x4640a1816b04f2) (w 0x46611e812102da 0x5b408c88110745 0x7bc3d141198242 0x2ac4329414389f6))) (w 0x5ac130814282d7 0x16d425385790776 0x1d407a812f0e9e 0x17b82da))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,623996740285039763058804392023),(10,1012735900393173226457181380626),(20,16443203767),(24,76171108290306255799656535),(32,344407132068796440852296513231821969244207),(33,103375628089503363965288518),(35,51427341011630105125531650758607816968155066835849354119890591772),(37,76472675504782428916056208),(38,23112682183654437278823635054802226380521163382849),(39,616567590700063592867387826342),(40,2821381867105012213874358324061170997150801985),(47,1044952773643403353),(54,1049458024551973016),(67,62871706505693199774892168),(76,931039717331005828323848421448),(77,34456821090471478885957638),(115,9187577548526832779416),(128,163425615864559321056148537350),(130,100059182391311),(138,180357981061936285918936800139535018142127103945203741),(139,2096524610115436778609090899446501860566229023),(140,338958294024548294820018824911317998510111),(141,344406966260221737396453067484519012507695),(143,1116992773347090489),(144,37056571293585210202491442903841775647),(147,1116998270905163831),(161,1139531664621789358),(163,194621209395299),(164,1819509227992186914),(166,1004408281698148505),(167,41875509543755105667484650168803401775),(169,10846928735012546469894),(170,10847144907794660253702),(171,5111781267699367647341605057585183),(176,71939609680754869359984774),(181,53174150319632039369828203833384624159),(182,1425454),(185,5821675521553733978885337509126175),(188,9150422825756194070571),(189,22655762166280085319929028825238856736254965768223),(192,1071958977708155046),(196,2064414),(197,792372905794208187097280798734),(200,819734303528853558),(201,1441214007528095791),(208,106115490046128),(220,5111697116492337439624285869432863),(222,9298001286895514681375),(224,819738700904062999),(234,1378164162030886930),(236,101167352037523),(243,1094477525801844870),(246,6789208051429613420680),(294,1121528813870317752),(295,8929224051753341321418),(297,344406966280504147000104737934856757633071),(298,157233317142550),(309,12886425664),(311,307039355139028683867243692060),(327,8523265060698026549423),(335,3813582614325187519925473963836223475000139810),(337,5030498124719889578490629049409567),(339,3579082725447916797974),(340,14794739153262386675778),(346,53332153016342),(349,12027736550504451858438),(354,8781690634858845749391),(364,1585400116922777688),(368,1540347076943732806),(369,9335137999663945719984),(379,55617339503370884014661649),(384,139104932995265),(385,116011027513491),(388,133605160050886),(389,14832836817),(392,8892402621749917253808),(393,1035930730981941422),(400,12322888959833321889823),(411,36574175471427282584936465),(413,626468993401386954674701606967),(414,1139547611231748280),(418,1522279351851835410),(428,8929188018558074314926),(429,113652751979878864227467320),(450,133606300901530),(466,136903762043084),(467,119311441690777),(483,999917328870719511),(484,999920077246775434),(505,911199131335221672207444549680),(506,8929224051753341321420),(510,1094477526137757862),(512,411081704302820336640941877109647317630990),(515,1544791853705740358),(517,1288077325338140697),(518,206716307021912),(521,8966153550553824026798),(523,1612345848116207654),(526,4169401060402902851606),(534,1085494518957662409),(537,139104932790425),(542,235851754471504),(543,13282160193960348811304),(544,13282196222757367775272),(545,2028404381750012621017260467806214),(550,9335174031211019157688),(551,9150666055327894225062),(552,194621410746467),(559,14832697501),(563,1135039613222322352),(569,3209985700644520189978),(570,188022327369750),(575,9187577559523492864209),(577,786491),(578,1139516821147631786),(583,5111781303064322214298923202953263),(585,1441187618846343197),(595,106394770402078996147478615),(596,133603280773294),(597,1675407238955417684),(599,616567590700032063271412637841),(603,9335174029560409325768),(605,136905641001160),(607,124523824041332732282282032),(613,9335173933341664993310),(624,1837536825339363386),(629,130845172359183),(630,11142585547498675355659),(632,42041724011787547589925347352306376718),(642,14351864145614343323654),(643,1860017436120989718),(644,14499438098204019736582),(645,97025631923318545212702776),(646,1747451633954258978),(647,282280554242609088729612304402),(648,14942159955973048975366),(649,15089733908562725388294),(650,1842027226129039394),(651,3449143),(652,3481969),(653,3514655),(654,3547439),(655,792372905941800154085466693646),(656,106115422896282),(657,3318029),(658,8194885798074592952549515871928349),(660,3547409),(661,3449113),(662,3514649),(663,3547417),(664,2398346971400487747601),(665,15237406969485557424159),(666,1010265461993558870817996603458),(667,139100771770522),(670,1121530462063755417),(671,3547423),(672,1769969632091111458),(673,1805998429110075426),(674,14499591248083033849922),(675,186344292125316842927280541753413240682309786668359709),(676,1139544861982597307),(680,3350823),(682,1982589),(683,299601136580997818180438376462),(684,3481903),(686,118429231137957005414474126515137293811726),(688,139104060137655),(689,3055923),(691,307039356319737415769300418588),(693,3547447),(694,102814740201606),(696,3350841),(697,12550627462),(699,846779546229653675),(702,75262421181789879809835055),(704,3547457),(705,3318109),(706,2028448957264014187361744988487686),(707,14942313105852063088706),(708,842270998531358858),(709,1139544862318362829),(710,1950089428668399638),(711,15052993570294320398402),(713,12282282134),(714,136903761952921),(715,360328654200455182),(716,31133049948863736691679246),(718,3187027),(720,3579082729849721864214),(721,3383639),(722,133605830926514),(724,3514711),(726,132505379938449),(727,8523395679382683197575),(728,11806780977473848311855),(729,333304857412976654),(733,4169432588352093691951),(734,16175128798),(736,1012721393541574235948121825294),(738,3383655),(739,869297544366366874),(740,3481959),(741,1523808),(744,1094501167382618295),(745,277330306866276256178097160226),(746,1121502421899804825),(747,1292595222710714416),(749,12550750362),(750,36574175471422335386845231),(751,8191327264457543041159),(755,544988887064846350),(756,8597223194669492920498),(758,1896081971361808440),(759,103366643826845),(760,36574286156398625823326246),(761,292766414593712159),(763,1139540462862344379),(764,1121523865061171353),(765,8965959893570152513674),(766,10469466140),(767,3247018815222519644185),(768,3383631),(773,8855301942176215605295),(777,215421214130975408019552419871),(781,136905506619481),(783,131951059804241),(790,1441220604597854264),(805,702630267856855070),(812,36573216069575573701386254),(813,1035930179346415643),(833,1094496770006950035),(837,42041865956465612231869019967563464790),(838,1544782504635129870),(845,139104932987068),(847,11807055747636974329912),(848,16980476089),(849,819738705199775883),(850,1094478076094898330),(851,344407131318339850018820343174010004430879),(852,134704336044232),(853,12618009843415447429145),(854,8966135536155247394970),(855,139104932921527),(890,16913186902),(893,6899911046515800621087),(903,103366643867822),(930,1121528814205984976),(931,157240296464398),(932,196819561537603),(933,196819561537571),(934,139104932823227),(935,3383583),(936,2629919),(937,1445681871819456550),(938,1117024659184681049),(939,238048629948464),(940,2398328957551734079502),(941,3449209),(942,8523395679382683443335),(943,1292599621294161976),(944,3579082729848245289008),(945,3383599),(946,3579064711049407315990),(947,4464634536726975152184),(948,1085494518353567920),(949,4464634536726706651192),(950,13872496542763753201752),(951,2892063),(953,139104932692121),(954,931027632943218496799532130360),(955,1585335794821431325),(957,11142297321521979711530),(958,138548129259536),(959,1094478076094898346),(960,1441214007528063023),(961,1734183115005848895502),(962,8191322754810400415879),(963,11437526296992653131814),(964,166578092195854),(965,1139547611231568050),(966,2398346971950243561486),(967,3514721),(968,16241918016),(969,3481935),(970,157786428899408),(971,10537361542),(972,3383607),(973,4464634531777360658488),(974,1139516821147566234),(975,1292563883072208918),(976,3449175),(977,103366643826862),(978,3247018808625449877526),(979,1292563883072307222),(980,963870386218524806),(981,1040432131183337622),(982,16980353224),(983,1117010367546597430),(984,188572754444368),(985,1116998272918749241),(986,139100771729562),(987,14315123807345938333762),(988,1139547611231617208),(989,55617339503370884081901599),(990,103366643826827),(991,594269253716439543481719144462),(992,139100771729582),(993,9335115473417257050290),(994,1085473625686343855),(995,1139547611231699122),(996,111230030526305587991805976),(997,508960090112999438),(998,16644980856),(999,9298280537558256320614),(1000,1139547611231748312),(1001,138552827920470),(1002,1288077325875011598),(1003,3247018808625449869326),(1004,1044962120432017583),(1005,1040432130981970062),(1006,7084396503851032731712),(1007,1134992872366907451),(1008,8486340029205837258813),(1009,133603012305046),(1010,13208413754460270542886),(1011,7563885732483294199948),(1012,1771099121151404851214),(1013,106115422937258),(1014,842274297670213779),(1017,67103316034431699526033558),(1018,118211661627592),(1019,12550873242),(1020,139104932274265),(1021,16040878255),(1022,247607956756593337525648572422),(1023,13872496542762679066649),(1024,2398346971951317467150),(1025,292766964282376209),(1026,139104932921560),(1027,13872496542762075086873),(1028,12550856861),(1029,1139532765609935048),(1030,2398346976349900914710),(1031,1982560),(1032,139104932552857),(1033,999920077649698963),(1034,16980476124),(1035,1103514963975757970),(1036,102816619585632),(1037,828762948696686730),(1038,282280555201983913344918634514),(1039,1693488158186602552),(1040,1693481561116835896),(1041,1139544860908855483),(1042,1080959577744744497),(1043,594274090083935931278956806284),(1044,57125324059521076750049297),(1045,133605092835482),(1046,3449191),(1047,999917328870465671),(1048,8191349782456284315798),(1049,122060556353740),(1050,13872496542762007986201),(1052,1693488158186733624),(1053,2064480),(1054,2250768520160596975638),(1055,12953452704),(1056,1094477526070509718),(1057,1094477526070542490),(1058,16242229350),(1059,4169432588351825117201),(1060,1099011914909311159),(1061,1094496769738989718),(1062,842273746773524627),(1063,1585320401323089945),(1064,999917328870744214),(1065,1139531664621789338),(1066,3247018815222519644182),(1067,8892402614601480544361),(1068,157786428899416),(1069,122059885224090),(1070,1288077324264357913),(1071,1094498968359362743),(1072,193528878342224),(1073,136905573990589),(1074,1441220604597829661),(1075,16913375453),(1076,132504104624303),(1077,3579064714900986707990),(1078,869298094457725081),(1079,1085498363892015185),(1080,16443203754),(1081,157786428866640),(1082,3579064711049407315982),(1083,436897544447148049),(1084,1288061931101593622),(1085,436897547735875654),(1086,2066283061724846440470),(1087,1657386792527921249),(1088,71281879755113446050935068599582433294),(1089,5111783786199394620848090802684006),(1090,193522167455817),(1091,6825840306605026451516),(1092,344407132068786529473853938402872997142575),(1093,136905506832567),(1094,1585333595798208599),(1095,193528878342232),(1096,83569997979735),(1097,4612122915974116933661),(1098,106394622413788640529014812),(1099,999917878962176135),(1100,121510599155912),(1101,106115489857689),(1102,16980074653),(1103,582583352616985332079934690775999503859726),(1104,1035929081647349934),(1105,16309305559),(1106,1288077325875011610),(1107,13208413754460270772294),(1108,5111622837368789891062566918414367),(1109,1139547609688113365),(1110,136905506963643),(1111,1020159315771765876592269074488),(1112,136905506881719),(1113,9298239962829606625341),(1114,5111783770481550995749568011313199),(1115,4464634540575601393744),(1116,436899746759131150),(1117,3579082725450802520081),(1118,360326455177199633),(1119,436897547735842830),(1120,999918428583772362),(1121,999914579554689163),(1122,8966117537701804040339),(1123,11437373169657520209951),(1125,98416425255046),(1126,12953297049),(1127,157232243359761),(1128,101167352135815),(1129,1121530462130938039),(1130,85222285721734),(1132,118207768879242),(1133,8855306451275415290000),(1134,1094496768799236243),(1135,1288063032492285966),(1136,1139544862251253964),(1139,999917328870269063),(1140,133605830877331),(1142,9039877474802530959496),(1143,8892402627796627103889),(1144,16241221662),(1145,931043344219167655751412547668),(1146,139104530219186),(1147,136905372803299),(1148,7261830577983853547571568783458310),(1149,16175096030),(1150,139101174431904),(1151,1085473625417711761),(1152,297137347494842340576483147810),(1153,4464548965583463874585),(1154,1949911),(1155,8966117537701804040345),(1156,1288059732078313497),(1157,16980476104),(1158,139104597278907),(1159,139104932954299),(1160,7969822200590522040456),(1161,130307027779789),(1162,7895909093815544946774),(1163,511805285337479959051515661745160391819330),(1164,1040432681274515591),(1165,1585333595798167632),(1166,136905506832571),(1167,139104395952333),(1168,139104932790456),(1169,1982494),(1170,2066283061724846432270),(1171,139104530170013),(1172,4169432588351825379376),(1174,116009685147786),(1175,1022413884181561479),(1176,42041703697179110246592365591158857775),(1177,11419096710951787217634185689634441494847857860622),(1178,94018647244934),(1179,102266796220470),(1181,123615100291544634567647238),(1183,14905419607257471377442),(1185,8781442908838572466311),(1186,139104597278899),(1187,8781487944834846146698),(1188,122060556288147),(1189,1121502422637977753),(1190,106115221422237),(1191,123314123386407213708361757),(1192,100617327452256),(1193,1139532765609918618),(1195,1292601816894603293),(1196,1589864679927570446),(1197,8486502191235264069766),(1198,133605831139506),(1199,2028404386888058061867123749240838),(1200,102816082509963),(1201,1040432681274695830),(1202,1040449725651321031),(1203,1035928531287326854),(1204,139104060145843),(1205,1049460773398061206),(1206,1071983720074961031),(1207,599230082293228958457462407307),(1208,3579064711049407283214),(1209,136905574121651),(1210,9664061455),(1211,1504258906229702670),(1212,12617969311018801094687),(1213,1080966175620202523),(1214,3209985700644520189966),(1215,134156727894231),(1216,1504264404458881038),(1217,105557411618831),(1218,8929021365024385925136),(1219,131406405189836),(1220,14965981214),(1221,133605830893746),(1222,1035945574924869696),(1223,12550873258),(1224,1071983720075149383),(1225,9335151511010368905354),(1226,1099011915781652655),(1227,227054520451086),(1228,122059884806282),(1229,968374537145409671),(1230,193520556769297),(1231,16175194339),(1233,106115422945440),(1234,139104597442748),(1235,139100771729578),(1236,122608432103488),(1237,1071953480082710663),(1239,1121530463741853880),(1240,16240828446),(1241,1860013037537542158),(1242,193521630584924),(1243,13577348635934797389872),(1244,1139516821147680944),(1245,1121528814205984944),(1246,999897533902905482),(1247,483358),(1248,914332989407846546),(1249,12550873262),(1250,139104597115065),(1251,1523742),(1252,1094501165637755054),(1253,14362239062),(1254,16071231834151179881818416691816724805327338605262359377453070),(1255,16912957470),(1256,136355549880525),(1257,97025631923314147166126128),(1258,9150422813659485626426),(1259,1121523865061171383),(1260,136353804386393),(1261,134702523932838),(1262,1089954680358510679),(1263,2085284389345520569269705536528630631283023901),(1264,15503966383),(1265,122056126210131),(1266,12322888965331752443921),(1268,193521630584920),(1269,9187397371002807853192),(1270,139101174431920),(1271,1134986279256858705),(1272,9664159760),(1273,85766269542459),(1274,11437526291494759424041),(1275,1135033558256771143),(1276,101167351849095),(1277,7583965214),(1278,9003105614086855344295),(1279,9150675058121249792105),(1280,130302598029450),(1281,846779546229465235),(1282,869297544702083246),(1283,1094498966815842487),(1284,7121285486749557317799),(1285,1094496769738989703),(1286,123615100178952994481725446),(1287,999920077112828061),(1288,106115422937262),(1289,1932092074401251350),(1290,102816283967627),(1292,842270998262898835),(1293,1094477526137757831),(1294,16912449651),(1295,1117012018828206232),(1296,8560311685525890449543),(1297,1040432681274720431),(1298,43524539532361890814877727),(1300,133605092581515),(1303,1523827),(1304,963870386016215063),(1305,12214296630),(1306,133605092442262),(1307,133606300901577),(1308,11437373169657520111647),(1309,1441187618913443865),(1310,1121502422369714342),(1311,216198623187427350),(1312,56221765875489266360246303),(1313,14966063190),(1315,869298093920878737),(1316,1099011913835569335),(1317,131406874632330),(1318,122408351372412926619615298),(1319,102814740267142),(1321,1094496770007195795),(1322,65288783485255803557019783),(1323,157233317142554),(1325,1121530463808970936),(1326,7895909072372517560347),(1327,122059885199453),(1328,1071953480082833423),(1329,16175055023),(1330,136905506881729),(1332,14362820694),(1334,1099011914708263090),(1337,2398346975798534291481),(1338,1445687919401754646),(1339,133055269781590),(1341,9335174031209743712409),(1342,1139547611231649980),(1343,139102986404025),(1344,1135039612819660976),(1347,1675407238955417693),(1348,1801508028521791572),(1349,1360184397399375886),(1350,122406174417886809864421391),(1351,963870386016665623),(1352,1292559484488859662),(1353,1094498966547349654),(1355,8781690611767021273263),(1356,1139544311354597559),(1357,139104530219191),(1358,8892402627246401388689),(1360,12685074598),(1361,76473487377727443424665746),(1362,101167352037399),(1364,10552366373101231136782),(1365,75264524651099022461124785),(1368,1441218405574606903),(1371,6715317470896962609180),(1372,1288077325875011601),(1373,16912924726),(1375,16913416316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404594,get4 s2404594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ec30687af10ed 0x9b43a1417b81ea 0x14040a781570cc6 0x46c19d825282af) (w 0x55e0b6815700a2 0xc8c02881a90911 0xfec0a7893113be 0x19343d786c507ee)) (q (w 0x55c35e86850d6e 0x4bc3a785b502f6 0x5b403a850101ea 0x188a0bdc1190242) (w 0x20943048619022a 0x147c0b588950366 0x15642bc85b508ea 0x14e429d874f0f42))) (q (q (w 0x5b403a80c50faa 0x45c4ef882882d7 0x18343d786c50366 0x1af434286b70c9a) (w 0x46a08bc16d02d6 0x1b140a7805109e2 0x5ec08b81570f5e 0x4840b680750a02)) (q (w 0x1a2c24740518232 0x4840b6811900a2 0x84c00f81ec80a3 0xbda08bc0cb11a2) (w 0x1fb4527411984da 0x4862aa8abe8237 0x53411781170235 0x14411780510df6)))) (q (q (q (w 0x45e440857e80a3 0x46e39e84d90dad 0x2c019808713d5 0xe425d84ce810f) (w 0x13ea0a7c9eb0b2a 0x12e4141814f07da 0x13a436e4157847a 0x65414583f7048a)) (q (w 0x23c07881a9071e 0x209c03c80330046 0x1ea203cc16d00ea 0x165407680f3003a) (w 0x4a2047c05d023a 0xe3c26780af03ee 0x53403c832307f6 0x14ec2ac83bb0372))) (q (q (w 0x4bc3a785b50af2 0x1440b6807501ea 0x112c2684079820e 0x3a2078c5950562) (w 0x21c00580330046 0xce40a74087815e 0x40c0478079010e 0x5b402881b9020e)) (q (w 0x48a03cc23d029a 0x1740a74087815e 0x10dc2dd408f810e 0x165407884d10236) (w 0x23c1ea83e907ca 0x5340dc8079047a 0x290203cc05102da 0x5b40a6807902ae))))) (q (q (q (q (w 0x3ca03cc05114d2 0x3c415680b10076 0x2c452a403b8b2a 0x8dc2ca80f10076) (w 0x14040e684888077 0x2c611b814e811f 0x12a078c0af01d1 0x1b5a025c0af0506)) (q (w 0x5b43df85bb048a 0x48e26c860e823b 0x3c2094c77d0c1d 0x53e0658213003e) (w 0x13a436e817311bd 0x182c21b87bb023a 0x1d42ca803b09a2 0x49201dc23702da))) (q (q (w 0x182c3dd8261015e 0x21c18a830f011e 0x1e5c0b6803b07d2 0x21a01dc237029e) (w 0xec058805d07d2 0xee11b814f0f2e 0xec1f581570095 0x144534814d00f2)) (q (w 0x29a445a816c8077 0x21dc1b888bc8097 0x64413280fb0a62 0x2224512864d0c1a) (w 0x29a40b6804b0082 0x193a020c03b00a2 0x12e36e860f0232 0x12c3ef82f70ef9)))) (q (q (q (w 0x135436c404b82da 0x111445081db00bb 0x1eec36b81a908ce 0x1b74327826d0afa) (w 0x1e611b816d0a02 0x1cf43a084af1391 0x15f40d484dd09b2 0x12c03c87df1152)) (q (w 0x247a025c23702da 0x1b5c03cc77307ce 0x1fe4440889f036a 0x1b2c368864f00ea) (w 0x7ec25e80db0d0e 0xf6414f408782da 0xfec1fb8325064e 0x1d3c1c787a10b6a))) (q (q (w 0x1a4409787b90a72 0x25ec32f87390e3e 0x1d426e8079036a 0x8dc02580870d4e) (w 0x29a40b6803b0082 0xa8c359403b80a2 0xa2453a880c8083 0x137c39a821d107a)) (q (w 0x5b40208a33018a 0x142c146404194d2 0x1e60bc87348097 0x147429f87470315) (w 0x13a41fb85bf0b02 0x21e03a88930aba 0x6bc03a8933008d 0xe540fd808709ae)))))) (q (q (q (q (q (w 0x1002023c0750bce 0x21e2c0851d139a 0x1b5426d84b50db1 0x16fc1fb83d509f6) (w 0x9840258223010e 0x1d436886cb0d0e 0x45c14540878dba 0x179c1ca80870aba)) (q (w 0x1b2c368804700ea 0x45413740878d0e 0x6ac36886cb0d0e 0x23e0da86d7035e) (w 0x2fc10984ed0a21 0x4bc09880b30186 0x1302058c51d0a7e 0x122c2c3843706ba))) (q (q (w 0xfdc1fd8323064a 0x24fc05885bf0bea 0x179c1ca8501042e 0xfea08ac1a900ea) (w 0x1d6c3c784c710de 0x454144857b0afe 0x6a40da86d7011e 0x1b6c1ca8047010e)) (q (w 0x140434386cb0da2 0x21e26f8734808f 0x5b2047c16d008e 0xd742b341158be6) (w 0x2a1c1fb4117864a 0x1d3c3ad85b5098a 0x1374123812f0a72 0x1a5c39285430bc6)))) (q (q (q (w 0x1d7c0974119872a 0xfac27d8247094a 0x27cc13382870232 0x6bc0d5839504c2) (w 0xadc04c411980ea 0xf841ab835d06e6 0xfec1fb8325129e 0x17342d585bf0bea)) (q (w 0x150428a85830162 0x6d41ca8217127e 0x1d42f381af0356 0xfec08b83f68163) (w 0x1e6c2bf878f1102 0x179c1ca80b10512 0x1a3c37b871d00ea 0x45408c84df09b2))) (q (q (w 0xec0208047011e 0xfc40b6805114d2 0x1063de881a8077 0x11e0eb822f1141) (w 0x1114217804f0809 0x1c540a581510e22 0x85c28b81b5040a 0x25f429c87190f1a)) (q (w 0x3143ea86590c26 0x5dc0e980750a02 0x254444e871a809f 0x96412d804f0d76) (w 0x9dc08486ff02da 0x74c3d1404f8076 0x1aec40887190cb2 0x151c2d840518076))))) (q (q (q (q (w 0x1c6c26a84d704da 0x1d3c2bc80510006 0x5b403a86bb0faa 0x102001c03b0cae) (w 0xc11787ed1032 0x135c2a340038076 0x9e438d405189aa 0x15e414487b300a2)) (q (w 0x1f54298874f0c2e 0x98403a86bb018a 0x14413c81bc80a3 0x5b402786570006) (w 0xec2e5803b0dfe 0xee0c4800387e2 0x12a027c5010589 0x204433f8395043a))) (q (q (w 0xc72025c66b0ce2 0xc025405188b2 0x12e001803b0cda 0x19e447881e30f45) (w 0xc025866d0006 0x13433f404b87e2 0x6d433d81890996 0x19b433881b30c0e)) (q (w 0x12e00186690096 0x1cc2026c151082d 0x962047c73d09ae 0x1c3c33640b183be) (w 0x12e1f880030096 0x19b208acab70cc5 0xec025800304f2 0xec00189be8077)))) (q (q (q (w 0x12e2588a5a8077 0xe001803b0ce5 0x81419f8a130ad1 0x1f1c25681d3093a) (w 0xe5434683768077 0x3144c6803b0dde 0x1bb41f886e11306 0x100c26b84db0de2)) (q (w 0x1b9c0a8866f0dd2 0xc35a86e30d3a 0x137c40886c88077 0x23208bc0030dd2) (w 0x25b400f814b1516 0x18442808161086a 0xfec15983230656 0x1e842ac85b506ee))) (q (q (w 0x1f5429c853b0e9e 0x19bc062869d1306 0xfc437083950d6a 0x27d200fc6e30dde) (w 0x17341a2843f013e 0xaa42a289170b3e 0xca419283d9011b 0x16d41ba83fb07ee)) (q (w 0x1d3c3ad85170f42 0x194415a87d50a72 0x123426f86c9113a 0x3141ca801f080a) (w 0x45c37783f10dc2 0x1b7c372814d09c6 0x103c33786b50dc6 0x1a744c186e90076))))))) (q (q (q (q (q (q (w 0x135c378401f8006 0xc374801f0077 0x45e25884cc803f 0x161208cc14b1321) (w 0x11c364411d8682 0xc374801f09be 0x49624c84cc808f 0x1e420a6c4d90d91)) (q (w 0x9e43ee414f8006 0x31c00584df0d92 0x137c36441579232 0x53c0ab821103c6) (w 0xc3748047003e 0x1ba401d801f045e 0x137c39940038006 0x1a6a00fca2f0db2))) (q (q (w 0xc180801f04ea 0xfdc4ac879c8077 0x1c22023c3d50776 0x11c0a1414f9396) (w 0x25d40a787cd072a 0x26e414c81a90272 0xec00f83f104ea 0xee407816d0006)) (q (w 0xea023c3f10e0d 0x287201dc0030472 0xfc4384415789aa 0x1ccc26b874082c3) (w 0x5ac01d815682d7 0x3ec097403b8076 0x1cc4180873482af 0x1d40ab416b8e6e)))) (q (q (q (w 0x55e36a86790cba 0x19b20b9c23911f9 0x55c26f86b30faa 0x1c9c4f2861c82f3) (w 0x1b4c4f2860e82f7 0x14ec3c9817b09be 0x25d41f88a6902f2 0x5b446681730272)) (q (w 0x21c36d417b8006 0x21c11f87b8810f 0x5e20c1c38f072a 0x62e4ba861f10e6) (w 0x11d41bb82cb0119 0xbec1ec80c512f2 0xfec1fb88950322 0x145c3d085b5081a))) (q (q (w 0x14e43a780870eb6 0x62c0bc84710602 0x271c0b9813912ea 0x23341f88a690306) (w 0xec246816d0006 0x2360bd840f09c6 0x16620bdc27f1349 0x1c9c30e870500d6)) (q (w 0x64613a889a8307 0x12a20d1c2391371 0x60c35f41a784ea 0x180402881948307) (w 0x1462df85b50a3a 0xc01d81a70119 0x12c40f5849e811b 0x6ac02584028357))))) (q (q (q (q (w 0x1692025c23f0532 0xdec07641ab83d6 0x1dbc0bc40ed8706 0x3b40d9ca69094e) (w 0x7ac0fb81f50942 0xa740e58975119a 0x12c046816d0532 0xc11c80030076)) (q (w 0x119c47b81aa8097 0xfea076c5010526 0x1b520c1c18300a2 0x27bc0dcc4d709b2) (w 0x133c1c78183037b 0x6a4258853d14b6 0x4e44ba80ed052e 0x23401d823f02da))) (q (q (w 0x6ca076c0030096 0x3b40c1c97507e2 0xc02581350272 0x183a025c08d02da) (w 0x233400140ed93e2 0x20c04083168367 0x137c26b86dc8103 0x16ac29f81570107)) (q (w 0x3a405981cd86ea 0x16541e183b90102 0x1284534838f067e 0x7d446d853d099e) (w 0x5b40d984b103d6 0xa642ea84630076 0x2340258003047e 0x3a651986b28103)))) (q (q (q (w 0x3a41ca80c50399 0x128419f8087138e 0x226c0b681eb03ee 0xec0018a690366) (w 0x2061f8808d0102 0xfe40db84e70c49 0x14642da847d08ee 0x23c0bc853b0e9e)) (q (w 0x17e421b89750c3e 0xfc4534818b071e 0x20409a81390306 0x2340b680030096) (w 0xc13884a88097 0x12e02580818076 0x172a046c4df0d9d 0x135c38d41798096))) (q (q (w 0x12c38980030322 0x69c01d418382f2 0x290a01dc00302f2 0x5e40c1803b0062) (w 0x27b2018c5010096 0xee00180310466 0x12e25a8a9909f5 0x5cc01d8293003e)) (q (w 0x23fa001c0030062 0x136439b40318272 0xc01dc0830daa 0x20e03a866c8007) (w 0xa0b9c2750e1d 0xfc430a40038102 0x137426c87408103 0x5e402e86dc82f3)))))) (q (q (q (q (q (w 0x13e40f787c280bb 0x62e21e855a8307 0x9620c8ca5d0d99 0x69e0eb88d10ae6) (w 0x12d44d241b384e2 0x77607384fa839b 0x72c09d41ed8972 0x223a09dc299052e)) (q (w 0xca443941f58b6a 0x1b5a114c40b03fb 0x3ec43a423789be 0x18fc31880750652) (w 0x64452b42458c4e 0x1b5c26e87388323 0x69c53b82450452 0x276413f813b0096))) (q (q (w 0x1ca2129c18d0006 0x9fc0f64267856e 0x8b40c6800304a6 0x26c4336425387e2) (w 0x116c27c8561096a 0xfec2dc851908f6 0x9be00186290742 0x9bc33f83f103d9)) (q (w 0xa5c33d81a913f6 0x8b413f80030276 0x1b6a0f6c18d04a6 0x2aa40cb42538742) (w 0x180a137c51d0a7e 0xfe419586230742 0x5cc00f428387ee 0xa0c1ea84fb096a)))) (q (q (q (w 0x63400181d10602 0xa5c14c81370b7e 0x6a44ba826f0502 0x8b414c8297026e) (w 0x211a0b9c1ed0502 0x148c0a442838872 0x6140b482f900b2 0x1fc03e831d0092)) (q (w 0x14a43008197032a 0xfec2df85b50a3a 0x744180867f0742 0x6a44ba86070656) (w 0x8b414c8297026e 0x18a40f682810222 0x19d4333818d0006 0x102c4d4404982e6))) (q (q (w 0x12d4014801e80b3 0xa61fb83d509f6 0x16d4014827904d5 0xc31980590e9e) (w 0xa6024866f031a 0x1bbc02cc2311241 0x18cc014838f0742 0xa60c680030092)) (q (w 0x18c2024c4390dcd 0x102c340407d84a6 0xfc44ec407f8c8a 0xfc40c886708223) (w 0xfc448a870c82d3 0x16fc29f816882e7 0x18c20b4c17307ee 0x1fc26c866d0816))))) (q (q (q (q (w 0x5a403fc5bf0a7e 0x6160c680030222 0x234c4eb81ef1555 0x74613789888323) (w 0xc2df897500fe 0x20203fc1a9031a 0xcac09140818656 0x7b600083448247)) (q (w 0x27bc14c81370245 0x634001811107f6 0x11a091c299026e 0xfe41f9838f0322) (w 0x74404085e107f6 0xfea023c9750352 0x187c3e44081837a 0xe5c02f8191086e))) (q (q (w 0x9bc2f08081071e 0xdbc0d4818d0006 0x181c1cb899c80bf 0x48c023805f0c52) (w 0x1fc0c6800312ea 0x8b414b8299026e 0x1cf41ef865e808f 0x17e1fb82450452)) (q (w 0x22c431884dd0c81 0xc02f838f072e 0x192c4da407f831a 0x2762040c6810cf6) (w 0xc1b7805f00fe 0x26d408d405f831a 0x17e040805f02e6 0x6a44e7807504dd)))) (q (q (q (w 0x11c09d805f0b7e 0x634001822d052e 0xf42023c22d034e 0xd8c00480a105e6) (w 0xed406b80e7055e 0x234c266844906fe 0x7dc10888a111a2 0x11c0c6800303d6)) (q (w 0x1b741ef864e80bf 0x35c05284a102f2 0x4440b483f706de 0x23440c2818d0006) (w 0x9f40f581f70422 0x11c138805f008e 0xca43aa4047845a 0x1bc202fc3f707f2))) (q (q (w 0x1fe0148047029a 0x2061ef88090ca1 0x1b841cb88590815 0xc337863307e2) (w 0x11c3788081031a 0x2532014c07f0052 0x16f44fb4047845a 0x1d411487d70e7a)) (q (w 0x20613f8a7c80ff 0x46e1cb82290e71 0x35c00480a10bf5 0x12b407380808247) (w 0x5a611b8730829b 0xa41cb85bd0452 0xadc3eb4173850a 0x6340b989c882f3)))))))) (q (q (q (q (q (q (q (w 0x281a0b9c01f045a 0x16f42818413133e 0xe5c114808e830b 0x6341428029030a) (w 0x6460118840830b 0x46a0c2c18502e5 0x1d40bc41a789aa 0x16f426a872b02f3)) (q (w 0xa14014807f034e 0x217a03fc185072e 0x14c2ff833f1496 0x140c3bf825901ea) (w 0x61613a839703c6 0x964084822d0275 0x1cc209dc27503ae 0xe5c08d84db0452))) (q (q (w 0xa1401481850276 0x1fe06d817300fe 0x46e36984df0e4d 0x256a09dc5bd1391) (w 0x5ce109838d005a 0xf54096876f00bd 0x128a02fc3cb01ea 0x69e51e8185884e)) (q (w 0xc22092c41b0249 0xe320dec9d70842 0x10c20e8c2130856 0x6f4264820b0702) (w 0xd340d3812512fe 0x6160c2820e824b 0x61202fc05f07a5 0x11bc3e9834d03b6)))) (q (q (q (w 0xa14014818d0a06 0xa14014807f0276 0x23041db413b831a 0xe2400582bd00aa) (w 0x81c3ae8a35071a 0x1274250840303ca 0x8d43e9834d03e6 0x36c14280290276)) (q (w 0x10a41c6413b80fe 0x6f615783b6834f 0x2a103c1e31409 0x4ea105c0d101a6) (w 0x1f2a09dc18d040e 0xb44b3420780ea 0x4ec02e42298b26 0x8de19489708277))) (q (q (w 0x94e383824580ea 0x4ec137c18d1421 0x16d419589968277 0x140c4cf8a9a84fb) (w 0x5ca143c2850052 0x15dc2424173869a 0x7a14fc1e304ea 0x634508813b050e)) (q (w 0x53409282128547 0x232a092c33d0846 0x17e02f83cd00aa 0x34c059834d030a) (w 0x1d3c2da83f707aa 0x494059825304aa 0x53614280290a06 0x1f8a0c2c34d03a1))))) (q (q (q (q (w 0x1fc06d822d029a 0x228203fc13b0546 0x2cc040834d00be 0x11ba02fc3d501a6) (w 0xa428182a3031a 0xe3203fc07f050a 0x21a0a6c389143e 0xa140148503024a)) (q (w 0x49411a8086824b 0x1072092c3a101b6 0x1ee43aa89d900be 0xe3c1428029031a) (w 0x276202fc22d0166 0x8b41c787b902e6 0xa403f812500be 0xa8c09d80db050a))) (q (q (w 0x271c02fc26f003e 0x844050893480ff 0x286c138825904ae 0x17c03f892303c6) (w 0x1364397405f845a 0x137c31e407f8da6 0x17e02f81258c62 0x4ee01d828110da)) (q (w 0x2020b9c2330899 0xcf40b984490f5a 0x33c0c241738466 0x7461808086830b) (w 0x17c0e88173010d 0xa1c01d41738076 0x140c119818483a3 0x55c1ca81fc830b)))) (q (q (q (w 0x55e26f8a690e62 0x6dc14e81390c1d 0xe541fd80510352 0x1b5404186cd0652) (w 0x4ec0c281570dae 0xa14014805f0466 0x63423781d102e6 0x74414280290a06)) (q (w 0xa60c68a11003e 0x1d4028c7890329 0x4ee26d864080bf 0x282a0abc8910e09) (w 0x7ec0e0417387e2 0x6de2348a9c830b 0x1ab2051c0a31405 0x11b454b41c183ae))) (q (q (w 0x7f6204890083a3 0x282211ac40d122d 0xabc1e44253845a 0x9be4cc835506ca) (w 0x20ea143c1090b8d 0xadc36942a38052 0xb16014880e856b 0x1b3a166c0750fad)) (q (w 0xa7c04642f789ba 0xa8c162818d0e26 0x2e443c408d8052 0xa8e3c98976853f) (w 0x1b32162c22d1345 0xbdc38b42f993aa 0xbfe23a86f285ef 0xc3e382839b0c79)))))) (q (q (q (q (q (w 0x113a052c0a51331 0x1b3a18ac15b08da 0x20fa18bc6cd072a 0xff2193c16d038e) (w 0x5b43fd8a0704a6 0xe5438642538a06 0x94c01d43398e36 0xf2a046c121011a)) (q (w 0x8cc14e4253869a 0x68414a83128467 0xa56162808d04ea 0x140c0d0819d0fd5) (w 0x7c046829504ea 0x68613f81a0852b 0xb1615b832910d5 0xb1438943138d9e))) (q (q (w 0x1b6a162c31309be 0xe543894313862e 0x21c26f830e862f 0x2a6c14a42f985f2) (w 0x172a046c08d0806 0xa56508816d0052 0x532046c08d13c2 0x79406884a106d6)) (q (w 0x1772068c351118a 0x12426341e5844a 0x16dc2c0875b0f02 0x21c2024c3fb0b7e) (w 0x265450383fd033e 0x7020cfc1e30ff6 0x58c42041c18806 0x484281819f0246)))) (q (q (q (w 0x4340e041238076 0x484068830f8016 0x2132068c03b0246 0x67c18780c702c6) (w 0xec06881210a06 0x212427983ce81a3 0x96412f840300ae 0x1d3c098412383c6)) (q (w 0x6d41948075097e 0x894187c629033f 0x19da19dc0b30bba 0x1ed20cfc33b033e) (w 0xe84187433b83c2 0x984400430f8166 0xd0612f825902ee 0x342109c1630425))) (q (q (w 0xd5608683518a6e 0x14941fb835d0b0d 0x1d6c2bc85b50eda 0x14e43a7832f0666) (w 0x15b2199c12d0eca 0xa2a1a8c35106aa 0x260c11b43558ea6 0x2cc319866f0742)) (q (w 0x8dc187819e846f 0x67e059816d011a 0xf3c19f83d50b41 0xe54162423787a6) (w 0x67c0678a690236 0x24a20cfc3510166 0xc3e21c81b50652 0xe241b1c34d003d))))) (q (q (q (q (w 0xc3c1c7839514d2 0x1f843b0436582da 0x81a1b8c3d507d6 0xdc41e7820785da) (w 0x1374395437b836a 0xe545348389069a 0x1b4c33b837b071e 0x2340cf826b06ca)) (q (w 0x67e1a8816d01a2 0x2a342b780b5044d 0x14fc0a48541025e 0x1d942df81b1035a) (w 0xca41fd80491252 0x10e434486e50dbe 0x241c31940498dce 0xe3c1ca83a114d2))) (q (q (w 0x1374376866f0092 0x1b2407a816d03f6 0xe541c48a688093 0xccc31341ad871e) (w 0x18ec31586350c52 0xf2a0d8c5dd044a 0x4b419f874f03ea 0x33c53489c710aa)) (q (w 0x85c10980b30362 0x41c02a80f50bba 0x2340b683510092 0x1d3c52b41b1833e) (w 0x19dc3f0828b0af2 0x41c0da80f50362 0x2340b683510092 0x33c09241b1833e)))) (q (q (q (w 0x7d4114838a83eb 0xe3c1ca83a114d2 0x19da0d8c3510362 0x2c1b88949040e) (w 0x7d60b681b5061e 0x23540d680a90015 0x67c02481b103ea 0x12604680d106a2)) (q (w 0x168c0cfc2b706e5 0x6c61ea83f70b6a 0x126024835102d1 0x7d60be827904b5) (w 0x81e3f2814b0b25 0x6ec20a8451136d 0x14342a685c302a6 0x141428485130446))) (q (q (w 0x1d2c206876d098e 0x171428c875b0e92 0x10e42da85b90b6e 0xf416280c3017e) (w 0xd8c1c640bf93d2 0x49406782070566 0x131c11280bf14d2 0x17140c681fb0872)) (q (w 0x27a42db875b0b6a 0x2fe13589c70236 0x49406783630359 0x2fc1ca83a114d2) (w 0x124068808d03ea 0x2fe1a484a08093 0x4342018a9b003d 0x18f2024c0d10092))))))) (q (q (q (q (q (q (w 0x23a400f40c38276 0x344005833b0806 0xffc2f8413b8092 0x128c252814b042e) (w 0x7c25082150422 0x129444341f58872 0x1cac3f084a10422 0x1b9c36984dd0206)) (q (w 0x2a408581ad03ea 0x4ec00580a70142 0xf32024c08d0092 0x14dc0b4410387d6) (w 0x5a2068c04901a2 0x12602480d10ae6 0x12404381c10f99 0x4ee29b812081a3))) (q (q (w 0x124043857301a1 0x3460f789448093 0x48e0f181230b11 0xea09dc13b003d) (w 0x2a941bb41ad8382 0x131410b82b702c6 0x16d42db85a30eb6 0x70608d839507ee)) (q (w 0x49412a83a110b1 0x28d405980cf138e 0xf5425281c114d2 0x5b420183cd093a) (w 0x6c41e740cf8246 0x1e4c19089c68363 0x5b415b83730b4e 0xd3453481b105da)))) (q (q (q (w 0x6b4091811b067e 0x33c1a68a69072a 0x298c09d81ad0246 0x136415a40cf8092) (w 0x15cc067412393ee 0x293c067413b803e 0xfdc19f8a5e835b 0x1d3c3d085b506e6)) (q (w 0x271c03a812f0a72 0xadc00580f500aa 0x29a41ca80cf0236 0x128a0d6c1ad02da) (w 0x6b2054c0a70152 0x4ec20180a91146 0x1260248a63019e 0x2fa054c3430239))) (q (q (w 0x4344b740bf8966 0xbc41e540cf8012 0xabc183824e823b 0xbc408683ce8277) (w 0x6c61a78812835b 0x2a3a08ec11d1065 0x25941844185830a 0x49e09386b48383)) (q (w 0x7d601380230715 0xfe2103c0690c49 0x1ae195806b04fa 0x84e1958795119d) (w 0x692113c2bf0f09 0x1e7c09642298392 0x9f60e481b6849f 0x291a157c0d30bbd))))) (q (q (q (q (w 0xcac45d42b5826e 0xc3e0ae8942858b 0x9720f3c1e70b11 0x10d212ec26102ee) (w 0xcce23682c302ba 0x95219dc0b704a9 0x70c3ac43438f3e 0x2dc1a1434980d2)) (q (w 0x19e4393863d02a2 0xd8e13a89a486a3 0xd9613a82390f89 0x14e35280530efd) (w 0xac20c9c7510325 0x19aa1b8c4611156 0xdca0c2ca31030a 0xadc1bc437b880e))) (q (q (w 0xe0e11d89b88703 0x1c5a1d1c0690261 0xfc44f043af8652 0x1a40e1878c8767) (w 0x8c44ed84ce876b 0x21609e8084876f 0x1aa21e1c0750cf9 0xf4626884cf0896)) (q (w 0x4c21ebc9d30519 0x2406b43db9522 0x24c2c243e1800a 0x59c4af435f86be) (w 0x65404b80450036 0x1474098812f032e 0x11428943e58a7e 0x65c0ca80970036)))) (q (q (q (w 0x1d3c3b18255025e 0x5d40fe401b80ea 0xa341f2828a808b 0x24c09640978b02) (w 0x3ca049c0b501ba 0x15e43ba40b58472 0x3ce29c874f0eb6 0x1cca0cbc579115d)) (q (w 0x92c27041fd88a6 0x6c0ca812f08b2 0x17842ec851d0a7e 0x1a4c37c81fd08f6) (w 0xca445f401b863a 0x12ac2b181d4832b 0x163c16988f283fb 0xc7613c801e8497))) (q (q (w 0xda61b5836909f6 0x27741ca84330e7d 0x5841b5c717071e 0x75c4d341618eca) (w 0x9641dd8a7e87cb 0x66c0eb8aa1041e 0x27743eb419b87ca 0x1cac06382b70c82)) (q (w 0x18c011804f0016 0x1c2428081a5042a 0x1ed2027c67d07e2 0x13c0ac800b0216) (w 0x10140be819b03ae 0x13e00f812107ca 0x7c02781d70f81 0x66e0f08a18818f)))))) (q (q (q (q (q (w 0x2852052c10b0149 0x3ec23941e183c6 0x8f611e84d287d3 0x20ca093c11f024d) (w 0x3d42d943ed88c2 0xfce1e5895305da 0xdd21ffc397046d 0x45a200c39b0172)) (q (w 0x12b44d241178476 0x101e0f789a48477 0x102e13c887109f1 0x26e20b8c1710ba5) (w 0xefc25044139386 0x12d43da8823082b 0x2c220dc1df082f 0x13ec20ac1df082a))) (q (q (w 0x1086534814f096a 0x4bc09880c11419 0x1082214c0690847 0x108637a8a6904f2) (w 0x22b200bc0170135 0x163a215c4450806 0x1ff21c8c3910726 0x24c0b7800f030e)) (q (w 0x5be09880df051a 0xcd619883350f6d 0xe4e1e589c10799 0x17420b7c16f0511) (w 0x5f41fe815b125a 0x1b6c10e86c8885f 0x1b0c3ea867c8867 0x1cfc10e8780886b)))) (q (q (q (w 0x219a21cc6c30dda 0x12541ba443d89ea 0x14e43ad87a1098a 0xe6c05b84731212) (w 0x22401c813c889b 0xfac3d680610116 0x113e0da85f28073 0x2408583031331)) (q (w 0x11463d883748607 0x3ba22ec3eb141d 0x7bc2a440ef806e 0x26d404b85be88c7) (w 0x6a237c075036a 0x1a4c03a80970b36 0x249200dc7210df2 0x5dc02844758436))) (q (q (w 0x1461a0825701ea 0x3d41308193025d 0x1460da834100a2 0x80a0c9c5a30d55) (w 0xc42244c0b70436 0x3d413743118616 0xc1f880d6891f 0x1bac459828a892b)) (q (w 0x1d3c28c857908f2 0x6d437844798a76 0x28c00544978e7a 0x6ce11681b28147) (w 0x7a24cc3b90939 0x9fc11687c5039a 0x1dbc3bb449f8366 0x1c2c3218111053e))))) (q (q (q (q (w 0x8ca14fc67f07e2 0x188c0e2829f0272 0x19fc1ef80fb0426 0x1a405c89708467) (w 0x188c32181110656 0x198c0238137026a 0xfc433f870b0466 0x127c0d986db0e86)) (q (w 0x1c6c02582f6808f 0x9fc0d986cf09b2 0x6cc36784d90e36 0x76c20283148097) (w 0x8b40ad8a23076e 0x76c24f805c8223 0x4de11681b30422 0xce439e82830c49))) (q (q (w 0x183c18982828467 0x1fc11984d90dae 0x6cc24f804707e2 0x7140e381a90096) (w 0xd2c071806c808f 0x222c458811707e2 0x772025c1b300ba 0x16425c837f01c6)) (q (w 0x8b414980470096 0x6cc01d404b826e 0x442025c04b0342 0x7440e3813701c6) (w 0x251a02ec22d0096 0x6cc06b83e113f2 0x140409b805d03b2 0xfc4116804b02b6)))) (q (q (q (w 0xa3c4d780468097 0xc9c14e829903ee 0xa540c6822d0096 0x1e04096867a808f) (w 0xdda025c5810a7e 0x210202ec3970176 0x642016c02d0056 0x7c43524025804a)) (q (w 0x100a036c1e30422 0x78c10a8503084e 0x35c0f18a9281af 0x26544fe816281af) (w 0x262a071c1f71542 0x4b433741119496 0x13f2025c53f0096 0x1abc0904117860e))) (q (q (w 0x4dc1728058826f 0xb3202cc1210562 0xadc49180c313ba 0x1bb209bc16d0006) (w 0x80c24482171372 0x4c40d485390a2e 0xd9c1fa41638fd2 0x24220c8c91f1066)) (q (w 0x12e423f41a181e6 0x766090801f121e 0x1eb40eec44b1009 0x86c3ab42158242) (w 0x165416c80c30b7e 0x122c0d48215071e 0x1ccc35786c303b2 0x112c1f383d508d6))))))))) (q (q (q (q (q (q (q (q (w 0x48418087910f5a 0x766090801f0e9a 0xe5410e80f31149 0x1c5c361879101e7) (w 0xfc402787c5029e 0x3d453181f31246 0x34413c87b509f6 0x76439f801f0242)) (q (w 0xadc13e8844842b 0x168c1d183770c42 0xfdc2df85b50a7e 0x248c3618395018a) (w 0x1cfc1f8804f029e 0x1c5c3d683d503b2 0x7665318121042a 0x31e28180c70241))) (q (q (w 0x50a10ac3950e2d 0x9e4090801f03b2 0xaea119c121003e 0x664060859102a2) (w 0x95421a8423063e 0x147429f860108b2 0x18842df85b500d6 0x1a4c19185ad07f2)) (q (w 0x1ae03a86c30df2 0x19043d189c31221 0x5441a180b3016e 0x111c174821d108a) (w 0x1ac209848b0f22 0x7640b68733003e 0x1c5c39f80c70d86 0xb2418883e307aa)))) (q (q (q (w 0xb8c1f586610f5a 0xa0e33e81210466 0x1c5c330806b0915 0xf8c1f582c90896) (w 0x248c3a683d50f5a 0x484399801f0506 0x1ae06381d902da 0x21143eb8119147d)) (q (w 0x30c09b80750172 0xc0a7892313ba 0x31e0b6840507e2 0x76403581a90a06) (w 0x1d3c2da82d880d7 0x46638b8435072a 0x4de1ea821505b1 0x85617980570bb5))) (q (q (w 0x7a141c35907a6 0x772147c1210e9a 0xa3c1f387ad074a 0x2a8c1f941dd8242) (w 0xd0a147c7ad06e2 0x1b0c10b8151018a 0xab4225805909a2 0xc0c090828f0556)) (q (w 0x248c03a801f0a02 0x53c15b81d902da 0x1ac234884503ba 0xec41f383f2851f) (w 0x5e41ac86410b2a 0xadc147838f06d2 0x7c09081dd029e 0x1d423488450a02))))) (q (q (q (q (w 0x7640b6806b1246 0x14247812e82f3 0x4642df80490a7e 0xfd438b83d5026e) (w 0x11a439982ab055a 0x1d400f85010606 0x7640b6806b1246 0x4660a781790e7e)) (q (w 0x4643d681911219 0x1ac2808121003e 0x7763fa88328233 0xf92147c7ad123e) (w 0x76400f800502fe 0x1cfc23480490242 0x1ac28081790e2e 0x1e3c28985348527))) (q (q (w 0x1e0c2ad80c1017a 0x4342ed81770332 0x1c8437c8693007a 0x58a0ccc6c300ea) (w 0xafc3c280c3016e 0x8cc1ea81990016 0x1c5c14986c302a2 0x46414782ab0592)) (q (w 0x248c03a81790e7e 0x140423488450606 0x4840ec816d00d6 0x68c376406b803e) (w 0x58c0d481b50c82 0x89c21041198fd2 0x2dc062864102c7 0xaac0b141798556)))) (q (q (q (w 0xf5420e871682c7 0xdbc1fa806b0e72 0xd8a0ccc2ad0556 0x1cfc21c82211072) (w 0x10c406184370892 0x7c090840502c6 0xb040fd806b0e72 0x1d6c2bc8199108a)) (q (w 0x14e43a7814b02a2 0x5e439c81310232 0x1d4090801f00d6 0x58e232840a8233) (w 0x5e613a86a1052d 0x67415580610109 0x11940bc845d0333 0x188401a8163033a))) (q (q (w 0x48428182f300d2 0x5b4155800500d6 0x58e031801f0232 0x1dc01a81090331) (w 0x984310825904ae 0x86c51d834903a6 0x1ac39c879108ea 0x1d3c2bc801f000a)) (q (w 0x66606180b70262 0x11dc0d4838313fd 0x2604194845308f6 0x1e4c28181990e2e) (w 0x58c098853b0a32 0x48411380c3016e 0xaac03587390e66 0x103c00f811902da)))))) (q (q (q (q (q (w 0x1a8447684f882c7 0x58e0b184208333 0x10840b183331089 0x46608c816d080a) (w 0xca413780f5054d 0xf540b1c007000a 0xdbc38b80c50e72 0xaac1fa806b0232)) (q (w 0x466156811906de 0x21ec4228457114d 0xdc01782b30582 0x4bc320815900c6) (w 0x3d405980b902da 0x9bc194816308de 0x1ce439086f90d26 0x1e44003800500d6))) (q (q (w 0x1c5c1ca83d5011a 0x16d42e285bf0a7e 0x16439f814f026e 0x46436182ad0556) (w 0xab415583f50e66 0x1dc19b862080b3 0x564199802f108a 0x34c0358739080a)) (q (w 0x21140af8430805f 0x894017816d03ca 0x1cfc04687170f22 0x30c1c783a505ce) (w 0x34c11382af12d6 0x4643618059057e 0xaac0358739080a 0x14137402f8cfa)))) (q (q (q (w 0x15e434f4059800e 0x3d449188a50e9e 0x17dc3c8821d00b2 0x1ac25b84650e7e) (w 0x1b0c090802f0f5a 0x242a02cc01f029e 0x16409d8121005e 0x166090802f0f5a)) (q (w 0x7c090874d0871 0x50a08cc06b0e72 0x1d3c2bc811904ea 0xbc3d68075025e) (w 0x48400f892302da 0xebc00d411981ea 0xc1c2fb8791036a 0x254c1e783470562))) (q (q (w 0x15540b689230232 0x1eb40358739003e 0x46602c8121005e 0xc1c27b81ef0f69) (w 0x48401787ad079e 0x2f42214137803e 0x4b409781bf0376 0x17d42c0853f051a)) (q (w 0x13ec4ff84a50986 0x1d3439f821d13c2 0x1c8437c869304f2 0x1eb4006806b0e72) (w 0x4643618121005e 0x1e4400f892301ea 0x6741c14143826e 0x14fc21441638a06))))) (q (q (q (q (w 0x26e42f0858f130a 0x7cc43f839f073a 0x58c39f89ff116e 0x7bc38b84850652) (w 0x17dc411845b094a 0x19840a1828513c2 0xbd409b81091246 0x1c8437c8693003e)) (q (w 0xbc3d6806b0e72 0x77408c86c30242 0x48401787ad00b2 0x1640eb899a80b3) (w 0x4ec40a4119803e 0x48401787ad0232 0xd1c40b88e08233 0x1c03582b11066))) (q (q (w 0x464090802f0f5a 0x1640148716805f 0x142014c02f02da 0x6c33e405180ea) (w 0x1e440da87170652 0x1ac39c85550052 0xc0a00dc02f02da 0x6c005801f031a)) (q (w 0x4840f584068053 0x15cc1e18340805f 0x1ce40da802f0036 0x118a017c01f00d6) (w 0x15c1e789a509de 0x9d43ce82590052 0x1ac090802f0dda 0xa600f801b0ae6)))) (q (q (q (w 0x5b400d857312c1 0x1ed2017c01f0052 0xbc00583cd0156 0x7c00d85730242) (w 0xbbc00a839080b3 0x168c18d837306f2 0x26d419f85b50c02 0x21144cc82b70652)) (q (w 0x1c8437c869308da 0x15cc03587390e66 0x244014816d003e 0xf5400d802f0016) (w 0x1640a785030e2e 0x541a78998802b 0xbc005801f0ae6 0x101c12c40158036))) (q (q (w 0x3d40b0401b84ea 0x1ce438b83290036 0x1b0c062812100d6 0x53c491801f0366) (w 0x31a00dc01507e2 0x1ac39c816d036a 0x6c3c880150a02 0x1bc04e87fc8053)) (q (w 0x14fc2d187d512f2 0x1d942df85b50572 0x1be434983fb10d6 0x482017c0c50e42) (w 0x6fc0dd802f06d6 0x1e44014804f0d86 0x1ac39c83290036 0x1c5c1f8814f1246))))))) (q (q (q (q (q (q (w 0x1a6c39f402f802a 0xa34145821d04c2 0x1e4403581210b02 0xa402786c30036) (w 0xfea00dc02f002a 0xca400d85bf06d6 0x541f8814f0e2e 0x56090806b0e72)) (q (w 0xfdc31e838f0479 0x1eb42258713109e 0x1d3425c869b07aa 0x136c00f812104f2) (w 0x223200dc5bf002a 0x48427d871307aa 0x122a014c01509b6 0x64428080030392))) (q (q (w 0x10dc398861d0c7a 0xca419583d5044a 0xfdc26284c10646 0xdbc090839507f6) (w 0x136c39a85f50b7e 0xa438984a5002a 0x5426d87350b7e 0xc640548372805f)) (q (w 0x253c2e0806f00e6 0xe541fd83f7064a 0x15e43a78713110a 0x98413d828b0cba) (w 0x1a3c38e801f0242 0x1cd42df85ab0dee 0xbc00a84db0036 0x1d404b401b8036)))) (q (q (q (w 0x16634d8120809f 0x20d424884011245 0x1ae0618015029e 0x482037c2b705c1) (w 0x1d6c41a4073863a 0x4b40618539044a 0x7cc10680b30196 0x1a6c4d28735094a)) (q (w 0x56449180f50242 0x2c3d1899b029e 0x1cc12c810d0216 0x298c00a84db003e) (w 0x75c00f80730f46 0x2460468791003e 0x30c09381a10e69 0x205c09d88328153))) (q (q (w 0x13ec00f84fd0216 0x2a2055c12100e6 0x4841c783a9074e 0x3d414280910d7e) (w 0x2ac491801509b6 0x18f406680ee8153 0x129439a87ff03e6 0x4661a8816c818f)) (q (w 0x89c1e88a63042e 0xac421680910d7e 0x101400a84db068e 0x18f405980ee826f) (w 0x17d429f8909025a 0x2a409b80c703e6 0x1afc1f683470562 0x43400580f50122))))) (q (q (q (q (w 0x7e427e89230216 0x7c090807309f6 0x2ac00a84db0e26 0x89c01a80848153) (w 0x7d444b83470562 0x13f40548464810b 0x4f2054c12100e6 0xce04580890066)) (q (w 0x70c044c5d7119d 0xcc0ce85028117 0xca4045861d00ee 0x118439882570f46) (w 0x7bc38980a9061a 0x13f427d845b1402 0x3d414280730242 0x424085810d0016))) (q (q (w 0x7c491801509b6 0xf9c23884648067 0xbaa045c1210066 0xfdc210838f057e) (w 0x5b402785bf0036 0x1c740d484810392 0x5426d86f70d1e 0x1340a7404f806a)) (q (w 0xe3c1758387086e 0x1d3c41685b507ee 0x2114097816d0a72 0x18c03b80270046) (w 0x16b40278039036e 0x1afc01a808b0e62 0x2c07a82850122 0x7c491810b021a)))) (q (q (q (w 0xf8c3d683e707aa 0x5426d8713077e 0x1872011c0330242 0x248c07a80230426) (w 0x136c019871307aa 0xafc3f94023802a 0x2dc062863d0842 0x662026c6bf0166)) (q (w 0xe3c1c38157006e 0x1cd410e84c2806f 0x10dc19487310896 0x1afc01b801d05d6) (w 0x1cc01184f9094a 0x14e43ad82a70646 0x1d3c2da83f7071e 0x1eb41df804d025a))) (q (q (w 0x42c086800b07ce 0x7c49180f50122 0x484019871307aa 0x4fa00ec01509b6) (w 0x6c07581a90072 0x84013814f02ae 0xe3c00e802b057e 0x14fc19185b507ee)) (q (w 0x13409682a70e9e 0x1c4c01184f903f2 0xf541f387ad077e 0x434491800b0066) (w 0x48407a810b0212 0x1cc00a84db003e 0x9ba00dc2850122 0xe2c0038005057e)))))) (q (q (q (q (q (w 0x298c08c401d8f5a 0xe941d381270043 0xca4398842d003a 0xa1404886bf080a) (w 0x48438987ad07ce 0x1c137801509b6 0x2692011c0050036 0x6c12c81ef14c6)) (q (w 0xae090801f00e6 0x2dc31e83a70039 0x14fc015816d04aa 0x1afc01183f90b7e) (w 0x136c38983e707aa 0x1c1378923002a 0x484048801b000a 0x10142168020803b))) (q (q (w 0x5426d80910d7e 0x6a403080848043 0xca41a483d70c3a 0x30c10d80210e62) (w 0x74059837d019a 0x1cc13789991246 0x6c14280910d7e 0xfac38987ad07ce)) (q (w 0x1400a84db0242 0x11944b4401d800e 0x26f4005402184b2 0xc0c011c96104b2) (w 0x7c039801b003a 0x1cc00d82588057 0x1d44914033803e 0x96c0bb81d30aae)))) (q (q (q (w 0x33c216884502a2 0x1eb400583e7042a 0xcc09081ef134a 0x8c0b684050056) (w 0x7c039801b003a 0x5426d80910d7e 0x1cd41d283d08047 0x85406788c30046)) (q (w 0xcc0f781e9134a 0xf9c00e802b0016 0x5426d801f0242 0x6c429801b00e6) (w 0x6e039801f0242 0x248c30e832d0111 0x3d439881a9038a 0x9643d187c51372))) (q (q (w 0x208c22d81ef03e6 0x1ba403981210bee 0x7c00a84db0036 0x1ac16f8386803b) (w 0x122c4d5816b042e 0x11c43e28365038e 0x155427784651326 0xc8c00d86e900e6)) (q (w 0x14e43d0875b054e 0x1d3c2da83f7071e 0x1eb41df804d025a 0x42c086800b07ce) (w 0x7c49180f50122 0x48400e871307aa 0x187a011c01509b6 0x8c0bc81c7038a))))) (q (q (q (q (w 0x1ba403984850f46 0xefc02682a70036 0x43400583e70f5a 0x248c1ea80910216) (w 0x48400e8713003e 0x8e07a801509b6 0x26e40e5832b0c39 0x8c0f781e902f6)) (q (w 0x248c005804d054e 0x3d4085810d077e 0x6c3748091003e 0x1c4c3d683e707aa) (w 0x5426d8121003a 0xcac0c5877a8047 0xa0c0b6842d108a 0x6a40e588690c3a))) (q (q (w 0x1fdc0bb89b90042 0x1014011879d04b2 0x1ba404886bf00e6 0xf9c1ea801f0036) (w 0x7438983e30f5a 0x6e00a84db0242 0x1cc00f81830241 0xe5439a401d8036)) (q (w 0x96407a80590eca 0x119419483e701a2 0x1cc00f81210e62 0x136c35f80c50e26) (w 0xfc40a78923002a 0x113406140218036 0x1f141b280f5042e 0x1cc00f87a304b2)))) (q (q (q (w 0x6c49183f1029e 0x1554238816b0242 0x1f12011c01509b6 0x954100816d042e) (w 0xa42df853f0ad6 0x8c0e980d109de 0x74010847102d6 0x31403985550242)) (q (w 0x248c00a84db0d7e 0x7600d83f1029e 0x12f410e858d005d 0x53c35f80c500e6) (w 0x136c00e879107e2 0x8e00d8923002a 0x8c39a844b12e5 0x74c06887ad09de))) (q (q (w 0x484010801509b6 0x3cc3a687348043 0x8412c80f50776 0x53c039801f0242) (w 0x1e4435f871307e2 0x248c00a84db003a 0x7c09081830036 0x10200ac01b00e6)) (q (w 0x96408583bb14fe 0x1cc00d801503ae 0x140a00ac121003e 0x7cc0888a49078a) (w 0x543bf80530d4a 0x6c21782108037 0x6e00a877f0f46 0x6d439885ad090d)))))))) (q (q (q (q (q (q (w 0x200c1aa861d0352 0x15c24a83cf10ce 0x4340b6884302ee 0x2c071815b083e) (w 0x52c1a5840306a6 0x21245248a1b0422 0x7dc0f88aa10dd2 0x6c130827104f2)) (q (w 0x14c051401b802a 0x56c0bf819a803b 0x24b442f84030016 0x1d43c1401f802a) (w 0x52c29b86810043 0x7412881770166 0x7c0be816d002a 0x8441fe801b09ae))) (q (q (w 0x7c0f080151436 0x5450d83fd0422 0x5fa011c98f003f 0xa340d48111034a) (w 0x1d3c2bc81b30de2 0x624386864510ba 0x82410b801b09ae 0x940028023003e)) (q (w 0x3d406580d3002a 0x12044e884648037 0x105449787d909fe 0x23d4118817f0806) (w 0xb4002801f096a 0x94400d8015004a 0x6e00f87f70046 0x5400d81f10039)))) (q (q (q (w 0xf1406b401b803e 0x2c0af840310be 0x1b4420810d0216 0xc4a00dc0150036) (w 0x12f453483950906 0xd340d38402803b 0x1b2c080401f92ba 0x8e00781130d0e)) (q (w 0x37c06e8247007e 0x14bc14481310126 0xdd42d585810a7e 0x402012c0b910aa) (w 0xfc00781130d0e 0x24c06f80dd048e 0x14fc297812d0262 0x21c262879b0bea))) (q (q (w 0xa8425084a5095a 0x5405c8025067e 0x3e00d89c70076 0x8a012c3f10299) (w 0x37c06e803d048e 0x2cc105812d0262 0x14fc2978093004a 0x21c262879b0bea)) (q (w 0x2fc25084a5095a 0x9ac0078a69069a 0x4944e3803b002a 0x472011c2170036) (w 0x100c00582bd0f5a 0xfc446281730612 0xec00a895d069a 0x8c417c40258036))))) (q (q (q (q (w 0x8b4011838f004a 0x17a420140238036 0xec00a833d0f8e 0x3a014c0230036) (w 0x9fc0e6400f844a 0xbe4007402b802a 0x9ac043812514d2 0x6c01d80290056)) (q (w 0x5b43c08168805b 0x160414681a903a2 0xe3c25284c50bea 0xd3401284030942) (w 0x9ac112802d12ba 0x5401480870056 0x8c00d81250076 0x25741f888fa8053))) (q (q (w 0xa400a800f14d2 0xbe2007c01b024a 0x9600d838f004a 0x9ac016c0470119) (w 0x6c0438025001e 0xcf447b87c6801f 0x540118029001e 0xa007c01b0076)) (q (w 0x109c28140239446 0x100c0078023041e 0x1142007c00f045e 0x8e53485cb003a) (w 0x6c01d800f1535 0xcfc299400f802a 0x962fe864e8037 0x94a014c27b0bdd)))) (q (q (q (w 0xfc40d8402f87e2 0xde236830e8067 0x5c201cc0090149 0x12f4024403d8812) (w 0x11e16184028083 0xd344ae8049871a 0x4b421080b307e2 0x5ca026c015114a)) (q (w 0x1ddc389404f875a 0x187202cc38f00a7 0x6d40e1816d006e 0x1860d4824d011e) (w 0x1c9c251833f0701 0x31402c80610806 0x87439a804f0842 0x16d41458289042e))) (q (q (w 0x14e43a787a10af2 0x9b4539863d009a 0x1ba439b865d0d7e 0x42407a800f002a) (w 0xec086810b0016 0x1864fb837880b3 0x5420184a3067e 0x2c02685390f42)) (q (w 0x3d401d810d0216 0x135c035c6c7018a 0x220a039c00f00b2 0x18940d281c3004e) (w 0x6a40ae803708da 0x1f3c5404027881e 0x9c0b681b5092e 0x2c0d48073081e)))))) (w 0x1bc401d810d0216 0x17a013c05909ae 0x2fc47908aa 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(7,1499314),(10,242),(11,282270278373142361631975661578),(13,15237960912789815353375),(14,117660227412057),(15,8966117537149565067414),(16,211692274780987414),(17,7896044199604336066582),(18,12483526684),(19,623997042516454119471413862431),(20,139100771729565),(21,16980508865),(22,1581239),(23,133605428486346),(24,1085473625417654417),(25,120960708993171),(27,1040428282691068039),(28,122058341277843),(29,2064570),(30,33853797224871843596697634),(32,8486502173637977514081),(33,103375628089503363965288518),(34,36271648864101102482980898),(35,124808999788679),(36,8375821726793006760071),(37,130875075275160906681761814),(38,10552339325116261589018),(39,1121529912307687559),(40,6899883986427813683231),(41,1585335795425411101),(44,9298023802145006764063),(46,12618009843414642122777),(47,390686032775358301909492043630034647506970),(48,103372455771960033906671638),(53,623991299749876068511126315039),(54,1094477526070411414),(55,1540347077950373975),(60,1116994973847191595),(62,9150422813660022513722),(63,138553901662310),(64,1139547611231649985),(65,102258474082319),(67,16644522104),(71,16913399920),(73,86448526675474818955157523),(75,8782530966338704686193726175043598),(76,931039717331005828323848421448),(77,34456821090471478885957638),(88,133603280773274),(90,7969862722541807894664),(95,1139544310817661106),(104,16980345011),(115,9187577548526832779416),(116,12483739702),(118,12483428368),(120,6789122481387425939592),(128,163425615864559321056148537350),(129,1139532765609566362),(130,100059182391311),(138,9150404801458388541468),(139,1139531665762771132),(141,15436562534),(142,122060556353675),(143,1116992773347090489),(145,1135033562417520711),(146,12483493912),(147,1116998272919207993),(148,138550948528144),(163,194621209395299),(164,1819509227992186914),(169,10846928735012546469894),(170,10847144907794660253702),(171,117657945587801),(180,16107651184),(182,1425454),(183,29233222134314316329596799643072931737703702249482),(185,133605160050823),(189,139104597442753),(192,1071958977708155046),(194,117659959230487),(196,2064414),(201,15237447501882203758617),(202,508960090112966670),(203,124528694463666546408955960),(207,1540287703315832914),(213,16309305533),(214,999920077314154635),(219,1085494517279621265),(220,1523837),(222,1117012018358452376),(224,8966158070098450612428),(230,139104530333884),(234,1378164162030886930),(243,8965959888621007880326),(246,1522279351851835399),(254,37481017459623293352304658),(259,1134986279256317967),(265,436899743470403601),(276,8892402596457726746766),(282,62476231120297846563851675032787419202),(283,67102836166825372690341910),(285,1139547611231813820),(290,4169401058203879596054),(293,4549863866991713334727723922855662039916445762),(294,1121528813870317752),(295,2066283055127776673814),(298,157233317142550),(302,842270997188419627),(307,1080990361923018823),(309,12886425664),(318,1085494517279613073),(323,106115422896285),(337,1914086472320417806),(339,3579082725447916797974),(340,14794739153262386675778),(346,869298093920854161),(354,436899746356125713),(383,188030850195478),(384,139104932995265),(388,133605160050886),(389,14832836817),(392,1085498366912831664),(393,1117010367815032890),(395,66527567749207),(400,12322888959833321889823),(410,117269494288329120636485649),(412,1135024762164027481),(413,1288059733152096281),(414,1139547611231748280),(418,1522279351851835410),(429,113652751979878864227467320),(431,16617236399593237087901235419493253126),(445,31435871780660690543067206),(450,133606300901530),(456,123314123386405015691821122),(457,8191345276106266869906),(465,157232243326993),(466,136903762043084),(467,119311441690777),(473,15503909039),(474,4169256927621567135761),(483,999917328870719511),(484,999920077246775434),(493,1771099123350428106766),(500,26296313544650701335158813),(511,67102836166825372622725142),(518,206716307021912),(523,1139544309341053106),(525,139104529948859),(528,1753174),(533,1121529914053173435),(537,9150449853946866901047),(542,15906611389),(543,13282160193960348811304),(544,13282196222757367775272),(551,508942495980576799),(552,3579064714901121007638),(559,14832697501),(563,1135039613222322352),(569,3209985700644520189978),(572,710653753731745931708299280432),(580,11437274089914821238809),(585,1441187618846343197),(588,1099011914909606109),(629,130845172359183),(642,14351864145614343323654),(643,1860017436120989718),(647,282280554242609088729612304402),(648,14942159955973048975366),(649,15089733908562725388294),(650,1842027226129039394),(651,3449143),(652,3481969),(653,3514655),(656,106115422896282),(661,3449113),(662,3514649),(663,3547417),(671,3547423),(672,1769969632091111458),(673,1805998429110075426),(680,3350823),(693,3547447),(696,3350841),(697,12550627462),(704,3547457),(707,14942313105852063088706),(708,842270998531358858),(709,1139544862318362829),(715,360328654200455182),(718,3187027),(721,3383639),(724,3514711),(726,132505379938449),(727,8523395679382683197575),(729,333304857412976654),(734,16175128798),(739,869297544366366874),(740,3481959),(741,1523808),(746,1121502421899804825),(758,1896081971361808440),(767,3247018815222519644185),(768,3383631),(781,136905506619481),(790,1441220604597854264),(813,1035930179346415643),(833,1094496770006950035),(845,139104932987068),(848,16980476089),(849,819738705199775883),(853,12618009843415447429145),(930,1121528814205984976),(934,139104932823227),(935,3383583),(941,3449209),(946,3579064711049407315990),(947,4464634536726975152184),(948,1085494518353567920),(949,4464634536726706651192),(955,1585335794821431325),(961,1734183115005848895502),(963,11437526296992653131814),(965,1139547611231568050),(966,2398346971950243561486),(967,3514721),(969,3481935),(970,157786428899408),(972,3383607),(973,4464634531777360658488),(976,3449175),(977,103366643826862),(978,3247018808625449877526),(979,1292563883072307222),(981,1040432131183337622),(982,16980353224),(988,1139547611231617208),(995,1139547611231699122),(997,508960090112999438),(1000,1139547611231748312),(1002,1288077325875011598),(1004,1044962120432017583),(1005,1040432130981970062),(1011,7563885732483294199948),(1019,12550873242),(1022,247607956756593337525648572422),(1027,13872496542762075086873),(1029,1139532765609935048),(1030,2398346976349900914710),(1038,282280555201983913344918634514),(1039,1693488158186602552),(1040,1693481561116835896),(1045,133605092835482),(1047,999917328870465671),(1048,8191349782456284315798),(1049,122060556353740),(1055,12953452704),(1061,1094496769738989718),(1063,1585320401323089945),(1064,999917328870744214),(1066,3247018815222519644182),(1067,8892402614601480544361),(1069,122059885224090),(1072,193528878342224),(1073,136905573990589),(1074,1441220604597829661),(1077,3579064714900986707990),(1081,157786428866640),(1082,3579064711049407315982),(1084,1288061931101593622),(1086,2066283061724846440470),(1090,193522167455817),(1094,1585333595798208599),(1095,193528878342232),(1100,121510599155912),(1105,16309305559),(1106,1288077325875011610),(1110,136905506963643),(1116,436899746759131150),(1118,360326455177199633),(1121,999914579554689163),(1123,11437373169657520209951),(1125,98416425255046),(1126,12953297049),(1130,85222285721734),(1132,118207768879242),(1134,1094496768799236243),(1139,999917328870269063),(1143,8892402627796627103889),(1148,7261830577983853547571568783458310),(1149,16175096030),(1150,139101174431904),(1153,4464548965583463874585),(1154,1949911),(1156,1288059732078313497),(1161,130307027779789),(1165,1585333595798167632),(1166,136905506832571),(1168,139104932790456),(1170,2066283061724846432270),(1171,139104530170013),(1179,102266796220470),(1181,123615100291544634567647238),(1187,8781487944834846146698),(1189,1121502422637977753),(1190,106115221422237),(1191,123314123386407213708361757),(1193,1139532765609918618),(1195,1292601816894603293),(1198,133605831139506),(1201,1040432681274695830),(1211,1504258906229702670),(1212,12617969311018801094687),(1219,131406405189836),(1226,1099011915781652655),(1228,122059884806282),(1231,16175194339),(1241,1860013037537542158),(1245,1121528814205984944),(1250,139104597115065),(1251,1523742),(1260,136353804386393),(1264,15503966383),(1265,122056126210131),(1268,193521630584920),(1296,8560311685525890449543),(1297,1040432681274720431),(1300,133605092581515),(1306,133605092442262),(1307,133606300901577),(1308,11437373169657520111647),(1309,1441187618913443865),(1318,122408351372412926619615298),(1321,1094496770007195795),(1325,1121530463808970936),(1328,1071953480082833423),(1330,136905506881729),(1332,14362820694),(1334,1099011914708263090),(1341,9335174031209743712409),(1348,1801508028521791572),(1357,139104530219191),(1368,1441218405574606903),(1372,1288077325875011601),(1373,16912924726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa9416782d70085 0xe4438d40438882 0x8140ea809f12f2 0x11e402f82fd02aa) (w 0x934047804308fa 0x90400a848d081e 0x42c005800d01ea 0x1e8428b86fd021a)) (q (w 0x12f429d85190a72 0x157c28a8217018a 0x17342a685430b3e 0x199414582690a82) (w 0x1a5c392803b0212 0x1d3c2bc828d0432 0x1aa021c4d70de2 0xb2c4a7405f801e))) (q (q (w 0x1e9438d83f70eca 0x145402f8043071e 0xa2c14682690432 0x13c21080c5004e) (w 0x42433286fd0de2 0x16d42bc87250d2e 0x135c363804d0e9e 0x42c005800f00b2)) (q (w 0x5407a803b021a 0xe3c04a80dc8087 0x10842af817303aa 0x61c0b280270a86) (w 0x122405b8201051a 0x10c322821b1476 0x1bc41208015091a 0x145c29587250d2e)))) (q (q (q (w 0x1343a785790a72 0x3c02c84d70d8e 0xec086810b0016 0xe3c40f402781ea) (w 0x10e1a681730942 0x104401e81b502a9 0x27c4bc83790732 0x178c2a681d506b6)) (q (w 0x5942a185410abe 0x10840628a3908e6 0xa3414481870086 0x15e40138743043a) (w 0x1d3c3ad85170f42 0x1a5c392804d0a72 0x16426b86f10d8e 0x90400a848d001e))) (q (q (w 0x42c005800d01ea 0xce2013c03b021a 0x13e3a1803d86de 0x10440aa8245087d) (w 0x167c1a2809f040a 0x161c15485510b9e 0xfdc1ee8357129e 0x5d438d8059859e)) (q (w 0x128425284c1098a 0x13c1ba87a5067e 0x3400a848d0e86 0x1d3c2da85170eb6) (w 0x13429c87a105fe 0x3d4086810b0016 0x424332836f018a 0xea027c7250076))))) (q (q (q (q (w 0x299202fc015123a 0x17c19f8979071e 0x2c02685390f42 0xec07a810d0216) (w 0x9c027806b802a 0x9e0358026809f 0x9c02983170e69 0x16d402784d70cba)) (q (w 0x42407a804d0e9e 0xec086810b0016 0x98419c879a804f 0x87412c84a50e86) (w 0x5425085210de2 0x1d0c0078abb0076 0xdbc19c8978809f 0x28e400b88c680d7))) (q (q (w 0x5f43584017807e 0xec00680710016 0x144c2f2824a80e7 0x3dc1ec80730a22) (w 0x1bc42e3825f0cca 0xfec17d8017043a 0xfc01e871b07ee 0x16d42f588a50faa)) (q (w 0x16ac2d1853f0ad6 0x13c19f835300d6 0x90400a848d0e86 0x2aec013836f0076) (w 0x1c9434b86fd001e 0x1ac42588994807b 0x26c102818f09d6 0x123429086f10516)))) (q (q (q (w 0xfc37e80c50482 0x96413088a50faa 0x5426b803d0ad6 0xec0078abb004e) (w 0x16ac30d8978809f 0x135c01e8217009e 0x3c55d8015067e 0xa2413886f0809f)) (q (w 0x96413084d7009e 0xec0078abb004e 0x40401f87d4809f 0x162401b800a80d7) (w 0x14437840378076 0x10f44dd808f04e2 0x5f402b816d079e 0x97c12c803d006e))) (q (q (w 0xec0078abb004e 0x244f081e680e7 0x9c00a8073000e 0x1e01d800f1576) (w 0x296c37883b5011d 0x18940f884b104e2 0xf40628015000e 0x2aec013825904c2)) (q (w 0x73a003c03b001e 0x12c41388a5b13c2 0x1c01d801503e2 0x2aec0138259007a) (w 0x82003c03b001e 0x5dc062816d02a2 0x1c397803b04be 0x860078abb004e)))))) (q (q (q (q (q (w 0x13e2c0853f009d 0x3402785ab00c1 0xd4c010817d0016 0x1c20184a3067e) (w 0x97c00a8737018a 0xec0078abb004e 0xe3c2588862800f 0xcfc02785ab12f2)) (q (w 0x1cdc00a800d00be 0x2aec0138259007a 0x1aaa010c03b001e 0x95432285390f42) (w 0x2c0be816d0006 0xec00a833f06a6 0x8448e871b018a 0x9c01d825f000e))) (q (q (w 0x5401e800f1576 0x1e3412e83da800f 0x314013803b00ea 0x119a010c00f1576) (w 0x8742348735088a 0x15e40a882890e4e 0x95403a874f0f06 0x96412f826102ee)) (q (w 0x2aec06280270076 0x6a400384d7001e 0x1ba401081b5011e 0x14a010c00709ae) (w 0x8201ec74f0b6a 0x2aec013803b0a42 0x10ac2334021801e 0xa24235821d0e6a)))) (q (q (q (w 0x6a40e18579011e 0x54098878d0e9e 0x1d3c452404f8076 0x219440685790136) (w 0x9dc39a865d043a 0x90400a848d115a 0x98426b86f7018a 0x314034804e80a7)) (q (w 0x2aec013825904c2 0x840b6803b001e 0x13e00384d70dd2 0x8142a7821902a9) (w 0x3dc04d8511101a 0x1d3c3cc88a5007e 0x6a43c6828b0af2 0xd4c0058037001a))) (q (q (w 0x7dc13b84a10cba 0x1a3c0628241091a 0x5f412c82610dee 0x3c55d802704be) (w 0x1ba4010816d0076 0x1c26b804f0c3a 0x255a01bc015081e 0x3e439a88a5043a)) (q (w 0x9dc02988ad0cba 0x128c1a9800b001a 0x5437480370806 0x5f412c800709ae) (w 0x3c55d802704be 0x9c4010816d0076 0x2aec01d802704b2 0xecc2014007801e))))) (q (q (q (q (w 0x1622010c01512ba 0x54415825f00ae 0xf2013c0210076 0x2c0b9804d071e) (w 0x434084810b0cba 0x2aec01d802701ea 0x5400780070842 0x91404740378e6e)) (q (w 0xe3405985bd0e36 0x2c0b982c3071e 0x9c0b6810d0216 0x100c01b84d70042) (w 0x10841f8834d12ba 0x62401d8015000e 0xd8404a81fc800f 0x88440380dd0402))) (q (q (w 0x15ac297839b0176 0x862d185eb0b56 0x9e27d888f0b95 0xb4c0a486cb0b0d) (w 0x59412182fb06ba 0x103426284c70282 0x17ac101820107ee 0x16ac2d1856b0b6a)) (q (w 0xe541b7802306ea 0x137c3684023830e 0x8c14640378e3a 0xdd42d585810512) (w 0x1b2a011c395043a 0x5201ec6f709be 0x2072027c0070102 0x80402e82d1012a)))) (q (q (q (w 0x15ac2d180df01ba 0xd5c2fa85eb0a5e 0x1dac3b384c505f6 0x21c2508221094a) (w 0xf401b8015091a 0xe5c00780e90176 0x29ec0274053867e 0x1760038015047e)) (q (w 0x84124856b118d 0x14c4bc85ff0b56 0x1c2718015091a 0x12f44e3800f01d2) (w 0x8411c81248043 0x8ea02fc2170b96 0x18600a830104fe 0x184043839500bd))) (q (q (w 0x8da02fc5cb000e 0x128427d83bf077a 0x1861ca8007002a 0x12b4027805d01cd) (w 0x8202ec007002a 0x17c47e40218442 0x71c0bd405f800e 0x9d414d87a3096a)) (q (w 0x17e003801500be 0x1a039c3950ecd 0x18203bc015082e 0x21c03984a514da) (w 0x3a44e380c5002a 0x1dc2e583d5001e 0x18602f8291042e 0xefc1de83b907fd))))))) (q (q (q (q (q (q (w 0x12b411f84a1024a 0x271c062801500c2 0x1c2e5800f01d2 0x19c0aa406180ee) (w 0x81426080ed0822 0x26c25281390a9e 0x87c25081250a22 0x1a1c19f80530032)) (q (w 0xddc07c80f7002e 0x22943ea887912f2 0x14fc2b585a30eb6 0xfdc2df85b50b6e) (w 0x18402e8087072a 0xf541f585cb004a 0xdbc0038015091a 0x271c062803d00be))) (q (q (w 0x5e007807701d2 0x13140ba81ed00b1 0xfec1ec83350b3a 0x13044bc837707ee) (w 0x1d6c28b87a10b6a 0x9455c85390e9e 0x123409c813501da 0x31401e8037002a)) (q (w 0x840744053872a 0x13c0438395001e 0xcd2010c077002e 0xfec03283d90a0a) (w 0x14fc2da87d507ee 0x3dc2d585a30d0e 0x21541ba80fb01f2 0x12940294059818a)))) (q (q (q (w 0x9402c833f0942 0x49409c813501da 0x17c00a83950042 0xf401b800f01d2) (w 0x5c0278087138e 0x5e03b85cb00ee 0x31419f80230b95 0x9ac00780e9138e)) (q (w 0xdbc00e4021802e 0x640a087fc803b 0x61c0b2809d007e 0x1f54101897906ee) (w 0x15ac2d1828d114a 0x17d42f585810a7e 0x129400e879b098a 0x5410e80210942))) (q (q (w 0x5c135803d006e 0x3c07489c7018a 0x172c4f481688033 0x984144821714b6) (w 0x168c2c085b5004e 0x12b406283750b56 0x11244e2401d802a 0x741c787b90fa2)) (q (w 0x12b42508403067e 0x9ac00c80870f8e 0x3c00a80e9138e 0x96200bc017000e) (w 0x9e400384fb077e 0x5425a8017000e 0x12d42504017800e 0x5e00a8017000e))))) (q (q (q (q (w 0x66252834d0941 0x10842f5801d898a 0x2572010c015002e 0x55420780238806) (w 0x143c2a681ff031e 0x5c210848d0a82 0x8c00a4027802a 0x692011c0170842)) (q (w 0x8c23683f1003e 0x18c01381af02da 0x4bc05980bd0182 0x843a78799025a) (w 0xa2414682690352 0x8600a80170842 0x842bd875b0039 0x7600a80170842))) (q (q (w 0x4b405985731469 0x17d429f8021809a 0x108400e86d1081a 0x1e6a00ec015002e) (w 0x5c21082650032 0xb0c0054019802a 0xe34086810b0047 0x14fc09680b3146a)) (q (w 0x100c25284c50bea 0xfc41a6895d0942 0x108400c801d0d66 0x7600a800f002e) (w 0x254c40582f111a9 0xe2420182bd0382 0xd344ae81730612 0x108400380bf07e2)))) (q (q (q (w 0x2982013c015002e 0xe3c013404f8352 0x134005401d803a 0x28d428d810d0216) (w 0x137c05985690d0e 0x1a14347824f0f0e 0x108400e81450282 0x7600a800f002e)) (q (w 0x6b401985af0015 0x100c1d583a70f5a 0xfc41a6895d004e 0x1c093821d01d2) (w 0x5400780170842 0x8a029c285097a 0xfc451a838d021a 0x23ec0254023869a))) (q (q (w 0x1504000854d02aa 0x80c10081650a1e 0x199c2b583f1050a 0x42c01140018cea) (w 0x19ac00080b3146a 0x271c207895d091a 0x17d41348581051a 0x129400c84c50f36)) (q (w 0x9c2508403071e 0x5c210834d12ba 0x14c00e8015001e 0x6608e800a8003) (w 0x9402683eb0d06 0xfc400380e9138e 0x3c00b8421069a 0x84326401d802a)))))) (q (q (q (q (q (w 0x14fc00e80290c8e 0xe3c25284c50bea 0x1c1a680270942 0x5400780170842) (w 0x10a000c00100a6 0xe343ad88d9024e 0x2c02682c30a72 0x964337810d0216)) (q (w 0x2574201834d07e2 0x1ad400a80170842 0x400784bd00ee 0x14e409385ec803b) (w 0x2c1c6804d019a 0x47401984250cde 0x1c00e84f3120a 0xe3c4ae840307e2))) (q (q (w 0xd3425084a5004e 0x1ad400a80170842 0x400784bd00ee 0xf34050810e803b) (w 0xfc414084f3023a 0xbc08b89868043 0x8843b34023869a 0xf9c1d385cb024a)) (q (w 0xe34010802307aa 0x3a41358503084a 0x100c1c784a5003a 0xd344ae80270942) (w 0x1084003800107e2 0x600a800f002e 0x5b433f80510e75 0x1dc37789e10b7a)))) (q (q (q (w 0x25743c58403010e 0x108400383f1069a 0x400ec015002e 0x1b8c08982888003) (w 0x1604297807701ba 0x17d42e586570c72 0x40c00e84c50ece 0xf5451a80b3071e)) (q (w 0x216c1d38007079a 0x9c00080f507e2 0x10841a684a1094a 0x492010c015002e) (w 0x49c29080e90442 0x216c3c583a70042 0xfc41a68027003a 0x5c210800101ea))) (q (q (w 0x600a800f000e 0x1aca003c2070d01 0x1bc24e400f8866 0xc443b4899f0da6) (w 0x168c14684930352 0x942df85b50b02 0x49453483eb109e 0xec41d4826b0b96)) (q (w 0xc043e88217071e 0xf5400a833d095a 0x24dc36340178896 0x5e00b803a803b) (w 0x8603f812306f5 0x1a6c00b87ad0075 0x5c27a86a0802f 0xcf417287b8802f))))) (q (q (q (q (w 0xec00a87ad002e 0x8e19486d6802f 0x9601d80d10001 0x5cc5344017802e) (w 0x2013c38f072a 0x77c000402983a6 0xa8c29d4033802a 0x10e1d1832b00d2)) (q (w 0xf22025c2d506bd 0xd34473404d8b16 0x8bc078405187e2 0x242411087a680a7) (w 0xe541bb4059816e 0xf5445c405d856e 0x17e1e983cd05da 0xbb42da88610795))) (q (q (w 0x3d409785970e9e 0x76c511405f80be 0x540ed800080c3 0x19e035812c80cb) (w 0x1912035c41b0029 0x5a037c63d09ae 0x7142ea40778066 0xcac3ca83a280ff)) (q (w 0x2161a680148103 0x52044c4b50029 0xd2c00a408b8942 0x23e24d8014811b) (w 0x52048c1e30029 0xc2400a40959056 0x27e46e8014813b 0x52051c6830029)))) (q (q (q (w 0x5cc00a40a59146 0x2ae51480148153 0x5205cc3850029 0x28dc00a40bd946a) (w 0x30654d8014817f 0x52061ca530029 0x73400a40c78356 0xbe0178014819f)) (q (w 0x52058c0b10029 0x1b400a40d78932 0x7e00f801480db 0x52071c48d0029) (w 0x9c00a40eb924e 0x3be4258014804f 0x52028c0510029 0x2144cc401580c2))) (q (q (w 0x3c615581bc80c3 0x3ce35a812702dd 0x3de35a81270c59 0x12207cc2730161) (w 0x126052808507e2 0x3c43a289e90d81 0xc8c20188331226 0x1d3c35d85b50eca)) (q (w 0x2cc066866b025a 0x294054838f0092 0xfc404283cd01ea 0x4144a386988093) (w 0x7c2d9842500c6 0x3bc15982dd058e 0x284053866b071a 0x154024800b0186)))))))) (q (q (q (q (q (q (q (w 0xbc1e682ed01ea 0x7e052808507e2 0x19ac1538047078d 0x7404f810d0016) (w 0x1eb444c809501ea 0xf54052808507e2 0xbe00f86bb0652 0x20bc51082450d31)) (q (w 0x11e086800b0cd6 0xe402386a300c1 0x2fc1c786bb014a 0xaac41880b30756) (w 0x2141f8801f005e 0x193443c866a8073 0x16fc29f801d07d6 0x2cc1c786bb13d2))) (q (q (w 0x7c01782ab1062 0xe4359808507e2 0xf9c00e402f8d82 0x19ac09680b31062) (w 0x14fc04283f101ea 0xe3c35d83f70b7e 0x1b1a01cc01f07aa 0x18341f588ef01ee)) (q (w 0xf5443c82c50c9a 0xbb41d283a70cd6 0x2f404a885b0166 0xfc435980390172) (w 0x14fc2c0830b010a 0xe3c35d83f70b7e 0xbc4cf801f07aa 0x23bc0794039814a)))) (q (q (q (w 0xb14098803f0c1a 0xe9c059862f025a 0xc1405c80bd074a 0x1a1435e82ed0782) (w 0x14fc2c0830b0d6e 0x1aec1fb85bf0a5e 0x19ac00f83d5071e 0x11e01780a5133e)) (q (w 0x183408282290d31 0x84c0978051105e 0x27c46180f50016 0xe43358047012a) (w 0x2141f8802f133e 0xfdc2df853f014a 0x7c1ea838f0d76 0xaf43d68aba805f))) (q (q (w 0xbc04e80a50806 0x173c04c401f803e 0xe619c8742805f 0xe9c02d81350fcd) (w 0x35406c80e1020e 0x2532023c02d000a 0x1406a80e5026a 0x35409a80b5005a)) (q (w 0x2bc023802d000a 0x11e016800501aa 0x172a024c0330075 0x12c06f40518066) (w 0xf2025c2fb01ba 0x100c052403d8066 0xa34027813080b7 0x802027c5810a7e))))) (q (q (q (q (w 0xea030c5170052 0x2c08680551016 0x21441c680a70586 0xfc40008085017a) (w 0x196c1ca88748017 0x3a202ac9770e5a 0x85c410409580ca 0xacc07480150fb2)) (q (w 0x14fc3ea8055063e 0x1d6c2da86010b7e 0x561ca83fb0b6e 0x271c00a806901d9) (w 0x29a404385cb0006 0xcac076401587e2 0x5600b85cb002a 0x5a202ac13900fd))) (q (q (w 0x144203fc0010122 0xf41544099807a 0x28601e893a813f 0x2932053c03d0469) (w 0xf408040a9807a 0x26e01e809a815f 0xe4204bc03d012d 0xf403340b5807a)) (q (w 0xf601e804a80cf 0x22c2b581d30401 0x3ba025c4a50b7e 0x2402340b987e2) (w 0x1eac0f489628013 0x2fe03085b6808f 0x16d41fd80170071 0x31402140398c02)))) (q (q (q (w 0xe2061c70d0d02 0x25dc05980f500da 0x1a040038043117a 0x1c3415b832b00f6) (w 0xfda003c0c30d8e 0x168c3c7837513c6 0x19a01cc5790afe 0x37c04983770026)) (q (w 0x15a4296851b0b52 0x17a009c0b7118e 0xe5443940678652 0x27a416b804480db) (w 0x1162bc85b5051a 0x3e203dc3eb01d5 0x1eb41c940c38212 0x27405c82bd0192))) (q (q (w 0xeac04ec3f1010a 0x232c01280090f5a 0x4005803b019a 0x8aa004c03300b6) (w 0x314239820502ce 0x2e645285390a2e 0xcc439880310c39 0x30c01d4031865e)) (q (w 0x30e27183df0cba 0x1cdc03583d50049 0x15c405a40258186 0x3d415380b90062) (w 0x40e9808f079a 0x36c142871d0006 0x19e401686bf018a 0x1cd411f84cf004a)))))) (q (q (q (q (q (w 0xe3c0048705072a 0x154040861c8063 0xe5439a803100ab 0x1afc0048705018a) (w 0xc60128679005a 0x30e09c81c5107d 0xc040c0810c3a 0xdd407a833f079a)) (q (w 0x16d429f85a3114a 0x31401883f70b7e 0xb435f80090e0a 0x202018c0250cf2) (w 0x1afc0048705018a 0x2060128679005a 0x14fc040825502d9 0x1c1406283f70b7e))) (q (q (w 0x19e401686bf0012 0x3d405c4081804a 0x74c047857110b6 0xfbc17a8001016a) (w 0x1c74001803b1296 0x36c01686bf050a 0x133c1b689210cf2 0x1c141ca8735047e)) (q (w 0xc4040838f0012 0x2041ca873500aa 0x2438280c5004a 0x2601686bf0cf2) (w 0x961fb804b00e5 0x17ac44684e5100d 0x8042b487990f1e 0x1c1403580bb0e6e)))) (q (q (q (w 0x1afc004863d0442 0xc600081d3005a 0x8042b485a900b9 0x88405287050176) (w 0x2431e80770e6a 0x40e9802d0d7e 0x12e4f087270806 0xfc400481570061)) (q (w 0x1dc39a40318096 0xad430e40318062 0xfa432e80690502 0x401d81d3124a) (w 0x1b5403b87350442 0xfc438286790062 0x18f401686bf0096 0xa443e40318012))) (q (q (w 0xf2014c0b70442 0x80c1fd83f70022 0x14ac28b85b501be 0xe8411085390e9e) (w 0x1a3c01480ff0676 0x1cd4018816d0e3a 0x1afc33c80b700ee 0x46004863d005a)) (q (w 0x14b428d8093015d 0x24942b4803f00e2 0xa1c0e980590402 0x19e405b80110daa) (w 0x884018816d0d1e 0x1cd41d0802d0d7e 0x1974004863d00ee 0x1afc05b86788023))))) (q (q (q (q (w 0xa6004863d005a 0xb6c17d809f1511 0x1ddc40384c7015a 0x37406f83fb07ee) (w 0x1e64296878f0bd6 0x38c0e982010ad2 0xc61d082210002 0x1dc39a80110052)) (q (w 0xb435f80090c7a 0x1dc4ec40098e3a 0x98c145401187e2 0x16d419f81928053) (w 0x65a01ec3f7004a 0x41ea81d30a0e 0x61408f803d0092 0x1942108095010e))) (q (q (w 0x4a01ec01107e2 0x240e984df0d0e 0x271c00080370062 0x21c01e822104d6) (w 0x6142108011012a 0x144019806507e2 0x3d413080b08023 0x49c0c28473101a)) (q (w 0x40e980910c5e 0xfc431b8629024a 0x492009c0110c66 0x44009806f00d6) (w 0x39a009c0170023 0x1d3425c83bb0fee 0x124009801107e2 0x13c0a582028023)))) (q (q (q (w 0xc603580488027 0x5201bc08d0115 0x2334008403d8186 0x9400d85b48093) (w 0x14042b580128037 0x22406b84fa8027 0x34401b4025818e 0x122c3d680890b5a)) (q (w 0xea01bc50108ce 0x60401b841f004a 0xc280827d0392 0x200ac011002a) (w 0x33c01d402583d6 0xea00ac015004a 0x3b200ac01500f6 0xea012c11b0086))) (q (q (w 0xde00a84030182 0x31400985ab00b9 0x21c08d80e9043a 0x29a4008800304d6) (w 0x271c01b801507e2 0xe8a009c0170b96 0x4a00ac32b00da 0xf400140138066)) (q (w 0x4a001c0130022 0x4c01880030092 0xca4022847c8007 0x2a401740118bb2) (w 0x17d4442888d09ca 0x2fc48d40138b7e 0x2ac412388a4805f 0xc6030857b0a72))))))) (q (q (q (q (q (w 0x462bc80290021 0xa655880610af5 0x1b3a018c21d0061 0x251a01bc6db111a) (w 0x4201ec7db00ae 0x1e403a81b51366 0x1a5436d87190e76 0xc2de401182da)) (q (w 0x10c4f080108087 0x251a008c003081e 0x11b40ad87db0156 0x17c031808302da) (w 0xf4a022c003010a 0xcfc236815b007a 0x11440b6806301ea 0xca412281310eca))) (q (q (w 0x6d404b403d8006 0x2cc023816d00ea 0x246c2df853f007a 0xca40228a690626) (w 0x1a1c36780430dae 0x278201ec0110da2 0x28c00c40458006 0x66001808507d6)) (q (w 0x1140b6844f00fd 0xc201ec043007a 0x2f45344031818a 0x1f400c809c808f) (w 0x182024c38f004e 0x27a400585b70166 0x12600786b30092 0x12453480c5005d)))) (q (q (q (w 0x1acc00786d70652 0xbe021803d0022 0x2cc43e82470051 0x874000800b03a6) (w 0xc4074401f803e 0x44017801f14d2 0x462e5803b007a 0x3141ca801b1119)) (q (w 0x46008826a8037 0x7e00180d30081 0x1b74014c4030181 0x4ac435402f8022) (w 0xc61ca8329032a 0xf5427d808f0799 0x2ac4000801b04c2 0xc06283950072))) (q (q (w 0x1acc53486db0d9e 0x1b7402d802f001e 0x2f2007c0f50022 0x23c026401b803e) (w 0x1974000899907d6 0x137c07a8041000a 0x21c2e5800301f6 0x32c0998052800b)) (q (w 0x117c48180350c8a 0xc8447c401f87aa 0x169c21d87930b92 0xcfc176819f0042) (w 0x51c00f83cd079e 0x48c09485c30a9e 0x29a400380a10132 0x10400d800d004e))))) (q (q (q (q (w 0x3f407f84df01ea 0x1a5c39781fb048e 0x1c6c00180fb0cca 0xc2002c0050e86) (w 0x1e32d865f056e 0x1f2c194812b08a1 0x10641118152803f 0x1e4c2e482890642)) (q (w 0x16ac2d381470b02 0x2640cf85c30a9e 0x1a4439482670142 0xbb407e80ff003e) (w 0xfac08183cf067e 0x9c0068a69000e 0x3ec07a80410036 0x21c2e5800303f6))) (q (q (w 0x1401d824709be 0x1600780e30022 0x203405980c5008d 0x3608a864d000f) (w 0x1d0c00e821d000d 0x91c002800d00f6 0x3d400780fb0492 0x1e0018066800b)) (q (w 0x3601d80110051 0x74c10e847314d1 0x21c00080e9014a 0x44002800d0806) (w 0x29a2002c26b0372 0x3605980c50016 0x2626f80090b95 0xe4c0e581b70f59)))) (q (q (q (w 0xcac01d80ed0032 0x17c06680c90dae 0xc042800b000e 0x11a442b80a68007) (w 0xc8c01183570026 0xdd44f482fb0c1e 0xc4c01b80151236 0x884318800314d2)) (q (w 0x1b6c3678061110a 0x1e842da80090da2 0x14e43a7853f0eb6 0x1140b6825500ea) (w 0x5c00680e3081e 0x812001c02d01d2 0xfc0a880710136 0x2e015803a800f))) (q (q (w 0x15ac09680070261 0x11ac0d240078a7e 0x8140b680630296 0x14fc2b580070262) (w 0x9402e81cb0b56 0x5c36d86cf0da6 0x31400081d30016 0x100c07180a514d2)) (q (w 0xb400486b30006 0x144e34001938e 0x1980170002 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h31 h39 h55 h59 h61 h79 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404594 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1364 u31 31) u59 59),Z2513,Z3881⟩,⟨Z391,Z1542,Z2898,(R Z3980 u79 79)⟩,⟨(R Z643 u45 45),(R u34 Z1923 34),(R u127 Z3260 127),Z4116⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),Z2205,Z3619,(R (R (R Z1074 u81 81) u86 86) u117 117)⟩⟩,⟨⟨(R u65 Z118 65),Z1404,Z2626,Z3915⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨Z718,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3359,Z4147⟩,⟨(R Z1177 u95 95),Z2242,Z3706,(R Z1177 u95 95)⟩⟩,⟨⟨(R u1 Z206 1),Z1447,Z2671,Z3937⟩,⟨Z529,Z1782,(R (R Z3092 u59 59) u64 64),Z4046⟩,⟨(R u18 (R u1 Z833 1) 18),Z2067,Z3488,Z4166⟩,⟨Z1201,(R u109 Z2311 109),Z3765,Z1201⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1500,Z2793,Z3958⟩,⟨Z595,(R u98 Z1836 98),(R u61 (R Z3149 u45 45) 61),Z4068⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2137 34),Z3560,(R (R Z964 u81 81) u84 84)⟩,⟨Z1273,(R Z2354 u45 45),Z3832,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1375,(R u34 (R u18 Z2557 18) 34),Z3898⟩,⟨Z402,(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2909 u128 128),Z3987⟩,⟨(R u109 Z654 109),(R u98 Z1938 98),Z3319,Z4121⟩,⟨(R u18 Z1089 18),(R Z2219 u123 123),Z3635,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1418 u26 26),Z2636,(R Z3919 u79 79)⟩,⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),(R Z2989 u26 26),(R Z4029 u117 117)⟩,⟨Z723,(R u39 Z2019 39),Z3399,Z4154⟩,⟨Z1182,Z2257,Z3722,Z1182⟩⟩,⟨⟨(R u1 Z213 1),(R u61 Z1466 61),Z2681,Z3941⟩,⟨Z542,Z1799,Z3111,Z4050⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2093,Z3496,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1218,(R u109 Z2320 109),Z3789,Z1218⟩⟩,⟨⟨(R u39 Z309 39),Z1514,(R u127 Z2837 127),(R Z3963 u79 79)⟩,⟨Z612,(R u98 Z1841 98),(R u61 Z3187 61),(R Z4074 u117 117)⟩,⟨(R u18 Z973 18),(R u98 Z2154 98),Z3578,(R u18 Z973 18)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u109 Z2364 109),Z3854,(R u90 (R u82 Z1316 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1390 u95 95) u123 123),Z2604,Z3903⟩,⟨Z406,Z1644,(R u61 Z2918 61),Z4009⟩,⟨Z671,(R u98 Z1948 98),Z3325,(R Z4135 u112 112)⟩,⟨(R Z1150 u31 31),Z2224,Z3651,(R Z1150 u31 31)⟩⟩,⟨⟨(R Z165 u2 2),(R u90 Z1424 90),(R Z2644 u123 123),Z3924⟩,⟨Z498,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u90 Z2995 90),Z4033⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2026,Z3445,(R Z4158 u117 117)⟩,⟨Z1189,Z2269,Z3747,Z1189⟩⟩,⟨⟨(R u65 Z232 65),Z1481,(R u61 Z2705 61),Z3946⟩,⟨Z554,(R u34 Z1803 34),(R (R Z3122 u123 123) u128 128),Z4057⟩,⟨Z935,Z2106,Z3506,Z935⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R u109 Z2327 109) u125 125),Z3800,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨Z317,(R u90 Z1527 90),Z2859,(R Z3970 u79 79)⟩,⟨Z616,(R u109 Z1887 109),Z3221,Z4078⟩,⟨(R u18 Z983 18),Z2179,Z3587,(R u18 Z983 18)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u127 (R u109 Z2420 109) 127),Z3862,(R u90 (R u82 Z1325 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1399,(R (R Z2620 u55 55) u59 59),Z3910⟩,⟨(R u1 Z421 1),(R (R Z1655 u95 95) u128 128),Z2947,Z4017⟩,⟨(R Z695 u16 16),(R u39 Z1965 39),Z3335,(R Z4139 u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2231,Z3686,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z185,(R u90 Z1432 90),Z2652,(R Z3931 u112 112)⟩,⟨Z519,(R u39 Z1764 39),(R u90 Z3004 90),Z4039⟩,⟨Z820,Z2053,Z3463,Z4162⟩,⟨Z1196,(R u109 Z2303 109),Z3761,Z1196⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1496 u95 95) u125 125),(R u61 Z2720 61),Z3953⟩,⟨(R Z564 u79 79),(R u34 Z1814 34),(R u63 (R u61 Z3128 61) 63),Z4062⟩,⟨Z960,(R u34 Z2125 34),Z3540,Z960⟩,⟨(R u90 Z1264 90),Z2342,Z3826,(R u90 Z1264 90)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u90 Z1533 90),(R (R Z2881 u55 55) u64 64),(R (R Z3976 u79 79) u117 117)⟩,⟨Z620,(R u34 Z1912 34),(R (R Z3225 u125 125) u128 128),Z4097⟩,⟨Z1038,(R (R Z2196 u47 47) u59 59),Z3614,Z1038⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3868,(R u90 (R u82 Z1334 82) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1366 u31 31) u59 59),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3895⟩,⟨Z398,(R u90 Z1545 90),(R Z2906 u128 128),Z3981⟩,⟨(R u109 Z651 109),(R u98 Z1932 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4118⟩,⟨(R u18 Z1081 18),Z2209,Z3620,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1412,Z2627,Z3916⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),(R Z4025 u112 112)⟩,⟨Z719,Z2011,Z3378,Z4149⟩,⟨(R Z1179 u95 95),Z2247,Z3716,(R Z1179 u95 95)⟩⟩,⟨⟨(R u1 Z207 1),(R u61 Z1454 61),Z2673,Z3938⟩,⟨Z530,Z1792,(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨(R u18 (R u1 Z836 1) 18),Z2080,Z3489,Z4167⟩,⟨Z1202,(R u109 Z2313 109),Z3774,Z1202⟩⟩,⟨⟨Z300,Z1502,(R (R (R Z2801 u86 86) u114 114) u117 117),Z3959⟩,⟨Z598,(R u98 Z1837 98),Z3177,(R Z4070 u112 112)⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z2145 98),Z3561,(R (R Z966 u81 81) u84 84)⟩,⟨Z1274,(R u109 Z2361 109),Z3847,Z1274⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1381,(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨Z403,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2910 u128 128),Z3995⟩,⟨(R u109 Z663 109),(R u98 Z1942 98),Z3321,Z4122⟩,⟨(R u18 Z1093 18),(R Z2221 u123 123),Z3637,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1420 u26 26),Z2639,Z3920⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),(R Z2990 u26 26),Z4030⟩,⟨Z735,(R u39 Z2020 39),Z3434,Z4155⟩,⟨Z1184,Z2258,Z3724,Z1184⟩⟩,⟨⟨(R u65 Z225 65),(R u61 Z1467 61),Z2690,Z3943⟩,⟨Z546,(R u34 Z1800 34),(R (R Z3118 u123 123) u128 128),Z4051⟩,⟨Z917,(R u109 Z2096 109),Z3498,Z917⟩,⟨Z1228,(R (R u109 Z2323 109) u125 125),Z3791,Z1228⟩⟩,⟨⟨(R u39 Z310 39),Z1515,(R u127 Z2841 127),(R Z3964 u79 79)⟩,⟨Z613,Z1850,Z3196,Z4075⟩,⟨(R u18 Z974 18),(R u98 Z2157 98),Z3579,(R u18 Z974 18)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u109 Z2365 109),Z3858,(R u90 (R u82 Z1319 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1392 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨(R u1 Z411 1),Z1646,(R u61 Z2919 61),Z4011⟩,⟨Z677,(R u98 Z1949 98),Z3327,(R (R Z4136 u112 112) u117 117)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2228,Z3680,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z172,Z1426,(R Z2645 u123 123),Z3925⟩,⟨Z512,Z1746,Z2997,Z4034⟩,⟨Z814,Z2028,Z3452,(R Z4159 u117 117)⟩,⟨Z1190,(R Z2270 u112 112),Z3756,Z1190⟩⟩,⟨⟨(R u65 Z237 65),Z1490,(R u61 Z2708 61),Z3947⟩,⟨Z558,(R u34 Z1811 34),(R Z3123 u128 128),Z4059⟩,⟨Z938,(R u109 Z2109 109),Z3517,Z938⟩,⟨Z1235,(R (R u109 Z2328 109) u125 125),Z3816,Z1235⟩⟩,⟨⟨(R u39 Z318 39),Z1529,Z2875,(R (R Z3972 u79 79) u112 112)⟩,⟨Z617,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3222,Z4081⟩,⟨(R u18 Z984 18),(R (R Z2191 u47 47) u59 59),Z3591,(R u18 Z984 18)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2446,Z3863,(R u90 (R u82 Z1329 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1400,Z2621,Z3912⟩,⟨(R u1 Z423 1),(R (R Z1656 u95 95) u128 128),Z2948,Z4018⟩,⟨Z701,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3337,(R Z4140 u112 112)⟩,⟨Z1156,Z2233,Z3688,Z1156⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u90 Z1433 90),Z2656,Z3932⟩,⟨Z522,Z1770,(R u90 Z3007 90),(R Z4041 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),Z2056,Z3464,Z4163⟩,⟨Z1197,(R u109 Z2306 109),Z3762,Z1197⟩⟩,⟨⟨Z282,(R (R Z1497 u95 95) u125 125),Z2753,Z3955⟩,⟨Z565,(R u34 Z1815 34),(R u63 (R u61 Z3135 61) 63),Z4063⟩,⟨Z961,(R u34 Z2131 34),Z3542,Z961⟩,⟨(R u90 Z1265 90),Z2343,Z3829,(R u90 Z1265 90)⟩⟩,⟨⟨Z353,Z1536,(R (R Z2883 u55 55) u64 64),(R Z3977 u79 79)⟩,⟨Z621,(R u34 Z1916 34),(R (R Z3226 u125 125) u128 128),Z4099⟩,⟨Z1048,Z2197,Z3616,Z1048⟩,⟨Z1341,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3872,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1367 u31 31) u59 59),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3896⟩,⟨Z400,Z1606,(R Z2907 u128 128),Z3983⟩,⟨Z652,(R u98 Z1936 98),Z3317,(R Z4119 u117 117)⟩,⟨(R u18 Z1082 18),(R Z2217 u123 123),Z3632,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1413,Z2632,Z3917⟩,⟨(R u65 Z447 65),(R u34 Z1720 34),Z2965,Z4026⟩,⟨Z720,(R u39 Z2013 39),Z3395,Z4151⟩,⟨(R Z1180 u95 95),Z2252,Z3719,(R Z1180 u95 95)⟩⟩,⟨⟨(R u1 Z211 1),(R u61 Z1456 61),Z2678,Z3939⟩,⟨Z531,(R (R Z1794 u97 97) u103 103),(R (R Z3094 u59 59) u64 64),Z4048⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2089 u45 45),Z3493,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1216,(R u109 Z2315 109),Z3784,Z1216⟩⟩,⟨⟨Z305,Z1503,(R (R (R Z2802 u86 86) u114 114) u117 117),Z3960⟩,⟨Z599,(R u98 Z1839 98),(R u61 Z3183 61),Z4071⟩,⟨(R u18 Z971 18),(R u98 Z2148 98),Z3572,(R u18 Z971 18)⟩,⟨Z1277,(R u109 Z2362 109),Z3848,Z1277⟩⟩⟩,⟨⟨⟨Z88,(R Z1388 u95 95),(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨Z404,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2912,(R Z3999 u112 112)⟩,⟨(R u109 Z664 109),(R u98 Z1943 98),Z3323,Z4123⟩,⟨Z1129,(R Z2222 u123 123),Z3639,Z1129⟩⟩,⟨⟨(R u65 Z130 65),(R u90 Z1421 90),(R Z2641 u123 123),Z3922⟩,⟨Z472,(R u98 Z1736 98),Z2992,Z4031⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u39 Z2021 39),Z3437,Z4156⟩,⟨Z1186,Z2259,Z3726,Z1186⟩⟩,⟨⟨(R u65 Z226 65),(R Z1468 u31 31),(R (R Z2696 u84 84) u114 114),Z3944⟩,⟨Z547,(R u34 Z1801 34),(R (R Z3119 u123 123) u128 128),Z4054⟩,⟨Z922,(R u109 Z2102 109),Z3500,Z922⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R u109 Z2325 109) u125 125),Z3794,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨Z314,Z1516,(R u127 Z2850 127),(R Z3965 u79 79)⟩,⟨Z614,Z1852,(R Z3203 u64 64),Z4076⟩,⟨(R u18 Z981 18),(R u98 Z2160 98),Z3581,(R u18 Z981 18)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2375,Z3860,(R u90 (R u82 Z1322 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1393 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3907⟩,⟨(R u1 Z414 1),Z1649,Z2922,Z4013⟩,⟨Z681,(R u98 Z1950 98),Z3328,(R Z4137 u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2229,Z3683,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z174,Z1427,(R Z2646 u123 123),Z3926⟩,⟨Z513,(R u39 Z1751 39),(R u90 Z2998 90),Z4035⟩,⟨Z815,Z2029,Z3460,(R Z4160 u117 117)⟩,⟨Z1191,(R Z2271 u112 112),Z3758,Z1191⟩⟩,⟨⟨(R u65 Z238 65),(R Z1494 u95 95),(R u61 Z2709 61),Z3950⟩,⟨(R Z559 u79 79),(R u34 Z1812 34),(R u63 (R u61 Z3125 61) 63),(R Z4060 u117 117)⟩,⟨Z940,(R Z2114 u97 97),Z3536,Z940⟩,⟨(R Z1260 u26 26),Z2329,Z3817,(R Z1260 u26 26)⟩⟩,⟨⟨(R u39 Z320 39),Z1530,Z2878,(R Z3973 u79 79)⟩,⟨Z618,Z1905,Z3223,(R Z4085 u112 112)⟩,⟨(R u18 Z985 18),(R (R Z2193 u47 47) u59 59),Z3602,(R u18 Z985 18)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2456 u47 47) u64 64),Z3864,(R u90 (R u82 Z1331 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1401,Z2623,(R Z3913 u117 117)⟩,⟨(R u1 Z424 1),(R (R Z1657 u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z4019⟩,⟨Z702,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3339,(R Z4143 u117 117)⟩,⟨Z1159,Z2235,Z3697,Z1159⟩⟩,⟨⟨Z194,(R u90 Z1436 90),Z2665,(R Z3935 u117 117)⟩,⟨Z524,Z1780,Z3071,Z4042⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z2059 u103 103) u112 112),Z3465,Z4164⟩,⟨Z1199,(R u109 Z2307 109),Z3763,Z1199⟩⟩,⟨⟨Z288,(R Z1498 u125 125),Z2776,(R Z3956 u117 117)⟩,⟨(R Z588 u16 16),(R u98 Z1827 98),(R u63 (R u61 Z3137 61) 63),Z4064⟩,⟨Z962,(R u34 Z2134 34),Z3543,Z962⟩,⟨(R u90 Z1267 90),Z2344,Z3830,(R u90 Z1267 90)⟩⟩,⟨⟨(R Z377 u16 16),(R u90 Z1538 90),(R (R Z2884 u55 55) u64 64),(R Z3978 u79 79)⟩,⟨Z630,(R u34 Z1917 34),(R (R Z3227 u125 125) u128 128),Z4101⟩,⟨Z1063,Z2200,Z3617,Z1063⟩,⟨Z1349,(R (R Z2461 u16 16) u64 64),Z3874,Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1370,(R u34 (R u18 Z2551 18) 34),(R Z3897 u79 79)⟩,⟨Z401,Z1617,Z2908,Z3985⟩,⟨(R u109 Z653 109),(R u98 Z1937 98),Z3318,Z4120⟩,⟨(R u18 Z1087 18),Z2218,Z3633,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1415 u26 26),Z2633,Z3918⟩,⟨(R u65 Z449 65),(R u34 Z1723 34),Z2966,Z4028⟩,⟨Z722,(R u39 Z2016 39),Z3397,(R Z4153 u117 117)⟩,⟨(R Z1181 u95 95),Z2253,Z3721,(R Z1181 u95 95)⟩⟩,⟨⟨(R u1 Z212 1),(R u61 Z1457 61),Z2679,(R Z3940 u79 79)⟩,⟨Z541,(R (R Z1795 u97 97) u103 103),(R (R Z3096 u59 59) u64 64),Z4049⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2091 109),Z3495,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1217,(R u109 Z2317 109),Z3787,Z1217⟩⟩,⟨⟨Z308,Z1504,(R (R (R Z2804 u86 86) u114 114) u117 117),(R Z3961 u79 79)⟩,⟨Z609,(R u98 Z1840 98),(R u61 Z3185 61),Z4073⟩,⟨(R u18 Z972 18),(R u98 Z2151 98),Z3575,(R u18 Z972 18)⟩,⟨Z1280,(R u109 Z2363 109),Z3849,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1389 u95 95) u123 123),Z2594,Z3902⟩,⟨Z405,Z1643,(R u61 Z2917 61),(R Z4007 u117 117)⟩,⟨(R Z665 u79 79),(R u98 Z1944 98),Z3324,(R Z4133 u112 112)⟩,⟨Z1135,Z2223,Z3641,Z1135⟩⟩,⟨⟨Z139,(R u90 Z1423 90),(R Z2642 u123 123),Z3923⟩,⟨(R u90 Z497 90),(R u98 Z1739 98),Z2994,Z4032⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2025,Z3439,Z4157⟩,⟨Z1187,Z2265,Z3745,Z1187⟩⟩,⟨⟨(R u65 Z227 65),Z1479,(R (R Z2699 u84 84) u114 114),Z3945⟩,⟨Z548,(R u34 Z1802 34),(R (R Z3120 u123 123) u128 128),(R Z4056 u112 112)⟩,⟨Z934,(R u109 Z2103 109),Z3505,Z934⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R u109 Z2326 109) u125 125),Z3799,(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u39 Z315 39),(R Z1525 u26 26),(R (R Z2855 u103 103) u117 117),(R Z3966 u79 79)⟩,⟨Z615,(R u39 Z1855 39),Z3220,Z4077⟩,⟨(R u18 Z982 18),Z2170,Z3582,(R u18 Z982 18)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z2381 u112 112),Z3861,(R u90 (R u82 Z1323 82) 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1394,(R (R Z2619 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨(R u1 Z417 1),(R (R Z1654 u95 95) u128 128),(R u61 Z2929 61),Z4015⟩,⟨Z691,Z1955,Z3333,(R Z4138 u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2230,Z3684,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z176,Z1430,Z2647,Z3929⟩,⟨Z518,(R u39 Z1763 39),Z3003,Z4036⟩,⟨Z817,Z2031,Z3462,(R Z4161 u117 117)⟩,⟨Z1192,(R Z2275 u112 112),Z3760,Z1192⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1495 u95 95) u125 125),(R u61 Z2717 61),(R Z3952 u112 112)⟩,⟨(R Z560 u79 79),(R u34 Z1813 34),(R u63 (R u61 Z3126 61) 63),Z4061⟩,⟨Z941,(R u34 Z2122 34),Z3539,Z941⟩,⟨(R u90 Z1262 90),Z2341,Z3823,(R u90 Z1262 90)⟩⟩,⟨⟨Z332,(R u90 Z1532 90),(R (R Z2880 u55 55) u64 64),(R Z3975 u79 79)⟩,⟨Z619,(R u34 Z1910 34),(R (R Z3224 u125 125) u128 128),(R Z4093 u117 117)⟩,⟨Z1023,(R (R Z2195 u47 47) u59 59),Z3613,Z1023⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3866,(R u90 (R u82 Z1332 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1403,Z2624,Z3914⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z4020⟩,⟨Z713,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3341,Z4145⟩,⟨Z1168,Z2240,Z3703,Z1168⟩⟩,⟨⟨(R u1 Z205 1),Z1439,Z2670,Z3936⟩,⟨Z525,Z1781,Z3091,(R Z4045 u117 117)⟩,⟨(R (R Z827 u79 79) u112 112),Z2064,Z3467,Z4165⟩,⟨Z1200,(R u109 Z2309 109),Z3764,Z1200⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1499 u95 95) u125 125),Z2778,Z3957⟩,⟨(R Z590 u16 16),(R u98 Z1828 98),(R u63 (R u61 Z3139 61) 63),Z4065⟩,⟨Z963,(R u34 Z2135 34),Z3559,Z963⟩,⟨(R u90 Z1268 90),Z2345,Z3831,(R u90 Z1268 90)⟩⟩,⟨⟨(R Z378 u16 16),(R u90 Z1539 90),Z2897,(R Z3979 u79 79)⟩,⟨Z632,(R u34 Z1918 34),(R Z3228 u125 125),(R Z4115 u112 112)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),Z2203,Z3618,(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2488,Z3875,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
