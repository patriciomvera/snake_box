import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2563650 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879645328) (lf 12765570287955624935450) (lf 3424633)) (node (lf 97316510998665) (lf 136901614280857) (lf 1908841) (lf 138553095848026)) (node (lf 119307280507017) (lf 1663051) (lf 13872528070710125199416) (lf 119307280507017)) (node (lf 1417385) (lf 7852433491) (lf 3457327) (lf 1417385))) (node (node (lf 11208417415) (lf 102816619585683) (lf 68725987057693) (lf 100065222246416)) (node (lf 10134659219) (lf 102816283967642) (lf 199018181902378) (lf 10134659219)) (node (lf 6107127819) (lf 15906480331) (lf 14020102025498287898684) (lf 6107127819)) (node (lf 3825606697) (lf 48934106587207) (lf 3178821) (lf 3825606697))) (node (node (lf 2885902347) (lf 12148170901) (lf 139103053717661) (lf 100066027552796)) (node (lf 1677910035) (lf 1135011022027194524) (lf 1657395038596497456) (lf 1677910035)) (node (lf 51129237069837) (lf 6510223377) (lf 1056865) (lf 51129237069837)) (node (lf 102815948431499) (lf 53332287348821) (lf 3391835) (lf 102815948431499))) (node (node (lf 112710479093899) (lf 101167352135830) (lf 106390194929471084095471648) (lf 117660227125306)) (node (lf 118209782145171) (lf 5436416071) (lf 68727597867093) (lf 118209782145171)) (node (lf 1288081172622131214) (lf 63228026183699) (lf 3522833) (lf 1288081172622131214)) (node (lf 15906349229) (lf 136903762043033) (lf 3375473) (lf 15906349229)))) (node (node (node (lf 9799024774) (lf 63225878454323) (lf 121510733373595) (lf 3375485)) (node (lf 114910844690577) (lf 33539064422427) (lf 8121032777) (lf 138555109113976)) (node (lf 7969714099905612644488) (lf 14698520779) (lf 136905641107641) (lf 7969714099905612644488)) (node (lf 1368103) (lf 14564368595) (lf 3359031) (lf 1368103))) (node (node (lf 9740205152083657170950) (lf 837769598330101906) (lf 139103322218715) (lf 119856431841296)) (node (lf 14161207443) (lf 68723570860061) (lf 892973) (lf 14161207443)) (node (lf 120407060603027) (lf 14027432077) (lf 139104597409980) (lf 120407060603027)) (node (lf 11342766217) (lf 12617996333166656897046) (lf 3293509) (lf 11342766217))) (node (node (lf 11476770955) (lf 16443187381) (lf 9298167940976408625308) (lf 123155772080156)) (node (lf 47832447000599) (lf 1745101) (lf 1666395641519816754) (lf 47832447000599)) (node (lf 121508719730837) (lf 15101206729) (lf 3260675) (lf 121508719730837)) (node (lf 4094009387) (lf 66526426882073) (lf 3244381) (lf 4094009387))) (node (node (lf 918828892453707914) (lf 31339772813337) (lf 123709823844560) (lf 138550948364346)) (node (lf 963870386017198226) (lf 7047159881) (lf 13724936103172250435636) (lf 963870386017198226)) (node (lf 2214830097) (lf 118211795902611) (lf 3440927) (lf 2214830097)) (node (lf 3288653839) (lf 136904298930377) (lf 3506545) (lf 3288653839)))) (node (node (node (lf 4764852231) (lf 63225878437907) (lf 120960977551514) (lf 3383707)) (node (lf 7674638256168252850316) (lf 1414163272302936090) (lf 16644907176) (lf 7674638256168252850316)) (node (lf 7969822190145161560200) (lf 119860459298954) (lf 1121530463204868280) (lf 7969822190145161560200)) (node (lf 450599) (lf 14832836821) (lf 3211577) (lf 450599))) (node (node (lf 110511187370119) (lf 3825639475) (lf 139103053766861) (lf 85772107743256)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 15906472108) (lf 7748434236364146507923)) (node (lf 120409073868947) (lf 14027415751) (lf 1139544861982818492) (lf 120409073868947)) (node (lf 15637815465) (lf 119311441748119) (lf 3342667) (lf 15637815465))) (node (node (lf 13624270987) (lf 31339772698647) (lf 778331) (lf 102266795671606)) (node (lf 5838659591) (lf 5839052807) (lf 16376553682) (lf 5838659591)) (node (lf 8117414157133615939724) (lf 123709085524113) (lf 3449251) (lf 8117414157133615939724)) (node (lf 11879686315) (lf 123709622509781) (lf 3490145) (lf 11879686315))) (node (node (lf 122887) (lf 66524279021593) (lf 123709555343520) (lf 1982578)) (node (lf 48929945346057) (lf 15638012103) (lf 139104664576213) (lf 48929945346057)) (node (lf 6509830161) (lf 133605092909203) (lf 3178789) (lf 6509830161)) (node (lf 166029477330958) (lf 9150593986187843240136) (lf 3473779) (lf 166029477330958)))) (node (node (node (lf 13355786375) (lf 102816619602099) (lf 53332555817037) (lf 3506559)) (node (lf 1812127763) (lf 102816351084699) (lf 7315480619) (lf 1812127763)) (node (lf 50031738724379) (lf 6241787981) (lf 68727329366077) (lf 50031738724379)) (node (lf 11275657350) (lf 14832803989) (lf 3522875) (lf 11275657350))) (node (node (lf 1138699) (lf 7852204085) (lf 123709890928797) (lf 117657945423896)) (node (lf 117108525703317) (lf 139100905971869) (lf 7315529777) (lf 117108525703317)) (node (lf 981886983818403986) (lf 114362766901390) (lf 1056893) (lf 981886983818403986)) (node (lf 368683) (lf 118761685926038) (lf 3424599) (lf 368683))) (node (node (lf 7453250302387237781643) (lf 1396146124410372118) (lf 53332555800609) (lf 123157516910646)) (node (lf 118207768879251) (lf 118210990497927) (lf 2007157) (lf 118207768879251)) (node (lf 2214780943) (lf 63227757764691) (lf 3383707) (lf 2214780943)) (node (lf 12685025453) (lf 136904298930391) (lf 3457383) (lf 12685025453))) (node (node (lf 44533509398543) (lf 136901614297269) (lf 196819561496646) (lf 136353804124246)) (node (lf 88520954929289) (lf 14027399305) (lf 1135041812513849524) (lf 88520954929289)) (node (lf 123705863905425) (lf 1089988771796639890) (lf 3309861) (lf 123705863905425)) (node (lf 401449) (lf 51133398278171) (lf 3309941) (lf 401449))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 12765570287405265141786) (lf 3449251)) (node (lf 114908697043081) (lf 833265998702641304) (lf 991337) (lf 133055940280416)) (node (lf 119307280490633) (lf 6107537483) (lf 13872528070710125068344) (lf 119307280490633)) (node (lf 1482921) (lf 6241853525) (lf 3522863) (lf 1482921))) (node (node (lf 13355901063) (lf 133603213631667) (lf 105181121531399715324264476) (lf 102264245534736)) (node (lf 12013707411) (lf 1548349) (lf 1941613) (lf 12013707411)) (node (lf 6107389979) (lf 13758980237) (lf 139104664527069) (lf 6107389979)) (node (lf 7046897705) (lf 48934106587159) (lf 3195205) (lf 7046897705))) (node (node (lf 5033517067) (lf 16443154611) (lf 139103053652125) (lf 102265050841116)) (node (lf 1677910023) (lf 178126521466952) (lf 1990771) (lf 1677910023)) (node (lf 103914654638235) (lf 12396644407632368042000) (lf 3162371) (lf 103914654638235)) (node (lf 11544125578) (lf 53332287348809) (lf 3440987) (lf 11544125578))) (node (node (lf 95118293082253) (lf 101167352037526) (lf 106390194929471083827036192) (lf 119859250413626)) (node (lf 118209782145159) (lf 5973286983) (lf 68727597867061) (lf 118209782145159)) (node (lf 1288081172219478030) (lf 12470512451469814947858) (lf 3277079) (lf 1288081172219478030)) (node (lf 8707709976289488486540) (lf 136904298930389) (lf 3441009) (lf 8707709976289488486540)))) (node (node (node (lf 1105927) (lf 32439284424723) (lf 120410684874907) (lf 3391869)) (node (lf 6493974569610265067656) (lf 32439015923739) (lf 8121032745) (lf 6493974569610265067656)) (node (lf 7969822190145161576596) (lf 13758980235) (lf 136905574121688) (lf 7969822190145161576596)) (node (lf 3691323431) (lf 14832804051) (lf 3424567) (lf 3691323431))) (node (node (lf 84122371432583) (lf 1089971177462849682) (lf 123709890977949) (lf 123154966773776)) (node (lf 12013756563) (lf 68723570810909) (lf 8389501005) (lf 12013756563)) (node (lf 102814874558603) (lf 15906611405) (lf 139104597278908) (lf 102814874558603)) (node (lf 15637749927) (lf 12617996333166656798742) (lf 3342661) (lf 15637749927))) (node (node (lf 13624254603) (lf 12685058197) (lf 6510338139) (lf 133051376877596)) (node (lf 3691175955) (lf 14228750536) (lf 1666395641519685682) (lf 3691175955)) (node (lf 6936696433977169445004) (lf 14027399313) (lf 3293443) (lf 6936696433977169445004)) (node (lf 7315234859) (lf 66526963769429) (lf 3318163) (lf 7315234859))) (node (node (lf 1171471) (lf 66524279136309) (lf 1013430876934635680) (lf 1753174)) (node (lf 963870386017198214) (lf 5973286921) (lf 139104933028083) (lf 963870386017198214)) (node (lf 6509830173) (lf 133605361361107) (lf 3473695) (lf 6509830173)) (node (lf 2886000655) (lf 123709622395033) (lf 3539313) (lf 2886000655)))) (node (node (node (lf 2617434119) (lf 11289668611578937106450) (lf 120410617757850) (lf 3408255)) (node (lf 7674638256168252850312) (lf 1414162721943142426) (lf 15638003880) (lf 7674638256168252850312)) (node (lf 1269787) (lf 1679437) (lf 136904768684216) (lf 1269787)) (node (lf 319495) (lf 16443449557) (lf 3277113) (lf 319495))) (node (node (lf 92919001391241) (lf 4094074931) (lf 121510733389981) (lf 100065759117336)) (node (lf 86321931657363) (lf 103916399599773) (lf 8657936489) (lf 86321931657363)) (node (lf 120409073868939) (lf 1712331) (lf 1056863) (lf 120409073868939)) (node (lf 15637881001) (lf 119311441649815) (lf 3244369) (lf 15637881001))) (node (node (lf 11476885643) (lf 1396146674501828646) (lf 778327) (lf 1490998)) (node (lf 5838921751) (lf 1468220762355195910) (lf 16376553650) (lf 5838921751)) (node (lf 8117414155484147122316) (lf 1008921229187940496) (lf 3482023) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 136903762043093) (lf 3514795) (lf 12684992683))) (node (node (lf 9731956875) (lf 11511025036863824265240) (lf 1013430876934635680) (lf 2031736)) (node (lf 88520954929301) (lf 13490512009) (lf 139104933028053) (lf 88520954929301)) (node (lf 88521223381137) (lf 133605361344659) (lf 3195173) (lf 88521223381137)) (node (lf 166029074677774) (lf 8265118743802991411352) (lf 3506547) (lf 166029074677774)))) (node (node (node (lf 10134610055) (lf 133602945179827) (lf 68725987057755) (lf 3539327)) (node (lf 3422740499) (lf 103366643826858) (lf 199018853187658) (lf 3422740499)) (node (lf 3959644179) (lf 7315628109) (lf 14020102025498824900700) (lf 3959644179)) (node (lf 12215181446) (lf 16443416725) (lf 3244349) (lf 12215181446))) (node (node (lf 1812062219) (lf 7852236853) (lf 139103322218701) (lf 119856968712216)) (node (lf 954862087250813074) (lf 139100905906333) (lf 1657395038865129552) (lf 954862087250813074)) (node (lf 981886983818403978) (lf 1712209) (lf 8658067553) (lf 981886983818403978)) (node (lf 3959791659) (lf 118761685827734) (lf 3473751) (lf 3959791659))) (node (node (lf 9887797121271134789642) (lf 101717107957911) (lf 53332555735073) (lf 136351656640566)) (node (lf 100615582834823) (lf 14430036103) (lf 68727597867123) (lf 100615582834823)) (node (lf 1812127759) (lf 63228026216531) (lf 3211529) (lf 1812127759)) (node (lf 11879686285) (lf 123709622509721) (lf 3391851) (lf 11879686285))) (node (node (lf 44533509529617) (lf 101717107875993) (lf 196819561496614) (lf 123159932829786)) (node (lf 101715631349911) (lf 15638143177) (lf 1135043461982617780) (lf 101715631349911)) (node (lf 88521156264080) (lf 1089990970819895442) (lf 3326245) (lf 88521156264080)) (node (lf 401425) (lf 50033349713947) (lf 3342709) (lf 401425))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 121510733439179) (lf 3187075)) (node (lf 114910844559501) (lf 1116994424494424216) (lf 860233) (lf 136354475212896)) (node (lf 119309428007049) (lf 6107521035) (lf 13872528070709319761976) (lf 119309428007049)) (node (lf 1482925) (lf 7852466261) (lf 3277107) (lf 1482925))) (node (node (lf 13356032135) (lf 133602945163411) (lf 123709890978005) (lf 1179664)) (node (lf 10403111059) (lf 68723570860085) (lf 1024109) (lf 10403111059)) (node (lf 50031738707987) (lf 14832771277) (lf 139104664395965) (lf 50031738707987)) (node (lf 11879653543) (lf 47834326425623) (lf 3227973) (lf 11879653543))) (node (node (lf 9597722763) (lf 12685090997) (lf 8265136760400524181660) (lf 1277980)) (node (lf 3691192343) (lf 1679561) (lf 64329148424243) (lf 3691192343)) (node (lf 121508719763613) (lf 15101206733) (lf 3187075) (lf 121508719763613)) (node (lf 12483649674) (lf 66526963769431) (lf 3473755) (lf 12483649674))) (node (node (lf 112710479126669) (lf 100617260679318) (lf 123709890961569) (lf 123157785346106)) (node (lf 819738705199775878) (lf 7047028807) (lf 13724918087124272185396) (lf 819738705199775878)) (node (lf 1318945) (lf 120410953392339) (lf 3359007) (lf 1318945)) (node (lf 3288686631) (lf 123709622493337) (lf 3457393) (lf 3288686631)))) (node (node (node (lf 2617319431) (lf 63225878470707) (lf 120960977617098) (lf 3416479)) (node (lf 7674566190327676371080) (lf 1414163272303001642) (lf 136904835670185) (lf 7674566190327676371080)) (node (lf 7969822186296669536392) (lf 120410282221707) (lf 136905574121656) (lf 7969822186296669536392)) (node (lf 335911) (lf 16443416787) (lf 3506487) (lf 335911))) (node (node (lf 110510650499207) (lf 1089973376486105234) (lf 139103053766869) (lf 136349106503696)) (node (lf 14161240211) (lf 11658900734476825231388) (lf 8389500973) (lf 14161240211)) (node (lf 120407060603019) (lf 14832738445) (lf 139104060407996) (lf 120407060603019)) (node (lf 12416589993) (lf 12617996332616565440534) (lf 3211591) (lf 12416589993))) (node (node (lf 10403045515) (lf 16443220149) (lf 794719) (lf 136349911810076)) (node (lf 5838659603) (lf 1630279) (lf 1666395090623021106) (lf 5838659603)) (node (lf 8117288054694580748428) (lf 15101206673) (lf 3326211) (lf 8117288054694580748428)) (node (lf 4094042157) (lf 66526963769417) (lf 3375457) (lf 4094042157))) (node (node (lf 139279) (lf 66524279136297) (lf 123709823844512) (lf 1785946)) (node (lf 963870385950048390) (lf 14027399367) (lf 136905641320661) (lf 963870385950048390)) (node (lf 2214797329) (lf 133605361377491) (lf 3490079) (lf 2214797329)) (node (lf 166029477363750) (lf 136904298930329) (lf 3391859) (lf 166029477363750)))) (node (node (node (lf 10134560903) (lf 11289920813158069854226) (lf 1810525) (lf 3441023)) (node (lf 7674638256168252833928) (lf 103916399648939) (lf 7315677259) (lf 7674638256168252833928)) (node (lf 3959660571) (lf 5436448843) (lf 2072701) (lf 3959660571)) (node (lf 100616656707719) (lf 14564368533) (lf 3359035) (lf 100616656707719))) (node (node (lf 110511187435657) (lf 7852171315) (lf 139103053766813) (lf 102264782405656)) (node (lf 117108257235091) (lf 139100906021037) (lf 7315726417) (lf 117108257235091)) (node (lf 837755303000948874) (lf 13624729743) (lf 25636634718) (lf 837755303000948874)) (node (lf 15637749897) (lf 118211661586583) (lf 3162451) (lf 15637749897))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 1843297) (lf 117659958689846)) (node (lf 84023517546404981246148614) (lf 14430052551) (lf 134156727763122) (lf 84023517546404981246148614)) (node (lf 8117414157133615890572) (lf 1728595) (lf 3514795) (lf 8117414157133615890572)) (node (lf 11611234445) (lf 119311441764505) (lf 3359079) (lf 11611234445))) (node (node (lf 9731956871) (lf 11511308765289616048152) (lf 942179) (lf 2064508)) (node (lf 84122774184073) (lf 14564335817) (lf 139104933028021) (lf 84122774184073)) (node (lf 123705863938201) (lf 1089990970954121427) (lf 3227941) (lf 123705863938201)) (node (lf 1450033) (lf 9150593986187708924056) (lf 3539315) (lf 1450033)))) (node (node (node (lf 11208351879) (lf 102816485367955) (lf 53332555816989) (lf 83572547584016)) (node (lf 5570224147) (lf 103366643826842) (lf 199018853187626) (lf 5570224147)) (node (lf 6107127827) (lf 14027432139) (lf 14020102025498824900668) (lf 6107127827)) (node (lf 3825541159) (lf 9003002018649834406036) (lf 3350935) (lf 3825541159))) (node (node (lf 2885804043) (lf 12416622771) (lf 123709890863261) (lf 123155503644696)) (node (lf 954862087519248530) (lf 851282596235411612) (lf 1657395038865129520) (lf 954862087519248530)) (node (lf 981886983751221386) (lf 6510223437) (lf 1056889) (lf 981886983751221386)) (node (lf 483371) (lf 118211594469526) (lf 3490135) (lf 483371))) (node (node (lf 86321394720907) (lf 828762948696850582) (lf 106390194929471084095537232) (lf 138550679928886)) (node (lf 118207768879239) (lf 117661167575174) (lf 66528306159701) (lf 118207768879239)) (node (lf 1288081172622163990) (lf 50033618214931) (lf 3326221) (lf 1288081172622163990)) (node (lf 15906250925) (lf 136903762043081) (lf 3457387) (lf 15906250925))) (node (node (lf 82209907429036952849072140) (lf 136901614297257) (lf 196819561267238) (lf 133055537627226)) (node (lf 119307817394327) (lf 14564270217) (lf 2039929) (lf 119307817394327)) (node (lf 123156108116120) (lf 1089990970954113170) (lf 3359023) (lf 123156108116120)) (node (lf 11879678120) (lf 12765570287955625001034) (lf 3252619) (lf 11879678120))))) (node (node (node (node (lf 1204363) (lf 63225610018867) (lf 121510733439131) (lf 3219847)) (node (lf 114910844559497) (lf 1531963) (lf 860201) (lf 138553498501216)) (node (lf 6789122479188201341064) (lf 1486237360156401674) (lf 136905641238713) (lf 6789122479188201341064)) (node (lf 12081004712) (lf 7852499029) (lf 3309875) (lf 12081004712))) (node (node (lf 7305658333200028598407) (lf 133603213598867) (lf 123709890977997) (lf 117657408552976)) (node (lf 12013723795) (lf 68723570860077) (lf 893005) (lf 12013723795)) (node (lf 102814874558611) (lf 15906513101) (lf 139104597410012) (lf 102814874558611)) (node (lf 12416524455) (lf 12617996333166656897094) (lf 3260741) (lf 12416524455))) (node (node (lf 10403029131) (lf 12416622741) (lf 9298154428528259072156) (lf 119857237147676)) (node (lf 5838675991) (lf 1745097) (lf 1666395641519816786) (lf 5838675991)) (node (lf 121506572181645) (lf 14027432081) (lf 3195139) (lf 121506572181645)) (node (lf 1417261) (lf 53332287348761) (lf 3490139) (lf 1417261))) (node (node (lf 918820095555379338) (lf 1515577) (lf 123709890896033) (lf 136351925076026)) (node (lf 963853893275631750) (lf 5973352521) (lf 13724936101522781667380) (lf 963853893275631750)) (node (lf 2214830105) (lf 133605092925651) (lf 3408159) (lf 2214830105)) (node (lf 3288686607) (lf 136903762026649) (lf 3482023) (lf 3288686607)))) (node (node (node (lf 1543626759) (lf 63225610002451) (lf 120960977617050) (lf 3359103)) (node (lf 7674638247921714299016) (lf 1414163272303001626) (lf 16644907208) (lf 7674638247921714299016)) (node (lf 7969822190145161576584) (lf 14698504331) (lf 136905573990584) (lf 7969822190145161576584)) (node (lf 3691307015) (lf 14295916693) (lf 3522871) (lf 3691307015))) (node (node (lf 92919001325703) (lf 1482805) (lf 121510733455517) (lf 138548129792016)) (node (lf 14161436819) (lf 103916399665309) (lf 139104127393965) (lf 14161436819)) (node (lf 120409073885339) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 120409073885339)) (node (lf 11879653513) (lf 119311441748167) (lf 3342663) (lf 11879653513))) (node (node (lf 11476787339) (lf 1499191) (lf 6376087639) (lf 138548935098396)) (node (lf 3691175943) (lf 5839069255) (lf 134706483585203) (lf 3691175943)) (node (lf 8117414157133615939732) (lf 123709085556881) (lf 3350935) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 66526963769369) (lf 3440993) (lf 7315365933))) (node (node (lf 122891) (lf 66524279136281) (lf 123709823778976) (lf 1835104)) (node (lf 1253401) (lf 14564270279) (lf 136905641320629) (lf 1253401)) (node (lf 6509830169) (lf 120410953375891) (lf 3522847) (lf 6509830169)) (node (lf 166029477363726) (lf 136903761928345) (lf 3424627) (lf 166029477363726)))) (node (node (node (lf 11208302727) (lf 11289920815357093109778) (lf 53332555817045) (lf 3473791)) (node (lf 1204243) (lf 103916399648923) (lf 7315677227) (lf 1204243)) (node (lf 6107144219) (lf 6241755211) (lf 68727329366109) (lf 6107144219)) (node (lf 12215189671) (lf 16443482325) (lf 3391803) (lf 12215189671))) (node (node (lf 900812294652502150) (lf 4094107701) (lf 139103322218709) (lf 1245208)) (node (lf 99516339658901) (lf 139100906021021) (lf 7315726385) (lf 99516339658901)) (node (lf 981870491076804746) (lf 1630351) (lf 8658067577) (lf 981870491076804746)) (node (lf 1400875) (lf 118761685926086) (lf 3359063) (lf 1400875))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 53332555800657) (lf 119858981978166)) (node (lf 100615582834835) (lf 13490512007) (lf 16309174450) (lf 100615582834835)) (node (lf 2214813719) (lf 50033618231379) (lf 3547567) (lf 2214813719)) (node (lf 15906218155) (lf 123709622509769) (lf 3424615) (lf 15906218155))) (node (node (lf 1187857) (lf 101717107974297) (lf 6644359207) (lf 123159664394326)) (node (lf 119307280507029) (lf 15638077641) (lf 1117027414004367540) (lf 119307280507029)) (node (lf 123705863938193) (lf 981902380739747986) (lf 3260709) (lf 123705863938193)) (node (lf 401453) (lf 1794139) (lf 3277173) (lf 401453)))) (node (node (node (lf 13355835527) (lf 133603213615283) (lf 68725718605853) (lf 85771570872336)) (node (lf 3422773267) (lf 103366643761306) (lf 199018852991018) (lf 3422773267)) (node (lf 3959644171) (lf 14832738507) (lf 14020102025498824769596) (lf 3959644171)) (node (lf 2751782921) (lf 1761367) (lf 3547567) (lf 2751782921))) (node (node (lf 5033287691) (lf 12685058227) (lf 139103322218653) (lf 136349643374616)) (node (lf 1237015) (lf 1135011022429913260) (lf 1657395038864932912) (lf 1237015)) (node (lf 1286173) (lf 6510223433) (lf 8658034785) (lf 1286173)) (node (lf 352267) (lf 1777753) (lf 3539287) (lf 352267))) (node (node (lf 112709673787531) (lf 101167352135846) (lf 106390194929471084095537184) (lf 1523770)) (node (lf 118209782161559) (lf 1646665) (lf 68727329415221) (lf 118209782161559)) (node (lf 1288081172622163982) (lf 63227757748243) (lf 3490065) (lf 1288081172622163982)) (node (lf 12684992653) (lf 119311441666201) (lf 3285391) (lf 12684992653))) (node (node (lf 82209907429036952849072136) (lf 136901614297241) (lf 196819158614054) (lf 136354072559706)) (node (lf 101715094462601) (lf 8560262142083443769480) (lf 13872528070710125199448) (lf 101715094462601)) (node (lf 160532187676712) (lf 5973385299) (lf 3440943) (lf 160532187676712)) (node (lf 11879678096) (lf 12765570287955625000986) (lf 3375481) (lf 11879678096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1892345c1fb0c55 0xbd4165468d83f6 0x1a4616684788d1f 0x1592349c06d03dd) (w 0x48c0ae45658c22 0x1a5e052829c8d2b 0xb2a34cc6030c01 0x180c2e7469b87be)) (q (w 0x1a7624184fe8b9f 0x14d22b2c5650b99 0x15b42aa869f8c32 0x14d2351c1610d43) (w 0x17fc352c5590c1e 0x1aa630885fe8d4f 0x1aae2e686110c1d 0x1abe23186ad8a6a))) (q (q (w 0x15e22cac6110b29 0xb0c0bf85a90b96 0x140e35385028d63 0x11fc2ecc5530bb1) (w 0x1ace0d3826088ff 0x162235ac6a70d39 0xc7434745898d52 0xb2c18580088d53)) (q (w 0x178235bc2d505b6 0x14d4260860f0c22 0xd2c165460f8906 0x155c2b746b9868e) (w 0x157e2e9855e8adf 0x6440f646bb8bd2 0x1afe111829a8d7b 0x1b0629a85570c35)))) (q (q (q (w 0x1b0e2c085e70ad5 0xeea30ac6150a69 0x48c0af46c581ba 0x1b260de81ee8d8f) (w 0x13ea365c2270011 0x122c25e46cd8492 0xbd41dd46cf83f2 0x1b0c0af46d185da)) (q (w 0x74c0eb85288da7 0x15fe2bf81f08dab 0x19d236bc1750cdd 0x1b66336866f0852) (w 0x11bc354c3890d51 0x1b6e208840f08da 0x17242d2c5fd0b49 0xfb428945c98586))) (q (q (w 0x1b7e27584d48dbb 0x1b8633a82b70cbd 0x1742371c27b020d 0x15442c546e58ba6) (w 0x1b9e2b284608b17 0x4a4374c12d0011 0x49c09580088dd7 0x1bbe30685968ddb)) (q (w 0xb2a378c53b0ce9 0x10ec21b86f38692 0x1bca37ac46d08e2 0xd1423746f3884e) (w 0xfac1f282cb0876 0x1b042c746f78dea 0x10ec21b82ca8d83 0x10c418484108df3))))) (q (q (q (q (w 0x1a6e1ea869a8df7 0x95a37ec5530b01 0x1c09c46ff84ce 0xd1416541398276) (w 0x1c06229866a8277 0x16e22c6c5550b19 0x18442db47038c06 0x18462c585688b6f)) (q (w 0x14d42c085e70c2d 0x160a382c1f10b03 0x10c416545838aae 0x19541e2865a8e0f) (w 0x16dc2e647098cb2 0x1c2e306860a8b6f 0x143a2aac5550ad9 0x181c2b9456d87c2))) (q (q (w 0xb0a386c17f0b22 0x153c2bd470f8b42 0x13ac287454f82fe 0xa74029829a8af7) (w 0x1c4e1b783b88e23 0x170238ac4eb09a5 0x13ac28547178c1a 0x1c6e29e86728e33)) (q (w 0x2f22ddc5d90b75 0x52612583990292 0x11f238ec30f0819 0x90405e471f8906) (w 0x192408b867a8483 0x7c436181608e43 0xf541b483b88e47 0x18662e986188e4b)))) (q (q (q (w 0x1c9e06b822104c1 0x19ea2a9c5530bc9 0x1a1e3248687083e 0xd4e16382c906a5) (w 0x1ca615481bd0521 0x22a2f7c6030bdd 0x9a395c049009e 0x6cc17f472d85b6)) (q (w 0x1cc62ff85048e5f 0x1cce11e82450539 0x15c439ac6050a85 0x6fc39bc17f0002) (w 0x18342f647398372 0x1cee0de81f28bdb 0x239ec3010935 0x132a2a1c5450a86))) (q (q (w 0x1624282454589b6 0xe2c224458984ae 0x6c05280088e7f 0x155e2ab85988e83) (w 0x1cc22ccc4db0a3d 0x7ec26047318906 0x120c28247438682 0x1c1e21687068e8b)) (q (w 0x1b43154747881a 0x1d2e2f385dc8e93 0xde22edc60d0bb5 0x11d4250474d871a) (w 0x168430285b48e9f 0x181624084788b6b 0x1d12379c4250de5 0x129429047458a66)))))) (q (q (q (q (q (w 0xb541e882ca8ea3 0xdbc3a9c3bd0772 0x19b418783090012 0xc3c336475588a2) (w 0x1d54070800908a2 0xb541dd47558e02 0xeea3acc3d70eaf 0xe241c584690662)) (q (w 0xcc63ac87530596 0x1d5622687550cdd 0xc243adc4510cd9 0xef41c483d70596) (w 0x1c04012875d8776 0x19ba3aac7550042 0x1d563aa875f889a 0xce4368813b0ebd))) (q (q (w 0xef41c4801d0eaa 0x8438080250776 0x1d861b684128da3 0x175a3b1c4a5097d) (w 0x1acc0cc45d78c06 0x1ace1a4813a8c07 0xb5416584270821 0xf5c17f476586ca)) (q (w 0x109c0d581a90596 0xd943b284110332 0xce41d784688ecb 0x1acc3b28407009a) (w 0x1d961b783650012 0xce43b3c2d50595 0x104c38e804d084e 0x1dae21382ca8ed3)))) (q (q (q (w 0x10323b6c4250819 0x240708753084e 0x1aca3b4c76d0ed2 0x19b43b287690eda) (w 0x1b4422684510cde 0x1912368c7010eaa 0x1db43ad47558552 0x941de47698d66)) (q (w 0xe44165476d8042 0x1da63b4875e8edf 0xce20cdc6d10335 0x66c3b8c01d004a) (w 0xd943ad47698ed2 0x1d6a3b9c7690e02 0x1c0435987710eca 0x1d963af87730ed2))) (q (q (w 0x19ca3b4c0250335 0x1dce26c84db0a16 0x103a3bac2ef0771 0xf441dd4777863e) (w 0x1db435483ba8ef3 0x843b487650e02 0x125c25e46a98336 0x17542f181ed08f6)) (q (w 0x18042ac85510afa 0x120c34687450bfe 0x18dc339808f04de 0xcc41ed83d90646) (w 0xefc0d2844d0cde 0x14cc35483bb032e 0x1b4432987010312 0x8400e87690eca))))) (q (q (q (q (w 0xb2a0cbc19b002e 0x194a0cdc3d107ae 0xcc6133826f04c6 0x1cb2299c2db0779) (w 0xb2c00483bb05fa 0xc3c1b2836f0d6e 0x1d4c3af45518612 0x154618481970aa2)) (q (w 0x1c022eac3e90595 0x1c022a8c75b0aa2 0x1d7c2a883350eba 0x15460c08284866b) (w 0x178e19a86b30671 0x7bc300c1bd0cbd 0x5ec346857d025e 0x242ff80750ab2))) (q (q (w 0x1044198804d0e8a 0xefc1b7819708de 0x178c03586730c6e 0xcd41dd83db07b2) (w 0xef41b286b306ca 0x65e3ad875f0e02 0x1d6a2acc38b0595 0x1134337819b084e)) (q (w 0x65e38081970776 0x142c289824909f1 0xb2c3ac87008afb 0x178e3368425084e) (w 0x11a420683af0e01 0x19b40cb83350bc6 0xcd6212876a832f 0x7fa0cbc451032d)))) (q (q (q (w 0x1d4a0ffc2010302 0x19b4359834506ca 0x1d7c0cb870108a2 0x11ec2eb857e832f) (w 0xbfc32984810322 0x5ec34680f901be 0x11c423a800900e6 0xce4338806b0036)) (q (w 0xedc054840506da 0x10ac0cb834905aa 0x109c0cd84250596 0xc2419c40f98ebe) (w 0xf5c1e8819b0276 0x2940048023076e 0x1d7c0cb840f0e82 0x3e4207413b81f2))) (q (q (w 0x80402a840c8403 0x11a209dc0f90276 0xec41b282018d66 0x65c3af80f90276) (w 0x4ee11e828281f3 0x142c28781b30925 0x1c0407c875a832f 0xf460d3819881f3)) (q (w 0x16821ebc60304c9 0x109e16180010e6a 0x15fe292824d09f5 0x16861dc838b08d9) (w 0x11b22f1c22304c9 0xa82354c471064a 0x123428546b78446 0x149412682c08da3))))))) (q (q (q (q (q (q (w 0x1cb61a084628e03 0x1b122f4c5d30bd1 0x6cc28746c58d36 0x1dd41de41b38a16) (w 0x1d0603686208e6b 0x1d16192832d011d 0x15960ae856508bd 0x5723a9c7770825)) (q (w 0x135a3adc453018e 0x18342b3475d8446 0x140e26d85028ebf 0x184a3b2c6ad08bd) (w 0x18440b047698e2e 0x7840c3476d84aa 0x143c0d98527048a 0x90c26784f68eeb))) (q (q (w 0x128414584cc8eef 0x1df6252849a8ef7 0x1dfe00c82f3006d 0x16ca2e0c75f0b81) (w 0xd0e1a182c30b4a 0x16961ae8357084d 0x179c2d9c6170a69 0xfac1f282ca8c2f)) (q (w 0x17561f185d48ebf 0xff42ee85e70b89 0x4540ae45c58942 0x179e20d84008bbb) (w 0x1412309c6130a69 0x17a42e846a78d4e 0x17a611184d28ba3 0x1e06242833f0975)))) (q (q (q (w 0x16f2360c6c104a9 0x1a840ae458d8b1a 0x95630882548f07 0x16e62dc85cf08bd) (w 0x6622e7c4150ec9 0x183430941a5834a 0x16f2305c60b0c1b 0xeae1d585350c32)) (q (w 0x1d92308c6a10d29 0x182c28d46198842 0x1e1e20d87648f0b 0x17922d5c5ab0585) (w 0x185e25d85e58c2e 0xeaa2dec5d30b79 0x155c30d43ab81a6 0x163a3c4c5350526))) (q (q (w 0x8c1dc458f8b3e 0xaa4147478b876e 0x1e3e2c782588f1b 0x6623c8c4510a69) (w 0x1e4e12f82610042 0x5723cac1230f11 0x120c23c479781a6 0x1dd63ba852a8f33)) (q (w 0xa442cbc60d0b2d 0x1e6e126829c8c1b 0xa4a3cec4eb0a4d 0xac046479f8246) (w 0x1e8e0b284708f43 0x98c0d5c1ab0925 0x16a62d482c28f4b 0xb0a356c6ad08c1))))) (q (q (q (q (w 0x174c2e345b58b6a 0x174e09984128b8f 0xa3a1cec0b90739 0x10dc29345978b2e) (w 0x1e4435584608f4f 0x1da41ff46ab8836 0xe4423847698a6a 0x1be4293479188de)) (q (w 0x28e05182408f53 0x1a72120c3970afd 0x364392457f8a7a 0x1a5622886948d3b) (w 0x1b3a2f3c44b0bcd 0x150439646cf8a7a 0x1cb622587868e4b 0x2355c44d0d55))) (q (q (w 0x1534000454b8a96 0x151e2a380008a9b 0x5fa000c5490001 0x15cc0bf45498ae2) (w 0x15ce2ba817e8ae3 0x5fa2bac57702fd 0x168c161417f8af2 0xb0e2d382c28aef)) (q (w 0x158229ac61b0a69 0x181c2a345618b3e 0x15c630385708a8f 0x15ca2bbc6070aed) (w 0x177c00045738bfa 0x15d62ef85748003 0x152a161c5df0585 0x172c2d4454b8b96)))) (q (q (q (w 0x15762ce855c8af3 0x1dda2a6c59d0a99 0x114c3cb459d871a 0x168e29d872c8b3f) (w 0x1aaa1d5c4530755 0xc7c23445a78a76 0x172e08c878c8b53 0x9922efc0170331)) (q (w 0x2bc26945fd803a 0x74c160460786ee 0xa740e981c28c37 0x12fa396c2a10d57) (w 0x152c2c345e58bca 0x1e1e08b859e8eef 0x1e36269838d09ad 0x1e5e29581e10961))) (q (q (w 0x3342a647a78f4e 0x1eb60b080d10f57 0x11ba3d7c7110385 0x1ec621e834f02ee) (w 0x1d6a3d9c35509a9 0x12942f247b5822e 0x1ede06f83b88bcb 0x1aae11186ab0d6d)) (q (w 0xffa350c6a10eb5 0x172e28f85cb098a 0x14aa262c4c50a3d 0x12ac35847b9871a) (w 0x9140c346b1895a 0x1e5e3cb85268f77 0x44c20847bd89e6 0x1f061aa83b88f7f)))))) (q (q (q (q (q (w 0x172e20f81190b95 0xd8a2e1c5ef0b85 0x110c16543638b6a 0xd9c1ce45b58882) (w 0x2a41bd439d89e2 0x139a3e1c3bb076e 0x139e27f85050472 0x1034208836f0dd1)) (q (w 0x1ba6191808c8a0b 0x126a3e2c2cd0775 0x43218dc31b062e 0xad40e147c78146) (w 0x8fc11547c98542 0x5723e5c2a1053e 0x2b41bc46e78dce 0x12ac25d47cd8822))) (q (q (w 0x1f0605f87c08957 0x132e10183550995 0x2f23e7c22304bd 0x28608781110142) (w 0x1f46219842f0595 0x994131823d0459 0xf741e982ca847b 0xfbc1f382ca87a7)) (q (w 0xe44192868e87cf 0x1f363e6840c8d1f 0x3c603f80f102c1 0x1f4e30a85ef098d) (w 0x13e23eac22104c9 0xcc08747d7849a 0x124c0c184f88fb3 0xae415d81868fb7)))) (q (q (q (w 0x1f7e1b984d68fbb 0xb2a3f0c1e10a55 0x88c14e47e3864a 0x13bc10f84d48fcb) (w 0x1f9e031808a843f 0x172a303c60709a1 0x55c1ff45cb8552 0x1fa618487cc82af)) (q (w 0x1fae166847508f1 0xb2c3f6c4f3032d 0x1fb616387ec8fdf 0xb2a3f8c0730011) (w 0xb243f447f38f7a 0x1fd63e884108fd3 0x1fde16382d50f85 0x16b205ac0b50161))) (q (q (w 0x17e427245778aee 0xc7c3b744e58af2 0x8ec1c284e48b5b 0xdc407083b88477) (w 0x148411d851a8ff3 0x146e18f85588477 0x17e2109c5850425 0xe241bd45598af2)) (q (w 0x17e62de85f28b0b 0x13023fdc2c90961 0x17461a087250ba2 0x13023fec35b0751) (w 0x1a9439847ff8906 0x200627a850e8e63 0x11c423783e90df1 0x20162c782569007))))) (q (q (q (q (w 0x1752403c0af06f1 0xe4c27c4809868a 0x1ac2406c50d1017 0x22407c4e309c2) (w 0xb6c1dd48118152 0x197415b86409027 0xeea320c41b083a 0x122c358465d87b6)) (q (w 0x10e416544898912 0xe24268448b887a 0xe241bb46b18726 0x1dae1c8876a902b) (w 0x205e20880ad0819 0x1d7a2acc55909cd 0x6bc3bf48198f62 0xa6a3bfc08d0122))) (q (q (w 0x57a40dc29f0156 0xce240ec11708a2 0x103a40fc2db00ea 0xe4420748218e0e) (w 0x1f6c0cb48238596 0x1364288457d8afa 0x1f6e11f82c08a23 0xe2c3f1482583b2)) (q (w 0x8a23f1c4130822 0x209e26b84d10486 0x135a414c36d09ad 0x20ae1b684d10486) (w 0x135a416c1c90e6d 0x20ae1b6882b0452 0xee43a982ef1045 0xe241dd4753877a)))) (q (q (q (w 0x982411c2db0a66 0x6640c181a7045a 0x63439b482f847a 0x7ec31148318326) (w 0x15de2bb82d29067 0x94a41ac58303d9 0xbc41dd4253841a 0x14943eb483785f6)) (q (w 0x1f161df87c48faf 0xa72247c837091d 0xe2c20847c98f92 0xde241cc5d306f2) (w 0x1ee4410483b8716 0xa323dcc2c7085a 0x1aca152c205054a 0x14b241ec4710872))) (q (q (w 0x1814285483f895e 0x210617882dc8c0b 0x1322421c2ef05b9 0x13ac2f4484588ea) (w 0x16062c081f2908f 0x1962424c5a30cd9 0x34c1d4484b8322 0x19bc0b88624909b)) (q (w 0x214629c84ba909f 0x14b4294839709ed 0x134c3c686cc90a7 0x215e26b867090ab) (w 0x42242cc38b06ed 0x1f84293485b8062 0x106c20e864e8fc3 0x19fc1e7863a8c9f)))))))) (q (q (q (q (q (q (q (w 0x199420e86428c77 0xa0e0d9828290bb 0x193c32384210d01 0x217e27585288c9f) (w 0x12c22dcc5b90ff9 0x13643d9432b8656 0xb1416384468f67 0x193e3278686888f)) (q (w 0xcae294832b0a55 0x1a1e1a783510595 0xc9437c87070889 0x6aa430c3970b6a) (w 0x6ae286850f05f6 0x36175800d0051 0x422014c4830979 0x21842964863806a))) (q (q (w 0x15409a48618a52 0x2196097840e826b 0x185e29c84a50c2d 0x4f2433c1bd0939) (w 0x1bc4337486980aa 0x16d415d85308de3 0x11d423f85b290d7 0xf141e4863c88ff)) (q (w 0x18fc1e3868490db 0xf3c31c463f90da 0x2bc11646858cee 0x11a2116c243099e) (w 0x1a1433c486d8db2 0x90c12f463f8c7e 0x1ff42fc84cc8cf3 0x12c03445f986b6)))) (q (q (q (w 0x1b6e21586da8d0b 0x1532437c19b08e1 0x1f5a438c5ab00de 0x67c00647d7872e) (w 0x67e29c8762801b 0x1d422ccc5370b31 0x114c42647518a72 0x1ff622787fc8ec7)) (q (w 0x1b1a1cec3d50739 0x59c3da46c788a2 0x1ad629e86b48f6b 0x1eb2281c5370a05) (w 0x114c35047ad88a6 0x3a400280ea88a7 0x3ae2a0878081d3 0x1fda1cec4410739))) (q (q (w 0x75c25846a187ba 0x15420483108963 0x1e3427d84d28f03 0x213620a840e89f7) (w 0x135a439c47508f5 0x129424e4875815a 0x164413948778cea 0x90c13045718ae2)) (q (w 0x66412e42438a1a 0x98212ec005014a 0x88c42a459181be 0x21e620283b690ab) (w 0x1fa43dc06703c5 0x8640c346bb8d76 0x21fe1c684f890fb 0x206c14f8055026d))))) (q (q (q (q (w 0x220e1cb857c9103 0x1342280c4830a01 0xdb43c5488586da 0x1ede1aa87b68f17) (w 0x221e43e82b3053d 0xa82444c553033d 0x841304887910e 0x134a445c2230f9e)) (q (w 0xbbc3b7488d8492 0x13da3b7c3b9077a 0x13de19588530ff6 0x102444047fb8492) (w 0x7400d82628813 0xbdc17a8512911f 0x224e16b83389123 0x22561ec83ed01cd))) (q (q (w 0x13e6111821909f1 0x213244bc0a50541 0x182c2cc484d86aa 0x1ecc28f45378a6e) (w 0x171c304859987fe 0x98a305c69f0d4a 0x3242c447b381c6 0xa72137c26f0792)) (q (w 0x1e6c2f445898562 0x48c08a86468f37 0x7160e2887a9133 0x18e606980c50c71) (w 0x1aba43dc1bd0ca1 0x45c321489b8a7e 0x18cc0638654913b 0x5bc31546338c72)))) (q (q (q (w 0x20d429a463982da 0x196e0c8865a8cab 0x223a9c36d0ea5 0x14e42d94835861e) (w 0x22860698256913f 0x228e0ce823902fd 0x1d7a452c1ad03f9 0x6bc0fe48a7887a)) (q (w 0x13520fec091011a 0x6142a848a98446 0x12ae19e84aa8aa3 0x52a455c0db04c5) (w 0x1d2c24e48ad80ba 0x47e08f8542915f 0x227a458c3ed0a1d 0x11c2459c4a5115e))) (q (q (w 0x22de1f688b5869a 0x1a1a40cc8191169 0x22e6238846d0872 0xdda45dc1791169) (w 0x100245ec4d70f1a 0x166224cc5210932 0x11c22ccc70b0e2e 0x33c2a148bf8d0e)) (q (w 0x230e1a2875e9183 0x10ac462c46d08de 0xe561ca8154918f 0x11b423783e50d0d) (w 0x232e275852a9193 0x1402466c20d0b2d 0x56c12c45018a7a 0x46c08f48cf83e6)))))) (q (q (q (q (q (w 0xa9c0c7818b0a92 0x1e2414682a5119e 0x14d42ab858f0b06 0x47e06588c08237) (w 0x11bc238843d0ba9 0x1c4037854a8317 0xa960578228831f 0x22ea21ec4f10a55)) (q (w 0x1b0c0f748c187da 0xa360de828c8d87 0xcaa467c4750999 0x23460c284f5047e) (w 0xcaa469c3010671 0x176c25044f589ea 0x97a46ac4750c26 0x11a246bc23f048a))) (q (q (w 0x5e446448d98ebe 0x236e42486749193 0x19fa10bc777042d 0x168a33fc6890836) (w 0x186c1504777878a 0x27c10b461b853a 0x23761668338842f 0x95606982550b3d)) (q (w 0x187a46fc48d0a25 0x45c2b2461f80da 0x203640685128acb 0x143a1cbc39709f1) (w 0xbec1f948e18fae 0x238e287850d0722 0xffa472c4eb0c0d 0x1892473c5c70746)))) (q (q (q (w 0x1b7c33848e980da 0x1c160c887048dbf 0x21c2475c11f0e1d 0xd841bf831500e2) (w 0x15bc1ff8401103a 0x14d43b2871705ce 0x45c20e86130d5a 0x1a7c473878286c3)) (q (w 0x10742b2437f8eca 0x16f41fc83a88acb 0xfe634f87650f06 0x4da3d7c7af0535) (w 0x48c1bf481d809a 0x21c6101859686ff 0x100208ec11d084d 0x184c3568717062a))) (q (q (w 0x70414f43158832 0x23b6031815091cf 0x23be0018005026d 0x16260c3887d0b11) (w 0x532478c5cf02a1 0xaec47648f380ca 0x23d605c814c91db 0x2dc083442f885e)) (q (w 0x1f6613d87d891ef 0x143a47cc05d0119 0x13bc28748fb89f2 0xae40c342818502) (w 0x105e20b85aa8573 0x532277c1a90bbd 0x22a2efc2bf03be 0x40608083e700be))))) (q (q (q (q (w 0x9d2370c6e10c89 0x80c12c42758e1a 0xd661ac84268e1b 0x56c2a683150b55) (w 0x566037807102b2 0x88c32f81bd0f29 0x5ac322415b8406 0x1e560de879e884f)) (q (w 0x1ff23cfc41d0c89 0x100a0abc35b02ae 0x21ca47ec121060a 0xfec26648ff8322) (w 0x24062b7815e87f7 0x1a2432681150e51 0x20419746898cce 0x17ac0cf4081810e))) (q (q (w 0x37c3e38590810f 0x16460b78636865f 0xfe61e380c707f1 0x18c60b7816b0c61) (w 0x3c62b7856101e1 0x1872394c06d0c45 0x2ea0b8c17102de 0xe660a581510732)) (q (w 0x178a3e3c3870ab1 0x1ee440349038036 0x4bc21a8865053a 0x201e18f80588f73) (w 0x19a633481230d01 0x1b431481230c45 0xfd2314c16102ba 0xbbe1dc83bd05de)))) (q (q (q (w 0x5fa1dec85d0cc5 0xcfc3e343f583ee 0x1d9435a85ff067a 0x1a0624186a51136) (w 0x1f1e32181170cc5 0x3aa3a1c4830e85 0x164c2ba82c3095a 0x1a9c27084e304e6)) (q (w 0x120c25585ff0afe 0x1d0a139c6a50bc2 0x1742161c6a50bc2 0x1a5432344ad83f6) (w 0x6f43a744e38bba 0x12943c245938602 0x1b4e36981ee8ba3 0x189e30e83c70c4d))) (q (q (w 0x1e023a7c4db0d69 0x114447e4781863e 0x90e13c824290bb 0x1e6a34bc0a70d2d) (w 0x14e4255479b8432 0xa629e80288957 0x1e9a3a1c53d0e85 0x2ac12e47a7886e)) (q (w 0x20660b9881884bb 0x1592226c44d0dcd 0x112c2dc45658896 0x1b9e15b87b88b73) (w 0x3c2204c409053d 0x113c0ab40f182da 0xd86225836082af 0x17e2225c4f10f4d))))))) (q (q (q (q (q (q (w 0x14e42f2444f889e 0x15960b585648bcb 0x56a080c0fd0201 0x5ac1b0415b88a2) (w 0x114625284bc86c3 0x10422fcc1d7030d 0x7440e147a7906a 0x219606385dc8f73)) (q (w 0xe5621c839508d9 0x199221cc2210011 0x84a330c661078a 0x59c32442138002) (w 0xb4e2d782d28c93 0xd3c343819b0b41 0x16861018794869f 0xbba2d7c6610ccd))) (q (q (w 0x89407084d50726 0x5f2177c3710ff2 0xe4e049808f00ba 0x19c20d4c1a90331) (w 0x18fc330c6750e9e 0x1e6c27d466788aa 0x180c2f1474f8446 0xd04312479b8446)) (q (w 0x1a02482c89b11fb 0x173c20848499092 0x2124483c30f0b9f 0x199c22a863f0986) (w 0xcec3bf83389213 0x2124096817d1136 0x130c22a863f120a 0x242402a8047009a)))) (q (q (q (w 0x8943ef49058cce 0x212448280090fbf 0x115431f86670986 0x199e19d88dc8c7f) (w 0xf5a31fc5910c7d 0x18da070c22101c2 0x241633088dd879e 0x103c20680550011)) (q (w 0x212420a836d05de 0x241426184550eca 0xbbe46e85910c7e 0x35c39383d10fa9) (w 0xee426583d687a3 0x19c433584db01be 0x17b41e283bf0cea 0x132e33082ef0c26))) (q (q (w 0x1d3c31fc1331179 0x1e6c1e880df0012 0x198617784cb0446 0x9cc2a984a50d9d) (w 0x93c0778675113e 0x4b43fa427385de 0x64c09285428d9f 0x12ac38f83ff0e1e)) (q (w 0x1a7c2a985d90b8e 0x120c44f80390836 0x19d432f80090cda 0xd543fc83cd0796) (w 0xee41b683bb059a 0xefc1e2866b01be 0xbbc33084cb04e6 0x88430187d4824b))))) (q (q (q (q (w 0x22f429284108327 0xa7415080570bd2 0xa7c15a858884e7 0x132e20e85b885df) (w 0x132c336830f1071 0x9ca265c66b0ce2 0x15c2e742738446 0x1c1c1a583388a87)) (q (w 0xc3c2098411076a 0x1c408e45b980e6 0x1e0c26e8419067e 0x1ad43b2889b0d46) (w 0x12b431285b90cda 0x1a0401c80bf0906 0x1594336411d8a2a 0x106609581330c8a))) (q (q (w 0xf3c00480e7023a 0x1f2208ec0bf0c6e 0x4740038221014a 0x6a40398392823b) (w 0x226c198833b034a 0x12b431284550e62 0x2431b83cf0906 0xd84336411d823a)) (q (w 0x4ac09981a98c8a 0x19b409887c88663 0x884070866b07f2 0x164431b811d000e) (w 0x5cc02e88f0823b 0x132c2b2c645056e 0x2420c82730997 0x106605f80df01ae)))) (q (q (q (w 0x137418d833f0b55 0x1ad43b2889b0bb6 0x3442a684750c26 0x189433584cb019a) (w 0xe43388483095a 0xc6e1b0856481a3 0x104434d81490219 0x9ec019830f0df6)) (q (w 0x19b42a1829f05de 0x106400480d10636 0x19c424184ad0c4a 0x189420c879b07a2) (w 0x6a2068c483095a 0xcc40048131024e 0x10643cd867101a2 0x34624184ad0c4a))) (q (q (w 0x22b2086c2c30c49 0xe3c32282b702e6 0xcc4336837b06c2 0x7042c441a98ce2) (w 0x5cc19742ef85de 0xbbc13d80330fb2 0xcc408681a906ca 0xee4004879b0ce2)) (q (w 0xf1433583d101be 0x13da068c0d1077e 0x86411180090382 0xadc14f829d0442) (w 0x1912086c16b0c8a 0x344086816b0dda 0x9ca068c125023a 0x1bec165410d800e)))))) (q (q (q (q (q (w 0x6a61b2811d85aa 0x19b2139c4390539 0x16e4336431b920e 0xf3c25686250c22) (w 0x2fc32f86370906 0x1c068812501ce 0x197c308831a865f 0xcbc06f866b078a)) (q (w 0x105a18dc0d1017e 0x117c2a6832f867e 0xcc61e780c108c6 0x5cc02e88ed03f9) (w 0xcec20a841d0c8a 0x1e221b0c46308be 0x56438f809b03d6 0xf141e583cd0aee))) (q (q (w 0x1c4198863706c2 0x175c31286c700d6 0xb0c18a85cd0aaa 0x1844352869f0c2a) (w 0xe432f866d0246 0xb0e261882e82b3 0x7f401a85b511d9 0x3440ac4361811a)) (q (w 0x6a41dd4159824a 0xefc1e2866b0772 0x49418d8159120e 0x16d447a82ca82b3) (w 0x1cc1b0834b068e 0x16440b5864500ba 0x1a942f087430c4a 0x566092815902ca)))) (q (q (q (w 0xf141bf832f08c5 0x1534000856301aa 0x1b1c038806f0662 0x1a7c18a85cd0aaa) (w 0x609186110d4a 0x1a0420a85930821 0x176c35285cd08be 0x37c38940d58c26)) (q (w 0xf141e7866b0c6e 0x433680d5077e 0x25c32f8515049e 0xae40a740d58012) (w 0xcc01a85b511da 0x18c15d814a8353 0x41c13b827b030e 0x5ac32280b30352))) (q (q (w 0x5942c8884f01ae 0x49422a800901aa 0x41a06ac15901a2 0xce2083c0b302e6) (w 0x226c340833b0fd6 0x56630a85d70906 0xffc22b84950975 0x20ba0d4c4830806)) (q (w 0x11e40d4866d06da 0xeec1dc82cd06aa 0xf3c335863701be 0x175c0ac83bf078a) (w 0x1a7c30a85e10b8e 0x1c24185150d4a 0x5660898055009a 0x205a000c0970001))))) (q (q (q (q (w 0x1054000866d0b26 0x176c28a87650d02 0xee433540018c26 0x404bc3bf078a) (w 0x56400480a5015a 0x14ba000c65f049e 0x7f40ec80350b6a 0xcec2518091011a)) (q (w 0x1a942f0860f0052 0x7e40fb857082b3 0x1ad411c84d902b2 0x3bc241824f0d4e) (w 0x1a942f087430c4a 0x19ac3db83fe82b3 0x5641df83c508b2 0x19140b2869f0b8e))) (q (q (w 0x1914096866d02d6 0x11c026859102d6 0x9720acc0010226 0x164409c81070066) (w 0x4a421341a9814a 0x1d0c0d4862483fb 0x1a9435385e104ce 0x294056809703fa)) (q (w 0x120c00081590012 0x609280d101aa 0x19b204bc36709a9 0x10d420740d18f3e) (w 0x49615b827281ab 0xd8a0acc0350119 0x4339409d813a 0x6a61cd81528003)))) (q (q (q (w 0x19120fec35b119d 0x21d212ec6750842 0xd7c1ac42738156 0xaee18485d48573) (w 0x14ca18dc8551115 0xcbe002882306f6 0x1f2204bc4f1012d 0x20e2198c1310442)) (q (w 0x4221acc0070266 0x207c0044361871e 0xd66187835886c7 0xf3e1a2844b0d65) (w 0x1be21e8c4050671 0x220c0cb441785aa 0x3ec2bd84468833 0x76c034441d82ea))) (q (q (w 0x6cc09d84d280d3 0x91c05e413b8a1e 0x1a92223c109021e 0x6c1dd444b81f2) (w 0x48c1ff401f803e 0x1a542e0849581f2 0x5c431c863c895b 0x19140b3863682e3)) (q (w 0x13c607c87648997 0x46407c88710c15 0x3e40c8858089ef 0x13de15484f68a5f) (w 0x11c22a1c01f0f41 0x1b121a8c35102f2 0x109c337456385b2 0x209c05384d68acb))))))))) (q (q (q (q (q (q (q (q (w 0x36408445818772 0x96c09d45898166 0x20dc401841d09a6 0x142c2bd86f905ee) (w 0x644310413b89d6 0x16e61ed84708b27 0x18522e7c5390ce9 0x3e43b4460381f2)) (q (w 0x1f9402986be8c17 0x57607c815c80a7 0xe9a0b0c0f902c1 0x3e423143a781f2) (w 0x117e07c845e88c7 0x58a0afc0f902bd 0x3e4200416381f2 0xffe07c83fe8803))) (q (q (w 0x11821fec0f907f9 0x3e422e446181f2 0xeb607c83ac88bb 0x100a1d4c0f90751) (w 0x3e4351440381f2 0x18e607c87228c2b 0x1c92330c0f90ed9 0x3e428146a381f2)) (q (w 0x177607c85dc8a07 0x14d2352c0f90d81 0x3e4309453581f2 0x1a7e07c869e8c27) (w 0x1e222d9c0f90b65 0x3e43c146c181f2 0x172e07c85ca8ddb 0x1aba2e2c0f90b89)))) (q (q (q (w 0x3e430b46af81f2 0x11fe07c847e8c2f 0x1ab2389c0f90fa5 0x3e435a46ad81f2) (w 0x1c8e07c87848d6b 0x165a29bc0f90a6d 0x3e4459459781f2 0x126607c84988e4b)) (q (w 0x16622f2c0f90bc9 0x3e408d459981f2 0x1d0e07c88d48237 0xdfa32ac0f90ca9) (w 0x3e4382437f81f2 0xc5607c83148e0b 0x3c2306c0f90c19 0x3e448040f181f2))) (q (q (w 0xfe607c83f88e9f 0x1a023b2c0f91199 0x3e4369468181f2 0x1cc607c87308da7) (w 0x138a2e8c0f90ba1 0x3e431444e381f2 0x1da607c88648c53 0x1862353c0f90d4d)) (q (w 0x3e4000461981f2 0x183e07c860e8003 0x189207cc0f90c21 0xaa4146461182da) (w 0xa3633a86450cbe 0x11a22dfc8050b7d 0x2384234476d866a 0x57434a889c8f07))))) (q (q (q (q (w 0x1e2602e814c8f0b 0x19e613c86790a1d 0x1d423cfc0e31025 0x20dc24947a1882a) (w 0x1b436181608f6f 0xc00380e68d87 0x1f4e0ce81ec8f93 0x104009819d1059)) (q (w 0x57c0f881ef0132 0x8dc2b7858302c2 0x144c17887a48083 0x1e961f0827f0776) (w 0x11743eac44b0b99 0x4423f5c53f078a 0x2523fcc14d0d1e 0x552402c1090d1e))) (q (q (w 0x15bc29a4085810a 0x23e240bc1631027 0x1c2c309482780e6 0x20be22585e0905b) (w 0x11ca41bc1bd0d81 0x7ec34948398ebe 0x113e101844e8d27 0x19b22fec5fd07ad)) (q (w 0x88444b48498ffa 0x1e8615187a090cb 0x22f416081450821 0x4363f28223021a) (w 0x182a0a2c7810671 0x45c370478186b6 0xd6c20146e18246 0x1ed63da864490e3)))) (q (q (q (w 0x19ba201c5c10805 0x4ec3e145c18a82 0x1c6c35984690852 0x11a420b85cf0b82) (w 0x4ee2e785c10d66 0x21d638d87ed0b9d 0xf642e0413b8276 0x19c209dc71b0276)) (q (w 0x1acc2e048838c0e 0x6cc0e98186912f 0x12c4298850f048a 0xd1444b84f3086e) (w 0xd1638d85cf0b82 0x12c6335835b0db1 0x14c62a085cf0a2a 0x1ac25986910671))) (q (q (w 0x17643a581ef093a 0x7be2fa85f10b06 0x1b5419587bb0a1d 0x7bc26384d90da2) (w 0x1be423a85c50602 0x6dc2e785150db2 0x170423484150a82 0x7be2e084690a62)) (q (w 0x7bc259c8e50ce1 0x170423484370d1a 0x173c09d871b068a 0x12c420833883df) (w 0x78c0e28003008a 0x143c3c185130a46 0x15ec234843f0876 0x78c0238066838b)))))) (q (q (q (q (q (w 0xad414f850f0a46 0x7bc09d81ff038a 0x1704234843f0876 0x1be20e2c5cf0e36) (w 0x1c6c0e2818711be 0x20042e084690b9e 0x5ea0e2c5cf0e36 0x10fc23881c504fe)) (q (w 0x1c6c2e785c108d2 0xd5425886de83df 0x95438b820307fe 0x194c3c381170ace) (w 0x19ac336864503de 0x150438d813b0a2a 0x173c234843f082a 0x99c2e0847102ca))) (q (q (w 0x21d444b41c5838a 0x10b43ba41c5838a 0x8020f7c5cf09e6 0x173c0f785c10852) (w 0x17020e2c71b038a 0x7140f7c71b07d2 0x1c6c2ea85c08403 0x5ea12ac1c50612)) (q (w 0x1f3423788cb0286 0x10a41f184110d66 0x4ec38d85c107da 0x50e12a85cf038a) (w 0x64406485bf0751 0x9140c3827d0ca6 0xea20bdc71b04ce 0x644064847b0b76)))) (q (q (q (w 0x97c05f844e8193 0x1204064865304c6 0x12bc0bd81ab0a1a 0x10ec38d852b0a4e) (w 0x3261ad85cf0b82 0x17cc2de80c70ff9 0x11d406484d9098e 0xefc472867106b6)) (q (w 0x8041f182cb0b9e 0x50c336813b0cd6 0x7142e083ed0c6e 0x1bec33640c98e36) (w 0x50e2e78113022e 0x19b4472835b0ce1 0x10320bdc66b0b9e 0xea41aa817b0576))) (q (q (w 0x31c3ad85690e06 0x191431b866b0286 0xf641f483e30596 0x5940bb81790e36) (w 0x324234846f077e 0xd342e041438b82 0x22a4141417b8192 0x19c4275857b043e)) (q (w 0x1c5c1ff83550a62 0x173c335875b0ace 0x18dc336871b082a 0x19c427584d0838b) (w 0x12b41aa85310403 0x19ac0e280c70cbe 0x59431b81170276 0x19b40f7880306a2))))) (q (q (q (q (w 0x10fc38d82cb0c8a 0x170421484370876 0x3242e78143082a 0x72c14840c982f6) (w 0x170c1ff413b839e 0x5ee2c8866e8287 0xffa0e2c06d02bd 0x1ac30a41cb86b6)) (q (w 0x7be0648614839f 0x324225421f80d6 0x138c3c28662848b 0x1ab2141c81304ab) (w 0xf1c35743458192 0xfa6283879287c7 0x113e26485ef0c05 0x12b61e480c70751))) (q (q (w 0x1b02257c41f09ed 0x32430944b18192 0x138e064869e8993 0x166227bc0c90d49) (w 0x16f41d64507883e 0x1476416851c8a47 0x1c4a298c2b5107d 0x16f427145418192)) (q (w 0x166626c87128ad3 0x1b8a2ddc8a50221 0x138a017c02f01b6 0x17060ae85bf8aaa) (w 0x16ca2e1c0c909e1 0x14e428e45c58e96 0x324382451d894a 0x10b416487bc8b9f)))) (q (q (q (w 0xd461f58350885b 0x17ce46485f18df2 0x13d2134c269042d 0x2b41bb44f5830a) (w 0x14d22fac38b080e 0xcd423646918192 0x7cc0de88328d4b 0x6ec39b46d583e2)) (q (w 0x57c148803d001e 0x1bbc34f85550dda 0xf0c2d5403d8c26 0x16dc3fe41bb8782) (w 0x1ab21e0c3c708c6 0x1aba1e1c53b0842 0x119417f44218192 0x180a232c4670df2))) (q (q (w 0x4d420744678192 0x17142504135881a 0x16de1a6846e8943 0x22922d6c3eb0b5a) (w 0x22d22e2c11103b6 0xd443b545ad8b5a 0x140a371c8b51192 0x19cc33885370082)) (q (w 0x10606485350cea 0x19b433881570cd5 0x1a7c38b85bd0082 0x10620a80c90c26) (w 0x58c281c0d30ca5 0x191432f81170f9e 0x15bc0f886c90312 0x19ac06485350b06))))))) (q (q (q (q (q (q (w 0x1bdc02083db0cda 0xefc40c86e303ea 0x232445a83ed07b6 0x181c020453780d6) (w 0x1b341f683db077e 0x7d437b806b0a6e 0xfb41a687910dc6 0x210a020c8c9116a)) (q (w 0x10404683390056 0x23241ed875f065a 0x1062d6834d116a 0x128229bc78f0a69) (w 0x83436045ad8192 0x1b0606486548c0f 0x1ba2363c8130d8d 0x31407c431d863a))) (q (q (w 0x1b360b988628d93 0x52a055c0ab1039 0x22404246e3824e 0x22635c839b010b) (w 0x104a31cc06d0c71 0x1062374c4110e7e 0x22c407347058762 0xbec47d471b87b2)) (q (w 0x88c4068493058e 0x11d422742fb8432 0x1cde1cb88e2889f 0x21fc1bc83890a1d) (w 0x2fc37886ec8e7f 0x1cfc207811302f6 0x1cdc11182210432 0x96c21c80db01c6)))) (q (q (q (w 0x1ee404986268de3 0x1494204833308be 0x103c209841511c6 0x1854372811300da) (w 0x10b41bc869f0dda 0x1bc4373817d0192 0x2fc110822302f6 0x38c06d825b111e)) (q (w 0xea2204c439002a 0x180c38184f1109a 0x1026204866e885b 0x19b431b83c10cd5) (w 0x19b21e0c0c90ce2 0x145429685c10dc2 0xc7c19083f30afa 0xce418882c50592))) (q (q (w 0x36c0bd83c10676 0x223c07180230812 0x88c05f825b0872 0x180c2f788ce8783) (w 0x1a0c33b867b06b6 0x102407182030782 0xf0621c80c90446 0x11421f9c0c9105d)) (q (w 0x234c24f44098192 0x13242ed861503ce 0x132a292c33b0192 0xcec29281650316) (w 0x102425280c90976 0xc8c34243f387e6 0x23c0ea81c28813 0x2fc1f986748a4b))))) (q (q (q (q (w 0x10e401180db111e 0xf04111880d0902 0x200a1f9c21904b6 0x1fb2313c6f51012) (w 0xc4233bc6b31012 0x19aa341c4290876 0x1c0c342c6711092 0x11a41df82bb0c06)) (q (w 0x32433b83390d06 0x14c621d85308d07 0x2fc111868307e5 0xf0401180e3111e) (w 0x39a1e0c43904b6 0x19f21f3c3d307ce 0x211432543f3908a 0x1bb42f683f3022e))) (q (q (w 0x13e21f9c0c90992 0xdea0d4c3970352 0x6d405044f9871a 0x22c41f684f30a26) (w 0x16d2050c1650996 0x5441cc80f711be 0x12414f43998296 0x19f6405871a8c97)) (q (w 0x16162c284f90a1d 0x1e22341c71b0a1d 0x5942b2884f0256 0x6d40d8808a8dcb) (w 0x213c095888700ba 0x213a373c1650aca 0x1302378c1650116 0x17842eb847d03d2)))) (q (q (q (w 0xb3422586030c2a 0x4cc095864e88fb 0x22541cb846c8deb 0x6c437883978d06) (w 0x884111880d036a 0x12402781650006 0x96c1e081c1030e 0x2842b246838432)) (q (w 0x61c34183990143 0x88414c81c10092 0x96c0b283c10432 0x4ac31385648533) (w 0xe5a1ccc165053e 0xf04001825b0442 0x52c07b850e872f 0x213c095805d0352))) (q (q (w 0xe641cb817b0aca 0x59412d83c10532 0x213c03986e68353 0x864111880d072e) (w 0xa540b283c104b6 0x28417742998352 0xf0410c8299056e 0x2860d4829704b6)) (q (w 0x1234178814505dd 0x16d41f941a99122 0x136428981a90e0e 0x10441f941a98a1e) (w 0xa7c024805702a6 0x12606486ed0226 0xa6600181330f4d 0xbc605f80bb0091)))))) (q (q (q (q (q (w 0x4ac1cbc64b02a1 0xbc402483f301e6 0x136427981a90532 0x28405f82030a1e) (w 0xf04111821904b6 0xecc16e40498442 0xce419388608353 0xf9c162830b0352)) (q (w 0x8841e080030092 0x16419483388093 0xf9c162830b0352 0xa641f941a98006) (w 0x6a428784d90fae 0xa5414b82b7017e 0xf0405082030092 0x73c111822104b6))) (q (q (w 0x12606480a1017e 0x32405080bf039d 0x174c38284108353 0xc0998359106a) (w 0x1d141f38418839f 0xf9c1a38392852b 0xe4a178c0030cfa 0xcec23e432788d2)) (q (w 0x37c17883b7064e 0x3244068481017e 0x5cc1f942f18b0a 0x15f426c839b0222) (w 0xbc407381010a1e 0x40600180bf052a 0x185403684510c5d 0x17840e781010d1a)))) (q (q (q (w 0x6c424681b50896 0x2fc110820305f6 0x120406480a10782 0x88c10c825b101a) (w 0x18e2024c1a90092 0x286315868b02e2 0x32425d84a50ce9 0x6a620d837e8203)) (q (w 0x6d60d38733030d 0x62a0e7c3010ef9 0xa560bb8219869a 0x12ea178c27f0db9) (w 0x4da17dc2e105ca 0x12413141378852 0x9401185e2864f 0x7600e89028653))) (q (q (w 0xdfe43281d30d2d 0x6d635b81d30369 0x19d40af85070acd 0x74e06486450cda) (w 0x1d721c9c6970011 0x6d43f243998152 0x6d6111826104ca 0x19d21ccc39904e6)) (q (w 0x1a34474874f010e 0x132c19c833b0d72 0x9fc1dd88bd0816 0xad4159831b0a12) (w 0x1e340da81130732 0x61c00e83290eba 0x9840d384d30492 0x1b4a043c22304ca))))) (q (q (q (q (w 0x9fc0b8868d11d2 0xce418d86b90d66 0x22f42fa840b0a5a 0x88c3ae878d0226) (w 0x1afc0db801d0652 0x14b422188ee8637 0x142414284fb0d8a 0x17e418d879f06da)) (q (w 0xe6419480870d7e 0x1d7413281a7036a 0x88c13084d30492 0x15aa0d3c79b010f) (w 0x19d4265815d1112 0xce419d86b90d1a 0xca400e88ef0816 0x88c3c68113017e))) (q (q (w 0x11343a4401d8eba 0xcec35c86b30dea 0x1341da81d30672 0x24073813300aa) (w 0x215413f84cb003a 0x3243c9875d0f1a 0x60415180bf0732 0x88c159861b0226)) (q (w 0x235a0dac185056a 0x220c1c1830332 0x88c1cc863f0732 0xce4359866e8333) (w 0x1d7442383b50002 0x15402682c1012e 0x60c0da80c90256 0x240d381990446)))) (q (q (q (w 0x1b0c312404d8732 0x1ae4359868d02e2 0x2fc07383b50672 0x10cc1f38110812f) (w 0x13bc12087010292 0x43445e87cf0532 0x61c04b80df04f6 0x15c3ae84d30f1a)) (q (w 0x1adc0db8009009e 0x69c0da8399009a 0x19aa026c2230306 0x132c04bc63708a6) (w 0x1aac45e8113025e 0xc1cc82230192 0x69c02680db01c6 0x88c0c087ae809b))) (q (q (w 0x5264468284821b 0x88c00e812f1179 0x217c07180db0732 0x4340a487af03ae) (w 0x1afc1c9888b01b6 0x69c02687e500a6 0x294073401d8446 0xe54359404d87ae)) (q (w 0x59426586f10316 0x5400d86ed014b 0x39e08980c9017e 0x44c06480a5012d) (w 0x39c13285fd002e 0x7543c9827f009a 0x60414e829b03a2 0x19c40fe866c809b)))))))) (q (q (q (q (q (q (q (w 0xc043a140978cd6 0x29614f8413036e 0x44c09784cb0eb5 0x25c2668355014a) (w 0x14d4301856f0bde 0x18dc335867108ea 0x7410180c904fe 0x3242278670814b)) (q (w 0x43624683e881cf 0x15fa0a4c4310fd1 0xf1422f4183878a 0x666193825e8317) (w 0x20820d3c0070661 0x15920dac2c706ca 0x5a431241d181aa 0x3bc0bd41698c8a))) (q (q (w 0x7560b3876883a7 0x2070c00501c1 0x140c941fd8a7e 0x88e16285628327) (w 0x2020c1790081 0x2bc1dc40018192 0x5be0b783f8815f 0x1862120c5390ba1)) (q (w 0x14f430742498a76 0x9ee1f6841c84bf 0x1cc20fec4fd03f9 0x29c05742858a7a) (w 0xa6606f87a4815f 0x11a20adc0c902b5 0x8b40d5429d879e 0x18c4324863c8637)))) (q (q (q (w 0x4e40238154864f 0x177c0a74047827a 0x18f43648664827b 0x85a194c67b0cb2) (w 0x96412b82178462 0xcc620d82408463 0xe4e0b281510ac9 0x78646581e10f39)) (q (w 0x1622083c0d9020d 0x3243ea43958d36 0xf0606c80b08737 0x512023c047029d) (w 0x105c1db40ab8156 0x104441d8412828b 0xf9e18786ce879f 0xeb612c858d0759))) (q (q (w 0xefc1e2878b0cd5 0xd4419a846e87d3 0xfe605986e287e7 0x21ba20bc4d90481) (w 0x135a20ec7b1069a 0x1322218c22506e2 0x22dc26544438e16 0x3243ff8672889b)) (q (w 0x11460648780889f 0x2142229c0c90b65 0x91c084446f894a 0x22643e34247821e) (w 0xa0e064828288fb 0x18320d9c4eb0365 0x1364073448d837a 0x14b40eb829b0406))))) (q (q (q (q (w 0x25a26bc7e1056a 0x80c06486030bde 0x10a40eb82b50536 0xecc05544f389ae) (w 0x14c4279876f028a 0xa7c14d843706f6 0x10a40eb82b51036 0x10dc35984d7087e)) (q (w 0x80c07340ab89ae 0x64c27c8145009a 0x175426b842909b2 0x61405588530a52) (w 0x13214dc531056a 0xdfc02484f9028a 0x214c29485d50536 0xad429881850156))) (q (q (w 0x4da024c4d70852 0xe640eb852d087e 0x12435f80530fca 0x12442324049856a) (w 0x2340ff404d8302 0x6dc32a405383b6 0x24c033868d03c6 0x13435980c900a6)) (q (w 0x98c0c484ef004a 0x223c21f843b086e 0xa0a026c85f0aa2 0x12421f84290996) (w 0x11ea026c04d017e 0x1302029c1a3033a 0x19e17482eb0d76 0x232c2bd81b30f75)))) (q (q (q (w 0xd9c1ea83b88157 0x516220843c826f 0x13020d1c1bd0d79 0x19bc2ba833f0342) (w 0x32427387a90bee 0x13020ebc2df0cea 0x1e6425082e103ca 0x1a640eb847510e6)) (q (w 0x16cc2a986030bae 0x8e426c84830192 0x12a425182850d6a 0x228c43941d7894a) (w 0x1a640eb85590af2 0x120c06486030bae 0x129425486b5050a 0x17a430041d7894e))) (q (q (w 0x11dc12884a10ca6 0x1b6429341e38192 0x32432a84b90fd6 0x11ec24b86750946) (w 0x19ac1d383a903c6 0xff4338866d110a 0x75c1c0838709ba 0x1c0c3098717094a)) (q (w 0x120c06486030bae 0x75e14286b509b2 0xcd20f1c0dd0011 0x16fc0b141e586a2) (w 0x2ae0f080aa83ff 0x23fa0f0c34d0d19 0x9fc45542518906 0xfac1a4846a8537)))))) (q (q (q (q (q (w 0x2ec1258150856b 0xf8a170c00700ba 0xce20e9c0c903a6 0xba619d84b50e7a) (w 0x143404681d90111 0x105413f80630fce 0x117431b81650aca 0x32422a81d308c6)) (q (w 0x6fc25382b88113 0x31c3a1849b0752 0xbc419c86370602 0x2c044866f069a) (w 0x16f4335844b0b9a 0x11fc17280170d3e 0x120c3398243030e 0xba40ca84810042))) (q (q (w 0x942ec818910e6 0x11d406485b30e96 0x142a010c0750ce2 0x841df83a10b32) (w 0x11fc24084830ce6 0x11d4335818910e6 0x3242d985d90ce2 0x5417f876c8043)) (q (w 0x994336834d0046 0xf1c101835b0cde 0x136431b80e7098e 0x11d4289850b04fe) (w 0x13a2012c3bf0ce2 0xc042a7877d0bf6 0xd2c0c38339038e 0x8d41c281970da2)))) (q (q (q (w 0xe8438984cd09b2 0x21cc23c818d059a 0x13f433c80250902 0x1764338847500ea) (w 0x184c2f685b30e96 0x18da012c3bf0192 0xf141e4866f1176 0x961df80250ce6)) (q (w 0x1b64214832708bd 0x5243cb8415086a 0x2fc06d87fd0d0a 0x136426d82630cea) (w 0x1734142857f04ce 0x19ac338844b0bfe 0x44c21640898192 0x5ec063875b0d0a))) (q (q (w 0x16f42aa866b0c6e 0x52622a80c90d3e 0xa5c33a81cf079d 0x80c0528049012e) (w 0x8f4132827d10fa 0x296338847504c6 0xc0415d877d10d9 0x8c3fe86850672)) (q (w 0x19bc1a680a5017e 0x224339829b0292 0x1d2c2f68021004a 0x1a7c2d986130b7a) (w 0x1d4064867108ea 0x75a010c66b0012 0x127c14a86730792 0xce40ea83010c8a))))) (q (q (q (q (w 0x1d406d80230c6e 0x155432f81bd069a 0x3242d9874b0d3e 0x19140bb86da804b) (w 0x44c0ad81150cda 0x941328203106e 0x19bc00e865f0192 0x13429640258cd6)) (q (w 0x5e420481df0cea 0x23c25184a502ee 0x1d2c0fa849f0126 0xc040de85b30caa) (w 0x940c480170ee2 0x1d4064866f069a 0x19ca012c01d0cbe 0xefc1f484150156))) (q (q (w 0x19d423186ad0622 0x129425c81650646 0x7d424f8093011e 0x5c3b886550602) (w 0x197c0de80750312 0x16cc3a5844b0b9a 0x13640c140178192 0x1363ce85270ce6)) (q (w 0xf1c339829b0c6d 0x109c064845f0316 0x105418f8311086a 0x128c2528675009a) (w 0x1912026c301093e 0x19b408981150fea 0x994101815b106e 0x13419c88930046)))) (q (q (q (w 0x17fc2e6865f037a 0x742d9874b0896 0x7403a80170192 0x1f8c0ad866c802f) (w 0x1e3410188370226 0x5c1a583330d72 0x9400e865f0192 0x5e004866b0042)) (q (w 0x1bf40de86930c49 0x197c010c0c90b66 0x4bc0b481c4804b 0x1b62026c6250226) (w 0x11fc22f883109be 0x173430a83a50746 0x10541af80c90896 0x213c21581688113))) (q (q (w 0x103c03683f70112 0x1d0c1aa81b9037e 0x80c18084cd01ce 0x1894026872d079e) (w 0x184c2f684e30aaa 0x7433884750192 0x1363358017004a 0x84c04f80cd02c5)) (q (w 0x1c4c11a806d10ba 0x13404b866d06b6 0x15542e385ed08ea 0x7433884e30c26) (w 0x2400580c9049e 0x5c01282870c4a 0x1ee429240258cd6 0xc0028024809b))))))) (q (q (q (q (q (q (w 0x2241ec879e8113 0x98c18d8260812f 0x34204fc0e30a66 0xc840c388db10d6) (w 0x9e413e85090612 0x8419d809f103e 0x32432f86af09e2 0xf741df80970cde)) (q (w 0x14012879f07a6 0x207c31240218006 0x1abc184833b0682 0x3240108087065e) (w 0xefc07180970cde 0x14012879f07a6 0xf843cf40218006 0x25c010817b0112))) (q (q (w 0x1ae418e881e8043 0xac03a82db0d8a 0x21e06d882302ca 0x21204bc27711ed) (w 0x1ae405c81090722 0x1f9c03181d9011a 0x2e416b83f0810b 0x65401787d9004e)) (q (w 0x159404b8085030e 0x213c03a802b010e 0x9e06d802102ca 0xbe16b803105fd) (w 0x5ea018c0e30a65 0x1f8415e4027804e 0xd3c23840858a56 0x132c1ed816902ca)))) (q (q (q (w 0x21e26580df0aca 0x59416383eb117d 0x25e0b484cb0aca 0x8842a2847d0285) (w 0x1e8c2b2409f8406 0x2540828260814b 0x894052875f065a 0x10406b834d02ca)) (q (w 0x346265856502d2 0x27c05887270271 0x2541ad8103020a 0xcb41ba86730cda) (w 0x1d7c1f283ed066a 0x19ac0b280a5012e 0x10406b834d010e 0x132c2b285f30cea))) (q (q (w 0x344338841502d2 0x5a42b284cb1192 0x17c3af8470812b 0x5c03980410122) (w 0x15940b2834d012a 0x5e04381690996 0x1c92043c3510d49 0x63c297409588ea)) (q (w 0x68c0fb81f902fe 0xf642384097837a 0x2960bb841c813f 0x98a058c5470ab5) (w 0x32435340d181be 0x36e180877a81af 0x6dc20887a1053d 0x12943be849d0602))))) (q (q (q (q (w 0x21cc25b865481c7 0x1472081c5b30bb2 0x6f408d410589b6 0x81410580968237) (w 0x25e29a811b0b06 0xcaa08dc8290ce1 0x45439441398ff6 0x185430f86ed0c2a)) (q (w 0x52606286368287 0x19c20adc429081d 0x41433a418b8e2a 0x5941ed88b4832b) (w 0x6e62b284cb02d2 0x6fe26a84d90a39 0xd543b180170ca5 0x6e433583bf037e))) (q (q (w 0x165c10186030e06 0x17cc33a82a9022a 0x159432284cb02d2 0x5a40b280870192) (w 0x21a0dcc5650996 0x12bc336408787da 0x5a42f986750372 0x32432285650996)) (q (w 0x182c30484c48373 0x6fe064844b0b2e 0x21c0cac1950ce5 0x1bbc38b85cb0cda) (w 0x19c422586130c12 0x17cc33a82a902ca 0x19142b284cb02d2 0x5a2043c1b90192)))) (q (q (q (w 0x6e60b28565089a 0x15940b481651169 0x4401f85a4838b 0x34c1d5881705f6) (w 0x136428c88a90ca6 0x13fa008c0c906aa 0xaac00887230912 0x182438b84010ea2)) (q (w 0x184c1ab86990bc2 0x197c30586030896 0x19140438117083e 0x19d418983f30cda) (w 0x19cc2f9875f0d0e 0xefc1f283db0cd6 0x132c0b48165038a 0x4606481b90aca))) (q (q (w 0x14da043c0870cbd 0x324303820d03d6 0x7161b686708373 0x19c20e3c21b0ce1) (w 0x134433841cf89a6 0x75626a867083a7 0x8aa0ebc6cb0ce1 0x130c1bd41f78986)) (q (w 0x82e2758670840b 0x19c2109c0c909fd 0xdac338421b86ce 0x8ae26183788443) (w 0x19c211ac4c306f9 0xdc4338423d86e6 0x98626786708487 0x12ea132c0c9097d)))))) (q (q (q (q (q (w 0x32429042778192 0x9f606484bc84f3 0x117214dc0c908c1 0x32428f42b98192) (w 0xaf627686708577 0x19c2113c2270ce1 0x1d843384225844a 0xb6e261874c85af)) (q (w 0x1f0a172c0c90755 0xe7433842e98986 0xbc63c6867085d7 0x1fda11dc0c90475) (w 0x1ac433842fb8986 0xc7e26186a08637 0x1562190c82b0ce1 0x32423f43278192))) (q (q (w 0xcbe4428670865b 0x165a137c0c904dd 0x1d4c338434f8192 0xd9e064849886bf) (w 0x19c21b5c8cb0ce1 0x32418a436d8af6 0x5be064816e862b 0x1a021b8c0c90ec9)) (q (w 0x1f7c33843738192 0x3e606480f886eb 0x19c21acc4c306b1 0x9cc338427b84f6) (w 0xde6064852e84e7 0x182a1bdc5810ce1 0x130c20c437d8192 0xe1e38c867086ff)))) (q (q (q (w 0x10b201ec0c90079 0x3240d443918192 0x7600e86708353 0x161214ec29d0ce1) (w 0x130c07343998986 0xe7626187ca81cf 0xf3a1d0c4c309f1 0x32441b43a38986)) (q (w 0xeae06486c6874b 0xca20d9c1b30ce1 0x10c433843298192 0x19e06480668767) (w 0x12320a2c1450ce1 0x2ac33843c78192 0x4de09b86708157 0x25a081c0c90205))) (q (q (w 0x130c09c40978192 0x32606481428273 0x19c20a1c2810ce1 0x79446440118022) (w 0xaa41b3829083cb 0x22ba08cc119083e 0x21ca140c45308ea 0x23fc32842918906)) (q (w 0xd9e47f86528553 0x17021e4c20d0749 0x76415f43cf8226 0x194041883883b3) (w 0x50a15fc0350916 0x5dc45c43dd87da 0xf9641e846c87c7 0xfa60ba88c5114e))))) (q (q (q (q (w 0x173a1f5c3db08d9 0xfc631283ed80da 0x2215cc33d0571 0x6e40ff43f38036) (w 0x106621f817a8813 0x2343bf82fd076d 0x17c420c84ca85fb 0x5ac33d441982d2)) (q (w 0x10642b2441d8c8e 0x56e0ad81d08833 0x46c13980a706bd 0x2fc0ae40a78642) (w 0x9ce29184e283a3 0x1d42190c7550ce9 0x7ec1f644278886 0x10b63f8884e87db))) (q (q (w 0x10c600e83590469 0xce221bc5690751 0x19ba21dc0730d72 0x11060cb843d8002) (w 0xd3435c834b071a 0x2a43f8879f0672 0x7ba221c3b10f3e 0x18dc312816d00da)) (q (w 0x37c05f844302db 0x100e09184028887 0x5b2225c6110c6d 0x1a520b6c0bf01be) (w 0x1e7c40844038806 0x100c32f444d8762 0x117615083550cda 0x117e0b2847102f5)))) (q (q (q (w 0xc3c180833308ba 0x37c1d880bf00aa 0x15c221844d04b6 0x19ba12dc443089a) (w 0xe641c5800108d2 0x432226c79f05d2 0x436287851304c2 0x43421e83e30505)) (q (w 0x113400e821b0596 0xc3c199845f0f3e 0xec405480bf0616 0x96c0b6844301be) (w 0x2a41d8879f0012 0x96e1e8846882db 0xf460b680a90049 0x213c19c834b0fc5))) (q (q (w 0x5c09688c7085a 0xf8e0b28003061e 0x532220c0030881 0x1102221c04b00aa) (w 0xb1c1c6816508da 0xf8c40a885906ee 0x11062df862887c7 0x5cc02e83cf0299)) (q (w 0xe3c21882830882 0xf8c05f885906ee 0x2a40b683d10f92 0xc3c21d80c88507) (w 0x1176001843c889b 0x11741f7827f0219 0x4b41f384110856 0xf8c05f8221089a)))))))))) (q (q (q (q (w 0x5b405484310f92 0x4361e88283061e 0xe2c218c7bf0b81 0x2fc086822b089b) (w 0xa0c18787c907c6 0x4360b680a907a2 0x19ac166835504e5 0x4341da80bf02db)) (q (w 0x8ae0b98788821b 0xa0e1a6817908e5 0x178419d81e1089d 0x5942e043d1848a) (w 0x230c3f1846d0226 0xd2619983490de6 0xce4202830911b1 0x8c07480bf0692))) (q (q (w 0x43405480ed0036 0x113e47f86208693 0x1cb40e1818503ed 0x17943174185873a) (w 0x16fc0e1c16100da 0xc8432f41f78d1a 0x11761a4884e8643 0x118632d83c51095)) (q (w 0x16f42c783a904ae 0x65c13384e30d22 0xe241c7838d0222 0x4461aa86b90696) (w 0xe261c4838f0b75 0x16ec21bc3bf086d 0x5943358355017e 0x2a407680e9002a)))) (q (q (w 0x61c0d8802e88c7 0x118c05b80f7005f 0x1a40ed83890596 0xce404680930612) (w 0x594329845d0222 0xc074866b017e 0x3b400d8023002a 0x44608683490152)) (q (w 0x76c16580b7005d 0x234049830900d2 0xe3c07b86b90672 0x6c00a80230006) (w 0x5f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136351723864161),(6,1188999232510689289),(8,10469916705),(11,12282200097),(14,12550856818),(15,118761685377159),(16,16711606407),(18,117660026290314),(19,123157584338977),(20,202318260568112),(23,542281513947628469447954669703),(24,118211594346631),(30,18136064244229308351201298),(32,123706937647249),(35,544759510679549847462585991314),(36,1139534413333717165),(38,7674615729923577430152),(41,196819158507561),(51,26901551294266455890206734),(64,71334740848004539675189385),(66,9335151500564874297500),(67,12483526689),(68,14362796167),(74,8389550122),(75,8389091383),(78,34457559077345613054541847),(79,1121520016703488160),(80,8264825971336519401494),(81,116560246309013),(82,123709487816849),(83,986406528377864306),(85,1139547609688113266),(87,118761685672083),(88,145686498721798),(90,64383048328715367900954771),(100,837755302261817366),(104,968375087236694169),(106,1139531116342124698),(107,66527433523256),(109,916185044347752589130461569051),(112,118210050842771),(113,114861309292490270379581538),(115,7785570354),(116,117659959230615),(117,202317388062793),(120,130869503854043088608698382),(124,50031738748950),(128,202327051796560),(129,63229233807398),(130,68727597850684),(131,64986551913254707258335368),(134,14161469591),(136,986405980299517985),(140,114860719424487787185266717),(141,120410953105522),(142,9335038907827155951770),(143,213858702778378),(146,76471457997153916479946886),(154,8117553796211801292946),(155,968391028141899890),(156,9335169497371130560627),(157,1414190210337841178),(158,623988277582909994478114914452),(161,1121515066619011186),(162,1139527816330846322),(164,10200997911),(171,856757874586225719177231654945),(172,62871558931738411075223692),(173,1139531116342100001),(174,157232310468630),(175,157232310468622),(176,157232310435854),(177,157231907782670),(180,10470162465),(182,117661905772566),(183,53332421566489),(184,123155504037921),(189,15033630753),(191,222104838832168),(193,1693419988130209879),(194,6899902023371748098163),(197,139104932479090),(199,27179237391),(201,102816619348115),(202,138555109040188),(203,136905573990600),(204,1121499123901980838),(205,123709622509772),(207,202318528774192),(209,166030215667760),(210,11879637126),(211,1139531114798833811),(212,4612122917624860860448),(213,136905573728423),(217,1139547609419292786),(218,1139531116678127770),(220,4243016879569526505487),(221,1837521980254511180),(223,37783175028475312430604314),(225,86447493910021465633456150),(226,120410953375858),(227,100617462112370),(229,12765664863547799822362),(231,16376021106),(232,157240296472602),(233,16376283250),(234,134154512908402),(235,842271545871089778),(236,1135011022429913265),(240,15101206577),(241,968358042658816138),(242,123709756219537),(247,2147663886),(251,1134986276303536150),(254,100614307520609),(255,1745010702),(256,139104932741234),(258,981901281160478835),(261,139104933027954),(265,1693419988130267224),(267,34456525938062699905761286),(268,1121520013012082833),(269,118211795902578),(271,9596829718),(272,120410819158130),(273,118210990121095),(274,100617327632498),(275,102816350888050),(277,66496713050082214595928203),(278,134704335896755),(280,6287829244992428595538186706436102),(282,981902380672106611),(285,7707625170669437038695704552898632),(286,120410684416114),(288,8389558364),(289,118211661160562),(290,413),(291,7969808679346279465096),(292,563003285641101341),(296,196820702486583),(297,11437499272096421175334),(298,10552519497145680920598),(301,68010158000120707809853582),(302,138548934877277),(303,8120827952),(304,134704335839346),(306,202317387923504),(308,2312338313090069833496874815930374),(311,4464580488031405129753),(313,47834259308566),(314,4427475311459307946008),(315,202317388120144),(316,1711436585126035516),(317,5050877131128139576123015499538546),(318,202317388120112),(320,7718404138),(321,1013430876934185105),(322,8120893496),(326,1414268833942962226),(328,196820702486566),(330,136904298438801),(332,136903627563161),(333,1585320401323032608),(334,1139534415548579954),(338,950361788171845811),(340,13208706526370006368314),(346,1013430875927609497),(348,1585320401323098189),(349,1711436585662906428),(350,136905641074802),(351,68007981018575742002372745),(353,6863013036624933077107),(361,1837515931799576582),(363,986406529451376754),(365,1103499570611110003),(368,4462655047742850250367179798225035),(370,48384350666807),(372,8043753311868605218931),(373,9335020892325443477618),(375,9334894775043940892811),(376,14295646322),(381,981903480452620403),(382,4361238062473167932601977978077324),(394,436899196801646618),(397,14564368498),(398,7564079388915934544008),(399,1121516168412733555),(400,138550948626493),(403,7626493056676983223126425174900808),(404,67707889516604967598424096),(405,139104597016748),(406,7718092838),(407,134155117191282),(408,68727262158939),(410,123709890977992),(417,3542153209056254820368),(418,53332488618016),(420,1013430327044628631),(423,32989308665882),(424,123708548259985),(425,123159598211216),(428,986405978688807027),(431,986406526230118514),(432,65289853522512868277403784),(433,7933036811478073745546),(435,196824796127336),(437,1139547609687883890),(438,1139547609419415666),(440,517946946456313882),(441,4575337528513553694752),(442,120408805367922),(444,3691331598),(445,7969961829223615610994),(446,50583642456090),(447,9298280530967361290355),(451,1139547610493419634),(456,66194370657973198062354454),(457,8265132240304329556001),(458,64987289796530653948436616),(459,66497856896837421186105483),(460,9187460449436949430387),(461,353),(462,6899902032168378056819),(464,1103501769634365555),(465,8080637785666051260531),(466,3959832602),(467,1540279456911474758),(468,1540279456911474710),(469,50031738748942),(470,26297162157928486757777430),(473,118209782112370),(478,8265123232005697019962),(480,64987511238522682488291475),(481,563003285104230429),(483,4027015194),(484,63225878470682),(487,10402136086),(488,16644841681),(489,136903762043084),(491,100617260548230),(494,1121520014421336178),(497,529902114956862325389020717089),(498,123709554950301),(499,120409946300555),(500,15100780697),(501,1013430876867133593),(502,450577),(504,9664127024),(505,83022926962826),(506,222104838873128),(508,56826413324833400894414988),(509,111829881506892948152139803),(510,1558296054712647754),(511,1558296054712647706),(512,1558296054712582170),(513,3357676757270472687638),(516,517946396431826966),(523,16442695772),(524,139103053250593),(526,1008926173768138785),(528,53332220182560),(531,8389361724),(534,1008886590477484065),(535,66196547657538609962229900),(536,990912328101003286),(539,119302850756630),(540,842273747645841542),(541,954874184965693579),(542,136354475729030),(544,981886983012089878),(545,8117481711128026448011),(547,534854175943384603354314457224),(549,10201727009),(550,8080633287017446506518),(551,13208688491080775958544),(552,517964540790104090),(553,424),(559,118761215688737),(560,9150593966938000121895),(563,420),(567,202318528970832),(574,119859250954267),(581,123709890822301),(583,136355079970966),(586,1558296054712647739),(597,1657393389329195085),(598,1540297598853333017),(600,32438948806682),(601,9335174017465378832498),(612,416),(613,10470228001),(625,428),(626,36272091640008665385730100),(631,1368201),(634,139104932561077),(635,30790016974870),(640,206716307144760),(641,12214525975),(642,8117553798961654112390),(648,1121523865061097589),(653,121510196502728),(665,118211594076295),(672,63779392733266),(673,534855084408654759800486330503),(676,213308745809960),(677,222652312666118),(678,224851335921670),(682,3514655),(683,3547451),(686,3350797),(687,3514641),(688,3547409),(690,15033663521),(694,1121530462063755417),(695,3547423),(696,2103172047373022330904),(697,218256548134952),(699,3173218324833016274950),(700,222656742391880),(703,206716307144792),(705,3547439),(709,3449143),(711,3547447),(712,10201341985),(713,100065222123536),(714,3383611),(718,136355885244595),(719,1288077325875019802),(720,172635338793019),(721,563003285842886688),(723,563003285842821152),(724,1013428677374484683),(725,224306009833544),(726,6577274922),(727,9150593984536695742522),(730,139103053611165),(731,123709823385745),(732,1013428127618302105),(734,3514711),(736,2147696662),(737,53332488683552),(738,65288525127252131567476872),(739,3514715),(740,191870416814152),(745,986403780672577675),(747,3449191),(748,3481959),(749,3416427),(750,1288061931168702486),(754,8389263408),(755,12765709902292852490266),(759,3449203),(761,139103321661585),(768,1523755),(770,13208990287238169116742),(779,8389460048),(788,10552519497144875614230),(793,117659959230487),(797,9150566928848098377817),(800,57128644878783260614418486),(807,1135030266030686301),(814,1013428126947156118),(816,2066283061724913516558),(819,111060204527687),(820,1135026965348057115),(827,139104932864209),(831,9298276025712023183453),(835,123709286916241),(836,11585690321747621150840),(838,1179697),(839,14832836817),(840,432),(843,103366643605651),(845,119311441690777),(846,118211795427475),(849,1585320401054203921),(852,123709555318944),(857,15101231313),(858,8121122904),(860,14228791441),(862,166029947174954),(864,3221569574),(870,65289410557456870878118033),(874,1360189351711260686),(875,88521223381088),(876,121504357154906),(879,1139547609016713330),(880,103912171069467),(882,8265132239754171080737),(884,76170591763467142023053466),(885,120407060603014),(887,3416379),(888,8264934056631018258465),(891,139103321718937),(892,139103322218696),(893,139102919434394),(894,3481903),(895,1396217593001721878),(897,3449175),(899,139103053766856),(900,9150593984536427307062),(901,3416445),(902,1396214294466838550),(903,213310893555784),(904,103366643826827),(907,3416411),(910,120960977617035),(911,196820702117926),(912,1008926173768187931),(915,842274297670213779),(917,6494024117452704669832),(918,102816283836554),(919,65289669010057027776749704),(922,118211594494102),(924,234210822807764998),(925,166030215528462),(928,100065222246415),(931,1139531116342493384),(939,118761685852310),(940,123709488177302),(941,1288077324331466777),(945,1540279456911474743),(947,118211728736455),(953,1044953869195321459),(955,4612231007314721300512),(956,1013428127954157718),(958,199019994038346),(970,172629432950834),(971,139104597278924),(972,196820702347334),(975,118761685704839),(981,1842020077893926918),(982,15090724729618744590346),(983,103366643826860),(985,968375087236694151),(986,1288115261442547737),(987,128107534418070),(992,118761684885527),(994,118207567044679),(1000,121510733349021),(1001,1360118426768850985),(1004,65288746528717261354746001),(1005,1135011021960085660),(1006,139100905865373),(1009,986403230916870298),(1013,544988887400505424),(1014,139104932790485),(1015,1139547609419579592),(1017,1139547609688015048),(1020,4239479217460481894408915371786376),(1026,4482848325663525781442146834940040),(1027,66800715464475091397607563),(1031,4612231018311045414952),(1034,981904030141407378),(1039,968388282651123847),(1042,1135011021960126620),(1043,7674566196924947456136),(1048,234211372496470026),(1056,128107467563142),(1057,119311374540934),(1061,123157516910631),(1063,15033565217),(1067,14094319730),(1068,995415378779332754),(1069,65289410570967669760229511),(1070,190221619183627),(1075,199018853187643),(1076,981896331680506002),(1080,12765664862997775466522),(1083,199028516864042),(1084,8154447287659701821638),(1085,102266795638827),(1088,8043694750228364476572),(1089,1098998170208862322),(1104,1396163716999208998),(1114,123709554950289),(1120,136904298406033),(1123,1013430323420307609),(1128,139104932503731),(1129,114362498007115),(1133,1135026959375073312),(1139,846779545893945483),(1140,1179663),(1141,3099395317540994605066),(1145,66498483964537087903039633),(1150,9664471121),(1151,196820299743287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563650,get4 s2563650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1a604685c50125 0xccc1a583cf0fc5 0x3dc21b806881ef 0x19ac1aa80bf005e) (w 0x3b400d801501d2 0xbe088810d0152 0x20943ed81df011d 0x19ba034c2a1053e)) (q (w 0x1a60348689078a 0xf142d785dd0c99 0x1e5c2ce866f0e5a 0x155c2aa804d00d2) (w 0x138c2de83a90d22 0x19d2034c66b06aa 0x178408084570482 0x12040c5866f048a))) (q (q (w 0x144c26c82db04c2 0x16f41d480690a1e 0x102c202830909c6 0xc33583550672) (w 0xccc22686b880d3 0x3f407d817300d2 0x5407480bf005e 0x2a4076801b0046)) (q (w 0xbe088810d0692 0x1a340f783f10e81 0x43405f8111005e 0x15540b281c2805f) (w 0xd4c271846d03c2 0xc443cb83390676 0x8c00180bf0592 0x205408680ed0036)))) (q (q (q (w 0xbc1bb838d10b2 0x118412c40238152 0x16f42c783a90e12 0xbc427186910406) (w 0xa0c163866b032e 0xddc11a838d0046 0x3a4017881510b2 0x4340548355017e)) (q (w 0xbe42580a08047 0x5ea034c4150689 0x2a41f940a183c6 0xbc034843081d3) (w 0x1ae400480dd02e2 0x2fc07483390676 0xed41b2810d0152 0x1444316402f8046))) (q (q (w 0x11d414884810a82 0x119c2eb83ed089e 0x163c0c886ff0322 0x1d040f740698d22) (w 0x10ec034865281d3 0x4341aa80bf005e 0x7141b283b50762 0x5c4074402f8046)) (q (w 0x2fc00480dd00d2 0xc3c1d880a906aa 0x8c0e2810d005e 0x8340c8825881d3) (w 0x5417f84810552 0x163c2eb81850012 0x1ae434884670ca6 0xec405480bf01d2))))) (q (q (q (q (w 0xc24165840b076a 0x434017830f06ca 0x1942017c023038a 0x952074c6570806) (w 0xce2076c6290456 0x8ac221804506a6 0x6e41de4045829a 0x11f420e816307fe)) (q (w 0x3b40b28653008a 0xdf4241867e808b 0x19941548797032e 0x58c32981b90cc6) (w 0x171c2eb80450226 0x39427184670aaa 0xbec1aa80bf0006 0xe3c16480a90742))) (q (q (w 0xec41da82e90716 0x1160868023005e 0x2a402280a10045 0x10842d3863a81ef) (w 0xca43cb81970cd2 0x37419c833b0b82 0x3dc00480bf0036 0xe8417d80450622)) (q (w 0xba41c582c90152 0x8c01783b1076a 0x44c0c24045821a 0x43405480bf0b82) (w 0x8c05480a1008a 0x44c02b839c8143 0x1e5c32740f78b82 0x3dc19c833b0536)))) (q (q (q (w 0x170412285cd0e42 0x189207bc1ef00d6 0x44c03680f70456 0x39437285c103de) (w 0xe2c02280a10006 0xba41d082c9071e 0xec408680a9017e 0x116011802f076a)) (q (w 0x1b403885930461 0x163c14380390e82 0x28634885c103de 0x39405f812b0456) (w 0x114054810d0006 0x9843cb882481ef 0x3f402a82a081fb 0xb2c4408035011e))) (q (q (w 0x10ec18580570096 0x3dc05086b900e6 0x11410d802f017e 0xc0728023076a) (w 0x1c4202ac0a9021a 0x86c05180bd0496 0x7dc47e866e80af 0x28e0958397056e)) (q (w 0x15c05186b9104d 0x2fc02a80f301ea 0x39401180450436 0x156054810d0006) (w 0x1740b981590a35 0x15e35c80730876 0x282051c21b0142 0x28c222830b0876)))))) (q (q (q (q (q (w 0x86c01780bf00aa 0x39401183b5008a 0x156054810d0006 0x170423e80570881) (w 0x3d441340578436 0x11f4076862901e6 0x138c2e085550226 0x1ae422040a3817e)) (q (w 0x15402b80a30436 0xed4022802f017e 0x43400180e50046 0x56416540558152) (w 0x1cc21d830b0096 0x594427804b8d72 0x2a400180e500aa 0x11410d83b5021a))) (q (q (w 0x3740b840558046 0x2fc22040578012 0x8c02a8057005e 0x9a412b40a38152) (w 0x1b40c8861d04b2 0x7bc2c7803b0e82 0x2c06e86910b82 0x15c05182870012)) (q (w 0x15408680a9017e 0xa7a02bc023008a 0x196407483fd0c82 0xa2c10b40a38cae) (w 0x64435e825904ae 0x163c089803b0146 0x17040f785c70b06 0x2c1aa84e30d22)))) (q (q (q (w 0xc44191808f03ea 0x6c40f804d0602 0xbc08680bf002a 0x86c02b86b900aa) (w 0x2a40048023008a 0x54004400b80aa 0x2a419c8311063a 0x1ae402a802f076a)) (q (w 0x8c022821b00ae 0x10b2017c00b02ca 0x2c054802f0036 0xd94359825a8017) (w 0xce42d483108037 0x7bc0348740805f 0x86c1c5846d02ca 0x6c017834d0d66))) (q (q (w 0x2a405f83f306aa 0x8c1da83b1021a 0x284064402f8016 0x87c00d4045840a) (w 0x5d41c580450037 0x11c4234816502f2 0x3941da80bf07a2 0x2a4086802f0006)) (q (w 0x11601183b10016 0xed400580bf0035 0x1eba00dc0230762 0x17040c0847d0582) (w 0xf741b682610926 0x144c00d820504f6 0x5d407d838b0ada 0x2fc238846902ca))))) (q (q (q (q (w 0x434017800301ca 0x8c1d8800b0152 0x3ec236401b808a 0xd9410d838b0732) (w 0xec4022801b0d66 0xc072800b0046 0x2e054810d005e 0x6e030880702a1)) (q (w 0x16a011c3af1085 0x155403e815f0282 0x16ac2ae84e30abe 0xe0c13284a9094e) (w 0x32017c1fb00ce 0x1fc00980990162 0x3c40f8816102be 0x17ac2c1856f0ac2))) (q (q (w 0x7ec351829b005e 0x11d42d6400d8736 0xbe12187348027 0x8ea022c3690169) (w 0x136c198404d867a 0x156339866d0cea 0x10404982bf0121 0x49c0924041869a)) (q (w 0xee202bc007000a 0x90c1e0405b81b2 0x19e06e853280c3 0x1894337806d0019) (w 0x71c042828c801b 0x1bbc1eb8203045a 0x43400e80030992 0x1eaa034c12d080e)))) (q (q (q (w 0x1eb421d816d001e 0xcf41a081bb0c4a 0x138c1a285c30aaa 0x105420982210072) (w 0xc3c16b866b0822 0xc84213407d8cde 0x115421584290db2 0xc3c208841507ee)) (q (w 0xbcc046407f803a 0x10b435c83e700ba 0x213c2c8801107c6 0x1fc337807d02ca) (w 0x88416b80070006 0x197a03ec30f0826 0x44c2148321069e 0x74003812d026a))) (q (q (w 0x1f403488570406 0x41d2866480ff 0x80c03f84490402 0xc16282c710ae) (w 0x1c09681350226 0x1fe00e807d00d2 0x165430482bb0ce9 0x1364101865f051e)) (q (w 0x105408981d310ae 0x1d1c1908007026a 0x74034830f00fe 0x197a034c07d025a) (w 0x1f60898321078e 0xc209800b0585 0x1fe034830f000e 0x4b403f407d80fa))))))) (q (q (q (q (q (q (w 0x1ac03986d4810b 0x1f6042807c811f 0x189400683410cdd 0x10f2006c039109e) (w 0x10ec16a802306fe 0xcd2042c003001a 0xd9404240938eb2 0x10442e9800b0126)) (q (w 0x1f41ac8133061e 0xf4c21e407d80d2 0x2c08e84290776 0x174c37d81b50822) (w 0xc3c00183590266 0x1fc042c07d00d2 0x1c00182c280ff 0x1034005808500d2))) (q (q (w 0x15540e84099861e 0x26420c84e30586 0xc03f8113025a 0x21403e8069000e) (w 0x197c1b8865280d3 0xc3c212841080fb 0x19ac281827280ff 0x10441aa800b0126)) (q (w 0x1acc19c82cd0826 0x34034830f00fe 0x210c3478338801b 0x216187841280ff) (w 0x65204cc30f0821 0x10ec011837f0642 0x2641c587d10e0e 0x214006830f0006)))) (q (q (q (w 0x19d43b982408143 0x8c1bf848f082a 0x10443f187070672 0x21400580a106b2) (w 0xe8a042c30f0006 0x214163843b05aa 0x216006830f000e 0x1fc45a88270dd1)) (q (w 0xbcc16286b90822 0x10ec16b800305ba 0x3404284130442 0x18cc13940a1861e) (w 0x2a633581730147 0x2a422483510145 0x1a433583550142 0xb7416282cd0822))) (q (q (w 0x88421d82d70006 0xc3c00680850826 0x16f438483a68143 0xd5413984e301a6) (w 0xb5c20982cd0cd6 0x2841c384110852 0x88403f843b1082 0x21416b84130822)) (q (w 0x1a41878003001a 0x1c001842c801b 0x231c2254003801a 0xc0b2800d00e6) (w 0xe006807302d2 0x1a4335850303dd 0x1ce006800300d6 0x1cc209800b0125))))) (q (q (q (q (w 0x212a03fc30f0132 0xe741df808f0b86 0x13c00383370776 0x104420a86910b06) (w 0x1fc001800d00d2 0x104c005830f05ae 0x1702001c073061e 0x44c053866b0a06)) (q (w 0x3603480030266 0x16b42d884a7060d 0x21ec328854d10ce 0x176c06980cd08ea) (w 0x1a432940738992 0x1214169832c80ff 0xf2415481910a9a 0x1cc03f80cb010b))) (q (q (w 0x15542eb815f001e 0x3427184670b82 0x4cc089803907ee 0x42006c0690006) (w 0x3e001800d025a 0x188c31a81e50cc9 0x190c036816702d6 0x19ac069840903fe)) (q (w 0x1a4089800d0ca6 0xc099800f025a 0x2141078258801b 0x163c0ff80710322) (w 0x1ce23385d70d22 0x1cc06580cf0109 0x119c2eb800d073e 0x1a401c8653001e)))) (q (q (q (w 0xe00181330226 0x3614287c50e3d 0x3e153813b04f1 0xe61c381b30f6d) (w 0x152a034c1030501 0x48c32f40738182 0xac123407f8cda 0xd841dc408581ba)) (q (w 0x2fc12b408f888e 0x216a006c191001a 0x112a049c3df01ba 0xb643974099814a) (w 0x19403182cb030e 0x7e00f808c8143 0x122a051c1650a85 0x28c42784730446))) (q (q (w 0xb400f40a382ca 0x5ec22584730916 0x24a00fc1650146 0xb6239848b028e) (w 0x43c08480b90141 0xb4427802b010a 0x59400f845f01ba 0x374015808e803f)) (q (w 0x59400f84cb02d2 0x1d4046401f800a 0x1a6c03281650056 0x7c1ed884f0aca) (w 0xb604c84ca803f 0x11b200fc01f02f6 0x213c0b483db0916 0x7c17c81650896)))))) (q (q (q (q (q (w 0x5ec3bc868680eb 0x6400a80750056 0x2e43594015803e 0xf6c06e8109003e) (w 0x23c00a8165005a 0x59401680dd07b6 0x1ae2002c015000a 0x37408480198172)) (q (w 0x15940bd801502ca 0x5600f8005109e 0x213c00a83d50d71 0x1600f800502f6) (w 0x2200ac5650a0a 0xae002801f8006 0x2cc3e8869b0d99 0x54219802b01b2))) (q (q (w 0x56427856502f6 0xdbc094815b0ce9 0x7e002801f0aca 0x8ac0a880b703b1) (w 0xbb443c802b80ba 0xb2c01a808d0116 0x144186842f0d36 0x15940bd816500ba)) (q (w 0xe5203ac515109e 0x21621987d1006a 0x2140a7823f0279 0x24059836f0782) (w 0x5ec002816500ea 0x1bac28a884f0aca 0x142b28015003e 0x7e0028008802b)))) (q (q (q (w 0x54215816507d5 0xb841c7871c80eb 0x1d4225805d029a 0x594215801f025a) (w 0x7940b4401f802a 0x5400f80758996 0x132c1ed805a803f 0x4a4207405b86de)) (q (w 0x7c1b7805b0856 0x6bc01b4015802a 0xf9200fc08d0122 0x29426540378336) (w 0x216241861680b7 0x964117819d04e9 0x754101822909ee 0x3c0428673057a))) (q (q (w 0x1a44377870b0b1e 0x37c20d86530992 0x4dc34e8675017e 0x159419d82eb0436) (w 0x1ae4077866d0cbe 0x5ec00a807f0cde 0xdfc023400f909e 0x19d420d81bf0546)) (q (w 0x197c0b287ed0d3a 0x15940bd80b90cda 0x21600a807f0cde 0xe5202ac0550cdd) (w 0x16d402381550106 0x403e82a300aa 0x19bc03f800f010a 0xd2c00a800502ca))))) (q (q (q (q (w 0x1a6c2b286b90172 0x3e0bd884f068e 0xd3422583e902d1 0x2c1db400f801e) (w 0x1f63ac82d500ab 0x5a41ed84730916 0x20e0b2844b109e 0x11cc03e848b010d)) (q (w 0xf5a03ec00f02ca 0x343294085815e 0x2cc0858267010a 0x140b2842d01b2) (w 0x175c348858f0aca 0xee2006c67308ce 0x644129808f8486 0x214085865304ce))) (q (q (w 0x140b280d90166 0x37c2d083d6810b 0x2440fa81a30ca6 0x34042800900ba) (w 0x1a4437785830b1e 0x20c00281650992 0x19b432f8565001e 0x342006c07d002a)) (q (w 0x23fc14886530312 0x15fc13384d903a6 0x17fc2eb8483050a 0x19cc1df824508ce) (w 0x171c24a407d801a 0x2b40a684e3082a 0x8c02580090166 0xb2c032807d06aa)))) (q (q (q (w 0xf7c2b2865f0cda 0x59400683db07aa 0x3c0418015000a 0x3402d817a801b) (w 0x16e2006c00f0106 0x105c0cb402382ca 0x209c01a85b50cea 0x213c2b2817b02ca)) (q (w 0x364047405b882a 0xf84002805b0012 0x16e0b2809f02f6 0x159418f85b506fd) (w 0x59404f817b07c2 0x2b4479405b80b6 0x2cc34e83b90596 0xb34302407d81b2))) (q (q (w 0x20e1dc83bb0742 0x11c12687dd03b1 0x20c07f80f50ada 0xcc23a84670bae) (w 0x10b402e88270122 0x1418f807d0012 0x5ec1f0884f0aca 0x340b2809f00b6)) (q (w 0xb2a023c015001e 0x21a40ee80b90102 0x764015818702aa 0x209c0488033006a) (w 0x594004842d00ba 0xae427856502f6 0xac06c802f00f9 0x16c02380ab0286)))))))) (q (q (q (q (q (q (q (w 0x213c2b28015000a 0x3c04f817b07c2 0x182006c00d02ca 0x240eb81270166) (w 0x15940bd800d000a 0x142168058801f 0x174006812b000e 0x564278565001e)) (q (w 0xae05b82af0295 0x660d680190ff1 0x61c019872b011a 0x17401581c1009e) (w 0x1594007812b109e 0xbe0b2800d02f6 0xcc04680190115 0x2e43b3804a8033))) (q (q (w 0x61c159814b0036 0xbc00a80510032 0x3c095805d0056 0x15940bd800d02ca) (w 0x4ac473400f909e 0x18c15983f90012 0x5ec006800502ca 0x3200ac84f0aca)) (q (w 0x4143394019853e 0xa8c0bd800f07c2 0x159400682b70cea 0x1c1ce800e8037) (w 0x1e00685650256 0x1c007c0df0fb1 0x5ec4278015030e 0xac00c801b02ca)))) (q (q (q (w 0x340bd85650256 0x644360400782ca 0x59417a800f0ca6 0x19d2007c84f02f6) (w 0xc941c982b70bca 0x1fe405c800f0596 0x2340fa81ad0676 0x1c0db804f0e56)) (q (w 0x4ac01581870066 0x15940bd800d02ca 0x2012003c015109e 0x61c0198107035a) (w 0x364059802b029a 0x5940038009024e 0x15940bd800d000a 0x112003c015109e))) (q (q (w 0xcc1658187043a 0x49c06c80b30d9a 0x194004869b072a 0x213c00a800700ba) (w 0x140b2817b0aca 0x3bc0164005801a 0x8c31b4007800a 0x141a68005000e)) (q (w 0xf6c3548036801b 0x1c31b800d02d2 0x7a002c165000a 0x73413c400785fa) (w 0x9dc13e817f08b6 0x1384255880f0af2 0x1fac28b8276801b 0x9ac109800d067e))))) (q (q (q (q (w 0x1c2c2f085ff04da 0xf14264824501ae 0x17043e0837c801b 0x561068258801f) (w 0x19b200cc1a10fa5 0x5200dc07f08a2 0xcfc210401581a6 0x8e1e28372803f)) (q (w 0x161a006c4830019 0x1522015c215031e 0x5dc2db402d823e 0x10fc2db402f887e) (w 0x170408983908067 0xfa42db844a806b 0xd5406d403782ca 0x17040168570808b))) (q (q (w 0xa0402182890392 0x119c2eb80530936 0x104403f402d846e 0x30c03940478226) (w 0xa240e485c102fe 0x126c140802d0086 0x8dc23385d700a6 0x3540228046805b)) (q (w 0x1fc08a8645086a 0x119c2f7865f0226 0x20c2021c4c90bb6 0x12c401f82110412) (w 0x219c25481bd0026 0x138c2aa804302be 0x119c2eb848308f6 0x197c26485db08ea)))) (q (q (q (w 0x7f2009c6730cea 0x1294016403f8f3e 0x176c23a81950a02 0x197c12284c90bfe) (w 0x19cc00984db0a2a 0xb615a82ca8027 0xc0e280310011 0xefc007403186ea)) (q (w 0xb2a007c41b0b46 0xdf2022c69b0eae 0x6a41e683cb013a 0x3e433a88db0836) (w 0x47a023c66d062a 0x1c3c329835510ba 0xf341e5803f06f6 0x8c1b9866b077e))) (q (q (w 0x4c18a80470a2a 0x19b407c807f0ce6 0x8e27185c70cbe 0x30429582a30079) (w 0x18dc26c823904e2 0xefc1ed86b5050a 0x2fc3ac86f9053a 0x18dc2f988e8807b)) (q (w 0x197c01e866b018e 0x19ac1d98362807b 0x1743ad86530622 0x24431b814900ca) (w 0x1e431281770082 0x1914014833b03ea 0x19d408c84a50c2e 0x8c3378483007a)))))) (q (q (q (q (q (w 0x18242aa85c70aae 0x138c348806b0bc2 0x1fc07c83ab048a 0x19cc32f80130cda) (w 0xa601880a68047 0x9632983750049 0x19ac1e2803501a6 0x8c33980030052)) (q (w 0x10ac32240318026 0xd60898115081e 0x18dc18486d70059 0x88421584ad0822) (w 0x45401a864506aa 0x92016c66f0226 0xa4335802d0b3e 0x15542de80310006))) (q (q (w 0x197c339802309c6 0x172421140138026 0x129c18c82768047 0xa62158036804b) (w 0xb633780270001 0x19ac32f81910029 0x4c0168653000a 0xc9c01282b8802b)) (q (w 0x3424186b50702 0x162c1678763002a 0x17342f085ff0b7a 0x914271846705ca) (w 0x19ac339866f078a 0x4c0168653000a 0x6c20a8036801b 0x1400680870cd6)))) (q (q (q (w 0x1ec13e40158026 0x1bdc33a846f094a 0x6e0b2844b0c4a 0xb7c1ab83030685) (w 0x1054245837d0802 0x9627185c708aa 0xc6c35a84d91105 0x11bc0128473077e)) (q (w 0x1dc019834d0cea 0x178400a84830036 0x594336807f048a 0x21c33980050cd6) (w 0x34014800d0026 0x7a006c013010e 0xac0af4013879a 0x17042aa809b0466))) (q (q (w 0x5627183a5078e 0x6e10782070e71 0x162c0f7825900e2 0x1164120401f88ce) (w 0x961aa84d90ec6 0xec0c880710461 0x1a6c02a80448053 0x582015c2cb05aa)) (q (w 0x15bc2c7815d0052 0x62c15282008053 0xce241826e8063 0x19aa01ac2ab09c9) (w 0x4dc0154037800a 0xc7c1e987ee8057 0xf61f4844a8077 0x11a201fc1650432))))) (q (q (q (q (w 0x12dc43340418df2 0x93c23a83670346 0x175c34885830cbe 0x11626485db08ce) (w 0x11e38386fb0fe5 0x93c0c588d10061 0x60c3374031808a 0xc6018800c808b)) (q (w 0x197c01880970ce9 0x19d423a877c8063 0x2e00580388097 0x10201cc0eb0099) (w 0x1061ec831f0cee 0x1bdc225802f0995 0xc4329402f82ca 0x80c05f83d6809b))) (q (q (w 0x1bbc02182930b82 0x11d404a84c90cea 0x34010865f0c02 0xdd4004404f809a) (w 0x3401080518006 0x197c03f801480a7 0xc6c3f640158062 0x5602980148063)) (q (w 0x7b40c781f902fd 0x132029c8310e76 0x2aa00ac04f002a 0x1b7a027c81510b2) (w 0xc0048225047a 0x6340f940558042 0x14c2cd806f0ae6 0xf1c1088209055a)))) (q (q (q (w 0x1a442c18043074a 0xa0425484750a2a 0x13400b813f037a 0x252021c0150cbe) (w 0x10c33a865f037a 0x15401884b28087 0xdf41ae80528063 0x19bc2f3841b060a)) (q (w 0x1e541e38233054e 0x19d4028866d0246 0x1bbc38b85830062 0x1401084c90d22) (w 0x197c02181bd006e 0xfc0268015001a 0x54006804d002e 0x560278200801b))) (q (q (w 0x3200bc2870019 0x75c00640318562 0x10e098800c807f 0x32026c12f0019) (w 0x4ac006404f852e 0x14e15b800c80a3 0x3202ac2a10019 0x1c9c0064059844e)) (q (w 0x18634b800c80b7 0x32031c0e10019 0x64c006406585de 0x1c6396800c80df) (w 0x3200ec01d0019 0x69c00640738332 0x126024800c80ef 0x3203cc0e30019))))))) (q (q (q (q (q (q (w 0x15c006407b8872 0x5e00b8028801b 0xa6027840706d5 0x802027c5b502a5) (w 0x112a014c18b0052 0x194a02bc4cb052a 0x114c2ec867304a2 0x19ac1f083ba80fb)) (q (w 0x2fc06280d30c6e 0x121c1668069003e 0x194c0c88367065a 0x7e22985d900fa) (w 0x1b0400c818f07e9 0x64422986fd06f2 0x640db80548033 0x964101820f040e))) (q (q (w 0x119c2c581911142 0x66329803701a6 0x121c12c82d10035 0xd9c0c88095065a) (w 0x194c01b80d30cea 0x119c2c584530bb2 0x6600c801e8037 0xb3419d88d30b59)) (q (w 0xa443cc825f03d6 0x15603584530bb2 0x19b433787770ce5 0xc601884f480fb) (w 0x1a60f381e900d1 0x60426c86e10655 0xc03280e70cda 0x1bc1eb80090406)))) (q (q (q (w 0x7bc0af80bf0226 0x145427185550042 0xc03b800880cb 0x14c028804e80df) (w 0x81402f800702fa 0xb241a380090176 0xa6401d8063063e 0x1ca003c01f0042)) (q (w 0x18dc26c827f0356 0x19ac1ad816f098e 0x119c2f7866f000e 0x189403584750062) (w 0x1bc336806500da 0x18da003c01f0042 0x17cc14a866b0f6a 0x1bc33680070082))) (q (q (w 0x84032806d0c4a 0x1e00f84e30aaa 0x2403d804300e1 0xfec33640318006) (w 0x44c1eb80790406 0x15540f7815f017e 0x17bc122860909c6 0xee26485db08ce)) (q (w 0x79c1968667033d 0x25401d806b03d6 0x8402584750602 0x13242ed82450bc2) (w 0x1e003801f0cea 0x86001807b00e1 0x2fc370813904c5 0x138c2aa81ef02be))))) (q (q (q (q (w 0x1a402a40418a2a 0xa440c480490082 0x10623385d70ce6 0x12c43b81eb0075) (w 0x19bc14880410cea 0x175c339866d08ea 0x426485db08ce 0x600f80070062)) (q (w 0x1ec004806107ad 0x62413387b28063 0xefc3398291050a 0x175c00080890f3e) (w 0x6003801f08ce 0x1ca003c07d0ce9 0x9c010401f84fe 0x42b2804d0032))) (q (q (w 0x8201dc00100ea 0xec02680190112 0xdf2010c001000a 0x19141ad8117083e) (w 0x8401b866d0cea 0x8a017c001005e 0xb8c22c8383062e 0x44c13981cb10e2)) (q (w 0x194c00c80d30ec6 0xd6c27185c70b7a 0x1bc200cc001006e 0x13bc0d2842d00ba) (w 0x7c00680310047 0x14540298019004e 0x84336817b109e 0x360008565027e)))) (q (q (q (w 0x36006801b0001 0x7c02d80230011 0x213c006802704fe 0x26000817b0aca) (w 0x19b428a802d0031 0x242b2813f0042 0x136c022400d8002 0x24339800d0cea)) (q (w 0x401b82450bfe 0x55c20a85b68013 0x16f40b283e5077e 0xf401b84e30b8e) (w 0x4004802f0cda 0x2600e80018042 0x314006c0170d21 0x19cc0c88032802f))) (q (q (w 0x194a00cc6370ca6 0x400e8637002e 0x7400c8036802f 0x5c0bd80570002) (w 0x106c01c85a6802f 0x18242f0800111b6 0x19d4252866d048a 0x99c03586608033)) (q (w 0x984202850f0672 0x4006401b8406 0x194c00fc0d3001b 0xe1c17b801a8043) (w 0xeb41f78797059a 0x19ac06980470df6 0xa4197820306aa 0x4105818b0402)))))) (q (q (q (q (w 0xd200dc191002e 0x109c173833d070a 0x97412483c30482 0x13f4000801b0cea) (w 0xd7c335401b8c8a 0x13400680bf01a6 0x6e000866f0036 0x8e029843506d5)) (q (w 0x2a00dc01b0ca5 0x80402c801507c2 0x2e00b80010316 0x13f400580190cdd) (w 0x236c337400b8036 0xc033803e802b 0x5c00081c50236 0xc00f866a8007))) (q (q (w 0xf2c2bb40038ca6 0xc4c1b980130e3e 0x34c067866b0056 0x119c00685d7017e) (w 0x433786730322 0x194c28a800b002e 0xc4c09088ea8027 0x19ac05f802b001e)) (q (w 0x1c00683cb079a 0x19cc33a866d002a 0x2c00b80010cde 0x2432980030026) (w 0x14c0a284b28007 0x1600280010046 0x80c0e7802510ad 0x19bc069819104b2)))) (q (q (w 0x119c381858b0cea 0x194c0008011000a 0x1c32002c003006e 0x1d8c1aa88570322) (w 0x14339866f078a 0x119c381858b01a6 0xc00080370ca6 0x5a001c001003a)) (q (w 0x1892002c0031182 0x16002865307da 0x2fc32e82cd0e3d 0x840c8800d0cd6) (w 0x175c00b86530ce6 0x16001800508ce 0x400283e90021 0x48003002e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h79 h95 h96 h97 h103 h119 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have u23 := (R (R (R Z4019 u32 32) u87 87) u96 96)
  have u51 := (R (R (R Z4073 u32 32) u96 96) u115 115)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have u56 := (R (R (R Z4075 u32 32) u96 96) u120 120)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2563650 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z2300 u61 61),Z3860⟩,⟨Z391,Z1436,Z2647,Z4132⟩,⟨Z600,Z1852,(R Z3093 u59 59),Z600⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),Z3540,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1273,Z2345,Z3901⟩,⟨(R u65 Z434 65),(R (R Z1499 u95 95) u125 125),(R (R (R u53 Z2726 53) u55 55) u61 61),(R u65 Z434 65)⟩,⟨(R u15 Z633 15),(R u98 Z1937 98),(R Z3201 u61 61),(R u15 Z633 15)⟩,⟨(R u18 Z981 18),Z2172,Z3632,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1322 82),Z2374,Z3944⟩,⟨(R u15 Z513 15),(R Z1552 u96 96),(R u56 (R Z2884 u55 55) 56),(R u15 Z513 15)⟩,⟨Z680,(R u56 Z2031 56),(R u63 (R u56 Z3272 56) 63),Z680⟩,⟨Z1057,Z2224,Z3735,Z1057⟩⟩,⟨⟨Z282,(R (R Z1390 u95 95) u123 123),Z2459,Z4054⟩,⟨Z554,(R u34 Z1800 34),Z2977,Z554⟩,⟨(R (R u15 Z749 15) u31 31),Z2083,Z3399,(R (R u15 Z749 15) u31 31)⟩,⟨(R u82 Z1120 82),Z2259,Z3826,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1242,Z2311,Z3873⟩,⟨Z399,Z1455,(R u56 Z2664 56),Z4167⟩,⟨Z613,(R u103 Z1880 103),Z3113,Z613⟩,⟨Z917,(R u98 Z2145 98),Z3572,Z917⟩⟩,⟨⟨(R Z165 u2 2),(R Z1282 u81 81),Z2358,Z3908⟩,⟨(R u65 Z447 65),Z1510,(R u56 (R u53 Z2757 53) 56),(R u65 Z447 65)⟩,⟨Z651,(R u98 Z1944 98),(R (R Z3225 u125 125) u128 128),Z651⟩,⟨(R u82 Z999 82),(R Z2193 u59 59),Z3639,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1329 82),Z2381,Z3952⟩,⟨Z522,(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z522⟩,⟨Z716,(R u103 Z2042 103),Z3323,Z716⟩,⟨(R u18 Z1081 18),Z2233,Z3745,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1397,(R (R Z2482 u111 111) u128 128),Z4064⟩,⟨(R Z561 u79 79),(R u34 Z1813 34),(R Z2991 u50 50),(R Z561 u79 79)⟩,⟨(R u15 Z779 15),Z2094,Z3463,(R u15 Z779 15)⟩,⟨(R u23 Z1135 23),Z2266,Z3831,(R u23 Z1135 23)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1254,(R (R Z2326 u111 111) u125 125),Z3881⟩,⟨Z403,(R (R Z1471 u31 31) u61 61),(R (R (R Z2695 u114 114) u115 115) u120 120),Z403⟩,⟨Z617,(R (R Z1903 u97 97) u117 117),(R Z3121 u123 123),Z617⟩,⟨(R u51 (R u23 Z935 23) 51),(R u98 Z2154 98),Z3582,(R u51 (R u23 Z935 23) 51)⟩⟩,⟨⟨Z176,(R u18 Z1290 18),Z2363,Z3918⟩,⟨Z455,Z1533,(R (R (R Z2802 u114 114) u117 117) u120 120),Z455⟩,⟨Z663,(R u103 Z1985 103),(R Z3229 u128 128),Z663⟩,⟨(R u82 Z1009 82),Z2200,Z3670,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1349,(R u63 (R u15 Z2398 15) 63),Z4034⟩,⟨(R u15 Z530 15),(R u51 Z1766 51),(R (R (R Z2959 u113 113) u123 123) u125 125),(R u15 Z530 15)⟩,⟨Z721,Z2055,Z3333,Z721⟩,⟨(R u82 Z1103 82),Z2250,Z3762,(R u82 Z1103 82)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z1414,(R (R Z2486 u111 111) u128 128),(R (R Z4076 u32 32) u96 96)⟩,⟨Z574,(R u98 Z1828 98),Z2997,Z574⟩,⟨(R u15 Z786 15),Z2106,Z3488,(R u15 Z786 15)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2270,Z3839,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1262,Z2331,Z3885⟩,⟨(R u1 Z417 1),Z1490,(R u53 Z2710 53),(R u1 Z417 1)⟩,⟨Z628,(R u34 Z1916 34),Z3195,Z628⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),(R u98 Z2161 98),Z3596,(R (R (R Z966 u81 81) u87 87) u115 115)⟩⟩,⟨⟨Z194,(R u18 Z1303 18),Z2368,Z3929⟩,⟨Z498,Z1545,(R u56 Z2875 56),Z498⟩,⟨(R Z667 u79 79),(R (R u103 Z2006 103) u111 111),(R u63 (R u56 Z3266 56) 63),(R Z667 u79 79)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z2219 u111 111) u123 123),Z3719,(R u53 (R u23 Z1027 23) 53)⟩⟩,⟨⟨Z244,(R (R Z1367 u31 31) u59 59),Z2448,Z4041⟩,⟨Z542,Z1781,Z2965,Z542⟩,⟨(R u15 Z729 15),Z2067,Z3341,(R u15 Z729 15)⟩,⟨(R u82 Z1113 82),Z2255,Z3789,(R u82 Z1113 82)⟩⟩,⟨⟨Z363,Z1424,(R (R (R u51 Z2615 51) u55 55) u59 59),Z4122⟩,⟨Z596,(R u98 Z1838 98),(R Z3016 u114 114),Z596⟩,⟨Z821,(R Z2114 u97 97),Z3495,Z821⟩,⟨(R u56 (R u23 Z1189 23) 56),Z2283,Z3848,(R u56 (R u23 Z1189 23) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R Z2302 u61 61),Z3861⟩,⟨Z392,(R Z1441 u96 96),(R u56 (R u51 Z2652 51) 56),Z4138⟩,⟨Z606,(R u53 Z1860 53),(R Z3094 u59 59),Z606⟩,⟨(R u82 Z907 82),(R u34 Z2128 34),Z3543,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1274,Z2355,Z3902⟩,⟨(R u65 Z440 65),Z1500,Z2753,(R u65 Z440 65)⟩,⟨(R u15 Z634 15),(R u98 Z1938 98),Z3220,(R u15 Z634 15)⟩,⟨(R u18 Z985 18),Z2174,Z3633,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),Z2375,Z3945⟩,⟨(R u15 Z517 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2912,(R u15 Z517 15)⟩,⟨Z700,(R Z2033 u39 39),Z3317,Z700⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z2228,Z3737,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z287,(R (R Z1392 u95 95) u123 123),Z2460,Z4055⟩,⟨Z558,(R u34 Z1801 34),Z2978,Z558⟩,⟨(R (R u15 Z750 15) u31 31),(R Z2088 u33 33),Z3427,(R (R u15 Z750 15) u31 31)⟩,⟨Z1126,Z2261,Z3828,Z1126⟩⟩⟩,⟨⟨⟨Z88,Z1247,Z2320,Z3874⟩,⟨Z400,Z1464,(R u56 Z2665 56),Z400⟩,⟨Z614,(R u103 Z1882 103),(R (R Z3118 u123 123) u128 128),Z614⟩,⟨(R u23 Z922 23),(R u98 Z2148 98),Z3575,(R u23 Z922 23)⟩⟩,⟨⟨Z172,(R Z1285 u81 81),Z2359,Z3909⟩,⟨(R u65 Z449 65),Z1519,(R u56 Z2767 56),(R u65 Z449 65)⟩,⟨Z652,(R u98 Z1948 98),(R (R Z3226 u125 125) u128 128),Z652⟩,⟨(R u82 Z1000 82),(R Z2195 u59 59),Z3641,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1331 82),(R u63 Z2385 63),Z3958⟩,⟨(R u15 Z524 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2935 u59 59) u61 61),(R u15 Z524 15)⟩,⟨Z718,(R u103 Z2044 103),Z3325,Z718⟩,⟨(R u18 Z1083 18),Z2235,Z3756,(R u18 Z1083 18)⟩⟩,⟨⟨Z300,Z1398,(R Z2483 u111 111),(R (R Z4068 u32 32) u96 96)⟩,⟨(R Z563 u79 79),(R u34 Z1814 34),Z2992,(R Z563 u79 79)⟩,⟨(R u15 Z781 15),Z2096,Z3464,(R u15 Z781 15)⟩,⟨(R u23 Z1141 23),Z2267,Z3832,(R u23 Z1141 23)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1256 u17 17),(R (R Z2328 u111 111) u125 125),Z3882⟩,⟨Z404,(R (R Z1473 u31 31) u61 61),(R (R (R Z2696 u114 114) u115 115) u120 120),Z404⟩,⟨Z618,Z1905,(R (R Z3122 u123 123) u128 128),Z618⟩,⟨(R u51 (R u23 Z936 23) 51),(R u98 Z2157 98),Z3585,(R u51 (R u23 Z936 23) 51)⟩⟩,⟨⟨Z184,(R u18 Z1293 18),Z2364,Z3923⟩,⟨Z486,Z1534,(R u56 Z2870 56),Z486⟩,⟨Z664,(R u119 (R u103 Z1987 103) 119),(R u63 Z3235 63),Z664⟩,⟨(R u82 Z1011 82),Z2205,Z3691,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u15 Z531 15),(R (R Z1768 u33 33) u39 39),(R (R (R Z2960 u113 113) u123 123) u125 125),(R u15 Z531 15)⟩,⟨Z722,(R Z2063 u120 120),Z3335,Z722⟩,⟨(R u82 Z1107 82),Z2252,Z3763,(R u82 Z1107 82)⟩⟩,⟨⟨(R u103 Z330 103),(R Z1415 u32 32),(R Z2487 u128 128),(R (R Z4077 u32 32) u96 96)⟩,⟨Z592,(R u98 Z1829 98),Z3003,Z592⟩,⟨Z814,Z2109,Z3489,Z814⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2271,Z3840,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1265,Z2332,Z3886⟩,⟨(R u1 Z420 1),(R (R Z1495 u95 95) u125 125),(R (R (R u53 Z2721 53) u55 55) u61 61),(R u1 Z420 1)⟩,⟨(R u15 Z630 15),(R u34 Z1922 34),(R Z3198 u61 61),(R u15 Z630 15)⟩,⟨(R (R (R Z969 u81 81) u87 87) u115 115),(R u98 Z2163 98),Z3601,(R (R (R Z969 u81 81) u87 87) u115 115)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1306 18),Z2369,Z3930⟩,⟨(R Z509 u66 66),Z1546,(R u56 (R Z2880 u55 55) 56),(R Z509 u66 66)⟩,⟨(R Z668 u79 79),Z2011,(R u63 Z3267 63),(R Z668 u79 79)⟩,⟨(R u53 Z1032 53),(R (R Z2221 u111 111) u123 123),Z3721,(R u53 Z1032 53)⟩⟩,⟨⟨(R Z272 u2 2),Z1370,Z2450,Z4048⟩,⟨Z546,(R u103 Z1790 103),Z2966,Z546⟩,⟨(R u15 Z735 15),Z2076,Z3352,(R u15 Z735 15)⟩,⟨(R u82 Z1114 82),Z2256,Z3803,(R u82 Z1114 82)⟩⟩,⟨⟨Z373,Z1428,(R (R (R u51 Z2616 51) u55 55) u59 59),Z4124⟩,⟨Z597,(R u98 Z1839 98),(R Z3017 u114 114),Z597⟩,⟨(R (R Z824 u79 79) u96 96),(R Z2115 u97 97),Z3496,(R (R Z824 u79 79) u96 96)⟩,⟨(R u56 (R u23 Z1192 23) 56),Z2294,Z3849,(R u56 (R u23 Z1192 23) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,Z2307,Z3866⟩,⟨Z395,(R Z1446 u96 96),(R u56 (R u51 Z2653 51) 56),Z4139⟩,⟨Z611,(R u53 Z1872 53),(R Z3096 u59 59),Z611⟩,⟨(R u82 Z910 82),(R u34 Z2131 34),Z3559,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1277,Z2356,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u65 Z443 65),Z1507,(R u56 (R u53 Z2755 53) 56),(R u65 Z443 65)⟩,⟨Z637,(R u98 Z1942 98),Z3222,Z637⟩,⟨(R u82 Z997 82),Z2185,Z3635,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1325 82),Z2377,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u15 Z518 15),(R u98 Z1735 98),Z2922,(R u15 Z518 15)⟩,⟨Z713,(R u103 Z2039 103),Z3318,Z713⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),Z2229,Z3738,(R (R (R Z1075 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z288,(R (R Z1393 u95 95) u123 123),Z2474,Z4056⟩,⟨(R Z559 u79 79),(R u34 Z1802 34),(R Z2989 u50 50),(R Z559 u79 79)⟩,⟨Z777,Z2091,Z3460,Z777⟩,⟨(R u23 Z1130 23),Z2262,Z3829,(R u23 Z1130 23)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1248,(R (R Z2323 u111 111) u125 125),Z3875⟩,⟨Z401,(R (R Z1469 u31 31) u61 61),Z2693,Z401⟩,⟨Z615,Z1887,(R (R Z3119 u123 123) u128 128),Z615⟩,⟨(R u51 (R u23 Z924 23) 51),(R u98 Z2151 98),Z3578,(R u51 (R u23 Z924 23) 51)⟩⟩,⟨⟨Z174,(R Z1286 u81 81),Z2361,Z3916⟩,⟨(R u65 Z450 65),(R Z1526 u32 32),(R u56 Z2768 56),(R u65 Z450 65)⟩,⟨Z653,(R u98 Z1949 98),(R (R Z3227 u125 125) u128 128),Z653⟩,⟨(R u82 Z1007 82),(R Z2196 u59 59),Z3644,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1332 82),(R u63 (R u15 Z2392 15) 63),Z3959⟩,⟨(R u15 Z525 15),Z1746,(R (R Z2938 u59 59) u61 61),(R u15 Z525 15)⟩,⟨Z719,(R u103 Z2046 103),Z3327,Z719⟩,⟨(R u18 Z1087 18),Z2240,Z3758,(R u18 Z1087 18)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z1403,(R (R Z2484 u111 111) u128 128),(R (R Z4069 u32 32) u96 96)⟩,⟨(R Z564 u79 79),(R u98 Z1826 98),Z2994,(R Z564 u79 79)⟩,⟨(R u15 Z782 15),Z2102,Z3465,(R u15 Z782 15)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2268,Z3835,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1259 u17 17),Z2329,Z3883⟩,⟨Z405,Z1478,(R u53 Z2706 53),Z405⟩,⟨(R u15 Z621 15),(R u34 Z1906 34),Z3177,(R u15 Z621 15)⟩,⟨Z951,(R u98 Z2158 98),Z3589,Z951⟩⟩,⟨⟨Z185,(R u18 Z1297 18),Z2365,Z3924⟩,⟨Z489,Z1535,(R u56 Z2871 56),Z489⟩,⟨(R Z665 u79 79),(R u103 Z1997 103),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z665 u79 79)⟩,⟨(R u82 Z1012 82),Z2211,Z3697,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),Z2435,Z4039⟩,⟨Z536,(R u103 Z1777 103),(R (R Z2961 u123 123) u125 125),Z536⟩,⟨Z723,Z2064,Z3337,Z723⟩,⟨(R u82 Z1108 82),Z2253,Z3784,(R u82 Z1108 82)⟩⟩,⟨⟨(R u103 Z333 103),(R Z1420 u32 32),(R u53 (R u51 Z2499 51) 53),(R (R Z4078 u32 32) u96 96)⟩,⟨Z593,(R u98 Z1836 98),Z3004,Z593⟩,⟨Z816,(R Z2111 u97 97),Z3491,Z816⟩,⟨Z1182,Z2275,Z3841,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1267,Z2333,Z3895⟩,⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),(R (R (R u53 Z2722 53) u55 55) u61 61),(R u1 Z421 1)⟩,⟨(R u15 Z631 15),(R u98 Z1932 98),(R Z3199 u61 61),(R u15 Z631 15)⟩,⟨(R u18 Z972 18),Z2166,Z3613,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1316 82),Z2370,Z3931⟩,⟨(R Z510 u66 66),(R Z1547 u96 96),(R u56 (R Z2881 u55 55) 56),(R Z510 u66 66)⟩,⟨(R Z670 u79 79),(R u56 Z2025 56),(R u63 (R u56 Z3269 56) 63),(R Z670 u79 79)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z2222 u111 111) u123 123),Z3722,(R u53 (R u23 Z1038 23) 53)⟩⟩,⟨⟨Z275,(R Z1388 u95 95),Z2456,Z4049⟩,⟨Z547,(R (R Z1796 u97 97) u115 115),Z2968,Z547⟩,⟨(R (R u15 Z747 15) u31 31),Z2077,Z3380,(R (R u15 Z747 15) u31 31)⟩,⟨(R u82 Z1115 82),Z2257,Z3806,(R u82 Z1115 82)⟩⟩,⟨⟨Z377,Z1429,(R (R (R u51 Z2619 51) u55 55) u59 59),Z4130⟩,⟨Z598,(R u98 Z1840 98),Z3071,Z598⟩,⟨(R (R Z826 u79 79) u96 96),(R Z2116 u97 97),Z3536,(R (R Z826 u79 79) u96 96)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z2297 u61 61),Z3854,(R (R (R Z1230 u87 87) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1239,Z2309,Z3868⟩,⟨Z398,Z1447,(R u56 (R u51 Z2654 51) 56),Z4140⟩,⟨Z612,(R (R Z1874 u33 33) u39 39),Z3112,Z612⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2134 34),Z3560,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z139,Z1280,Z2357,Z3907⟩,⟨(R u65 Z446 65),Z1509,(R u56 (R u53 Z2756 53) 56),(R u65 Z446 65)⟩,⟨Z650,(R u98 Z1943 98),(R (R Z3224 u125 125) u128 128),Z650⟩,⟨(R u82 Z998 82),(R Z2191 u59 59),Z3637,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1328 82),Z2380,Z3951⟩,⟨(R u15 Z519 15),(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),(R u15 Z519 15)⟩,⟨Z715,(R u103 Z2041 103),Z3319,Z715⟩,⟨Z1076,Z2230,Z3739,Z1076⟩⟩,⟨⟨(R Z295 u66 66),Z1394,Z2476,Z4063⟩,⟨(R Z560 u79 79),(R u34 Z1810 34),(R Z2990 u50 50),(R Z560 u79 79)⟩,⟨(R u15 Z778 15),Z2093,Z3462,(R u15 Z778 15)⟩,⟨(R u23 Z1132 23),Z2265,Z3830,(R u23 Z1132 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1251,(R (R Z2325 u111 111) u125 125),Z3880⟩,⟨Z402,(R (R Z1470 u31 31) u61 61),(R (R (R Z2694 u114 114) u115 115) u120 120),Z402⟩,⟨Z616,(R u103 Z1893 103),(R (R Z3120 u123 123) u128 128),Z616⟩,⟨(R u23 Z934 23),(R u98 Z2152 98),Z3579,(R u23 Z934 23)⟩⟩,⟨⟨Z175,Z1288,Z2362,Z3917⟩,⟨(R u65 Z452 65),Z1532,Z2799,(R u65 Z452 65)⟩,⟨Z654,Z1955,(R Z3228 u125 125),Z654⟩,⟨(R u82 Z1008 82),Z2198,Z3651,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1341,(R u63 Z2394 63),Z3960⟩,⟨(R u15 Z529 15),(R u51 Z1754 51),Z2948,(R u15 Z529 15)⟩,⟨Z720,Z2052,Z3328,Z720⟩,⟨(R u18 Z1094 18),Z2242,Z3760,(R u18 Z1094 18)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),Z1404,(R (R Z2485 u111 111) u128 128),(R (R Z4070 u32 32) u96 96)⟩,⟨Z565,(R u98 Z1827 98),Z2995,Z565⟩,⟨(R u15 Z784 15),Z2103,Z3467,(R u15 Z784 15)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2269,Z3837,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1260 u17 17),Z2330,Z3884⟩,⟨Z406,Z1479,(R u53 Z2707 53),Z406⟩,⟨(R u15 Z622 15),(R u34 Z1910 34),Z3194,(R u15 Z622 15)⟩,⟨(R (R (R Z965 u81 81) u87 87) u115 115),(R u98 Z2160 98),Z3591,(R (R (R Z965 u81 81) u87 87) u115 115)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1299 18),Z2367,(R (R Z3925 u32 32) u96 96)⟩,⟨Z497,Z1536,(R u56 Z2872 56),Z497⟩,⟨(R Z666 u79 79),(R u119 (R u103 Z2003 103) 119),(R u63 Z3265 63),(R Z666 u79 79)⟩,⟨Z1023,(R (R Z2217 u111 111) u123 123),Z3716,Z1023⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),Z2446,Z4040⟩,⟨Z541,(R u103 Z1779 103),(R (R (R Z2964 u113 113) u123 123) u125 125),Z541⟩,⟨(R u15 Z725 15),Z2065,Z3339,(R u15 Z725 15)⟩,⟨(R u82 Z1109 82),Z2254,Z3787,(R u82 Z1109 82)⟩⟩,⟨⟨Z353,Z1423,(R u51 Z2610 51),Z4115⟩,⟨Z595,(R u98 Z1837 98),(R Z3015 u114 114),Z595⟩,⟨Z818,(R Z2112 u97 97),Z3493,Z818⟩,⟨(R u56 (R u23 Z1186 23) 56),Z2276,Z3847,(R u56 (R u23 Z1186 23) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1268,Z2339,Z3896⟩,⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),(R (R (R u53 Z2724 53) u55 55) u61 61),(R u1 Z423 1)⟩,⟨(R u15 Z632 15),(R u98 Z1936 98),(R Z3200 u61 61),(R u15 Z632 15)⟩,⟨(R u18 Z973 18),Z2170,Z3620,(R u18 Z973 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1319 82),Z2371,Z3938⟩,⟨Z512,(R Z1548 u96 96),(R u56 (R Z2883 u55 55) 56),Z512⟩,⟨Z671,(R u56 Z2028 56),(R u63 Z3270 63),Z671⟩,⟨(R u53 (R u23 Z1039 23) 53),Z2223,Z3724,(R u53 (R u23 Z1039 23) 53)⟩⟩,⟨⟨Z277,(R (R Z1389 u95 95) u123 123),Z2458,(R (R Z4050 u32 32) u96 96)⟩,⟨Z548,Z1799,Z2972,Z548⟩,⟨(R (R u15 Z748 15) u31 31),Z2080,Z3397,(R (R u15 Z748 15) u31 31)⟩,⟨(R u82 Z1119 82),Z2258,Z3823,(R u82 Z1119 82)⟩⟩,⟨⟨Z378,Z1430,(R (R (R u51 Z2620 51) u55 55) u59 59),Z4131⟩,⟨Z599,Z1850,(R Z3092 u59 59),Z599⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2119 34),Z3539,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z2299 u61 61),Z3858,(R (R (R Z1232 u87 87) u96 96) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
