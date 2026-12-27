import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2501643 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131956428636256) (lf 141838208024582) (lf 141838208024582)) (lf 62125695688721) (lf 16443416725) (lf 16712130805)) (node (lf 927837190347636870) (lf 2039977) (lf 8389369933) (lf 3195173)) (node (lf 10404224881745549475850) (lf 127007486189767) (lf 135805324288199) (lf 3342691)) (node (lf 11879653543) (lf 114912858300615) (lf 130307900154029) (lf 100065759117336))) (node (node (lf 13355901063) (lf 132503030800529) (lf 9076798002144061571270) (lf 14020102025498824900668)) (node (lf 10403094675) (lf 846779546229620890) (lf 1135030266232471708) (lf 3359031)) (node (lf 8117414157133615939732) (lf 15638012103) (lf 66528037642313) (lf 3342701)) (node (lf 10994736874783114616842) (lf 62127843434513) (lf 13577312604388730732592) (lf 128653330300956))) (node (node (lf 5033517067) (lf 102266662445202) (lf 66526963769417) (lf 25636634718)) (node (lf 117108525703317) (lf 139100906021045) (lf 53332555800609) (lf 3227973)) (node (lf 123705863905425) (lf 12175328513094859710474) (lf 59930565173323) (lf 3424633)) (node (lf 4094042157) (lf 123709085556881) (lf 203417436569682) (lf 136351119769646))) (node (node (lf 918828892453707914) (lf 170427993604118) (lf 123709622395033) (lf 3326211)) (node (lf 1253401) (lf 12617908384) (lf 1013431976714764448) (lf 3490135)) (node (lf 56628540137479) (lf 13758980237) (lf 1126029114627145898) (lf 3473791)) (node (lf 1360113478899417126) (lf 14363033811) (lf 138555110105268) (lf 136351925076026)))) (node (node (node (node (lf 9799024774) (lf 131956831289446) (lf 9799024774) (lf 9799024774)) (lf 132503030849709) (lf 48934106488855) (lf 16712114409)) (node (lf 88520417992845) (lf 33539064422427) (lf 68725987057741) (lf 3162407)) (node (lf 102264984453258) (lf 127007486173319) (lf 127008828350631) (lf 3506535)) (node (lf 15637815465) (lf 113813078204559) (lf 139104127393965) (lf 123155503644696))) (node (node (lf 40133852274697) (lf 32439284441139) (lf 9076798002144061472918) (lf 139105067245789)) (node (lf 12013723795) (lf 1126002723126591642) (lf 794719) (lf 3506487)) (node (lf 1318945) (lf 14027399305) (lf 132506789404873) (lf 3457393)) (node (lf 129205167038635) (lf 62128917192777) (lf 132507057856689) (lf 1425454))) (node (node (lf 10403045515) (lf 11363716799950764785684) (lf 123709622509781) (lf 16779231454)) (node (lf 47830433718291) (lf 12685058205) (lf 106390194929471084095537184) (lf 3211591)) (node (lf 160532187676712) (lf 113263389532298) (lf 1630362445917274154) (lf 3539321)) (node (lf 12684992683) (lf 8855446076609906966728) (lf 2007157) (lf 123157516910646))) (node (node (lf 25839664226311) (lf 16577388723) (lf 6241738779) (lf 3482023)) (node (lf 10330573015638421454868) (lf 1745101) (lf 1859683) (lf 3440987)) (node (lf 100617059360903) (lf 15906611405) (lf 62129722712109) (lf 1179664)) (node (lf 97318524510375) (lf 1744981) (lf 16712130775) (lf 128656685744206)))) (node (node (node (node (lf 4764917767) (lf 136355146301546) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 12617996333166656798742) (lf 16980599019)) (node (lf 6493974569610265067656) (lf 1414163272302936090) (lf 123709890928797) (lf 3309867)) (node (lf 51129237069845) (lf 1035945575462789254) (lf 1044962122311188646) (lf 3359083)) (node (lf 1400875) (lf 999913480378695822) (lf 1135037413930401964) (lf 136349643374616))) (node (node (lf 900812294115631238) (lf 32439284424723) (lf 48934106603545) (lf 139104664527037)) (node (lf 14161436819) (lf 68723570860061) (lf 778319) (lf 3440955)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 136905372803273) (lf 3391859)) (node (lf 129205167022219) (lf 132505178595533) (lf 132506990739632) (lf 1753174))) (node (node (lf 13624369291) (lf 1548469) (lf 136904298930391) (lf 8658034801)) (node (lf 47832446984199) (lf 16980091037) (lf 123710025212113) (lf 3440975)) (node (lf 12081004712) (lf 6241755211) (lf 130307900137643) (lf 3391869)) (node (lf 15906250925) (lf 1728595) (lf 8389566517) (lf 136351656640566))) (node (node (lf 9961593089371192508422) (lf 1499317) (lf 1558297153620230170) (lf 3211535)) (node (lf 14563877013) (lf 56630687899719) (lf 1917155) (lf 3318163)) (node (lf 819750800968704134) (lf 1695823) (lf 13429734148749316948012) (lf 123154966773776)) (node (lf 96768768688294) (lf 14564368595) (lf 16577650871) (lf 123159664394326)))) (node (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 16174686381) (lf 135804250415303) (lf 2072701)) (node (lf 7674638256168252833928) (lf 103916399583387) (lf 139103053717661) (lf 3457327)) (node (lf 121506840682651) (lf 4899528713) (lf 66528037642343) (lf 3506539)) (node (lf 58827831894059) (lf 44535523155985) (lf 62129722695729) (lf 102265050841116))) (node (node (lf 2885804043) (lf 102816485367955) (lf 48934106505241) (lf 1139548161054572732)) (node (lf 46731190542357) (lf 12685107373) (lf 14967038159) (lf 3350935)) (node (lf 10805813393) (lf 7181295691) (lf 1080992019110232232) (lf 3539315)) (node (lf 1417261) (lf 132506252353743) (lf 7852548179) (lf 1966192))) (node (node (lf 112711552966797) (lf 1499191) (lf 136903762043033) (lf 3187075)) (node (lf 118209782145159) (lf 1548465) (lf 123709890961569) (lf 3359063)) (node (lf 56628540153895) (lf 7315628109) (lf 1126029664987136202) (lf 3359103)) (node (lf 8707709976289488486540) (lf 712787) (lf 139104933028021) (lf 123157785346106))) (node (node (lf 113811198697611) (lf 1482905) (lf 8389402717) (lf 3490077)) (node (lf 1269787) (lf 56630687883271) (lf 1612345848116297766) (lf 3490145)) (node (lf 1384489) (lf 12322848423588720623686) (lf 132507057873101) (lf 136349106503696)) (node (lf 1450033) (lf 14832836821) (lf 1693423836756607080) (lf 136353804124246))))) (node (node (node (node (node (lf 1138823) (lf 136354475212896) (lf 1138823) (lf 1138823)) (lf 62125695672337) (lf 9003002018649834406036) (lf 136905775456473)) (node (lf 1187857) (lf 2039961) (lf 6241755165) (lf 3227941)) (node (lf 102814874558611) (lf 127008023060679) (lf 135805324288167) (lf 3359079)) (node (lf 1384615) (lf 114912858300559) (lf 139104396091597) (lf 102264782405656))) (node (node (lf 13356032135) (lf 16174686353) (lf 8191327264458147414166) (lf 14020102025498824769596)) (node (lf 12013707411) (lf 1126003273486450858) (lf 1135030266232406172) (lf 3408183)) (node (lf 8117414157133615939724) (lf 13490512009) (lf 66528037642281) (lf 3375473)) (node (lf 102816082665643) (lf 62128917192781) (lf 13577380161132188794928) (lf 131951865233436))) (node (node (lf 9597722763) (lf 1482805) (lf 53332287234073) (lf 2056439)) (node (lf 117110136348821) (lf 103916399599773) (lf 53332287299617) (lf 3293509)) (node (lf 15100813465) (lf 129206509478091) (lf 59930564976683) (lf 3449251)) (node (lf 7315267629) (lf 132506252353737) (lf 203417436569650) (lf 102266795671606))) (node (node (lf 1171471) (lf 1396146124410372118) (lf 136904298930329) (lf 3350935)) (node (lf 48929945346069) (lf 178126521466952) (lf 1013431976714698912) (lf 3539287)) (node (lf 10847144912192706764806) (lf 14832771277) (lf 1941613) (lf 3506559)) (node (lf 1360113478899417102) (lf 117661972979858) (lf 136355885252788) (lf 138550948364346)))) (node (node (node (node (lf 1543626759) (lf 136354877866086) (lf 1543626759) (lf 1543626759)) (lf 11879702697) (lf 47834326425623) (lf 16712114393)) (node (lf 88520417992841) (lf 32439015923739) (lf 53332555702301) (lf 3522857)) (node (lf 1286173) (lf 127008023044231) (lf 135805189808295) (lf 3539303)) (node (lf 1384585) (lf 999913480378728646) (lf 1135039063399416012) (lf 126454038577176))) (node (node (lf 110511187370119) (lf 3691421747) (lf 9076798001593970114710) (lf 139105067180253)) (node (lf 14161207443) (lf 1548349) (lf 6510338135) (lf 3522871)) (node (lf 18143888220177) (lf 15638143177) (lf 132506789404841) (lf 3482023)) (node (lf 102816082649227) (lf 53331750363153) (lf 132507057660081) (lf 1490998))) (node (node (lf 11476787339) (lf 1482931) (lf 136903762043093) (lf 8658067577)) (node (lf 47830433718279) (lf 16980091061) (lf 106390194929471084095471648) (lf 3162443)) (node (lf 1417385) (lf 128656552321162) (lf 1630361895557480490) (lf 3187075)) (node (lf 15906218155) (lf 8265082710607389065360) (lf 8389599349) (lf 126456051843126))) (node (node (lf 43431850270727) (lf 12282290327) (lf 1558297154291384394) (lf 3514795)) (node (lf 10330573015638421454856) (lf 14228750536) (lf 7181492323) (lf 3473755)) (node (lf 127005875364007) (lf 14832738445) (lf 68726792478765) (lf 100065222246416)) (node (lf 97318524510351) (lf 7852433491) (lf 16712130743) (lf 131955220676686)))) (node (node (node (node (lf 4765048839) (lf 138554169589866) (lf 4765048839) (lf 4765048839)) (lf 16174686383) (lf 12617996332616565440534) (lf 16980598971)) (node (lf 7674638247921714299016) (lf 1414162721943142426) (lf 139103322218701) (lf 3359023)) (node (lf 51131384569877) (lf 5436416071) (lf 1108013067185733798) (lf 3391851)) (node (lf 32438747504683) (lf 999912930287337614) (lf 1135039063399170220) (lf 138548666662936))) (node (node (lf 900812294652502150) (lf 3959873587) (lf 53332287348809) (lf 139104127525053)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 6376054863) (lf 3473723)) (node (lf 1297054836503805968) (lf 1663051) (lf 136905372803241) (lf 3424627)) (node (lf 837765199746654346) (lf 114912858316945) (lf 132506990543024) (lf 1835104))) (node (node (lf 13624500363) (lf 1482901) (lf 123709622509721) (lf 8658034785)) (node (lf 118207768879251) (lf 139100905971869) (lf 123710025212065) (lf 3457359)) (node (lf 1368103) (lf 7315497035) (lf 138004481728715) (lf 3416479)) (node (lf 12684992653) (lf 5839167571) (lf 68727597867093) (lf 138550679928886))) (node (node (lf 113809185431691) (lf 1499305) (lf 1810525) (lf 3375385)) (node (lf 10805780617) (lf 56630687948871) (lf 1892455) (lf 3375457)) (node (lf 1035927981531660455) (lf 44535523139655) (lf 13429788191944845393964) (lf 126453501706256)) (node (lf 96768768688270) (lf 14832804051) (lf 1117028512710705334) (lf 126458199326806)))) (node (node (node (lf 11208351879) (lf 132503030833297) (lf 119311441649815) (lf 68727329366109)) (node (lf 1204243) (lf 138001394393259) (lf 139103053652125) (lf 3506479)) (node (lf 121506840682637) (lf 7047094345) (lf 62129454243881) (lf 3178861)) (node (lf 58827026554891) (lf 53331750412361) (lf 62129454063665) (lf 113260167282716))) (node (node (lf 5033287691) (lf 102816619585683) (lf 66526426882073) (lf 1139548160517701820)) (node (lf 86321931657363) (lf 12685107357) (lf 123160269340878) (lf 3547567)) (node (lf 123705863938193) (lf 5302214667) (lf 1117020816129196200) (lf 3252619)) (node (lf 3288703019) (lf 123709085573265) (lf 7852548147) (lf 2031736))) (node (node (lf 774704907479523466) (lf 30239992635415) (lf 136904298930389) (lf 3195139)) (node (lf 819738705199775878) (lf 1548449) (lf 123709890896033) (lf 3408215)) (node (lf 30239724199943) (lf 14027432139) (lf 1126029664987136170) (lf 3383707)) (node (lf 1433647) (lf 5839151123) (lf 136905641074869) (lf 126456320278586))) (node (node (lf 113811198697607) (lf 2039989) (lf 6510321693) (lf 3522845)) (node (lf 3959660571) (lf 12027664488512367419398) (lf 1612345848116068390) (lf 3514795)) (node (lf 3288670247) (lf 12322848423588720623630) (lf 132507057873069) (lf 138548129792016)) (node (lf 26941189365777) (lf 16443449557) (lf 1693423836756607064) (lf 138552827412566))))) (node (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 11879702701) (lf 1761367) (lf 16712130793)) (node (lf 44531361898505) (lf 1116992775226982552) (lf 8389369885) (lf 3309861)) (node (lf 102814874558603) (lf 127008023109831) (lf 128108608413863) (lf 3424615)) (node (lf 15637749927) (lf 114912858267791) (lf 139104396091565) (lf 113259898847256))) (node (node (lf 13745036271623) (lf 8855234388183685070992) (lf 9076798002144061571222) (lf 14020102025498287898684)) (node (lf 14161191059) (lf 1126003273486450842) (lf 1135028616360984732) (lf 3424567)) (node (lf 8117414155484147122316) (lf 14564335817) (lf 13282196226605859799080) (lf 3408241)) (node (lf 96218878664843) (lf 53331750395921) (lf 13577380161131920359472) (lf 136349911810076))) (node (node (lf 10403029131) (lf 4094074931) (lf 66526963769369) (lf 2056415)) (node (lf 954862087250813074) (lf 139100906021037) (lf 106390194929471084095537232) (lf 3342661)) (node (lf 15100813457) (lf 113813212455051) (lf 1630362445917470794) (lf 3473785)) (node (lf 7315365933) (lf 123709085524113) (lf 203417436438578) (lf 113261912113206))) (node (node (lf 25839664226315) (lf 12282388647) (lf 9150562459341049888920) (lf 3416479)) (node (lf 48930482233367) (lf 1679561) (lf 1013431976446263456) (lf 3359067)) (node (lf 100617059377319) (lf 15906513101) (lf 68727060930667) (lf 3539327)) (node (lf 1360113478899384334) (lf 14228807826) (lf 138554908508340) (lf 123159127523406)))) (node (node (node (node (lf 2617368583) (lf 138553901154406) (lf 2617368583) (lf 2617368583)) (lf 97318524493969) (lf 12617996333166656897094) (lf 16712016089)) (node (lf 97317584773263) (lf 1414163272303001642) (lf 68725987057693) (lf 3162411)) (node (lf 33537319477275) (lf 963883583378350214) (lf 1108013067185963206) (lf 3309929)) (node (lf 1908905) (lf 936862535504150670) (lf 1135039063399415980) (lf 128653061865496))) (node (node (lf 110511187435657) (lf 3959857203) (lf 1777753) (lf 139105067180221)) (node (lf 12013756563) (lf 33539064504349) (lf 6510338127) (lf 3359035)) (node (lf 53328528777241) (lf 14564270217) (lf 136904835915977) (lf 3539313)) (node (lf 129205167055019) (lf 62128917192721) (lf 132506789224625) (lf 1523770))) (node (node (lf 13624270987) (lf 12685058227) (lf 119311441764505) (lf 8658067569)) (node (lf 47832447000599) (lf 12684992669) (lf 106390194929471083827036192) (lf 3359055)) (node (lf 1482921) (lf 1679437) (lf 130307900334251) (lf 3219847)) (node (lf 12685025453) (lf 8855378520966094717072) (lf 8121131093) (lf 128655075131446))) (node (node (lf 43433863553039) (lf 16577388711) (lf 1558297154291384346) (lf 3547567)) (node (lf 10268893333) (lf 1630279) (lf 194620672491619) (lf 3490139)) (node (lf 127005338427527) (lf 15906480269) (lf 68727060930637) (lf 102264245534736)) (node (lf 97318524477583) (lf 6241853525) (lf 16577781975) (lf 136353267253326)))) (node (node (node (node (lf 9597689991) (lf 136355548954736) (lf 9597689991) (lf 9597689991)) (lf 132503030849681) (lf 119311441748167) (lf 16846250171)) (node (lf 7674638256168252850316) (lf 103916399648939) (lf 123709890863261) (lf 3408175)) (node (lf 85837127663781805736280084) (lf 5973286983) (lf 1108012517094375590) (lf 3441003)) (node (lf 58827026571307) (lf 1712209) (lf 1974385) (lf 1277980))) (node (node (lf 1138699) (lf 3691405331) (lf 66526963769431) (lf 1139548161054703836)) (node (lf 15944596496403) (lf 68723570745373) (lf 15101321431) (lf 3506491)) (node (lf 10805813401) (lf 5302231115) (lf 132506789159081) (lf 3473779)) (node (lf 1053937981860438154) (lf 123709085573321) (lf 132506722107568) (lf 1884262))) (node (node (lf 15944059559947) (lf 2007221) (lf 136903762043081) (lf 8657969249)) (node (lf 118207768879239) (lf 139100905906333) (lf 123710025113761) (lf 3490127)) (node (lf 30239724216359) (lf 6241787981) (lf 138004481728683) (lf 3441021)) (node (lf 15906349229) (lf 696403) (lf 68727597867061) (lf 113262180548666))) (node (node (lf 113809185431687) (lf 1499289) (lf 6510321749) (lf 3490073)) (node (lf 14563942553) (lf 47834057990151) (lf 57731273482279) (lf 3408225)) (node (lf 1035923583082487942) (lf 44535523106831) (lf 13429788193594314162220) (lf 128652524994576)) (node (lf 96768768655502) (lf 16443416787) (lf 2039929) (lf 128657222615126)))) (node (node (node (lf 13355835527) (lf 11879653521) (lf 118211661586583) (lf 68727329366077)) (node (lf 1812127763) (lf 138001260109995) (lf 1135030266232471756) (lf 3522863)) (node (lf 6936696433977169445004) (lf 14027399367) (lf 66527500755017) (lf 3244397)) (node (lf 58827831861259) (lf 62128917192783) (lf 13577380161132188991568) (lf 123155772080156))) (node (node (lf 2885902347) (lf 102266796671155) (lf 66526963769429) (lf 1139544861982818492)) (node (lf 99516339626131) (lf 16980091067) (lf 1843297) (lf 3178821)) (node (lf 15100813469) (lf 58829174300683) (lf 1117024664621220008) (lf 3375481)) (node (lf 4094009387) (lf 132505178595473) (lf 7852417075) (lf 2064508))) (node (node (lf 918820095555379338) (lf 170427993702438) (lf 123709622493337) (lf 3227907)) (node (lf 963870386017198226) (lf 12685025441) (lf 123709622460577) (lf 3424599)) (node (lf 56628540203047) (lf 14832738507) (lf 1062978719843958954) (lf 3408255)) (node (lf 26941189349391) (lf 679955) (lf 139104664330421) (lf 128655343566906))) (node (node (lf 783705509597364358) (lf 16711590041) (lf 8389369941) (lf 3293473)) (node (lf 3959644179) (lf 12027736550504451858438) (lf 1612345298024710182) (lf 3162467)) (node (lf 7046832169) (lf 12322848423588720590862) (lf 139104127639757) (lf 85772107743256)) (node (lf 62125695688749) (lf 14564368533) (lf 1693419988130267224) (lf 126458870415456))))) (node (node (node (node (node (lf 1204363) (lf 128658296356966) (lf 1204363) (lf 1204363)) (lf 97318524526737) (lf 48934106587159) (lf 16712130777)) (node (lf 44533509398537) (lf 1531963) (lf 68725987057749) (lf 3326245)) (node (lf 85772310036618) (lf 118211393151111) (lf 135805190037671) (lf 3457383)) (node (lf 1450153) (lf 122609573945487) (lf 132507057627309) (lf 117657945423896))) (node (node (lf 22541666230281) (lf 1466419) (lf 9076770979996205891734) (lf 139105067245805)) (node (lf 10403111059) (lf 1126003273486385306) (lf 1826911) (lf 3473719)) (node (lf 8117414157133615890572) (lf 15638077641) (lf 136905372803303) (lf 3441009)) (node (lf 129204361732267) (lf 62127843418129) (lf 132507057856721) (lf 138548935098396))) (node (node (lf 13624254603) (lf 7852236853) (lf 66526426767385) (lf 2023647)) (node (lf 1237015) (lf 139100906021021) (lf 106389051217826615441096736) (lf 3162439)) (node (lf 1008894837687255184) (lf 129206509461643) (lf 1630362445917470762) (lf 3506553)) (node (lf 11879686315) (lf 132506252353681) (lf 203416228479026) (lf 117659958689846))) (node (node (lf 43431850270731) (lf 12282388631) (lf 6241804315) (lf 3449251)) (node (lf 10330320810210796666888) (lf 1745097) (lf 1013430876934635680) (lf 3391835)) (node (lf 127005338443943) (lf 14027432077) (lf 62129722712141) (lf 83572547584016)) (node (lf 1360112928808026126) (lf 14363025554) (lf 16712130791) (lf 126457662455886)))) (node (node (node (node (lf 4764852231) (lf 131957099724906) (lf 4764852231) (lf 4764852231)) (lf 132503030849705) (lf 12617996333166656897046) (lf 1121531563521933528)) (node (lf 114909770817679) (lf 1414163272303001626) (lf 139103322218709) (lf 3244331)) (node (lf 33537051025429) (lf 1035941177416278150) (lf 1108013067185963174) (lf 3342697)) (node (lf 15637749897) (lf 999913480378728590) (lf 1080994218401956012) (lf 131951596797976))) (node (node (lf 756688309946753158) (lf 3557187603) (lf 53332287348821) (lf 139104664527069)) (node (lf 14161240211) (lf 33539064438813) (lf 778327) (lf 3391803)) (node (lf 53328528777233) (lf 15638012041) (lf 136904835915945) (lf 3359091)) (node (lf 129204361715851) (lf 123709085573325) (lf 132506990739664) (lf 1687630))) (node (node (lf 11476885643) (lf 16443154611) (lf 123709622509769) (lf 8658067553)) (node (lf 47832446984211) (lf 16980091053) (lf 123710025212121) (lf 3408207)) (node (lf 1482925) (lf 5436448843) (lf 138004616011947) (lf 3375485)) (node (lf 11879686285) (lf 8855446076609772716176) (lf 8121131061) (lf 131953610063926))) (node (node (lf 43433863536647) (lf 1107986125593821334) (lf 1558297154291318810) (lf 3383707)) (node (lf 10805780631) (lf 47834058006599) (lf 1884387) (lf 3539291)) (node (lf 127005875298439) (lf 8707854109071898132620) (lf 68727060930605) (lf 113259361976336)) (node (lf 96218744414351) (lf 7852499029) (lf 16577781943) (lf 138552290541646)))) (node (node (node (node (lf 13355786375) (lf 138554572243056) (lf 13355786375) (lf 13355786375)) (lf 11879686289) (lf 119311441748119) (lf 138555311341754)) (node (lf 7674638256168252850312) (lf 138001394393267) (lf 139103322218653) (lf 3440943)) (node (lf 85837127663781805736280076) (lf 7047028807) (lf 1908841) (lf 3457387)) (node (lf 32438747488267) (lf 53331750412365) (lf 70926084186217) (lf 100066027552796))) (node (node (lf 1812062219) (lf 102816619602099) (lf 53332287348761) (lf 1139548161054703804)) (node (lf 29139004497941) (lf 12685107381) (lf 15101321423) (lf 3522875)) (node (lf 123705863938201) (lf 7181279307) (lf 1117024664621465768) (lf 3506547)) (node (lf 1053944578930204810) (lf 132505178595529) (lf 1085497268139327664) (lf 1917034))) (node (node (lf 95118293049483) (lf 16443220149) (lf 119311441666201) (lf 3162371)) (node (lf 118209782145171) (lf 9298010295745849426076) (lf 123709890961617) (lf 3539279)) (node (lf 56628003282983) (lf 7315529805) (lf 138004481532075) (lf 3539325)) (node (lf 15906218125) (lf 5704933395) (lf 139104933028053) (lf 117660227125306))) (node (node (lf 113811198713999) (lf 2039991) (lf 6510321741) (lf 3244315)) (node (lf 7969714099905612644488) (lf 56630151012359) (lf 1612345848116297798) (lf 3440993)) (node (lf 1035927981128999046) (lf 43435743043599) (lf 139104396091627) (lf 131951059927056)) (node (lf 96218677297294) (lf 14295916693) (lf 13872528070710125199448) (lf 131955757547606)))) (node (node (node (lf 11208417415) (lf 16174686377) (lf 135804116164759) (lf 14020102025498824900700)) (node (lf 5570453523) (lf 138001260044443) (lf 1008927826794610844) (lf 3391797)) (node (lf 8117288054694580748428) (lf 14564270279) (lf 66527500754985) (lf 3309933)) (node (lf 10994520702001000833034) (lf 53331750412305) (lf 13577380161132188991536) (lf 126454307012636))) (node (node (lf 5033385995) (lf 100067639189650) (lf 66526426865689) (lf 1056863)) (node (lf 99516339658901) (lf 103916399665309) (lf 53332555800657) (lf 3195205)) (node (lf 10805780625) (lf 7181262859) (lf 1925227) (lf 3408249)) (node (lf 7315234859) (lf 132506252353741) (lf 6644457523) (lf 123156980039726))) (node (node (lf 918828891648401546) (lf 170427993702422) (lf 136904298930377) (lf 3293443)) (node (lf 963870386017198214) (lf 1450145) (lf 1013431976714764496) (lf 3473751)) (node (lf 56628003266567) (lf 15906480331) (lf 1126029664986939562) (lf 3441023)) (node (lf 26941189316623) (lf 118211795902611) (lf 138555110105300) (lf 131953878499386))) (node (node (lf 927820697673220230) (lf 1384601) (lf 6241820701) (lf 3178789)) (node (lf 3959644171) (lf 118211393167559) (lf 128108608643271) (lf 3309923)) (node (lf 10920940892388331929608) (lf 12322848423038629232654) (lf 139104127639725) (lf 1245208)) (node (lf 26941189333009) (lf 16443482325) (lf 1693423836756508760) (lf 128657893703776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c0a40dc32505d5 0x1d0c34b481d8eb6 0x200a410c705103f 0x1e2a411c7fd0a32) (w 0x11143c74825888a 0x1f2413c8151002 0xecc1c748298096 0x20943fe43b380ee)) (q (w 0x1d0c3a048259016 0x1d043a187269057 0x20be22b82ea905b 0x1bda349c75b0d25) (w 0x1d063a086f78e86 0x14642fb4831899a 0x19bc3ac86409067 0x20d63ad873c8cdf))) (q (q (w 0x1d6241bc75b0de5 0x190437988398eb6 0x1cf241ec4cd1077 0x20cc27b883f903a) (w 0x1d6c35648418a32 0x20241d687728d5b 0x1ee41d687689087 0x211e3348706908b)) (q (w 0x20e439e484989fa 0x17e2425c6411073 0x20d4350484d8e7a 0x213e0c2853c906b) (w 0x206a428c0190721 0x21561c8885386b6 0x1d6442bc75b0e45 0x216e32085a510b3)))) (q (q (q (w 0x15cc360873b0e39 0x6b40fb457385c6 0x217e0ae81e090bb 0x1902349c6930e45) (w 0x19b43b247638ec6 0xbb41c848618c82 0x1ea40d687ac90c7 0x215642a839290cb)) (q (w 0x78a433c4a90f65 0x1ea43d688698332 0xc84282853a90d7 0x21be1a2838a90db) (w 0x21c62da83650b61 0x21ce18e83250851 0x21ba381c8570e05 0x1342af486f8c8a))) (q (q (w 0x72c31b487583e6 0x15dc2d748778392 0x214e1f8885290f3 0x1f8a43dc5770ab1) (w 0x9e40a8487d8576 0x21f6168887c90ff 0x1922440c3b909c9 0xb443de48838bda)) (q (w 0x1be637d86f8910b 0x1392369c72b0da5 0x1bec36a48878786 0x1a9234dc69b0dab) (w 0x1d6c37246678cce 0x1ad2444c6f30dcb 0x1d4c357488b8cd6 0x222e44586ec911b))))) (q (q (q (q (w 0x1b12372c6e50e9d 0x223e34382e30cc6 0x124c24783b505d5 0xe2a448c4e109ca) (w 0x1d7c3204893860a 0x124c1d784e28ebf 0x2244230845d05d6 0x21843554895896e)) (q (w 0x124c24782ea90c3 0x22660e882e0912f 0x21fa44dc2cf0c76 0x1134417489d84fe) (w 0x20be0b581f0889b 0xbaa44fc6690d31 0x12c43d748a1875e 0x1a863ad86a09147))) (q (q (w 0x1b72335c66b0d51 0x1d6c36c48a58e86 0x1d82453c73d0db3 0x1a6632086990e56) (w 0x19b434e48a983ca 0x22ae45286d08d3b 0xb82456c1a503e5 0x22c616788af840a)) (q (w 0x98a459c4350f75 0x1d4c3a848b58466 0x22e61058150916f 0x54245dc2b91139) (w 0x22ec3e148bd840a 0x22fe35e82e29177 0x1a1a460c27f02a1 0x1712331c1490cc6)))) (q (q (q (w 0x1922332c6650e62 0x12d432446878c26 0x22f610588bc9187 0xa8a462c2bd0549) (w 0xa9a463c2a5009e 0x22464c2bd0c26 0x6b40f848cb8356 0x18540d6855e919b)) (q (w 0x234644686a2919f 0xa3a469c263051e 0x12dc32448d58466 0x23661e1889691af) (w 0x1b6c46dc7530dcd 0x1ef246fc46d11bb 0xc141c848e18c96 0x1fbc1dc881691c7))) (q (q (w 0x193c325880291cb 0x23a632987ba91cf 0x195440148eb8f66 0x194c3e848ed8ca2) (w 0x207c35248ef8f92 0x207e10c82e08d4b 0x13403e48f1859e 0xbaa479c3910716)) (q (w 0xebc271838b06ba 0x23de25787b091eb 0x8242d981cb03e1 0x146427d48f98772) (w 0x23f627587b691f7 0x23fe3fe86531015 0x240603c81ab03e5 0xd0c0d385810ab9)))))) (q (q (q (q (q (w 0x16c4193853a8b03 0x194c40a49038b66 0xa8a476c8ed1002 0x16d2482c2b7046e) (w 0x1ca2483c3250656 0x121440247298cd2 0x14a419849098f3a 0x7542af490b876e)) (q (w 0xd942c9490d8392 0xb9c17483ce921f 0x244e3ad87109223 0xc241c849158e7a) (w 0xac40cc8290922f 0x52c0a782849233 0x24761e884229237 0xd2a399c7430e65))) (q (q (w 0x247e1c8839306b6 0x1cba388c8570e21 0xd942c8472f8eb6 0x6343adc5b50b62) (w 0x248e2e586229243 0x5ca492c66d0e71 0x1cbc39141738306 0x24a63a986a2924f)) (q (w 0x94416b492b8e62 0x24be39e85fe925b 0x24c612582510549 0x22dc39f49338c86) (w 0x24de2fc861f126b 0x19fc49cc74b0cad 0x66c49dc1490002 0x145c2fc493d832a)))) (q (q (q (w 0x25062e685fa927f 0x1eea4a1c4450bf5 0x1d4c39849458b96 0x251e397873c8e63) (w 0x16ca495c92b04bd 0x6640f3494983f2 0x25164a287bc9297 0x195e32c86570001)) (q (w 0x1c9232cc31d0621 0x841c8494d916e 0x25462e585c4929f 0x254e13088350bfd) (w 0x19661c98659071d 0x1abc4aac7530d29 0x255e119825e8d5f 0x1f063f081990f81))) (q (q (w 0x5744acc1f70f51 0xedc175495b82a6 0x257e0ae81e692bb 0x13f2336c66d0d6d) (w 0x1ab43a746b782ba 0x258e246861e92c3 0x1582334c6690d4d 0x156a4b2c04f00a2)) (q (w 0x1342b049678ac6 0x8042d249698096 0x14642ff496b875a 0x25be2bb855a92db) (w 0x7ca366c8570d99 0xaac31c4857835a 0x16924b9c5c912e3 0x234412e4975875a))))) (q (q (q (q (w 0x25de2bb863491a3 0x13ba4bcc5e709dd 0xbfc1e7497b8bde 0xf3e3238393071e) (w 0x108a4bec3fb0bc5 0x18e24bfc44d01a6 0x1c5a4c0c4730b92 0x95c31a47178e56)) (q (w 0x7340f9472b8c76 0x6040f949838392 0x261e12785e2930b 0x974334c6690e0d) (w 0x95c2f1470789fa 0x15224c4c63b0c6a 0x1d4c389498b8332 0x18da4c7c6a3131b))) (q (q (w 0x16ac2c749918b92 0x26562b1863a9327 0x16ba4cbc66d0519 0x1a4c0f149998a52) (w 0x1c4e4aa87128d27 0x1b2a4aac3ff0c75 0x172c3f746cb8e96 0x26761dc84de9337)) (q (w 0x2624cfc1f903e9 0xaf431c432d865a 0x25b631f896c9343 0xbaa4d1c5650c49) (w 0x10ac21282ff0892 0x109418f830e934b 0xbfc21449a78856 0x15942d149a9889e)))) (q (q (q (w 0x1c163a187049357 0xbaa3a1c3050725 0x21cc21289ad87f2 0x24942e3487386c6) (w 0x214c21449258d56 0x16cc0c4853a90a7 0x1441a549af8b5e 0x112422782ea9363)) (q (w 0x26d6183842a9367 0x26de13086a503c1 0xbaa4dcc3b90b65 0x251c2fd49bb88be) (w 0x1b9e49486e6928f 0x13e2494c22704dd 0xbaa41fc96d107e 0x9542f249bd87e6))) (q (q (w 0x10ec2fd49bf8c1e 0x16924e1c5cb1383 0x19a4130499f933e 0xfcc1f244fb89f6) (w 0x183c0c68538938b 0x22861da88a0938f 0x22624e4c89f03c5 0xe2a44cc90f03aa)) (q (w 0x18542ac49cb8772 0x5d60c18174939b 0x94417049cf84de 0x449c86bc93a3) (w 0xa401286bd85c6 0x3a407580b9016a 0x8c449d40258256 0xb3408e40b58452))))))) (q (q (q (q (q (q (w 0xaec252405780ae 0x61c14240b9857a 0xf0c175422985c2 0x24e61f883e48463) (w 0x274e00e842b0852 0x2756272836309c1 0x275e17282e908ca 0x1382447c88f0291)) (q (w 0x18d24ecc4e3064a 0x1ab439149db87f6 0x277618f830c8d5b 0x128625082e90945) (w 0x183a251c3ad0999 0x142427749df831a 0x5141e084e28a13 0x190441c85fa93c3))) (q (q (w 0x13224f1c5cb1073 0x236c3ae49e59076 0x27a6320846b13cf 0x27ae254864f08f2) (w 0x97a4f6c5ed09dd 0xf64119846d0dce 0xcd419d86bc8dcf 0xcee2288424866b)) (q (w 0x137c270813b0799 0x16424f7c2e905ce 0x87c2d849f186d2 0x27d62b2854493e7) (w 0xca4e5c4b71395 0x5e0c580170646 0x1af24fbc5270b69 0xbaa1e9c3db07a6)))) (q (q (q (w 0x16d21edc46108ba 0x116c4dd46bd8a2e 0x8c61df82309377 0x16d42d781d113e1) (w 0x93c12b82a293f3 0x111441885fe93f7 0x5401948318a32 0x10aa4fec099012a)) (q (w 0x7da4ffc4b9060a 0x6c4794985930a 0x1241c74a018722 0x22242644a0380a2) (w 0x15f42ac4a0588da 0x19ac3704a078686 0x1322504c25f0cd7 0x167236ec6dd0dee))) (q (q (w 0xe6c26646f7873a 0x282e3ae86408737 0x2792506c48d13c9 0x1d4c3ae4a0f88f2) (w 0x187c3a8c6410ea2 0x1b1636282e28ebb 0x2252508c74f0c41 0x169c3074a138286)) (q (w 0x1d6441b84c4942b 0x167438184f68eb3 0x1b8637d86e08e07 0xa4c41bc66d0ec9) (w 0x1aec3554a178c82 0x190412f87650d57 0x109250dc0cd1433 0xe2a50ec4210042))))) (q (q (q (q (w 0xe2a50fc2ed072a 0xa3a510c38f003a 0xee45104a238562 0x28741878420944b) (w 0x28a62168420944f 0x28ae1c58a210621 0x137a516c451138d 0x212c4194a2f88a2)) (q (w 0xda41b284de9097 0x28ce50a84de9463 0x13da42cc8590c81 0xccc2b04a358a32) (w 0x1454010826e946f 0x28ee0c1850e9473 0x1b041714a3d8a5e 0x16744a6861e8d83))) (q (q (w 0x143c011830c929b 0xc2428a4a3f8a1a 0x143442785149483 0x290e293860e909f) (w 0x28aa522c3330abd 0x1b0c1714a478686 0x15ce0e185728d87 0x1902524c451144d)) (q (w 0x1bec37647598eb2 0x20de41b86408ddb 0xd22525c449144d 0x29362ad855900a6) (w 0x169241bc837051d 0x11b2527c1f9072a 0x13924f3c64113ce 0xa92528c4e307f2)))) (q (q (q (w 0xbcc1bc4a538576 0x267625b899c94ab 0x16ba52bc3050841 0x12e44494a598a4e) (w 0x290e2f38a429127 0x28ba4ffc5ed13fd 0x19444194a2f896a 0x22ee13a88ba9067)) (q (w 0x26d2485c3011215 0x12d44d449b58972 0x250e32989429353 0x2102512c4b71449) (w 0x12dc44848418ca2 0x128e32a84a29123 0x27ba51ec5e71479 0x12a450749ef8922))) (q (q (w 0x28162548a04941f 0x20c247ac2e511e9 0x197c00048318ca6 0x198633080008cbf) (w 0x232dc65b0001 0x19fc0a440018cba 0x19fe34081488cbb 0x522340c6830291)) (q (w 0x1a2c0bf41498d0a 0x92634f824882ff 0x1902171c6bf05c5 0x1d8432046838eca) (w 0x9263a982488c83 0x19e233ac6fb0ce9 0x1aec33d46798df6 0x5fe35d817e8cf7)))))) (q (q (q (q (q (w 0x1b1a342c74b0df9 0x1d2c344468b8e96 0x1a363a5868c8d13 0x19fa32dc74d0cb5) (w 0x1d34171467f8e9a 0x639d800085c7 0x1b02340c73b0d01 0x1bc433e469f8e76)) (q (w 0x197e378865e8cfb 0x198235dc6f10d85 0x61443646618d72 0x1afe1fa89868d73) (w 0x2692360c3651325 0x193c50746c3896a 0x1b9e25786e68d8f 0x2952378c2ed0715))) (q (q (w 0x236c36746fb8672 0x52c29d85b48dfb 0x26bc39dc59103a2 0x1d3607d8a228e97) (w 0x16ca3a9c66f1099 0x13c0da476186d2 0x1405589ce8ecb 0xa94027810690db)) (q (w 0x264e42c85a2930f 0x229e2fd88a7081d 0x26ba4d2c8ab06fd 0x23742384a0f8b06) (w 0x2956026834a9447 0x164252dc3910716 0x29762d785b503a2 0x163a52fc7170c81)))) (q (q (q (w 0x11ba530c63903aa 0x121407d86250dca 0xb3417046e58562 0xf8e05583e294c7) (w 0x138a380c6610e01 0x299624a83c10276 0x18ea533c21902a1 0x15944c94a69857a)) (q (w 0x29ae15582e09327 0x1bf42354a6d83f2 0x229e06688a694df 0x1c22516c5e91459) (w 0xbcc27b846b0dda 0xa040a847098672 0x1d72539c27b14e3 0x150430f4a758aca))) (q (q (w 0x150645b846b0b82 0x11b253bc0fb13cd 0x29e6311874d0b7a 0x164a53dc2c70c71) (w 0x3342074a7d8396 0x2a0600d800894ff 0x1c32177c2ef0669 0x15dc526470d8d76)) (q (w 0x2a162f786489507 0x7142b886bb0e3d 0x15c638084ec838b 0x13ac419891513e9) (w 0x18c43147018b96 0x15bc2b6888e8e3f 0x218e27587028adf 0x245610c82b905c1))))) (q (q (q (q (w 0x1672543c8590b39 0x9440a84a898aca 0x298653086349517 0x1092546c527147d) (w 0x3ec53c4a8f87a2 0x2c44364a79890a 0x95e12b863a90db 0x1ba2548c2270549)) (q (w 0x7e41704a938e66 0x27a619c89e8952b 0xbf254bc35d0ab1 0xe743ac42fd801e) (w 0x126424d82ea8eb3 0x2a6e27485c69533 0x276a390c6630e41 0x2a764c489db87f2))) (q (q (w 0x108254fc5650c3d 0xf92550c2ed07a2 0x2a8e21484210156 0x1922552c5ed135d) (w 0x88c1704aa78c2a 0xc8418e85ae9553 0x16cc19385b09557 0xdec17e8378955b)) (q (w 0x2abe11185b485fb 0x15ca164c2c902a1 0x14642ce85a506b2 0xd641a885448ae7) (w 0x1c3e331870e86a3 0x143a54fc5cb153d 0x8fa558c5150642 0xaa41538ab3849a)))) (q (q (q (w 0xc941958878956b 0x6c408282a6956f 0x2aee11884e29573 0x1d9255ec2f30819) (w 0x164a55fc2a5038e 0x2b062b089cd0352 0x2b0e15c81a9054d 0x12d455d844909c1)) (q (w 0xb9c18e8aa2958b 0x17b41818aa2958f 0x14a452e4ac985ce 0x31c5474acb85ca) (w 0x293429484ee951f 0x2b36308857710f2 0x29f2567c5e70c91 0x29f62ac856106d2))) (q (q (w 0x686340868f0341 0x5c2340c83b0995 0x160c31a4ad18046 0x143c568850c95a7) (w 0x9bc125824095a3 0x2b562bc85588483 0x112e22a844b05d5 0x290c56bc3ff137d)) (q (w 0x206a56cc5270bce 0x26fa40dc3f906c6 0x16ba56dc2e70a62 0x61c0a84add8af2) (w 0x15fc486863a95bf 0x2b8e2be82ea95c3 0x2b962b182d10c75 0x2b9e2bf82c50c75)))))))) (q (q (q (q (q (q (q (w 0x2ba62ec82c10c71 0x2bae15380ad047d 0xc9c4df4aed8546 0x1a340cf4aef85ce) (w 0x1ccc2e0468d8cba 0x18445674af18ebe 0xd6c1ae8a2e95e7 0x14e40a685e495eb)) (q (w 0x2be6118887895ef 0x2bee2f484b51545 0x2af257ec6110c91 0x8c456e4abd87b2) (w 0x2bfe1ca85b295bb 0x18da544c39d1511 0xccc3784b018b0a 0x29e61588a788de3))) (q (q (w 0xbaa581c3050a19 0x72c0d94b058686 0xbb427584f6960f 0xc1c42884289613) (w 0xb9c2eb89c690a3 0x2c3603983929617 0x1ce03a80730011 0xd0645f86cb0681)) (q (w 0x1b2e2bd821b0b65 0xa9253fc43714fd 0x8ac2e14b0f8152 0x15f44c445d18ba2) (w 0x25da588c61105d6 0xbfc5514b138c22 0x12c1c74b1585ce 0x2b561a18ad4962f)))) (q (q (q (w 0x1b223a0c7410991 0xb2c0a842e385c6 0x127a58dc2cf1633 0x56427c4b1d85ce) (w 0xb4431c4b1f8a3e 0x2c8e17684f69643 0x26b2592c01b02e1 0x85c44e4b2786ba)) (q (w 0x2cae15e82e11653 0x2cb63b186ed08dd 0x16ba597c3210715 0xd0c1c54b3186be) (w 0x25761d8895c9667 0xbac1db853114b9 0x291e1728a46966b 0xc144498a550721))) (q (q (w 0x2cde17f8a5a94ab 0xb8239dc35f0e75 0x2ce610c85b303aa 0x26ba598cb3114b9) (w 0x14ac4f9473b8e76 0x2cf61ae89bc9677 0x152a59fc31b09ed 0x24e44ff419d833a)) (q (w 0x10a40558a569683 0x2d0e18285ed0972 0x2d1605780a713fd 0x2d1e286832b109d) (w 0x26225a4c6e10e6d 0x5424c4c2e90b06 0x6040b84b4b8b0a 0x2d3e174858e969b))))) (q (q (q (q (w 0x10325a8c3d9081d 0xf942114b5387b2 0x2d5647980050032 0x2c425abc88b0521) (w 0xc7c52d4b11912e 0x2d6e2f1863c96b3 0xb9418f8ab714b5 0x2d7e2f48b1496bb)) (q (w 0x225a5b0c889098d 0x2d8e27284e308be 0x29be19c8a6f0df5 0xa4238cc6d50e31) (w 0x1aac1304b658cda 0xbac1b485ae96cf 0x2dae06686e696d3 0x19225b6c58514e5))) (q (q (w 0x8cc4694b6f8bd2 0x2dc6293850c91a7 0x18da5b9c3af1375 0x174c2b74b7583a2) (w 0xd8402f456f8baa 0x174e07d846c86c3 0x175600f80ab0011 0xaa25bbc3d91409)) (q (w 0xac43124b79835a 0x10a41f8885496f7 0x27925bec9b5060e 0x12441754b7f888a) (w 0x2e0e26f8b81892a 0xaa21d9c3430765 0x18ea5c2c2a7049a 0x7b45a64b87891e)))) (q (q (q (w 0x140c0f84b4d8036 0xb1e163863a9713 0x2e2e30a81ad054d 0x7ca5c6c5ad03e9) (w 0x140c5c64b8f8412 0x2e4603c8392971b 0x2e4e4c2817703ed 0x237a5cac24d0c71)) (q (w 0x26ea46fcb5307b2 0x143a5cbc45b15ba 0x153c3244b9982ce 0x158c57f4b9b8b66) (w 0xf8e1f883e295ff 0x269617989a51579 0x288e1ec8a231579 0x2e7623888dd0819))) (q (q (w 0x15842ad835f0691 0x2e861dd84e2973f 0x4825d1c21714c5 0x190c1634ba58206) (w 0x2e9e03b81f4858f 0x2e92164c2cd0591 0x2840934ba5817a 0xcbc4fe40a18246)) (q (w 0x5da0c7c099031e 0x59c0f8432f830a 0xae415b81509753 0xa9c05682a29757) (w 0x1bcc36c8b50975b 0x4bc3ca44c7898e 0x24644b089a2975f 0x129c32449198562)))))) (q (q (q (q (q (w 0x2b5e56b860e9763 0x2bde4df8af7138d 0xe2a493c9270b39 0x93c11f4bb3876e) (w 0x2ede2b185a2976b 0x2ee621085d50851 0x145428b815312a5 0x19a427e4bbb8a1a)) (q (w 0x824481466984c2 0x1a740f14bbd8296 0x26ac0cc8692977f 0x2f061ad83ca8d27) (w 0xe425e1c0a90011 0x6ac55a485390a6 0x14540c28170978b 0x8cc12e4bc78a1a))) (q (q (w 0x1abe35782909793 0x10a25e5c1990ffd 0x2f3618389b507e2 0xa3a5e5cbcb0fb1) (w 0x61c11248d191a2 0x15845838558979f 0x2f463898548960f 0xc1428a4bd383c6)) (q (w 0x2f1e1828bc697ab 0x24ea0bac1750481 0x17020afc15f02ae 0x8043b64bd789d6) (w 0x2f6e11985c497b3 0xbea5eec4ef0ab9 0x1a740f042e385c6 0x1d0c42989fe97bf)))) (q (q (q (w 0xc842144853860a 0x24d42fc4be18656 0x2f8e0ea8592926b 0x2f9600d801d0a29) (w 0x16d25f3c5cb0bf1 0x5743fe4be9831a 0x2974190839097d7 0x149c28743b7876e)) (q (w 0x1af61ca86bc94bb 0x2fb627284911141 0x925f7c5530695 0x184c31a4bf18cea) (w 0x2fd62c4863a97e7 0x2fde0cc84eb0a8d 0x225a5fccb7316c5 0x2dcc2714bfb8602))) (q (q (w 0x24a60a9892897fb 0x235a5ffc3210621 0x13ac2e14c018c22 0x156c1af85609807) (w 0x301e0368768980b 0xbcc1be4c098f5e 0x30361d085a49817 0x13225f5cbeb0f91)) (q (w 0x15ec2ad4c0f891a 0x304e1ce837a9823 0xa9a37bc6550ded 0x2f8e602855b17c6) (w 0x1a424cbc9970d05 0x29a2348c19f0cbe 0x1bf41bd4a698c26 0x7c40248a808dfb))))) (q (q (q (q (w 0x8fc1524a8183e6 0x305e11f82a0982b 0x30661538bad1501 0xffc2f14c1b8346) (w 0x54260ec63b0c6e 0x1d042fd4c1f8346 0xaa40e482a48e83 0x308e558830c9843)) (q (w 0x7c2612c2510545 0x1452613c1870306 0xb145764c2985da 0x25564aa85e29857) (w 0x2ef2015c02b01ed 0x260c1534c2d8b0a 0xb9c1f24c2f8346 0x3092618c429061e))) (q (q (w 0x25542f04c258496 0xe7c1d687ea92ab 0x11e423d87a69867 0x30de2bd8902986b) (w 0x1df249cc9391861 0x14ea618c7a5088a 0x8c42da4be197c2 0x4c41d688309873)) (q (w 0x30ee278850e9063 0x30f63ec847b0f31 0xde261fc5770b61 0x2b241754c418672) (w 0x138c1b381269887 0x18545cf4c45892a 0x2d0c3068b02973f 0x31261ef82ea988f)))) (q (q (q (w 0x1dea60ac9311829 0x2a460b4c4b8b96 0x1b745a84c4d8542 0x25c1b380608dbb) (w 0xda42c740978122 0x18e431b81ad189f 0xa82628c255184a 0x82c0a882b70472)) (q (w 0x7d2629c1eb040a 0xdac02f4c558306 0x2e7e0d68b9e98af 0x158262cc6451849) (w 0x13c42884c5b835a 0xadc613815098bb 0xb9c2524c5f8572 0x30d44844c6185ca))) (q (q (w 0x318e63089d89213 0x18e2632c5650f6d 0x319e31b8c4f989e 0x31a60f881ad0eb5) (w 0x314615b861318a1 0x31ae2128a1d01b5 0x31b65f2816d03e9 0x30ee32186151875)) (q (w 0x31be1e083c505d5 0x31c600c801f03e9 0x31ce107820902a1 0x2a641b18897093d) (w 0x18ec43b8c7587fe 0x31de0e481cb0c8a 0x31e60e581d103e1 0x6da63dc39d0995))))))) (q (q (q (q (q (q (w 0x309c63ec1f50096 0x31fe0c381830296 0x542640c5190b3d 0x2b2a10dc21b0442) (w 0x25da110c2e70462 0x18ea12bc57704ae 0x16c24bbc63718ea 0x8645564acb8a4e)) (q (w 0x1b541bd4c758b0a 0x320e25883390ec6 0x1d8c37c847b0995 0x31d41678976990b) (w 0x8c426f4c758b0a 0x32261ec85c6990f 0x18e431e86451465 0x15dc31b4a33912e))) (q (q (w 0x323613d81509917 0x1ed2647c2510c71 0xce42374c9191fa 0x292625a8a489927) (w 0xc3a64ac4b7154d 0x325e1f28aa3000a 0x2a1e3268565150d 0x151a64cc32b0a79)) (q (w 0x1a6c0f24c9b8332 0x229e21d88a6993b 0x16ca64fc4730c75 0x14b41754ca198ea) (w 0xa4013888e9947 0x329603b838e8053 0x296a653c4b70776 0x1914515831106ba)))) (q (q (q (w 0x201432988189457 0xb5431e48e791ce 0x212432042d59532 0x3ec596484989d6) (w 0x1f8421d8782965b 0x1f4421d87809953 0xc0118bb89957 0x32be193853c995b)) (q (w 0x32c621a843b0f11 0x32c43c884371005 0x1fc422287869963 0x32d6222877e9967) (w 0x32de17382e90799 0x32c66588cb30ff1 0x289a659c0d70011 0x7c265cc4210642))) (q (q (w 0xfd41f24cbb8096 0x2a865508470997b 0x7d243ac1af10e9 0xdb402f4cbb9976) (w 0x484093863b008a 0xb941ed8886997f 0x330e10f8a669983 0x33161dc83c71811)) (q (w 0x331e0c4818503e9 0x1d6a1dbc2e5076d 0xc8c0184cc98a66 0x85c10e81509997) (w 0x138c22488a0999b 0x33464d984e4999f 0x334e1188c6f0449 0x23da66ac5dd05d5))))) (q (q (q (q (w 0x7443604cd7880a 0xf8e20b83e28d83 0xd824e2c0af1389 0x17b45814047808e) (w 0x2b0e30a8ac286c3 0x1d0a574c61315d1 0x12e452b47438972 0x2ae630a8ab894af)) (q (w 0x26aa573c61115cd 0xafc5d249ab8c9a 0x2e9625c8bcc9607 0x268a491c64b1245) (w 0x12bc5a849a38c9a 0x95e308825696a3 0x2b1a37dc4b10df5 0x12c455e4ac7864a))) (q (q (w 0x214625c8850957b 0x2b8258ac4b91629 0xc945ae4ae18c22 0x2d7e25c8b5e96bb) (w 0x311a5e6c65518f5 0xba447a4c478bda 0x29262f48a4891eb 0x2952552c5e91549)) (q (w 0x19545444a558972 0x273e2f889ce9513 0x2b0248cc64d1231 0x12e44294ac18c2a) (w 0x31460a78c5090a7 0x332261bc14b186d 0x19444254c7b8296 0x278e32589e29097)))) (q (q (q (w 0x1d624a6c64d1299 0x12c451147598caa 0x2e762578b9c9447 0x24ba384c4b30e11) (w 0x1406f4cc98ca2 0x17b452b40dd81ba 0x295e2f68bd481bf 0x2d4a255c4ab14fd)) (q (w 0x11545af4a7f895e 0x2d4e2568c1288ab 0x23d25afc4ad1799 0x194454f48f5896e) (w 0x2f160038bc4953f 0x1d625e3c5ed178d 0x12c44f44759895a 0x2b361728acc93d3))) (q (q (w 0x2692257c4af11bd 0x12cc53748df8966 0x29be25c8b7c934b 0x15ca349c64d0d25) (w 0x72c2c745738ca2 0x2f36242892296fb 0xcba5eac4eb09f1 0x542609c0230a0a)) (q (w 0x1dea66cc5b303aa 0x6da66dc7ef073e 0x33760f88cbb0396 0x9cc66fc27102a1) (w 0x338e172859099c3 0x7ca672c15303e9 0xce446f4ce78aae 0x1fbc179880c91bf)))))) (q (q (q (q (q (w 0x5ac0b2890299d3 0x338e671853a99d7 0x2a02676cabd0f61 0x15542784cef809e) (w 0x143c558853c99e3 0x1ecc0a2876899e7 0x33de1ce83a119eb 0x206267cc1a70f6d)) (q (w 0x137a67dc80d0a32 0xb9c17483f3079a 0x33fe23d879499fb 0x6ca680c5cd0d89) (w 0x340e2ad855900a6 0x18da0d9c1c70365 0x185c3244d0585b2 0x1dc41d087e49a0f))) (q (q (w 0x342e03c80089a13 0x1b645a84d0d80f6 0xac449146d98de6 0x34465a887b09a1f) (w 0x344e2ad8c050b25 0x145268ac2711179 0xd1c32c4c239846 0x1ca45db46598006)) (q (w 0x345e5a887f0976f 0x152a68cc5cb0ff5 0xe5437d4d1b8672 0x347e173830e9a3b) (w 0x348630a81ad1831 0x3282691c38500fd 0xfd42124ca18b0a 0x349e00281069a4b)))) (q (q (q (w 0x51a694c0a7020d 0x182695c3bd0772 0x1dc049406186da 0x34be024807e9a5b) (w 0x53c48287650549 0x15dc5344905856e 0x34ce3098c1c9a63 0x2c0269ac5850c75)) (q (w 0xa8a69bc58512aa 0x12544d94d398396 0x34f611b81509a77 0x205a2f2c3f50bc9) (w 0x12143d24d3f8b96 0x6f60de868c9a83 0x41a346ca730f75 0x1465d682a700a2))) (q (q (w 0x2bda655ccab0f8d 0x68c5764af787fe 0x14e41938b2e9a87 0x351628c85f8965f) (w 0xfe01f8055022d 0x15615d81030541 0x18da08bc3390f6d 0xce44fa4d478c26)) (q (w 0x352e30a855a9a93 0x351a6a6c8fd0b85 0x12143ca495592aa 0x1afc4e286389a9f) (w 0x10ac18f89ac8d7f 0x137c3d949ad884a 0x40c08280089aa3 0x355621d8b509aa7))))) (q (q (q (q (w 0x351a6abc2c502a1 0x30945764c4f989e 0x313e3098c4e9ab3 0x184c4aa8b4f0bc5) (w 0x313c12a8b4f989e 0x2d3c0e889549ab7 0x344c0e8855a9abb 0x358610087689abf)) (q (w 0x1d6a384c3d90e11 0x1b845a84ce399c6 0x192c3a889229ac7 0x13e26b3c4851acb) (w 0x26e26b4c8fd0a32 0x82c5d44d6b843e 0x35be17987ae9adb 0xaac1408d650f75))) (q (q (w 0x219c15c82b702a2 0xaf43de87b3091a 0x35b26b8c2bb0f2a 0x3344a94d73835a) (w 0x190c5b849538876 0x184c16082a496e3 0x1f9c0ae87c49aeb 0x1c2627587089aef)) (q (w 0x2f460cc8bd110d1 0xa8a4b7c61112dd 0x149c5684d798c26 0x35f616781509af7) (w 0x1f743ed88df0fad 0x35fe19c87e491bf 0x18045b68d050b61 0x18d2682c6430c0a)))) (q (q (q (w 0x183444b84e10c8a 0xb6c2d886090a62 0x18345194d8185b2 0x16ba6c1c6090a62) (w 0x3616307863d09ae 0x16c46c3c2df09c1 0x19226c4c6450c52 0x362431d85af09a2)) (q (w 0x36046c18d850c16 0xb7c27344d19a0a 0x175c31782311872 0x160c4dd8d050c1e) (w 0xb6c2734d8189a2 0x14c42d38a33112e 0x160c4dd8d810c12 0x972268cd0509a2))) (q (q (w 0x13ac0ae8c9b131e 0xaf46bc498f8466 0xd4c1f5870c9467 0x170c18b817d0a4a) (w 0x13e427e854b0b8e 0x13ac0cc898f03c2 0x1a9c38b8847113e 0x8cc12e86a30e62)) (q (w 0xaf46a343eb82ba 0x7d404781468e1b 0x35e6002817705aa 0x360600481771975) (w 0x360450e8b6b0fe5 0x1e7c24f80fb07e6 0x1e2c16a87cb08e6 0x1b84255879c9b07))))))))) (q (q (q (q (q (q (q (q (w 0x255c37386a901f6 0x7c26c2c0cd07b2 0x1ec26c4c1530322 0x2d842364d8b9b0a) (w 0x1f241ec80fb086e 0x219c6c587970f8e 0x11b454985c696c3 0xf6411984eb01f6)) (q (w 0x1e043c6877d0f0e 0xfcc50e886716c2 0x360c6c082d505d6 0xd8c2398395155a) (w 0x10dc26347878b66 0x26f450e44c7819a 0x131c3eb8d81137b 0x1e1c3ec87830f86))) (q (q (w 0xd8c17081291af2 0x191430887a908e6 0xe54580870d0c7a 0x16cc30485270c1a) (w 0xa0c13b85b1155a 0x13444338d050502 0x2db453982cf0432 0x16dc3098c748e1b)) (q (w 0x8641678d470c12 0x16da3c3cb6d14e6 0x86431b860918ea 0x2c065b68a73059e) (w 0x219c6c284c70fb1 0x1f5c1f587f2898f 0xfac3c147d78fea 0x1f5c263878d0f16)))) (q (q (q (w 0x1f141ec89a4898f 0x131c3e687cb0f8e 0xef424f83f3144e 0xe5423985950272) (w 0x13ea263c12906c6 0x6643e644fb82ba 0x31c21247c78f86 0xb5426381468faf)) (q (w 0x16cc17085270c1a 0x184431485b1155a 0x17d43c38b010c8a 0x1344682828304ee) (w 0x2db453982cf0432 0x18242d842d58e1a 0x86416782d50c7a 0x54216acb6d14e6))) (q (q (w 0x18f410c84c784aa 0x1a02268c9f30b62 0xfac405470d8ca6 0x9c456887878fa2) (w 0x16543f0881102a2 0x23bc52f49a589e2 0x13ac433898f1936 0x297e3298b7e91df)) (q (w 0x2c0643387d90f06 0x1ff441288ff13c9 0x297c3c648ff90ce 0x2c0447f88ef0ffe) (w 0x13c4568887f10ce 0x23fe66f87a9134a 0x11ec3d088ef0f3d 0x263c3fe4a5f987a))))) (q (q (q (q (w 0x30f452f87ff0f92 0x13c40a8827115a2 0x21fc3c44a5f8f52 0x1dc63b8879d0256) (w 0x4be097812d0ecd 0x1e843cf88ef0f31 0x9e41388ad1025e 0x297c47f877102a2)) (q (w 0x17a097c7a909e2 0x1dc60938121008a 0x4bc3b8825302a1 0x88c10986c109c6) (w 0x4be2b1818705be 0x1ff2580c6531079 0x23be3ec87ff11de 0x1e343c1898f0f01))) (q (q (w 0x2c04412844516c3 0x5441388ad111de 0x23fc4d28a5f026a 0x219c3d4812909e2) (w 0x20441f587d091ff 0x20945b084450fc2 0x1f843c3881094bf 0x143c4778a5f1602)) (q (w 0x23fc13f82730306 0x4a427885950f52 0x4a441e478790ce 0x23be3dd865310ce) (w 0x1e0c3c088611791 0x1fb2430c653088a 0x14341b082ed1882 0x23fc656817691ff)))) (q (q (q (w 0x1f445e486a70da6 0x32c443087e11022 0x219c27888ef085a 0x1914656486182a6) (w 0x35fc1bc48ef8c86 0x14341b082ed0fca 0x32c447781770fcb 0x23be4338643085a)) (q (w 0x7ca3f2c8670fc9 0xc00d88ff836e 0xbb453f87f094bf 0x297c0bb850d0fca) (w 0x1aa436986e111de 0x1ffc3e48bc90d4e 0x54c13c88610fb2 0x338463f8cdd02a2))) (q (q (w 0x13c432186450f0e 0x3ec3ca47878ac6 0x228c62087ae8fcb 0x11c419c87ae8fe3) (w 0x1f943d648619146 0x1fc436788db10c2 0x94c20183d10f6e 0x60c176828505d6)) (q (w 0x1fc6278850f0a1a 0x5cc430ca5f02ed 0x263c3da41738306 0x1ea43d687b70f56) (w 0x158c3f8817319ba 0x33841e183b9072a 0x1e1c0a1813d09ba 0x4bc2da82e1072a)))))) (q (q (q (q (q (w 0x13442c285830c4e 0x1844321864505aa 0x18b42d8412f8c26 0x194c262417385b2) (w 0x86467044d1888a 0x5cc097862b0b62 0x18b633386d08c4f 0x1e2c3c3c15d1791)) (q (w 0x1be426887830f02 0x194c34187630d56 0x12f443387a9134a 0x7843528bc88f03) (w 0x1ffc3fe819902ba 0x23643df87c90fb2 0x2b440a882790f02 0x84c10c83950c4e))) (q (q (w 0x27cc2d885af03f2 0x5cc09784730c56 0x13c4309864305aa 0x1f94149412f8c22) (w 0x78c34d837a82e7 0x1a6e5ef86828c4f 0x1a963e8815d1015 0x19023c0c3bd0b69)) (q (w 0xdb42c947bf8c9a 0x1fc606a80088b27 0xb82477c3d917b5 0x26960a2898f8422) (w 0x1192054c0a90849 0x85c17043fb87f6 0x19341d0899293e7 0x2d5e5ab846e94bf)))) (q (q (q (w 0x212a243c4870d75 0x75460c4b618b96 0xe6e220839a96db 0x2902243c489090d) (w 0x340b14a4182da 0x2f220b1c1e103c6 0x331c6794b7f82a6 0x18742e14bdb8a1e)) (q (w 0x1974344816297bf 0x1d603a891682c7 0x132a344c7170a8d 0x1e40f9491788f2) (w 0x212e68c884a98eb 0x32b656581cb0eb5 0x1a0a682c3c70b65 0xeec2724b6596ca))) (q (q (w 0x150c2374d79896e 0xb340a84d7f8c4a 0x360e16688c09b03 0x4d46c2c27905c2) (w 0x363612987709b17 0x22f26c7c3b913ed 0x245a6c5cd8b04f2 0x139248bc64d075a)) (q (w 0xebc1ed4d9198de 0x365612581509b27 0xcba64fc563193d 0x228426f4d978036) (w 0x366e23d85d29b33 0x1382298c5311871 0x20e26cecabb08b6 0x49a6cfc8671962))))) (q (q (q (q (w 0x117463743fd87fa 0x20da6d0c4e109c6 0x32c44f248378466 0x18f430886c09b47) (w 0x31fa360c4e30c72 0x351261fc18d187e 0xda41754da58ca2 0x16da6d3c5b3120e)) (q (w 0x88c3c0418f831e 0x56c0aa80b48f03 0x220205ac193032e 0x11e43114193896e) (w 0x265e0cc89969103 0x13926d4c0c704bd 0x124424a88a11376 0x139424a89ba9b57))) (q (q (w 0x3f432f4dad89c6 0x173c3314daf81fe 0x36ce2bb85b29b63 0x369a6dac1451741) (w 0x10b426f4da787f2 0x36e61dc85b49b6f 0x58a6ddc89709c1 0x14cc0a841638332)) (q (w 0x71c0e8855e9b7b 0x37060cc828c9b7f 0x18da1c3c38703e9 0x83c61f4dc384a2) (w 0x371667581f0987f 0x171a6e1c2551b85 0x2ab44bb4dc789d6 0x2a6424f4dc98b66)))) (q (q (q (w 0xaac2398638893f 0x1c8639085749b97 0x216a200c4010bc5 0x15fc60e485b8a32) (w 0x282c4c6854a9b9b 0x6342d84dcf89d6 0x374e29a82ea9ba3 0x262a584c5171611)) (q (w 0x26ec270498b8672 0x375e1e288969bab 0x36b26d0c1411b41 0x21a26ecc4910462) (w 0x2542357c1990d5e 0x11e43de4ddb87b2 0x377e36388189bbb 0x1ef26f0c1a30eb5))) (q (q (w 0x37964598de38d8e 0x1ec0044de78252 0x37ae60f81f09bd3 0x24a6f6c4350d8d) (w 0x7d43d44093872a 0x18c0a981df1bdf 0xbcc35b41df83f2 0x7540e68aca9be3)) (q (w 0x37d603d81f69be7 0x1c326fbc43513c9 0x30d46fb4df9891a 0x4a414188e70f76) (w 0xe743bb4df7826a 0x231a3b7cc330ede 0x193440048c78c8a 0x60c0c381f49867))))))) (q (q (q (q (q (q (w 0x81e10381f29bf7 0x3343bf4dfd8346 0x2c1658289cc9bff 0x2b42454c15d1151) (w 0xb1469c4e018302 0x10d441c4d398c8a 0xb0412a8d469c07 0x53c0e58aea9c0b)) (q (w 0x6d45d64aeb8c8a 0x382611f8e07800e 0x191415188c70369 0x38361ce883c9c17) (w 0x34d632282c51a69 0x191441c898113c9 0x38464fd823e9c1f 0x2bb2707c4351c1d))) (q (q (w 0x11e440b4e138c8a 0x385e23c877a9c2b 0x41a70cc3630795 0x6a47094e1b8092) (w 0x381670289549c3b 0x32760ae8c9d1815 0x157c6d98aad1781 0x71270fc6450aee)) (q (w 0x71630f862306ae 0x542710cd3902a1 0x11ba710ce2115d6 0x282c34088db069e) (w 0xc6934e2388ee 0x389612781509a4f 0x2f065568bc10b65 0x389e00180050211)))) (q (q (q (w 0x2fe05f82d30241 0x79a3e0c7c11021 0x63451d4e298d32 0x89c12e4a3b8c8e) (w 0x1c432d86709c57 0x433b810080e3 0x4064a288388003 0xa8a32dc15d0f69)) (q (w 0x16c43ad81cb15d6 0x145c5f346718c8a 0x2bae1198c888cef 0x1d6a716c1991a35) (w 0x340a717c5b103aa 0x38c6322855b0392 0x18ec55683ff093d 0x1eda24fc6450c6e))) (q (q (w 0x8cc4684e339316 0x38de05782a49c6b 0x30a271cc1c702a1 0x25240f24c2982a6) (w 0x38ee2b2894c9293 0x38e271ec1d50b61 0x74460e4e3f8312 0x39060ae8bd4983b)) (q (w 0xb54721c6550f71 0x2af440348e991d2 0x1e1c4034abd8fd2 0x152a3e6c7dd0f9a) (w 0x4428f8339127a 0x8d411587d50fc2 0x9745e4826109f2 0x1c14333815d1092))))) (q (q (q (q (w 0x13ac505898d0ebe 0x1f0c71687c48a3f 0x282c4c684eb0a3e 0x1d7c33387cd0f6a) (w 0xaf471089548a3f 0xb3c69b47c38c8a 0x23b44aac1510f9b 0x9fc13c87c30a3e)) (q (w 0x1f0e3d486450506 0xa9a710c4eb1a35 0x152c07c81911ae2 0x263446d833908de) (w 0x1ebc61a84eb1416 0x71c7054c358c8a 0xaec09a82e11c26 0x57412e8227186a))) (q (q (w 0x147c3db875f0cce 0x1ea43e1828304f2 0x146433887ce986b 0x384c2fc81c70a2e) (w 0x22743e988bb0b96 0x9e43e18c350fa2 0x1cf4141851f050e 0x147e3da87a90cde)) (q (w 0xa94338c2b902a1 0x147c3d948bb8c8a 0x30d632787bc8a3f 0x1f0c28f8e0b8f66) (w 0x9fc60e81508a3f 0x4d416882e10506 0x2cb23e1c64504f2 0x38b63ca87ad08f6)))) (q (q (q (w 0x1edc3d783390f86 0x7e460488688f87 0x251449f8ad09c8b 0x191c141827f0f76) (w 0x147c278866f0e7a 0xe7c3b4451f8f86 0x1b4c3db833906f6 0x384a3e1cc090c82)) (q (w 0xb8413f82791c72 0x4fc3e14e479ae2 0x1ebc3d4851f1c8e 0x1f0e474851f8f66) (w 0x147c3e1828311cd 0x9fc533451f8f66 0x9e409a82d105c2 0x2c6c40f81508f87))) (q (q (w 0x391e13f827911d3 0x7946b0cd610f71 0x4fc1704e498d3a 0x195432788169c97) (w 0x1f5443487e89c9b 0x1f7c0cc880e9c9f 0x147e13a851e9ca3 0x394e0a6814f0449)) (q (w 0x1f7a5d7cbaf0ed1 0x32143ca4bd997b2 0x20dc3e94e558ede 0xccc2af85630c4a) (w 0x1f945b2846f0322 0x1d3c3b186ed0c8a 0x243272bc7ad0cde 0x2f06322857b1782)))))) (q (q (q (q (q (w 0x387c6d98aad18ed 0x391c09f82df02a2 0x31de13c827f0aee 0x1eea6c1c2791b05) (w 0x359e3de87951ace 0xb8415582831b0a 0xb5a70fc13f0446 0x9e41708bc11b0a)) (q (w 0x1e541588d669783 0x37e43f04d678f7a 0xe546b387990fc6 0x4a444e857b0b66) (w 0xa0c70f8bc1026a 0x9e4661851f18ee 0x16c439e86768f33 0x54410c857b0cde))) (q (q (w 0x239c3cc88051006 0x9fc141851f18ee 0xb41e4467784f2 0xb604a809106b6) (w 0x264657851309dd 0x20400d8015003a 0x2434718802d009a 0xb840a881d503a6)) (q (w 0x147c3238645027e 0xa0c33b827904fe 0x35f46e68150805b 0x9e413f851f0c8a) (w 0x23b471647998506 0xb3448683330f66 0x39525e0c64502a2 0x4a409a87b311da)))) (q (q (q (w 0x147c0168bc105c2 0xa0c33b827904fe 0x2f0610b8150805b 0x1694290856f0b85) (w 0x1fbc0aa80b50b46 0x1f543e287eb0fda 0x1ccc0f181e506f6 0x1d7c34e87290da6)) (q (w 0x7e43d486830c82 0x1ea4604876f016b 0x200468480b498ef 0x3024476879918ee) (w 0x156c2748dbf0666 0x2f0411281d1038e 0x19dc3d4828304f2 0x147c322802d04fe))) (q (q (w 0x2d648a8150805b 0x9e40a882b91c39 0x86443f467784fe 0xb433b851e8f33) (w 0x145c0a98512805b 0xb613a802c8a3f 0x4fc1de89d119b1 0x36045d78de48cef)) (q (w 0x19dc3d8828304f2 0x1ecc01684b91636 0x1f9448c4bc185b2 0x1ef43db87ad0f2a) (w 0x2c6c16489090f72 0x16ca5e0c7a91782 0x5442c2849f0762 0x2fdc3cf449f84f2))))) (q (q (q (q (w 0x2b443db8c3d08f6 0x18ec2b185a909e2 0x1eec21a89e508e6 0x191c32286410e2e) (w 0x2ebc25c87b10f52 0x127c11187c311d6 0x1ecc01682d51782 0xb841418de6893f)) (q (w 0x1e643e1c4b90f62 0xb424f87b317ef 0x2644701449f9782 0x19140a887bb03a2) (w 0x4a470787ba9323 0x264261ec2e10506 0x31de61e828304f2 0xb425c87b11c86))) (q (q (w 0x2f063d9849f1782 0x1ef43dd85cb1c05 0x12e43d882831c9a 0xb424f8bc10f66) (w 0x25743cc8db2893f 0x2c6c31d863707fe 0x36023ccc6450aee 0xfc1a04bc184f2)) (q (w 0x1da41d283ab085e 0x1a044f287951c5a 0x1d8c33c8371175e 0xe961118676807f) (w 0x242461a853f007d 0xaac25c87b11782 0xb424f8799074a 0x1e645fb403f8f66)))) (q (q (q (w 0x1ecc01f802d093e 0x1ecc4c882e0807f 0xe9647684b90f62 0x23b425c8c3d0f61) (w 0x9e414183a505be 0x1ecc016803f1636 0x10d41d684c4874b 0x1ee46ee87bb0ed2)) (q (w 0x1be433bc151042e 0x23b43d887b30ec6 0x360417082830f33 0xb425c8279026a) (w 0x395a4c8c3a5007e 0x242401f849f1c9a 0x1ecc15583a51322 0xa0c13c8798893f))) (q (q (w 0x127c3d984b90f86 0xfe016803f074a 0xe9609a89151139 0x30f44f28223175d) (w 0x1e543dd847b086a 0xfc1d282d5057a 0x12e43d882d511d6 0x1ec21d2c7b3005a)) (q (w 0x23b425c82bd18ee 0xe9401f802d0506 0x330c17043a58f66 0x35c46fb849f84f2) (w 0x12e43d8803f074a 0x393433b4799805a 0x1be413c8df705c2 0xfc6b882830ec6)))))))) (q (q (q (q (q (q (q (w 0x1ec43cc83a51c9a 0x27ca016c02d0972 0xb43d9403f8572 0x41a016c27504fe) (w 0x28ca1d2c2a5118e 0x4b43ca4677844e 0x15dc59d412d8efe 0x1e1422287ec8f33)) (q (w 0x1de422287668f0b 0x13242658785073e 0x1e1660e82e08ecf 0x1f0e3c984451031) (w 0x1334264847919b5 0x1ec421b877e918f 0x385c2518e149323 0x11e43e14bc18992))) (q (q (w 0x2f023b3c8c70ece 0x10dc3d8483b9076 0x2f0669585b2918f 0x1dfa5fbc9091b45) (w 0x30d63b48c1d8262 0x1fec3fc8d190c45 0x31de09c8aa8987b 0x340a3e6c14f0f99)) (q (w 0x25a432c4cd98aee 0x2a9a66dcb070cb3 0x107428a4d038bde 0x4e45d14d6784d6) (w 0x1fdc42587f29747 0x205a425c7f91962 0x6644094d7d93c6 0xd1c5864d818fc6)))) (q (q (q (w 0x2d1c564884e961b 0x8c0ba4d85860a 0x24126d1c86d0482 0xc142144237846e) (w 0x24be337892e920b 0x24ba5bacb7518cd 0xc1442a4dbf8a32 0x18441678dcc90ab)) (q (w 0x25f469285e29b9b 0x379e09c81209a4b 0x37de69289ad0c71 0x1eea6fcc27302a1) (w 0x380e3de827713c6 0x1114707c2770f75 0x14ac3ad4e039c06 0x38760a5821f1c2b))) (q (q (w 0x224c2d9835f14b5 0x11146f14e1f860a 0x28065008a569bc7 0x21aa6f1cde30f75) (w 0x38b60ed8d611812 0x4b460e8ba30ed1 0x161429187b8983b 0xd5435d863d0292)) (q (w 0x13344f2831b08e6 0x30740dc87630df2 0x5442e485cf059e 0x9cc4a0892f1072) (w 0x384337873d04e2 0x9dc3dd84451c06 0xc6e0e8822481c3 0x25aa4a0c5630abd))))) (q (q (q (q (w 0x1594640496b8a32 0x30763bd87750eee 0x380e4078d3f1805 0x1d3c376866d14f1) (w 0x391e13a877e9c63 0x210c4d540e181c2 0x395e02885609cab 0x38f610c8e3d05c1)) (q (w 0x24404a83290065 0x207e166881e8123 0x39663bc806d0fd9 0x18272dc35d1361) (w 0x75c2c9406183ae 0xb6253802c8b27 0x302a429c5ed10a5 0x12c462044b38966))) (q (q (w 0x310625b8db49817 0x1f326cdc4a91b35 0x53c6e647cd85aa 0xe6e256839a9b6b) (w 0x3202256c64f12c5 0x12a448b49638ca2 0x32063088cd8922f 0x25aa42ac4b910a9)) (q (w 0x53c69b496b8ca2 0xfc61f88cfc99b3 0x14c267ec5e71af5 0x18545f1453185ce) (w 0x34de25b8daa97c7 0x3572254c4a90db9 0x12e46c246dd8c26 0xe6e329839a9abb)))) (q (q (q (w 0x324a440c64f1101 0xc9457744b18962 0x264e3268992864b 0x2022577c5ed1ab9) (w 0x2702649c8151c06 0x1e3c40a87f71a7e 0x35ee0e581508fef 0x6d26c2c5850b65)) (q (w 0x9cc5f04dab838e 0x4bc3244be18be2 0x1ffa5f0c5f117c2 0x1cc42a04dcd8aca) (w 0x145c2db454191b6 0x12cc27b81f9072a 0x380e03682f310d2 0x1b362d286cd0965))) (q (q (w 0x1eea72ec0e10f65 0x10ec3bf41018202 0x404730c7b11cbf 0x39740a181018f76) (w 0x35be6b787b49cc7 0x3222732cd630ec5 0x151c0c88a33044e 0x399e54287b49913)) (q (w 0x34cc2b18c8911fa 0x1edc0ed82bd046e 0x2f0470187ae9913 0x380e3b481f91ac2) (w 0x29fc57882f11a01 0x78c032866107b2 0x326c2b183531c06 0x10ec3b488fd1b9e)))))) (q (q (q (q (q (w 0x1b8436a87b10efe 0x211c341869d0ec6 0x1edc0cc86410e2e 0x32243d68e6700cb) (w 0x190438b8145027a 0x32c064875f0e66 0x398c3dd843b1cca 0x3843d981430efe)) (q (w 0x7fc0bf42f18f62 0x52428b81530632 0x145432f86610d8a 0x11fc15782ad0a1a) (w 0xbb43da833f066e 0x19423885d316ca 0xf643f28a7f0332 0xbc432186130f5a))) (q (q (w 0x1bb473280c90196 0x1edc3b186830dc2 0x4f43ca8e6309e2 0x1dfc21d81450ed2) (w 0x1eec07087b30286 0x36d467040658f62 0x35ea032ce6300ca 0xaf469988c904e6)) (q (w 0x19613b80648193 0x1ef43d68e310f29 0x32e3b186830cde 0x66472882010ee9) (w 0x159442c896282ff 0x9cc48a8cde855f 0x3e411382a085e3 0x190c13482a28633)))) (q (q (q (w 0x1394528846484d3 0x1f841ec8a76866f 0xcfe3d288191a82 0x33ea02ac23b00a9) (w 0x138211dc92f13c6 0x35921fec49107fa 0x24246b2465f9a9e 0x402330c803100a)) (q (w 0xb346fc410184ea 0x21661ed84e48eeb 0x29de170821919bd 0x29fe270845d1575) (w 0x1e2a080c2770201 0x10ec272878d1a3a 0x21a455e4b65885a 0x393c3e08b6511be))) (q (q (w 0x21a60ed8c0903c6 0x15fc6bd8d3d1465 0x58a46fcd330dba 0x173c44f85230a32) (w 0x367c320892f0ffe 0x54465881b91b6a 0x58e40188010fb2 0x2af6270897d0d81)) (q (w 0x225c44888a116b1 0x275c4348b65891e 0x1b4c44f875f114a 0x3022434c7b10c82) (w 0x33cc0a981e516ca 0x190c27889d710d2 0x227c24785e316ea 0x5446da82170c82))))) (q (q (q (q (w 0x9d40fc8163157a 0xb8446f825901c2 0x404032827104e6 0x58e08082731636) (w 0x9c4434c27311d1 0x9c4434816291bf 0x19613b80650202 0x4062728b59066d)) (q (w 0x4020b1c3a10965 0xe84349410193ae 0x1a4e07d8918866f 0xcb6272832d13f9) (w 0x1e32434c1d51a25 0x1ea23c6c7f50876 0x20b441949198416 0x8ec6be482d92c6))) (q (q (w 0x275e6ef880292c7 0x27f62f7816b19e5 0x20ee65881291075 0x20144008b610ff9) (w 0x2d864f1880496b3 0x2d8441d813917ed 0x275c13a8cb10252 0x20ee09482751962)) (q (w 0x33cc2aa82df03e1 0x1e2a4ebc16b0c92 0x1e4a3c5c7f30876 0x17e468c843b0b96) (w 0x1fdc11d878b0a32 0x20ec0a1866f0e7a 0x343c3c9478b8f76 0x27f43d447f38efa)))) (q (q (q (w 0x275c3d447f789e2 0x1943c585ef0fee 0xcfc3fc478b84e6 0xe5441e8b608fef) (w 0x1eec49785170b6a 0x32c409487a90426 0x1fe6032878b04ea 0x16d241dcce31205)) (q (w 0xd2c69589cb0d72 0x161c150804900fe 0x2a9c675816904ca 0x68c13481f103e6) (w 0x4f4139827102a2 0x275e10981450286 0x17bc5f24b6185b6 0x69c03f8bbd09e2))) (q (q (w 0x7d465d88f90396 0x15ec6834bbd83e2 0x5445de8ceb04da 0x84c0a2827304e2) (w 0x1fe403287a916c2 0xae46fc426d8f16 0x34543c5c9d105c2 0x1fe6032826d0f52)) (q (w 0x2fda5b0cbaf0f65 0xcfc6588b59025a 0x9d40e4882f1096 0x34544e882e105ae) (w 0x27443ba82e0867f 0x1ea43fc833f1a2a 0x1ea219fc26d00ca 0x34543d4477580ca))))))) (q (q (q (q (q (q (w 0x10ec3f9482f80ca 0x11cc3a88c3d1952 0xaac4b1842d09c2 0xcfc6fc82cd0fee) (w 0x9d417089d10ff2 0x7c219fc26d105e 0x27f40b5864919e2 0x20bc139833f0bde)) (q (w 0x54219fc0650f52 0x1ea4109875193a2 0x7246e247f384e6 0x86417087a903aa) (w 0x194136833f0fe6 0x210c09c879e84db 0x20343fe883d141a 0x10d43fd433f8252))) (q (q (w 0xb3445747f7900a 0x1ef415787b68ff3 0x7e43dd87b90f6a 0x124456382ea855f) (w 0x20be4ea84e509c2 0x20142e588230ea5 0x1ed2425c8010ea7 0x19bc39e8be70a32)) (q (w 0x13e400982e2915f 0x30341d38a350027 0x13ac223843f0b4a 0x20343c98cfb0ef6) (w 0x19bc39188af1026 0x35121d3c75f0e0a 0xe9c10087731896 0x19bc4b1873d0f72)))) (q (q (q (w 0x384202884b028a 0xabc3c5826d0f76 0xfc41f242af8f52 0x20043a98802874f) (w 0x1d4e5d582e087e3 0x9b42f88aa7055d 0x1c9c41585f8855f 0x1dca425cc0d0f17)) (q (w 0x212a457c8090402 0x24046f4484b8a32 0x1ee46b487b49203 0x2a025acc153141b) (w 0x99421282a1015e 0x17c445e81f104d6 0xae44b1842d04da 0x9c413981510346))) (q (q (w 0x9ae13a87bb055e 0x223a157c825067d 0x385a0abc56702ae 0x4f4157433f875a) (w 0x9ae13587ac855f 0x29e2330c2b10cc1 0x1a0c336879511b6 0x9ac505866f0e9e)) (q (w 0x11cc6b2426b8f7a 0x146439e8be6977b 0xabe09a82af0cde 0x8ec1f8842d105d) (w 0x17c413582af01c2 0xb8211dc7b904da 0xfc409e84e5149e 0x54421687c3059a))))) (q (q (q (q (w 0x9c413a82730bfe 0x33ec33787230e7a 0x1eec135823b102e 0x172c4848a748477) (w 0x9ae0708d030ffe 0x35843b48a5f0f5d 0x9ac0a282af8f6e 0x8ec68184f115de)) (q (w 0x1ee43de87a904da 0xfc613989fc84d7 0x8ec68184f104d6 0xabe15787bc84d7) (w 0x20143ce86610fb1 0x32e13580ca8cc3 0x1a4a135c201066d 0x1eb43db8795090a))) (q (q (w 0x197e32f87bc866f 0x2bbc3d482af0f71 0x9b411d8d0309e2 0xabc01f8150855f) (w 0xabe13982710196 0x1eb43ca82b10cbd 0xabe15786938f7a 0x24b219bc3370f71)) (q (w 0xb840f8829b0392 0xabc0b588831a2a 0x32e11d826d0196 0x1eca157cba302a1) (w 0x384065879d827a 0xff44ea8c42905f 0xb844f181cf085a 0x38416487b302a2)))) (q (q (q (w 0x32c417827304e2 0x1eec3de826d0476 0x57c122865e8197 0xbb40048849006a) (w 0x10942108a1d01ae 0x20e40a8842d0372 0x27c1e8827104e6 0x251447e85c30b82)) (q (w 0x282c39887b50f6e 0x9b42f88aa70f52 0xd409e8e5c806b 0x1a4a01ac0cb05e2) (w 0x27e01a8e5d027a 0x1ef41588bbd1589 0x32c0afc7ad0f2a 0x9b404f80351cba))) (q (q (w 0x8ee40f8cde806b 0x32c04f8273006a 0x238c60440358f76 0x1e6a04fc063198a) (w 0x158c1be875d090a 0x16d42d882ed072a 0x17e428b83610a1a 0x1b543de85cb05be)) (q (w 0x17c433787630e7a 0x13c43d98145013e 0xd407085f1154e 0x3843ce826d0196) (w 0x38433040358f52 0xc141dc8a0087fb 0x19862428d0e8cbf 0x3843ce80350d25)))))) (q (q (q (q (q (w 0xbc40af40358f76 0x9b401a82f107fa 0xd4139823b0196 0x1a0201ac7bb0196) (w 0x1ef44a2875d15fe 0xd410989090f66 0xa820afc1290196 0x994480807f020a)) (q (w 0x7c40f9805502d2 0x240c0af8d7b0272 0xb6c13989d704e2 0x15606580350426) (w 0x32c02a89150fe5 0x341a02ac03503b6 0x30dc66f415f8be2 0xd4109827302be))) (q (q (w 0x15602a826d0196 0x1fa0afc57b19bd 0x33c452b816997ca 0xb8404785f10c92) (w 0x5446bd81c90b66 0x7d465d827304e2 0x84c02a816b03e2 0xd613680cb006a)) (q (w 0x28cc13386bf1bed 0x34cc0a585891af6 0x184c11b80c9169e 0x1a1a02ac5f1057a) (w 0x9cc6998d7b04d2 0x32601a82bd04e2 0x32e1398c2d19bd 0x1eda11dc49316c9)))) (q (q (q (w 0x9a6604826790d6 0x2af40a882170476 0xb64341869d0f66 0x7e416f827104e6) (w 0x3243d480e1006a 0x13e42e781568477 0x17e421f84471936 0x6e44118dbf09d6)) (q (w 0x1ff440187890ffe 0x26343ec81511002 0x1d7c382882b1416 0x111c2b382e282af) (w 0x326c51a800d087e 0x28346b08dbf10d6 0x1eb43db877f11fa 0x1a743d487b90f76))) (q (q (w 0x1c14505898d0d06 0x10141b887b50ebe 0x55c0a287b71c5a 0x9d413986830d3a) (w 0x1ea403280e104e2 0xb3c6fc41578192 0x8ec0ab82e104e2 0x1942f88afd006a)) (q (w 0x18ea0abc0350f52 0x212c3d7423b912e 0x1ee43dd87b50ed2 0x4ac3b4426d9ac2) (w 0x7c2171c77f0f2a 0xff60b282f198fa 0x10fe3dd8dbf0f69 0x9d43dd8e610f72))))) (q (q (q (q (w 0x1a4e73087ba888f 0x338235fc8b11bf1 0x36fc3fe479d9162 0x173c2e6888e8fe7) (w 0x6e449788390a46 0x20f41aa83a902a2 0x1e921aac7f313ca 0x128c3bc813908f6)) (q (w 0x1be4094880313ca 0x9c41aa47f38ec6 0x1ee409487f304e6 0xd5601a81570f3a) (w 0x1ecc1aa84451c8d 0x171c49484fc86ab 0x109421483d105da 0xd543dd47f38be2))) (q (q (w 0x2d7c44484b086ab 0x18f2411c0fb08f6 0x23f427b482f8b12 0x238e06487ac9097) (w 0x34341c9805303ed 0x36406b82ed0012 0x23f43f98153146a 0x1c145058731141a)) (q (w 0x2a8451a47f38ebe 0x23f43d787e50672 0x1c143f985f10f6e 0x238c3b1875f0dda) (w 0x10fc2168355027a 0x55c22385f115fa 0x1e743da87bb006a 0x55e3dc803502ae)))) (q (q (q (w 0x1eda1aac27111d1 0xee409788f31612 0x10fe0a28afd0c92 0x8b415680b70491) (w 0x152c1a987210b9e 0x7ec0ff81991936 0x1edc3bf876911fa 0x10fc60482670f2a)) (q (w 0x4f43d485950c32 0x263457e81450286 0x1c143d687b50f76 0x282c3af80d90d3a) (w 0x1942f88be10d06 0x3240ab80350f52 0x55c01a88df1cba 0x32601a81570196))) (q (q (w 0x9c415e86dd05c1 0x2bf402a87748197 0x15601a80c90bde 0x1edc3d486991c59) (w 0x2bf42788aef02af 0xd40a280c90bde 0x1543d480651cba 0xb4455e82e080ab)) (q (w 0xb3c4f94249892e 0x2bbc0a8815704cf 0x19413884f104e6 0x2bf402a80cb0f52) (w 0x15601a80c90bde 0x2bf402a84f107e1 0x15601a80c90bde 0x8b44c687211315)))))))))) (q (q (q (q (q (q (w 0x282c1cc81ff03f6 0x320c3418bbf142e 0x1e543d7876901f6 0x1eb42ca86190332) (w 0x51404f865f0f6e 0x2bf42788e5d027a 0x15434387a900ca 0xd5401a80c90bde)) (q (w 0x19602a803504e6 0x361400e808f1a45 0x145465d81f511e2 0x84c0b5827102a2) (w 0x15413984f100ca 0xd406485ef15fa 0x1561328dea806b 0x19628c89751839))) (q (q (w 0x1944068e55100d 0x3261ce84b2813f 0x2f741c781d1121d 0x6bc1a3807903e6) (w 0x9bc058824082af 0x7fe21687d683f7 0x371a116c053162d 0x24e44d3435587b2)) (q (w 0xfc650782ea8733 0x32044b781c919b1 0xd7c4d7443f8c22 0x111e52d838b05ca) (w 0x1a664b781c91901 0xe2a36ec24f1729 0xe0c1a4477592ba 0x1edc25887ae8f3b)))) (q (q (q (w 0x1fce4cd8c028faf 0x7d40fb8187183d 0x141f289b491bf 0x36445188e3974a) (w 0x274a06cc8f70be2 0x22841c548e9800a 0x219c25384490836 0x22f445681509203)) (q (w 0x35843f286ae915b 0x1abe3d487b70f5a 0x219c253889709bd 0x23dc2f88bb0917b) (w 0x26a462486c29253 0xbb41e88a289273 0x20ac51a8bd70bee 0x1d3c3aa881d0e5e))) (q (q (w 0x1464275863f094e 0x1ee438087b492eb 0x14dc01783308e03 0x172c4ba8a9e8a6f) (w 0x146431f893692eb 0x269e2278b149337 0x219c58588a11179 0x218e2b28862936b)) (q (w 0xf8c0fd8153107d 0x10aa41fc42d0a32 0x364253886f1966 0x21be45188f70c86) (w 0x25b24e9c1990f59 0xbb451a881d0e7a 0x228c4d988a110de 0x20fc4338449085a))))) (q (q (q (q (w 0x184c30887b709d6 0x20fe32188f70f6a 0x10545eb8b330f6d 0x228c47b84a707a2) (w 0x1f42c08df8882b 0x5144ebc00701b2 0xd0c1258241071e 0x54c3db826f0c2a)) (q (w 0x106c42088fb09d6 0x1cbc20a886f05da 0x172c2fb873d103a 0x228441f84e30f7a) (w 0x129c21684491366 0x190c27788670c7e 0x1ed428c88a311ee 0x1514388859c8483))) (q (q (w 0xb6c31e44158c7e 0x146419984150ac6 0x1edc27584e1072a 0x10841fa87b50c22) (w 0x219c45184df1142 0x190c25387b90482 0x1eb220ac8f71252 0x167439189131936)) (q (w 0x1abc155863d0ac6 0x1ea43db87b90c7e 0x2e441c98063027a 0x35c1fa8009082a) (w 0x23dc32184290842 0x22841dd83950a32 0x138406c88a309be 0x129c43387b90482)))) (q (q (q (w 0x18443db84eb0c26 0x2a2a20ac7b51252 0x7ec31e81651306 0x23dc20e83f51b46) (w 0x5940d28cde8837 0x35843d48cbb03e6 0x106c21280d70012 0x158c39185a503f2)) (q (w 0xe1451a8703103a 0x1edc275841505da 0x190c31f86130c22 0xe543da851911ee) (w 0x228c26f88a10776 0x24a43dc824101b2 0x167220ac4a710ce 0x2f742b1841b8f16))) (q (q (w 0xd1c0ab83931052 0x146406c863f0c2e 0x137c1dd83950f6a 0x24a425387b90482) (w 0x1ef42e588671146 0x249c5eb46af882a 0x5d2381c63f0aca 0x18540ab86af083a)) (q (w 0xf7c00487030f6e 0x146447b864307a2 0x137c45083950f6a 0x24a425387b90482) (w 0x172c06c88671146 0x16920bac4150f7a 0x55c3d48d610f16 0x1ed428c863f0c2e)))))) (q (q (q (w 0x228c26f83bb072a 0x10543de85cb10ce 0x109406c80d70012 0x129c3dc824102ea) (w 0x1abe47b89290c86 0x1abc55388630f6d 0x1ef40ba842105da 0x90426f8395082a)) (q (w 0x190c433863f094e 0x1ee428c88f71252 0x6cc04c41758f6a 0x5c12589d7194e) (w 0x2447d815304de 0xbb45ee881d0096 0xdac1c789010e7a 0x2c9c2fb88f506d2))) (q (q (w 0x114c26b84d91366 0x219c31f84a7085a 0x5e2e5851901b2 0x28c40fd81ef17b9) (w 0xe3c17580d710da 0x129c59e83f307ca 0x12e30a864310ce 0xd1c5ee85631335)) (q (w 0x109406b8009045a 0x5c2e584a70096 0x11cc4ba87b70c2a 0x3640ba88970f7a) (w 0x228c3dc8867134e 0x24a432188f70f6a 0x9989de 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(9,59485062437019035034756677438475403335),(11,12354776933176480665997862341786334212244218211819551512649823),(18,693273021171880193123770572810),(20,25390246351217788077613065),(21,65289410570967669760229511),(22,123160269013145),(26,1117014765660536926),(31,102815948341393),(35,111611974123661),(37,2799063426060286712612211100047927272076140639),(40,9224286370945775779996),(42,56524034386061242643374248),(43,6383294111765882896523),(48,130302598029450),(50,500937519657846347408922769385158903341104),(56,2877773149089082458118),(57,113809252556943),(58,8523395675534191108231),(72,435805674616520401644369838214),(73,6493907013966452818001),(75,435806883542358030672054009992),(76,8855473097656371191903),(79,500937519657846373401418218439640974368816),(80,8117414157133615882380),(84,74357129233564152391688339),(90,1085470326614458528),(92,995412079573180603),(95,76472675473257231524511897),(100,100949475365906288218857486),(101,76473708756678421217992864),(108,12282028127),(110,117659959230615),(111,1040450275608510671),(112,100613904670814),(128,5030617005654268494683872586629272),(139,15704121419),(150,85772108308513),(151,139105067213032),(164,222104838832168),(171,623994324020014200917109104779),(175,1085497818096263336),(177,100949475365900790123339790),(180,74357461319988523205517450),(185,1414216048861134890),(186,8855473104253440958559),(191,594281947880267333963476230187),(199,596758433233548811791408177292),(201,1085491219751624864),(206,13355924648406880313355),(208,32038452888361113923944458),(222,18438258805648117498970122),(226,63140926257732844179407098236942032968),(239,3288653839),(255,9076798001593969221655),(259,788225053955334286),(269,132503232192657),(272,9298244509318174744777),(276,9150431837357522288792),(278,999913480378474635),(280,132506252378321),(283,9224425981984200106158),(285,9335178530961348952252),(292,76473708689117829267718301),(299,1139543212648267957),(307,139099832058001),(308,747786513489713465411993206831),(309,309519165923708230582120095758),(310,614090803521155588703508135983),(343,98967322075281),(355,9335165020162131189917),(356,12684951709),(362,16980582641),(369,85772108693537),(375,26297235985448174767718406),(376,8633913992795529773222),(382,6775131975356348764950071230414920),(396,846779545691775003),(397,8855504605810728960144),(402,1135044011805515977),(406,4564091869069705184797558127599756),(407,1049465169229701254),(410,3099408829990284967942),(411,8855491099958440861743),(413,75264709082526907604025494),(415,9297807593624872656977),(416,32039633624114613744893962),(424,1630361895557636173),(426,1666390692912095282),(432,1044962122311327951),(451,8228189223007846523046),(460,609136020754357692334605484166),(461,12987052816778052313120),(466,75566091820550744108662930),(467,72543851211626049359200400),(473,8670969627573977735313),(475,76171219020329538498928782),(487,5010349451028598507975138146910350),(489,3210107309380807507974),(493,123709622419609),(497,14564352151),(501,36271907141053175118094383),(504,76473708761179823500034248),(509,9150688561780017922200),(510,70729023460506727251017897),(512,136355884990613),(525,38690090862213657732644944),(543,76473708761182573218447534),(547,614091105900292574227858055366),(549,136903762043084),(550,119311441690777),(554,136903627759817),(579,1824026575072108616),(591,132503768924313),(592,138553499295900),(593,106389641527148872540094481),(596,38689205310397983312052246),(597,12618009843415447429145),(598,14020088509751603503133),(599,414379550068752410),(600,1558304301116940314),(601,12322888959833724805134),(611,16443080872),(616,106389936675054052161749017),(637,3837386676579804241942),(644,15235342503),(655,1108012515214565415),(664,1121528813467541680),(667,337599989490933565040269309454190415839366),(672,1032480683002443312213804154962),(695,37783396502006285545832488),(696,3911169165215450349574),(697,61147003124512628533347499552801423432),(704,8670987641972487217325),(713,138554573168781),(744,1666400588180938805),(745,12765570287955020832797),(746,116009685147786),(754,138554908500148),(787,232756908816962640674497576974),(790,2744631),(800,28455207006),(811,213856219643910),(812,619041052521112706395909251211),(813,126447528566823),(814,213308745809960),(815,4888632711090813260835337293643920),(816,1711436585998180381),(817,224853617901608),(818,229255959691314),(819,3449143),(820,3800470670434248212502),(821,2810167),(822,3547451),(823,27717009502),(824,103916399657128),(826,3514649),(827,139100771663923),(828,3514653),(829,3547421),(830,3318049),(831,216057524879400),(832,4722803383716721328160),(833,28992077918),(834,3187043),(835,139104731513019),(836,1914089222441812010),(837,3187015),(838,1409144),(840,17531121683048928624328710),(841,136353804386393),(844,76473450479738993235148974),(845,4722789847626051567654),(846,3547439),(847,218258695880776),(848,3383607),(850,9150620988537844391975),(853,3547447),(854,3023163),(859,13208332681418425950255),(860,136355079839911),(861,222656742391880),(862,132502963167313),(863,1139511323119706272),(864,626471412655433664724085383328),(865,74357239909522246041436310),(866,224306009833544),(867,68725987016736),(869,1085496716772614289),(870,2596428235152164041324071425015822),(873,3481935),(874,3514703),(876,194069708595222),(878,1139548159443640499),(880,3514711),(882,38690238400127002747559965),(883,3394592755169422950422),(886,3514715),(888,999913480377688135),(891,13577312604388730871887),(892,3514721),(893,12322906983028797079631),(894,12802463769505168965646),(896,72544035242168137932275786),(898,3449191),(899,3800470670434248310822),(900,3948071662766114136143),(902,4464548966684787605536),(903,198465338834984),(905,2973999),(907,3481963),(908,2974031),(911,999913480377655311),(912,37480832969660159670714408),(916,3481969),(917,1139548160517701813),(919,3383667),(920,3416435),(921,3449203),(925,623996742093032377856596467912),(928,316949224343182218854402818080),(929,1040449725315760270),(933,623996742093032377856596476104),(934,1414199006430904349),(936,96768567345312),(937,102816149733536),(940,508960090381549647),(941,9298244509318241452204),(942,4722929496601989464156),(943,28186771550),(944,1085489020191482032),(945,28723642462),(946,1053937981860438171),(947,58491143595836943402431902241421770784),(951,1080977169931051089),(952,544755279439118145865691332752),(954,8892330559207405863110),(960,132506722099345),(962,76473782579658223837880480),(963,1396172513293557807),(966,8634040080387332194393),(972,1139543212648358057),(974,941364485930737802),(991,233104854622302),(992,9150639005139001606187),(993,9298275989428407902297),(995,8633913996085943459883),(998,139105000104109),(1003,1558374127755821082),(1010,10469466139),(1016,968358042658816138),(1017,916151798998420677817390448690),(1019,9298167937122211668057),(1020,96218878574749),(1037,14832836817),(1038,3383655),(1039,132502762291357),(1040,2941231),(1041,34156102444237646553415709),(1042,9150621011629736509529),(1043,9150666047626010296409),(1044,783720353071489158),(1045,3449209),(1046,36574286196933771584536624),(1047,9335151500566149431469),(1048,36574175471427285135073297),(1049,13872496542763753201752),(1050,3088695),(1051,4722789854223926747162),(1052,576527280542302296),(1053,623996742093032377854448730280),(1054,4722803383716452892704),(1056,36574286196931022469922886),(1057,8855473062466563088465),(1058,131951059804241),(1059,3481959),(1060,4722848424660931493926),(1061,1612417316439253062),(1062,1855553423341944936),(1063,74962477695182193261347014),(1064,9076770979996071747719),(1065,1040449725315334286),(1066,8523373161384681005198),(1067,1058448728581857422),(1068,8302034746649475285145),(1069,38690090848697360352673840),(1070,1058448728514674830),(1071,11142297321521979711530),(1072,4746653355894328173782950527434919),(1074,129204092354606),(1075,1835103),(1076,623997346519062210572633743530),(1077,11142671185715952746510),(1080,132506722082992),(1081,74357129256082150528786582),(1082,9224435015571264102539),(1083,1139548161054187691),(1084,1139543212648366288),(1085,9335178533710799323338),(1086,103914385932346),(1087,11544101017),(1088,1711436585662947388),(1089,137454457438423),(1090,12684861564),(1091,8892344075504450085024),(1092,2892123),(1093,2842939),(1094,3416379),(1095,3099395317540793450536),(1096,1139534415280070816),(1097,1040449725382910154),(1098,1139534414675706009),(1099,139103322218696),(1100,1135039063399211168),(1101,1139548159443574944),(1102,1409177),(1103,3481903),(1104,123709286916303),(1105,1687647),(1106,3449175),(1107,316949224343168704206558650393),(1108,38689426680315922522431502),(1109,2810191),(1110,810744151469572235),(1111,8855473062466562695215),(1112,139099966382240),(1113,136345952133207),(1114,1396148323769171990),(1115,3416445),(1116,98967926202540),(1117,8228090128972771557530),(1118,1139529466940817503),(1119,213310893555784),(1120,12081004697),(1121,137455464095959),(1122,1139548157229023386),(1123,117654254460953),(1124,139100771664026),(1125,842269349062525062),(1126,1058448728581857446),(1127,1062978718233223343),(1128,2213875031463086571546),(1129,2213875031462281166870),(1130,1414163272303042586),(1131,137455464095951),(1132,1139543211977187537),(1133,3416411),(1134,2842967),(1135,842272098110193806),(1136,16912490617),(1137,1108003719725891719),(1138,9298172437973059895374),(1139,138555109933185),(1140,9076798001589943132295),(1141,16644833409),(1142,136355549806721),(1143,1666395639640449079),(1144,139104395567264),(1145,67103057766500568564629638),(1147,1753183),(1148,8892344067255361183910),(1149,13208413754460270542886),(1150,15704318051),(1151,70729023428980979902038154),(1152,8006855315722840760415),(1153,9150670557827942449320),(1154,74357461301979627019427990),(1155,132505715417264),(1156,138553498763357),(1157,8892371093803075444872),(1158,1126029113016426669),(1159,1135039063399211180),(1160,1080987070167130256),(1161,3383659),(1162,132503701921952),(1163,12987070839973862440977),(1164,11879653422),(1165,136351657074840),(1166,8191327264457341714515),(1167,8634076139426088599690),(1168,9298244509314483323049),(1169,1711436585998450748),(1170,170980635459634),(1172,16778715231),(1173,203963098349590),(1174,1135011022429847708),(1175,576527279736995928),(1176,137451504312474),(1177,135802236870810),(1178,1715941834893459560),(1179,38690238458685894813352028),(1180,74357239909520596572225683),(1181,1918659564040838266886),(1182,32340684347767820887670790),(1183,1693481561586868340),(1184,1126029113016270957),(1185,1693419988130209817),(1186,16913465461),(1187,1670905838619754584),(1188,91282791774511895117348878),(1189,11142315338119445266446),(1190,37783212016548400826384464),(1191,8191291231259122057351),(1192,1666400589724663858),(1193,38690090808156164995727385),(1194,9335178537559492296872),(1195,170428262178838),(1196,93469629595694),(1197,765690008891220007),(1198,132505379938511),(1199,11142297321521912561678),(1200,3121467),(1201,623996742056120819229735501912),(1202,1126029114626760843),(1203,1126029114626883693),(1204,1126029114626662539),(1205,111225640025575111036100625),(1206,13872496541113814605912),(1207,1139543212648317098),(1208,1139548161054572605),(1209,1139548159443116093),(1210,4990005114498600121797818538778716),(1211,9335178530960275210428),(1212,16712130787),(1213,16577749175),(1214,136355885293748),(1215,67103316034431699526033555),(1216,1139548157295632477),(1217,103915594293390),(1218,96218677321870),(1219,75564800543957036540592274),(1220,9335178537559492624589),(1221,13355929156954645553199),(1222,3416427),(1223,103365838373009),(1224,117657945514073),(1225,4612194984015461744688),(1226,1139548159443697773),(1227,38689574254271261716135983),(1228,1085497268072218825),(1230,1085491220020134095),(1231,911176765543606636347134902352),(1232,1139548161054572731),(1233,14020088508102268911676),(1234,123707676024977),(1235,1108009217821368521),(1236,9076811512392650924182),(1237,13577366650333239574576),(1238,74357129256082150528745622),(1239,9150670557827942711496),(1240,128656552321179),(1241,123709622509772),(1242,5132066198221230116037304612618335),(1243,2029358046731506597910),(1244,1085497267669557424),(1245,136904298930380),(1246,609133602865829483479890985095),(1247,9298280544712330510548),(1248,13872528070710125060121),(1249,13872528072909483859993),(1250,14832787611),(1251,75264709168105197135397064),(1252,1914056233065988110),(1253,1085491219147604166),(1254,1062978719843958971),(1255,69521167552049472674644102),(1256,12148146336),(1257,102261762416683),(1258,1013431976446238880),(1260,1013431976714641568),(1261,1139548160517677269),(1262,977398780709625990),(1263,1121531563521802409),(1264,1013431976714674321),(1265,68727597678680),(1266,4722803383716721393696),(1267,576512435524616218),(1268,576519582350196815),(1269,68725986967626),(1270,16577749207),(1271,72543851211628798608523421),(1272,1135037413930541228),(1274,13356005721448725102666),(1275,1121528813870252208),(1276,9298244509318241820880),(1277,1126034609567867050),(1278,74962256293718160435437736),(1279,1040449725517127830),(1281,999913480378343563),(1282,38689205310397982976507930),(1283,9335178530411660304589),(1284,188569935560726),(1285,27918336094),(1288,15200693646216236204092),(1289,139103322103961),(1290,75264709168105747360973009),(1291,4722789853673566847002),(1292,576512433041326102),(1293,4722789869067065245721),(1294,9076798002144061571207),(1295,999912930286379079),(1296,999913480378728583),(1297,3800425643785434251290),(1298,1085491219147604103),(1299,609136020754362200886062203080),(1301,5091464235976343886985853390094470),(1302,75264635363109005894017224),(1303,1121520017039089872),(1304,1067476821644869837),(1305,139100771729578),(1306,13208413754460270772294),(1307,1126029114626883659),(1308,74357461319975881103687815),(1309,127008761438377),(1310,136904701657257),(1311,74357498236005668575887560),(1312,9076838540037728886919),(1313,1121530463808970968),(1314,1126029664986677323),(1315,71032878404550149388493005),(1316,75264118786712700272099528),(1317,4990042282926650875300127499206856),(1318,9224435015574619799756),(1320,1013431976244936864),(1321,1126002723126485146),(1322,8634116676221453066444),(1323,1040455773166624934),(1324,1121528814205984976),(1325,8634076139976448901318),(1326,9187586566722344992934),(1327,37783101309054662545375249),(1328,76473782561672416254984396),(1329,96768634388637),(1330,1013431975707648145),(1331,132503232192680),(1332,139104060407995),(1333,11812470845),(1334,10737918001),(1335,9076766471994505019527),(1336,16711581868),(1337,2039980),(1338,38690238436166247341867100),(1339,1085470876571599008),(1340,940939013525417482114633785373),(1341,9335178535359059812509),(1342,76171551088751611135893706),(1343,8892344075504718184601),(1344,792729753094414482),(1345,76473782548158868056817868),(1346,137454457438391),(1347,4612194984016132948048),(1348,111225787599529900205940815),(1349,12684984488),(1350,616568497394396775895111680200),(1351,9076798002144060530711),(1352,1126003273486254131),(1353,3039579),(1354,12617777201),(1355,9224435015574619922637),(1356,139103053611165),(1357,203424885522482),(1358,9335178537559157080281),(1359,14020088512500718198876),(1361,9076798002144061587654),(1362,9113777069679516975304),(1363,135255702618299),(1364,132503768924305),(1365,132506990485703),(1366,132506990485680),(1367,132506722107537),(1368,1108012517094400166),(1369,103916064104594),(1370,9224214310052061986962),(1371,1139543212648243401),(1372,1058449279075721355),(1373,8892344075504718610592),(1375,619040748739955635969806680235),(1376,76171182131347189529133243),(1377,129205167038618),(1378,1085491220020125856),(1379,1108007568553943241),(1380,1040453574210543817),(1381,1121528814205984944),(1382,9335137998013806002377),(1383,137455665471710),(1384,74357498236005666428141736),(1385,9335178535360469369037),(1386,9224457533572756660429),(1387,9298280544712330551512),(1388,9298280541963484373208),(1389,9298280544712934490313),(1390,8892389116998885998797),(1391,12081045676),(1392,1139539913106604205),(1393,1139541013624946888),(1394,1139548159443443821),(1395,1139539913106481325),(1396,1139547609687875765),(1397,1666385744035799095),(1398,9224218816401273946282),(1399,9150666051479267893455),(1400,576524530555273298),(1401,1139547610694869214),(1402,1121520016703463627),(1403,5111783788617762958097788251603144),(1404,9335137998015416770772),(1405,9187491977385201008838),(1406,139104731619550),(1407,132502963200081),(1408,4464548966684519170080),(1409,8117409665079062012051),(1410,71335294344907842708373691),(1411,75566534713553545852207242),(1413,76473745677191467822153941),(1414,8670969627573507727499),(1415,9224218816399394660499),(1416,9335169523212338495688),(1417,1139544862318485724),(1418,1108004270019043529),(1420,139100905898152),(1421,16980091048),(1422,1008927826257715356),(1423,13208413748962376736809),(1424,1139548161054572701),(1425,1612398074985767010),(1426,819750800968704143),(1427,121510599155912),(1428,11879522449),(1429,1139513520800604305),(1430,4722789871817119457309),(1431,72544146395566073112510632),(1432,9298244509318241714379),(1433,8670969628123868012742),(1434,76171514199766512648708300),(1435,70730351770212816748380361),(1436,132505111208096),(1437,132506990731433),(1438,121510196502728),(1439,13208332681419164295238),(1440,8523373161384344993938),(1441,1040450275608486035),(1442,1040449725315375251),(1443,74962477695182193261486278),(1444,3039575),(1445,1139543212782157992),(1446,100067437764751),(1447,626472622134709627167821955244),(1448,188022394642454),(1449,12322934001327489499150),(1450,36890458415884101869823200731308621967),(1451,28413151295152709897109530),(1452,13208949749344904732793),(1453,76473708738656327804879028),(1454,9335137990867584409801),(1455,12987016787981905813536),(1456,123155772473377),(1457,9335174021314206367904),(1458,626468390340884628702179721376),(1459,238047958712342),(1460,8892375600151817486536),(1461,3394592755169422950425),(1462,75566608324875160833597610),(1463,137455665397975),(1464,9261387053816065310918),(1465,1121520016837714127),(1466,76473782561672416254722225),(1467,38689205310397983312052250),(1468,9224430485583491883162),(1469,114852675792881974466011165),(1470,1080994218401956011),(1471,170435509968951),(1472,123709890822301),(1473,8302034751047790559389),(1474,1126002723327918234),(1475,9335178530961349058748),(1476,9113741038131101425834),(1477,1058449279075868826),(1478,74660061741312600339505294),(1479,1085463729074946190),(1480,8191286724913870004363),(1481,8486322025257252274310),(1483,9187564045425740357849),(1484,9076843046387410395305),(1485,74357830295411194431144107),(1486,3247018815225405685786),(1487,8670987641421523443850),(1488,8302034753246746378385),(1489,11611119761),(1490,9076766475296865173639),(1491,932341891634348177),(1492,1040428282691272873),(1493,12685107368),(1494,1126003273486385299),(1495,85771571437601),(1497,8892330556458291241158),(1498,134702389682322),(1499,15680799886141133815856),(1500,74357129233564151586283658),(1501,4990044759108075065385043228024854),(1503,1950085030084952078),(1504,72846488427326089379152024),(1505,98416425255046),(1506,9224214310052397531275),(1507,69823804979453883109982342),(1508,170428262178854),(1509,8634085135073625366571),(1510,1711436585998188573),(1511,1080961229026328720),(1512,32644945066125572801159182),(1513,32644945066119525420056590),(1514,1612347497450889254),(1516,8855274904080005603375),(1517,614092617278932527195276755086),(1518,1062978720112394410),(1519,13651153624428450390066),(1521,76171182131347188388020378),(1522,1108012517093924999),(1524,132505111232681),(1525,8486511180284925698087),(1526,68010268703105896915665053),(1527,1130528314731618442),(1528,1062179152878923515043709591562),(1529,1139544861982818491),(1530,9335178522163913654445),(1532,76473745582605979170234528),(1533,9335092956520846581959),(1534,75263934305763913543311520),(1535,1049465171377447046),(1536,1139545961427378383),(1537,1666395640982986802),(1538,1126029114627170474),(1539,79170139185167),(1540,113259361722383),(1541,1504261104783188038),(1542,111225898279992691517685777),(1543,871548477895258300936769241117),(1544,9224457533572756381866),(1545,128106460790951),(1546,9224218816401273733266),(1547,56826413423925238221193362),(1548,9224218816400871252138),(1549,9224218816400871252141),(1551,842272098110234792),(1552,1126002723126616218),(1553,74357461319992925412966534),(1554,137451504312490),(1555,11745444009),(1556,1108012517093335079),(1557,76473782304935348033396906),(1558,9335169526511208620205),(1559,9224214306203972616334),(1560,9150287705671201398812),(1561,1080987064529297504),(1562,83572548182049),(1564,1085495068646342832),(1565,1130531065322496166),(1567,1139543209359564969),(1568,123709823770769),(1570,68010268631032906560807060),(1571,9187519004480523329683),(1574,56826413423925238221193367),(1575,76473561182725831608721580),(1576,1139542659670909103),(1577,6899879516919020281999),(1578,96768768680078),(1579,995390085313699978),(1580,122608097337514),(1581,9224430507025579335855),(1582,1053969871657287846),(1583,103916399616170),(1584,138553297805468),(1585,9298172445125053251740),(1586,128651249983597),(1587,76473782561672416254722220),(1588,623994626140594960057253593254),(1589,609133602681357536392912240786),(1590,9076838540035648512135),(1591,123709286916241),(1592,96768768532615),(1593,132503232192687),(1594,932341891634380939),(1595,132503768899729),(1596,130303873360038),(1597,9298280541963685331113),(1599,128655344132265),(1600,76473450479738993033724076),(1601,576519581544865806),(1602,4722803383715915628573),(1603,8892344075504718643412),(1605,9335178535360469491900),(1606,16711516328),(1607,1139548161054572725),(1608,15705358435),(1609,916151800548483178192161341490),(1610,1108014716050596027),(1611,4990042282019735149659721414852808),(1612,1117024664621359272),(1613,13355929156955920621615),(1614,2089320948200596116642836349575182),(1615,1139548157295566941),(1616,1139548160852885677),(1617,1121524415823773900),(1618,8191291231262544879761),(1621,9150548930945954291766),(1622,623997044324487282614945054891),(1623,1117024664621293736),(1624,1117015867252736089),(1626,83571004678233),(1627,1080981022584717456),(1628,609136927743901839185151672526),(1629,96768768655499),(1630,16443400338),(1631,5132068666241372136679530912972944),(1632,8892344075503443116185),(1633,16174710961),(1634,1085491219280551951),(1635,128104850071694),(1636,1855549574514278488),(1637,896308694488260742),(1638,12081045649),(1639,68010268698602847581364384),(1640,8302034750498034778272),(1641,68009899714159784504950952),(1642,1139545409590984885),(1643,778327),(1644,9335178537559492362413),(1645,41543141804056209742195004100090216622),(1646,8744810635517526139046),(1647,12282331304),(1648,1499308),(1650,96768768458791),(1651,9261323982526869790862),(1652,9298194954321929101383),(1653,74962293209700666021634215),(1654,1540348727217815631),(1655,792729752087707787),(1657,74962477695182193261084838),(1658,10805313552),(1659,88518270001231),(1660,96218878664810),(1662,75264524642109965081100456),(1663,10469777501),(1666,1085497267669303441),(1668,8265069165717538734161),(1669,932341339932188806),(1670,113811198722191),(1672,188030850367510),(1675,12618581870388051640342),(1677,1630361895557521450),(1679,1035945026109628550),(1680,1058449279075877039),(1682,74962477717695242857513110),(1683,10470252679),(1684,85772310077578),(1685,8892272009660383592600),(1686,62871780364736984255660168),(1687,927826745054322822),(1688,1139543212648267963),(1689,9335169523759611076788),(1690,9335137991417541386413),(1691,9187491980133442781341),(1692,9335119977016817238189),(1693,1013431426757615773),(1694,842273747646120104),(1695,1135039055613829232),(1697,75564800543959236167983277),(1698,13872528070710125273191),(1699,1139544861982556347),(1700,13356005721448725102671),(1701,1062978719843836074),(1702,1666460512773005362),(1703,10470006877),(1704,999920078052524128),(1705,102814874558598),(1706,1540297598852866070),(1707,1139514622124392616),(1708,1126003273486483626),(1709,76473708756678421285134508),(1710,74962477695182193261469903),(1711,76171551088751611135533226),(1712,131951059410991),(1713,235851150450710),(1714,563016480183779388),(1715,74357461319993475504464023),(1717,1085497267669557417),(1718,127005338452137),(1719,126457662332999),(1720,15033934011),(1721,1058472918575866025),(1722,1139513522210095258),(1723,8486430115490425069607),(1724,1013428677307007121),(1725,130304208887976),(1727,63145347830456800377844449368525332506),(1728,9298212957725321977899),(1729,12684861593),(1730,1139543210835968173),(1731,1013431976714764465),(1732,96768767647783),(1733,11745337497),(1734,544755279439158684859608834192),(1735,9187564043226247192752),(1736,8302034751048058667153),(1737,1013429227197423769),(1738,12013895848),(1739,1049465169229701263),(1740,8302034753247350784207),(1741,1558298802887548957),(1742,9187564039927511089312),(1744,1013431976714248337),(1746,1693419988130340967),(1747,1085489020795486384),(1748,170434436194354),(1749,1053939631262097546),(1750,9187491980683265704093),(1751,222655064268806),(1752,1842038775900110888),(1753,1139543212648169648),(1754,139104865837229),(1755,1013431976714698841),(1756,1085495068646301872),(1757,9335065933273479315616),(1758,1121528814004240556),(1759,4722911480553876996184),(1760,11585037196439035723823),(1761,139105000063157),(1764,9335178533710866120880),(1765,1139548161053532221),(1766,8634085101539662078048),(1768,132506990280873),(1769,1085495617529675945),(1770,9187491980684071370912),(1771,1139534415615631505),(1772,75264524615086170910752925),(1773,1666400589724704818),(1774,16912228445),(1776,623994626214584604382704558251),(1777,1135043452049031193),(1778,1135043452049481760),(1779,8117414155484147122321),(1782,563016480385064992),(1783,96768164479022),(1784,108202661326189092844003375),(1785,1121528813870096557),(1786,932341341542989959),(1788,12282396844),(1789,11745435790),(1790,842269349196734606),(1791,83568722632727),(1792,609136625549358419379538477223),(1794,9335178537559156818107),(1795,75566497648920365450494099),(1796,5071181813677716587880704436977836),(1797,16913268865),(1798,38689795628729638756933664),(1799,1499256),(1800,75566903472783638989717650),(1801,8228094636420958159018),(1802,76171219020334484220641449),(1804,8265136755452319170704),(1805,85772310036623),(1806,1135039612953878697),(1807,596757829619396427690647609520),(1808,1630361895893065770),(1809,4722803383715714301978),(1810,134702188298408),(1811,12483518599),(1812,4722789847075960176654),(1813,170436315242534),(1815,9298244509318241558704),(1817,13356496611057450049583),(1818,270248416926547994),(1819,9224322399742794809491),(1820,98967926169768),(1821,37783212016547851070570576),(1822,132506721820832),(1823,128105185681579),(1824,13208350699117684908079),(1825,16107184225),(1826,91281500236679177088491567),(1828,15975961310911032246286),(1829,103365905424529),(1830,138554572284001),(1832,8855491099955487432747),(1833,1080963428250927248),(1835,75566534713545849337888924),(1836,9150512881256066572303),(1837,128657693171867),(1839,83571004612695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501643,get4 s2501643 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501643 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb449182b10f29 0x35842d28725116e 0x35c00481570f52 0x22841f98491084a) (w 0x5c04c83950776 0x1ef44ba87b70c2a 0x14640ba8473112e 0x1ed4277863f094e)) (q (w 0x190c45189a70f72 0x36443388f71252 0x2665db8bdc802f 0xf3200bc0171c1d) (w 0x113c1f84175864a 0x6ce1dc84510892 0xee40d98b151179 0x23dc2f8801710ce))) (q (q (w 0x26bc1b4874a83f7 0x20a2120c44705fe 0x34f21b5c5b3011a 0x251c601441584e6) (w 0x1ef431f82270b96 0x5940f6883a8923 0x240424889cf04de 0x161c1af87b7071e)) (q (w 0x26cc3dd89af0af2 0x129c2168451089e 0x17c400b88670772 0x7ec06c87b511ee) (w 0x129c13b824082cb 0x26740fd88f70772 0x7b6433801702ca 0xd1c2ae827302bd)))) (q (q (q (w 0x109406b8009045a 0x7b427789a70096 0x17c44948165133a 0xee406c84a711ee) (w 0x5e451801710ce 0x197a025cb430011 0x295c0b58e1f011a 0x2ccc278884f158a)) (q (w 0x114422789b3164e 0xc141c8804d0096 0x36443384a71126 0x228c47b80170bde) (w 0x219c1dc88a281af 0xd9454e415f81ae 0x359a0b2c4511366 0x16920f6c0df0bde))) (q (q (w 0x1a7439481e50a3e 0x17bc31f87390e6a 0x7ee06b8395002e 0x7ec2e085cb1c1d) (w 0x2e4403187a91ac2 0x13a427885530e86 0x12c21483d103da 0x1ee43de89b301be)) (q (w 0x17bc06c84a7060a 0xebc1dd801702be 0x23dc43380d71146 0x5c2f784a70c92) (w 0x7b457e84f081b3 0x129c18289b30852 0x228c1d780170bde 0x23dc43380d901ae))))) (q (q (q (q (w 0x17e42e489a0802f 0x35e31f87271056 0x29541af8b4d0b65 0x3664498a5710aa) (w 0x6f20afc0170f55 0x18842a2804102ba 0x151c119822b09fa 0x300c1768563163e)) (q (w 0x1ed422389af09d6 0x244c39788b701b2 0x17ec39e873f103a 0x26742168449089e) (w 0x5c433863f094e 0x172c0af88a311ee 0x6f627887b70f76 0x129c38086f11081))) (q (q (w 0x13ac3dc85cb1146 0x6f45778db70f6a 0x228c47b8867094e 0x6f627887b70f76) (w 0x15943da85190835 0xe541dc87b915de 0x18fc3db84f1037a 0x172c45188f710ce)) (q (w 0xd0c4d941bd8f76 0x26bc2bc89b283db 0x267422781ed1126 0x7b4428804a83f7) (w 0x219c2f68893068e 0x20b40fc81f084df 0x16c1b785630a9e 0x138c46b8867027a)))) (q (q (q (w 0xbb447d815310ce 0x20cc39e881d0716 0xe3c03c85810766 0x23ec0ae87a9094e) (w 0xbb420c881d1366 0x7b4419838b0e7a 0x23dc43384a7085a 0x13bc26f88a302be)) (q (w 0x7ec3dc826f0f6a 0x228c47b8867094e 0x1ef40de87bb0b96 0x23dc4d9886680b7) (w 0x640a180da8687 0x10a45a1801710ce 0x17b425388a3060a 0x24fc289436f91ee))) (q (q (w 0x228c182863f1772 0x129c1a188f70bda 0x1d0c1b784e08767 0x1cbc39e83b3068e) (w 0x37c27483d10b82 0x23dc43384a715de 0xdbe1a188a30f76 0x1084130838519c9)) (q (w 0xebc49c83df018e 0x219c25386431142 0x246388ba48767 0x190c0ab88a10766) (w 0x219c1dc84a70ab2 0xece5e487ac82af 0x156c0d681f502a6 0x1ea40ab838319ce)))))) (q (q (q (q (q (w 0x16942b181f91ac2 0x1d1435587290b3a 0x23dc31f85f90e92 0x1464277834302be) (w 0xeec1d7836f0f6a 0x1ef42e581bd072a 0x16c1dc87b90f76 0x36a02dc8a310ce)) (q (w 0x295c214801f01de 0x5c25383051686 0x17a443384511146 0x237c3d4415791ee) (w 0x185c0af815302ba 0xbb41c286690c92 0x176c3618421018e 0x1ed44e384eb07ea))) (q (q (w 0x57c3db84f102ae 0x17a445083af064a 0x219c25388f708a2 0x154c46b41bd9146) (w 0x3bc06d80190e86 0xc145a181570852 0x219c2288017094e 0xd0e45188f70bd2)) (q (w 0x26dc35381910131 0x18fc0ae8d6104c2 0x2663da87b902be 0x2e4c0d38dfb02a1) (w 0xe0400b80990f52 0x108450e80c7070a 0x271c1fa85db0d86 0xebc45081bd0686)))) (q (q (q (w 0x13844ce83950776 0x114451785e9064a 0x23dc43384a700b6 0x364577405b9146) (w 0x6cc433409989e2 0x544121867e81b3 0xbec102820b0d92 0x7c40fc85a50626)) (q (w 0x15142a585690322 0xbb43d4838b0666 0x2c7c0a9815d02c2 0x244c39484f9146a) (w 0x146439e8745103a 0x13ac06c87b912da 0x10b422480990f6a 0x5c31f84a709be))) (q (q (w 0x228c1b888f719ae 0x1edc433805b02be 0x23dc4338a2f0f76 0x1c8c4cf87a88133) (w 0x1c1c40e815302ba 0x18fc1768385146a 0x1ee428c839502be 0x36645188670772)) (q (w 0x31c1e8892504bd 0x8cc06c84290842 0x129c32186130f5a 0x23dc1d789b302be) (w 0x1eb206cc8a310ce 0x1674119856314d2 0x1d1439787291806 0x29842e485f90e7a))))) (q (q (q (q (w 0xe540af863f01b2 0x1edc275805b075e 0x23dc57787b50a32 0xee43dc87bb09e2) (w 0x36645188670132 0x3642f481571369 0xed41d789b31122 0x23dc27880990772)) (q (w 0x266433805b1146 0x137c224844f1621 0x36643384a7145e 0x129c0abc5ed15f9) (w 0x58602d88f70132 0x8cc2e489710519 0x19b441587ad0bf2 0x1674396872701ae))) (q (q (w 0x15642b085630322 0x18441ca815f0c7e 0x5843da851909de 0x3641dc87b90f76) (w 0x219c47b805b0132 0x256c5e441bd9146 0x1cb406b86ab0f5a 0x18d42b185510b3a)) (q (w 0x6f41c1815f0c7e 0x1eec0b087b50a32 0x219c30883b90f72 0x16c04c80d9072a) (w 0x1ea206bc8f71146 0x1eb40ae81f910ae 0x1ca44ab82610b4a 0x1d243a280c70d56)))) (q (q (q (w 0x17241fa85f90846 0x6f41c1838101ae 0x1eec0b087b50a32 0xe540af863f094e) (w 0x5941dc87b91142 0x23dc04c861101b2 0x35e451886700b6 0x35c2f483431369)) (q (w 0xee41da81651122 0x16c04c861101b2 0x16e43388f71146 0x12a04ccdff0f61) (w 0x35e4498a55068a 0x214444983470095 0x58610985b481b3 0x904449835d14a9))) (q (q (w 0x16c43384a70772 0x1ed20b2c8a311ee 0x5943dc8aef12ea 0x1eec23987b709e2) (w 0x228c4d388970f7a 0x6f6433805b11ee 0xd741b48893135d 0x255c55387ac8483)) (q (w 0x187c3ab82438d56 0x26b44d780c70ac6 0xbac4d983f301b2 0x18fc25383b90482) (w 0x172c0af88f708e6 0x219c02d88970f7a 0x5ca120c8a30f76 0x10b441987490cda))))))) (q (q (q (q (q (q (w 0x97c547895085f7 0x1d2439e86ab0e5e 0x64411982fb0bf2 0x12545828bdd0f5a) (w 0x129c174835d06d2 0x172c0af88f70c7e 0x219c02d88970f7a 0x1ee43da85191146)) (q (w 0x17e4121874885f7 0x31c0af863f094e 0xbec17583f3135a 0x9bc3da84ef0a32) (w 0x225c3de85cb094e 0x9043dc87bb00b6 0x23dc45189a7037a 0x20d44ab424390ce))) (q (q (w 0x2b0428c87ad0bf2 0x31c1c087b509de 0xfcc439842101be 0x90c1d784d71142) (w 0x172c0de82410f72 0x129c4d388970f7a 0x23dc02d88670c7e 0x6f63dd815f1146)) (q (w 0x111c120c2ff112d 0x219c25383b902ca 0x23dc2f688a300b6 0x172c49a8a9e82cb) (w 0x146402d84730c7e 0x225c2498b368487 0x219c25382430f7a 0x1edc45188f700b6)))) (q (q (q (w 0x1ef42e58e3a8487 0xe541d784db16ca 0x5943dc85190486 0x11cc43384a70f6e) (w 0x1ed43dd88a300b6 0x59647b81bd0bda 0x64416e8e570f59 0x1ea40ae81e11792)) (q (w 0x145c2da816103f2 0x1a74355882b0bf2 0x172c30f87570eaa 0x2a945c187bd0ac6) (w 0x11cc31f84a7112e 0x17b43da815f00b6 0x2b544d981930772 0x228c47b89ed0c86))) (q (q (w 0x4f4630416190ce 0x26cc0c9824380b6 0x9be45188f710ce 0x25bc0f5808d16a9) (w 0xbfc1c8826f1b66 0x26cc0c9816105ce 0x219c25383b915aa 0x23dc4f686431146)) (q (w 0x5861198172811b 0x5744af871f11f5 0x5843d681ad0f52 0x187c2b1855b0322) (w 0x1a74336881d116e 0x17e43a4873d0e7e 0x29f42e58b271706 0x18fc25388970f7a))))) (q (q (q (q (w 0x228c02d847310ce 0x5863dc851902be 0x23dc227824309c9 0x1eb2121c867094e) (w 0x2f2412e81910cee 0x1a740af815d12be 0x31c48e426f8d56 0x129c11989570b8a)) (q (w 0x14217dc15f11ee 0xc4e0d6855b0c66 0x9bc3d482fb0f5a 0x1d2439e86ab0e5e) (w 0x125c28c863f0bf2 0x358217dc05b10ce 0x1a9c44f81e5028a 0x219c0ae8bc90687))) (q (q (w 0x1f9408a434582be 0x199c4ab80e30f2a 0xa3435a86b10cf2 0x6442a886370556) (w 0x284c3bf8537184e 0x172402d849708e6 0xe2c094824305f6 0x1dc03d815f0466)) (q (w 0xe4403183450f52 0x1d244b688a305fe 0x58422784e50f72 0x190c4f68165011a) (w 0x1ed43dd8867094e 0xdbe47b81bd0bda 0x14dc613819102e5 0x1dc1b7866d1426)))) (q (q (q (w 0x8cc1a287a900f6 0x113c272815f0f5a 0x228c17f839100c6 0x5841218497094e) (w 0x2342f687b50c86 0x6f447b89ed02ca 0x5ce02d88670f76 0x13e42dd834304b9)) (q (w 0x219c0ae826f0e16 0xc4c3d4426f82be 0x125c17d817304de 0xe2c1c880630486) (w 0x58422782ff09ca 0x228c02d8867094e 0x1ee428c89ed0c86 0x17b43da8165011a))) (q (q (w 0x5863dd88f7037a 0x5740b9c1ad0f51 0x1aac4ab82610f5a 0x156c06385f90e92) (w 0x25341c085630846 0xfcc3de8a7d0b96 0x136c26b88a11122 0x1ee428c8161072a)) (q (w 0x17b43da8165011a 0x129c0de864313da 0x16c23988670c7e 0x1eec0af88a311ee) (w 0x18c1b48948811b 0x2cf41f9838f05d6 0x1aac13080c7084a 0x57427c870b0d3a)))))) (q (q (q (q (q (w 0x57c451805b094e 0x219c04684510bd2 0x84c2d9416191ee 0x16c44b88f913e2) (w 0x5843d488671146 0x145c3db87b509d6 0x16c44b8ad7065e 0x219c228885101ae)) (q (w 0x23dc451808d0bd2 0x2bdc4e34161802e 0x16c44b816102cb 0x219c228885101ae) (w 0x23dc451808d0bd2 0xe3c1b5855c81af 0x13ea0b0c35d06d2 0x109421080c705da))) (q (q (w 0x1ea40b082eb07e6 0x1ed442884e502be 0x228c06b80d909de 0x17a456b8517094e) (w 0x225c47b808d08a2 0x7c20afc86700b6 0xcbc0af82131736 0x16c44b801715ae)) (q (w 0x35c42884a701b2 0x23422885e91146 0x3640b288f710ce 0x228c02d889701ae) (w 0x23447b84510bd2 0x17a44518b1510ce 0x23dc433808d08a2 0xffc06f89c6802f)))) (q (q (q (w 0xee41da88a107e6 0x2342f48451002e 0x219c02d88f71146 0x16e036826a802f) (w 0x14d41528d751aad 0x2363088879087e 0x3a407580b70051 0x2de0c08c7a8053)) (q (w 0x35e67e85270a1e 0x28b206ccb8109c1 0x11441f983ff01be 0x5860d58b9282bf) (w 0x10820b2c64315d9 0x246c49641bd863a 0x5c337424385c2 0x1944325881684d7))) (q (q (w 0xbee66e85b284df 0xc4e00e80190851 0xcbe325864d1029 0xd0e3d789e90f6d) (w 0x268a1a2cc350f65 0xac45ab436994da 0xdae19c801701f6 0x152425882891345)) (q (w 0x19bc38b86ed0e9e 0x159432687bf0ec6 0xda44d54289802e 0xb94173849c86d3) (w 0x5c0ae8e2886df 0xe0e2bd81508703 0xf7e2da85b30a66 0xd1220dc3630ec1))))) (q (q (q (q (w 0xce414444918506 0x127663287b88513 0x2062253c13d1b59 0x373440044f984de) (w 0x13f62b2898a89f7 0x139228fc3c509c9 0x3da0a0c3c50282 0x2ab205dc0bb01a6)) (q (w 0xb9458e45338aee 0x1ebc1ce87b88a6f 0x2044328880e8aa7 0x1eec32887b88b03) (w 0x1f0432987fe8b77 0x176e14387a90332 0x147a2f8c2190b6d 0x263c1a2451f828a))) (q (q (w 0x1f9414745fb8252 0x18fe09c898e8c3f 0x17c232fc44f112d 0xfcc52545f18b0a) (w 0xcbc27c4669896a 0x1dcc0ae876a89f3 0x2a60548c6a8cdf 0x145233bc14b1c29)) (q (w 0x1ee2185c30b02da 0x19e63de87b71a92 0xa1227dc4fb1009 0xfe4513467f826a) (w 0x5743e746af87e6 0x30cc40246b59012 0x246c63346c99c9a 0x261c51946f1857a)))) (q (q (q (w 0x5c4f34701857a 0xce437e846a8e07 0x1abc64b46fd802e 0x25843a646af944e) (w 0x34ec56446618cc2 0x5c3a047079702 0x103600b840c8e17 0x1322266c0170999)) (q (w 0x5c23744c9802e 0x11b600b846c88df 0x132a235c01708d5 0x5c26244cb802e) (w 0x104600b8410898b 0x103a209c0170825 0x5c238440f802e 0xdee00b837a88e3))) (q (q (w 0xde21bec01706f9 0x5c1bf4379802e 0x1c4600b89e486ff 0x278a251c0170945) (w 0x5c50c471f802e 0x1c9e00b8a1a8e4b 0x1a0a396c0171071 0x5c3af4683802e)) (q (w 0x1cd600b8a0a8e5f 0x19023a0c0170ec5 0x5c17e4641802e 0x1d0e00b88a685fb) (w 0x29e23a2c017142d 0x5c372474d802e 0x1d5600b883c8dcb 0x174a3abc0171659)))))))) (q (q (q (q (q (q (q (w 0x5c54345d3802e 0x1d8600b88488ebf 0x20c23b1c01715e1 0x5c340478b802e) (w 0x189e00b86268d03 0x35923aec0170eb9 0x5c5ab47bf802e 0x134600b84d0903b)) (q (w 0x2c02416c01714bd 0x5c3864831802e 0x20ce00b8d7e8e1b 0x264a41cc017132d) (w 0x5c642483b802e 0x1a6e00b869a907b 0x327241fc0171151 0x5c7114841802e))) (q (q (w 0x20de00b88369093 0x258a070c01701c1 0x5c6df484f802e 0x218e00b8a7490ab) (w 0x1d9a433c017181d 0x5c4974767802e 0x150600b854090db 0x383201ac0170069)) (q (w 0x5c42d486f802e 0x216e0f987a8802f 0x1eaa439c6e10821 0x282420740998132) (w 0x13543048e3c9147 0x61c4f885b6914f 0x2d9c37148a98296 0x1eac209815d0dc7)))) (q (q (q (w 0x207a45ec7b51ade 0xdfc3d748f5827a 0xdfe20886df0da6 0x35bc20985bf1be1) (w 0x229438282630f62 0xdec36b86d10d56 0x6c0bb46df82ba 0x2406036884091ef)) (q (w 0x1c143d588fd1be1 0x1ebc3da84b30da2 0x1fc0fa46d18f62 0x24760bb8cbb1227) (w 0x28fc491c00718d5 0x7cc278816d00fe 0xfd42bd88a703e2 0x290c14181511af6))) (q (q (w 0x30e41e389bb04f6 0x2b2c6c785b506ca 0x14c42f385270502 0x13543028648914f) (w 0xb842d985b10c2e 0xb540e481cb0346 0x6c0f98a73124b 0xb5463d88a702ee)) (q (w 0x7c44928c8c924f 0x249616a8c7b124e 0x249e1df85a71499 0x7ca494c3d90825) (w 0x16c4496c1f11b2e 0x2494539857b034e 0x1b7c3d548a7914e 0xe6404c87b50f5e))))) (q (q (q (q (w 0x1c1418c0901b6 0xd2432286430006 0xefc27789270666 0x2f741ca83c70772) (w 0x15ec2d98acb0b62 0x305a1ccc8a70f52 0x76402e8007008a 0x1b4236fc14f0572)) (q (w 0xe54461892f9812 0x24d42f4892e926b 0xee41df86df0c2e 0xb542d98395078e) (w 0x13c467e88f50f52 0x1b7e0a588a70732 0x1b4630b8b6f0da1 0x22f63d883d91179))) (q (q (w 0xfd4524892f8132 0x2bb43218a15137e 0x137426a8cc50da2 0xb541ca83b90b4e) (w 0x19a455146d18506 0xc3c49784b5145e 0xc44491834a8cd3 0x3132188c391071e)) (q (w 0x28ac361807d0092 0x2cd430b83f30622 0x19a425b8649133a 0xc4614187a905aa) (w 0x289430b88c3125d 0x14693834b182e 0x183430283110006 0xb840a286d10b6a)))) (q (q (q (w 0x1b7c2c381d50506 0x23d41cc84f119fa 0x14c416a814f0296 0x11b21ccc8a70f52) (w 0x9dc3d545319a9e 0x174c377866d11aa 0xf643f284850562 0xb543ca87bd0f5a)) (q (w 0x1b0e3d88669827a 0x12d4643841b0949 0x79c1be8d76894b 0x14c2368c89f0da6) (w 0x1bac3de87ad0fca 0xe6460481910da2 0xe544538a730f52 0x12941f98a2f133a))) (q (q (w 0x9ec16f85e51486 0x109417683d104ee 0x12d422885e90852 0xb540a2813d0d86) (w 0xac40ae88d2894b 0x1ed43de87950f56 0x229c3d487ad0fca 0x9dc521860f0b5a)) (q (w 0x17a41f983f5145e 0xf8c05583e707ca 0x129406382d5027a 0xb7c2aa839887c7) (w 0x192412a84f102a2 0xc3c13b8a4319fa 0x2874210828115b6 0x1ec416a84b50bd2)))))) (q (q (q (q (q (w 0x11443d8430f8cd2 0x19a40ed830f0a63 0x84c13b88a6861f 0xf8c18787a90aab) (w 0xb7c5cd8398861f 0x2bd41a5827b02a2 0x36c003807d071e 0x2874140855504ee)) (q (w 0x12940a281430bd2 0xc3c1dc84b707c6 0x19a429886690f62 0x13c449280d680fb) (w 0xb54324861505be 0xc42187c5e9096a 0xb6c5e0841b1af6 0x2674553827b05be))) (q (q (w 0x4f41dc88510aaa 0xa0425a81450286 0x114416a85e915b6 0x1bf2188c07d061e) (w 0x1ef43d787b7090a 0x18543d48c090f2a 0xb7c1ca8649114e 0x292435783d1145e)) (q (w 0x51409e830f0622 0x17a456d84b500fa 0x1f613b845105aa 0x35ec5658bc11179) (w 0xe640a8430f8132 0xa0413d82df061e 0x1f413b813d0f52 0x84c453407d8286)))) (q (q (q (w 0x1ee203ec27700fa 0xc463de830f8c9a 0x184c15e827b15d9 0xe6413d8c1e8733) (w 0x19343de43e38502 0x14c60d68e56894b 0x23a2013c02701cd 0xc4c02540e78032)) (q (w 0x184c615404b8972 0x155630988828627 0x149c30a80b71875 0xed40af88a0816f) (w 0x19a66d384e482bf 0x27da361c4b5158a 0x2412368ca5903a2 0x1be426246df8972))) (q (q (w 0x229e32984350e82 0x1d1245ec00719dd 0x158c52248d38332 0x1e761ad879c91d3) (w 0x157a482c4450991 0x37d4685492380a2 0x17be2f78514924b 0x2b3a497c33906f5)) (q (w 0x18545bc49358c2a 0x24fe1ec87029273 0x5be323816f1471 0x22941318c290825) (w 0x8ea4a3c6470cce 0x249a11dc5770a66 0x2b2c2d885b309de 0xfc2493c4b70c8a))))) (q (q (q (q (w 0xba41df8add0a56 0xf6423843bf85ca 0x17045a4841287e3 0x28f428984e905da) (w 0x1ea24a4c6470306 0x1cac0a8494d841e 0xd261ae834892b7 0x9444ef81c902a1)) (q (w 0x236c07c846c92bf 0x2fec52d4961854a 0x25b60f887a892c7 0x25c64778a930ba5) (w 0x25d61ec80fb1739 0x12c24c3c32114b5 0x276c55d49938dda 0x266e2498988932f))) (q (q (w 0x1bf2451c2331145 0x21743d446fd87b2 0x269e65c860e933f 0x225a4d5c8871b75) (w 0x266626f862f1332 0x26d644b84db1599 0x2a8a4dbc5e71519 0x212c3da49bf8bd2)) (q (w 0x273e6938c149097 0x1d8a4ebc3d908d9 0x15dc4bb49df87b2 0x15641ad8a4c93c7) (w 0x279e1048c1a93cb 0x27ce51f831d0a19 0x28063a086e11aa9 0x1fba505c4b70f5d)))) (q (q (q (w 0x69c1034a0d8c9a 0x283e3708412840f 0x308250ac2c517e9 0x9dc6994a178c8a) (w 0x28663de82c51a72 0x191424b813d1135 0x32e13b80ca9437 0x33cc2dd826d0f51)) (q (w 0x74413b826500aa 0x5144d0863b0b92 0x191c32280cb09a6 0xb1450c84f1096e) (w 0x32e332873480ab 0x186402a426587b2 0x18fa02ac14b029e 0x1b4c320426d8576))) (q (q (w 0x84c62f8c188ccb 0x6340a84a19835a 0x289615587be943b 0x28a66608b8114fd) (w 0x16d2515c4790991 0x208c3db4a2f8a56 0x1ebc3d687b30f72 0x81460c48238f2a)) (q (w 0xc3251cc1a30572 0x37cc4f3401d803a 0x279e38b8640861b 0x1594326826b1421) (w 0x7cc47b81f09423 0x28f6058823e91ef 0x50251fc3ad0995 0x368444b814188c2))))))) (q (q (q (q (q (q (w 0x29260e58d32948b 0x3562525c6131ab2 0x2b42527c613038e 0x185461d84f10306) (w 0x11ec2374a558c86 0x346c2df847094b3 0x297e0b68df48b7f 0x298607c8a9104c5)) (q (w 0x319c1278a71169d 0x17646334a6d8346 0xe142884a75829e 0x7da53cc1f50b6a) (w 0x27ec6a34925924a 0x3812543c6130582 0x279c2a34a8d8c26 0xce42a44a8f89d6))) (q (q (w 0x30e2548c6410e2e 0x2a7644b848f0a52 0x7d4288831d0039 0x762958167145e) (w 0x2a862d88b6d0eb5 0x2132514c1371451 0x9ac39e484d84d6 0x2aee28b884c954b)) (q (w 0x1d5255ecb3b02a1 0x36341144ac1872a 0x23d615d813d11ea 0x24ba56acb4d0721) (w 0x24545394adb80da 0x24c42bb876495e3 0x2bd63098dc3184a 0x1d9615287650545)))) (q (q (q (w 0x1fa550cde11541 0x1eea45ec1f3117a 0xce423848e191c2 0x2bde3d787b707b2) (w 0x23cc2778d270119 0x191c1728986811b 0x17b420c8446930f 0x5fc5ec44198c8e)) (q (w 0x1bea0bfc1e503ce 0x61c71c46fb8cca 0x26cc4ce4b0185c2 0x10dc36c84cc960b) (w 0x193c24686808db3 0x296607d8a589613 0x136c44b84d90661 0xbcc4398740962b))) (q (q (w 0x2c5e15887be90e7 0x233a58ec5cb0eb9 0xc7c59348cf8aee 0x1972596c38f0722) (w 0xba159c2b3056a 0x60c045801501e6 0x139419885130722 0x179c22f852d0602)) (q (w 0x1bb41f84015896e 0x1dc5968d788117 0x12143d042b58776 0x279c2a543319026) (w 0xcde19b87bc8a97 0x19760ea863313e1 0x204e47387cd11d9 0xd24f3c2090f51))))) (q (q (q (q (w 0x16144814b2d8bd6 0x8cc3a24b358296 0x1a746b081e28e8b 0x2d263268740966f) (w 0x255a5a6c20f1751 0x10ec06684110cd6 0x2d5e48b87bc96ab 0x6be1a381af0ac1)) (q (w 0x2c3a5b2c4ef087d 0x27bc1e44b0f814e 0x36cc0c488788793 0x1b7e2f686de93df) (w 0x136c6378bcf05c1 0x60442e4b67891e 0x384a0c0c1ad03e6 0x386a42ec63913f6))) (q (q (w 0x92c58049fb815a 0x136026879c96db 0x117622e84611621 0x1eca3cec81b1b4d) (w 0x19543d94b7981c2 0x34d402a4b838f72 0x243c4f2405595ce 0x30343b4490f8c8a)) (q (w 0x2a243de4b918f72 0x2a263db87af0f72 0x2e04532813b1ba9 0x1ef424e859e972b) (w 0x2fe4448459f8f72 0x2e76249834a9737 0x285624986131429 0x248a5d2c6151821)))) (q (q (q (w 0x154c34049238362 0x2ede6ee87b29763 0x1dbe3b78d091001 0x2e6a400cbb70d01) (w 0x10dc3884b9b896e 0x9dc4098b78977b 0x352a20ac4150c8a 0x2a3c3fe4813835a)) (q (w 0x5bc6a98908951f 0x2a3c4028b1d09e2 0x22ec07081a90ffe 0xa8c0c8827304e2) (w 0x105467082b90c8a 0xa8c0d480e109f6 0x105467086450572 0xa8c1388a4882df))) (q (q (w 0x105467086450572 0x172c42648bb84ee 0x5bc2d88517109b 0x72c07088bb100a) (w 0xae432282a3038e 0x239a0b7c41519c2 0x5be13b816f1176 0x3844768dc911cd)) (q (w 0x71c0e5816f1006 0x338432282b90546 0x1cb20b7c277082a 0x154a20ac6390b92) (w 0x324a45dc3950b66 0x1cbc3948733013e 0x23ac070409f8c82 0x292613b80e18f66)))))) (q (q (q (q (q (w 0x1f042ed86530fb1 0x1f061d0837c8bb7 0x2a3e21b80cd0821 0x7cc5bcc1a314e5) (w 0x2cb63238b2c979f 0x5425ebc2770069 0xd6c1c843fd87fa 0x99c66f435b8726)) (q (w 0x23b427c814504e6 0x2f760a187b297b3 0x402506ca0d0fd5 0x25f436084d70cbe) (w 0x224444a827115fa 0x16ec5eb4be185c2 0x23825fac27717cf 0xd25ebcbd704ee))) (q (q (w 0x239c01a4bf791c2 0x2bf44bd843e97f3 0x23ac01a4bfb85aa 0x300e5fa8bd705aa) (w 0x9c41dc8b4b0b65 0x2d742324b4b84e6 0x22445288be10832 0xb545a582df05b2)) (q (w 0x225a5a5c3b91426 0xee444884e316ba 0x2f865e887b696bb 0x2f5c5fd8b4b1805) (w 0x1fb25a5c7af17ea 0x15ec2234bd78c96 0x23e42d986b902d6 0x54413b83b91b72)))) (q (q (q (w 0x1ae6109827104e6 0x13c40fa83850bdd 0x2cd46da8d8502d6 0xd40a886b911ce) (w 0x84c138827704e6 0x1ae65fa8b4b0f5e 0x1ae635c8a0b1491 0x23e62f588ed1659)) (q (w 0x23e435c816f0d0d 0x23e413b8bf891f3 0x2f9a47cc6b902de 0x23e613b88f91416) (w 0x1ae430987cd02a1 0x2fdc139827111f2 0x282c0b748f984ee 0xc4a0b7c6b911f2))) (q (q (w 0x374c61c4313829e 0xbac4838c868d73 0x2df4189858e91f3 0x292621a84c8920f) (w 0x2b72596c2550451 0x17b41854add85d2 0x268630989a08617 0x322a00ac3b50029)) (q (w 0x185462d4b358c22 0x2e960d48ba49697 0x28fa433c64f10cd 0x193c5154a3f8caa) (w 0x261e19389869457 0x270a1b5c48506d5 0x184c05b49c38c96 0x12e2f6804a816f))))) (q (q (q (q (w 0x2d720b2c5eb02c9 0xee40fd45eb896e 0x1c06309870083f7 0x2a0a385c6530e15) (w 0x6344544a838c22 0x2d7625a8cd09153 0x106257ac14f15e9 0x73452744198bd2)) (q (w 0x1176231845c949f 0x218a2c5c9070b15 0x194400b48638c9a 0x35e2f380d6802f) (w 0x2862378c6130de1 0x83c00e49078c2a 0xf2617383c8803b 0x292a124c13d0491))) (q (q (w 0x2ae44914a19858a 0x252629789489247 0x213a032c65300c9 0x6b4536426f84de) (w 0xa60958028909f 0x13e204fc653013d 0x194442a412b94e6 0x292e3258b1c90ab)) (q (w 0x278a437c65510dd 0x184411d49e38c22 0x14c630a85308477 0xf2242ec61310b9) (w 0x12d435743c985d2 0x28660a78a1894db 0x213a137c5f504dd 0x17d404f484f8c26)))) (q (q (q (w 0x2ae61768412813f 0x2c760ae851912a5 0x2682385c4350e15 0x4d45804be78b92) (w 0x4f42704bf584f2 0x300e15e8cd897f3 0x13e2607c4ef1505 0x14d42db4a7794ee)) (q (w 0x1de432887769823 0x2efc3a485fc9837 0x1ea42e4806d0332 0x7e416e82130c7a) (w 0x33d417585830b66 0x1edc28b87bb097a 0x184c3d6816f0c22 0x4bc19584dd085a))) (q (q (w 0x252a3a4c0e111c2 0x54c0b587a900da 0x1ed4176869d0bde 0x2bdc51189750dde) (w 0x10b43a484490f62 0x13c425e8cf506e2 0x5bc30887b70672 0x238430987ad01f6)) (q (w 0x17be070813d0f2a 0x236c4c685bf0525 0xdec36b86cf0cda 0x16fe19c806d0332) (w 0x240c65d816903e9 0x16fc3d4827319d6 0x137c1ca85a70b5a 0x1edc3d680fb0bde))))))))) (q (q (q (q (q (q (q (q (w 0x1844309812f09e2 0x5140b783710c86 0x4f43ca84bd19ea 0x5a6070803511c2) (w 0x84c616827107f9 0x10b44d98cec87fb 0xe5438a84df114a 0x262447e85bf1a36)) (q (w 0x1ea40cc853f11c2 0x38414380fb07fa 0x5bc3da803511c2 0x33821feca850a7e) (w 0x23841fe87ad1806 0x25ec4f243fd806a 0x34c45fd8c730b66 0x1edc12b857715fa))) (q (q (w 0xd4470816907fa 0x12f467a816f06e2 0x5a6070813d0f2a 0xff61388cc31b65) (w 0xb7c2d985631495 0x1e541fe87bd090a 0x3843dd84d5027a 0x16d428b886c87fb)) (q (w 0x10ec26a88e105be 0x1dfc3dd84b50f62 0x37e22dfc0e10286 0x17be32282711942) (w 0x158c0368bd10f59 0x330c31d87a9046e 0x17bc0fc82dd0426 0xff43db83390b7e)))) (q (q (q (w 0x33d40b781690c8a 0x1eb20b4c0e1097a 0x1ae4481423797c2 0x2a74249848f0c56) (w 0x16dc29a895487fb 0xff426d8271112e 0x134c01a88e105be 0x37e21fec0e102d2)) (q (w 0x238413883fd0b0a 0x3840b484d3006a 0x37e4167841482d3 0x10ec26982710c8a) (w 0x16ec01a84b50f62 0x50c3bf87bb02d2 0x15bc39643fd81c2 0x168c60685230a42))) (q (q (w 0x1ef432087290f76 0x7c46a48cf8882b 0x5ac13884e902a2 0x1cd44c687b913fa) (w 0x16ec13981f902de 0x58c0ef88fa82d7 0x1ea40b587b51ade 0x1b4c42384151ac2)) (q (w 0x10ec1fe87bd0c82 0xd467b84b50f62 0x1dfc0b485bb0f72 0x5bc1b887bb19ea) (w 0x3840a28143097a 0x5ae2c385b282d3 0x77e241847f0d75 0xff63bd864b0ef1))))) (q (q (q (q (w 0x2544e881d302a1 0x2561e382231552 0x5a40708bd904e6 0x11fe5c787a8882b) (w 0xff453b806d0392 0x5bc1398ce111e2 0x120e031841502d2 0x1b413886bf0f51)) (q (w 0x10542418c1b09f2 0x1056031816902de 0x120e102898305c1 0xdc460487a919c2) (w 0x1486031816902de 0x18c10884830ea1 0x148e0b4852104e6 0x121448683330ead))) (q (q (w 0x1e5419b87ad0f7a 0x2e8c01f826705c2 0x19141388151042e 0x1ea40b4852104e6) (w 0x25420a80350a46 0x384031852104e6 0x7540c7409582d2 0x192c3f1418f83a6)) (q (w 0x23c45fb43378fc2 0x1e34436441582d2 0xccc19c890d1022 0x145c470866506f6) (w 0x105432284b51c7a 0xb8413a8b39072a 0x3840b788f10432 0x2566708169012a)))) (q (q (q (w 0xccc19c855f1021 0x1ef41ec847112a2 0x1cd446d87310f62 0xa9c15180f9044e) (w 0x13e401a8645096a 0x2c0417081d11a66 0x254070816f0572 0x1eea0b7c16904e2)) (q (w 0x5bc6fc44159bb6 0x25144e0416f84e2 0x1cbc415877f0f76 0x12d419786190f62) (w 0x9d613a809501c2 0x36d40a8432f8f7a 0x11cc46d85d28a43 0x1fd444d873507b2))) (q (q (w 0x5442c087dd0f42 0x5a419782710a42 0x12d4322816f012a 0x2dd20b7c27301c2) (w 0xb3c24782e10bc6 0xcbc0a885239136 0x384322809502d2 0x9cc0b782710a7e)) (q (w 0x1e9432887a282df 0x14d60c88a36865f 0x286c31c8401197d 0x1ef432282d1092e) (w 0x5bc138827502d2 0x9cc15740e181c2 0x3860b7827101c2 0x5a63ef86510fc1)))))) (q (q (q (q (q (w 0x38401a80950b75 0x1e9c32687a2806b 0x58c4558410812b 0x1fec406806d19d2) (w 0x3861b8864d0ef6 0x1eea01ac2770069 0x5be3d988eb120a 0x542138c9690301)) (q (w 0x9c45cf42738dba 0x9d66af81f284e3 0x27942d98e3f0b5d 0x1eca13bcc050af2) (w 0x1fe2157c77f1bc6 0x6245d44401826a 0x37f43d441899732 0x15e60d388f68adf))) (q (q (w 0x1606002800700fd 0xd122c3c47910c5 0x35143dd45bf805a 0x1ee455285ef8f6a) (w 0x9de13b8a828d7f 0x1da21d2c6450749 0x1eec3bf87b90f16 0xf2a367c7b30f6a)) (q (w 0x2c0415146d7863a 0x16fa38ac6450572 0x16fe0948ba30ff2 0x22ea38cc71906f5) (w 0x113405d47498ac6 0x1d4640087b2889b 0xd123abc2f30819 0xed406c478b84f2)))) (q (q (q (w 0x26bc22784de81b3 0x98c33584128f1b 0xfe440d8b688cd7 0x10366b7840c8f43) (w 0xa3401e81bb0341 0x251450841a1851e 0x4a44c741bb8f6e 0x1e960c88a908f47)) (q (w 0x1ee40ddc1bb0f79 0x1e9c4328c268f4f 0xa040c1818d18d2 0xadc15c821102a2) (w 0x1e9e155828703b6 0x21ca3fac4b51105 0x1fee3d880990876 0x2e523d3c2bd0f4d))) (q (q (w 0x1e8a400cdad078a 0x9fc3a947a38f4e 0x1d043768af68ea7 0x1fee3fd877e8f4f) (w 0xeec63783c70791 0xf265328b5d1366 0x27e2408c2130f51 0x2b62432c5af0c56)) (q (w 0x1eba3d0c5270f42 0x1e9646b8d590f4a 0x1ebc1a185b91a91 0x31aa439c7b70c9a) (w 0xf643d88451188e 0x104a455c5e707a2 0x1ec404c875f143e 0x1ef456b80df0a2e))))) (q (q (q (q (w 0x26407449058bce 0xf824aac42d08a2 0x24141f983e51686 0x434087833312aa) (w 0x21cc455846d08d6 0xa0c3bf87a50c8a 0x1d344d187ad0556 0x236c4c686e10bce)) (q (w 0x2514339874f0cda 0x9ac34187350e82 0x1edc278849d10c6 0xd45c0879508e6) (w 0x225c3de87b90c9a 0x228444983e0821f 0x37a3d2c3f3167a 0x1f94373487388a2))) (q (q (w 0x174c44588d49157 0x1eb4445c2b10fca 0x21cc3d88c9507b2 0x1982439c7950bce) (w 0x3e449f46618466 0x19343df82ab054a 0x32a482c7ad0c2a 0x1ec41ec8905044e)) (q (w 0x19843d68aa70bda 0x1e9443987bb128a 0x2e043ca8473096e 0x1ef432680350f56) (w 0x1fd43d847a5912e 0x29f427485c107b2 0xaac2b189230692 0x1eec4a287bf1496)))) (q (q (q (w 0x1eb430a873108e6 0x1d3c39a88db0e9a 0x1e94341866d04d6 0x225c3de87b90c9a) (w 0x1fd60878b810f2a 0x145c23583730b49 0x2b5c1ec841303f2 0x133c3d8809905c2)) (q (w 0x24d4461828309a6 0x1e943d784730556 0x18543a086e10e46 0x1cd446d874d0f5a) (w 0x1a0c336826b0e9e 0xd444b87bd0c9a 0xdce2f38b810f2a 0x24d415284cf12bd))) (q (q (w 0x171c11385e70c2a 0xccc53e855f09d2 0x1cc4381846b01f2 0x236c3a687ad0c2a) (w 0x1e54341866d0e6a 0x158c31185c91702 0x1d3c3fa83730c4a 0x1ee4326810f04d6)) (q (w 0x169623988970f7a 0x12d42288da90849 0xf441ec85bd0f62 0x179c1b986230b4a) (w 0x1a0c3a786ab0fea 0x1eac239810f04d6 0x1ef43dc864d006a 0x11cc3df410f912e))))))) (q (q (q (q (q (q (w 0x1ef408787a10f76 0x29544614373912e 0x17e43d885170bda 0x9ac38f873d0876) (w 0x84c66182790efe 0x24da2d2c7bb05c2 0x16d42d985170ac6 0x1d0e1ec87428f4b)) (q (w 0x230c30a8abb10c9 0x1dfc3a187b10bda 0xaac2d284db0286 0x251433087ad06e6) (w 0x43c3d087bb11c2 0x225c3de80350f56 0x26ba087cb810f2a 0x136c1b9ca4b0ac6))) (q (q (w 0x1eec08787bd08e6 0x289417045a5912e 0x331441f47f58f76 0x7e410983730f52) (w 0x1ed423985a50fea 0x225c47087bd021e 0x43c35f87ab0f76 0xdce44b894511c2)) (q (w 0xdca24fc143093d 0xccc4e64373806a 0x28b43d883d908d6 0x18943db85c90ac6) (w 0x2d2437689a30c46 0x1ee4326826b0e9e 0x264530893e8b4b 0x2a9a311c7ab0f62)))) (q (q (q (w 0x57431184b50bd2 0x1aac30a85310f52 0x13bc2d282ab0506 0x11cc1b980350f56) (w 0x2d24376874d0f5a 0x1a0c336826b0e9e 0x225c3de87b90c9a 0x2e043ca810f0f6a)) (q (w 0x24fc18c83548c47 0x17240c88a2d0f62 0x127447e88630a8e 0x169415586230f6e) (w 0x2634398874d0f5a 0x1cd4376874f0cda 0x19345a4826b0d06 0x225c3de84730f72))) (q (q (w 0x1ed42778b810f2a 0x230a18cc373021e 0x64c53645a58bd2 0x1eb2311c4510bd2) (w 0x1ec41ec888b15e2 0x1ef4239807d0c46 0x43c5c08795112e 0xc6401a87ab06e6)) (q (w 0xc6628c86cc821f 0xad4311c89505c5 0x230215ac497096e 0x18964c782cb1162) (w 0x29cc2dd87fb0f75 0x31bc5ae8625006a 0xad43d78493091e 0x227215ac7b51162))))) (q (q (q (q (w 0x125c15a82e31162 0x189643f82e2856b 0x2b1c6da86430a45 0x53c24984b516ba) (w 0xc643dd4523912e 0x1ebc3da87b90b76 0xe843dc43199812 0xe542728a0b0ed2)) (q (w 0x1afc54a83188d7f 0xf6c14185230f62 0x1ea413f8625059e 0x124c24b82e30c46) (w 0x16b429c42b5856a 0xdf43d74319864e 0x18ec3228d8687b7 0x328a291c1cd03a2))) (q (q (w 0x188e2918493091e 0x124c5058a5b0f5d 0x1c243da46258a46 0xc8418c85170c4a) (w 0x52c2398623112e 0x1ec218cc7b70a46 0x225c190831915f6 0x25c218cc523091e)) (q (w 0x1f543cd87c507b2 0x14b4277855a8c47 0x71c18c8611112e 0x2b4218cc52303a2) (w 0x1ba439985c109d2 0x23ba2e0c3d90ba6 0x1e5c06682331256 0x1b40b146258efa)))) (q (q (q (w 0x23bc3e587cf0ed6 0x1bac37486d30e66 0x188c2e083d90ba6 0x183c2e486251736) (w 0x18da0b1c2870f52 0xb7c0b186430c02 0x125c239814b0506 0x7340e883190a46)) (q (w 0x81410b82d5006a 0xc6646e841282c7 0x183a2e0c3d90ba6 0x32a311c6370c86) (w 0x1eb2312c3d90466 0x1ec40b18035149e 0xc7416f84e482c7 0x58c25a89bf112e))) (q (q (w 0x18da0b1c523091e 0x226a291c6430bc6 0xa8a35fc6450286 0x24fa366c2a713f6) (w 0xa0c3c2470988e6 0x9e413f8151059e 0x8a23bec4d30c8a 0x53c16782e102c6)) (q (w 0x22ac3d64785806a 0x54414082290172 0x1fd601a87ab08e6 0x2d443d689610db5) (w 0x1eec21d83d91156 0x1fd4165827b0496 0x11cc322877f0f56 0x1e1401a80990f62)))))) (q (q (q (q (q (w 0x124c2478497096a 0x133e3be84cf09a6 0x134e2bb82571579 0x26414782ab093d) (w 0x1bbc37489470cda 0x1f342698af709e2 0xf642678645096e 0x1eb411984b50f62)) (q (w 0x16ea24fc0350f56 0x251c39a80990506 0x2bdc27886e911b6 0x12d43d883d9096e) (w 0xd43d587ad0466 0x9e435f88c089a7 0x11c236dc4cf0d7f 0x1ac437482930a6a))) (q (q (w 0x191436d8099128e 0x12d43d883d9006a 0x25240a845358466 0x2b8404c85c90bb2) (w 0xaac19982830c72 0x1cd414784710b76 0x1cdc398866d0dda 0x14d42748aeb0e72)) (q (w 0x133c322849f09a6 0x8cc25a87b107b2 0x127e01a87ab0f5a 0xf6404c8a090825) (w 0x1eb411984b50f62 0xd426786bf0f56 0x1eb43f2849f1ade 0x127e25b84b50f62)))) (q (q (q (w 0x1edc57b8a9306a9 0x134e10f8a2e86ab 0x223446a897311dd 0xd43d545358e62) (w 0x4f459686388bb3 0x127c267864505a2 0x29ca35fc5d904b2 0x1afe24f86bf1436)) (q (w 0x127c35f8a1b1139 0x1afe65b8b10893f 0x1ea21f3c0ab07cd 0x2b8c3d346db998e) (w 0x1df66b789288e73 0x1e163d880991ac5 0x127c2678ae914e1 0x9c46b984ee8feb))) (q (q (w 0xaf442e42718c8a 0x127c267885d806a 0x2cdc2dd868290e7 0x2c043d481451812) (w 0x9c44398191057a 0x1fd424f84b702a2 0x21ce12a863884e3 0x191426782710582)) (q (w 0x16ec39c4271893e 0xba436e8d7501f2 0x1ec42c58b4f05ca 0x9c401a8a69057a) (w 0x127c32284cf096e 0xa12138c4b50fea 0x84c2c0825518aa 0x19143b283a5134a))))) (q (q (q (q (w 0x2fa21d2c035096e 0x1b7410f8b0109aa 0x1b7632284cf04e6 0xd41d2863f11e9) (w 0x1b7444e86450eca 0x9c44c4849f10ba 0x191426786390fea 0x18fe57b87b0874b)) (q (w 0x34c424f82bd0749 0x9c624f84cf04e2 0x156267849f00aa 0x2b9c69a8a150b15) (w 0x191426782c50c76 0x15602a849f04e2 0x1392138c9b31591 0x1eea162cc99195e))) (q (q (w 0x50c66043a59cbe 0x133e56e89b2893f 0x323a009c01309ed 0x2ca36ec64504aa) (w 0x23742e940b381ba 0x151206ec3d916a2 0x27da1a7c34f06ae 0x1f6a1abcacb06ca)) (q (w 0x1d5239cc7dd09d6 0x2a5c54147f5886a 0x98242ec6110aee 0x1d52204c86d0812) (w 0x2c8a098c39f0262 0x25142f7488b8a2e 0xf6464885c6912b 0x11c2c985589157)))) (q (q (q (w 0x1566370840e808f 0x5822c9c019129d 0x29120b0c00300f2 0x63467948dd80aa) (w 0xc1428948f58a1e 0x21a6434855a920b 0x248e2718d9309c1 0x184c15e8e370e01)) (q (w 0x228e1ec88a28e03 0x1d7e3de875f0f71 0xd8452b85ad15a9 0x7c537492b860a) (w 0x24de52b8bc7164a 0x11aa0dec1bd144d 0x38c20948899112 0x1ba433d88a5022a))) (q (q (w 0xf64257846d0dde 0x84c277827481c7 0x4560d6861510ae 0x24b213ac5e711ed) (w 0xf2a33dc1c91be6 0x13c41928b71070a 0x23dc5c78275061a 0x1b5a13ac14b0346)) (q (w 0x190c278850d070a 0x9d448d81350d9a 0xae45c788f7011e 0xd940a581a3122a) (w 0xd42d885b50eb6 0x16040248c1684eb 0x7c45c7801b00fe 0xd40a781a30572)))))))) (q (q (q (q (q (q (w 0xc360c6887e8037 0x1eea00dc01b04ea 0x24244a287b30e16 0xf644a285408daf) (w 0x1ec22a0c6190f6e 0x3bc07a86df0dae 0x9d401a81a3125a 0xa0c3a981350252)) (q (w 0x9d400d830d0c32 0x6e30c82af0c32 0x295c18281ef123d 0x6e094801a861b) (w 0x31ec2938b7911ed 0x186413a80350036 0x274448a8a1c8037 0x239c42687ba8daf))) (q (q (w 0x186413a851714e6 0x246c293892c8dd3 0x4fc01a86e90346 0x186413a86d70036) (w 0x4ee09d83c88037 0x6b44348d5f1a41 0x184c46242758c2a 0x1ba621a88668793)) (q (w 0x1bbe15d8bf50541 0x1c2e27089e11375 0x31da426c27b1601 0x1a40f348578576) (w 0x19a4271406982b6 0x59c1078a788cd3 0x84c00d48c58a56 0x251e30a8aec8037)))) (q (q (q (w 0x248a1cec39d1611 0x278a4a4c4b70286 0x61417845338a66 0xd4189494f8296) (w 0x11cc38849558346 0xe4c029891e92bf 0x2df40a588f680a7 0x149c65649618b1e)) (q (w 0x7d4609839092d3 0x14ce2998db292e3 0x21e07580870999 0x14324b8c9710b69) (w 0x179c4fb8527070a 0x25ce1808bb2870b 0x15721d7c3af1665 0x50c42c455d809a))) (q (q (w 0x25d62f9864890b3 0x171a4bdc5a91259 0x195c34f822f07ae 0x15d4390871b0e3a) (w 0x3c0e1817d0b32 0x79c34d83170076 0x211c341869d17aa 0xd4c39a87310c82)) (q (w 0x177a0e1c4eb0a96 0xee44ce899907fe 0xd4e3328c0a845f 0x31aa1ebc49709c1) (w 0x2b1c1e643e587ca 0x15d61b185e9096a 0x11922ccc66712ad 0x18442bb8ab713b6))))) (q (q (q (q (w 0x195e01a80988bbf 0xa32332c5631315 0x11b238dcbc91b12 0x18da203c4c1080e) (w 0x1bac15587170cca 0x66419c84b1103a 0x1bc17a837c8963 0x10bc260846b066a)) (q (w 0x22fa037c4330986 0x101a19ac47508ee 0x1d5c0378413013a 0xb543c7406f85e6) (w 0xdf632986550f22 0x3232203c15d1169 0x72209c2811746 0x2d3c4628a3b0aaa))) (q (q (w 0x762788a19050a 0x12ea019c0331a59 0x31440a8447580aa 0x1eca23bc2130416) (w 0x16d225dc7bb1062 0xe1e0c68183070e 0x51c6938d2b0065 0x1b7408c853700c2)) (q (w 0x184c1c381511262 0xce15e889d05c2 0xe1e0fa850b0725 0x4641c38077028d) (w 0x24c412a89a11cb6 0xcc32485f3003a 0x6ac44e8a8d05c2 0x184c6ac81ad1ab6)))) (q (q (q (w 0xaf423b803507c6 0x2a7412a89a08067 0x235c0c685f302a2 0x6b46ad80331b72) (w 0xd41f186131ab2 0x2682019c2bd08ee 0x23ac3d34387953a 0x95407c83870f62)) (q (w 0x356c44e801d1262 0xf8c3098d59035a 0xcc15e8477006a 0x17cc23a8648803b) (w 0xd41f18033003a 0x68c189401d8c26 0x2ec200ec035003a 0x2ef43d940339c86))) (q (q (w 0x1f343d88b830efe 0x29a42398b010252 0x72c69982830c26 0xaf401a8313029e) (w 0xbb418c846c870f 0x3e4693802f162a 0x1b8455c431988e6 0x17140178737162a)) (q (w 0xf2460a8227000a 0x51404c83d90632 0x18241418387027a 0x2c042e48a691a66) (w 0x1ec418988770396 0x53c15e8613006a 0x293c170402f8296 0x29ca18cc2bd006a)))))) (q (q (q (q (q (w 0x179c2874387805e 0xb84729822887c7 0x2c743da446d806a 0x1eac3dc87bb0b76) (w 0x743d887a90efe 0x25d223ac035070e 0x15401a83870c26 0x268407c870888ef)) (q (w 0x2bd412a893111da 0x184c01a87b10452 0xe1c23b801d057a 0x1e3c06687ce8983) (w 0x171623b87b28a17 0x254c28b87810ed1 0x1ea40ae85c50ca6 0x199600e87b108ea))) (q (q (w 0x1e040c68af502a1 0x1de433287728dbb 0xe1c017801d0dba 0x79223ac7af08ea) (w 0x227c33a86f9010e 0x23ac13086a70d52 0x214266408782ba 0x1aa433a86f901d6)) (q (w 0x57404388eb04c2 0x1ea409484750f6a 0x11dc1c38cb10982 0x2162e28657003a) (w 0x57417986e30821 0x32c43d480850f6a 0x743d88477070e 0x11cc5f340858cae)))) (q (q (q (w 0x1764042877e810f 0x3ae32984cc810b 0x12a2139c95f04e5 0x1a343d98743010e) (w 0xbc3d8877f11d6 0xe1c65881290bb2 0xdf456084d2810f 0x184c13987648823)) (q (w 0xa9407c8b7684e7 0x34c459a8473049e 0xdf4208815104e6 0x32c404380cd0f12) (w 0x7415e86130f62 0x17640428387005e 0x8bc4da40878252 0xaf42ef8d31166a))) (q (q (w 0x2140438055070e 0x8be02a8962810f 0x1d94704801d15e9 0xaf43098035010e) (w 0x2802043c02f003a 0x2643bf87bb0b76 0x21c01a83870f62 0x1e240668d16810f)) (q (w 0x1ec4476893e84e7 0x24c400e80f915ea 0x9544d084730c26 0x21c1c380350452) (w 0xc044ee437d857a 0x5c444b85110a3e 0x153423680851a4e 0x3094498804f1b56))))) (q (q (q (q (w 0x268424b86131b86 0x61c02a82c504aa 0xd41148af505c2 0xe1c00e82bd010e) (w 0xbe017889d06fa 0xb5472886551795 0x2b12042c7a90bb6 0x21e02a89ab0cbe)) (q (w 0x184c15e8a7515d9 0x3602162c0350453 0x76c04287d90c9e 0x1eda042c7b70332) (w 0xaf46ac430193a6 0x64401a83010c26 0x13e41b98ac48603 0xdce1808451089e))) (q (q (w 0x1194612832b10c9 0xdf626b83f904f2 0x24541be88a902a1 0x35621bec4d709f2) (w 0x183401a81db14aa 0x644180837306fa 0x1a8433942d985b2 0x1ad404a802504c2)) (q (w 0x1f3c3c787770a16 0xd3424a8cc3006a 0x1ec421687b70336 0xc041b9837d08c6) (w 0xfe41758ccd0322 0xc041b9837d08be 0xc0416c84a50322 0x19742db812a804b)))) (q (q (w 0x183401282e10572 0xc041b9837d09ae 0x6441be827b0322 0x202a012c3730602) (w 0x1f443f68e591082 0x2394480880c85b3 0x295416c864b0fa6 0xf1c2d6859507fa)) (w 0x309409583950772 0x31640fc84e304f6 0x76c01a814f13a2 0x5b3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(9,7261360160768925175141195976376392),(10,1121523315909451977),(11,544997684231667760),(13,8892384608998661677181),(14,139102583742639),(18,4746640987073327563224713160679467),(19,84626320150167019860426769),(20,5679292591859628260814357327429649),(21,65289410570967669760229511),(22,123160269013145),(23,16980295867),(25,1080977166776893472),(26,183),(31,102815948341393),(35,623997346519053198421952430221),(37,8523368657784717566090),(38,14027415695),(40,9224286370945775779996),(41,8634076139426088837262),(42,16980386015),(43,6383294111765882896523),(45,37783101309046414865981457),(48,130302598029450),(50,61149599567608196705159238151102537776),(52,11142081144341416517639),(55,57496048228757140035923954203441356833),(56,2877773149089082458118),(57,113809252556943),(58,8523395675534191108231),(62,136905372737697),(66,8634085135075839959083),(67,1139543211977138336),(69,235851083235354),(70,189339732056234169475318535110320850790817884775088272),(72,435805674616520401644369838214),(73,6493907013966452818001),(74,1135039057962737692),(75,435806883542358030672054009992),(76,117659959230487),(79,5111761502069724527681245322559536),(80,8117414157133615882380),(84,609133602681357536392912461976),(89,529901812135089093925043077267),(90,1085470326614458528),(91,9261387053816064991401),(92,995412079573180603),(93,65289927079803932852248712),(95,76472675473257231524511897),(100,100949475365906288218857486),(101,70376529477682),(107,623997044324487282064853745838),(108,68010268680584050488115357),(110,3394597274162481569814),(111,1040450275608510671),(112,41875347351315552784085240732512018454),(113,227807263947900992657100587033),(115,1108007568553402503),(117,12987052816778656350240),(128,5030617005654268494683872586629272),(135,15101305032),(138,9298217485518434066574),(139,15704121419),(149,138554572636289),(150,85772108308513),(151,139105067213032),(152,4722803380417313579025),(157,1013431976378736785),(160,1013431975439179921),(164,222104838832168),(171,1139539913844965591),(175,75264487721597473333584079),(176,8486434621845811880075),(177,9335174021313803460781),(178,9187591041181961060522),(180,1117024661466521658),(181,1085481873164337325),(183,12987624843750588809241),(185,129205167022126),(186,623997044508981732303743582352),(191,747788327911460538984306098190),(192,1058448728514699406),(196,9076838540035581362345),(199,596749970051835241733584781457),(201,1085491219751624864),(206,13355924648406880313355),(208,6368939076971017257972522568499240),(215,9224430507025914781835),(217,76473450457220447221768399),(221,1135043461243609148),(222,609136020754362200886062227662),(225,2596455471344333240213639438614566),(226,63140926257732844179407098236942032968),(239,222657346338845),(246,8670983143871089336523),(253,74962293205220159091564751),(255,9076798001593969221655),(259,1058442131310518414),(269,132503232192657),(272,9298244509318174744777),(276,76473745650166568637087914),(278,999913480378474635),(279,626468390562259068385643585740),(280,132506252378321),(283,70729023122680671581364238),(285,9335137998014946705584),(288,9335065932723656450247),(289,623996740063656312877886963864),(292,9335169517714578768029),(299,1139543212648267957),(306,70376529518642),(307,139099832058001),(308,747786513489713465411993206831),(309,3383424),(310,102816082534545),(311,1135039062928728152),(312,8523409194030191968457),(313,846818694612989590738297348151),(314,9298240006267967332527),(315,76473782548158868056817844),(324,4612194984015327518779),(343,1135043460572839968),(345,1747465378990456861),(346,626470203914095002178764800033),(354,9335174029561348710570),(355,9335165020162131189917),(356,12684951709),(362,16980582641),(364,41875245954135812868436669989001027631),(369,85772108693537),(375,26297235985448174767718406),(376,8633913992795529773222),(381,72846414644858892733243558),(382,827042477460455760500823244872),(384,139103924772907),(389,1040455773166362759),(390,4746655843865140855873666691719306),(391,16107184253),(392,16913399937),(393,1139513522277163178),(396,139100771688608),(397,8855504605810728960144),(402,1135044011805515977),(406,4564091869069705184797558127599756),(407,1117024659453255708),(408,1135035759427666013),(410,213311766110280),(411,1135043458022514746),(413,75264709082526907604025494),(415,9297807593624872656977),(416,32039633624114613744893962),(417,1053955571093045330),(418,123155504037921),(420,121509860958346),(423,1630361895557537869),(424,1630361895557636173),(425,576519581544865862),(426,8634004024649996189722),(427,1121528813870227632),(429,999912930488664206),(432,1044962122311327951),(436,940945656935814670477473579088),(437,4612167947022185611293),(439,138553499295945),(441,579423948469766581423285067819),(444,1504246261309063238),(445,1504246261309063182),(447,62262926728964229587714062),(448,4722830383870988599310),(449,1085497818096238760),(450,75264524642109966758838415),(460,1139547607473242282),(461,12987052816778052313120),(462,4612194978516896579613),(466,136349643120727),(467,72543851211626049359200400),(471,8670983146619331518662),(473,170436785004582),(475,76171219020329538498928782),(479,76473708761182573151494313),(484,139100771729562),(487,5010349451028598507975138146910350),(489,3210107309380807507974),(491,9335065933273478987933),(493,1504315530608689166),(495,9187564045424129376432),(497,1121523866068074662),(498,609133602681357537492423868562),(499,14363025559),(501,36271907141053175118094383),(504,190221350682650),(509,9150688561780017922200),(510,1135043455203942416),(512,96218878550169),(515,11437445228900825554966),(516,767561514447743926603526627366),(518,12618608887587232473170),(519,1540279456911474710),(521,16711393425),(522,1666468209958248498),(524,74660061745808503788404943),(525,132505983885488),(543,76473708761182573218447534),(547,614091105900292574227858055366),(549,136903762043084),(550,64987289796530653948436616),(554,136903627759817),(558,1139539913442271385),(565,190221686292554),(566,74962256100034787612491920),(567,190221686226970),(568,190221015138330),(575,1085462629361762350),(577,96218878574734),(579,1824026575072108616),(584,136904231223329),(590,131957099831405),(591,1085491220154228889),(592,138553499295900),(593,12987016787981636993041),(595,1121520017173250205),(597,12618009843415447429145),(598,14020088509751603503133),(599,414379550068752410),(600,5132068673491938321494858025787418),(601,12322888959833724805134),(605,1117015858796429344),(610,12987084341976316444752),(611,16443080872),(612,12987084341976316444704),(613,12987084341976316379168),(614,12987084341976047943712),(615,8892389116998886039767),(616,12987052816778924785689),(617,132506654998697),(636,138555110064257),(637,9298240005718076661856),(638,109412398870107954765848623),(644,15235342503),(645,8855256894083166822423),(655,1013431976446206097),(656,1139547060938637480),(657,76473708788204719798976692),(664,8670987631525918793884),(665,1139543212648005808),(666,1032518466546460651166682767386),(667,123160135016604),(672,126039667333798341338955863),(677,576519582752784426),(681,131955220553809),(682,1139537714217672891),(684,1932092624492707862),(686,8707921672962181513359),(695,842268247806033966),(696,3911169165215450349574),(697,61147003124512628533347499552801423432),(698,616566683415326501548720767120),(700,71032878224385271357874344),(704,113259563843727),(707,563013732679901281),(709,8855504637148823773366),(713,999913480378310791),(716,231451157520406),(719,111230473644551595707138096),(722,137455665422551),(733,16644964481),(735,1008928923688607777),(736,3394592761217005363222),(744,1666400588180938805),(745,1558296054108479517),(746,116009685147786),(748,54),(754,138554908500148),(757,1139543211977072800),(759,13873068562589598777457),(760,1139543212446843053),(765,1008909682369298465),(783,1414216048928317490),(785,76473745668182069678375100),(786,576524529816789047),(787,24181431311148993462222862),(790,2744631),(799,1558374128293625882),(800,3473536),(812,619041052521112706395909251211),(813,126447528566823),(814,130307833176253),(816,563016477834666013),(817,224853617901608),(819,3449143),(820,8892344075503913009312),(821,26297162157928486757777430),(822,3547451),(823,8486322008206566809616),(824,103916399657128),(826,3514649),(827,9298244509318174343337),(828,13356577748428912345167),(829,616566985941785177053134708909),(830,3318049),(831,9150404814659441139869),(832,576514084792041504),(833,3539072),(834,3187043),(835,139104731513019),(836,1914089222441812010),(837,3187015),(838,1409144),(840,17531121683048928624328710),(841,136353804386393),(844,76473450479738993235148974),(845,576487143736950822),(846,3547439),(847,218258695880776),(850,9150620988537844391975),(853,3547447),(854,3023163),(855,609136020754384719434290413768),(858,8855473083357954695207),(859,13208332681418425950255),(860,8892344070006086434985),(861,222656742391880),(862,132502963167313),(863,5132063720527578325892227462135952),(864,626471412655433664724085383328),(865,8892344071655622312096),(866,224306009833544),(867,68725987016736),(868,138554573062273),(869,1085496716772614289),(870,9224218816400468443279),(871,9150666050929377345680),(872,1121528813870252205),(873,3481935),(874,3514703),(875,1085495615851724960),(876,38689205287875583437643798),(877,128104447197230),(879,1040450275608486038),(880,3514711),(882,4722929492201660964893),(883,3394592755169422950422),(884,106390084357094681826557981),(886,3514715),(887,842270997390508185),(888,626472622282310626644030046360),(891,13577312604388730871887),(892,3514721),(893,4722848424660461813839),(894,3948017610773687296014),(896,1139526716752281756),(897,70374918864922),(898,3449191),(899,8523409194030594711709),(901,9187491980684071010449),(902,544988887400448032),(903,198465338834984),(904,576514084792107040),(905,2973999),(906,8228090128972771598496),(907,3481963),(908,1634850650502807566),(909,777520042916281023267550453810),(911,8389599320),(914,70372435574806),(915,576508584750628889),(916,3481969),(917,1139548160517701813),(918,70376865300568),(919,3440768),(920,3416435),(921,3449203),(922,3408000),(924,1053968769124950074),(925,623996742093032377856596467912),(928,3506304),(930,576493191587774490),(932,927838287577227345),(933,623996742093032377856596476104),(934,114860719424489438734409757),(936,1135030259990265888),(937,102816149667993),(938,576514084523606048),(940,508960090381549647),(941,9298244509318241452204),(942,576529479565672540),(943,1135039054674198608),(944,576519583088295974),(945,70376529608786),(946,75566497648920365718945964),(947,7140032177226189380179675566579744),(951,1080987069696835665),(952,544755279439118145865691332752),(954,8892330559207405863110),(958,1540357530223042582),(960,132506722099345),(962,1932161900101173336),(963,1396172513293557807),(965,123157450194977),(966,5030634340139659691400424112971984),(972,1139543212648358057),(974,132505983983792),(976,9298280541963484373192),(977,102816082436129),(978,596749969572003696644126048348),(991,68727597662268),(992,12322933991431280402446),(993,9298275989428407902297),(995,8633913996085943459883),(998,139105000104109),(1003,1558374127755821082),(1010,10469466139),(1016,968358042658816138),(1017,916151798998420677817390448690),(1018,4722911471756710117408),(1019,9298167937122211668057),(1020,96218878574749),(1021,64684246648843011349078095),(1024,9187491980680044454033),(1032,16174686254),(1033,1062978719843836079),(1037,14832836817),(1039,132502762291357),(1040,2941231),(1041,72544183262023825264705568),(1042,9150621011629736509529),(1043,9150666047626010296409),(1044,783720353071489158),(1045,3449209),(1046,4612194984014454849553),(1047,9335151500566149431469),(1049,7708172342585058639872488351555610),(1050,3088695),(1051,576493741612130330),(1052,4722848401019082522671),(1053,563012083009585200),(1054,576514083986341917),(1055,4722830383871055749134),(1057,8855473062466563088465),(1058,131951059804241),(1059,3481959),(1060,576514083785015322),(1061,1612417324894978118),(1062,136901815525536),(1063,76473413374560222181712043),(1064,9076770979996071747719),(1065,1040449725315334286),(1066,66528037625944),(1067,132503701790865),(1068,1013431975909359769),(1069,96768432914478),(1070,9335137998015014084814),(1071,11142297321521979711530),(1072,4746653355894328173782950527434919),(1073,563013732679901276),(1075,12987070831177165439005),(1076,76171551088751611135631530),(1077,11142671185715952746510),(1078,70376865202264),(1079,508960090113040416),(1080,132506722082992),(1081,1139548159443697845),(1082,9224435015571264102539),(1084,1139543212648366288),(1085,9335178533710799323338),(1086,103914385932346),(1087,11544101017),(1088,1711436585662947388),(1089,137454457438423),(1090,12684861564),(1091,8892344075504450085024),(1092,194069976989770),(1093,1612416773058781282),(1094,3416379),(1095,3099395317540793450536),(1096,1139534415280070816),(1097,1040449725382910154),(1098,13873086586890558111857),(1099,139103322218696),(1100,1135039063399211168),(1101,1139548159443574944),(1102,1409177),(1103,3481903),(1104,123709286916303),(1105,396364599924285462),(1106,3449175),(1107,544988887400505424),(1109,1666460520423284786),(1110,810744151469572235),(1111,8855473062466562695215),(1112,139099966382240),(1113,136345952133207),(1115,3416445),(1116,98967926202540),(1117,1062962773569052753),(1118,62266173752290751940788358),(1120,12081004697),(1121,137455464095959),(1122,8892371099300633370793),(1123,117654254460953),(1124,139100771664026),(1125,842269349062525062),(1126,1058448728581857446),(1127,9335137998013403193519),(1128,2213875031463086571546),(1129,4722848400468722704410),(1130,1414163272303042586),(1131,137455464095951),(1132,1139543211977187537),(1133,3416411),(1134,139103321661585),(1135,842272098110193806),(1136,16913465473),(1137,1108003719725891719),(1138,9298172437973059895374),(1139,138555109933185),(1140,1126029110868287563),(1141,16644833409),(1142,136355549806721),(1143,1666395639640449079),(1144,139104395567264),(1145,67103057766500568564629638),(1146,9150693078025170075814),(1147,8486322025807343861928),(1148,72846082666534654858330288),(1149,13208413754460270542886),(1150,15704318051),(1151,70729023428980979902038154),(1153,9150670557827942449320),(1154,9076843046386672459942),(1155,132506923262127),(1156,138553498763357),(1157,8892371093803075444872),(1158,1126029113016426669),(1159,623994324019996187068489908396),(1160,1080987070167130256),(1161,62266173752288552179286150),(1162,132503701921952),(1163,12987070839973862440977),(1164,11879653422),(1165,136351657074840),(1166,569514684466392652439331405958),(1167,8634076139426088599690),(1168,9298244509314483323049),(1169,8302034753246746378393),(1170,932341341542989970),(1171,75264524664632913906360496),(1172,188022327394326),(1173,596756922740564275981603750065),(1174,8597218666330316988586),(1175,1504261104783187982),(1176,137451504312474),(1177,135802236870810),(1178,1121525515335483579),(1179,609136323133386549133479100584),(1180,1058448728716075162),(1181,1918659564040838266886),(1182,32340684347767820887670790),(1183,70374918905882),(1184,1126029113016270957),(1185,1693419988130209817),(1186,16913465461),(1187,8670816494189987397802),(1188,123709823770777),(1189,11142315338119445266446),(1190,132503030800430),(1191,8634125667475641458857),(1192,1666400589724663858),(1194,139100771705005),(1195,170428262178838),(1196,93469629595694),(1197,9335178530961013178536),(1198,132505379938511),(1200,594282856345906865302947627183),(1202,1126029114626760843),(1203,1126029114626883693),(1204,76171514199766513923522731),(1205,111225640025575111036100625),(1206,96768433111086),(1207,1139543212648317098),(1208,596754201993319784273983955086),(1209,8892371097101610336457),(1210,9224489056021100806326),(1211,9335178530960275210428),(1212,16712130787),(1213,72846525437937515333279914),(1214,136355885293748),(1215,67103316034431699526033555),(1216,1139548157295632477),(1217,103915594293390),(1218,96218677321870),(1219,1112517766459023561),(1221,13355929156954645553199),(1222,3416427),(1223,103365838373009),(1224,117657945514073),(1225,1932103070188691482),(1226,1139548159443697773),(1227,5132068672590003815812279536656544),(1229,9335178537559492665549),(1230,1085491220020134095),(1231,1058448727910498350),(1232,139104597278907),(1233,14020088508102268911676),(1235,5050929131561555841342280952332494),(1236,9076811512392650924182),(1237,9335137992517187469472),(1238,74357129256082150528745622),(1239,9150670557827942711496),(1240,128656552321179),(1241,123709622509772),(1242,76473450479738445626982561),(1243,75264524642109967228846280),(1244,1085497267669557424),(1245,136904298930380),(1246,609133602865829483479890985095),(1249,1693422187488927769),(1250,14832787611),(1251,75264709168105197135397064),(1252,1914056233065988110),(1253,1085491219147604166),(1255,75564800543959234557132935),(1256,12148146336),(1258,1013431976446238880),(1259,190221686333466),(1260,1013431976714641568),(1263,70376529608791),(1264,1013431976714674321),(1266,9224435015574619824334),(1267,132503030833198),(1268,576519582350196815),(1269,68725986967626),(1270,16577749207),(1271,1139543212648169641),(1272,1135037413930541228),(1273,74357498236005668575912142),(1274,13356005721448725102666),(1279,1040449725517127830),(1281,999913480378343563),(1282,38689205310397982976507930),(1283,9335178530411660304589),(1285,15101321294),(1286,1135039061318180942),(1287,1932092074401251350),(1288,563013732679901244),(1289,139103322103961),(1291,1004405533187612826),(1292,1139547057717428397),(1296,999913480378728583),(1300,1085491220153868441),(1301,1585335794821431328),(1302,75264635363109005894017224),(1303,1085494517749383337),(1304,1067476821644869837),(1305,139100771729578),(1306,13208413754460270772294),(1308,137451504263341),(1310,116010692018355),(1311,12987016787981905428497),(1312,9076838540037728886919),(1313,1121530463808970968),(1315,71032878404550149388493005),(1316,106390195037559124419862560),(1317,68727597793372),(1318,9224435015574619799756),(1320,1013431976244936864),(1321,1126002723126485146),(1322,9261310487121888723118),(1323,1040455773166624934),(1324,1558298802350678045),(1325,8634076139976448901318),(1326,9187586566722344992934),(1327,1040445325121503367),(1329,96768634388637),(1331,132503232192680),(1332,139104060407995),(1333,11812470845),(1334,609136020865065183876547723464),(1336,16711581868),(1337,2039980),(1338,76473782584190414391574709),(1341,9335178535359059812509),(1342,76171551088751611135893706),(1343,8892344075504718184601),(1344,792729753094414482),(1347,1139540460647653546),(1348,111230473644551600941629537),(1349,12684984488),(1351,12618009843414642122777),(1352,576520133112619050),(1356,139103053611165),(1357,203424885522482),(1359,14020088512500718198876),(1360,623997346555942186269285941423),(1361,9076798002144061587654),(1363,135255702618299),(1364,132503768924305),(1365,132506990485703),(1366,132506990485680),(1367,132506722107537),(1368,1108012517094400166),(1369,103916064104594),(1370,9224214310052061986962),(1375,619040748739955635969806680235),(1377,129205167038618),(1378,1085491220020125856),(1379,1108007568553943241),(1382,9335137998013806002377),(1383,137455665471710),(1384,74357498236005666428141736),(1385,9335178535360469369037),(1387,9298280544712330551512),(1388,9298280541963484373208),(1389,12322906970383876218897),(1391,12081045676),(1394,1139548159443443821),(1395,1139539913106481325),(1397,1666385744035799095),(1398,9224218816401273946282),(1399,9150666051479267893455),(1400,136905372426400),(1401,1139547610694869214),(1403,1558374127755780122),(1404,9335137998015416770772),(1406,139104731619550),(1407,132502963200081),(1408,103366174007456),(1409,8117409665079062012051),(1410,8892344074404871397580),(1411,75566534713553545852207242),(1412,563003285104230429),(1413,76473745677191467822153941),(1414,8670969627573507727499),(1415,1126003273486229651),(1417,1139544862318485724),(1419,563016480049291293),(1420,139100905898152),(1421,16980091048),(1423,13208413748962376736809),(1424,1139548161054572701),(1427,121510599155912),(1428,11879522449),(1429,1139513520800604305),(1431,72544146395566073112510632),(1432,9298244509318241714379),(1434,1139544862318485692),(1435,15975961310911032279054),(1436,132505111208096),(1437,132506990731433),(1439,13208332681419164295238),(1440,8523373161384344993938),(1442,1040449725315375251),(1443,74962477695182193261486278),(1444,28723617905),(1445,1058470170803527855),(1446,1085494515534741673),(1447,626472622134709627167821955244),(1448,188022394642454),(1449,12322934001327489499150),(1450,4464503917492159569945),(1451,12987642797126538493969),(1452,13208949749344904732793),(1453,76473708738656327804879028),(1454,1013428127618662560),(1455,12987016787981905813536),(1456,123155772473377),(1457,9335174021314206367904),(1458,76473708761182573486882990),(1459,626470203729609540447969329324),(1461,3394592755169422950425),(1462,103366106898592),(1463,137455665397975),(1465,1121520016837714127),(1466,76473782561672416254722225),(1469,114852675792881974466011165),(1470,1080994218401956011),(1471,170435509968951),(1472,123709890822301),(1473,16107962497),(1474,1126002723327918234),(1475,9335178530961349058748),(1476,9113741038131101425834),(1477,1058449279075868826),(1478,74660061741312600339505294),(1480,111230030490289986723242032),(1481,8486322025257252274310),(1483,9187564045425740357849),(1485,1139547610023583904),(1486,9335106467319728660618),(1487,8670987641421523443850),(1488,8302034753246746378385),(1489,11611119761),(1490,1085496717980688557),(1491,932341891634348177),(1492,1040428282691272873),(1493,12685107368),(1494,1126003273486385299),(1495,85771571437601),(1498,134702389682322),(1499,16913268829),(1500,74357129233564151586283658),(1501,4990044759108075065385043228024854),(1503,1950085030084952078),(1504,72846488427326089379152024),(1505,98416425255046),(1506,9224214310052397531275),(1507,69823804979453883109982342),(1508,170428262178854),(1510,1711436585998188573),(1511,1121499123365044366),(1513,32644945066119525420056590),(1514,1612347497450889254),(1515,1117005965943611470),(1517,614092617278932527195276755086),(1518,10805780576),(1519,13651153624428450390066),(1521,76171182131347188388020378),(1522,1108012517093924999),(1525,8486511180284925698087),(1526,68010268703105896915665053),(1527,1130528314731618442),(1528,1062179152878923515043709591562),(1529,1139544861982818491),(1530,103365569912985),(1532,1013431976714764445),(1534,75263934305763913543311520),(1535,1049465171377447046),(1536,1139545961427378383),(1538,1126029114627170474),(1539,79170139185167),(1540,113259361722383),(1541,1504261104783188038),(1543,9335137998015282397388),(1544,8892393607402762928297),(1547,56826413423925238221193362),(1548,9224218816400871252138),(1553,74357461319992925412966534),(1554,137451504312490),(1555,11745444009),(1559,9224214306203972616334),(1560,9150287705671201398812),(1567,1139543209359564969),(1568,123709823770769),(1570,68010268631032906560807060),(1571,9187519004480523329683),(1574,56826413423925238221193367),(1575,76473561182725831608721580),(1576,1139542659670909103),(1577,6899879516919020281999),(1579,995390085313699978),(1580,122608097337514),(1582,1053969871657287846),(1584,138553297805468),(1585,9298172445125053251740),(1587,76473782561672416254722220),(1588,623994626140594960057253593254),(1590,9076838540035648512135),(1591,123709286916241),(1592,96768768532615),(1593,132503232192687),(1594,932341891634380939),(1596,130303873360038),(1597,9298280541963685331113),(1599,128655344132265),(1600,76473450479738993033724076),(1601,576519581544865806),(1606,16711516328),(1609,916151800548483178192161341490),(1613,13355929156955920621615),(1615,1139548157295566941),(1616,1139548160852885677),(1618,8191291231262544879761),(1621,9150548930945954291766),(1624,1117015867252736089),(1626,83571004678233),(1627,1080981022584717456),(1629,96768768655499),(1630,16443400338),(1632,8892344075503443116185),(1633,16174710961),(1634,1085491219280551951),(1636,1855549574514278488),(1637,896308694488260742),(1639,68010268698602847581364384),(1641,68009899714159784504950952),(1642,1139545409590984885),(1645,41543141804056209742195004100090216622),(1646,8744810635517526139046),(1658,10805313552),(1659,88518270001231),(1663,10469777501),(1666,1085497267669303441),(1670,113811198722191),(1672,188030850367510),(1679,1035945026109628550),(1682,74962477717695242857513110),(1683,10470252679),(1684,85772310077578),(1685,8892272009660383592600),(1687,927826745054322822),(1689,9335169523759611076788),(1691,9187491980133442781341),(1693,1013431426757615773),(1695,1135039055613829232),(1697,75564800543959236167983277),(1699,1139544861982556347),(1702,1666460512773005362),(1703,10470006877),(1704,999920078052524128),(1705,102814874558598),(1706,1540297598852866070),(1708,1126003273486483626),(1709,76473708756678421285134508),(1710,74962477695182193261469903),(1711,76171551088751611135533226),(1712,131951059410991),(1717,1085497267669557417),(1718,127005338452137),(1719,126457662332999),(1720,15033934011),(1723,8486430115490425069607),(1724,1013428677307007121),(1725,130304208887976),(1728,9298212957725321977899),(1729,12684861593),(1733,11745337497),(1736,8302034751048058667153),(1738,12013895848),(1740,8302034753247350784207),(1741,1558298802887548957),(1742,9187564039927511089312),(1744,1013431976714248337),(1746,1693419988130340967),(1749,1053939631262097546),(1750,9187491980683265704093),(1751,222655064268806),(1752,1842038775900110888),(1753,1139543212648169648),(1754,139104865837229),(1756,1085495068646301872),(1757,9335065933273479315616),(1758,1121528814004240556),(1760,11585037196439035723823),(1761,139105000063157),(1764,9335178533710866120880),(1765,1139548161053532221),(1768,132506990280873),(1771,1139534415615631505),(1772,75264524615086170910752925),(1773,1666400589724704818),(1774,16912228445),(1778,1135043452049481760),(1779,8117414155484147122321),(1782,563016480385064992),(1783,96768164479022),(1784,108202661326189092844003375),(1785,1121528813870096557),(1786,932341341542989959),(1791,83568722632727),(1792,609136625549358419379538477223),(1795,75566497648920365450494099),(1797,16913268865),(1800,75566903472783638989717650),(1801,8228094636420958159018),(1804,8265136755452319170704),(1806,1135039612953878697),(1808,1630361895893065770),(1810,134702188298408),(1811,12483518599),(1813,170436315242534),(1815,9298244509318241558704),(1817,13356496611057450049583),(1818,270248416926547994),(1822,132506721820832),(1824,13208350699117684908079),(1826,91281500236679177088491567),(1828,15975961310911032246286),(1829,103365905424529),(1833,1080963428250927248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501643 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5441bec21f1241 0x2ff21c3c4f9122a 0x1e4a1fcca0d1416 0x193407087d3019a) (w 0x3863dc80350f62 0x49c3548bf10129 0x2eb411380c504be 0xd3452a80c58546)) (q (w 0x1f3c3c787770a16 0x312208c03505d6 0x26ec52a80cd069a 0x19343e987930ef6) (w 0x73c1fc80e10822 0x54415c803f05c2 0x116c3068281016a 0x76c1c3846308be))) (q (q (w 0xb6421687b70336 0xd41b987b1004a 0x1fba012c1910602 0x1b437e40b597ae) (w 0x139423983fd072a 0x2d462c82d91552 0x64c48a81511756 0x1edc0c8837d191a)) (q (w 0x2d601289150602 0x3162f487a114d9 0x16b43218a550379 0x5445d589d11ab2) (w 0x3742070c915006a 0x8c41f980e1043e 0x13944ea84e10b22 0x64c05a87b1096a)))) (q (q (q (w 0xc040c881db122a 0xfc09540b5804a 0x13840af80e182ea 0x12d42f484e513aa) (w 0x13e20bac4f90f62 0x592070c36301c2 0x13e4095814f0572 0x139415c8e1282cb)) (q (w 0x594070827b0256 0x19c2070c4f9006a 0x138416c8e130502 0x66e0ba84f9006a) (w 0x56c11a822b1279 0x556130825f02aa 0x1bb42d0854308d5 0x55435386a90e52))) (q (q (w 0x1e4c47280cd07b2 0x1f3a0aac395061e 0x6f601a87d30c9a 0xae417081f902a9) (w 0x145c141812b09ca 0x38456b8371096e 0x6440cd847302ca 0x2d40de817509f2)) (q (w 0x9618087b7004a 0x2d443ea842d0325 0x1aa442386e11be2 0x66406682610d4e) (w 0xa0c3c140b582ba 0x6643ed8337016a 0x2d42d287b0816b 0x13c430b80d70e72))))) (q (q (q (q (w 0x360419b864d0fbe 0xd418080250f8e 0x963db819903b6 0xaf41708c2515bd) (w 0x245457888e70c26 0x1b2411488ec816b 0x9404280b501c3 0x382012c191006a)) (q (w 0xb141884085806a 0x19443e840b58322 0x3842070c0350f9e 0x184c15e8a33175a) (w 0x50c05a84f90de2 0x940c88035010a 0x2163db81990f5a 0x2d601a84f101ad))) (q (q (w 0xaf430980351ab1 0x21403e87ad11c2 0x6443db8199004a 0x382a0aac8eb004b) (w 0x94042815505aa 0x217c4108e40804b 0x55616a88ea810b 0x59603183911811)) (q (w 0x5d624985830c79 0x66e10f82191b29 0x8a63e9864b0fa1 0x1e4a162c07d11c1) (w 0x66c18842d98c9a 0xc3e13d823c8603 0xcde0cd85bb006a 0x17a42288a3d0151)))) (q (q (q (w 0x2dd412785bb0506 0xd419b8613005e 0x2a618080550336 0x2bb45da80071b55) (w 0xd43098b7514ea 0xd405488ed061e 0x2a6180819b03b6 0x160c0cdc9770b65)) (q (w 0x184c703424f85ca 0xd411e8a19047e 0x76c16a82e58496 0x17a419d43019706) (w 0xb94309802f161e 0xd411e823f147a 0x76c18080550496 0x238403e831085cb))) (q (q (w 0xb9405482e11c16 0x31bc231832c8153 0xaf411e42e59b22 0xc3e02a83108603) (w 0x8f4196c2811755 0x8f6054824d006a 0x2382114c0350451 0x93401a8301047a)) (q (w 0x199c5e440a98152 0x574119828d0d62 0x8a60128229047b 0x1e5c1b589b90f89) (w 0x5443e982c903aa 0x8a414087b7047a 0xaac7058025006a 0x8f63d6822984a2)))))) (q (q (q (q (q (w 0x8f2126c79d1b39 0x202a11ec8e1065a 0x2eac70e880d0c96 0xc0615c82b714e2) (w 0x64a196c07d13a1 0x16da126c4b7049a 0x158c1ca82cd1b7a 0xdac4c5892f0f3e)) (q (w 0xcb412687e700da 0xa3435986d30e2e 0x1f6c3e588070466 0x13c406b880d0ee6) (w 0xaac012803500fa 0x76c705823d0602 0x8a4406423d91c2 0xb3443e81511c3a))) (q (q (w 0x382c11e814513a2 0x52c1c382d6849b 0xc0459c81508603 0xa040c78150865b) (w 0x2744126832d0506 0x382c11e83c7028a 0x9360a289d0831f 0x9340a881d51a09)) (q (w 0xc02196ce0b047a 0x8f412681450502 0x1f8211ec32d1c16 0x192c140880b0452) (w 0xaec1968e1d031e 0xb14170418f847a 0xe3a0c7c18f1c16 0x87c64642298772)))) (q (q (q (w 0x63e470818f0432 0xbfc555862b12e9 0xb5401a8a5b045e 0x63c02a8493112e) (w 0x8f60c788d90f5e 0x272c0b28333046d 0x18e44d983fb063e 0xb742b185830eca)) (q (w 0x36e42d785f103f2 0x284c1dc8c41133a 0xb5405481db0bd6 0x1ebc0c7812f00aa) (w 0x13c449b4165847a 0xd40d985ed0a56 0x2d543bf41b3933a 0xbb43d687ab0f76))) (q (q (w 0x63c16a803514b6 0x1ec4017846505d2 0xee44ce832b0366 0x8f40b287af1426) (w 0x63c16a81db00aa 0x52c33f88f082cb 0x6ce16a8035029e 0x5940aac155031d)) (q (w 0x184c3e6876482cb 0x8f638c8548846f 0x13ac0f387130a8d 0xce411e424d82ba) (w 0xb840a18284858b 0x55416a82dd806a 0x21cc0c74301831e 0x1f9425887b6863f))))) (q (q (q (q (w 0x1eb2196c165031e 0x18bc19683378eca 0x76c18f8473092e 0x5540c785850152) (w 0x26445187aa863f 0x26cc196c0350f62 0x169c26f842d0f5a 0x184c097862b04f2)) (q (w 0x55402a8301063e 0x38ca180c18f0b06 0x30240f18695131a 0x158c0b28371004a) (w 0xc7e180822303f2 0x1db419c806d17a5 0x4bc3b2831f0fba 0xc040fc82230b52))) (q (q (w 0x940ed85630b0a 0xc060b2818f0152 0x2a40ed87cd066d 0x184c3d6431f831e) (w 0x2aa218fc18f063e 0x16b416e4337828a 0x25dc31e812f0bba 0xf0c16a88970462)) (q (w 0xd8e0aa8301031e 0x236c1b5c7e50fad 0xdce60481e30d2a 0x2e1c31b8dc30bc5) (w 0xdf60c7815505aa 0x5941b8802506e5 0x5540c7849708e6 0x5542d981f9066e)))) (q (q (q (w 0xc7e1808363063e 0x1a5c41585fd0f75 0x17242168c0903c6 0x7e418f863d09be) (w 0xdf409785b30a2e 0x94180833706c6 0x1540b2837105aa 0x63c58d818f02aa)) (q (w 0x225c1188c108603 0x87c0aa848f0cba 0xdfa18fc18f0602 0x1ec404c81171ade) (w 0x216426f842d0892 0xcde1b8803509a6 0xcdc1ca82c50f6d 0x331467a84e2858b))) (q (q (w 0x23e219bc4bd00da 0x5940128337058a 0xc0410f815500aa 0xc7c31a856315a6) (w 0x1f9414842c5831e 0xd8e34a888d0f5a 0xd8c0f3865b0f55 0x18c459d8363866e)) (q (w 0x5940128035058a 0xaac180815500aa 0xc7c0c782d1057a 0x4bc2958362858b) (w 0x5940128035058a 0xaac180815500aa 0xc7c0c782d1057a 0xe5408b823c858b))))))) (q (q (q (q (q (q (w 0x1edc59d8a2f0ac6 0x158c126423d843e 0x8f43da87b71b92 0xb143d5818f02ca) (w 0x9401a8301043e 0x9360c6812e847b 0x8f435c848f066d 0x87c02a8165049e)) (q (w 0xc04162824d02aa 0x5965c18155831e 0xb620c7cabf1465 0x6f401a850b019a) (w 0x30245cd8310847b 0x63e309818e849b 0x26342a3859707d5 0x217c27580850d2a))) (q (q (w 0x38041f140858bea 0x18340b1424f8bce 0xd4127852f044a 0x1eb404287b482c7) (w 0x2a40c781f9004a 0x554278816502c6 0x87464640a983b6 0x1682054c0a9042e)) (q (w 0x158c1ca82930d5a 0x43c31e84df01f6 0x1540aa80250f72 0x76c56885170466) (w 0x1e546b0803509e2 0x2b44296860d0c12 0x5540ed80350bce 0x2120b1c4f10502)))) (q (q (q (w 0x55401287b51ac2 0xb8409e814502c6 0xba042c7ad0152 0x21430980a98b4a) (w 0x1c2a042c7b702ca 0x1540a28b631bae 0xd404287aa82c7 0x1ebc08b8626810b)) (q (w 0x2d8c1ca8d61049a 0x1540aa80251736 0x9416d8084804b 0x16ec0b2816302ca) (w 0x960aa831102aa 0x2163ef864d0fc5 0x33417983d90cd5 0x1e6a0aac7b102ba))) (q (q (w 0x1bb42398dd90ba6 0x98c35483d91b3a 0x8cc3da815d02aa 0x5563d88645019a) (w 0xac425780e501c5 0x37643cb80fb0b82 0x1f2c6ce82f308e6 0x19140aa87d30f8a)) (q (w 0xd43d880250c22 0x38e01286150f5a 0x149c5cb8ad91b39 0x55601286110c8a) (w 0xee40c98a471375 0x554322802501c6 0x221c35784e081c7 0x55407184510326))))) (q (q (q (q (w 0x242071c6430c8a 0x7240e984ff0aba 0x85c1f982e10842 0x14e42ba82eb137a) (w 0x22640af83250256 0x2754272828115ae 0xa3a048c45109c2 0xb8444682ab01f6)) (q (w 0x97c10b80950d46 0xc941e6812b1702 0x8cc27089d509ca 0x3ec04a412b837a) (w 0x55645181bc812b 0x11cc69b80950dcd 0x2560de84e10256 0x8f404a842d02a9))) (q (q (w 0x38c04280910f62 0x191432186150c22 0x18cc5b34085804a 0x15fc2be89bb09c2) (w 0x76c5b18b9b13ca 0x94579808509de 0xe0a048c31100aa 0x64c4ea8a4d04f6)) (q (w 0x25656784ef0502 0x192404a8603172d 0x8642bd8926812b 0x2541408025191a) (w 0x1dfc01280850122 0xc445798024810b 0x2a2048c08500fa 0x21204ac0250c22)))) (q (q (q (w 0x180431c40a985b6 0x1f418886110c92 0x15fc53940e3804a 0x2a40718493149a) (w 0x94308864912f2 0x2a6042807d0622 0x574131808b0d51 0x2c1c19987e50f6a)) (q (w 0x25e411980a90cb2 0x169432487b10132 0x184409e81db006a 0xc4404a87ad004a) (w 0x1eac042807d0122 0x21403e830f006a 0x21402a88e0810b 0x24604288e08117))) (q (q (w 0x214012823b0b75 0x2aac04640958596 0x8c457c8acd0a52 0x2e1c24b88971c4a) (w 0x15dc12b8b350446 0x53c045808503b6 0x25416580250c22 0x3740b4408d8122)) (q (w 0x10b43d8802f019a 0x334c197851f16ba 0x124c2478497112e 0x1dfc0a7808b08e6) (w 0x394c0a2808501c2 0x24404a81db011a 0x1b044d983fa8153 0x2a427089e113b2)))))) (q (q (q (q (q (w 0x514165808b010a 0x2540ed808d1ca6 0xf1c334408b8122 0x22c290408d8446) (w 0x2144708025010a 0x25623985348117 0x22c04887990b75 0x16ea054c085004a)) (q (w 0xaf45b240dd810a 0x2a406e821f0a66 0x76c042808b0122 0x9e42904085804a) (w 0x9fc012808509f2 0x265c4d5408b810a 0x1542bb8cc1112e 0x22c04281430c22))) (q (q (w 0x50c53f4025804a 0xa0c01288e08117 0xb547058025810a 0x9447580251706) (w 0xd44308cdc804b 0x108a042c0250f52 0x8c048c4270c8e 0x84c01a817718e2)) (q (w 0x273a054c0250f52 0x162c1dc807f0b02 0x25f446682e909be 0xd446f8cbb0bc6) (w 0xb8409e814500aa 0xb740c18a690c26 0x1ea447589a104aa 0x30fc2dd40dd804a)))) (q (q (q (w 0x23ac01287a905ba 0x1e1435440e181ba 0x10b43d583b31366 0x5d409785a709be) (w 0x184466e81530b76 0x38412a863d0c72 0x50c02a803501ba 0x23ac01287a905c2)) (q (w 0x349c4c3891281bb 0x309429d80a9009e 0x7444187011262 0x943d48649031a) (w 0x140c042401d8496 0x544324801d05f6 0x16d42d9818d0c56 0x4f40a280550a66))) (q (q (w 0x136401a81431236 0x943d482e109b6 0x762dd88eb01ba 0x1ea400e82130b75) (w 0x1144688401d804a 0x175c6cc404f885a 0x183a042c0550c52 0x136c1178b9d165e)) (q (w 0x35ec31e849309b2 0x7416a8281034a 0x2a601287a900aa 0x319c5ba858912c1) (w 0x181430386010c46 0x943d480350bce 0x2e0a06ec01d05aa 0x1922070c01d05aa))))) (q (q (q (q (w 0x376070805501ba 0xd5400283e50f61 0x1ea401a87b5123a 0x18b460540e3804a) (w 0x14340a982ed0766 0x1ebc1ca80e30a1e 0x1824314808509be 0xa0c02a82810bae)) (q (w 0x1edc0a28205003a 0xd43d5823309e2 0x25543d687e50c86 0x1ea445880dd027a) (w 0x522042c0e1004a 0x19d40ef8113004e 0x1aa415686e70872 0x23443d88099065a))) (q (q (w 0x54c63a804b0766 0x72c66e83cd03e6 0x43c31e84df0b12 0x6e402a82d50a5a) (w 0x33d40a28129040a 0x1e54141877f097a 0x1f9401a87ab0466 0x22c409e89550f5a)) (q (w 0x183c07080250f52 0x7406e8643010a 0x2c2c05480e2804f 0xa04042802711ee) (w 0x74141805505aa 0x8cc0a28205029e 0x1f9432180350f56 0x4f44aa87ad01ba)))) (q (q (q (w 0x38401287a91162 0x182c26c882e804f 0x1ea445880271376 0x9e070801d004a) (w 0x9c00eca730039 0x2241ae805c804f 0x21d42af863b0236 0x69c2bf81f303b2)) (q (w 0x184400e88b1040a 0x7601287a9004e 0x9e00e82cf14e5 0x54415e8c3f11d9) (w 0xb2c01287a9059e 0x35ac607404b803a 0x5441df85770f32 0x12c00e82cb059e))) (q (q (w 0x1ea2025c0270b76 0xb2c16780251172 0x2c6c00e405d803a 0x22608b87ae810b) (w 0x33740a987e511a1 0x8cc2dd894f0b62 0x943d48027010a 0x7415e82d10556)) (q (w 0xd43d5805d0096 0x7600e82bd0f5a 0x9e17086d71c5d 0x12e2c8835f1395) (w 0xc4202ec01d11c1 0x7401287a90426 0x2a600e8310810b 0xa045398df311ed)))))))) (q (q (q (q (q (q (q (w 0x21402e803505c2 0x21601287a90152 0x2a4042807d1c15 0x29ca042c05d003a) (w 0x21402e82e10392 0x9601287a90426 0x9403e801d1c15 0x1d8a00ec05d0152)) (q (w 0x1c5c2a289e90c36 0x9600e83390c82 0xbdc34f8b3f06a5 0x152c0cf86910d1e) (w 0x7439787050672 0x604617815080bb 0x1f60d68615170a 0x2f408e8c571605))) (q (q (w 0x2160a78103057e 0x4a4042875305c5 0x2a6249822e810b 0xd1206ec7a30689) (w 0x12f4070c12d0826 0x46e71e875a81c7 0x191415c8b011ab1 0x16643d6412b806a)) (q (w 0x55600e872f0f56 0xa0c04c84d50256 0xa040a884b5006a 0x57e00e87408257) (w 0x1eaa095c27b0255 0xd44a287ad0c4a 0x15425a87b10256 0x6a44a34165803a)))) (q (q (q (w 0x19140a7890d02d3 0x19c242800082eb 0xdec1f8846b00d6 0x32c36a86ed046a) (w 0x251400e83d90e82 0x1ef40958287072a 0xe043da400180aa 0x1ea40c889f3198a)) (q (w 0x2d2c2b0890f0b4e 0x25144ef84e913ca 0x12dc323864502ea 0x15409584b50f62) (w 0x4199801d0f56 0x1da425a87b102ca 0x54c20440018f56 0x191c4f985150a2e))) (q (q (w 0x1cbc33387b1096e 0x13c400e82ed096a 0x1edc37d83530f6a 0xe543dd87ab0002) (w 0x7409584b50f62 0x1d8a000c4b70f5e 0x19e00e83d90b96 0x74240856d0eb9)) (q (w 0x19bc0368d7680d7 0x5962e48b348257 0x111439689810e21 0x32d43dd4175803a) (w 0x63e00e84cc82ef 0x17fa0c9c01d0991 0x742fb419f803a 0x69e00e85f8834b))))) (q (q (q (q (w 0x16720d6c01d0b45 0x7431041bd803a 0x77e00e84ca83b3 0x1c4210bc01d0989) (w 0x74392421f803a 0x8be00e8726844b 0x9aa11dc01d1409 0x74396423d803a)) (q (w 0x93e00e8682849b 0x1cd212fc01d0e5d 0x74320426b803a 0xa4e00e874c851f) (w 0x1d52156c01d0dc9 0x745dd42bf803a 0xb6600e8c82858b 0x1a0216dc01d0ec1))) (q (q (w 0x7441942dd803a 0xbee00e883885e7 0x1a6a180c01d1079 0x7441f430f803a) (w 0x71600e81c48623 0x20da18fc01d1091 0x743b3432d803a 0xcde00e886c865f)) (q (w 0xe021aac01d16f5 0x743814363803a 0xd0e00e834286e7 0x1d121bec01d127d) (w 0x7436c437f803a 0xe0e00e854a8703 0x1bea1c3c01d1521 0x7452443bf803a)))) (q (q (q (w 0xf9600e8b9087c7 0x32a1f5c01d0b3d 0x743fd40cb803a 0xfee00e87a487f3) (w 0x17ba1fec01d11a5 0x743a84409803a 0x99600e82648823 0x1502211c01d1129)) (q (w 0x740984427803a 0x10e600e87f48263 0xd4a0e1c01d0385 0x4273401d803a) (w 0x84c013400189c2 0xd4e3e18804804f 0x57a222c47905b9 0xa4222dc4851326))) (q (q (w 0x3ec24282b105e6 0xbce11982248523 0x18ec31c858319a9 0xa3c275868888bf) (w 0x11963f387e908c7 0x93a23ac54f0f6d 0x2f409244778d3a 0x29740f48968817b)) (q (w 0x30c09241e98c86 0x1c5c04485488187 0x11d40c88563051e 0x211c42540898a9e) (w 0x1d6c28b82ed051e 0x8b40da838f03d6 0xba41af87750762 0x2240e585910c8a)))))) (q (q (q (q (q (w 0x10b46a842e98a9e 0x1cfc37a81a50dd2 0x1e543d88485084e 0x21432287bd128a) (w 0x19dc3dd8d7b017a 0x145c174830d03d2 0xa7c14d875b09e2 0x6d403b81eb0012)) (q (w 0x8b41c78a21036e 0x16441d8835f06da 0x72c2a7864513e2 0x169c09740858112) (w 0x21430981b7045a 0x2240e5854f0c8a 0x184c11681b6810b 0x2145be858d06ca))) (q (q (w 0x19142a781cb0112 0x1ecc42281ac810b 0x23f464d40898f72 0x48a05ec7b50f6e) (w 0x2f52050c0a10212 0x10ac3d841098a32 0x190c32282ed0816 0x87a0dbc0c707a2)) (q (w 0x8cc1fe422d88e6 0xba64e280908537 0x762186c0fb06f9 0x2c5a1afc2ab0ac6) (w 0x8f43794365891a 0x102e0a1809887fb 0x221b6c36d0b1d 0x207c44e44278032)))) (q (q (q (w 0x4f46678bf888eb 0x12541da8b5c8903 0x120609e84811702 0x2dcc000cbed0001) (w 0x123e25b813d094e 0x23c2252c395114d 0x14dc0cd44a78252 0x53c31d82850286)) (q (w 0x86416a85850296 0x18f20cdc2cf11e2 0x53c2f182eb0836 0x8ea254c585155a) (w 0x1f943d9843507b2 0x12bc67f87b2895f 0x12be3d887bb0f5a 0x109431e83f30951))) (q (q (w 0x3d407784af1a4a 0x190c30982850286 0x864478819b0c8a 0x53c12c82d5059e) (w 0x6cc25385850296 0x66e17987ac81df 0xc3a0d9ce210f69 0x68c47b42cf82ba)) (q (w 0x84c29944a98296 0x1ecc44e812c895f 0x2aa41a244b1894e 0x12c609484b105a2) (w 0x129e25884a71139 0x1ec42e383d11359 0x2ac43da88ab09d6 0x9741128153018e))))) (q (q (q (q (w 0xbac11986ab0e66 0x1eb43db824f04be 0x190c309861109e2 0x126401a87ab0c8a) (w 0x18044d644b18936 0x31c3d883d10b7e 0x23bc06581510bc6 0x61c2e48255044a)) (q (w 0x126409482e116ea 0x1ccc11982d10936 0x129c01a87ab04be 0x1fe446085fa8983) (w 0x13043d644c58252 0xc640a844c18962 0xb845ba818704aa 0xb4425381290982))) (q (q (w 0x10d442a43198962 0x263c3c584c48983 0x131616881290f52 0x132612786ab0f0d) (w 0x1ebc03a818302e1 0xcac3ac83450a26 0x2a8c563842d08ae 0x1d62f68303006a)) (q (w 0x154c3bf84d10f75 0x16fc25c802d14e6 0x11cc26487b500ea 0x8f437981db05d6) (w 0x1a409940758f72 0x158433e8daf0322 0x13a429f84ed0dfe 0x1bc66d87ae80d3)))) (q (q (q (w 0xccc016806909e6 0x12ac23584e90efe 0x1ec41be83d915d6 0x42c23987ad00ea) (w 0x1b54127869d03b6 0x1ccc0af86ed0dc2 0x17b447a406984be 0x370c0a987b50a9a)) (q (w 0x2c0442681e110be 0xb840fc8d590322 0x93c34e8069005e 0x129c0948319098a) (w 0x126c24c80350f56 0x1ecc034c4b105a2 0x3ec5b5406f892e 0x2d743d8802f0f5a))) (q (q (w 0x1dfc1718795078a 0x11cc0948493021e 0x1d601a87ab00de 0x1d407dc12d0f65) (w 0x54c62e406f80de 0xa0c35583b31b6a 0xc74138802f049e 0x225c42c82b5064e)) (q (w 0x154037812911e2 0xd43d58b610926 0x1d444e806e80eb 0x1540a0810e80eb) (w 0x1c6a03ac07500de 0xfcc1f0410b8466 0x5c623d823a8267 0x9ca0f0c8db04d5))))))) (q (q (q (q (q (q (w 0x64e37086f90326 0x275a11dca0f02bd 0x22dc1354271890a 0x159423142739346) (w 0x13e04c804e856b 0x77a181c2bb05c1 0x1fdc40c43199112 0xf8630e828c8657)) (q (w 0x1ee43af83ad0f65 0xc621d6c7b70ed2 0x164c1c983950666 0x1ecc6ee80190042) (w 0x2ac01a80db068a 0x2c4c1e883e70972 0xd406d88511222 0x2a8c1f980ab197a))) (q (q (w 0x12e420f8417083a 0x4d408f402187ce 0xe2c1ca8444823f 0x1ecc3de8009068e) (w 0x10c08f43198972 0x241a383930092 0x3434479404396c2 0xc6458989110722)) (q (w 0x32f401080d50086 0x2a8c1f983f70156 0x12e420f8417083a 0x2ac3f8402187ce) (w 0x12e457e404387ce 0xccc4f587bc8093 0x10c06d80190726 0x107401a80ab0092)))) (q (q (q (w 0xf441f384b9083e 0x12e40108b0d0f66 0x1ef2010c3e7083a 0x247a021cddd10c6) (w 0x12e405580090032 0x2fca00cc3e7083a 0x27ac2a287bd0ac6 0x982024c26b131a)) (q (w 0xe4c68687a902ba 0x8cc3d680490666 0x32f447e83f30b8e 0x1edc25c83d11546) (w 0x97c399824f0d56 0x105c05580c70f6a 0x841f3841d083e 0x1263d980350f56))) (q (q (w 0x13c4577827d1159 0x47c4958c74823f 0x36c5e38d0d00a6 0x14345dc801f030a) (w 0x2ac02484f114ae 0x107c20b84b9006a 0x7e01083e7083a 0x1ee46b080170f75)) (q (w 0x2ac21340218f6a 0x7dc2ab86488093 0x47e25c83930972 0x295c5f784b91105) (w 0x7dc516802083ef 0xee41fa811f0f52 0xe541da83bb1142 0x1241c8839306b6))))) (q (q (q (q (w 0x107c25c85d50032 0x6600f83e7083a 0x252427283f31141 0x6400180db0286) (w 0x105c00f80ab006a 0x227200cc3e70972 0xc06d813500ae 0xc06d80ed006a)) (q (w 0x31c0cd4003806a 0xd43d58003020a 0x7e20081508007 0x69c0cf85cb0655) (w 0x12610c816a8043 0xc3c127812b177d 0x274463f815080af 0xb8415e802681db))) (q (q (w 0x2646aa411f8426 0x57c37082590efe 0x2524230810e8257 0x1ec404c838082d7) (w 0x284c3d9419b8efe 0x1eac251812b03ef 0xe9212cc7b1006a 0x17d412c843503ee)) (q (w 0xa0c0cd41f78f62 0x1eec24787b3108a 0x8f4379876903ee 0x4aa0fbc7b9006a) (w 0x123c00087bb02d6 0x245c3d984b7027a 0x1ec43b481f70f7a 0xd43d5823d0de6)))) (q (q (q (w 0x4ac3d840018f72 0x5ae51c8a728257 0x9c3de88451611 0x51c0b586150c26) (w 0x9e06e87b30f2a 0x311c1c288450335 0x29cc27881a311ee 0xaec62982811716)) (q (w 0xd406e80270206 0x9e03b8d0d0f66 0x21140138211179d 0x1ef400d84450aa6) (w 0x3743d986150c26 0x9ec6a18a72804f 0x9e0138d71006a 0x9a06ecb090f79))) (q (q (w 0x2bda013c7ad0506 0x1554017416b83c2 0x7de3fc80ec83c3 0x37e06f80190dbd) (w 0xebc4d9425988a2 0x37c40d889284fb 0xc6630a84f0861f 0x171c17683d10121)) (q (w 0x5bc3bf434789ee 0x1bc4a2894282df 0x5dc11e821f0e7a 0xe0623987bb0efe) (w 0x205a1d7c14b0af1 0x63c363821f067e 0x161a0c7c23d0de6 0x91c132433f8b96)))))) (q (q (q (q (q (w 0xc540d24245848a 0x95a0d2c51d09ee 0x6c44b7424790ba 0x3ae21a80ea8363) (w 0x721dac4390f75 0xcd625f8335062a 0x16d2123c24704ed 0x1164577420f841e)) (q (w 0xb0c0b4427781be 0xb0e275880e82d3 0x2e02146c2ab0519 0xf4454d43e788c2) (w 0xf9c49143f5978e 0xf9c06c84e487cf 0x12dc5d040d9826e 0x4ee25a813a826f))) (q (q (w 0x1545ae849309c5 0x17a425a833a87cf 0xfde2f38a5c8677 0xa20bc5ed1209) (w 0x184c53d4003800e 0x107e308887a883b 0x102a213c4b50901 0x12dc6cc440b806a)) (q (w 0x116625a87068873 0x7a235cdd91b39 0x53c0b4401f84fe 0x92602a824882d3) (w 0x91a240c5e90a45 0xaf411b42478c22 0x124e15e884e846f 0x1e32032c59500c9)))) (q (q (q (w 0xd41214499896a 0x64e20281928487 0x20ea24dcb4101bd 0x28fc3b544a7872a) (w 0x1eea258c7cf0f92 0x1ee43b487b512d6 0x1ecc06e8794897f 0x57c2de855881bb)) (q (w 0x336066824d044a 0x1ec2262c94504c9 0x89c26244c98efa 0x67619e819c898b) (w 0x1eec19ec4350e3d 0x133638f87bc8997 0x118a268c82b04bd 0x18ec5db44d58386))) (q (q (w 0x88c3b444d788e6 0xff40ef839f0aa6 0x12d43d984b90f5e 0x7340e884d687fb) (w 0xb4e1698ade83a3 0x18e40c3c187098d 0x1e545db847305a6 0xff40e887b308f6)) (q (w 0x26520e8c645096a 0x1c8c3ca81ad110a 0xb7411e847308f6 0xb4e30c87b90aa6) (w 0x5dc3ca8d8b0059 0x1ecc16e82bf08f6 0x131e0ba877e87fb 0x5444e882cb027e))))) (q (q (q (q (w 0x151427587b509a6 0x1da42b187b7022e 0xe541cf88bb1b66 0x1ebc147871707fa) (w 0x3284539868d0f66 0x191416982cb8c8a 0x74425a87b30972 0x9c5bf8c7885a7)) (q (w 0x35840bb87a914e6 0x18ec1708139026a 0x11ec3558795110a 0x21bc16e824f08e6) (w 0x1eac16587b90aa6 0x1ecc3d78645006a 0x13d42e142cb8c32 0x74416582d287fb))) (q (q (w 0x290a165c4b9096a 0x1eb2169c3570896 0x1b2c0ea836b15da 0x9ec3b48ba30396) (w 0x22ec376803514e6 0x11140af8395073e 0x74425c87af0c8a 0x1ef425a87b31bba)) (q (w 0x1d2438641d58596 0x75401944d39496 0x37743de84d30f76 0x12d43d981d10596) (w 0x54c12e40338972 0x75625a87b283a3 0xb2e1088d8b175d 0xcc25cc12905c2)))) (q (q (q (w 0x134e25a802d03aa 0x54c3d687e51c69 0x54416681c903e2 0x9fc155875313a2) (w 0xb2c01a87ab0252 0x12d426982cb805a 0x18e2269c1d50066 0xe042e48945110a)) (q (w 0x1eec0bb824d0e3e 0x75426980fb01c6 0xce32284b50066 0x1eb430885631c65) (w 0x172420e86390c7a 0x4b4147824d0e2e 0x221403785fb0f52 0x4b425e871f0f7a))) (q (q (w 0x1be3d787bb02ee 0x1c7c1c088851bcd 0x1ed44ff8b45014a 0x145c3c087b910aa) (w 0x5dc25e8345066e 0x296037812d0f76 0x215428b87810f71 0x214c3da80e3866e)) (q (w 0x12f41a280a500e6 0x1ce03787bb02ee 0x1ed41308153082d 0xcdc07186ab0a2e) (w 0xd1403980c7049e 0x1bc3dd8177097a 0x12f407080350f56 0xcc2f680e680df))))))))) (q (q (q (q (q (q (q (q (w 0xc94062857480e7 0x14140f840a58bd2 0xffc1f9860f0842 0x1c2c6bc851f14da) (w 0x74c22885e905ca 0xb5c121814b0392 0x263c12882110066 0x31609487a30276)) (q (w 0xf041e289b31b75 0x4a401980c507ce 0x125c2688422818b 0x94c622877108b2) (w 0x84c53981510f72 0x1fe401982e10416 0x1c7c07282f281c3 0xb243d682810f76))) (q (q (w 0xb8c07082bb110a 0xd43d58129018a 0x31603787b30efe 0x1be09d806f0f65) (w 0x113c4d9810f13c1 0x147c08740e38066 0x38e01980e309c2 0x1be03780fb0252)) (q (w 0xaec0bf87bf0d49 0x22642368a4d0556 0x2b1c052869d0c86 0x2d7444387bd049e) (w 0x34ec22c849709de 0xcc2398b81092a 0x109c60480350252 0x1ea4037834505c6)))) (q (q (q (w 0x17b428940a5818a 0x79417687b502a6 0x35843d787c110aa 0x1b5434e87690f72) (w 0xcdc0af824f0a2e 0x10b422887bb1812 0x109c05284e1158a 0x1ea403782e3068a)) (q (w 0x1be0948033018a 0x354001c0030011 0xca405d83a70122 0x109c5148b81063a) (w 0xcc22984e109ca 0x1d4630810e814b 0x294019845309c2 0x4a4071812900de))) (q (q (w 0x29613f806e80eb 0x2941648e4b00dd 0x1ba05dc06f1652 0x255a052c0a510fe) (w 0x316019871f03fe 0xfc3de83650f59 0xa0c0a887bb04ce 0x1ecc037812904fe)) (q (w 0x2ee05d879500ea 0x396640879909dd 0x2ee03782790175 0xa073c27900dd) (w 0x2ec5b0806f01a6 0x360c5b0400380ea 0x389c0e7830281a7 0x332c4bf412d913a))))) (q (q (q (q (w 0x9fc0a88059089a 0x1140968009015e 0x4a40198121024e 0x1d405d8b6100de) (w 0x2ec5b08d8301ce 0xaa022c06f00ea 0x2272015c45701aa 0x10a408e848103ae)) (q (w 0xdbc19182d105d2 0x16601982e708ae 0x4a402c827f0061 0x1d405d8b6100de) (w 0xc6001804501ce 0x1d405d80d305c1 0x1eca02cc12900de 0x210c10b412180ea))) (q (q (w 0xc3c11e88550de6 0x1d643f7412788e6 0x4843dc81270e3e 0x1eec54c805914ce) (w 0xa0c2168457164e 0xc01880f704fe 0x2ec5b0806f0252 0x11423980e700ea)) (q (w 0x292c0b4849c8063 0xa0c3dd847316c2 0x73c10c811d1c4e 0x1ef444e82cd006a) (w 0x114094802b1532 0xc403a80bb16c2 0x227416682e100de 0x2ec037812916c2)))) (q (q (q (w 0x298c052402b80ea 0x2d840738cc30252 0x1ba018c0750176 0x35400140458506) (w 0x30241ed400380de 0x37c25f40598ede 0x57c39186d500b2 0xcc21482ed047a)) (q (w 0xc40788003008a 0x9fc0a884010f52 0x2d84073806f0056 0x201a001c0750176) (w 0x357c26180171076 0xb845fa871f03f2 0xc32185ed13da 0x1eec01881290f72))) (q (q (w 0x1bc0698619008a 0x1ecc03a80bb16c2 0x1a45ad400380ea 0x4a4170827f0636) (w 0xc401580c101ce 0xb4409084b9008a 0x2ec00187bd16c2 0x1ee2001c06f00ea)) (q (w 0x10b406f40178846 0xc63f2832c8057 0x1082022c03302ad 0xcc4d482ff0032) (w 0x16603b87a88033 0x1be03183110f51 0x1eda03ac2150f51 0x1ea4052c7ad0536)))))) (q (q (q (q (q (w 0x6e00d87a88177 0x84c0f4838503e5 0xafc35e83368183 0x44408988d481a7) (w 0x1a8c33a888d01d2 0xb6a06ac9570d52 0x992006c00d001e 0x28e43d4400f8466)) (q (w 0x3a60d187a881cf 0x3c63d980331321 0x1a4a07bc1810f51 0x2640aa41118066) (w 0x24c2089c033006a 0x8d417741218c8a 0xfc411d822505ea 0x12dc3d587af07b2))) (q (q (w 0xcc3d8815f0dda 0x89c50b8a70824f 0x3e409087ab044a 0x4442188113024e) (w 0xcc01a87b10132 0x1b845a8877f01e2 0x1ea2078c7b102be 0x264078407d80fa)) (q (w 0x27d2078c0350066 0x8141d7411186ee 0x36bc18f4113806a 0x2bac27686ff0d76) (w 0x2f22090c26b0e62 0x49e28b819f106a 0xafa096c2090951 0xf64012413b8752)))) (q (q (q (w 0x1ec447e87bd0f6e 0x52e16584b8804b 0xf643f2847b06e5 0x1ec43d987ad0f2a) (w 0x3c40168d8b0066 0xb40a587b282ab 0x9c6f2414b81e2 0x3c401687b10f66)) (q (w 0xcc0aa802f050e 0xa0c4a2402d8296 0x156016805501e2 0x1eac019800f0f61) (w 0x2302007c055006a 0x9e406582270e2a 0xf6402a800f0f5a 0xcc3d8802d0286))) (q (q (w 0xac3d8400f81e2 0xb60078afc8057 0xd842168153024d 0x9f2019c0df14ae) (w 0x15600780df060a 0x3c61cb848903bd 0x1192093c00f12e5 0x13bc123414b870e)) (q (w 0x5a63088a0682ab 0x1c8c21e84410ae5 0xe6c21e81c482ff 0x172c23c84450d8e) (w 0x1bcc3f087e30faa 0x7120c0c23d0e9e 0x1114363843d0882 0x67e11e874f08f2))))) (q (q (q (q (w 0x68e1a785670379 0x15dc43c8321135d 0x72621686c6838b 0xedc007873b0451) (w 0x1c320e9c00f0772 0x5fe11e886f02fe 0x10920eac00f15e5 0xd5c169844b0bca)) (q (w 0x3c32441d7801e 0x7c6007888283cb 0x25bc64081c70a65 0x4f440041c78d32) (w 0x2b120f9c00f091e 0x4f408041ff827a 0x40600783b91452 0x19220fbc13d03ed))) (q (q (w 0xd427880d70182 0x30600782d50bce 0xf3206cc00f01b1 0x82600784e313b2) (w 0x1ec209dc4410275 0x25c210ac0030982 0x85e00783bd00ee 0x23210cc2d1095d)) (q (w 0x109c080408d801e 0x406007813d08d6 0x263c20982d1055d 0xa2c12e423b9b16) (w 0x57412786ab06c6 0x2c03842438f6a 0x8ec3d482430017 0x2743d687e501fe)))) (q (q (q (w 0x1ea2038c08306e2 0x1eb43da823b080e 0x1f94038824f0d56 0x15c457540718f5a) (w 0x238c1fa424381a2 0x90c3d885ed13fe 0x99e11984f3018e 0x3f407f823b12ae)) (q (w 0xd429f80710fca 0x97c399824f0d56 0x120c47f427d8f5a 0x2a145c0770422) (w 0x1ec2005c037013a 0x524278824514ae 0x96c6d78dc10382 0x252c0bd815302b6))) (q (q (w 0x1a741b8800b10d6 0x1ea43db824f0cda 0x1c43f2823b05e6 0x2e04187ad04fa) (w 0x81c4e8818302a1 0xde03b821103ea 0x1ed43d4815d0765 0x1c601b824f0d56)) (q (w 0x26c067849b0f61 0x65c4ab80c704ce 0xdc3d4807106fe 0x1ccc12786ab006a) (w 0x2c3d6853f04be 0x1ef405a849c806f 0x31fc12888ac80e3 0x1ea403b828b131e))))))) (q (q (q (q (q (q (w 0xdc00580a500ef 0xde4a280428017 0x250c3ca8d8b0efd 0x1ef43dd894506ca) (w 0x2f42758bde8087 0xf8c015409d8f6a 0xae0af86f9043e 0x54415f827902ed)) (q (w 0x814105884514e6 0x1ea415582e10426 0x282052c29b065a 0x2866c582d10702) (w 0xc0415584af1089 0x205ac7950062 0x6bc02f80a116de 0x22c430884ef02d2))) (q (q (w 0x600787a90432 0x211400088830335 0x184405a8d8b0432 0x3c3d487ad006a) (w 0x84c4e883de8003 0x245c22287b9072a 0x1ea400087bd0086 0x8f439e815f0df2)) (q (w 0x2b92000c7690f5a 0xb740d6879508e6 0x21143dc8d610602 0xaa050c23d0e46) (w 0x13bc3dd8b1b09ae 0x71c16a87cd01ca 0x1ecc30880a10aee 0x1e1c3da40a183b6)))) (q (q (q (w 0x34409040b58f5a 0x37c3d88225085e 0x10b41d580b509e6 0x2843de8a2b088a) (w 0x57c37c82330002 0x1ecc3d6824f0d56 0x629f800b0ed2 0xe04050c5630c79)) (q (w 0x84c53981870112 0x1ecc16882e103f2 0x2263d487f91b16 0x10c5158b6f118d) (w 0x1dfc04487bd0c2e 0x1ecc3d687a91b16 0x70c35b4089801e 0x1ed405e84eb02ba))) (q (q (w 0x9ac4c6825f0e0a 0x172405040b58332 0x119c23480cb0a92 0x286135898d08e6) (w 0xac42282d50f75 0x186405a80a105ba 0x8cc6e082ab0332 0x2863d6824f0cda)) (q (w 0xac3dc80d70f75 0x1ef45db8917013a 0x2240ed8dc10142 0x13c411980a50fca) (w 0x19b40af86f9006a 0x8f439e8723049e 0x9ac4c6825f0e66 0x1edc3b487b30f5a))))) (q (q (q (q (w 0x2032000c00b0002 0x57433786b5122e 0xcac25188168017 0x2d5c3dc40898ef6) (w 0x30fc0a840a18ed2 0xb5421f821313a2 0x600085d8814b 0x186444d817f0d19)) (q (w 0x29205ec2dd08e6 0x11d43bf40a581de 0x25141b289430f2a 0x1ef411e873d0f76) (w 0x33e0898a728197 0x154c20886110179 0x1ecc3d787b50f72 0x1e5205ec0010a7e))) (q (q (w 0x1d3c3b482930826 0x32c1cf86ed0cda 0x10440af824f047a 0x91c3d687af0f7a) (w 0x405e87b309de 0x54412a8b34817b 0x39607787991636 0x4863d885530769)) (q (w 0x1ecc007815715e6 0x154c5db82dc82af 0x405e815702b7 0x1ec42f680c482af) (w 0x172c4a8826507a2 0x1ccc12786ab0466 0x55c3d940c584be 0x14fc065818082af)))) (q (q (q (w 0x55c00080e50b2a 0x38f46464169817a 0x200a0bdc2810a4e 0x5a43ec8805018a) (w 0x2f40ab80e502f6 0x396141877e817b 0x5942e14157886e 0x1e6405284e91636)) (q (w 0x173c2b48662814b 0x170c1f686f70d8a 0x146409d8b1f06a2 0x8cc47e886f16be) (w 0x1ebc3da87b90f76 0x1c8c0af86f90f5a 0x97c3998705047a 0x1fb20b2c26b131a))) (q (q (w 0x1eda0b4c7e70fe6 0x5fe05e800102ca 0x60600785e9134d 0x324219800d07a5) (w 0x17241e881810f62 0x6741a885c30b8e 0x21bc5af88fd085a 0x1ebc3da87b90466)) (q (w 0x57c37c86d50f5a 0x9ac4c6825f0e66 0x43db817f0193 0x3240b2417f817a) (w 0x5960bf87b28193 0x45c19a868b05f9 0x4ec0bfc15f0daa 0x154c3dd886f16be)))))) (q (q (q (q (q (w 0x57c37c87af0f72 0x1edc0b2840509e6 0x40908001017a 0x5fc18a8c0a8243) (w 0x1ee42a9886f16be 0x1be436a87b70f5e 0x21ba0c0c4f302be 0x1ebc3dc818102ae)) (q (w 0x59405e80010242 0x84c07641218f66 0x3bc05a87a901db 0x1eb43d980cb0c32) (w 0x19ec53941578f6e 0xd410982e11c5e 0x2746e0416585aa 0x1ef411981650f52))) (q (q (w 0x26340ab82d50f5a 0x97c135866d0e66 0xb820abc7b7049e 0x37041558aa91c8a) (w 0x1a7433680ed0f52 0x32c119824f01de 0x5ec3db87ad0f66 0x48405e800102ae)) (q (w 0xbec04e80b48003 0x263412f87330466 0x44c460409d84d6 0x1ed444e83f8817b) (w 0xb5401a87af0f76 0xd400087aa8197 0x66c2f487ba8003 0xb443bf884502ea)))) (q (q (q (w 0x3b601a81350272 0x1ec409f85e902ed 0x11ec1868845043e 0x1eb407687950602) (w 0x1041ea834081db 0x366c1bf831f0752 0x1e543f2830114b2 0x1922020c15f0dda)) (q (w 0x4e4050861101da 0x40af86f90082 0x1ecc3d6853f06e2 0x2092020c00f0f72) (w 0x1c7a050c42d01be 0x146400940ed9962 0x1ec406f87b511fa 0x3ac1f6848b085a))) (q (q (w 0x21143ca8a3f0946 0xdc409f81350ed2 0x97c382815f0df2 0x1ed2089c7b90276) (w 0x8bc42a87b115de 0x1eec089877f02ee 0x1eb411987b909e2 0xe541998ca48227)) (q (w 0x1f941808a590176 0x1bb43d681390f2a 0x353205dc00f02be 0x37c4e387b50b92) (w 0x97c39984550bd2 0x10b43ca81350336 0x1da442284a30602 0x8cc3dc80350176))))) (q (q (q (q (w 0x44c0af86f90f5a 0x10600080410f66 0x154c09a83010f29 0x1ec42f48afc8177) (w 0x2ec3bf8177086e 0x3c3d787b910de 0x1043d9800102b6 0x409a88228177)) (q (w 0x5fa089c0410176 0x44c3bf84370886 0x1ee443780c909e6 0x1ecc2a982dd0f5e) (w 0x10605d87b70082 0x71c0c8828d095d 0x184411984ef0ab6 0x1eb4127866d0aee))) (q (q (w 0x8b412b40bb8082 0x1e643d88151086a 0x184434680bb1106 0x2ee007804101de) (w 0x3263dd81770e3d 0xe5416f827b07bd 0x2ec3de80c90822 0xc2089c0010082)) (q (w 0x4d4090c7950562 0x1eb405d87bd0226 0x2dfc17840bb8002 0x1eb405a87a90426) (w 0x3bc30c824f0d56 0x4d416884c6816b 0x2d605a87b68227 0x118a09dc0410176)))) (q (q (q (w 0x31ec47b819107c2 0x1ea42e182130086 0xd404e88fd0466 0x1cf4127866d0f6a) (w 0x1ef412f8733047a 0x1043db87ad0087 0x37209dc0bb0276 0x4fc09a8769073e)) (q (w 0x596007842882af 0x10820bdc00f0855 0x3c2724181801e 0x61e00784de8307) (w 0xe420cbc00f0715 0x3c2704199801e 0x67600784e28337 0xe3a0d7c00f0725))) (q (q (w 0x3c21241c1801e 0x71e007897e8387 0x2a8a0fac00f1405 0x3c3434207801e) (w 0x8460078ace8417 0x28c210cc00f158d 0x3c52d421f801e 0x8ee0078aa6845b)) (q (w 0x318a122c00f1771 0x3c5284257801e 0x99e0078da084b7 0x111a13ec00f1b59) (w 0x3c0a0428b801e 0xa36007891e8283 0x24d2165c00f0aa9 0x3c5b742d1801e)))))))) (q (q (q (q (q (q (w 0xb5e0078bf885a7 0x127a16fc00f06b5 0x3c40042e5801e 0xba6007870a85cf) (w 0x22a177c00f1b39 0x3c029408b801e 0xbce007866880a7 0x11aa114c00f0451)) (q (w 0x3c1d342f5801e 0x78600781e085fb 0x4ba007c00f07ad 0x5dc08983370a2e) (w 0x3bc346813505aa 0xaa089c0410002 0x77a097c68d08f6 0xe7c25d83b502fe))) (q (q (w 0x57c37c84f30ed2 0x5dc069417f8f5e 0x5fc180c223027e 0x1be409787af0736) (w 0x2ec3db800102be 0x3bc34682d50276 0x44e08987950082 0x322050c0a11961)) (q (w 0xac2468795026a 0x44c3de80010f76 0x2ec09d80c10276 0x4c43b4402b8082) (w 0x1dfc3dd830102ee 0x8cc0e883f68183 0x55c35580c109e2 0x1eb401587af049e)))) (q (q (q (w 0x2ec09d81130002 0xff40d340018082 0xae11985cb1792 0xcda000c0010f65) (w 0x187a020c891085a 0xf9400781f914d6 0x1ee428c88dd08ba 0x29ac0d040bb8f76)) (q (w 0x173c0ae815903f2 0x38c2048bc907ca 0x1aac33680bb07f2 0x8f412787230e7a) (w 0x14fc3d680350466 0x1ed428c80410f5e 0x174a020c7bb0f72 0xc63ca80311b96))) (q (q (w 0x10241a385c90b72 0x1ccc21687b1018e 0x89439e86ed0e0a 0x57c12f8855045e) (w 0x14643d68233047a 0x1eec30887b90f6a 0x1040a1813d0efe 0x15a418a888e8083)) (q (w 0xf9c1ca81bd1992 0x22ac2e685cf0f62 0x56451a81a30b86 0x1eb408488fd0466) (w 0x8f439187b70a32 0x263412f87330e0a 0xd1a05dc7b504d6 0x23f41198957018e))))) (q (q (q (q (w 0x1ccc382824f0d56 0x10b41d287b104be 0x10405d814310aa 0x1ee43da87bb0a32) (w 0x10ec06640418f5a 0x30602080008177 0x31e6b08c090621 0x31c3d488b114e5)) (q (w 0x44e0b187b51736 0x64585810f0871 0xdf200cc5e908a2 0x4be3d88095812a) (w 0x1f9409785e90059 0x1eb41358113027a 0x23f4575402d8c22 0x1ed43d680190f62))) (q (q (w 0x66016825f0e66 0x5940c080ab05f9 0x1ec417685e908a2 0x1ebc1d083bf1816) (w 0x1edc0b187690032 0x57c36a87b90f6a 0x40608019805a 0x8f439e8016805b)) (q (w 0xfe2060c02d0157 0x1da408780e308c2 0x33dc1d0819d0306 0x1ebc28c875f072a) (w 0x1ee43da87bb0f6e 0x7cc0904113806a 0x1ea2098c035025f 0x1e5417380c7019e)))) (q (q (q (w 0x4c43de87b50526 0x1ef45a486ed0f5a 0x8f43a7824f0cda 0x4f409040c78f72) (w 0x1eb43de80c7019f 0x4c61488794818f 0xa209dc03503e6 0x10b422883ef0132)) (q (w 0x66c5088795069a 0x11cc15582c90412 0x80c1b482e10502 0x1da441683a103f2) (w 0x1ebc3bf87b9006a 0xba4239836a8053 0xa0c09d802905ce 0x4c2014c7bd0f6e))) (q (q (w 0x1ef43db8029027a 0x57c37686750f5a 0x1d3c391824f0cda 0x304014c0c7047a) (w 0x1ba016c001005a 0x36cc0cc81f90426 0x5543da83b9038a 0x401680b500df)) (q (w 0x43c56283f88183 0xbcc4e883c3017a 0x2f63da80350426 0x12cc0878ac50f61) (w 0x7e417983950786 0x2f43d48c090622 0x1b543d787b5011a 0x1ccc01540bd82be)))))) (q (q (q (q (w 0x8f412f86ab0e7a 0x1ed43de87bb049e 0x306060802b8f5a 0xbbc063c257021d) (w 0x4843d6413185ea 0xb54098813d0f7a 0x401680c10277 0x1ec404c88a2805b)) (q (w 0x284c4488055085a 0x1afa060c7ad006a 0x17b41f380e30432 0x117400787e482ab) (w 0x5543d8812b012a 0x1eb430880c104d6 0x3143de400f8f76 0x3e3dd87ad001e))) (q (q (w 0x2641d280d516d5 0x1dfc3d680350f62 0x1f9433087bd008a 0x3c0a1813d0f2a) (w 0x1eec3d6802d0002 0x1ea46b08268808b 0x112445083e68183 0x35650988910256)) (q (w 0x1e5406c84270255 0x35606a87bd0522 0xbb42788b47040d 0x38c1ca8cb7003a) (w 0x1ebc3db85ed07ce 0x1dfc13c824882ab 0x8cc57b822f0fca 0x55e3d8815f0dda)))) (q (q (w 0x8f43a780d502aa 0x57c376824f0cda 0x5563d687bb0f6e 0x112463782c901c1) (w 0xb5c0ce8d6d0256 0x1e5423981911b16 0xa4414483870f52 0x5543de849d09fa)) (w 0x1ee43d680d50f5e 0x57c37687b70f76 0x8f43a7824f0cda 0x70c26b131a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123157785010208),(1,1761313),(5,479159448174896393712337985498381757505568),(6,58830784421895),(7,614090803705735663965401514039),(9,7261360160768925175141195976376392),(10,1121523315909451977),(11,1693492015001370854),(12,76473745650164372164001847),(13,8892384608998661267502),(14,58829241442374),(15,98967791837337),(16,113648325319804159288877160),(18,1135035763319955535),(19,136904231477306),(20,76171514195260714870325303),(21,1135043460975771703),(22,126456319893536),(23,16980295867),(24,856730980968044776456758714423),(25,69823804979453879015399479),(26,183),(27,1135043453123387489),(31,102815948341393),(32,76473708756676224744898615),(33,623994626214575553197682155575),(34,9150666053675605483552),(35,623997346519053198421952430221),(36,132505111470253),(37,623994626325274096917018099884),(38,14027415695),(39,103372345069028729326846104),(40,9224286370945775779996),(41,1053956125547126926),(42,1058472921126330575),(43,69520835506133846121111594),(44,113809185431598),(45,37783101309046414865981457),(46,145657968840491532117740717651911742996490),(48,130302598029450),(50,7464550726651088202417856934846512),(51,68727597711447),(52,9335061429120135864353),(53,68727262289997),(55,76473708761182573487202359),(56,9298280538115193290861),(57,127008022585479),(58,132503030603822),(59,8634008573884255838254),(62,1058448727105191982),(66,16846266539),(67,1139543211977138336),(68,58491143595847221928545033975403126816),(69,132506252443801),(70,132506251952273),(72,972895731106496662),(73,6493907013966452818001),(74,126039851873274128054542362),(75,435806883542358030672054009992),(76,117659959230487),(78,8634112113238197329967),(79,5111761502069724527681245322559536),(80,9150593980686123450457),(82,7505118023857448101209412439826482),(84,76473192207307015183794383),(85,138555110064358),(89,529901812135089093925043077267),(90,9335137997465526419511),(91,9261387053816064991401),(92,995412079573180603),(93,66526292402201),(94,596758131813971349048380039223),(95,76472675473257231524511897),(96,91282754872015458261123216),(97,66498779238556251163148428),(98,1040400241519976503),(99,1135030815987859612),(100,136349643415649),(101,9335137995265429586092),(102,544983939262373913),(103,1013398435233488951),(105,8892123343589384847392),(106,63145348291000721827142345623756824631),(107,623997044324487282064853745838),(108,123708950945945),(110,1135030261869314080),(111,127008090284239),(112,614090803668842175817982410807),(113,123709487841425),(114,2039832),(115,137451504246830),(116,102815948431406),(117,12987052816778589241376),(118,9150593984534414336121),(119,139104395567159),(120,12987070831176561827872),(123,1058448728111824942),(125,123155772538913),(128,1085496168157929629),(132,13208413754460539248678),(133,94912114613803835848089655),(135,15101305032),(136,896306371543924375888534757391),(137,76171477301774766810341582),(138,9298217485518434066574),(139,15704121419),(141,9298244509318241452192),(143,1085496165607530656),(144,85770296057911),(147,1085494517682487497),(149,117657945710647),(150,8892366574258851537069),(151,75263934238189022236598327),(152,1135044011470102688),(153,14832812243),(155,1013430876330262673),(157,1121528813467418679),(160,123708548259985),(164,222104838832168),(165,8634112167667311665194),(171,626472621913308180181586239543),(173,9298240000219310465056),(175,428),(176,8486434621845811880075),(177,139104932864145),(180,916151800548438126794470178866),(181,128656685588506),(183,12987624843754615832608),(184,3579064712148986077210),(185,129205167022126),(186,76473782309405406984929305),(189,1108003719927611542),(192,1108004270019068102),(195,123709823844560),(196,9076838540035581362345),(199,9298239956231530414112),(201,1062220259160979273055004450848),(203,114363102478534),(204,114363102445710),(205,123709823844512),(207,37783396497502135961526304),(210,113652235457531251960594505),(211,206716307144808),(214,1657386792527724592),(215,113813011087502),(216,9335137998015013806219),(217,1630429516126609450),(219,137994279903255),(221,1135043461243609148),(222,1657386792527921232),(224,114363102478478),(225,1108004270019068054),(227,7933045819780329840787),(228,119305401016352),(233,623996742093032377857737351310),(234,139104932946151),(235,5111783788617615343604552839856278),(236,1711436585663037500),(239,1585320401323032608),(240,16980435131),(242,2048246),(244,5111788741284466863356222379516075),(246,8670983143871089336523),(248,16779108567),(249,1121520016166404253),(250,114363102093451),(251,8634089638678622494877),(253,74962293205220159091564751),(255,1085491220020125853),(261,16980558011),(263,1085495067505189033),(264,16779256039),(266,544997684231807009),(267,8892262988718240293009),(269,132503232192657),(271,130307229155533),(272,9298244509318174744777),(274,3691397142),(276,1085491219147604110),(278,1053956675907190982),(279,47832447205401),(280,132506252378321),(283,9335137997462640672942),(285,16510705851),(286,413),(288,9335065932723656450247),(289,7504754027470264956863247135424522),(290,9076770979995400331402),(291,1139543212648317134),(294,8121122904),(295,432),(299,1135030814645682332),(300,1121523315909517519),(301,123709354016928),(303,420),(306,7785340978),(307,123709823328401),(309,416),(310,102816082534545),(311,1135039062928728152),(312,1558314196385636378),(313,563012083009683516),(314,9298240006267967332527),(315,8855477611153751400601),(318,1121520016233332893),(325,74962293200719307437891782),(326,1053956125546889354),(327,424),(328,114860719424487788259008541),(329,14021083914122044071965),(333,481917599413035034),(342,563009332015751197),(343,1135043460572839968),(345,1747465378990456861),(346,563012083009773610),(351,53332220182560),(353,1080992560946405475),(354,609136323133309940654504599574),(355,9335165020162131189917),(356,12684951709),(357,139103724822715),(359,463901001410535466),(360,136904970133691),(361,16779256023),(362,16980582641),(364,58829241442318),(365,58830784872486),(366,53332488618016),(367,113813212414094),(369,85772108693537),(370,132506252288153),(371,1121520013012082833),(372,1121520017038639249),(376,8633913992795529773222),(381,481918149437308975),(389,1040455773166362759),(391,1040453024387555530),(392,463901001410535438),(393,1139513522277163178),(396,16846184635),(402,1135044011805515977),(407,871585959134056320822714048544),(408,1135035759427666013),(411,8121024600),(413,1121520016703504534),(414,68727597703255),(415,563016481458970721),(417,128656685629522),(420,121509860958346),(425,9298276029012705771609),(426,14020088505352482938909),(431,1711498163213279348),(432,1044962122311327951),(433,463901001343385614),(438,1080994218401693837),(441,6174687258),(444,1504246261309063238),(445,1504246261309063182),(446,6174728218),(449,58830449360938),(450,75264524642109966758838415),(451,59380809195562),(460,1139547607473242282),(461,12987052816778052313120),(462,4612194978516896579613),(470,9298240005718076948584),(484,139100771729562),(487,5010349451028598507975138146910350),(498,13577884581332616077360),(501,13577938677313427013680),(504,190221350682650),(509,72845455270018332964585564),(517,123709420740631),(518,12618608887587232473170),(519,1540279456911474710),(520,138553498140704),(521,16711393425),(522,1666468209958248498),(524,74660061745808503788404943),(525,132505983885488),(527,1139543212648317130),(529,1693492015001288817),(557,563008782595235866),(559,76473782548150619974631605),(561,59380809392170),(567,190221686226970),(568,190221015138330),(571,303),(575,1085462629361762350),(579,1824026575072108616),(584,136904231223329),(585,9335133468023953154219),(588,614091105974079552172769075408),(589,1040449725315334290),(590,131957099831405),(592,138553499295900),(594,941318849084227671),(595,941321049181347888),(597,12618009843415447429145),(598,14020088509751603503133),(600,871582331471045670604538036256),(610,138555109564503),(612,1540357530760888342),(613,136347831246935),(614,16912425048),(615,8892389116998886039767),(618,37480648475195075696345126),(637,9298240005718076661856),(644,15235342503),(664,8670987631525918793884),(665,1139543212648005808),(681,131955220553809),(695,842268247806033966),(704,113259563843727),(744,1666400588180938805),(757,1139543211977072800),(765,1008909682369298465),(799,1558374128293625882),(813,126447528566823),(819,3449143),(822,3547451),(827,9298244509318174343337),(828,13356577748428912345167),(834,3187043),(838,1409144),(840,17531121683048928624328710),(850,9150620988537844391975),(853,3547447),(858,8855473083357954695207),(859,13208332681418425950255),(860,8892344070006086434985),(865,8892344071655622312096),(866,224306009833544),(870,9224218816400468443279),(871,9150666050929377345680),(872,1121528813870252205),(874,3514703),(877,128104447197230),(880,3514711),(884,106390084357094681826557981),(886,3514715),(887,842270997390508185),(892,3514721),(903,198465338834984),(907,3481963),(911,8389599320),(917,1139548160517701813),(921,3449203),(933,623996742093032377856596476104),(937,102816149667993),(941,9298244509318241452204),(951,1080987069696835665),(963,1396172513293557807),(972,1139543212648358057),(998,139105000104109),(1003,1558374127755821082),(1010,10469466139),(1020,96218878574749),(1032,16174686254),(1033,1062978719843836079),(1043,9150666047626010296409),(1044,783720353071489158),(1046,4612194984014454849553),(1059,3481959),(1062,136901815525536),(1067,132503701790865),(1069,96768432914478),(1073,563013732679901276),(1075,12987070831177165439005),(1076,76171551088751611135631530),(1080,132506722082992),(1084,1139543212648366288),(1088,1711436585662947388),(1090,12684861564),(1093,1612416773058781282),(1095,3099395317540793450536),(1102,1409177),(1103,3481903),(1106,3449175),(1111,8855473062466562695215),(1112,139099966382240),(1113,136345952133207),(1118,62266173752290751940788358),(1121,137455464095959),(1122,8892371099300633370793),(1124,139100771664026),(1125,842269349062525062),(1127,9335137998013403193519),(1131,137455464095951),(1140,1126029110868287563),(1143,1666395639640449079),(1146,9150693078025170075814),(1147,8486322025807343861928),(1149,13208413754460270542886),(1150,15704318051),(1153,9150670557827942449320),(1155,132506923262127),(1156,138553498763357),(1157,8892371093803075444872),(1164,11879653422),(1165,136351657074840),(1170,932341341542989970),(1172,188022327394326),(1174,8597218666330316988586),(1176,137451504312474),(1177,135802236870810),(1179,609136323133386549133479100584),(1180,1058448728716075162),(1181,1918659564040838266886),(1182,32340684347767820887670790),(1184,1126029113016270957),(1186,16913465461),(1187,8670816494189987397802),(1188,123709823770777),(1190,132503030800430),(1194,139100771705005),(1196,93469629595694),(1197,9335178530961013178536),(1198,132505379938511),(1202,1126029114626760843),(1203,1126029114626883693),(1206,96768433111086),(1207,1139543212648317098),(1213,72846525437937515333279914),(1217,103915594293390),(1218,96218677321870),(1223,103365838373009),(1229,9335178537559492665549),(1230,1085491220020134095),(1231,1058448727910498350),(1240,128656552321179),(1241,123709622509772),(1242,76473450479738445626982561),(1243,75264524642109967228846280),(1249,1693422187488927769),(1250,14832787611),(1252,1914056233065988110),(1267,132503030833198),(1271,1139543212648169641),(1274,13356005721448725102666),(1289,139103322103961),(1305,139100771729578),(1310,116010692018355),(1312,9076838540037728886919),(1317,68727597793372),(1321,1126002723126485146),(1323,1040455773166624934),(1327,1040445325121503367),(1336,16711581868),(1337,2039980),(1342,76171551088751611135893706),(1344,792729753094414482),(1347,1139540460647653546),(1348,111230473644551600941629537),(1349,12684984488),(1351,12618009843414642122777),(1359,14020088512500718198876),(1360,623997346555942186269285941423),(1365,132506990485703),(1367,132506722107537),(1369,103916064104594),(1370,9224214310052061986962),(1377,129205167038618),(1384,74357498236005666428141736),(1389,12322906970383876218897),(1395,1139539913106481325),(1398,9224218816401273946282),(1399,9150666051479267893455),(1403,1558374127755780122),(1407,132502963200081),(1408,103366174007456),(1410,8892344074404871397580),(1412,563003285104230429),(1417,1139544862318485724),(1420,139100905898152),(1423,13208413748962376736809),(1424,1139548161054572701),(1429,1139513520800604305),(1432,9298244509318241714379),(1435,15975961310911032279054),(1442,1040449725315375251),(1443,74962477695182193261486278),(1446,1085494515534741673),(1447,626472622134709627167821955244),(1449,12322934001327489499150),(1452,13208949749344904732793),(1454,1013428127618662560),(1455,12987016787981905813536),(1456,123155772473377),(1462,103366106898592),(1474,1126002723327918234),(1476,9113741038131101425834),(1477,1058449279075868826),(1478,74660061741312600339505294),(1481,8486322025257252274310),(1485,1139547610023583904),(1487,8670987641421523443850),(1490,1085496717980688557),(1491,932341891634348177),(1492,1040428282691272873),(1493,12685107368),(1494,1126003273486385299),(1498,134702389682322),(1499,16913268829),(1504,72846488427326089379152024),(1505,98416425255046),(1506,9224214310052397531275),(1508,170428262178854),(1510,1711436585998188573),(1517,614092617278932527195276755086),(1518,10805780576),(1521,76171182131347188388020378),(1522,1108012517093924999),(1525,8486511180284925698087),(1535,1049465171377447046),(1536,1139545961427378383),(1538,1126029114627170474),(1539,79170139185167),(1540,113259361722383),(1547,56826413423925238221193362),(1548,9224218816400871252138),(1553,74357461319992925412966534),(1554,137451504312490),(1555,11745444009),(1560,9150287705671201398812),(1568,123709823770769),(1574,56826413423925238221193367),(1575,76473561182725831608721580),(1576,1139542659670909103),(1577,6899879516919020281999),(1587,76473782561672416254722220),(1588,623994626140594960057253593254),(1590,9076838540035648512135),(1593,132503232192687),(1606,16711516328),(1609,916151800548483178192161341490),(1615,1139548157295566941),(1621,9150548930945954291766),(1624,1117015867252736089),(1633,16174710961),(1634,1085491219280551951),(1658,10805313552),(1659,88518270001231),(1670,113811198722191),(1679,1035945026109628550),(1683,10470252679),(1684,85772310077578),(1685,8892272009660383592600),(1687,927826745054322822),(1689,9335169523759611076788),(1695,1135039055613829232),(1699,1139544861982556347),(1703,10470006877),(1705,102814874558598),(1708,1126003273486483626),(1709,76473708756678421285134508),(1710,74962477695182193261469903),(1712,131951059410991),(1717,1085497267669557417),(1718,127005338452137),(1719,126457662332999),(1720,15033934011),(1725,130304208887976),(1733,11745337497),(1738,12013895848),(1746,1693419988130340967),(1752,1842038775900110888),(1754,139104865837229),(1756,1085495068646301872),(1764,9335178533710866120880),(1773,1666400589724704818),(1782,563016480385064992),(1783,96768164479022),(1785,1121528813870096557),(1786,932341341542989959),(1791,83568722632727),(1804,8265136755452319170704),(1806,1135039612953878697),(1808,1630361895893065770),(1813,170436315242534),(1824,13208350699117684908079),(1828,15975961310911032246286),(1829,103365905424529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501643 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac2f684f11ab9 0x2d1c0c041558f76 0xbb41e884f10bda 0x33dc1bc84710256) (w 0x1f940aa87af022e 0x1bb40708143027a 0x1eec022815f0daa 0xb400087ad0f72)) (q (w 0x1ee03d87a8808b 0x20a20aac16d0f51 0x76c0da415983b6 0x5b60d587a882cb) (w 0x2020bbc1ef0f51 0x1e43d4408183b6 0x5fe0f587a880f3 0x1ea20b3c1670f51))) (q (q (w 0x8143d44181841a 0x6764c187a88307 0x2b420d0c9850f51 0x2e243d441a383b6) (w 0x6d65c687a88357 0x1ea20e2cb930f51 0x2f143d441d1974e 0x7be5d487a883d7)) (q (w 0x1ea2101cc510f51 0x31a43d442059832 0x82663987a8840f 0x1ea2106ca810f51) (w 0x2e7c3d44213984e 0x92662987a88433 0x1ea2134cd0d0f51 0x1fe43d442899bea)))) (q (q (q (w 0xbbe45887a885af 0x1ea206bc1db01ad 0x263c3d442f38bf6 0xbf618587a885eb) (w 0x1ea2180c92d0f51 0x2e2c3d443038a62 0xc3649c87a88617 0x1ea2136c26d0f51)) (q (w 0x22f43d44315920e 0xc7640987a88637 0x1ea218fc8f70f51 0x233c3d443219542) (w 0xca624987a88647 0x1ea2195cb4d0f51 0x24943d4432d94be 0x6260c487a8866b))) (q (q (w 0x1ea21a0c1db126d 0x31b43d44345918a 0x5860b087a8868f 0x1ea213ac2750f51) (w 0x25543d44115822a 0x8de0ed8236869b 0x1ea21a7c97b0f51 0x7c3d443519196)) (q (w 0xd5e5ed87a8803f 0x1ea2085c10b0f51 0x4b43d4435b9482 0x7a60f487a8825b) (w 0x1ea208fc11f0f51 0x362c3d442f185e2 0x9e01387a886cb 0x1ea2107c20f0f51))))) (q (q (q (q (w 0x76c03843699ada 0x85e10b87a880e3 0x3020fbc1f70f51 0xc3d840c183b6) (w 0x1ed410a87b883b7 0x85600087b30f76 0x18e21b5c94511dd 0x17243f2888500d2)) (q (w 0x1ecc0ed88ef012a 0x1ccc13586110c32 0x1e1c1b2409584be 0x76c1ec84ab0efe) (w 0x1eb404a87bd0242 0x229412786ab0f6a 0x25600087b304be 0x1edc3d680b50085))) (q (q (w 0x10e3d98095042a 0x27409480770921 0x43d680950f6e 0x2a3c07240778086) (w 0x229402180771ade 0x40ed87b304be 0x37fc177889c8087 0x10d438f82250f7a)) (q (w 0x1de11981db0252 0x29cc07d82cd05e5 0x1ecc03b87bb0506 0x1dfa03bc0010f5a) (w 0x76c6da822f113a 0x2563d682330002 0x2543de833d03b5 0x2563d980010f76)))) (q (q (q (w 0x3fc07e87330485 0xf641b9825f044a 0x76c04a81d5176e 0x8cc29f84f30002) (w 0xdb2021c0430f5a 0x18f41708cc3039e 0x1a42e480bf0246 0x4343ca836b04ca)) (q (w 0xbec07c877f0556 0x4a4119829b019a 0x10d412f87330f6e 0x1eb40ed87b30f76) (w 0x10e000804300ee 0x8cc11282831bfd 0x10c00087ad03b6 0x2c82000c0350f56))) (q (q (w 0x1bb43088031092e 0x4bc1b5403182be 0xf642e480310f7a 0x1eb402a87b111de) (w 0x412f8733006a 0x2641124031805a 0xcc095404384b2 0x13c411980430f76)) (q (w 0xd52019c0351426 0x1e5411e84850e9e 0xd4022849d03e6 0xc43d680330f7a) (w 0xa42021c001005a 0x1e543a786ed0cda 0x40411e815f049e 0x1edc01987bd0086)))))) (q (q (q (q (q (w 0x401680310f5a 0x17ac00780408063 0xc409480011736 0xdac0f987948067) (w 0x1bb433687330526 0x57c127825f0e9e 0x1eb401987bd047a 0xc40ed8001006a)) (q (w 0x17ac07080408067 0x1eea021c0011736 0xa4406a879503e6 0x1eb43db80430f7a) (w 0x1bb411e874f0252 0xcc127866d02be 0xc60188001006a 0xce000806f0081))) (q (q (w 0x40228129001d 0x2944da895a801f 0x1ccc00785770f32 0xcc1198db504be) (w 0x1eb401880010c22 0x2ac09480bc801f 0x3143dd8001005a 0xc43dd800f0f7a)) (q (w 0x84400c400f8f5a 0x3c000861105aa 0xa609d80288067 0x43c0cd8451009d) (w 0xa0c090827d064a 0x57c37087ad006a 0xcc01485e70f7a 0x1ef4067800f0002)))) (q (q (q (w 0x3e3d680010066 0x2014c81112d9 0x3bc06540338082 0xb400180310066) (w 0x4a4070402b8056 0x2b6a016c001008a 0xb401540338742 0x21c0ab402d801e)) (q (w 0x3c3d6802d0002 0x204417840418062 0x1f945e4829b02a6 0x1eb43db8041027a) (w 0x4007824f0d56 0x22a020c02d01de 0x40168221021e 0x10e015800f0082))) (q (q (w 0xa4409581ff0f29 0x1edc3dd87bd021e 0x57c376823d0e9e 0x1eb4021824f0cda) (w 0x4007802d0442 0x302015c0410056 0xb6018800f08ee 0x6dc0fb87e508e1)) (q (w 0x54c1f2826303f2 0xbb428685150a2e 0x1c8c00e86ed0d56 0x8cc08b815f049e) (w 0xb410884f1047a 0x1ebc3dc87690742 0x3c01887ad0f6e 0x6401585e70002))))) (q (q (q (q (w 0x66015800102c6 0x16c14082d71919 0xab43ca82e70ed2 0x12743dc87b7022e) (w 0x7e4085401d8f7a 0x93c41686ab0cda 0xac43dc87bd00b6 0x7409e8cf50f2a)) (q (w 0x1eb43db87af0f7a 0x640078031097a 0x409d802b0002 0x121413940018056) (w 0xd400087aa801f 0x21e423984a48003 0xcdc2e485171626 0x1eca00cc435049a))) (q (q (w 0x1d410b401d82b6 0x10d400c84cc8057 0xb0c40440198f66 0xc63878524805b) (w 0x223a020cb310381 0x43c13340438ad6 0xa1c00040458282 0xaf40748d5a809f)) (q (w 0x2ed4627405b8002 0x16c1898a33175a 0x206202dc001057a 0x1ef2034c80b056a) (w 0xe743f3406f856a 0x1ee40378077901a 0x1a60348814810f 0x2563fe84fb08c5)))) (q (q (q (w 0x25b402c81f900c9 0x196084815312b2 0x8f439185191511 0x10f4021407780ee) (w 0x219c58f822b095a 0x324c69f80f10736 0x1fac4048817005a 0x1d3c37980770f9e)) (q (w 0x1ccc1478847047a 0xe64000402d84be 0x1de04a87fe8087 0x204ac2390001) (w 0xb04000409d856e 0x2ae30a8000814b 0x205ac1a90001 0x41400040bd82e6))) (q (q (w 0x30614f8000817f 0x2062c2bb0001 0xa8c00040cb8206 0x33e1538000819b) (w 0x206ac2a50001 0xaa400040e18c26 0x3c6150800081df 0x2074c0e90001)) (q (w 0xaf400040fd82da 0x40615c800081ff 0x2081c29d0001 0xa5c0004105852a) (w 0x43614c80008217 0x2090c9330001 0x82c00040b98172 0x4be56180008247))))))) (q (q (q (q (q (q (w 0x209dcae70001 0xb1c00041418476 0x58e5d6800082af 0x20b6cbe30001) (w 0x2324000417383d6 0x6a602786908337 0x20dbc2030001 0x81c00041cf840a)) (q (w 0x7ae626800083ab 0x20fbcc170001 0x267c00041ff8432 0x81649880008407) (w 0x2103cc250001 0x351c000420b8492 0x1460288000842b 0x210bcbab0001))) (q (q (w 0x2d3c00042199a66 0x8ce6b88000845f 0x211cca330001 0x354c000423b8ade) (w 0xfe01f80008487 0x2124cd590001 0xc0c000426595da 0x9ae185800084cf)) (q (w 0x2139c30d0001 0x2dc00042878596 0xa465438000816f 0x2136c26d0001) (w 0xc54000429394a6 0xa5e18e8000852b 0x214cc3210001 0x3dc000429b8646)))) (q (q (q (w 0xa76194800081ef 0x2073c0e70001 0x2ad4000429f85a2 0xa8e5d280008543) (w 0x2152c3130001 0x215c00042a78d9a 0xab63a980008553 0x2158c9470001)) (q (w 0xf2400042b78dde 0x6e00d80008573 0x20b0c1610001 0x454000427584ea) (w 0xbe0178000822b 0x215dc34d0001 0x2e140004237846e 0x176027805c857b))) (q (q (w 0x2160cd5b0001 0x4b400042c386a2 0xb1e5958000825b 0x9a08fc11f0001) (w 0x7840004027809e 0x78618c8000809f 0x203ec07d0001 0x6840a840018362)) (q (w 0x1ec4459840c8343 0x17cc0e386ce8363 0x1641c48a3d03ca 0x9cc2b082bd0542) (w 0x13bc05e8c0500fa 0x25411741c781c2 0x8c146422f820a 0x3840e3805a8047))))) (q (q (q (q (w 0xb2e5da8c66838f 0x6ce3db81b30f5d 0x5cc0e381ff00b5 0xd4a0e3c4ef01c2) (w 0x227441380a1056a 0x1edc0c8806904de 0x1a6277827501d2 0x1a2050c33f1019)) (q (w 0x3884406426f838e 0x324c0b483870aca 0x97c399828f0e2e 0x4d409c832e82d3) (w 0xadc136832e856b 0x21c3ca8169044e 0x13bc13a823d0de6 0x5a61ec81b0810f))) (q (q (w 0x21c0d8c00303b6 0x1dc0af86e10f6e 0x64413784ef04ea 0x1940504077838e) (w 0x89c15580f080cb 0x34fc64988171102 0x9d43db87b300ca 0x97c39987bb09de)) (q (w 0x1c8c3a7828f108e 0x7e404f4087847a 0x3c417082f5044e 0xb43ca80c5056a) (w 0x13bc13a823d0de6 0x1edc3d981b10f76 0x13bc13a815f0dc2 0xb60e38077010e)))) (q (q (q (w 0x2f401680c100b5 0x6dc132406980d2 0x2ac277827501fe 0x16e070805a80ef) (w 0x1edc02d80650f71 0x211c11e87230f76 0x1960348077051e 0x1a6055896503fd)) (q (w 0x13bc034805b02b5 0x332016c02d00ca 0x5a202dc1630596 0xc0ed815f0dc2) (w 0xb63d98065005a 0x196034817303fd 0xb2043c0e914e5 0x13bc13a402d804e))) (q (q (w 0x27ba04fc0bd0086 0xa440a881a1009a 0x28605e85770536 0x204408a804d0b69) (w 0x156c2b08115869e 0x28405e80ab09de 0x192050c02d025a 0x1ed2032c0ab09de)) (q (w 0x73c2b1819108c6 0x204407f87b71b92 0x56e01680e10142 0x5a609683010eb5) (w 0x56c016801b0f79 0x4a408f402d8142 0x56e12880f08143 0x6620b9c0590475)))))) (q (q (q (q (q (w 0x10627580411116 0xab2016c0350059 0x7b42f941b18286 0x6de3198c01030e) (w 0x8240e3c3011b71 0xaf402681b704ea 0x1f41358561052e 0x13bc05580bd00ca)) (q (w 0xee40c6820e809b 0xae404a829d02a2 0x8b203ec02d01d2 0xee44cd8b050482) (w 0xc1c02941b781c2 0x17cc03e82c300f6 0xb4070804d11ae 0x7b611782b880fb))) (q (q (w 0x8240488d1f0d71 0x2540588bc302a2 0x266c2f989b30572 0x13416181ed0246) (w 0x38407e80e9005a 0x158c0a587b683db 0xae45598bb5042a 0x13403e81ed000a)) (q (w 0x1eda03ec191005a 0x1be3dc87b500de 0xb4026807d0322 0x1ec404c89288297) (w 0x230c20c821e83db 0x16cc5ff80850b22 0x1ec0bb817f03aa 0x52c1dc81d30516)))) (q (q (q (w 0x1f4074802d009a 0x52e125823e80fb 0x75614787170365 0xb4026819100fa) (w 0x211c5ac896c80fb 0x82c00441ff851e 0x7fe0b081c503fe 0x1ec011c0230511)) (q (w 0x66c089816103fe 0xb4026807d0f76 0x5a640881688227 0x1f408981ff8336) (w 0xe1a026c02d009a 0x1edc3de87af093a 0x43407482c080fb 0x64403780bd009a))) (q (q (w 0xc1c0cc4113817a 0x106c3a5420f80f6 0x74c17f899d02fe 0x17cc0db828b0832) (w 0xb408981e50772 0x75402680c1017a 0x242089c191017a 0x271408c83891a52)) (q (w 0x83c26781fb038a 0xee41a785f316ba 0x301414b807703ca 0x13bc01680ab0ac2) (w 0xc1c146407782c2 0x58a048c161038a 0x24403d800901fe 0x58407088d70be6))))) (q (q (q (q (w 0x58401181c48123 0x19c23e80128047 0x146454f806b034a 0x1ef44a287b911fa) (w 0x211c04887b50f6e 0x8f4147873d0e9e 0x17ca009c7bb06e2 0x5a40168123036e)) (q (w 0x13401680770026 0x38402d40138226 0x44c15d80ff00b7 0x1cf400b801300ca) (w 0x82418d4017847a 0x12643958d27078e 0x38409185f302ae 0x1bb43eb8473005a))) (q (q (w 0x15142b180f902be 0x1ed447e87af022e 0x1943db828f0e2e 0x12641ca82d880cf) (w 0x17401c8067004a 0xf541ee8563037e 0x11c42a2847306b2 0x45c0d987d711fa)) (q (w 0x5c3da87b70f5e 0x57c14786ed0e2e 0xb4089801300ca 0x452009c04d01f2) (w 0x27c2b082970336 0x13bc00980ab017a 0x960438012802f 0x9a41058281063d)))) (q (q (q (w 0x23f433c40238046 0x8c01cc7b50f5e 0x66c0ff828f0e2e 0x5e0098017004a) (w 0x71a011c12d14e5 0xb404f80691022 0x1e5413887b0809b 0x34a4057833b0f7a)) (q (w 0xb40b081f3020e 0x57c376804301f2 0xe40098017004a 0x134021828f0e2e) (w 0x4c00b84ef004a 0xb8a009c0130046 0xce419840178506 0x542011c37d07e2))) (q (q (w 0x4a012c0a50426 0x9e40f64013806a 0xd5c176816702a2 0x13c457780e900a6) (w 0xb40bb88f4805b 0x6ea016c0d50c86 0x1b84016804f0556 0x4c13984f102be)) (q (w 0x1b6c29e402d8f72 0x1ec0cc8511064e 0x1f201cc1550612 0xb4021c191009e) (w 0x85a016c01304e6 0x3c432181e10312 0xb6009802d01de 0x74444e80c90111)))))))) (q (q (q (q (q (q (q (w 0x13c07481671232 0x2f43d984f115de 0x1341028150809b 0x4c016810301d2) (w 0x892026c15f0df2 0x89c0268b6d0816 0x4c577802d020a 0x1f4a026c0bd09e2)) (q (w 0x13439987d11bb6 0x13c016822704be 0x13c40098aef0f62 0x10c009404d817a) (w 0x2db2021c0bd009a 0xb40218129020a 0x13615e81508087 0x54202ec0ab025e))) (q (q (w 0x4c1b482bd01ce 0x19e21a818e80cb 0xb82035c14b0059 0x60c48d806717ba) (w 0x1ac04a815102e6 0x13c43dd8aef0f62 0x4c027836900ba 0xb402180650216)) (q (w 0x77c15a890880bb 0x50c72587b30ede 0x5440c1891b05c2 0x57c37c814b012a) (w 0x194016810b00ba 0x10c009804f06d2 0xb840c18d9480bb 0x194085805d0252)))) (q (q (q (w 0x10c016801306d2 0x10e28381e4805b 0xa94026405d92da 0x4cc059404d81c2) (w 0xd2c02f80c3061e 0xac5e083b112ba 0x3f407480bd0026 0x37202fc0d5010a)) (q (w 0x19e1ca83c70552 0xf2c70c83670249 0x984655406b828e 0x93c37086ab081e) (w 0xf4420587b102be 0x136c26e8403048a 0x54c282806b0462 0x17c03385811bde))) (q (q (w 0x2142d983470586 0x14a412a82530242 0x1d6c13c824b01aa 0x47c4088151042e) (w 0xb4009804f1c3a 0x2f427880fd01d2 0x14440da819880bf 0x554184807b06b6)) (q (w 0x295c0bb805280cf 0x19da029c0bd060a 0x28402f406b929a 0x19202fc02d017a) (w 0x3c2032c05f0156 0x4c016832b042e 0x124175407780be 0x1604201890b12ba))))) (q (q (q (q (w 0x7c72580f50942 0x178414280f30286 0x216c05880a302a2 0x20440a582170496) (w 0xb4195804d023e 0x1dc032805f0026 0xb60278012803f 0x1263de848506f9)) (q (w 0x32c026c02d0f2a 0x2bbc3d880390586 0x3e405e84f10026 0x7c40094039803e) (w 0x18fc02fc01f0182 0x3e401c815f0dda 0x117a01cc0bd003e 0xee41a580a9024e))) (q (q (w 0x10d40b840659336 0x1eec3ca87b307b2 0x43407e80f900ca 0x3a41a281510182) (w 0xb0c06580530f62 0xe405e84f100ce 0x12a029c01f0026 0xa642d981470a02)) (q (w 0x20440f282791a56 0x32c0298013023e 0xd1403381510586 0x30407480130056) (w 0xe405e84f1003e 0xa1c0b587b08057 0x2f400f80f90026 0x3b43de404b8056)))) (q (q (q (w 0x1d1a029c11f027a 0x32c401089090326 0x349c3d5807f028a 0x145c2818def00a6) (w 0x20440f282790532 0x7c06080fd023e 0x4c01c806b02a2 0x17c3d887bb01d2)) (q (w 0x28405e802b0096 0x6ba010c0bd0072 0xa9c02883350a12 0xae055826702c6) (w 0x90c01582a50049 0x8400f8013065a 0x7341b48a8a804b 0x2ac434850712da))) (q (q (w 0x90c015802503ca 0x8400f8013065a 0x34bc07b40258156 0x80a01cc1ef0302) (w 0x12e15380438086 0x5ea028c0e71515 0x142029c0a7015e 0x8401280390156)) (q (w 0x90c0258013003e 0x1a405580210026 0x332012c01f004a 0x1ec402780c5098a) (w 0x554693895900e6 0x7c00980ab004a 0xcb400440258042 0x13401cc0cb017e)))))) (q (q (q (q (q (w 0x3e40098aef0f62 0x942788021003e 0xbf412187948097 0x2bdc3de87b108b6) (w 0x1bb401687b70f5e 0x94278804b02be 0x9600f80f90026 0xaa01cc0390025)) (q (w 0xcac00f8039042e 0xae0098021004a 0xac03480ab00b9 0xe6009801f0042) (w 0xe403a8d2f0085 0x7c01580690156 0xa2015c0250026 0x84012802b02aa))) (q (q (w 0x2c640e740298026 0x7d4004402b81c2 0x29414881630b56 0x384152802b0412) (w 0xae009832d0656 0x6c24283b907f5 0x90c3de89450f2a 0xac009832d0052)) (q (w 0x7c01080250f76 0x2aba00dc0251022 0x2012015c11f011e 0x21c438f80d31366) (w 0x14c0e18505085a 0x2bc053896d0bda 0xb1201cc013041a 0x6ac28280991962)))) (q (q (q (w 0x47c015813f028a 0xe442d87bb12da 0x8343dd85810f56 0x8400f801310b6) (w 0x6c01484f1004a 0x6e0128811005a 0x4a40128295023d 0x21c00dc0350036)) (q (w 0x860708210803f 0x36a012c0490f61 0x22014c49b04ee 0x7dc0a8819d00f2) (w 0x78400d85e70312 0x26009801f0542 0x22015c24b01e1 0x6a004c01b04f6))) (q (q (w 0xeb2016c013053e 0x8412c83610a2e 0x5cc27880130036 0x10e013801a8073) (w 0x6c404c82250f55 0x60c10b80f1044e 0x6240a880390086 0x6c2f3802d09e2)) (q (w 0x56a01cc01f0026 0x7c0048039012a 0x6c010801c8013 0x54201cc0090026) (w 0x179c27881890202 0xcea021c01b0026 0x10c07881eb147a 0xb400f801b0072))))) (q (q (q (q (w 0x54408080f08073 0x179c01684f10312 0x10e00f80130036 0x1f457b803d0351) (w 0x8fc131809b01a2 0x5440dc8043044e 0x1aac3d88c2302a6 0x57c12780390dda)) (q (w 0xb427881890f56 0x4c00d80210bce 0xaa004c009003e 0x2600f800904a2) (w 0x2d14014402b8486 0xa401287948053 0x8401684f10056 0x2407c80130036))) (q (q (w 0x1e5424287d6804b 0x90c0af86ed0f7a 0x3e40098021005a 0x2600d8009004a) (w 0x25645f281e103c9 0x682012c5e702aa 0x5a014c17300b2 0x6c014802703e6)) (q (w 0xb2471580f0804f 0x93c35581530f56 0x4a401f80168053 0x9c61181510052) (w 0x179c14f84f10312 0x7c01280090006 0x1eba00bc0130036 0x57c37682430046)))) (q (q (q (w 0x5c07c802d004e 0x9400481db0042 0x9ec009801b003e 0x29c10640098036) (w 0xe144db81d703d6 0x37cc4f3847f064a 0x7a405b81510da2 0x179c0f2802109e2)) (q (w 0x29ca009c013053e 0x6c0048013029e 0x11ec6184009806a 0x69a009c2dd057e) (w 0x7f42cd86c51b62 0x1a941f483a30752 0x78c0f382eb0d6a 0x7040cb806305fe))) (q (q (w 0x4e43d98013072a 0x5e4017800304fe 0xa3c44f823d0e7a 0x5641e740178012) (w 0xbc0c88009002e 0x14643bc40178246 0x6b40de8201115e 0x5140ac81c1072a)) (q (w 0x1c8c00280170f72 0x24a00bc009047a 0x1ecc03080130316 0xc13f8139043a) (w 0x358402b4013805e 0x6c0a280128037 0x15442be80170102 0x158c6bd81cb02ca))))))) (q (q (q (q (q (q (w 0x3fc0c880090432 0x8fc1698007000a 0xae401780ff16da 0x2f343dd401381c2) (w 0x1d3c00fc7bd002f 0x3543ca82ab047a 0x8fc00980ab0526 0x86009819100de)) (q (w 0x96c53e835d0171 0x8cc0a283bb026e 0x2c02011c4ef0156 0x3ec0b740258272) (w 0x57c37c80251212 0x9e05a815104fe 0x354013814516d9 0x1e52011c0ab0046))) (q (q (w 0x1d3c15580c5003e 0x4d4157401f847a 0x2faa014c11d0252 0x2424258825d0016) (w 0x57c37c802916c2 0x354113825f0cce 0x3694276400b8156 0x172c2e182b30d0a)) (q (w 0x1e543de87bb002e 0x2c3dc8b6d027a 0x7c06a82270146 0x1d3c3998023008e) (w 0x5e411e825f0e7a 0x14fc05580b502a2 0x24010806f09de 0x92005c0130322)))) (q (q (q (w 0x5e0c8801b018a 0x8cc0a2818b012d 0x87400280070102 0x64400d80b502a2) (w 0x240058021002e 0x644013801a800b 0x5c0a28b00802f 0x4c005801b000a)) (q (w 0x64403780090322 0x2d453840058026 0x644009806f000a 0x66c277816c800b) (w 0x199c32d825c8017 0x3c411387ab04be 0x1e5400787b68027 0x1ee406287bd0556))) (q (q (w 0x140cd800b0026 0x8ac12e40058012 0x14cc00381648017 0x3fc3e68cc3047e) (w 0x14070819b0572 0xd7c06740078012 0x8a2007c0ab0ab6 0x67c3d98d6b0aa2)) (q (w 0x4e3de853f0b2a 0x1ecc67a8cc50d85 0x3024041827f0192 0x6441b180630026) (w 0x54411e874f001e 0x25143dd87bd1986 0x5042f987b50f56 0x13bc15180070012))))) (q (q (q (q (w 0xec49d400f800a 0x118c1c1800d0ad6 0x44130400d86c6 0x8d4006893d0023) (w 0x2c7c35b85c30016 0x1edc3de88fd02ba 0x211c3da89450f76 0x97c3998667051e)) (q (w 0x3c3d5800b8012 0x3314208400d800e 0x29c2009c395001f 0x3427780178546) (w 0x654018401b800a 0x7e188836302fa 0xa3c42380130081 0x18c3da87b70012))) (q (q (w 0x158c00785b68027 0x86c1bb83750a8a 0x7c0098c090f5e 0x1adc28b83170ba2) (w 0x1edc3de88fd1c82 0x211c38b87330f6a 0x2400d828f04be 0x342fa80070b2a)) (q (w 0x502003c7ab000a 0x54414080030be6 0x46a006c4ef0546 0x390428b802f1986) (w 0xa3c423800d0f6e 0x4a400187ab0f6a 0x160028009000e 0xa3a003c0ab040a)))) (q (q (q (w 0x9ec002400d9392 0x812003c0070016 0x1eac002800701c2 0xb3c0c88206800b) (w 0x61a003c0090156 0x1ecc239842d198a 0x25140648a4b049a 0x6441b187bd0f76)) (q (w 0x240c12482790ac6 0x1ed400381f904f6 0x2740a680ab0012 0x36e43d940078f56) (w 0xa0413f818d0192 0x1b467a400b9986 0x64413f83630192 0x3e3d582b105c2))) (q (q (w 0xaac086896703b1 0x1ebc00b8945001e 0x54466187bd0016 0x243da823d0e9e) (w 0x2ac00382a3000a 0x9ec211400789de 0x1c11e873d0f72 0x2ac43482b08017)) (q (w 0x5441408422801f 0x8f439e87b9016a 0x13bc003800b001e 0x664031800c800f) (w 0x7e4175895d1556 0x14cc1ae834907fe 0x644086863b042a 0x25bc2bb8001083e)))))) (q (q (q (q (q (w 0x605584ef0012 0x8e2005c13f058d 0x3e0f381910296 0xd8c007819102c5) (w 0x11ba007c0ff02ba 0xe5419981bd193e 0x23ec1768199035e 0xb4c3dc87bb0a32)) (q (w 0x2ac00280f90002 0x57c37680ff005e 0xa3c423823d0e46 0x33d407140018f6a) (w 0x542009c0830f66 0x11cc13d82810276 0x4c0ba8b5f0f76 0x2c3bf82470f72))) (q (q (w 0x18c0008c090f5e 0xa3c37c889f001e 0x57405584ef02be 0x3fc01780090f6a) (w 0x24f2000c7ab000e 0x2c7c2e18007846a 0x17441b1801f0b96 0xb6c18b825f0e66)) (q (w 0xa3c4238e4102ba 0x97c33380110017 0x3e2ca815d05b6 0x18c0d782df1361) (w 0xbb43de88fd001e 0x3e0ae87b705b6 0x26417c800704c5 0x1e0ae82db0f62)))) (q (q (q (w 0x1c009848703bd 0xc44724859b0506 0x199c0af86f9049e 0x4243dd82db062e) (w 0x1bc0ca814902ba 0x1ccc3de88fd0ba2 0x39043dc851b04be 0x414788470f6e)) (q (w 0xe32003c0090f6a 0x1c03181dd094e 0x1ee403789f50666 0xa3c38b8005001e) (w 0xb6c17687bd11fa 0x1ed40ae80010f6e 0x2c243ca400f8012 0x301c1ba80130552))) (q (q (w 0xb6c17b85950016 0x1a005c00902ba 0x1ec400587b90222 0x1c5c00787af1ade) (w 0xb6c3de88fd051e 0x1ed40ae80010f6e 0x2b40a540078012 0x135416d400b846e)) (q (w 0x3fc152805a801f 0x57400781910016 0x1c30c87b50f6e 0x1eac0008009000a) (w 0x3aa002c04f0003 0x64447440078aa6 0x2cdc1d0837b035a 0x1ee405587691ac2))))) (q (q (q (q (w 0x1144e1877e8017 0x7c43d8800b001f 0x1cf414f87bb003a 0x57c11e86d50e46) (w 0x243de87af049e 0x2e00080ab000a 0x43a008c29f0001 0x6400bc08b05ca)) (q (w 0x7c43d880bb0efe 0x400580110f76 0x4c3d8400b8156 0x1eec00e84bd001e) (w 0x8f439e8c09053e 0x400287bd0012 0x6e00787b28033 0x7c43ca87b10dd2))) (q (q (w 0x6400887bb0552 0x57c11e86f90e7a 0x2ac0058c090f7a 0x2e00280010012) (w 0xcc5a980130ed1 0x463db8009022e 0x1ee43b48d611059 0x57c36a80108033)) (q (w 0xba2008c7af0f72 0xf640a2834308e6 0x1ef43d78019003a 0x443d880090f6e) (w 0x1c00d401f800a 0x7c3dd80110f62 0x1cf40af86f90032 0x2c3db8009047a)))) (q (q (q (w 0x1e3d780050f7a 0x17b40d18517034d 0xd0c15b8d4e8023 0x10541ec80f9044e) (w 0x1ec405d877f15ee 0x25143dd8e1d0022 0x13c4000800701ae 0x8f439e815f0dda)) (q (w 0x2c004825f0e66 0x72003c0050f7a 0x3c3464011897a 0x4c67a87b1007e) (w 0x8f439e80110f66 0x1b460480050f7a 0x4600487af000e 0x1d3c2568aff1611))) (q (q (w 0x33d40464013847a 0xaa43ca80130f66 0x4406b89450446 0x1ebc0038c0900da) (w 0x2400584f10f7a 0xd02003c0050002 0x17b452b8361030a 0x37c0e487b28017)) (q (w 0x364063401180aa 0x1ecc009c1431292 0xa7c3dd812b1bda 0x1ef400380110f62) (w 0x2522008c001000a 0x12ac072401b821e 0x57c37087b3006e 0x35841f5401d87b2))))))))) (q (q (q (q (w 0x68c08785171882 0x13c42f38281002a 0x4ac2398948802b 0x544a287bb10c6) (w 0x2c3d887b9003a 0x1c8c000800709e2 0x1ef400887b7047a 0x93200ac009000a)) (q (w 0x88400d401d886a 0x2ec3bf801d0f66 0x5406b89450f76 0x44278800b0f62) (w 0x140008009000e 0x542000c0350f56 0xa040948b61007e 0x104c248400584f6))) (q (q (w 0x76c3d984cb000a 0x16001802f0f7a 0xb8c12b810f05d1 0x14001802f0506) (w 0x1322003c0010252 0x6b415881f300e2 0x9f46b0884d072a 0x1c8c0038413018a)) (q (w 0x2640af823d0dc2 0x4c413d82830f72 0xc01780350252 0x1e0048001000a) (w 0x64419980ab1281 0x341bd87b7035a 0x1ebc60480190742 0x8f4391815f0daa)))) (q (q (w 0x4c6b087690f72 0x2ec39e877f001e 0xd43d581db047a 0x14001802f0f7a) (w 0x1c3dd80090002 0x400b80048007 0x2ec3bf40038006 0x1eac00387bb0006)) (w 0x81db006a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h31 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2501643 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4137,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1192,(R u98 Z2163 98),(R u92 Z3101 92)⟩,⟨(R Z352 u79 79),(R u96 (R u92 Z1438 92) 96),(R u45 Z2337 45),Z3489⟩,⟨(R Z639 u15 15),Z1778,Z2628,Z3774⟩,⟨(R u82 Z997 82),Z1985,Z2789,Z3923⟩⟩,⟨⟨(R u65 Z129 65),Z1227,Z2217,(R Z3199 u61 61)⟩,⟨(R u65 Z437 65),(R Z1494 u95 95),(R Z2378 u109 109),Z3572⟩,⟨Z720,(R u98 Z1828 98),Z2664,Z3817⟩,⟨(R Z1046 u17 17),Z2021,(R Z2882 u55 55),Z3956⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1286 u81 81) u121 121),Z2240,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z498,Z1533,Z2448,Z3635⟩,⟨Z821,(R Z1875 u33 33),Z2706,Z3860⟩,⟨(R u18 Z1087 18),Z2052,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4032⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2267,Z3327⟩,⟨Z565,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z2484 u128 128),Z3722⟩,⟨Z937,(R u98 Z1938 98),(R Z2752 u119 119),Z3884⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2111 u97 97) u109 109) u121 121),(R (R Z3013 u114 114) u121 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4154,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1212,Z2179,(R u92 Z3112 92)⟩,⟨Z381,Z1455,Z2343,Z3498⟩,⟨(R (R Z670 u79 79) u109 109),Z1791,Z2636,Z3791⟩,⟨(R u82 Z1009 82),Z1997,Z2799,Z3931⟩⟩,⟨⟨Z159,Z1236,Z2221,Z3209⟩,⟨(R u65 Z446 65),(R Z1499 u95 95),(R u63 (R u45 Z2385 45) 63),Z3578⟩,⟨Z777,(R u98 Z1838 98),Z2679,Z3829⟩,⟨Z1058,Z2028,Z2898,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1311 u28 28),Z2250,(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩,⟨Z516,(R u96 Z1538 96),Z2458,Z3644⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1900 u97 97) u109 109),(R (R Z2724 u55 55) u61 61),Z3864⟩,⟨(R u82 Z1107 82),Z2058,Z2965,Z4041⟩⟩,⟨⟨Z306,(R u92 Z1371 92),(R u45 Z2285 45),Z3335⟩,⟨(R Z588 u28 28),(R u98 Z1739 98),Z2488,Z3737⟩,⟨Z960,(R u98 Z1948 98),Z2757,(R (R Z3897 u15 15) u79 79)⟩,⟨Z1156,Z2117,(R u127 Z3050 127),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4160,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1216 96),(R Z2195 u59 59),(R u127 Z3152 127)⟩,⟨Z400,(R (R Z1471 u31 31) u61 61),Z2368,Z3524⟩,⟨Z678,(R Z1796 u97 97),(R Z2643 u119 119),Z3801⟩,⟨Z1023,(R Z2009 u119 119),(R Z2804 u114 114),Z3938⟩⟩,⟨⟨(R Z190 u66 66),Z1247,Z2227,Z3221⟩,⟨(R u65 Z452 65),Z1510,(R u63 (R u45 Z2396 45) 63),Z3593⟩,⟨Z795,Z1850,Z2690,Z3835⟩,⟨Z1069,Z2040,(R (R Z2907 u119 119) u128 128),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 (R u82 Z1325 82) 92),Z2255,(R u63 Z3269 63)⟩,⟨Z532,(R u96 Z1542 96),Z2463,Z3683⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1910 34),Z2736,Z3874⟩,⟨(R u82 Z1115 82),Z2064,(R u57 Z2972 57),Z4048⟩⟩,⟨⟨(R Z322 u15 15),(R u96 (R u92 Z1421 92) 96),(R (R u45 Z2302 45) u61 61),Z3384⟩,⟨(R u92 Z607 92),Z1754,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3756⟩,⟨(R Z964 u81 81),Z1958,(R Z2776 u50 50),Z3909⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),(R u127 Z3063 127),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1223 96),Z2204,Z3177⟩,⟨Z405,Z1481,Z2374,Z3540⟩,⟨Z701,(R u34 Z1803 34),Z2652,Z3808⟩,⟨Z1038,Z2015,Z2872,Z3945⟩⟩,⟨⟨(R u1 Z206 1),Z1267,Z2232,(R Z3226 u128 128)⟩,⟨Z472,(R u96 Z1528 96),(R u127 Z2425 127),Z3613⟩,⟨(R u96 Z817 96),(R u45 Z1866 45),(R Z2696 u114 114),Z3841⟩,⟨Z1076,Z2045,(R u57 Z2920 57),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z293,Z1341,Z2259,Z3318⟩,⟨Z558,(R u96 (R u92 Z1643 92) 96),Z2474,Z3716⟩,⟨Z926,(R u34 Z1922 34),(R Z2747 u119 119),Z3880⟩,⟨Z1126,(R u57 (R u45 Z2076 45) 57),Z3004,Z4056⟩⟩,⟨⟨Z342,(R u96 (R u92 Z1432 92) 96),(R u45 Z2332 45),Z3456⟩,⟨Z618,Z1766,(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z970,(R Z1979 u55 55),Z2782,Z3916⟩,⟨Z1182,(R u98 Z2154 98),(R (R Z3093 u28 28) u59 59),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4139,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1198,Z2166,Z3105⟩,⟨Z353,(R u96 (R u92 Z1439 92) 96),(R u45 Z2338 45),Z3491⟩,⟨Z650,Z1780,Z2629,Z3784⟩,⟨(R u92 (R u82 Z998 82) 92),Z1988,Z2793,Z3924⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1228 96),Z2218,(R Z3200 u61 61)⟩,⟨(R u65 Z440 65),(R Z1495 u95 95),(R Z2379 u109 109),Z3574⟩,⟨Z721,(R u98 Z1829 98),Z2665,Z3826⟩,⟨Z1051,Z2025,(R Z2883 u55 55),Z3957⟩⟩,⟨⟨(R u65 Z221 65),Z1288,Z2241,(R u127 Z3253 127)⟩,⟨Z504,Z1534,Z2453,Z3639⟩,⟨(R u96 Z822 96),Z1881,Z2710,Z3861⟩,⟨(R u18 Z1089 18),Z2054,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4034⟩⟩,⟨⟨Z300,(R (R Z1367 u31 31) u59 59),Z2268,Z3328⟩,⟨Z569,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2485 u128 128),Z3724⟩,⟨(R Z941 u17 17),(R u98 Z1942 98),Z2753,Z3885⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2112 u97 97) u109 109),(R (R Z3015 u114 114) u121 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4156,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1213 96),Z2185,(R u92 Z3113 92)⟩,⟨Z384,Z1464,Z2344,Z3515⟩,⟨Z671,Z1792,Z2640,Z3792⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2005 u119 119),(R Z2800 u114 114),Z3934⟩⟩,⟨⟨Z176,(R u57 Z1239 57),Z2222,Z3211⟩,⟨(R u65 Z447 65),Z1500,(R u63 Z2388 63),Z3579⟩,⟨Z788,(R u98 Z1839 98),Z2680,Z3830⟩,⟨Z1063,Z2029,Z2901,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 (R u82 Z1316 82) 92),Z2252,(R u63 Z3265 63)⟩,⟨Z521,(R u96 Z1539 96),Z2459,Z3661⟩,⟨(R u82 Z906 82),(R (R Z1903 u97 97) u109 109),(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨(R u82 Z1109 82),Z2059,(R u57 Z2966 57),Z4044⟩⟩,⟨⟨Z307,(R u92 Z1375 92),(R (R u45 Z2297 45) u61 61),Z3337⟩,⟨(R Z590 u28 28),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u57 Z2499 57),Z3738⟩,⟨Z961,(R u98 Z1949 98),Z2762,Z3901⟩,⟨Z1158,(R u34 Z2125 34),(R u127 Z3051 127),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4161,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1217 96),(R Z2196 u59 59),(R u127 Z3154 127)⟩,⟨Z402,(R (R Z1473 u31 31) u61 61),Z2369,Z3536⟩,⟨Z690,(R u34 Z1800 34),(R Z2645 u119 119),Z3803⟩,⟨Z1025,(R Z2010 u119 119),(R Z2805 u114 114),Z3939⟩⟩,⟨⟨(R Z191 u66 66),(R u57 Z1248 57),Z2228,Z3223⟩,⟨Z455,Z1519,(R u63 Z2399 63),Z3594⟩,⟨(R (R Z798 u15 15) u32 32),Z1852,Z2691,Z3837⟩,⟨(R Z1070 u81 81),Z2041,(R (R Z2909 u119 119) u128 128),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R u82 Z1328 82) 92),Z2256,(R u63 Z3270 63)⟩,⟨Z542,Z1545,Z2465,Z3684⟩,⟨Z917,(R u34 Z1911 34),Z2743,Z3875⟩,⟨(R u82 Z1119 82),(R u45 Z2065 45),Z2977,Z4049⟩⟩,⟨⟨Z330,(R u96 (R u92 Z1425 92) 96),Z2329,Z3432⟩,⟨(R u92 Z608 92),Z1763,Z2594,Z3758⟩,⟨(R Z965 u81 81),Z1959,(R Z2778 u50 50),Z3912⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),(R Z3068 u121 121),Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1224,Z2205,Z3194⟩,⟨Z406,Z1482,Z2375,Z3542⟩,⟨Z712,(R u34 Z1811 34),Z2654,Z3810⟩,⟨Z1039,Z2016,Z2878,Z3949⟩⟩,⟨⟨(R u1 Z207 1),Z1273,Z2233,(R Z3227 u128 128)⟩,⟨Z486,(R u96 Z1529 96),(R (R Z2430 u79 79) u109 109),Z3620⟩,⟨Z818,(R u45 Z1867 45),(R Z2697 u114 114),Z3854⟩,⟨(R u18 Z1077 18),Z2046,(R u57 Z2921 57),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R Z294 u66 66),Z1355,Z2261,Z3319⟩,⟨(R Z559 u79 79),(R u96 (R u92 Z1644 92) 96),Z2476,Z3718⟩,⟨Z934,(R u98 Z1932 98),(R Z2748 u119 119),Z3881⟩,⟨Z1129,(R u45 Z2077 45),Z3007,Z4059⟩⟩,⟨⟨Z345,(R u96 (R u92 Z1433 92) 96),(R u45 Z2333 45),Z3458⟩,⟨(R u45 Z628 45),(R Z1768 u33 33),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R u18 Z971 18),(R Z1982 u55 55),Z2783,Z3917⟩,⟨Z1185,(R u98 Z2157 98),(R (R Z3094 u28 28) u59 59),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1210 96),Z2170,(R u92 Z3106 92)⟩,⟨Z360,(R u92 Z1444 92),(R u45 Z2339 45),Z3495⟩,⟨Z652,Z1789,Z2630,Z3787⟩,⟨(R u82 Z1000 82),Z1991,Z2794,Z3928⟩⟩,⟨⟨Z146,Z1231,Z2219,(R Z3201 u61 61)⟩,⟨(R u65 Z441 65),(R Z1496 u95 95),(R Z2380 u109 109),Z3575⟩,⟨Z722,(R u98 Z1836 98),(R Z2673 u50 50),Z3827⟩,⟨Z1052,Z2026,(R Z2884 u55 55),Z3959⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),Z2242,(R u127 Z3255 127)⟩,⟨(R Z509 u66 66),Z1535,Z2456,Z3641⟩,⟨(R u96 Z823 96),Z1882,(R (R Z2721 u55 55) u61 61),Z3862⟩,⟨(R u18 Z1094 18),Z2055,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4038⟩⟩,⟨⟨Z303,(R u92 Z1369 92),Z2273,Z3331⟩,⟨Z572,(R u98 Z1735 98),(R Z2486 u128 128),Z3733⟩,⟨Z948,(R u98 Z1943 98),Z2755,Z3886⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),(R (R Z3016 u114 114) u121 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4157,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1214,(R Z2191 u59 59),(R u92 Z3117 92)⟩,⟨Z387,(R (R Z1469 u31 31) u61 61),Z2345,Z3517⟩,⟨Z674,(R Z1794 u97 97),(R Z2641 u119 119),Z3799⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z2007 u119 119),(R Z2801 u114 114),Z3935⟩⟩,⟨⟨Z185,(R u57 Z1242 57),Z2223,Z3212⟩,⟨(R u65 Z449 65),Z1506,(R u63 Z2390 63),Z3589⟩,⟨Z790,(R u98 Z1840 98),Z2681,Z3832⟩,⟨Z1064,Z2031,Z2904,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),Z2253,(R u63 Z3266 63)⟩,⟨Z522,(R u96 Z1540 96),Z2460,Z3680⟩,⟨(R u82 Z907 82),Z1905,Z2733,Z3868⟩,⟨(R u82 Z1113 82),Z2060,(R u57 Z2968 57),Z4045⟩⟩,⟨⟨Z310,(R u92 Z1376 92),(R (R u45 Z2299 45) u61 61),Z3339⟩,⟨(R u92 Z594 92),Z1746,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3739⟩,⟨Z962,(R u98 Z1950 98),Z2767,Z3902⟩,⟨Z1161,(R u34 Z2128 34),(R u127 Z3061 127),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4163,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1218,Z2198,(R u127 Z3165 127)⟩,⟨Z403,Z1478,Z2370,Z3538⟩,⟨Z694,(R u34 Z1801 34),(R Z2646 u119 119),Z3805⟩,⟨Z1027,Z2011,Z2859,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z194,(R u57 Z1251 57),Z2229,(R Z3224 u128 128)⟩,⟨Z460,Z1520,(R u127 Z2414 127),Z3595⟩,⟨(R u96 Z815 96),(R u45 Z1854 45),Z2692,Z3839⟩,⟨(R Z1072 u81 81),Z2042,(R (R Z2910 u119 119) u128 128),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z249,(R u92 (R u82 Z1329 82) 92),Z2257,(R u63 Z3272 63)⟩,⟨Z547,Z1546,Z2470,Z3686⟩,⟨Z922,(R u34 Z1916 34),Z2744,Z3876⟩,⟨(R u82 Z1120 82),(R u57 (R u45 Z2070 45) 57),Z2978,Z4053⟩⟩,⟨⟨Z333,(R u96 (R u92 Z1426 92) 96),(R u45 Z2330 45),Z3437⟩,⟨(R u92 Z610 92),Z1764,Z2598,Z3759⟩,⟨(R Z966 u81 81),Z1965,(R Z2779 u50 50),Z3913⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3071,Z4119⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1225 96),Z2211,Z3195⟩,⟨(R u1 Z417 1),Z1491,(R Z2376 u109 109),Z3543⟩,⟨Z718,(R u98 Z1826 98),Z2655,Z3813⟩,⟨Z1043,Z2019,(R Z2880 u55 55),Z3952⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1283 u81 81) u121 121),Z2235,(R Z3229 u128 128)⟩,⟨Z491,(R u96 Z1530 96),Z2435,Z3632⟩,⟨(R u96 Z819 96),Z1868,(R Z2699 u114 114),Z3858⟩,⟨(R u18 Z1081 18),Z2047,(R u57 Z2922 57),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R Z295 u66 66),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2262,Z3321⟩,⟨(R Z561 u79 79),(R u96 Z1646 96),Z2479,Z3719⟩,⟨Z935,(R u98 Z1936 98),(R Z2749 u119 119),Z3882⟩,⟨Z1132,(R u57 (R u45 Z2083 45) 57),Z3010,Z4060⟩⟩,⟨⟨(R Z347 u79 79),(R u92 Z1436 92),(R u45 Z2335 45),Z3473⟩,⟨(R u45 Z637 45),(R Z1770 u33 33),(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R u18 Z983 18),(R Z1983 u55 55),Z2787,Z3918⟩,⟨Z1186,(R u98 Z2158 98),(R (R Z3095 u28 28) u59 59),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4153,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1211,Z2174,(R u92 Z3107 92)⟩,⟨Z372,Z1447,Z2341,Z3496⟩,⟨(R (R Z666 u79 79) u109 109),Z1790,Z2635,Z3789⟩,⟨(R u92 (R u82 Z1007 82) 92),Z1993,Z2795,Z3929⟩⟩,⟨⟨Z158,Z1235,Z2220,Z3208⟩,⟨(R u65 Z443 65),(R Z1497 u95 95),Z2382,Z3577⟩,⟨Z723,(R u98 Z1837 98),Z2678,Z3828⟩,⟨Z1053,Z2027,Z2897,Z3960⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1306 18),Z2243,(R u127 Z3258 127)⟩,⟨Z512,Z1536,Z2457,Z3642⟩,⟨(R Z825 u79 79),Z1894,(R (R Z2722 u55 55) u61 61),Z3863⟩,⟨(R u82 Z1103 82),Z2057,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4039⟩⟩,⟨⟨Z304,(R u92 Z1370 92),(R u45 Z2283 45),Z3333⟩,⟨(R Z586 u28 28),(R u98 Z1736 98),(R Z2487 u128 128),Z3735⟩,⟨Z950,(R u98 Z1944 98),Z2756,Z3895⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u127 Z3049 127),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4158,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1215,(R Z2193 u59 59),(R Z3118 u128 128)⟩,⟨Z388,(R (R Z1470 u31 31) u61 61),Z2367,Z3521⟩,⟨Z677,(R Z1795 u97 97),(R Z2642 u119 119),Z3800⟩,⟨(R u82 Z1012 82),(R Z2008 u119 119),(R Z2802 u114 114),Z3936⟩⟩,⟨⟨(R Z188 u66 66),(R u57 Z1245 57),Z2224,Z3220⟩,⟨(R u65 Z450 65),Z1508,(R u63 (R u45 Z2394 45) 63),Z3591⟩,⟨Z792,(R u98 Z1841 98),Z2682,Z3833⟩,⟨Z1065,Z2039,(R (R Z2906 u119 119) u128 128),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),Z2254,(R u63 Z3267 63)⟩,⟨Z528,(R u96 Z1541 96),Z2462,Z3682⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z2735,Z3873⟩,⟨(R u82 Z1114 82),Z2063,(R u57 Z2969 57),Z4046⟩⟩,⟨⟨Z319,(R Z1393 u95 95),(R (R u45 Z2300 45) u61 61),Z3341⟩,⟨(R u92 Z597 92),Z1751,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3741⟩,⟨Z963,Z1955,Z2768,Z3906⟩,⟨Z1167,(R u34 Z2134 34),(R u127 Z3062 127),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4164,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1222 96),Z2200,(R (R Z3175 u109 109) u121 121)⟩,⟨Z404,Z1480,Z2371,Z3539⟩,⟨Z695,(R u34 Z1802 34),Z2647,Z3806⟩,⟨Z1037,Z2013,Z2870,Z3944⟩⟩,⟨⟨(R u1 Z205 1),Z1262,Z2230,(R Z3225 u128 128)⟩,⟨Z471,(R u96 Z1527 96),(R u127 Z2416 127),Z3596⟩,⟨Z816,(R u45 Z1860 45),(R Z2695 u114 114),Z3840⟩,⟨(R Z1074 u81 81),Z2043,(R Z2911 u128 128),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z281,(R u82 Z1332 82),Z2258,Z3317⟩,⟨Z554,Z1551,Z2472,Z3688⟩,⟨Z924,(R u34 Z1917 34),Z2746,Z3879⟩,⟨(R u82 Z1121 82),(R u57 Z2074 57),Z3003,Z4054⟩⟩,⟨⟨Z336,(R u96 (R u92 Z1427 92) 96),(R u45 Z2331 45),Z3445⟩,⟨Z613,Z1765,(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨(R Z967 u81 81),Z1971,Z2781,Z3914⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),(R Z3092 u59 59),Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1226 96),Z2212,(R Z3198 u61 61)⟩,⟨(R u1 Z426 1),Z1493,(R Z2377 u109 109),Z3564⟩,⟨Z719,(R u98 Z1827 98),Z2656,Z3816⟩,⟨(R Z1044 u17 17),Z2020,(R Z2881 u55 55),Z3955⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1285 u81 81) u121 121),Z2239,(R u63 Z3235 63)⟩,⟨Z497,Z1532,Z2446,Z3633⟩,⟨(R u96 Z820 96),(R u45 Z1872 45),Z2700,Z3859⟩,⟨(R u18 Z1083 18),Z2051,(R u57 Z2932 57),Z4025⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2266,Z3325⟩,⟨(R Z563 u79 79),(R u96 (R u92 Z1649 92) 96),(R Z2482 u128 128),Z3721⟩,⟨Z936,(R u98 Z1937 98),(R Z2750 u119 119),Z3883⟩,⟨Z1135,Z2094,(R (R Z3012 u114 114) u121 121),Z4061⟩⟩,⟨⟨(R Z348 u79 79),(R u96 (R u92 Z1437 92) 96),(R u45 Z2336 45),Z3488⟩,⟨(R u45 Z638 45),Z1777,Z2623,Z3773⟩,⟨(R Z995 u28 28),(R Z1984 u55 55),Z2788,(R (R Z3919 u15 15) u79 79)⟩,⟨Z1188,(R u98 Z2160 98),(R (R Z3096 u28 28) u59 59),Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
