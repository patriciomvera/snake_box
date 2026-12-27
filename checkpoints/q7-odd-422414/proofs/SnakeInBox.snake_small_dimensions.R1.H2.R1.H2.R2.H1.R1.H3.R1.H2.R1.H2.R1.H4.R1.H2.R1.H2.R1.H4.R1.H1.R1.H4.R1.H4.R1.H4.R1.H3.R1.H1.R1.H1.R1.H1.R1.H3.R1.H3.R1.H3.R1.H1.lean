import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (lf 90119) (lf 10994736874783114616842) (lf 123709085573325) (lf 3195139)) (node (lf 43433863667727) (lf 797232803100295312) (lf 121510733439179) (lf 3506491)) (node (lf 100615985504407) (lf 1414162721943142426) (lf 1612345848116068390) (lf 3539313)) (node (lf 10671562897) (lf 15638012103) (lf 1657386792527724592) (lf 113261912113206))) (node (node (lf 13355786375) (lf 7315234859) (lf 8855378520966094717072) (lf 3244303)) (node (lf 6420178585566483398790) (lf 133603213615283) (lf 68725987057749) (lf 3342661)) (node (lf 32437673615379) (lf 68723570860061) (lf 13282160193960348811304) (lf 3219847)) (node (lf 1482921) (lf 120410416439435) (lf 16443662515) (lf 1982578))) (node (node (lf 900812294115631238) (lf 26941189349391) (lf 5704933397) (lf 3195173)) (node (lf 5570224147) (lf 16443154611) (lf 139103053652125) (lf 3318163)) (node (lf 102815008776331) (lf 1135011022027194524) (lf 130307900137643) (lf 113259361976336)) (node (lf 127005338443943) (lf 15906480331) (lf 134706483601589) (lf 131957099724906))) (node (node (lf 13624369291) (lf 1450033) (lf 5973385241) (lf 3522863)) (node (lf 29139004497941) (lf 12282388631) (lf 15101305049) (lf 3309929)) (node (lf 8117414155484147122316) (lf 127007486189767) (lf 13429788193594314162220) (lf 131951865233436)) (node (lf 15637749927) (lf 114363102478534) (lf 1711436585663037532) (lf 15637749927)))) (node (node (node (lf 1204363) (lf 129204361732267) (lf 132505178595529) (lf 3285391)) (node (lf 96216999387271) (lf 63225610018867) (lf 120960977617098) (lf 3375425)) (node (lf 819738705199775878) (lf 102816351084699) (lf 15638257831) (lf 3473779)) (node (lf 15100780697) (lf 8560262142083443769480) (lf 132507057660081) (lf 1687630))) (node (node (lf 11208417415) (lf 90673421238059478307651596) (lf 63227623530515) (lf 3211543)) (node (lf 10035389090457605750796) (lf 133603213598867) (lf 68725987057693) (lf 3457359)) (node (lf 50031738740763) (lf 8389107741) (lf 132506789159081) (lf 3441021)) (node (lf 30239724216359) (lf 1053955576194228362) (lf 16309313715) (lf 128657491050586))) (node (node (lf 1812062219) (lf 1360113478899384334) (lf 14564368595) (lf 3326245)) (node (lf 10403094675) (lf 16443220149) (lf 6510338139) (lf 3514795)) (node (lf 120409073868939) (lf 21475328048) (lf 129207784521898) (lf 126453501706256)) (node (lf 127005875364007) (lf 15906611405) (lf 138554908508340) (lf 127005875364007))) (node (node (lf 42333143965709) (lf 7583703087) (lf 5973286937) (lf 3326259)) (node (lf 117110136283283) (lf 101717107875993) (lf 1859683) (lf 3457387)) (node (lf 52228882882575) (lf 1035941177416278150) (lf 139104127639757) (lf 1294366)) (node (lf 15637881001) (lf 1712209) (lf 139104664527069) (lf 15637881001)))) (node (node (node (lf 1543626759) (lf 129205167055019) (lf 132505178595473) (lf 3416479)) (node (lf 113811198713999) (lf 63225878470707) (lf 120410617757850) (lf 3506497)) (node (lf 12416393367) (lf 103366643761306) (lf 15503777959) (lf 3252619)) (node (lf 1008893188419813520) (lf 58829979639883) (lf 132506722107568) (lf 131955220676686))) (node (node (lf 13745036271623) (lf 15906218155) (lf 133605361361107) (lf 3391773)) (node (lf 11879456905) (lf 1482805) (lf 123709890977949) (lf 3277139)) (node (lf 102815008792731) (lf 103916399599773) (lf 59930565173323) (lf 3408255)) (node (lf 56628540203047) (lf 7315497035) (lf 8389566579) (lf 126458870415456))) (node (node (lf 5033385995) (lf 97318524477583) (lf 16443449557) (lf 3162411)) (node (lf 12013723795) (lf 170427993702438) (lf 6376087583) (lf 3342691)) (node (lf 8043618172539877081226) (lf 1679561) (lf 62129722712109) (lf 1245208)) (node (lf 1035927981128999046) (lf 12322848423588720623686) (lf 16242229430) (lf 1035927981128999046))) (node (node (lf 1171471) (lf 7583703081) (lf 119311240331416) (lf 3424567)) (node (lf 30238247673863) (lf 101716906541208) (lf 194621209395299) (lf 3309933)) (node (lf 1288081172555022350) (lf 5436416071) (lf 1080994218401956012) (lf 128653464518686)) (node (lf 25841543503883) (lf 53331750412305) (lf 139104597409980) (lf 25841543503883)))) (node (node (node (lf 4764917767) (lf 1053937981860438154) (lf 132506252353737) (lf 3547567)) (node (lf 96217938911367) (lf 11289920813158069854226) (lf 68725987057755) (lf 3195205)) (node (lf 50029859676187) (lf 4094124077) (lf 7047274569) (lf 3449251)) (node (lf 368681) (lf 120410416455883) (lf 1666395641519816754) (lf 1835104))) (node (node (lf 9740205152083657170950) (lf 15906349229) (lf 133055135768722) (lf 3440927)) (node (lf 1543675923) (lf 11363716799950764785684) (lf 139103322218709) (lf 3391835)) (node (lf 102814874558603) (lf 139100905906333) (lf 1630362445917470762) (lf 3539327)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 8389566517) (lf 138553498501216))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 9003002018649834406036) (lf 3359023)) (node (lf 14161436819) (lf 12416639143) (lf 1585320401457348696) (lf 3457383)) (node (lf 10478164998020038606860) (lf 1630279) (lf 68727060930605) (lf 119857237147676)) (node (lf 7046832169) (lf 114912858300615) (lf 25233883224) (lf 7046832169))) (node (node (lf 25840603750411) (lf 97318524493969) (lf 12765570287955625001034) (lf 3359035)) (node (lf 10256632912558071889926) (lf 32439015923739) (lf 1892455) (lf 3408241)) (node (lf 87421510402190) (lf 7047159881) (lf 62129722695729) (lf 1425454)) (node (lf 58827831894059) (lf 62128917192777) (lf 1139544861982818492) (lf 58827831894059))))) (node (node (node (node (lf 141838208024582) (lf 10994736881380184383498) (lf 132505178595533) (lf 3219847)) (node (lf 81605370723237347941498886) (lf 1080961228892078224) (lf 121510733439131) (lf 3522875)) (node (lf 100615582834823) (lf 103916399648939) (lf 1612345298024710182) (lf 3359091)) (node (lf 15100797081) (lf 14564335817) (lf 1657386792259289136) (lf 1490998))) (node (node (lf 10134610055) (lf 4094042157) (lf 8855446076609772716176) (lf 3457297)) (node (lf 7600770206283894702214) (lf 133602810945683) (lf 53332555767837) (lf 3211591)) (node (lf 50029859659795) (lf 4094074909) (lf 132506789404873) (lf 3375485)) (node (lf 1482925) (lf 129206509461643) (lf 134706483716307) (lf 2064508))) (node (node (lf 1006739467) (lf 26941189316623) (lf 7852466261) (lf 3227941)) (node (lf 3422773267) (lf 12685090997) (lf 8265136760400524181660) (lf 3375457)) (node (lf 120407194820747) (lf 21475328048) (lf 129758144512202) (lf 1179664)) (node (lf 100616656707719) (lf 13758980237) (lf 139104664330421) (lf 138554169589866))) (node (node (lf 13624500363) (lf 3288719405) (lf 6510288969) (lf 3162419)) (node (lf 46731190542357) (lf 12282290327) (lf 15101305041) (lf 3359083)) (node (lf 1302559) (lf 113812943986823) (lf 139104396091627) (lf 133051376877596)) (node (lf 12416589993) (lf 114363102478478) (lf 1711436585663037500) (lf 12416589993)))) (node (node (node (lf 9799024774) (lf 102815948431499) (lf 114912858284177) (lf 3293443)) (node (lf 113809185431687) (lf 63225878454323) (lf 120960977617050) (lf 3408193)) (node (lf 1253401) (lf 846779546229620890) (lf 128108608413863) (lf 3539315)) (node (lf 15100780689) (lf 1663051) (lf 132506990739664) (lf 123159127523406))) (node (node (lf 13355901063) (lf 11879686315) (lf 63228026183699) (lf 3293463)) (node (lf 10035389090457605750792) (lf 1089973376620331187) (lf 123709890978005) (lf 3490127)) (node (lf 50031738707979) (lf 95509714816837451367415836) (lf 128108541313192) (lf 3539325)) (node (lf 56628003282983) (lf 1053962173263995018) (lf 16309182643) (lf 131956025983066))) (node (node (lf 2885804043) (lf 1360112928808026126) (lf 14832804051) (lf 3162407)) (node (lf 12013707411) (lf 9002857885867424759956) (lf 6510338127) (lf 3539297)) (node (lf 6862900449933387776138) (lf 2621488) (lf 1941613) (lf 131951059927056)) (node (lf 127005338427527) (lf 15906480269) (lf 1990887) (lf 127005338427527))) (node (node (lf 9887797121270329483274) (lf 62125695688721) (lf 12691792317210304249880) (lf 3391797)) (node (lf 954848893111279762) (lf 101717040857256) (lf 63229100089443) (lf 3539307)) (node (lf 1288046537603203086) (lf 126457260597382) (lf 139104127639725) (lf 119857371365406)) (node (lf 8560118009301034123400) (lf 53331750412365) (lf 139104664527037) (lf 8560118009301034123400)))) (node (node (node (lf 2617368583) (lf 129204361715851) (lf 132506252353741) (lf 3449251)) (node (lf 96217938911371) (lf 63225610002451) (lf 1810525) (lf 3522881)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 1044962122311188646) (lf 3375481)) (node (lf 123155906789528) (lf 50033081278475) (lf 1990771) (lf 133054732320846))) (node (node (lf 22541129293831) (lf 12685025453) (lf 120410819158163) (lf 3522845)) (node (lf 14027202705) (lf 4094074931) (lf 139103053766869) (lf 3293523)) (node (lf 120407194837147) (lf 139100906021037) (lf 59930565173291) (lf 3441023)) (node (lf 56628003266567) (lf 6241787981) (lf 7852679253) (lf 128657893703776))) (node (node (lf 5033517067) (lf 96218744414351) (lf 14564368533) (lf 3244331)) (node (lf 14161207443) (lf 170427993702422) (lf 6375989279) (lf 3359079)) (node (lf 1286173) (lf 1745097) (lf 68726792478797) (lf 119856968712216)) (node (lf 1035927981531652230) (lf 12322848423588720623630) (lf 7852597337) (lf 1035927981531652230))) (node (node (lf 25840603766799) (lf 7583703057) (lf 52233044189267) (lf 3473719)) (node (lf 30238650327059) (lf 1531963) (lf 15705358563) (lf 3342701)) (node (lf 10671579287) (lf 5973286983) (lf 1135037413930401964) (lf 131951999451166)) (node (lf 58827026571307) (lf 62127843434513) (lf 139104597278908) (lf 58827026571307)))) (node (node (node (lf 4765048839) (lf 1053944578930204810) (lf 123709085524113) (lf 3383707)) (node (lf 113810124955783) (lf 11289920815357093109778) (lf 53332555816989) (lf 3227973)) (node (lf 32437539397651) (lf 4094124061) (lf 7047274537) (lf 3473785)) (node (lf 434221) (lf 129206509478091) (lf 1666395641519685682) (lf 1884262))) (node (node (lf 84122371432583) (lf 15906218125) (lf 1744981) (lf 3490079)) (node (lf 3422724115) (lf 12416622771) (lf 139103322218701) (lf 3473755)) (node (lf 120409073885339) (lf 851282596235411612) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 10847144912192706764806) (lf 7315496973) (lf 13724936101522781667380) (lf 128658296356966))) (node (node (lf 11476787339) (lf 96768768688270) (lf 1777753) (lf 3408175)) (node (lf 7748434236364146507923) (lf 12416639127) (lf 1585320401457348688) (lf 3539303)) (node (lf 12684861595) (lf 56630151012359) (lf 68726792233005) (lf 123155772080156)) (node (lf 10920940892388331929608) (lf 114912858300559) (lf 25233784920) (lf 10920940892388331929608))) (node (node (lf 43432789794827) (lf 132503030849705) (lf 12765570287955625000986) (lf 3391803)) (node (lf 87421443301523) (lf 1414163272303001642) (lf 57731273482279) (lf 3441009)) (node (lf 10671595673) (lf 5973286921) (lf 62129454063665) (lf 119858445107246)) (node (lf 58827026554891) (lf 62127843385361) (lf 3129438) (lf 58827026554891))))) (node (node (node (node (lf 1138823) (lf 102816082665643) (lf 114912858316945) (lf 3227907)) (node (lf 96216999387275) (lf 1466419) (lf 121510733373595) (lf 3277117)) (node (lf 100615985488019) (lf 103916399648923) (lf 128108608643239) (lf 3391859)) (node (lf 15100797073) (lf 15638077641) (lf 132507057856721) (lf 119858981978166))) (node (node (lf 11208351879) (lf 7315267629) (lf 1728595) (lf 3277077)) (node (lf 7600842263877932630150) (lf 102816619585683) (lf 68725987057741) (lf 3342663)) (node (lf 32437673615371) (lf 8389107765) (lf 132506789404841) (lf 3391869)) (node (lf 12081004712) (lf 129207314768011) (lf 134706483585203) (lf 123159932829786))) (node (node (lf 1812045835) (lf 1360113478899417126) (lf 5973385237) (lf 3260709)) (node (lf 5570256915) (lf 16443187381) (lf 9298154428528259072156) (lf 3440993)) (node (lf 120409073901723) (lf 21475328048) (lf 129758144512170) (lf 119856431841296)) (node (lf 127004935774343) (lf 14832771277) (lf 138554908754100) (lf 133057014022256))) (node (node (lf 15944059559947) (lf 3288719401) (lf 53332287234073) (lf 3277107)) (node (lf 10182981059645284720658) (lf 828762948696850582) (lf 15101272273) (lf 3391851)) (node (lf 52228882915351) (lf 127007486173319) (lf 132507057873101) (lf 138548935098396)) (node (lf 11879653513) (lf 114363102445710) (lf 1711436585662906428) (lf 11879653513)))) (node (node (node (lf 1105927) (lf 129205167038635) (lf 132506252353743) (lf 3326211)) (node (lf 96217938927759) (lf 63225475784723) (lf 120960977551514) (lf 3440961)) (node (lf 1261056275853262868) (lf 103366643826858) (lf 15504007367) (lf 3309941)) (node (lf 15100747921) (lf 50033081294923) (lf 132506990739632) (lf 126457662455886))) (node (node (lf 13356032135) (lf 12684992683) (lf 1522266157712302098) (lf 3424537)) (node (lf 11879456911) (lf 1089971177462849682) (lf 123709890977997) (lf 3211601)) (node (lf 85232590957988797898440714) (lf 103916399665309) (lf 131957033337000) (lf 3359103)) (node (lf 56628540153895) (lf 5436448843) (lf 1099011914909499570) (lf 133055537627226))) (node (node (lf 5033287691) (lf 97318524510375) (lf 16443416787) (lf 3309863)) (node (lf 14161191059) (lf 1499191) (lf 6510338079) (lf 3162467)) (node (lf 8043492070650799079562) (lf 696397) (lf 68727060930667) (lf 138548129792016)) (node (lf 819750800968704134) (lf 1695823) (lf 1990839) (lf 819750800968704134))) (node (node (lf 918828891648401546) (lf 7583703085) (lf 123709622493337) (lf 3359031)) (node (lf 1237015) (lf 101717040857240) (lf 194620672491619) (lf 3178861)) (node (lf 1288081172555055126) (lf 126457663250566) (lf 139104396091597) (lf 123155906297886)) (node (lf 1400875) (lf 53331750412361) (lf 139104127525053) (lf 1400875)))) (node (node (node (lf 4764852231) (lf 129205167022219) (lf 123709085556881) (lf 3482023)) (node (lf 113810124955787) (lf 63225878437907) (lf 53332555817045) (lf 3547567)) (node (lf 1269787) (lf 1548349) (lf 1908841) (lf 3408249)) (node (lf 123155906789520) (lf 58829174300683) (lf 64329148555315) (lf 138552290541646))) (node (node (lf 22541666230281) (lf 15906250925) (lf 133605361344659) (lf 3359007)) (node (lf 7674638247921714299016) (lf 3557187605) (lf 139103053766861) (lf 3211609)) (node (lf 102814874558611) (lf 139100906021021) (lf 58830516477995) (lf 3473791)) (node (lf 56628540137479) (lf 7315529805) (lf 7852679221) (lf 131956428636256))) (node (node (lf 11476770955) (lf 792729753094504590) (lf 16443482325) (lf 3309867)) (node (lf 12013756563) (lf 170427993604118) (lf 1843297) (lf 3408231)) (node (lf 10478020865789331144716) (lf 1745101) (lf 68726792478765) (lf 113260167282716)) (node (lf 1384489) (lf 12322848423588720590862) (lf 206715971502168) (lf 1384489))) (node (node (lf 43432789811215) (lf 97318524526737) (lf 51133398278171) (lf 3506487)) (node (lf 30238650327047) (lf 33539064487979) (lf 16242229475) (lf 3285391)) (node (lf 10671579279) (lf 7047028807) (lf 1135039063399170220) (lf 133051511095326)) (node (lf 58827831877675) (lf 62128917192781) (lf 139104060407996) (lf 58827831877675)))) (node (node (node (lf 9597689991) (lf 1053944579064422538) (lf 132505178546321) (lf 3326217)) (node (lf 113811198697607) (lf 102816619602099) (lf 51133398229021) (lf 3260741)) (node (lf 32437539397643) (lf 8389107771) (lf 7584161865) (lf 3539321)) (node (lf 160532187676712) (lf 129207314784459) (lf 1666395090623021106) (lf 1917034))) (node (node (lf 110512261243017) (lf 1433647) (lf 5973385299) (lf 3522847)) (node (lf 1812127763) (lf 12685058227) (lf 139103322218653) (lf 3490139)) (node (lf 102815008776339) (lf 1135011022429913244) (lf 1630361895557480490) (lf 86871082516496)) (node (lf 100617059377319) (lf 14027432139) (lf 139104664576213) (lf 131956831289446))) (node (node (lf 13624270987) (lf 96768768655502) (lf 6510288981) (lf 3457327)) (node (lf 1220629) (lf 100617327796375) (lf 1585320401457315920) (lf 3178857)) (node (lf 14832345237) (lf 1468216364308684806) (lf 13429734148749316948012) (lf 126454307012636)) (node (lf 11879653543) (lf 114912858267791) (lf 2072701) (lf 11879653543))) (node (node (lf 25840603750407) (lf 132503030849681) (lf 12765570287955624935450) (lf 3440955)) (node (lf 100615582834835) (lf 1414163272303001626) (lf 1612345848116297798) (lf 3457393)) (node (lf 10671595665) (lf 14027399367) (lf 1657386792527921232) (lf 123156980039726)) (node (lf 58827831861259) (lf 62128917192721) (lf 3162371) (lf 58827831861259))))) (node (node (node (node (lf 1204359) (lf 96218878664843) (lf 123709085573321) (lf 3260675)) (node (lf 87420906365063) (lf 32439284441139) (lf 120410684874907) (lf 3350935)) (node (lf 100615985488007) (lf 103916399583387) (lf 15638257863) (lf 3424627)) (node (lf 10537345169) (lf 15638143177) (lf 132507057856689) (lf 1523770))) (node (node (lf 13355835527) (lf 7315365933) (lf 63228026200147) (lf 3162391)) (node (lf 26939175854093) (lf 133603213631667) (lf 53332555702301) (lf 3359055)) (node (lf 50029859659787) (lf 8389107757) (lf 128108608430249) (lf 3416479)) (node (lf 1368103) (lf 981897982156300426) (lf 16309313747) (lf 126458467762266))) (node (node (lf 2885787659) (lf 1360113478899417102) (lf 7852499029) (lf 3309861)) (node (lf 5570453523) (lf 12685058197) (lf 9298167940976408625308) (lf 3490145)) (node (lf 120409073868947) (lf 2621500) (lf 129758144315562) (lf 123154966773776)) (node (lf 100617059360903) (lf 15906513101) (lf 134706416484532) (lf 138554572243056))) (node (node (lf 24740957921293) (lf 3288719377) (lf 6510288921) (lf 3309875)) (node (lf 99516071190675) (lf 101717107974297) (lf 123709823844560) (lf 3441003)) (node (lf 52228882915343) (lf 113263121064070) (lf 132507057873069) (lf 113260301500446)) (node (lf 15637815465) (lf 113813011087502) (lf 1711436585126035516) (lf 15637815465)))) (node (node (node (lf 4764803079) (lf 102816082649227) (lf 123709085573265) (lf 3350935)) (node (lf 113810124972175) (lf 32439284424723) (lf 990912328639266970) (lf 3473729)) (node (lf 1261056275853262856) (lf 103366643826842) (lf 15504007335) (lf 3342709)) (node (lf 86871888822416) (lf 58829979623499) (lf 132506990543024) (lf 128656685744206))) (node (node (lf 7305658333200028598407) (lf 11611234445) (lf 1522279351851835410) (lf 3244315)) (node (lf 14026940559) (lf 1089973376620322962) (lf 139103322218715) (lf 3162451)) (node (lf 87421711769747) (lf 139100906021045) (lf 1925227) (lf 3383707)) (node (lf 30239724199943) (lf 6241755211) (lf 2007157) (lf 138553095848026))) (node (node (lf 2885902347) (lf 97318524510351) (lf 14832836821) (lf 3424553)) (node (lf 10403111059) (lf 1396146124410372118) (lf 6376087631) (lf 3309923)) (node (lf 8043618171440365453450) (lf 178126521466952) (lf 62129722712141) (lf 113259898847256)) (node (lf 1035923583082487942) (lf 52232238784583) (lf 1892535) (lf 1035923583082487942))) (node (node (lf 918828892453707914) (lf 3288670225) (lf 123709622395033) (lf 3408183)) (node (lf 30238650343447) (lf 101717040758936) (lf 194621209362531) (lf 3244397)) (node (lf 1288081172555055118) (lf 1646665) (lf 139104396091565) (lf 126454441230366)) (node (lf 32438747504683) (lf 62128917192783) (lf 139104597410012) (lf 32438747504683)))) (node (node (node (lf 2617434119) (lf 837765199746654346) (lf 132505178579089) (lf 3514795)) (node (lf 113811198697611) (lf 11289668611578937106450) (lf 53332555817037) (lf 3178821)) (node (lf 32437673631771) (lf 4094124085) (lf 7584161895) (lf 3424633)) (node (lf 123155772539024) (lf 58829979607051) (lf 1666395641519816786) (lf 1785946))) (node (node (lf 40133852274697) (lf 12684992653) (lf 119860996235410) (lf 3408159)) (node (lf 1204243) (lf 7852236853) (lf 139103053766813) (lf 3359067)) (node (lf 120407060603027) (lf 139100905971869) (lf 1630362445917470794) (lf 3506559)) (node (lf 10846928735012546469894) (lf 5436448781) (lf 8389566549) (lf 133055940280416))) (node (node (lf 13624254603) (lf 96768768688294) (lf 16443416725) (lf 3391789)) (node (lf 14161240211) (lf 12416639155) (lf 53332690051161) (lf 3424615)) (node (lf 10478164998020038606868) (lf 14228750536) (lf 68727060930637) (lf 1277980)) (node (lf 3288670247) (lf 12322848423038629232654) (lf 25233883240) (lf 3288670247))) (node (node (lf 43433863553039) (lf 132503030849709) (lf 52232909905947) (lf 3522871)) (node (lf 10256524826167014998022) (lf 33539064487963) (lf 16242262243) (lf 3375473)) (node (lf 10671546511) (lf 5973352521) (lf 1974385) (lf 138549069316126)) (node (lf 32438747488267) (lf 62127843418129) (lf 1139544861982818492) (lf 32438747488267)))) (node (node (node (lf 10134560903) (lf 3020251149) (lf 132506252353681) (lf 3178765)) (node (lf 113811198828687) (lf 102816485367955) (lf 68725718605853) (lf 3293509)) (node (lf 50031738724379) (lf 68723570860085) (lf 7584161833) (lf 3187075)) (node (lf 1417385) (lf 129207314800843) (lf 16443662547) (lf 1966192))) (node (node (lf 756688309946753158) (lf 26941189349415) (lf 6241820755) (lf 3178789)) (node (lf 3422740499) (lf 12148170901) (lf 139103053717661) (lf 3539291)) (node (lf 120407194820755) (lf 1135011022429847708) (lf 130307900334283) (lf 95667175669776)) (node (lf 96218610196615) (lf 14832738507) (lf 139104664576181) (lf 138553901154406))) (node (node (lf 11476885643) (lf 96218677297294) (lf 53332287332377) (lf 3506479)) (node (lf 15944596496403) (lf 12282388647) (lf 1585320401323098192) (lf 3211625)) (node (lf 14832607389) (lf 1468229558448218118) (lf 13429788191944845393964) (lf 128653330300956)) (node (lf 12416524455) (lf 113813078204559) (lf 68727329366077) (lf 12416524455))) (node (node (lf 43432789794823) (lf 132503030800529) (lf 12765570287405265141786) (lf 3473723)) (node (lf 87421443301511) (lf 1414163272302936090) (lf 1612345848116297766) (lf 3482023)) (node (lf 15100797085) (lf 14564270279) (lf 1657386792527921200) (lf 131953073193006)) (node (lf 10994520702001000833034) (lf 101553901283135817486237712) (lf 3187075) (lf 10994520702001000833034))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f263a3826b0ef9 0x1cfe13982690e7d 0xf8a3e5c38306ad 0x160a3e6c3e706fa) (w 0x1cbc36947cf8e7e 0x18d639786348fa3 0x5b23e9c72f0d11 0x186434947d58252)) (q (w 0x1a423ecc34b0faf 0x1f6e31d834b0c2e 0x1a343eec7190e2d 0xd2c3f0c5d70fbf) (w 0x1c5c38c86fa8fc7 0x1f9e139834a8fcb 0x1b123f4c72f0cb1 0x176426e87170e32))) (q (q (w 0x1fb626684dc8fd7 0x17523f7c2730b05 0x18d436147f18a2e 0x1cde39b85fa8fe7) (w 0x5c43fac63b0c2e 0x186c39685fa8fef 0x1cb23fdc7130ff3 0x1ff62fd86c30e5e)) (q (w 0x1cbc33c47ff89ba 0x1a7c36086469003 0x1762401c34f033a 0x185436c48058ff6) (w 0x1fc2403c5030db3 0x1c4c2eb47fb8ff6 0x1f4e3e986589013 0xe7c244480b8696)))) (q (q (q (w 0xf941de87ca901b 0x203e39786f68f97 0x1bba31ec6190c79 0xd3c2af869b0e22) (w 0x204e108825e9023 0xc3240ac1ed0621 0x9a41a54817854e 0x1eac24d87609033)) (q (w 0x207640582449037 0x207e3cc84c90f2d 0xf9a410c12902dd 0x145c3e747cb8f96) (w 0x208e0fc82468f9f 0x2a412c17b0ead 0x1c7c33148278552 0xe04285852a8cc7))) (q (q (w 0x20a618e83448a17 0x15fa415c2450fa6 0x145c3f2c5db0fca 0x100c1ab482d8a9a) (w 0x151a1b4c37d06d2 0x17c2417c25b00ba 0x1a22418c22d0462 0xd1c17d88339002)) (q (w 0x20de2b1858a906b 0x20e630a865d0491 0x1a7241dc5630a85 0x1b1a312c6250dea) (w 0x20f634886c78d92 0x1bfc354483f89b6 0x1aae36486aa8d53 0x184c338465f8cbe))))) (q (q (q (q (w 0x1fce3f984da9083 0x210e39287270d15 0x1cbc35b48458692 0x211e30b86808d6f) (w 0x1af2424c7270cf5 0x4e40054847908e 0x20fc1a4484b826a 0xd3c31280e4907f)) (q (w 0x12b4203835681cb 0x1cce39985fa8c4b 0x213625d84b906ad 0x213e25a83990919) (w 0xd22428c1c904ad 0x133c3cb4853907a 0x197630a865c90ab 0x2a41cc8390d1d))) (q (q (w 0x21663c48857812a 0x216442dc4cb0f31 0x1e2c04f877c90b3 0x1e2404f87788efb) (w 0x217e200835690bb 0x21863c484d30ed1 0x4fc431c1430015 0x219e267879710cb)) (q (w 0x1762434c72f0cd9 0x21a4344486b8fbe 0x1a62437c2d510db 0x11ac1a786b50e42) (w 0x1ad6420863888d7 0x1a4c2c186190e01 0x21c63fc86888d27 0x186433048738692)))) (q (q (q (w 0x21d625a83568cc3 0x18ea43bc7270e49 0x19e417e46178c2e 0x5e231dc6890c36) (w 0x27c12d4879813e 0xa6c304866490f7 0x1a5c1a746098c8a 0x21fe171825e90fb)) (q (w 0x183e0ce860f0c91 0x136a324c0d30915 0x5140bc48818ffa 0x50409e800a9107) (w 0x221e1088256910b 0x504444c09302f1 0x2236424866e9117 0xd22447c285061d))) (q (q (w 0x12bc24548919072 0x1a9e39786a69127 0x28244ac7270d71 0x225e1f283e100ba) (w 0x22663b484d10f2d 0x1d9244dc3a10911 0x21ca44ec31d0636 0x1f6c0b8489f8652)) (q (w 0x1e6426687688fb7 0x1dd427587709143 0x229627587b29147 0x229e3ad81190f49) (w 0x25c454c20f04b5 0xda61b485909157 0x163c2c683850a55 0xe0c1c38590915b)))))) (q (q (q (q (q (w 0x22c630a86fc915f 0x1d6c3dc849f0f49 0x8b411c85469167 0x22de39786e2916b) (w 0xd941f248b98e26 0xb6c09981789177 0x78c13e82ef032e 0x186c33c82fe917b)) (q (w 0xbbc0d082ec917f 0xbbe133834a85db 0xd2a460c5330bc5 0x6c441cc2671072) (w 0x231638c87069187 0x15fc407c80f0dc5 0x22e42eb48c78a72 0x232e39787029193))) (q (q (w 0x14542f0854b0b19 0x1c4c2ec85d709ae 0xf1c2b944d78e46 0x7a4466c5910b1a) (w 0x67c0d182ea919f 0xb6c088810885d7 0x14004805b02f2 0xb6c08882ec91a3)) (q (w 0xa94187411182f2 0x87411682eb05b7 0x26c04f800b0432 0x972468c8d10222) (w 0x8ac175809f05b2 0x17c0a2821b043a 0x207c450878911a2 0x3da10ec7990996)))) (q (q (q (w 0x1e0c16a86290216 0x17340d38603117a 0x1e8412f825b0c02 0x16c43bc80030f3e) (w 0x7e40fe80bb0a9a 0xbfc0ab85e70bca 0x19e4318872505fa 0x1a2c30d86110cda)) (q (w 0x3425483470d12 0x1e1c0058757113a 0x51409f81430266 0x133440f87a30f3a) (w 0x2ee08a821d0f32 0x2a44ec1e30501 0x1e2409f88bd8136 0x132c05d8059103e))) (q (q (w 0x57c1a040bb8f32 0xb5c06c82eb0916 0x1e1c18983110576 0x186c32c824703f2) (w 0x1d0c133834b0d12 0x132c3ce885d0016 0x254038821d0f32 0x2ec088808f0136)) (q (w 0x44642183468177 0x2346194821d8bca 0x132c3c448d38952 0x235405d881e91ab) (w 0x1bda05dc8a10f32 0x1c4c2ed48d59196 0x1794309872891af 0x172c3d048d98e2e))))) (q (q (q (q (w 0xb0c18748db8f36 0x21dc38a48dd8576 0x2386344834691bf 0x1d0a31dc63b068d) (w 0x862471c08f1072 0x23961878313045a 0x239e04a809b110a 0x18fc474c71f0bf9)) (q (w 0x7ec475c19d0006 0x14542eb41f383e6 0x23b623385d883f7 0x216c03888e30f11) (w 0xc541a348e39142 0x23c62d8859891df 0x1df2479c7270e09 0x132c42e477d90b6))) (q (q (w 0x238c3bec8a10efa 0x238c0d8877c91c7 0x1e1c04f88e68efb 0x238e26588a10f12) (w 0x23d646d82850522 0x1e7c12382610b1d 0x17841fe854b0a66 0x124424983db09be)) (q (w 0x16642cd84250916 0x196438187250d8a 0x1c5c30d86110c26 0x1c42ec87130e2a) (w 0x2c09f808f0e86 0x132c3c480950136 0x1d4446988248a67 0x132c42e853308ce)))) (q (q (q (w 0x1e743d1881f1142 0x1df43cc88f511b6 0x1c562d887a28a67 0x1df4299871791b6) (w 0x1df6130834a8a67 0x175c28b879f09ae 0x92a26bc6890e26 0xb9447181a703f2)) (q (w 0x19643818599050a 0x16c427584d70c36 0x2c3d0879b020a 0x25404d85cd0b9e) (w 0x1e8c3c4885d0f06 0x2ec26588a10f3a 0xbba05dc53300e2 0x2ec3cc44d78d12))) (q (q (w 0x14ce15288e68177 0x1e82412c5b10eed 0x23d63c188e78b9a 0x23de12387d30691) (w 0x23e62ff85fd0005 0x6c447dc29111b5 0x23fe1be836a91fb 0x4241f383e30b9e)) (q (w 0x240600280090742 0x240e08381050015 0x241630d866d05a5 0x5e2483c8770df1) (w 0x19240bc49019202 0x50c4804649827e 0x24262d8859a9203 0x23fe1f388ff07c5))))))) (q (q (q (q (q (q (w 0x19e4485c61b11c1 0x242c336490d85fe 0x8ac10d490f85aa 0x40448089029223) (w 0x23d42d888d29227 0xd40ed4915859a 0x3dc32787430a36 0x18a430980b3033a)) (q (w 0x1a3416a83e50c7e 0x69c01685ff0c06 0x17f4300834704c2 0x1de4001825b04be) (w 0x7e40fa81fd11b6 0xa44143828f03da 0x19b433c82fd05fe 0x58c4858783001a))) (q (q (w 0x244412e4163863a 0x24540b145fd84be 0x4cc00587870eae 0x4540a18145027e) (w 0x216c3c487a30f3a 0x207c45080bb0f32 0x69c488825e82c7 0xbcc08582d51202)) (q (w 0xf1422584c68bff 0xe841f18491091a 0x5ec07f80fb0016 0x23f43bc460382f2) (w 0x19b416a85ff05a6 0x9841a486890c36 0x236c0d887788bff 0x69c148825d11fb)))) (q (q (q (w 0x186c33682d505a6 0xc742ff83470d12 0x1d5c0be87428bff 0xd1c1a5832904ce) (w 0xb4c336861b0d12 0x24463bc88e5050a 0xc3c48bc68911dd 0x42433680d10c36)) (q (w 0x3b40d3802905aa 0x153413e879e9233 0x124c0af85e7032e 0xcb40d2491b862a) (w 0x2cc3cf819704f6 0xac29d83e50a9a 0x1924246800b0716 0xb4c142830f1236))) (q (q (w 0x184433686e30e4a 0xd2c344868b0c36 0x9740f6822b04c2 0x1e1c488891904be) (w 0x180c3a889010bfe 0x5e407689130f06 0x1e743d1878902c6 0x2ec42d881f1142)) (q (w 0x58e41982fe8177 0x1ee22ffc31d1219 0xd5a301c7950996 0x6c412546e38812) (w 0x186630c86829067 0xc842a1854b0bcd 0x1e8c3ab84f50952 0x1792341c3e706ca))))) (q (q (q (q (w 0x12a4190890d8b62 0x1a0c301c6030eaa 0x2ec09f81330016 0x207c2c988a10996) (w 0x12a419085e48d07 0xe7c09986029223 0x2ec02f8683103e 0x186c39188a10996)) (q (w 0x3b416946038cf2 0xa44450860302f2 0x180e33d86110cde 0x1664341c4e90a85) (w 0xe7c10b87170462 0x1e2411e824b0362 0x132c05d881f10ba 0xa4417981ed1142))) (q (q (w 0x1c1c33d86110cb6 0x16c038867d0c26 0xc743d146038c06 0x7b4148860305f6) (w 0xf8428684f48c07 0x131c1e483c50a86 0x10e406c830f02be 0x514248848d0896)) (q (w 0x207c3c48787073e 0x57e45084cb0176 0x1d5a263c5930c06 0x1e0c3d18133122a) (w 0x180e263881f1142 0x240828879042d 0x1244246844b0872 0x13d42a182310c06)))) (q (q (q (w 0x1e0c1cf82f30b9e 0x131c40f878902be 0x228426580bb0b26 0xf8c04d8858898f) (w 0xf242ba83570812 0x10c42d385430462 0xe7c248848d086a 0x1a0c27e46038176)) (q (w 0x24442f385d30a96 0x1b0c39186d509be 0x19e433d861b0c22 0xf8c17f835907d2) (w 0x26c254832107ce 0x4cc3c3800b0eae 0x4540a2805f027e 0x1e243d0839f0c06))) (q (q (w 0x228426580bb0f46 0x207c26388db03da 0xe7c27a8548898f 0x6c428146038f26) (w 0x186c12f86d30ef2 0xf9c3918359005a 0x2c190809b0bce 0x50c24987870eae)) (q (w 0x12240a2813f0266 0x13a42d3854b0922 0x1e241cf85490a8e 0x13e440f86030f46) (w 0x132c05d88db11ea 0x1782301c4c71142 0x186c24687230926 0x166442c8703027e)))))) (q (q (q (q (q (w 0x1e0c1f382910136 0x13e42e7850d0e2e 0x151c27484f50a96 0x1e240af839f0a92) (w 0x131c26580bb0f46 0x207c45086030b26 0x17c03085488177 0x131e1cf83e682bf)) (q (w 0x1522301c90b0cb1 0x1e6233cc05b00ba 0xe7c3c440bb8176 0xb4233ec85b103e) (w 0x1a3c3f3468390da 0x15f4369c6fd0c2a 0xff413585828dab 0x1c1e28b85da8e07))) (q (q (w 0x1a3a485c5630a89 0x16bc2f749118c2a 0x69c0f6825e922b 0x2476016825c9237) (w 0x96a48fc31b0c75 0x244437e49218422 0x17ba491c34b1223 0x173c27a49258ac6)) (q (w 0x23542ce49278b9a 0x1e7c13582910b02 0xfa43a187a10f06 0x158c3c3850d07c2) (w 0x13a449384f50a96 0x2ec2a485470626 0x207c33e8491084a 0x202e40582469253)))) (q (q (q (w 0x165a3e4c7b50f92 0x1c1426f87030ba6 0x186c30886c30dee 0x9ac12386590cb6) (w 0x1f243a187a10f3e 0x14341f083e90812 0x213c27484f506ae 0x12cc2498491084a)) (q (w 0x207c05d867d091a 0x17b4187821684d7 0x7b413585430ad6 0x216421a80d91252) (w 0x23c248848d10ba 0x5d404a809b013e 0x207c33e80bb00e2 0x247410b426b879a))) (q (q (w 0x192448081450016 0x12cc0c080b3091a 0x158c2b483570846 0xdf42a485430ad6) (w 0x21d2059c3e707c6 0x108e24483cd8966 0x249c28685d10b4e 0xf9c1f1837d0166)) (q (w 0x207c33e80bb04d6 0x9ae42d87888167 0x2a059c8a10166 0x11442e345698056) (w 0xd1c43682d28cb7 0x184433782d08cfb 0x1c162a589148e07 0x16bc2f947c98b2e))))) (q (q (q (q (w 0x1c4c26f88ed0926 0x122a26fc4670d86 0x223417d484f828e 0x21d637f86e890b3) (w 0xb242f7488d8cfe 0x8d412d49158bea 0x8cc12d49298462 0x24a42fa892b845a)) (q (w 0x24be0ee825a925b 0x97c0ee802903a1 0x17c12f493184b6 0xa4417e49338bfa) (w 0x24de39386e4926b 0x24e62a585af0be1 0x1c0e18087030cf5 0x24ee25984310911))) (q (q (w 0xf1c244859f0bdd 0x24ee49d8357096a 0x1de40d881f90e05 0xd9414889330f36) (w 0x5140058787005a 0x192424681150286 0x1e84059879d1142 0xf8c1f3837d1276)) (q (w 0x1c0e05d881f04d6 0x223617f888d0a71 0x24cc275877903f2 0xb43cd83150a96) (w 0x1e1c2e785f30bde 0x5143c1844d0016 0x1c0c21c81150286 0xf342448649091a)))) (q (q (q (w 0x2ec3ce893b0f42 0xdf440f88a10166 0x1c0e13583e707c6 0x185433f831b05fd) (w 0x113421c46158dd2 0x185630a853a8cff 0x15c2374c40907c9 0x241426f493b8b12)) (q (w 0x3fc1f2875107d2 0xa14068800b0ad2 0x1e641d080bb061e 0x5e4489878301da) (w 0x207c4508703028a 0x102c1e6490584d6 0x3fc1f2848b032e 0xab400585690b56))) (q (q (w 0x5e448983a101a2 0x207c4508703028a 0x241419a832f04d6 0x3ec005493d8176) (w 0x9e412e40ff81fe 0x239407f81971232 0xcbc19a81a5127a 0x244c3c189050666)) (q (w 0x2cc05d814502f2 0x9ac38183a11142 0x17f447e4905903e 0xb5416981a70522) (w 0x17cc2cf867e91fb 0x1d5c25b86490916 0x1a241a383150636 0x2ec47e866d0c36)))))))) (q (q (q (q (q (q (q (w 0x3b448287870166 0x9ac1d089130f06 0x24f64508703103e 0x137e1f283e909bd) (w 0x1d443cc80bb0ad2 0x207c13583a101fe 0x19b430d88a10e06 0x17c42d788ec8ad3)) (q (w 0x186c389853b0a96 0x19bc30886e50cda 0x24c41b084de927f 0x24fc0f681f90ef2) (w 0x2ec2b48649079a 0x2cc3ce87990716 0x1d4448989050f0e 0x207c13583a101fe))) (q (q (w 0x19b430d88a10e06 0xc5433d82fe81ff 0x23f433780ff0c22 0xa42fe877903f2) (w 0x24f408a813f0016 0x228407689130f06 0x207c13587030742 0x24143c380b30f3a)) (q (w 0x137e2a585f481ff 0x19ec17f853b062a 0x24ec48a45698dca 0xb40df83e5034a) (w 0x1de4499892d04b6 0x19b63ce81ed03f2 0x23ba33dc1810e85 0x19b42b486110d16)))) (q (q (q (w 0xe641d0813f0016 0x45440f848504d6 0x1e1c45080ff02f2 0xe2c059879d120a) (w 0x18522b4c0bb0e06 0x19b42b485f50a96 0x4cc242800b0eae 0x3fc0bc8115027e)) (q (w 0xe843ce89050f0e 0x9ac381838b0732 0x228405980bb103e 0x4ce291858a81ff) (w 0x15a6309867105a1 0x217413380711015 0x9ac047874310b6 0x144a308c8a101fe))) (q (q (w 0x69c0d8879b0a4e 0x1a2430d86590492 0x13dc1ef83cd0692 0x122c3c18315034a) (w 0xc4419988270922 0x1e1c14f80d90a66 0x18440f681f911c6 0x2c3a1813f04ce)) (q (w 0x8f404a809b011e 0x217413587990f3a 0x2cc05d885b103e 0x2ce07f80711142) (w 0x17d205dc1450625 0x1c7c35740ff88aa 0x10b4308c69704d7 0x16c43ca4613869e))))) (q (q (q (q (w 0x186e25586248c2b 0x1d2a312c40d09cd 0x9a432cc77f04ce 0x1cfc32c466d847a) (w 0x19c62a685e68cb3 0x1b5a357c54d0b01 0x1641f146d78e32 0x1c0e25683568dcb)) (q (w 0xf8a3a5c4ad0911 0xefc245477f813e 0x216e0d18282903f 0x162c2c781e70a55) (w 0x1c0e255870290bb 0x1bda3e4c7c90a6d 0x16bc2eb48a190d2 0x23f643a853a91c7))) (q (q (w 0xf9a42fc40710bd 0x10341f04905813e 0xc47486969227 0xdc0188697869e) (w 0x43408780e301be 0xa1c14788ea8063 0x38e20c8356806f 0x4363c284cf0f01)) (q (w 0x43e3a784cf0ea5 0xc4a20cc8550f11 0x11442f7474f854e 0x1e060d8879a8ea7) (w 0x1e163cb811f0ead 0xf82429c85309b1 0x12bc2f948e9873e 0x21b6436834a922b)))) (q (q (q (w 0x18240ce493385a6 0x207e40f84908c13 0x24ee06a83050295 0x201249ec7270c6d) (w 0x1ff426c493f8b62 0x250644a87308ffb 0x1a5a4a1c5fb08f2 0x23821c6c38d0726)) (q (w 0x1841d443938652 0xd1a4a2c48b0912 0x16942e349478652 0x21ac1a349498582) (w 0x252e1e4857290d7 0x1ae24a6c54d0a6d 0x4a423e87d5127a 0x11bc23683568d73))) (q (q (w 0x11be28a859088db 0x24f61a585db04c2 0x252a071c41301c5 0x253e2c8858b046a) (w 0x254616082c90619 0x97a4a9c11702d9 0x184372492f925e 0x1fd63fa816c8dcb)) (q (w 0x1fda4aac3150621 0x1ad4169495780ea 0xfb426e46b582da 0x256e0ee81ce92b3) (w 0x1ff24aec7310bf5 0x1c9c398495f8932 0x1784392c5fb0e4a 0x1a86350834e8e63)))))) (q (q (q (q (q (w 0x179a4b0c09502f1 0x1cd42fd49639086 0x136a4b2c6ff0e6b 0x1cb6396872f0d86) (w 0x17ec18086190e71 0x259e3eb89468e5f 0x145c46bc7f911ad 0x19de34a867692d3)) (q (w 0x25ae2fd82d30e72 0x25b61f1802707c1 0x1bf62be89650df9 0x136a4b2c40d12d9) (w 0x25b41b5496f87de 0xf1c273497187c2 0x145c27e49738792 0x1a6e34d834e92eb))) (q (q (w 0x257a4bbc02507c9 0xe6c4b8495f8992 0x1d2a4bcc35710be 0x4a423e474b873a) (w 0x1a7e34f834e92f7 0x11c24bec4d10bf5 0x894408497f8306 0x1846308834e9023)) (q (w 0x124235ec6c90d79 0x18c1d346c98292 0x17ba4c0c5450a86 0x26162de89838972) (w 0x1cb624c872d12f9 0x11ea4bec4931101 0x5ba4a0c5fb1282 0x25445e498780ea)))) (q (q (q (w 0x1f5626887d4917b 0x1cb2480c0951201 0xb8c48c472d899a 0x182e30580029233) (w 0xa306c60d0005 0x181400146018c02 0xe30380028c0b 0x672303c63f0339)) (q (w 0x190c0ce463f8c82 0x190e322819c8c83 0x76a0cec6470339 0x195c11441db8c9e) (w 0xae633582b88453 0xd3a322c699069d 0x1ce42fd434f8d3a 0x18c639386308bf7))) (q (q (w 0xae2114c7270451 0x1c6431642b98e4e 0x76e38c81da8c5b 0x18ca311c6ff0c45) (w 0x1c7c36646338d2a 0x189e38f86268c8f 0x1942325c71f0c95 0x1c84300464f8e3e)) (q (w 0x18fe390863e8c03 0x1812322c7210c89 0x1c4432046058e22 0x1946388869a8c83) (w 0x190a001c6f50005 0x1bd41a746438dea 0x18ae360862a869f 0x182a32bc6c10d65))))) (q (q (q (q (w 0x1b0434f460b8d82 0x1876343861c8cd7 0x1832334c6870cd1 0x784285460d8d0e) (w 0x1a1e22689488a17 0x14ca34ac4d10d71 0x212417e4533813e 0x67c29585908d33)) (q (w 0x217434dc573046a 0x1a7e3fc88088d3b 0x250a359c31b068d 0x146c40146b98722) (w 0x17c10c46c18a32 0x2406b88e48d9b 0x1bfe30586668deb 0x25c2388c97f09cd))) (q (q (w 0x1a6431b47198732 0x1c7e2b6885c8d33 0xf941f0805d0755 0x164411a85728e43) (w 0x8e42b847278b16 0x20264c187398be6 0xd224a1c3270c1d 0xd2a4a4c31d1222)) (q (w 0x34c21b497f90e2 0x262602d82189307 0x262e1a587df0bb5 0x163c2c582610a2a) (w 0xe36215838c931b 0xd1a421c843128d 0x14c42f0498f90e2 0x11e643b84790b2e)))) (q (q (q (w 0x1ad2298c44d0be5 0x21142f246b58522 0x21162d8849f0652 0x15d24c8c31510e5) (w 0x150c2a489938462 0x265e012800a932b 0x127c19488d90bb1 0xc544c748d98b62)) (q (w 0x157433586f09333 0x1b7c2904227844e 0x22e44a6463f8c7e 0x1b7e2d884eb0fe2) (w 0x44a45cc96d0015 0xc741a340418082 0x26763fc899b8d12 0x155e2ac85571005))) (q (q (w 0x154e2a985551005 0x17ba2acc32910d5 0x45424547398e72 0x10941c58488933f) (w 0x26561cf89949343 0x21ca4d1c5670b19 0x1a4c1a549a5863a 0x269e16485f48d27)) (q (w 0x223a4d4c2c90b8d 0x26a42fa488f822a 0xefc2a149a98bde 0x10be308842e9357) (w 0x14da1afc01506bd 0xd5a308c39109d6 0x1bca260c4bf0982 0x113c3a949ad8c1e))))))) (q (q (q (q (q (q (w 0x17824d7c9a90ea7 0x75c0ce49b18a9a 0x1576377855c9367 0x1b1c26e83e91279) (w 0xdf42c549b58e6e 0xe142c649b78702 0xd7c1e849b98b1e 0xf041d4435f87a6)) (q (w 0x165c063842c87a3 0xee440849bb8b32 0x204628b857d0b06 0x26f62d788ef0be5) (w 0x26fe1dc83af0a6d 0x27061a3883d09b1 0x12324d8c5b11361 0x171a4e1c149074a))) (q (q (w 0xccc10c49c58582 0x169418749c78626 0x18c10c45a58be6 0x272e18d88529393) (w 0x5b24e6c13b061d 0xe1c41b49cf8fe6 0x4e418849d18706 0x35c21c49d3842a)) (q (w 0xe743a589d5891a 0x1c9a1cec355095a 0x36437a474b870e 0x155c13883448deb) (w 0x179c2f285b90b6e 0xd44291872693af 0x276e212859a93b3 0x12324eec56d1351)))) (q (q (q (w 0x2406b89df8752 0x1fba4f0c9450872 0x26f440247ef87e6 0x264a4f1c5fb0fae) (w 0x264e2a185490792 0x1234212838b0f91 0x275424447c98916 0x15ac45a85f493ab)) (q (w 0x279609b848a916b 0x279e2b583330be9 0xc3418880d50559 0x1ccc462859693d3) (w 0x25264a4858293d7 0x6924f6c0e3106d 0xe3219cc3370672 0x3bc0b6438d884e))) (q (q (w 0x27c61e2835693df 0xc424f9c2a7061d 0xc941a349f5828a 0x27e62b785f093ef) (w 0x26544c9835513a9 0x203422489d49327 0xf841bf897093f7 0xe661cc89d493fb)) (q (w 0x200a4ffc231042d 0x11344064a0183ae 0xd541cc4a0388aa 0x15ee2bd834a940b) (w 0xf8a4c9c39f1325 0x281e1d1854900b6 0x1a8a2fbc6870bed 0x9c430746878c8a))))) (q (q (q (q (w 0x6b427f46a384da 0xe8c1f14a098a36 0x10d40a384909417 0x283e1e0858a941b) (w 0xd5a371c4030dc5 0x1d4e2b189d10ea6 0x1c9a34dc3c10d35 0x1a6c42e4a0f941e)) (q (w 0x2846182848a8d37 0xf9a509c665052d 0x10cc2454a1586ca 0x279621a89e4942f) (w 0x23aa4eec35513b9 0x7740e64a1983fa 0xf1e1e38356839b 0x15c238fc71f06ad))) (q (q (w 0x15ec2ed4a1b86aa 0x1b1c3ee868909ba 0x15ee39b87330ff2 0xbfa50ec5b110d5) (w 0x12b41cc4a1f908e 0xdfc4e887208733 0x19a435049d186a2 0x9844bf4669852e)) (q (w 0x288e06c84389443 0x28962dc85b70aad 0x2a08fc11f08f5 0xc42513c02901a6) (w 0xc6c4394a29841e 0x28b610883129457 0x231a517c31b0691 0x7b412d48c78a9a)))) (q (q (q (w 0x258e4b188289463 0x2702519c9110d5d 0x49430649c188ce 0x9943034a358242) (w 0x58c4144a3784c6 0xed42b04163863a 0x28ee24d89ca9473 0x67251ec317068d)) (q (w 0x137251fc26304ca 0xc4a520c4d50166 0x1caa521c311057a 0x4ec1884a458fb2) (w 0x9412881cc948f 0x9462848256839b 0xc42524c08904b9 0x74412f4a4b8422))) (q (q (w 0xb412f4a4d925e 0x29461cf89fa949f 0x294e24680d70911 0x122a52ac21b04ad) (w 0xf92227c44f0892 0x16b42e84a57813e 0xef41d54a5989e6 0x297652b83e714b7)) (q (w 0x15242a283c1074d 0xcd42d2848a94bf 0xc3a530c4b70276 0x24412e4a638552) (w 0x9a428b898a94cb 0x299e28881d09317 0x742534c02b0211 0x70412b4a6b83c2)))))) (q (q (q (q (q (w 0xc4406a830c94db 0x29c6119858e94df 0x29ce08c84d102dd 0x29d62cf844d0b8d) (w 0x1a6a53bc3cd0915 0xa442cc474b8e96 0x235646a857c94f3 0x14e253dc40907c1)) (q (w 0x9dc4564a7d8a96 0x8fc29c4a7f833e 0x1b6443a857f09fe 0xaf41a04a819162) (w 0xb741894a838466 0x21bc1a54a8584be 0x2a1e068800a90df 0x1244246844b13e1))) (q (q (w 0x296e52d83e493e3 0x175a544c31b121d 0x114c0754a8b8fba 0x7dc30540eb8596) (w 0x27fc2a14453947e 0x12dc3ab49ff8a92 0x6ac4754a8d8636 0x13ac2cb41ab8366)) (q (w 0x2a462a58546951f 0x166a1aec68706b9 0xa44168468791e6 0x2a5616085f09527) (w 0x15d23e9c7d30489 0x34c0bc4a978472 0x271c1874a99827e 0x10e4225848c938f)))) (q (q (q (w 0x2408446c98d92 0x240c0bc4a9b800a 0x237e46f85e2953b 0x1ba254fc44b0871) (w 0xe041f246e986c6 0x29da550c4090e4e 0x12ce1a984b30a62 0x11ba204c40906d5)) (q (w 0xc7c17d446f87d2 0x26c45d431f850e 0x1eb42d887ae8a63 0x2a961c0836a9547) (w 0xdaa553c5ef0f45 0x19c4754aa986fe 0x13ac2cc406580ca 0x15141e0854891d7))) (q (q (w 0x1dc040873c9557 0x1d9c03987408e7b 0xfcc2c1473d8e7a 0x2ab604087f68e83) (w 0x1512557c3290eb5 0x2a5c1884ab18ace 0x195254bcaab0a8a 0x265a0ffc1ff0c16)) (q (w 0x265e12d825700b2 0x814559c31114de 0x17c422a85c6956b 0x175a55cc5f5156f) (w 0x4f40bc48df91be 0x26400540fb81f6 0x2aea55ec0931577 0x9dc12b825d040e))))) (q (q (q (q (w 0x2aee06c8490840f 0x95a55fc2c30619 0x279a560c1e303be 0x15ae199856b156e) (w 0x10da4f3c33313d1 0x3fc2e344378896 0x2ade2b78a7e81ff 0x24ae102892b0621)) (q (w 0x171215dc2bb157d 0x126c3b240ff81fe 0x159c45645c58932 0x2b0e0718590957f) (w 0xc2562c5630b19 0x17c10d4ac781e2 0x2b2e12983129593 0x207e248881f0751))) (q (q (w 0x2a1c566c0a502f1 0x1d6425487ae959f 0x18543c945c58b8a 0x2b4e1e4857095a3) (w 0x152252fc21114bd 0x144c2e84ad58422 0xd441a984c495af 0x17162e288b2898b)) (q (w 0x844459c5cb09e5 0x298c06b8a6f0b5a 0x17c456985f295b3 0x10da56dc2c515a7) (w 0x6fc52444378906 0x1a0e34183448907 0x105620a841b06ad 0x9ec20dc2770349)))) (q (q (q (w 0x21341e684c295bb 0xf1622a84c1078a 0x86a104c2091561 0x67c560825d00b6) (w 0x15fa0efc1e303be 0x130e13481e38a2e 0x2762523c335148d 0xe24ecc35301c6)) (q (w 0x13741ea837b001e 0x2492007c3f10156 0x17d201cc563134e 0x1ff2055c5f1078a) (w 0x139a1bdc4d50166 0xe4423e43c581c6 0x107620e835687ab 0x1bf24d3c13b0915))) (q (q (w 0x12417f46fd8a9a 0x7e43f48801048e 0x2b860fc853895bf 0xf8a571c4930be9) (w 0x2441f14ae5873e 0x68c19f4ae7881e 0x201c39a433d867a 0xe14296433f89d6)) (q (w 0x14b611c88ac870b 0x201e3cc84670ea1 0x2ba61a983550841 0x95a575c3910f85) (w 0xfa42734aed80b6 0x20be109882e95df 0x1b2576caed04b9 0x78412e4af18796))))))))) (q (q (q (q (q (q (q (q (w 0xd445504af383ce 0xd441d587cc9543 0x22a604988a895eb 0x69257bc29f061d) (w 0x160257cc4f30382 0x1ba26fc49309be 0x16bc1654afb80ae 0xbf42f280dd050a)) (q (w 0x18c4424887702ae 0x1e43064afd8642 0x170c1ab4aff8d42 0x20fe18d883e9603) (w 0x25ea533c02d14cd 0x134c4c3497b89a2 0x13462688820930f 0x15aa1c1c38313a1))) (q (q (w 0x67c55f456b8346 0x1c661a8871893a3 0x25ba007c4cb001d 0xaa456c496f8996) (w 0x28ee2648a3a8553 0x297235cc4cf0d71 0x8c42b84a5d813e 0x27162d089c4957f)) (q (w 0x2b6603084850755 0x52e00280070295 0x13fa581c39f15cd 0x6c0db4b0589d6) (w 0x1e541f8874c8037 0x1cec1f88754836f 0x2bb4118821a8e9b 0xd442b94b0784ae)))) (q (q (q (w 0x1c40d3825c8ae7 0x2c2e36884f09613 0x10263bf84091209 0x2c360d085cf039d) (w 0x8e4116885114fd 0x15ce2b9852a90a3 0x23fa587caf506d5 0x17c4cb4b1180c6)) (q (w 0x112c21084e69627 0x85a210c35306aa 0x151458ac54300c6 0x2c6604d86e8962f) (w 0x1b94031887f10f1 0x2a43fc77f013e 0x2c7604e8b1b812e 0x15d258fc39f0f99))) (q (q (w 0x23fa2bac5451556 0x1e82590c0050746 0xe4429e4b238e2a 0x2c9e067814c964b) (w 0x646208840d0321 0xf921e5c3cb00dd 0xb92285c25d0a16 0x2ca600380cf039e)) (q (w 0x2cae2b780ff13f1 0x1d02596c4af0be9 0x11841ae4b2f8a2e 0x2cc6108854486bb) (w 0x1f12599c29d0349 0x1a1259ac7c70b62 0x24741f346438c86 0x22cc2d64685813a))))) (q (q (q (q (w 0xc44030814c9167 0x13944fe491d94de 0x2ce628b85d6966f 0x2aee0a38abb061d) (w 0x2aca50ac09d1429 0x3840324b3b8422 0x37e0ac815701be 0xc4259ec13b0919)) (q (w 0x1aba59fcb330662 0x96a483c671120e 0x2cfc1894b4184fa 0xcb414e830a967f) (w 0x2d0e02c800a8617 0x139a56dc1a315b5 0x286c2e34b4588e2 0x247250dcad31572))) (q (q (w 0x4e4185491d890a 0x2d0e0118b428617 0x2d1e2ba82350a89 0xf8a2b9c5731199) (w 0x24325a4c05b00c6 0x51c4cb47258e4a 0x2d3614882d29697 0xf5a5a7c32f061d)) (q (w 0x21125a8c7370d56 0x138c0594b5384ce 0x2d5e055858e96ab 0x5bc26881170eb1) (w 0x2d6e27587a696b3 0x2d763c583910f49 0x2d7e0d381ed04ad 0x96a077c0ef0ea1)))) (q (q (q (w 0x2d8600280250436 0xf4a5b1c0ef0f05 0x164232fc2470cbe 0x45c4f74b658822) (w 0x9a449184c296cf 0x1f4e3e983449247 0x8025b4c1ed0489 0x2dae17d82fd009e)) (q (w 0x1f6e13380730fb5 0x19dc2eb84fb1525 0x13ee3fc85fb0e26 0x2db6059818310c1) (w 0x11f25b7c45108e1 0x2d8c35a4a1f943e 0x72c28946b58f06 0x6fe0df825c96e3))) (q (q (w 0xe042c882611051 0x18d44104b739226 0x1e5c34487691132 0x1c42588b7302fe) (w 0xc844b1482187c6 0x26dc2a588210eae 0xdfc1e2849304c2 0x244c1ab83810b22)) (q (w 0x1104072432181c6 0x55c17e811f056a 0x2dc3188849112a 0x2d64005810b0c6e) (w 0x2440388097031e 0xe3c3c487cd12da 0x4a444c838b0722 0x54c1b787690f2e)))))) (q (q (q (q (q (w 0x14dc275829881cb 0xedc1dd80ef06be 0x261c3a1806b031a 0x20c053834280d7) (w 0x188433386a500d6 0x1814305860d0c3e 0x4415a80b911f2 0x13440ab815905fa)) (q (w 0x18cc30c86a910ea 0x1afc35d87d70c7a 0x4a4072847d0d2a 0x7f40fa87690f2e) (w 0x22643ce81f90ef2 0x1ae271849306de 0x1e8c39386710f3d 0x110436040838f3a))) (q (q (w 0x12f43ab8157056a 0x124c23d84fd0106 0xbf40fa853509ce 0x225443b86d705fe) (w 0x18dc31c86311092 0xdfc038879b09a2 0x1f341ac838106c2 0xe3c3c4885f0e42)) (q (w 0x4a444c838b0722 0xd443ce87690f2e 0x1cc3b4408386a6 0x29e05987f880e7) (w 0xd1205cc3251285 0x263a072c5db0fbe 0x264c43040ef8166 0x204426d42999132)))) (q (q (q (w 0x117423186a107ea 0xd7e11c8ab2856b 0x176c1d683770cd5 0x21d43ee85b70a76) (w 0x153439a87330d3e 0x16ec351870e871f 0x176c2eb845d056e 0x128435042b7868e)) (q (w 0xe942a443b7894a 0x128623189588777 0x1d0a252c1870e85 0x4d457b461f8316) (w 0x2dac0cc81b88c43 0x2d341488a93002e 0x2a0ccc80110d2 0xcbc0d246218c42))) (q (q (w 0x2c8c53c46338666 0x24457246678f42 0xfbc1fe87890e86 0x10fc30946a587d2) (w 0x10d4427461388e6 0x1afe04588ba8d77 0x13fa088c1110bc5 0x6e28b89750036)) (q (w 0x275c35083b30af9 0x16dc1b986a3144a 0x25d42eb85db0b72 0x1b643eb88770fba) (w 0x17ec4ae87331162 0x145c18e82710e6a 0x23604688608767 0x2046303864b0371))))) (q (q (q (q (w 0x14e2046c0910119 0x71c12e482190ea 0x2566266899c9287 0xeca092c12511f1) (w 0xece4d286a31616 0x22643e6843112f1 0x19042ae497990c2 0x1a2408b88be8abb)) (q (w 0x275e0c483470eae 0x1234512c4b10ead 0xe7c2ff8115022e 0x1e644ce88611132) (w 0x1e740f6876912b2 0xbec400899a94f3 0x263a4cdc7a10522 0x120431244cd899a))) (q (q (w 0xd5c1908727070e 0x226420684310e32 0x1e642ee898f10c2 0x2bde18e8769099a) (w 0x9c4136838f0339 0x237c2dc89a50dfa 0x1a821c7c54d063a 0x28d429d857d075a)) (q (w 0x1a3c0da88b71162 0xd1c48785ff0d12 0xd5c4eb836f16c6 0x2264218885f0e32) (w 0x237c2db838f10c2 0x2bdc3cf854d0a2e 0x13343cc852f0f06 0x86a1c7c31d0ed2)))) (q (q (q (w 0x2a842e4805b0346 0x103438c869d06a6 0x17744c788611132 0xc743b484cd0f32) (w 0x145c46f405b8f0e 0x16bc02d879f0a9a 0x236c279838f0b5a 0x7b418e85930b96)) (q (w 0x266c3c38a790a5e 0x1e1c18e878303da 0x21744db83e480b7 0x25c41a98320871f) (w 0x21844c74321881a 0x17fe04e800a8b93 0xe7c21a8b1d12f1 0x151a37ec8611132))) (q (q (w 0x29aa1cdc5650736 0x95c12d8591013a 0xe7c44c89a504c2 0x1e641cd840d0642) (w 0x172418e8769099a 0x16e42eb439b863a 0x145c3fc83b30e26 0x1d0c13989628767)) (q (w 0x151c57384930a96 0x226437e839f101a 0xe6c3cf83b310c2 0x172c46d84cd0f32) (w 0x164c3ce8769063a 0x193432a81988737 0xbf20ccc04f0c16 0x20043fc8b4d02ca))))))) (q (q (q (q (q (q (w 0x1e84148831d10d2 0x22620b2c31d11c2 0x1da21d9c861073e 0xe6c0b2c78302ca) (w 0x8742d785ac8737 0xe1c31284930902 0x1c6434e83210e4e 0x13cc18e85dd081a)) (q (w 0x1f2c1d085fe8b93 0x1c641ab837f13fa 0x2b9c13987428dfb 0x139c249848112c6) (w 0x10d4218885f0dfa 0x145c46f85af1166 0xc742e4879f0a9a 0x22642e4c79b0a5e))) (q (q (w 0x13343cc898f10c2 0xe6c2e58769063a 0x116c24986248737 0x17745918a1d043a) (w 0xe6c0b249798f42 0x1e1202dc78700b6 0x24bc533439b82fe 0xe6c17f81ed04be)) (q (w 0x3b408a88789337 0x21a44008b4d05fa 0x5c0cc49a58522 0x2a4c17e82fb017a) (w 0x1a244348801169a 0x266a0ccc291068e 0x266e04f8a5715ca 0x1e7c28b82731291)))) (q (q (q (w 0xfa4207840d0e86 0x20043fc80b31336 0x1e6c18e83470d12 0x140168a5c9293) (w 0xbfc0f6825f149a 0x2cc2e4899b8736 0x27c18e88010ff2 0xc7447089490f3a)) (q (w 0x2a22e4c78700b6 0x13f41e7835b00ca 0x13a42e982611412 0x152c2d6898d0b1e) (w 0x1d5c07185af0b72 0x12c4255821d0bce 0x2dc21a848b0926 0x24c3a1800b10ce))) (q (q (w 0x1f44038808d0132 0x1a3c311868b10ee 0xd1c34487f90166 0x118423486a0879f) (w 0x181c114855b0062 0x19430688f904c2 0x69c0da81ad04ba 0x4740bc80ed121e)) (q (w 0x18b4345811505f2 0xa1c18e83470d1a 0x16bc0754031851e 0x192075c45b10d6) (w 0x37427481551412 0x10c42e084590b5a 0x2bf424980eb078a 0xb540d2813f01e2))))) (q (q (q (q (w 0x69c0ee827702f2 0x7b412f825b1262 0x1d5c19e803105fe 0x5fc3a1875105da) (w 0x21a42ee818516da 0x1a2c31887d11002 0x1fe420c83cf0166 0x17243c483470d12)) (q (w 0xa1c18e805b0f36 0xc63c18787051e 0xbf4076811502f1 0x1e241e7803105a6) (w 0x1fe420c880110d2 0x16c18e83470d12 0x17243c1879b0f0e 0x1960c287428063))) (q (q (w 0xc43cf85170fde 0x1a3c3fc88b10166 0x1e1c18e83470d12 0x16c2e487890f36) (w 0x60c05940318b96 0x3761f8874280b7 0x21dc17d88c10ccd 0x1a2434588011196)) (q (w 0xa4418e8199068e 0x8f42ee87170f42 0x1e0c01885d109f2 0x27c4cd40318f0e) (w 0x20043fc80b30832 0x4760bf875681d7 0x5bc17f80711461 0x666200871882ab)))) (q (q (q (w 0x210417f8b5f05a9 0x6d631b86391092 0x17ec31e861902a9 0x8a61aa839882ab) (w 0x1e6405988070ffd 0xbe624f879685db 0xcf605988070ff9 0x1e0c1cccb630cf9)) (q (w 0x156e0d382d0879f 0x23e22e0c18d0f31 0x25643cc45c981ea 0xf3a2e9c7870312) (w 0x45c31d43cf863a 0x174c33ec7570c77 0xc740188285079e 0x3ba1e7c7870ed2))) (q (q (w 0x8022e9c31d09aa 0x124c29785e70442 0x2c06c848b103e 0x21e432980990126) (w 0x5c076860502f2 0x1e1408d82d105a6 0x454142823d0eae 0xbf417d817f009e)) (q (w 0x1a2c434880110ee 0x174c3cc83470d12 0xc7401882850f06 0x2b12018c3cf0f0e) (w 0x26e4260411b8a4a 0x2b8a1e7c56f0bea 0x1b1c2c084db0a96 0x174e34786911162)))))) (q (q (q (q (q (w 0x7ea3f7c3fd0696 0x23062f7858d0b5e 0x1b8c17b89870f11 0x14a40d3859105a2) (w 0x19dc1ab81a5160e 0x16fc2b685630c7a 0x17cc2fa85fb0b7a 0xc43d187830f0e)) (q (w 0x6842e581d0921f 0x16b44c181129293 0x69457c803d03be 0x158c5838b611292) (w 0x57445789b90bd2 0x243c25b84bf0982 0xc43d183cf131e 0x1d0c3b48a211332))) (q (q (w 0xf60c480b3030e 0xf43cf82730fdd 0x2cc3cc87431332 0xc43d18189030e) (w 0x21342b1806a807b 0x16fc2f985f1122a 0x9f413b8195034a 0x25fa035c7570636)) (q (w 0x15b4236862510c2 0x5762df82610bde 0x574257889912fd 0x576130827d032a) (w 0x18343ce81fd05fd 0x1e5c1fc86a10d4a 0x28ec3f684a70946 0x3d4089845b1396)))) (q (q (q (w 0x1b1c4a980ed01e6 0x1a2434886351002 0x2c41a480b30f32 0x5743cf8283031a) (w 0xcec0d082c3058e 0x1d5c08b831b0466 0x2c613087870ed2 0x1e5c44c8083143d)) (q (w 0x2454249884d0ac6 0x6942df85f30be2 0x9dc13d806b032a 0x1d5c08b831b04fa) (w 0x172c3cd406b8ed2 0x152c2bf85170107 0x1a5a089c2610bea 0x3d402183f9088a))) (q (q (w 0x174c1fa885301e6 0x2cc3cc895302de 0x55c0ac86890c6a 0xd243458631022e) (w 0x110421740438636 0x1a408f87d50182 0x1d0c1b787971132 0x10c0c6884d095e)) (q (w 0x44c249815902ae 0x18d435b86311162 0xd24344868b0d1e 0x1e0c058806b0f3e) (w 0xc6c01887a30b26 0x1da401e8757022e 0x552021c2610f0e 0x1d5c035c1170636))))) (q (q (q (q (w 0x1da405980b18f0e 0x17ac071858e8227 0x11b4312411f8b7a 0x17bc058856d10c2) (w 0xc43d1811f0ed2 0x17b4271858e8163 0xc43d181130162 0x1d5c059806a8163)) (q (w 0x10c089406b8ed2 0xddc2354113807a 0x15fc2c18443076a 0x1e6c28b85d701ca) (w 0x1a3c3ee88b10b96 0x1d0c13983490d1a 0x1e7c08984d5031a 0xc6c021810b0162))) (q (q (w 0x2c63c3803d0eae 0x29aa072c9b90799 0x142c2b18b07004a 0x172c20685910b1e) (w 0x261c31a88e08227 0xc43d181130f12 0x15fa089c18d0e86 0x1e6c28b85d71272)) (q (w 0x1a3c3ee88b10b96 0x1e7c13983470d1a 0x1ac0c687430226 0xc6c01887a30162) (w 0x1da401e8757022e 0x288201ec0430f0e 0x1c142bf40438166 0x1e6c035c5170bae)))) (q (q (q (w 0x1e7c3ee88b10b96 0xd0c13d868d0d1e 0x12f413083150672 0x160422d8aee8163) (w 0x1a3c3ee88b10bb2 0x9ec3cf834b0d1a 0x8d42d785bf034a 0x2c42fa85f30a96)) (q (w 0x9843d18043097a 0x1c448d82fe8087 0x18d4400816b10de 0xc6c08b83430d12) (w 0x1da413080430eae 0x2cc4cc40438f06 0x44e40388048163 0xcf208fc0b30b5e))) (q (q (w 0x47c2f981578926 0xc43d187990162 0x2bb42ff825c8163 0xb540d387f910c2) (w 0x21a43ea879713ca 0x2d8c1a386890c6a 0xc5408fc7830ed2 0x1e1c3b48b630086)) (q (w 0x57601887a3097a 0x7f63fa82f712d5 0x279442f86fd09cd 0x7f443088990b96) (w 0x5742f985bd023e 0x1e0c3d180b1097a 0xf43b48b630086 0x2a22058c7870062)))))))) (q (q (q (q (q (q (q (w 0x45c0da816b1612 0x10c05887570636 0x1e0c3c3803d16c6 0x181a01ec7690062) (w 0x2cc4bf40438c96 0x47e0c480b28163 0x2d3400b81d71021 0xc5c18c829105a2)) (q (w 0x6d608f898e82bb 0x19dc4bf84fb02b9 0x257447985990bf6 0x8f43c187a10522) (w 0x1e8c18a85f30b5e 0x47c0da87870062 0x18ec3b4415d807a 0xc6c3c187a10522))) (q (q (w 0x1e1c01e815d0eae 0x1d5c08b891e82bb 0x5741428769036a 0x61c57841b58f0e) (w 0x68c16081610bf2 0xaac00480d50196 0x16842f940cb855e 0xc6c3ab80cb03fb)) (q (w 0x1e1c0ae81b5062a 0x1e82065c0310f46 0x1e1c1428291007a 0xe643b4415d8f06) (w 0x1a645b341b58f06 0x16bc4ed42ab822e 0x24ca157c9150916 0x1e0c3b48b6304c2)))) (q (q (q (w 0x1e8c0fe803c85ef 0x57406581b5062a 0x72c12c403d8062 0x13ac03881ed0f36) (w 0x1e740b583010016 0xe841cf8115026e 0x1e5c430848b0912 0x1ad20b5c7690faa)) (q (w 0x166c212816b133e 0x1e5c2f985af0b32 0x185c42488f30faa 0x1e845a686750cde) (w 0xc6c3ab82f7007a 0x32c5b181b5062a 0xc43d187830f0e 0x1a5a01ec15d0ed2))) (q (q (w 0x134065c43d075a 0x136426d80f301ea 0x1f54268897b08f6 0x1a0430b86bd0d8e) (w 0xdbc3cc812905fa 0x12dc26084bd0f2e 0x47e2498769023e 0x5ae05984af1131)) (q (w 0x1da43c1811f0cf9 0x3d402580ca823f 0x11ec26c84db01e6 0x5b40b7830112f6) (w 0x18d440086b70d8e 0x32e09486890d22 0x134180884712f5 0x3cc07a88f90096))))) (q (q (q (q (w 0x12e094816d02de 0x12c303826f0949 0x9bc1c883fe8097 0x67435186ad0402) (w 0x19ac35086450caa 0x136c029843d075a 0xc044bd847b09b2 0x18d442488950d86)) (q (w 0x32c1a5804b0c6e 0x1e5c1b787990252 0x1d5c25b84c1097a 0x47c18c831b062e) (w 0x124c3b4823d0f06 0x10f4500404b82d6 0x11ec16784d90632 0xd1c51e834b075a))) (q (q (w 0x273c44a88410d86 0x18dc31c86350196 0x1e6409487d50d2a 0x130425e879706de) (w 0xaaa029c493096e 0x2d8c02987570636 0xf40b5804b0ea2 0x1e8c3c1878702ba)) (q (w 0x5ec01ec7690062 0x1a240bf80a68097 0x44a029c03d068e 0x17cc2d7817f0166) (w 0x1cba065c0310f46 0x12c06541138256 0x12e0298315007a 0x1e1c0258a2b0ead)))) (q (q (q (w 0x29c344405384c2 0xf40c18261145e 0x29e02587570f0e 0xea2065c27b0f3d) (w 0x47e24681791536 0x3414781f51431 0x45443382fd05fe 0x1bf428d8789023e)) (q (w 0x116c21a85db157a 0x22cc273844901d6 0x15b402981970f3a 0x1e7c13e85630b12) (w 0x17bc3cd854b03c6 0xf401887a30b96 0x1a343ee86891002 0x1e0c1a1868f1162))) (q (q (w 0x1e1c3ab831b014e 0xaf416482b104c2 0x14e119804b0676 0x24c1e085630751) (w 0x5e42f7848d0506 0x1e1407680b3030a 0x26945a685fb022a 0xb2402987a1126a)) (q (w 0x1e8c119833b0342 0x21a43eb803d0062 0x1e0c1a186891002 0x1e1c02587570636) (w 0x78c065405384c2 0x16fc2a58235034a 0x172c2f985f50f36 0xabc05940a784c2)))))) (q (q (q (q (q (w 0x24d42fd81150f0a 0x14c05387a10522 0x20043eb80310f46 0x1a3c45886891196) (w 0x1d5c18d87830686 0x14e13087870096 0x742053c7d7068d 0x2c1c5b0833b0342)) (q (w 0x1e8c46085630472 0x32e029804b0062 0x1aa08fc0b30bf5 0x47c0c2874304e6) (w 0x172c3cd80cb0f3e 0x1f5c01e80310f46 0x1a3c458868d0fba 0x12c3ab831b068e))) (q (q (w 0x2d7c17d406b8f0e 0x1ac3d082911526 0xd1c34488691002 0x12c3ab831b0f06) (w 0x3ba029c0530f0e 0x175c28b879f078a 0xd1c22d868d0fba 0x1e6c2d785bd10d6)) (q (w 0xc43d185cb0be6 0x1e1c02587570636 0x454157406b80a6 0x269449a80b30832) (w 0x1a2440088cb0ff2 0x1ac3d08291068e 0xc43d1878300a6 0x12c3ab831b007a)))) (q (q (q (w 0x141c42e404b8f0e 0x162c3c48a57136e 0x1e6441f83e907e2 0x61401e40538166) (w 0x136c05386ca80d7 0xfa442680b30f32 0x29e249858f1372 0x1b1c26d83fd0cf5)) (q (w 0x27041a387510d22 0x12f40ab87988197 0x1e8c01e804b02f6 0x18c2fe411f8062) (w 0x14c533856304be 0x1e2404f80310f46 0x1e64059883f07e2 0xf402584930f0e))) (q (q (w 0x1e2404f8a5707c6 0x9f413d874307e2 0x2cc41f83e9007a 0x1d5c3cc804b0926) (w 0x14e1308787023e 0xff43a18181100d 0x20fc4e580530f3e 0x124c01e80b30f32)) (q (w 0x1e1c08f87570096 0x146c0ed405384c2 0x19043028033035a 0x80429780ea8067) (w 0x172c3cd80330ca6 0xa1c1478047043e 0xbfc17e81590f42 0x1a344008631126a))))) (q (q (q (q (w 0x1d0c51786890d16 0x14c257806b0f0a 0x1e8c11e878304c2 0x12c249803d0062) (w 0x1e1c08f87570636 0x2d842848a6a8067 0x158c2b78b070b22 0x1b1c26d80a707d2)) (q (w 0x32c1a3879f0d22 0xc43d180b30f32 0xc6c0258493007a 0xcc3c3811f0eae) (w 0x21ec20c87f8808f 0x1a2440082ff03da 0x11c2578785068e 0x12c01e80310f46))) (q (q (w 0x1e1c08f87570636 0x2b140ef40318066 0x26e45ab403383d2 0x9242298832807b) (w 0xa1c14780f502d2 0x21a40d882d105aa 0x172c344879b0fd2 0x1e0c0b2899d068e)) (q (w 0x1de43c38769063a 0x13c2023c7a30062 0x64125850303f2 0x191c31380f70022) (w 0x2a4c143828f146e 0x12e0d882d105aa 0x1e8c3c380b31339 0x1b3c2788a0880a7)))) (q (q (q (w 0x4447c860b0c0e 0x91416a81f703de 0xa3c3f488690fa2 0x22443448291050e) (w 0x6c418e88290d06 0x29e133806480d7 0x2f436881f70c19 0x24d427682fb035e)) (q (w 0x199c1488a93169a 0x200446580830f42 0x1ac414868910d2 0x14bc0238053014e) (w 0xc43bc87a3063a 0x20aa035c7870f06 0x7e43d181b1014e 0x13bc57040cb8f3a))) (q (q (w 0x182c30386cf0aaa 0xc7c148828f11f2 0x200445b8adf05f6 0x20ac34481af0352) (w 0x29c0fc831d1052 0x1e0c035879d0196 0x1e8c02380530ef2 0xb42023c7870062)) (q (w 0x6a4168406b90b2 0x3ae0fc879c8197 0x49208fc3d30f11 0x3cc2e441218242) (w 0x18345858a08824b 0x1e7a095c28f006e 0x111c2dd4157958a 0x12c23388ed0ffa))))))) (q (q (q (q (q (w 0xdc30780790e1e 0x92c122801104ca 0xb4416a8a9305ea 0x198433b87dd0dae) (w 0xc640d885fb0e66 0x3bc0418037862e 0x11c2ee80b30f32 0x1e1c3c180310ef2)) (q (w 0x182c0fb81128097 0x16742d980c1085a 0x195c4ae88f30b32 0x206451c853a8227) (w 0x182c085805105da 0x1cbc09080bd01ee 0x1bcc08984ed03f2 0x181c307862b0c8e))) (q (q (w 0x2a4c06581af033a 0x25ac49b87d70cee 0x1e84148895d0bf6 0x1de43c180370096) (w 0x2cc02385dd0062 0x3bc18b83190f32 0x228416840378f0e 0x55a025c1b10986)) (q (w 0x140413085150a2e 0x32e00880190492 0x67427685b50b31 0x1e430540ef8d9e) (w 0x158c2c7407980fa 0x1e7c3a1841f01ef 0x42e130826904ce 0x1f4409580cb05a9)))) (q (q (q (w 0x7dc0f787e910d2 0x42c1a287d30d12 0x1da2065c1b10f3a 0x20ca089c079030a) (w 0x28fc3a181130c06 0x32c0fc87d304ce 0x32e0d88287051e 0x1a0c035810b01d5)) (q (w 0x1ac14880ca80d7 0x99c30f40cb8362 0x6c417a881d01d7 0x44e065831b0eae) (w 0x152c2b1804b0f3d 0x1943b4404b8bea 0x20cc122816704ce 0x12c3ce81f90602))) (q (q (w 0x19dc32e88490bf6 0x44c16886730cde 0xc5418d8757097a 0x23ec025c1b10196) (w 0xc43bc8047006e 0x236a065c7870f06 0x7dc0f7860b01de 0xb4c17e82fb017a)) (q (w 0x1a2443488011196 0x12c3ce810b068a 0x12e03581a9035e 0x32c02581f91069) (w 0xc43bc8047006e 0x2262023c7870f06 0x2d8c3b4404b82fe 0xb4c0bf818900d7))))) (q (q (q (q (w 0x32c075878310da 0x1e1c023831b0eae 0xc601b80310ef2 0x47201bc40d0b21) (w 0x173401840478636 0x3ae20b841c8197 0x2142077c17d0ead 0xba40d28b2b04ee)) (q (w 0x2a54172411385ce 0x1a5450f80ed062a 0x9340d280390926 0x7b42b1803104f6) (w 0x17c208ec7870252 0x9ec019412b8586 0x4ae162812a8067 0x1c4c34488071369))) (q (q (w 0x55e05987990ff2 0x5c40b780190241 0x96c28d80710c0e 0x7b40fa833f09fe) (w 0x152c5838539034e 0x18f40d082b1115a 0x1b5c4ae89370bf6 0x1e5a090c4eb0e66)) (q (w 0x4744398039151a 0x4763c3826115ba 0x2bcc03883db023d 0x3dc56288ad07d2) (w 0x242c2a1838b023a 0x1cdc3558ab70ac6 0x6f45768a54823b 0x1e743be8121034a)))) (q (q (w 0x55c3448113023a 0x23d43cd8ab70ff2 0x1da42e785cd124e 0xc405982cd0f0e) (w 0x1acc3ab41138f3e 0x1fe40ab868902f6 0x14c05987870226 0xadc1a541138f3e)) (q (w 0xad208fc6890e26 0x9c413683170c1e 0x10c00d41218bb6 0x13ac138826d062e) (w 0x47c36b834b068e 0x145c3fc87330d12 0x1e1c01882cd0f36 0x37))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,479173073410974450647488144720672986374158),(13,569508637697188502578465062958),(24,1523894),(25,9335137971074227364009),(27,1085495068646301872),(28,1139543212648267957),(30,1139543212715114672),(32,4381495706021261461097490666356870),(35,123705728933947),(37,123709689143391),(41,16913268922),(45,10671562847),(50,15100796944),(53,100066162573335),(57,86864572850191),(60,1823983689688825871),(65,1990758),(70,96216999387231),(83,123705728835631),(85,1139540462124204220),(88,1835056),(89,1835103),(92,224858516987944),(93,986391134678106271),(101,1990842),(110,79171347423311),(111,5760432126539666074735619711574022),(113,132506252378321),(114,9335137998564434337968),(117,132505379938449),(119,10671497244),(123,1139543212648169648),(125,842260551761551502),(127,1103514965451964596),(133,1139539913440895023),(134,981897980679020598),(135,981897978665754648),(136,68727262249020),(137,123157785993328),(141,9335137998015349260457),(142,42041724009313784570677731963282636831),(144,34349392293530926163235418830295309218501217443889),(146,1751930493697449994),(149,139104060121269),(153,1085497268072218825),(165,837756402579759239),(170,53199192846840836311474202),(171,16175071384),(175,129207784136843),(177,562982392235900954),(181,139103053267039),(200,8892272009660182266008),(204,1035951624051876045),(206,222104838832168),(213,31131758528153741401669642),(219,9298086833846011830353),(223,792729753027199111),(230,100067437764751),(237,15532626910815719833608),(241,1657386792527913008),(249,32340684347767820887670790),(253,25234841716),(255,17531121683048928624328710),(259,8892118868581690892434),(260,1085496717980590253),(270,68727262117948),(275,33853944816845430664527933),(276,1089994819580321997),(296,1049465718582927530),(309,3187027),(332,76171255940846431782551647),(340,9003105586046356021395),(348,15385107008019447037972),(349,102816753819818),(365,846779546565034131),(373,12416630957),(375,21475221521),(380,119855156797469),(389,6899906541816393212043),(400,596756620472148324134830448699),(415,4243233078744483151910),(423,220457719136328),(430,26901477520814156690956294),(431,8744598960837414461610),(436,72846340956976084891861126),(445,6510313560),(449,9335137988668561154249),(450,131957033410728),(454,34759974995184208725999622),(455,8892393619497860849806),(457,27649875997),(461,1013429773596581915),(462,1090000317541212365),(473,129206240657503),(475,1837537373954220104),(477,1058470171944239243),(482,1085491220020134100),(483,130306356682952),(485,1067447680156934282),(486,139103053766856),(488,1067481768373346442),(490,104576031423286146071388186),(516,72846267066411499455242374),(522,123709286916241),(524,14631419999),(525,1085466478122492072),(528,72543851184605551442641040),(529,1139531116342493384),(539,121510196109458),(551,120411087610010),(566,123709622419609),(567,132502963167313),(572,567652471836953652352421959925243681923154),(577,792729753027223687),(592,1585320401457242185),(601,1139531116543705242),(608,139103053611165),(610,1135028616763613340),(611,1058466322848465038),(614,6510051359),(616,1288079525166702606),(619,27649237009),(623,111230510303786039700488240),(662,8892366575357960495272),(664,1040445877024710791),(665,70729798241776068778418319),(681,37782953735096574841094184),(683,37783101318056363772248104),(684,68727262085149),(685,170435509936178),(686,33853944816841031007174696),(692,231450889044006),(693,1139543762403811501),(697,623994626325274099663716581544),(698,9298240006267967209642),(701,62128917299288),(722,76473524199153047258488986),(736,10268844128),(738,1135030266030686301),(763,9335115471769533120691),(765,3539038),(766,8633913992245169733770),(768,216055242899462),(770,218254266155014),(771,213308745809960),(772,34456525915544702910005266),(773,222652312666118),(774,224851335921670),(775,224853617901608),(776,109412029912708484048838735),(777,3505300254404993679378),(778,1135020363647705166),(779,3514655),(780,3547451),(781,1013431426891784399),(782,3350793),(784,6936818044361449226374),(785,3481873),(786,1085491220020134095),(787,3186967),(790,3449113),(792,3416349),(793,139100906021032),(794,3383583),(798,3547423),(799,33853797224871843798024232),(801,174276083023912),(804,990912325216264334),(805,3186983),(807,3186987),(808,218258695880776),(811,3318099),(812,131953073455153),(813,134706416525492),(814,3481903),(815,232756908816962640674497576974),(816,3547439),(817,3186995),(820,207996898847108949220239237138),(821,222656742391880),(822,131951059410991),(824,14020088508102268911676),(827,3547447),(828,129207784038539),(831,134706416476306),(834,932356185352691847),(835,1878064824006098994),(841,62129386946608),(843,3099395317538511470598),(845,76171219020333936612565192),(846,76171219020333936612573384),(847,7785480286),(848,224306009833544),(851,3383631),(852,3481935),(853,3514703),(855,13577366650333239574576),(859,3383643),(860,481935743771099215),(861,1094495670428459155),(862,3514715),(863,1040445877024596103),(864,3874280172425214066732),(867,3514721),(868,73148092670419289255329931),(870,1053937981860438171),(873,24764096529),(874,508966138500743185),(876,3481959),(879,37783175123059703584325706),(881,132505379938511),(882,114363102093451),(884,1085481323139809415),(890,1053958323832209555),(895,168776242905094),(897,123709890977992),(898,139102985822317),(899,206715770167384),(904,8302025741649512562847),(906,16912392307),(907,16912392294),(908,1035948324778795213),(911,9335137995265295384776),(912,8634058125577939419334),(914,563013181648896060),(915,9298244509318241714380),(918,563003285842821151),(919,423370803921633306),(920,563013732344250460),(921,3440734),(922,3473502),(923,3506270),(924,9335151511563212128460),(926,927828394320977935),(927,95667176218673),(928,13577312602188029493265),(933,623994626214575613678271955147),(934,7600761199081552486428),(935,1094477526070542490),(937,1139543212648243404),(958,2621617),(959,936862535503962271),(960,126447528566823),(962,119857236893723),(996,7505387898412236316570225952514146),(997,977397681265098894),(998,113813011112078),(999,13577587343757813801040),(1000,3383655),(1003,3547457),(1004,3547184),(1005,423364205576634385),(1006,3449209),(1007,3088705),(1008,21542895720),(1009,7785480240),(1010,508966138500808752),(1011,21475762193),(1012,3383599),(1013,522470889397878864),(1016,1693417239149863000),(1017,1292586425678266448),(1018,51679127093270),(1019,51679127060494),(1020,3383390),(1021,522479686094930008),(1022,53332622934104),(1023,53332622901328),(1024,3383611),(1025,3099395317540793450536),(1027,15033630809),(1028,626471413208890032881827225804),(1029,26391433527310),(1030,1058466873409683663),(1031,3023211),(1033,1058448728514674830),(1034,103366643630123),(1035,1094478076094898346),(1036,21475762223),(1037,8855419025868775497821),(1038,26391433527334),(1039,8634062630277010899082),(1040,1914089222441812010),(1041,11142315338119512449038),(1042,1134993975368638494),(1043,1094477525801844870),(1044,175930249535536),(1046,4612194984016065790000),(1047,1062978716488294539),(1048,139104596893867),(1051,1139543212648366288),(1052,25841073528846),(1053,1139543212648317130),(1054,2892097),(1056,3449143),(1057,25569501213),(1058,563013181447208989),(1061,102814874558598),(1062,139103322218696),(1063,990912328639144083),(1066,14630510671),(1067,932332543839166598),(1069,1080963428250878096),(1070,1085497268005109960),(1071,123709286916303),(1072,13825720415),(1073,986375739971616902),(1074,120407194820742),(1076,3383607),(1077,7785349180),(1079,30239791300630),(1080,2629726),(1081,6308724784),(1082,3481963),(1083,3416445),(1084,932341340804694166),(1085,932341891634380959),(1086,213310893555784),(1087,7674777880403098460299),(1088,53332622934096),(1089,986391133402873998),(1090,102815008776326),(1091,1058448728581857446),(1092,788217356300238987),(1093,842269348257251467),(1094,32644945174212514352021530),(1095,103366642786331),(1097,1139534415481421978),(1098,3416411),(1099,62871780463815627174445190),(1100,14631026783),(1101,990912328639307915),(1102,833263249520951440),(1103,68725785362461),(1105,8929278060856559296542),(1106,8634085096041432768608),(1107,8265123215508995563547),(1108,842269899086880907),(1109,932347939015483531),(1110,1085497268004847784),(1111,132505715417264),(1112,3481969),(1113,1099011915446370482),(1114,1139539913106604205),(1115,3383659),(1116,936862535503724682),(1117,1040445877024571527),(1118,113810124980367),(1119,1860019635412615194),(1121,463901001343180814),(1122,3449203),(1123,37783101309060161378582570),(1124,24361468008),(1125,3383667),(1126,9298244509318241452204),(1127,76171219020309195453202601),(1128,68727262117917),(1129,68727262158877),(1130,1670897591410032720),(1131,6980091992),(1132,563013181447536669),(1133,933990),(1134,102816753819802),(1135,563013732344332348),(1137,25234940008),(1138,8633918497494601515146),(1139,1499250),(1140,1058466322915647686),(1141,13651113095330943262770),(1142,206715971444761),(1143,2621629),(1144,1666400589322141746),(1145,3416435),(1146,933942),(1147,270242369075757070),(1148,213856219643910),(1150,1914089222441615402),(1151,1035941727305842822),(1152,986402128519168139),(1153,100615985488010),(1154,932356186829086879),(1155,37783101309053563100954672),(1156,1666400589322010674),(1157,1139543212648317098),(1158,1711436585595797564),(1160,3023169),(1161,1085491219147604166),(1162,1139544861244612796),(1163,3375293),(1164,6899834469377740300343),(1165,96216797241383),(1166,547230857286301562250231775387),(1167,32438948700186),(1168,1058448728581857422),(1169,62129655570479),(1170,1139544862318485724),(1171,1859767),(1172,130303873360014),(1173,842269349196808334),(1174,1139531663749259406),(1175,96218677321870),(1176,8486322025257252348046),(1179,3416427),(1181,6973675491067398676618),(1182,1693529397926690904),(1183,68727195025496),(1184,423388948615282714),(1185,824255500577259655),(1186,8634067138824709456076),(1187,21475860509),(1189,1135037413930541228),(1190,13356005721448725102666),(1191,9298244509318241820880),(1192,134702725243050),(1194,102815746965565),(1195,423381797762678801),(1197,1035925232752582790),(1198,3407966),(1199,68725987041368),(1200,932332544376094859),(1201,4612172457768705810480),(1202,1085491219147604103),(1203,29059162141),(1204,62129319952472),(1205,51680737902614),(1206,114363102478471),(1207,1585329197751697487),(1208,1035942277397692616),(1209,130307229155533),(1210,1612350795918622790),(1211,936862535235461255),(1212,8929309622894569955388),(1214,121502545199184),(1215,770096),(1216,8707921672962785788108),(1218,1139544312227045589),(1220,1053937981860438159),(1221,62129319903279),(1222,132506990542936),(1223,770108),(1224,12684345392),(1225,76171255940846431783051471),(1226,76171182131347190535807180),(1227,792729753094414482),(1228,1548382),(1230,8389378107),(1232,120960976576587),(1233,1085496718383251629),(1235,990912328639144093),(1236,1139543762471190740),(1237,1062978719844114637),(1238,200664362090536),(1239,1139543762471190745),(1240,14020088509202183315548),(1241,1819482840048697383),(1243,132506990485703),(1244,132506990485680),(1245,111838108835827811588194388),(1246,175938840789109),(1247,1630361895557636173),(1249,1058466873409495179),(1250,16443408563),(1251,76473192009122789901680778),(1252,1053953924913266859),(1254,986391685037965469),(1256,1085496718249033901),(1257,1058449279075721355),(1258,1089992070801293514),(1260,9298244509318174744777),(1262,1139543762806735053),(1263,70730278001249820706291850),(1264,73148646153823889913397452),(1265,139102985633880),(1266,1094495670428213395),(1267,76473487157030168680571050),(1268,8929070911221921120426),(1269,522480785271013458),(1270,9335137998015416770772),(1271,10551960978765486702617),(1272,986403230916870298),(1273,1094478076094898330),(1274,986391685037899935),(1275,21475860533),(1276,1139544862318100653),(1277,73148683047312037668053194),(1278,1035947225267167434),(1279,8670987639222433071242),(1281,1103511116020621519),(1282,1089992070801252557),(1283,1058470171206344843),(1285,1058460275534053515),(1286,1094495119531794579),(1287,9298244509318241714379),(1288,8117553796212002873523),(1289,14757656497436332810258),(1290,1040445326933483655),(1291,990912328840200339),(1293,76473487395749536770457772),(1297,133055135768755),(1298,123709890977820),(1299,116009685147786),(1300,846779546028163211),(1302,1058448728716075162),(1305,11843372707404541722672),(1307,213308745850927),(1308,13429788193594314203180),(1311,222104838873135),(1312,193520556769360),(1313,102816485294234),(1314,3121200),(1315,1139531114798727325),(1316,792729752825897095),(1317,1058449279075868826),(1318,8486322025257252274310),(1319,896312544523829383),(1320,8929282598548832723151),(1321,120960977551507),(1323,936862535235526815),(1324,9003065076740997431474),(1325,70730204160228680669446282),(1327,71032730812578761746538634),(1328,1139544311085883549),(1329,1094478076094660755),(1330,932341891634348177),(1332,896316391606640786),(1334,1040428282691272873),(1335,103366643761299),(1336,1085497266528559277),(1337,1288079523287638030),(1338,16443400372),(1339,1139531116342476954),(1341,1085481323207401670),(1342,1630433364417462314),(1343,1085497268004839597),(1344,1052283189531956009201350492207),(1345,1135011021960126620),(1346,56524034363538295227605134),(1347,98416425255046),(1349,28253782120),(1351,13651113095330943262802),(1352,129206173646957),(1355,76171182131347188388020378),(1356,986404327542382734),(1357,100065759912075),(1358,824246153319137418),(1359,133055739748498),(1360,9298244509316563935374),(1361,1135040161635016794),(1362,128108541304966),(1363,134156258082940),(1364,126458401448070),(1365,129207784546474),(1366,423381798836494358),(1367,1008892086827352125),(1368,1085496717980573866),(1369,846779546095444138),(1370,846779546095444141),(1371,1139543212312354989),(1372,1139543762470928564),(1373,986399381686542483),(1374,96217938935951),(1375,1080994218401956011),(1376,101716571013289),(1377,1085495068646342832),(1379,5679292589441001790777809206067207),(1380,1053944578930204827),(1381,6899884020519520125071),(1382,510083890325488161882828259462),(1383,510085402036187522577743298694),(1384,1135040160829710414),(1385,9335151511563211866284),(1386,1058470170803527855),(1387,8929269091047075922086),(1388,1053963822531436699),(1389,9335133493863080468661),(1390,132503232192687),(1392,13355929156955920621615),(1394,1058466322915647630),(1396,1080981022584717456),(1397,9298212923638247186507),(1398,96768768655499),(1401,128104850071694),(1402,8634058125027780444298),(1405,918845935957803149),(1407,207996898847059396977672445958),(1408,1139545409590984885),(1409,8670983144970063831185),(1410,13208386729564038815782),(1411,8744810635517526139046),(1414,824258249289425030),(1415,579425459663898580501503492230),(1416,8486434613047034208390),(1417,792729752087707787),(1418,71335294344893546842390699),(1419,8707921672960638042284),(1420,1085481323139948679),(1421,932341339932188806),(1423,1058466322848489614),(1424,1058472370161959051),(1425,16913416309),(1426,13355924648408021327914),(1427,8043492070650799120522),(1428,569508035411287266775788642451),(1429,9335142504910625865901),(1430,1139540463198101692),(1431,13577312601638273679377),(1432,1062978719843836079),(1433,842273747646120104),(1434,1135040163111411824),(1435,1035951623917658314),(1436,206715971575911),(1437,1058449279075877039),(1438,990912328102273181),(1439,6899906535768945041562),(1440,1085463728873414798),(1441,85222285787279),(1442,8302025741649512562840),(1443,9298240006267967250602),(1444,114363102224523),(1445,8080516174183870578843),(1447,1139513522210095258),(1448,423381800648753166),(1449,4612203982415468929041),(1450,14832771167),(1453,8486484121854260568154),(1454,8265123242997524987979),(1457,100065758928919),(1458,1085495067438088337),(1460,1360181098931675174),(1463,134704738664600),(1464,8560329705973257461895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c28b81210999 0x14bc3fc87130dee 0x60440385da8087 0x9cc3b487130e86) (w 0x145c4bf80430ff2 0x2cc3c385cf0f36 0x10e01885dd0f32 0x17743cc80b30035)) (q (w 0xc4021879d0b9e 0x6e3bc811300a6 0x17c2021c8711031 0x242a089c5bf1322) (w 0x98408984f5162a 0x2cc0d081a3115a 0x6c0298563047a 0x85c1168b2a8227))) (q (q (w 0x13d4485854300c6 0x6c11e81130196 0xc42e780530ac6 0xc6c0c3875680a7) (w 0x1e7c13480b08227 0x1582029c01b00a6 0x6043b4411f935a 0x1e1c3ab81170243)) (q (w 0x1e1c0fc82ff030e 0x17ec0ab86190226 0x2cc05882670e86 0x1e7a058c7870f3a) (w 0x2cc02980b10086 0x24dc29e401b8036 0x25e2029c4eb12ba 0xc7400d80310b9a)))) (q (q (q (w 0x26743d140b18f0e 0x7a42c641138f0e 0x94c12782e5115a 0x240c08a828502f2) (w 0x84c1d9816305f6 0xc742a2854303da 0xc42e684f50f0e 0x9840fd858c822f)) (q (w 0x1f742f1854b022e 0x1a2c346880110ee 0x45e3c3831d0d12 0x55e1d9832110c1) (w 0x1e1c18e8117068d 0x57628b87e0822f 0x20a40b1c27300c9 0x45c3cf829902ba))) (q (q (w 0x6c2e68b2309ea 0x44c01887870f46 0xdcc2ea41178f36 0x1b04309816589fa) (w 0x31c14589bf0aaa 0x23ac48685e3087e 0x232c43b87dd151e 0x1a2c34687d1116e)) (q (w 0x5a61a384eb0d12 0xc742e687a11646 0x44c01887870f46 0x1de408b879d0f36) (w 0x106208bc0310b9e 0x8ac4e840b18162 0x55a0dacb170a8a 0x1cac3eb8829014e))))) (q (q (q (q (w 0xe740da854b0bc6 0x8f43c3831d0036 0x20a2058c0b109ea 0x2c43cf826902ba) (w 0x45c3c387a30f36 0x173c0658b230226 0xc740b440b18062 0x55e2e7879a822f)) (q (w 0x2c8c058879d022e 0x1e8c08980cb0f42 0x1e1a058c0310f0e 0x10341c740cb8736) (w 0x16bc59c879e8227 0x12f42fa85f30ac6 0x55418a831b0eae 0x1a24389834b04c2))) (q (q (w 0x6c2e7879b0ff2 0x1e1c3cb81290162 0x23fc3c441178062 0x7b4029838b0722) (w 0x98412e825b038e 0x185c26880710696 0x1e843c3879b0e6e 0x1a242e780310b9a)) (q (w 0xc408b879d0ff2 0x104c1d341178f2e 0x163c2a1882f081a 0x58c3cf41558ac6) (w 0xd2c130815502bb 0x45c3b487f90d12 0xc405889270036 0x47401988ac82ab)))) (q (q (q (w 0x238c48a40338ac6 0x1e7c28b898f062a 0x1fe4389879b0066 0xce130801b0162) (w 0xe42fa817f0675 0x57408ec563156e 0x1a241a580330ed2 0x249c0aa84af0ff2)) (q (w 0xc4058801b0b9e 0x55602383468067 0x45c3b487f90d12 0x2b2208bc7870036) (w 0x984038825b125a 0x5543b4834b02de 0x24dc47987c9022a 0x1a2439b895d0c2e))) (q (q (w 0x173c3cd87f909d6 0xcc3ce8117095e 0xc43c385cd0f42 0x25fa019c0b10036) (w 0x1de4058801b0216 0x1e451f41178066 0xa2c14a84d10696 0x7e439b872f0c2e)) (q (w 0x14a41ab41298252 0xc409488e682ab 0x1e743fc86890f0e 0x45e0198779022e) (w 0x45c3b480a70695 0x1de400d87f90d12 0x42c1a540a78066 0x122433f85ee8217)))))) (q (q (q (q (q (w 0x2b841c5854b14a6 0x1e6c49b84eb00a6 0x17343d085cf12ba 0x1e743c381f90062) (w 0x1e5c25788710216 0x6c0198779014e 0x27c08940338162 0x1064257811c814f)) (q (w 0x173c2a183b3014e 0x42e018801b124e 0x29e44c80a70831 0x26a4312844d1289) (w 0x12bc4d785ef13ba 0x6c2e7810b014e 0x13fa053c0310b9a 0x20043e882ff1236))) (q (q (w 0x175c2ca83470d12 0x1a3440087dd05fa 0x27c02383470d12 0x1e1c44c84190196) (w 0x145c2e687a10036 0x1e7c01885cf0f36 0x32e0588033014e 0x24b404683db15d1)) (q (w 0x122c244815b0676 0x26a427382c9089a 0x12bc4d785f50bde 0xc42e680a70196) (w 0x29e01980b10036 0xd24344839b117d 0x6d2065c1f91132 0x32c3ce85cf124e)))) (q (q (q (w 0x1de4206858f04c2 0x11c0188419014e 0x1e1c00d80331132 0x8b407f88308217) (w 0x249c58b85450346 0x1e7c13480cb0f3a 0x22642e680470216 0x2c400d80310f0e)) (q (w 0x11e05387790066 0x29d431281b51289 0x173c4d789dd124e 0x17bc16480310b9a) (w 0x26a207fc4af0bea 0x280c40685430b46 0x42e43085ef0766 0x7e4411816705fd))) (q (q (w 0xc543b4810b0f3a 0x6143e7410b8bea 0x173c273879b07d2 0x22c408585cd135e) (w 0x1a2434787e91002 0x3fc3cf82690692 0x11c25785f5062a 0xc43c380a70ef2)) (q (w 0x11e01980b10036 0x10343bf887f0755 0x78a053c5630ada 0x3fe13987e71222) (w 0x29c3cf806580ca 0x152c01885cf0f36 0xcc44c8419008e 0x2232053c01b0162))))) (q (q (q (q (w 0xc6c48f886b0b2a 0x18943ab878508b6 0x32a085c4190096 0xe0418d836904c2) (w 0x12e43ab8b1906c2 0x7e408584bd109a 0x15b4206879d0e42 0x226420c854b0ac6)) (q (w 0x1e7c49181568197 0x29c3bc80cb0217 0xc43c385cd0f42 0x152c01980b10036) (w 0x1f7449e40a7808e 0x1bac37380cb8fae 0x27f41c581138a6e 0x45e206862508b6))) (q (q (w 0xb8c4328abd02f1 0x139c2c48b07038e 0x25144f084330892 0x1e74275811710c2) (w 0x11c2a585630ada 0x17343d0801b095e 0x29c01985cf0f36 0x1d0a08ec0310162)) (q (w 0x139a07fcb0301fe 0x2c32d8a5307b6 0x8e404b809d122a 0x3fc2b881a31252) (w 0x1e7c257854b0452 0x3fc032886081ff 0x173c3cd811d0f3e 0xcc00d80310b9a)))) (q (q (q (w 0x2c405380470a96 0x1e6c27581168067 0x3fe3eb88ee80cb 0x2b8422686eb122a) (w 0x194275894513c2 0x17342e787a10f36 0x1e1c2b1856d0f3a 0x12bc023854b0062)) (q (w 0x1de4058801b014e 0xcc3bc810b0066 0x6e01880470a96 0xce3b185b10ec9) (w 0x692023c6ff0535 0x2332032c32d0662 0x223c16940a7840a 0xc4c11683408163))) (q (q (w 0x18bc096410b861e 0x30c02341178c0a 0x476321832a808f 0x2d02094c09d04bd) (w 0x4b61088591015e 0x96a0abc7f909ad 0x2ac20aec20504ea 0x9a44394163841a)) (q (w 0xeb403e8afe82cf 0x11f4539842b087a 0x22541bb863d08f6 0x257444085fb0ffa) (w 0x1e8403ec1190936 0x99c03b88f68233 0x18c2a083d082d3 0x1d8419487c6836b))))))) (q (q (q (q (q (q (w 0x77e47c86ec83a3 0x7be25384a30d41 0x29ca0fac3230c1d 0xed411341f78c2e) (w 0x11f20fcc5e10bca 0x25744408895075a 0x1c0a641fd892e 0x4643ab4201800a)) (q (w 0x20640e841198f2e 0x2ccc5a741d1868e 0x1c0a84217834a 0x30c03c4151800a) (w 0x89e31480f8843f 0x8ce23e838d08f5 0x1e42122c8150a75 0x17d2124c78f0a9a))) (q (q (w 0x8ac0d24259896e 0x6c4582426f83ce 0x126c3f98a7284fb 0x7bc30e800e850f) (w 0x13542e287fc801f 0x136424c81b68517 0x6442c741b789ba 0x92612487948323)) (q (w 0xa3e3d18b230bc9 0x269c18784b31445 0x1a82148c13b096e 0xa561fa83f908be) (w 0x23aa14cc02d039d 0xa6e3e287c1166a 0x26c2155c3fd0d5d 0xefc56c42af8952)))) (q (q (q (w 0x8ee11d83ca856b 0x128215bc2c315b5 0x12c05942c98996 0xb3e25c88088097) (w 0x1082171c1a31655 0x35459442e78892 0xbb62698aac85d3 0xa42143c4c9050d)) (q (w 0x24741884291866a 0xbde2678b5085eb 0x2d0a03ec4c900f9 0x133c1ea42fb819e) (w 0xb3e2de82ce85fb 0x8ca17fc31d12c5 0xfc41e94233899e 0xc5e02e86c88603))) (q (q (w 0x277a14dc29b0f79 0x207c21c844b06aa 0xc6e11881a48633 0xf342f989dd1601) (w 0xc7e1158218863b 0x11e2190c54d0f65 0x139a195c89511e6 0x280c574432d895e)) (q (w 0x245432d85c709ce 0x2c341724331895e 0x17143924339857a 0x15d219ec7b70f72) (w 0xa9400543438472 0xdce0018a12868b 0x19aa1bbc5731159 0x14b41bb438f87f6))))) (q (q (q (q (w 0x1d0454586fa8733 0xe3e1fb838e8737 0xae21dfc24f07c5 0x50c24640e181c2) (w 0xb8418942b98742 0xccc10b43cb82f2 0x82c10b43cf8622 0x10c3bc420b879e)) (q (w 0xf3e18a88f6842f 0xf46189830f03da 0xc421eac345061d 0x85c3cf43f19332) (w 0x1d5c24d896e842f 0xfc21ffc7890f2e 0xeea1f8c01b041e 0xfc410b43bb8426))) (q (q (w 0xfc60a0801a842f 0x1fe436188ff07fd 0x16403081390292 0xf5210bc2170036) (w 0xffe3fc868911de 0xc4a20bc2170036 0x3e220ec211054a 0x1fd443e80110c4e)) (q (w 0x1d5c3b481fd14e6 0x3e639b86170f2e 0x25a4233845d08c6 0x4d409e879b059a) (w 0x2c05b8115028e 0x85e00d8417042e 0x1e7a20bc4b70915 0x4f400d4217842e)))) (q (q (q (w 0x21cc1308aec8843 0xc441058315037a 0x41443c442f841e 0x11161cf88fe8883) (w 0x104436580cb0d89 0x404403819709b2 0x32e26a809502f2 0x201c3c4818101b9)) (q (w 0x135406588810ffa 0x1e5c24d87568197 0x1f5c17740cb8196 0x5f43bc85fb0e86) (w 0x15422b81608203 0xc4418782c10b8e 0x6dc24983350be6 0x1563fc86c30ffa))) (q (q (w 0x4040bc80631509 0x85c065809511fe 0x5ec403817d00aa 0x135410b85cd0196) (w 0x24bc185841a80ab 0x40610780931152 0x1d1408081570ef5 0x85c065817d00aa)) (q (w 0x4643bc40558ed2 0xe4c21787a28197 0x173406587f90eae 0x4060f68a7c8197) (w 0x13ac19a83110bea 0x1e6c3d0879d0f46 0x1b1c26c895f0926 0x4664ae89370e6e)))))) (q (q (q (q (q (w 0x166421583b50cd1 0x2c8c192832b0e62 0x23144ae828f0f46 0x1e843fc87230e66) (w 0x6840808ab8836f 0x40610583350622 0x1e8c24c81b70e59 0x1e843ce84eb0202)) (q (w 0x46422e84630f36 0xbcc166895d126e 0x126414741018b9a 0xc543fc87230f46) (w 0x40410a89d31216 0x13d402a82170196 0xce202ac7970b9a 0x13ac0db40cb91ba))) (q (q (w 0x1174231879b0f3a 0x13542e287fd1102 0x7e444041018f42 0x1541ff41198932) (w 0x6de20e800a80ab 0x6a105c6891279 0x1c4c105405580aa 0x8561e0885c8417)) (q (w 0xa3e39083e106a2 0xb061aa84030e3d 0x4663fc87230231 0xc2e13d81bd04ad) (w 0x1b22192c56714fd 0xf54195c0630012 0x28a41ea433993ea 0xffe1d286c88727)))) (q (q (q (w 0xcae1ea832b0621 0xcaa1ffc00907fd 0x278a02ac0551332 0x392195c7fd0926) (w 0xd4c34d40e58bda 0x15602a801a8807 0x1520b0c33702c1 0x4d414540558b9a)) (q (w 0x4043cb428b8016 0xbcc02a82cd1096 0x52400541018036 0x111e00d842f828e) (w 0xa2a080c0550202 0x462145c4f502be 0x117423187971646 0x14bc2bb828b0f46))) (q (q (w 0x46602a8101042e 0x464145c1470015 0x40427a805502be 0x11ea080c32b0036) (w 0x126c3fa86bd0182 0x1d5c3b4873701f2 0x50409c80f98f2e 0x15408a82cd0016)) (q (w 0x404231845d08ce 0x4f409a80f88233 0x15408a82cd0232 0x404231845d08ce) (w 0x15600d8055085e 0xb940f0895b0b21 0x35606780d505d2 0x166030805911fd))))) (q (q (q (q (w 0x2c9202ac5cd00a9 0x2445a0406189d6 0x406218885e81f3 0x54208cc1850165) (w 0x14059814f02fe 0x12ac4ef4139800e 0x2cc40f843906aa 0x10e20a7c007000a)) (q (w 0x158c3cf415185ce 0x152c11c81e30682 0x91c0f689f50a8a 0x1a2434787e91162) (w 0xf4414e879b05de 0x2640bf877904ce 0x514441814f00e2 0x249c2e685cf0036))) (q (q (w 0x46408380b30e86 0xb0e16182e485d3 0x5e4195c1450035 0xba617481070136) (w 0x131c4ff836509e9 0x262a217c005073e 0xfa4349445388b6 0x5ac134845309ce)) (q (w 0x1e6c28b87790166 0x114e3cf82e90b9e 0x1534540871b0bad 0x145c22987a31646) (w 0x23d43cd879f09d6 0x173c2e6879d059a 0x152c08944538ef2 0x5ac312845b135e)))) (q (q (q (w 0x21844b2838b081a 0x23443ab41138166 0xf1424984b108af 0x283c5918403070e) (w 0x13ac08987a30d3a 0x259420688f50f36 0x17343ce82cd08a6 0xba443085cf0332)) (q (w 0xd4c53b41138166 0x26a4183832f14ea 0x114e0b585f50bde 0x1e7c2758517118d) (w 0x114c3d188f50f36 0x17343ce82cd157e 0x7b405985cf0332 0x71c12e82610252))) (q (q (w 0x2184089809d0036 0xcbc18e446785d2 0x1ba413d869d034a 0x9741028467081a) (w 0x44c0e3809d0252 0x2cc2e685cf0332 0x44e00d82e910c2 0x15244ca83071229)) (q (w 0x27c45018927073e 0x25b4203840110be 0x6c089839f12ca 0x44e05982e910c2) (w 0xba6059885f12d9 0x1f7427e835d0bb5 0xfec344868d0fa2 0x9cc34987e707ee)))))))) (q (q (q (q (q (q (q (w 0x8541d5435d8a2e 0xd743cf8965081a 0x2cc3ce8af509d6 0x26c42a800d000a) (w 0x8563cd88990832 0x175c2bf884d0e09 0xf943ee88b106c6 0xfa4346868f0f46)) (q (w 0x9cc34987e7108a 0x1de21aec0b30a2e 0x158c40987a316a6 0x10341f2885d005a) (w 0x8541ae879f1632 0x1d5c2e788f50f36 0x2a740bf87510272 0x46404d87430306))) (q (q (w 0x2cc44c84190f2e 0x44e0898005059a 0x4663d584cf0f21 0x4e656884cf1545) (w 0x139a10ac5170d25 0x1e821aec0b3109a 0xa944e343fb8dbe 0xc4c55f845288cf)) (q (w 0x21841148147054a 0x173400d88990166 0x2532229c1130016 0x1f444ba446b9192) (w 0x26c41f0872306b2 0x2cc52984930c36 0xe2c235447989d6 0x1e8459184eb08f2)))) (q (q (q (w 0x1e7428b84530f46 0x1e6c44c85cd10c2 0x114e089800b0f3e 0xe7c4c9816b14a5) (w 0x13d4089800b08a6 0x114e43088990b9a 0x226c235c67f0e71 0x2cc430822902d6)) (q (w 0x1b220b5c0091132 0x10e223cc0090292 0x2cc248848d0956 0x241d080590943) (w 0x44c22985cd1132 0x203c2be445390c2 0x235454744a38a6e 0x196c48a44a58a9a))) (q (q (w 0x12bc4d781a30472 0x129c5288570894f 0x2cc11484af135e 0x12fe09f8a168967) (w 0x60c08989010015 0x12cc273885f097e 0x114c05984af0b9a 0xd541e089d48987)) (q (w 0x294c43184a08993 0x2940db801a8997 0x2c09f8649030a 0x129c2648571074a) (w 0x12bc26184cb135e 0x44c2e684530166 0x13463698580899b 0x2ba413989a90a96))))) (q (q (q (q (w 0x139c1f481850e86 0x12bc261879f099a 0x130e2e684530166 0x5e4266c5330035) (w 0x264c2298105027e 0x134e2e684f50986 0x2c0a183a10941 0x1734229811309a6)) (q (w 0x5460a880b289a7 0x2cc1a883bd1689 0x145c591839a89ab 0x1d0c139879b0f12) (w 0x114c2e680b3030a 0xe6e269879f0986 0xb84261c3130035 0x5e4269c06305c3))) (q (q (w 0x254089805911fe 0xa941e844d788a6 0x23c3bc873f0036 0x10840bc844100e2) (w 0x240c089800b0f3e 0xe6c20c845309ae 0x1b942e684a08737 0x1034089800b0742)) (q (w 0x110644c839b0166 0x14ac22781e901a9 0x2b45b288af0e3e 0x69206ac3e5112e) (w 0x105c18580cd02c2 0x63c14881370436 0xf9406a808d00da 0x1d4c2e684a71552)))) (q (q (q (w 0x44c257862508da 0xe6c059840d0e32 0x1b622080091132 0x1c6459b83b30e95) (w 0x33644c80b3081a 0x8e411882f50035 0x634056819106ee 0x2a9429480a114f6)) (q (w 0xd5c25887271542 0x1c6406686250956 0x35644c80b3081a 0x28455280ad1585) (w 0x44c06a844511d2 0x12ac2208009081a 0xe6c03680cd0c4a 0x69206ac0b31132))) (q (q (w 0xc4c06d820501ce 0x63c07e801b054a 0x23453d8481090a 0x1c9c5508aa50a52) (w 0xd5c25884410226 0x1b406686250956 0x226406a840d0e32 0x2b0a046c39b0166)) (q (w 0x23a42a48aa5049e 0x249c04683b3088a 0x33431284ab01aa 0x2cc206811300da) (w 0xb92036c8990736 0x11c4457895b113a 0x122c227843901b2 0xf9452b817502ee)))))) (q (q (q (q (q (w 0x6142368aa9094e 0x103408984af0c4a 0x2cc03685cd0332 0xe1c507408d8736) (w 0x3564fe839f0d36 0x1a7455084cd0015 0x60c48081990226 0x2cc206806d011a)) (q (w 0x32c1a040e78736 0x5dc4ff820d0672 0x1114204854902ea 0x240407384f5073e) (w 0x1734089818302fe 0x2341cd80b300da 0xb043a9828e811b 0x23fa073c3831552))) (q (q (w 0x7b41c5831102ea 0x1a2445b85390a6e 0x152c2f682610696 0x2a944db84eb1586) (w 0xd743cd828f0f3a 0x39c00d86250972 0xa0207ec0b3081a 0x242c2b581e70422)) (q (w 0x6c07e80f713da 0x39c31281850972 0xe6c059840d0226 0x173427a87a100da) (w 0x23643ab40fd811a 0x116c3cb804b026f 0x124c22b404b8f46 0x2c8c025862502fe)))) (q (q (q (w 0x1e84036839b0166 0x23407e87a30b9a 0x251422489e08097 0x12bc2e689dd0ea6) (w 0x12c20c80b30736 0x23620189e080db 0x1924052841d0035 0x2341d2800b027e)) (q (w 0x1734265818500da 0x21841cd81130832 0x1352036c0b30096 0x132c0c1806d06aa) (w 0x2cc20c85cd0226 0x2cc270804b10c2 0x10744a5858e80db 0xc4c0528205049e))) (q (q (w 0x2c08282a502f2 0x44c0c2801b028a 0x1b427384af10c2 0x12c20c80b30736) (w 0xc5c03183ca80db 0x51403680090d92 0x218420c85cd0036 0xb840bc406d8096)) (q (w 0x2c02e80630286 0x38c25584bf0996 0x10642e6811300da 0x12c43080b30736) (w 0x1ebc26787948097 0xe84372848c80c7 0x23604a8a0a80db 0x3f63aa84cf0eb1))))) (q (q (q (q (w 0x175a025c5cf0095 0x1bec3eb87dd137a 0xc1c2fa41138e02 0x145c36a41618a8a) (w 0x7a60d8886e8323 0x63a10dc04b0f05 0x33600580cd0d7e 0x144c33685150fc9)) (q (w 0xd9404e80250ef2 0x153427b88bb0d7e 0x1e6a160c79d0f3e 0x3343cf82c107f6) (w 0x116c005801b134e 0x1e743d1822908da 0xe2c430889b0166 0x12c01840cd8912))) (q (q (w 0xb0442780cc8583 0xf9456586f4819b 0xe1c06b80d90a26 0xfec3cf42e186fe) (w 0xe2c170879b01aa 0x112421c89d508e2 0x11b422d82c1019a 0x1e8c05988610452)) (q (w 0x27ea066c79d09ee 0x52a170c8610766 0x69418e8337065e 0x9428985230a4a) (w 0x12c2e888bb06ca 0x33425984a709ee 0x122c43080b305c2 0x2c42780308297)))) (q (q (q (w 0x2184036804b0296 0xf940e68ad68297 0x11c41c3837f115e 0x334259814b0892) (w 0x12c23682e109ee 0x139c05988610452 0x13ac25140cd8166 0x2dc43bc414b8a9a)) (q (w 0x1abc2be866d0a2a 0x3320e6c79f0a9a 0x1162114c0b309ca 0xc341568951057e) (w 0x14ec2f181ed062a 0x1bdc37c88b710ee 0xe2c1ec800b039a 0x12c44d8489109e))) (q (q (w 0x13dc42f840f07d2 0x10343cf879d0a9a 0xafe43080b3019a 0xd941ec84790015) (w 0xbd61d0847885c3 0xe1418681a10559 0x19b4123851303da 0xf9c3bc8071004a)) (q (w 0x1034207804b142a 0x121c12243178166 0x178c18a83170716 0x1be433088b710ee) (w 0x2c0e687010dee 0xfa415f843305c2 0x153427b885f081e 0x334206879f0f3a))))))) (q (q (q (q (q (q (w 0x73643082f50166 0x1e840a589a10949 0x10343cf83e90a2e 0x1e8c43080b3019a) (w 0xb020a5c79d1646 0x52c3cd8229039a 0x2a420a5cb230f46 0x22c4123858103da)) (q (w 0x73638587090cc2 0x19b40e6859711b5 0x131c038809d0ef2 0xb044e182e10016) (w 0x10343cf840f07d2 0xecc52980b3019a 0x13a4430880d084a 0x52c4c984f509f2))) (q (q (w 0x2cc066840d1646 0x1a143bc414b90c2 0x6920e6c2610cda 0x17bc2fa85c30666) (w 0x144c2c081c50a96 0x1a4c34785151162 0x213c00582730fce 0xfa424483d90582)) (q (w 0x103c3a1885f0f3e 0x10340a5816b09ee 0x174443080b3019a 0x10040258739089a) (w 0x52c066840d10be 0x13420b5c8610166 0xb044e1800b039a 0x280c52985ef0a96)))) (q (q (q (w 0x1e7c1f4816b0766 0x103c3a1885f081a 0x2cc0a58861019a 0x44c2be40cd9132) (w 0x52e491879e8227 0x21840368a531171 0x2c35d803082d7 0x14ec0f6825b013a)) (q (w 0x52c3898779116e 0x1534416870704c2 0x1e6c06a838b0f3e 0x12c2e5806d02d6) (w 0x1e8c3ce8861019a 0x35605984e508b6 0x1d0c2e581910f35 0x33427383e9081e))) (q (q (w 0x354312879f0a9a 0x1e743d180b310c2 0x9cc36986ae81ab 0x86c46187788297) (w 0x279400541c58e86 0x1c40e2809d031e 0xdfc45787cb015a 0x11b43cd806d0e3e)) (q (w 0x33443085cb0332 0x71605980d509ce 0x17cc52c815b1275 0x172c21885bd089e) (w 0x1f5c3f3874282b7 0x7363cf87070e3a 0x734048898b0ef1 0x7141bf879f0f96))))) (q (q (q (q (w 0x1e6c0cc815b06ae 0x139c22d85cb00da 0x2cc06a80cd0096 0xb3c42f406d90c2) (w 0x2184036840d0802 0x1b606680b301aa 0xecc406810102d5 0x334059806d10c2)) (q (w 0x2894059406d9132 0xa142ad409180da 0xb0428a83130a26 0x1f7429d81ed0bae) (w 0x1c8c3948677116e 0x1e7c2a685e10e56 0x1e744ec838b090a 0xd8447483e109ee))) (q (q (w 0x124c02585d11646 0x186c25787a30436 0x12ac256835710c2 0x282066c0b300da) (w 0xca433840a1849e 0x124c19485e681ab 0x1b425780910f46 0x210c3d141018166)) (q (w 0x24403680b3095e 0x12bc19487a282b7 0x5ae048806d0166 0x9dc00582a30349) (w 0x16b44618779013a 0x1d0c0b585e50b5e 0x4042a5858f015a 0x244c24083a102b6)))) (q (q (q (w 0x2a841c0852900e2 0x1e8c10d8493129e 0xd5c430861b095e 0x2cc03684ab095a) (w 0x3342e584f30f36 0x1e7c0ad80d48203 0x1e8c249879d0202 0x244059806d095e)) (q (w 0x281c05085488203 0x283417f87868143 0x169c24886e50016 0x152c13080ad0142) (w 0x1e8c24989b706d2 0xe041748ae5095e 0x12ac256835711d2 0x3342e58101073e))) (q (q (w 0x2cc430806d0c36 0x13f44b386da8143 0x1e7c4ca851709d2 0x40447483590142) (w 0x1e8c25685cb0f36 0x2184036861b095e 0x226406680910166 0x18c09c855880db)) (q (w 0x2860008ac68123 0x9cc3f383f31465 0x1d943aa873b0ebe 0xcb405940cd8ec2) (w 0x38614480e08203 0x127c28f87ad0aae 0x17942eb846108d2 0x21dc19481390122)))))) (q (q (q (q (q (w 0x251c34687dd0d16 0x436031804b021a 0x56e1aa84311289 0x1064381871100d9) (w 0xcac245416b8166 0x1c0c036816b0862 0x25120ccc4190166 0x139c0b583550892)) (q (w 0x5ae05984190e06 0x122c0e2c1450061 0x2cc2738449039b 0xd5c20c806d0096) (w 0x1c0c0cc816b073a 0x76a0b5c0b30832 0x11a42ab8035035a 0x1e7c383851704e6))) (q (q (w 0x172c2a5879b10ba 0x2c8c2dc85b70bce 0x1a3410e88770fba 0x1e8c4a383290d16) (w 0x1e0c3ab874306ba 0x12c0c2817f0926 0x139c03681830ea2 0x21743cf40358166)) (q (w 0x1f742f387070a96 0xca4345868d10ee 0x5fc3ab849f128e 0xd422d806d0166) (w 0x172c3d1879b0f2e 0x25c400283aa8333 0x1c1c3cf875301ce 0xc541a3868d0fba)))) (q (q (q (w 0x11c41aa85bd0be6 0x1e6c0cc884d00b6 0x116c0b580b30b96 0x4da073c06d006a) (w 0x4de03680b302fe 0x1b41f1896d10ad 0xd422d81368333 0x76e07387a10f2e)) (q (w 0x6bc2a481f30f39 0x99c47b883903da 0x1de405b80710a1a 0x1dfc0cc83e307c2) (w 0x86e025878300da 0xf7c3728a9b02f1 0x1b402587210756 0x1c40f888f68453))) (q (q (w 0xb440bc81b911f2 0x28443e864d033a 0xfdc1c7828501a2 0x147413985810626) (w 0x2c3cf80b7027a 0x8a404687530a82 0x174427c85310436 0x10ec1aa875102d6)) (q (w 0x5fc3ab89af0a96 0x21ac2da81850e86 0x6940ea80e70f42 0x1a244348333065e) (w 0x176c34788b10c5a 0xc541a3868d0fba 0x16c23884510be6 0x76c3d1884d0062))))) (q (q (q (q (w 0x1b402587830166 0x732050c03508b6 0x11c422480a10096 0xd4059806d0306) (w 0xd605980a10e06 0x2863c984cf0f59 0xc542ce847701bd 0x7b42898a6f09d2)) (q (w 0xa7c0d282470a4e 0x1fa44658631050a 0xf440d381a9035e 0x20e400586890d16) (w 0x1c40ba82ef04ce 0xf943bc808d0ad6 0x172c46d8a570e42 0xd4427c83610a62))) (q (q (w 0x60c3a887970832 0x6143a187570f06 0xd4059817f098a 0x1b402580310926) (w 0x1de403888c2816f 0x12c3c1877f0f9a 0x2cc03681850e86 0x4f4199830e81cf)) (q (w 0x2c4138a570502 0x2c6407b83810a52 0x6140258031106e 0x16ea0b5c0b300da) (w 0x1bc4386855f0336 0x1c1c0f18443071e 0xfdc3ee88b10bae 0x145c10a868d0d1e)))) (q (q (q (w 0x5ac3cf82730fce 0x39c114852f011a 0x2dc3cd85d10b26 0x10641a884c50bba) (w 0x5fc02580350306 0x2cc03681850e86 0x4dc29f8aa6816f 0x1e6c46d89c50a26)) (q (w 0x20e446183d1034e 0x1de4038817504ce 0x295c39083e107ca 0x139c22d838706fe) (w 0xd440c28743016e 0xc43cb841906a6 0x1e0c01a80b300da 0xca448340b78096))) (q (q (w 0x16c410e40e787e6 0x5ae55e806c826f 0x179c2f083290065 0x66e13982148067) (w 0x6b443b85530bcd 0x1184345886f0f46 0x26341a587830f36 0x252c13082b1062a)) (q (w 0x81c12e81a5061e 0x1d44249836f0bfa 0x3b401a894f0a52 0x12c05981831536) (w 0x6a6036817702e6 0x99c3c181e911b5 0x16ac51381a90ef2 0x2a6c0b9881f086a))))))))) (q (q (q (q (q (q (q (q (w 0x12c0c2874301da 0x60c2e585930f3a 0x5ce05980b700da 0x6a6036804b0389) (w 0x99c0d6c3d10061 0x16ac00580990ef2 0x1b4025881f086a 0x16ac0d641af80e2)) (q (w 0x1743bc849104ce 0x5e403881af1112 0x6143a181730352 0x2cc05b806d0096) (w 0x1e2407387a282e7 0x5fc3cf80cd04e6 0x2cc03681850e86 0x5cc2e840cd8f3a))) (q (q (w 0x12c01a80cd13b2 0x1de2066c0b30926 0xc446d881303d2 0x1de2073c04b0f06) (w 0x984133817384ba 0x12c084802901ce 0x84401841ad81da 0xfa0d7c04b1262)) (q (w 0xfe2c8838903ca 0x1de40e9826701cd 0x5dc0d68007035e 0x60c0c2874301da) (w 0x164c02580b300da 0x169c24840e78b96 0x236a0d7c3a50cf2 0x1de402587831186)))) (q (q (q (w 0x1c40d7800b0132 0x6143a181a902f2 0x6a6059859300da 0x36c1638a630061) (w 0x14a419281a50546 0xdb40bc803f014a 0x1c004813f086a 0xd42e580e70352)) (q (w 0x138405b804b030a 0x334059806d0306 0x1e2459788da807f 0x1a3c45882730b26) (w 0x61406dc7430fce 0x1e7c073c0b300da 0x2914019403f807e 0x4cc2c8854b04c2))) (q (q (w 0x7ec1c441338a46 0x29a40d6801f0b62 0x2b4200fc04b0212 0xc543bc821d02d2) (w 0xc4c18781ed0422 0x34400f41a98f46 0x6143a1818302ee 0x27d200fc0b300da)) (q (w 0x1de415e824703da 0x6c025816b055a 0x221a068c07100da 0x2a5c188850f1506) (w 0x3440038acf0422 0x1f740d4801f1106 0x1f9c344868d0fd2 0x1744099879f04e6))))) (q (q (q (q (w 0xfc00d814507fe 0xd424984e1019a 0x1b40c2874302fe 0x1e8c05b804b0166) (w 0x9cc41688da803f 0x116c1c387270f3e 0x1d0c1a8879d09ce 0x1e8c059806d030a)) (q (w 0x15042d58312807f 0x1b40a2848d0916 0xe1c3cf858b0062 0x164c01f84e701ce) (w 0x7c05b804b006a 0x28b4052403f8166 0x1c54c80cd81b2 0xe940a2848b0872))) (q (q (w 0xfc4ea801b13c2 0x61401a835306a2 0x7c05b80b300da 0x123456e89c8803f) (w 0xc40a28b4f0626 0x2cc257806d0096 0x1ce42f78239115e 0x25142cf85ab122a)) (q (w 0xfe05984af06a2 0xfc07387530f3d 0xfcc3c4403f86a2 0x1f9c34788b10b02) (w 0x152c2b1879f04e6 0xd4401f89af13c2 0x1b40c2874306a6 0x7c08080b3095e)))) (q (q (q (w 0xc200fc0b7006a 0x10d4005403f904e 0x5e2068c1750922 0x12141b18a59150e) (w 0x12c3e683e50902 0x7c05b803500da 0xfe025803e81b3 0x16b421a84810331)) (q (w 0x16bc06c809b007e 0x13cc4808493043a 0x60c05b801f0b96 0x1d5a01fc06d0166) (w 0x2cc036817f0652 0x2344b680d081b3 0x7c036839f15ca 0x36401f408d816e))) (q (q (w 0x2cc25787a3011a 0x10d445e403f816e 0xdfc3e581750916 0xd41a9803f09ce) (w 0x2cc036801f016e 0xcc2a6879c807f 0x1a2c43b879f0f46 0x295c4ec86590696)) (q (w 0x7c01a836111d2 0x12bc249818502fe 0x1744059806d016e 0xc2019c04b007e) (w 0x12c005848b0dea 0x1f2c0ba80950136 0x295c036835306fe 0xcc273837f11d2)))))) (q (q (q (q (q (w 0x1b400f80b7006a 0xca4088401f8166 0x1e7c06a87a28067 0x7a01ac7570f3a) (w 0xfa40cd403f96aa 0xfa40a5408d803e 0x3840ce40b7803e 0x1d5a068c66b062a)) (q (w 0x1534036817f0066 0x1064206879f0f46 0x1c5c3ce801f0166 0xfa43d1854d0322) (w 0x1d0c206879f0f3a 0x7c0598419081e 0x153c06880aa81ab 0x147c2c0854b0aa2))) (q (q (w 0x1a3c34988b10a3a 0x1f9c13987570d16 0x1ce43a885af02fe 0xb3c426805b0f42) (w 0x1d0c42f843b01aa 0x12c3c1879d0f3e 0x103420083e900da 0x2cc20c8407081e)) (q (w 0x83c52640d1803e 0x2cc0bf806c81ab 0x42402e817881b3 0x12fc0a784a10016) (w 0x2cc0c1801b028a 0xfc0ad806d0096 0x7c05980e301a2 0x61405b874281c3)))) (q (q (q (w 0x1e7c3ce806d0166 0x20c4d440b781c2 0x1a3c45885810a96 0x2ba43f3808d04e6) (w 0xfa403681850e86 0x1e8c05980e10f3e 0x20e01f801f016e 0x2cc041840d0f3d)) (q (w 0x10c41ab40b7803e 0x79c0df865881c3 0xfa428a83850d26 0x13dc56b40e7803e) (w 0x42451380e701c2 0xf640bc8a990306 0x514245848d07b6 0x1b402582b90582))) (q (q (w 0x1034200803f01a2 0x2cc0418407081e 0x1e7a041c0b7003e 0x10c4071841501b6) (w 0x10640a2803f0916 0x6c00f806d0166 0x260427489ba816f 0xd3c46584130d62)) (q (w 0x127c1dc86890232 0x1184234854b021a 0x24401988d1128e 0x1b4059817f01fa) (w 0x2840318083003e 0xce05b810f0272 0x7b410881690ef1 0x1e2448482850626))))) (q (q (q (q (w 0xca44a386891196 0x5fc0c287570e86 0x1e84041806d0166 0xfc24584250f46) (w 0x1b405b8033028a 0x26c0bc40338036 0x1d0c046879e807f 0x2cc207840d11b6)) (q (w 0x18e0198593003e 0x1d0c3ab82731089 0x1e843cb87a30f3e 0xcc207840d02fe) (w 0x18c036801f0166 0x5141cf89f080c7 0xcc20382c100c6 0x20c00f806d0166))) (q (q (w 0xce03680b30306 0x542031c5631301 0x12bc041867f124a 0x23601980b30832) (w 0x23400380cd0c91 0xb040a289c30916 0x12bc041806d030a 0x2dc01980b30832)) (q (w 0x152c28b8112811b 0x217c426898511b6 0xcc1f485930f3e 0x2cc0468407081a) (w 0x5840194091803e 0x11cc06f409b8106 0x2c274800d0b2e 0x4540a0813d0136)))) (q (q (q (w 0x5fc3ab80910f42 0x1a2c31886891196 0xc42fa83150b5e 0x16042a585ef0a3e) (w 0x1a4c3f3868f1162 0x1e5c02d87510096 0x1d0c13983e900da 0x2134206879f081e)) (q (w 0x7c04684070066 0x1a4401409b8166 0x11cc144815900ce 0x1e842cb859908ee) (w 0x5fc3ab843b0122 0x1a2c31886891196 0x14742fa83150b5e 0x16042a585ef0a3e))) (q (q (w 0x217c3f3868f1162 0x1e5c02587830d26 0x1d0c13983e900da 0x2134206879f081e) (w 0x7c04684070066 0x246428940678166 0x150c1ed83d902f2 0x174404d806709d2)) (q (w 0x145445885810a96 0x1f9c13986930d1e 0x1e7c3c1809107d2 0x7c2078743081a) (w 0xc40598083011a 0x12e036805b0096 0xb4141825d085d 0xcec26381a10016))))))) (q (q (q (q (q (q (w 0x280c218891502ea 0x22d415c814510be 0x364529848d0912 0x103c025839f095e) (w 0x20c019808d081a 0x7e059806d003e 0x7c4be4033931e 0x16e00f88808097)) (q (w 0x1fe2033c3210f69 0x158c4dc4069803e 0x1d9c1f7877280db 0x23600f88728107) (w 0x692048c01f02cd 0xc4418782a1040a 0x2860e58a488137 0x1ee2059c27b037d))) (q (q (w 0x83c005406780ce 0x98418a8ab2816f 0x7c02140cd868e 0x3461308b688087) (w 0x25fa06cc01f0e65 0x3341a540db803e 0x37e00f8940819b 0x3864f9805f102d)) (q (w 0x5c2073c01f02d9 0x7c0b740fd803e 0x42600f847c8203 0x136a086c01f08f5) (w 0x7c23f410f803e 0x44e00f83d28223 0x1fda08cc01f07ad 0x7c44f4133803e)))) (q (q (q (w 0x52e00f893e8273 0x1a7a0a7c01f12d5 0x7c2fd4151803e 0x56e00f895c82b3) (w 0x1cd20b0c01f0e6d 0x7c3fa4167803e 0x5b600f87fe82d7 0x27aa0b7c01f067d)) (q (w 0x7c3f54171803e 0x5de00f87fa82eb 0x197a0bfc01f13dd 0x7c3984183803e) (w 0x14e00f80528323 0x1f6a0ccc01f03f9 0x7c4ab419b803e 0x6b600f833c8353))) (q (q (w 0x235a0d7c01f0601 0x7c02a41b9803e 0x55e00f815680ab 0x15ea0e2c01f042d) (w 0x7c4f141cd803e 0x74e0fb8160803f 0x1e720edc25b0ef1 0x1cc3a141e38722)) (q (w 0x117c23286a080e7 0xfac24b810e83cb 0x7c609d8b3e83d3 0x7de21f80c50d2d) (w 0x7ee1db80b9068d 0x2c4a0fec56f14e1 0x1f5c0ac42078012 0x86e18a808c842f))))) (q (q (q (q (w 0xd2c1a381d70171 0x75e46e82f08173 0x2c6a114c1c70251 0x296c1f342458252) (w 0x51c069881e848f 0xa2659983128507 0x158213dc27b0ef1 0x15c11d41df83be)) (q (w 0x86202bc3e3016a 0x8ac5a483ab077e 0x26240028b108457 0x265c3bc42a38432) (w 0xae612f8778855b 0x163c4db80ad07c9 0xafe25789e0815b 0x1de2160c4bb13b9))) (q (q (w 0xfa408942c79026 0x98406d42cf89ce 0xba641e810e85c3 0x2aa178c3150065) (w 0xef44c042f58ac6 0x9dc55a42ff8a86 0xc5e10880cc8603 0x44a190c27301b5)) (q (w 0x185c08041e383c6 0x56a192c08102c2 0x1aa40b3432d8d0e 0xcee18b8778866f) (w 0xcf63b480730201 0x29b428289a30349 0xcfe1088add04ae 0x1e7a1a7c8fd02cd)))) (q (q (q (w 0x14942c843539032 0x9e013836686ab 0x59a1acc87502cd 0x10c3bc435d8db2) (w 0xa5614a810e86c3 0x18221b1c3fd021d 0xb4416a82b3017e 0x9b43eb8677068e)) (q (w 0xbcc06d815904e2 0x15a21b2c0310f06 0x9c408e80d90566 0x1a241a3834b0446) (w 0x1774179815300d2 0xe5c24d810882a7 0x51430587990f2e 0x1d4403580f1030a))) (q (q (w 0x3c608a87830062 0x4341fc84270cd5 0x225424d8199021e 0x2843cd410d82b6) (w 0x404092804d00a6 0x51c0a2800b0ed2 0x4342e04053822a 0x7b407880530f2e)) (q (w 0xc3c186811500be 0xb4416a82850526 0x58442088950c2e 0x181c3a180d902b6) (w 0x9c4139879d033a 0xc54111832304c2 0x1b0c1a3834b062e 0xd940a987570d12)))))) (q (q (q (q (q (w 0x1a4018878306c2 0x17e0be806a80a7 0x1d5c3a182d5030e 0x5644a382730cee) (w 0x1e8c034868901b6 0xd2029c78300a6 0xd63ab87a30952 0x19ac0f783f500b5)) (q (w 0x118c191819d0c1e 0xd1c138826d08ba 0xdea050c0db039a 0x119452040f1852a) (w 0x1a24050410d87f2 0xacc02f814e8143 0xd1c138826d023a 0x2843ab818701b6))) (q (q (w 0x1a2401882f30f06 0x137c1b140a18bba 0x2843a1827307fa 0x28648b86f70d86) (w 0x7ea08ec2730555 0x2e413880f1021a 0x1d0c0c3875101b6 0x2843d18035023a)) (q (w 0x1a2429780530aee 0x28639186f70d86 0x1da403580b102fd 0x1d440188783030a) (w 0x1e641908743031a 0x185c33b89170142 0x1ae034816102b2 0x69c10882e104ad)))) (q (q (q (w 0xd84035879d00a6 0xf7428940538062 0x14940e0825d0b22 0x8aa035c1a515ba) (w 0xc32050c25d0b12 0xb440058285041e 0x97a058c1a70396 0x25442f840b9848a)) (q (w 0x84448540f1865e 0x5b423781b8821b 0xda08ec799100e 0x2820a9c84d0a46) (w 0x27c48281450a22 0xf9a050c56d021a 0x6520bfc2530a22 0x2854310817f14ca))) (q (q (w 0x284018832f1156 0x237416285f3056a 0x1ac197812b0576 0x14c3cf810d05d6) (w 0x3a416540a18062 0x1ac197829f0b86 0x16442c686e30ade 0x22ac0e585090016)) (q (w 0xcbc310819481d3 0x81404f809d00d6 0x3a412b825d14ca 0x14c3cf88ab0142) (w 0xcbc48a406b8062 0xc6c1ab872108a2 0x148c12885070c4a 0xdc0a9858f06aa))))) (q (q (q (q (w 0x43403582c1081a 0x98401880530f3e 0x148c561406b81b6 0xf1204fc84d0972) (w 0x7c2f9845b0b86 0x1a241a38315013e 0x76431f401f80d2 0x19ac4d982d08143)) (q (w 0x16c29c83eb0b2a 0x17cc2f884930a96 0x6e42eb845d0b5e 0x7c3cc82c90142) (w 0x13e4130879f0562 0x56433b87130d86 0x88c18a816710ea 0x7e0348689068e))) (q (q (w 0x974289837d004d 0x9e29281c106aa 0x814013801f0349 0x1a434480cd03da) (w 0x1e843c1806b0f12 0x14c3cf810d0f3a 0x7e06d82610062 0x7b429c854b0079)) (q (w 0x21d41a380cd062a 0x13ac03481670d12 0x36c130801f0f36 0x1e7c086879d0f42) (w 0x237a00fc03100a6 0x14542c38ab3062a 0x152c029879f0062 0x35c242884e804f)))) (q (q (q (w 0xaf400583a7145a 0x2acc012867907b6 0x15242c48921110e 0x1ae10885451556) (w 0x2c409d80b914bd 0x292c537875702be 0x21dc2f183150652 0xd2c344868b10d2)) (q (w 0x15142a5878304c2 0x1642050c0310422 0x29b40d2802700d6 0x82410885450142) (w 0x9e029879f0062 0x1ae2c6835f1199 0x14542eb87df0199 0x1e7c01882e100d6))) (q (q (w 0x2863d1802700a6 0x2334058c51502a1 0x28410282e10173 0x1e7c0188b23004e) (w 0x7e00f87a300a6 0xc410882050171 0x1742013c0530f3e 0x2d2c17c401f803e)) (q (w 0xaf43ab8a2d043a 0xb84559831500ca 0xcfc0d087a31646 0x844029879f09ea) (w 0x286018801f09ee 0x844050856301e1 0x7c27b84f5067e 0x7e029879f0062)))))))) (q (q (q (q (q (w 0x19ac08a849d0211 0xa4c21e8313085a 0x9ac2cc8597050a 0xde429086dd0dc2) (w 0x2861c585d90bae 0x124c08784e30f31 0x1b1c05085af124a 0x1a4435b88cb0fba)) (q (w 0xfa41a486890d1a 0xcd441b82610eae 0x754292811b062a 0x3c44f381a513d2) (w 0x13e427487a10f06 0x158c018854709ea 0x286029879f09ee 0x2ac075828100d9))) (q (q (w 0x98428a87e28157 0x2ac05cc58f0b16 0x17c42fa84550b5e 0x2ae029879f0ac6) (w 0x13dc0d085631571 0x24945018796819b 0x1e6408784930936 0x1e24363840d0dc6)) (q (w 0xd240b487570d22 0xfa40668315066a 0x149413f88370e86 0x33613084f509ee) (w 0xc40d2832f0155 0x2ac066811a8157 0x14c3cf801f0ef2 0x28410681ed09ea)))) (q (q (q (w 0x45a050c4f70062 0x2a40878475008a 0x3d4079833d0b2e 0x18d446586230d8e) (w 0x1a2434786910336 0x99c177876900e6 0x201c0c3874302f6 0xc4179879902ea)) (q (w 0x13a400f87790f42 0x1d5c0508b230f06 0x1ce0ab8742808b 0x234c02240a9883e) (w 0x1e7c1f480a90f32 0x1e8c00f877900a6 0x1642022c0a11646 0x11405880a985c2))) (q (q (w 0x284029879f1646 0x1d5c0fa81ee808b 0x201c1648347030e 0x1e643bc826504c6) (w 0x36c029879f083e 0x16c03486c30d12 0x1e7c20f879902da 0x1cc00f83e900a6)) (q (w 0x28600f87790f12 0x1d0c00f81570ef1 0x14c3cf80a10822 0x2c659181508143) (w 0x28402980a90f3d 0x2c8c31985f08153 0x482066c0b90b5e 0x1e6408e875700fa))))) (q (q (q (w 0x17cc3a1809f0982 0xc742e181570f2e 0x1e842b781a5065e 0x3342c380b10ef2) (w 0x1454050801f0062 0x1e7c05485230a4a 0x15b4058407d80a6 0x148c03e8357019a)) (q (w 0x14c3cf80310a4a 0x1f605485150142 0x1e843ce835d04f9 0x3dc068890a813f) (w 0x27c0ac86610162 0x1e0c0d880a90a2a 0x114050807d0f36 0x14c3cf801f0ef2))) (q (q (w 0x26c21b88b2803f 0x11615481a10542 0x65203ec391069d 0x1f43cb8915096e) (w 0x22404c809d0f12 0x7b4107800b037e 0x1140d28add1566 0xaa42a585630f3a)) (w 0x22c5f30be2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,32156760615971352800435352566068550420031044984846),(13,186),(15,1982646),(19,9297978765050564141172),(24,1523894),(25,60),(26,14020660535082456678497),(27,1085495068646301872),(28,1139543212648267957),(30,1139543212715114672),(31,932332544376094855),(32,4381495706021261461097490666356870),(33,925743),(34,626471413319602002178296111276),(35,34456525915544701768908806),(37,14831853648),(41,1491057),(42,126456119214177),(43,586846450401634976841080094856),(44,1035941724151701638),(45,6510313552),(47,819741454045945879),(48,109412029908202684592807978),(49,76473450479738995181469900),(50,103916399558813),(51,9298240005718076661856),(52,413),(53,623994626214584604382704558250),(54,1139543212648112304),(57,1179695),(60,1823983689688825871),(62,486447589735653418),(65,8855364983771751915550),(70,491568),(72,7583793199),(83,623994626214584604382704558251),(85,9335110947276701663400),(86,8892393607403165786257),(89,1085463728806281351),(91,842269349062525062),(92,132506990542964),(93,986391134678106271),(101,467997858884264306003884032134),(106,69520134529876093897367686),(108,420),(109,48),(110,79171347423311),(111,50583642456090),(112,1094478076094898315),(113,132506252378321),(114,9335137990317962666160),(115,157232243359766),(117,132505379938449),(119,10671497244),(123,1139543212648169648),(124,1085481321395208337),(125,842260551761551502),(126,157232243326990),(127,3547325),(128,157232243359758),(132,1558296054712582170),(133,9298001285247925452954),(135,193520556802128),(136,1558295504352788506),(137,1504246261309063182),(140,1504245711217672206),(143,37480832969660159670714408),(146,1751930493697449994),(148,932341341542989959),(150,72846451646433980965052561),(153,2080555022),(155,68727195009084),(156,8389001245),(165,8389550168),(167,3691397142),(170,1085495617529675945),(171,385041),(172,432),(173,416),(174,842269349196734606),(175,129207784136843),(176,428),(177,1085496717980688557),(178,113652235435006656753975369),(179,424),(181,2080587798),(182,6510280784),(183,517972787932479526),(184,63779392733266),(185,96768164479022),(187,63779258556504),(193,24181431311148993462222862),(200,68727262249052),(212,43432789852177),(213,31131758528153741401669642),(214,76171255868779487197659196),(215,12322861933837510909966),(218,130305953980587),(219,71031291808897980798419078),(226,1080990366688133217),(232,1441290435331063855),(233,50029859676174),(235,842274846419402904),(237,96768432914478),(239,307042983687456023622700843014),(241,12323478933583933595662),(242,1837521980254421017),(244,1585320401255915597),(248,8080516178031825715357),(249,32340684347767820887670790),(251,28110587807869520008265734),(252,7707625169460437423097580949741640),(254,1139543210836074669),(255,17531121683048928624328710),(256,981871590655615111),(259,96768768565387),(261,226515570262104),(266,62129319837744),(267,321),(269,1548336),(271,14942092409126336552975),(275,14462490561363849658374),(276,932345739925078151),(281,856689267197407851383156326406),(285,130302598029450),(291,8634058125027579117706),(292,9298240005716868702286),(300,1139540462795194525),(311,128105185681579),(317,132503030800430),(321,70730241049204429214081162),(323,3579078221848289452046),(324,6899906536868590977178),(325,986391133134340230),(327,72846414743955678869184710),(328,1139543761330069661),(332,1035937327380496551),(333,916151800327122249307646722098),(337,8634112168221497196715),(340,9003105586046356021395),(342,792727003308638254),(343,114852565067384285721010205),(347,1139542662825058485),(348,93469629595694),(349,102816753819818),(351,626470808524578760987007107276),(352,1139543762806776013),(353,6973693518111768363158),(355,1058448727910498350),(356,193520556695625),(359,100953607963565375965708302),(365,846779546565034131),(368,177),(369,1139543762806472877),(371,8855450582408893153424),(372,176478126571600),(374,43433863667734),(375,21475221521),(376,189),(378,9335137998013873062076),(379,409871001766641678),(381,10403111055),(382,12765628834750780792858),(383,8707921672962785812686),(384,1085470876840091821),(389,1085468127255675049),(396,73148646149313139567640714),(399,1053939631262097546),(402,43433863667738),(405,14698143899),(406,63779392602162),(408,5132048865247106901334425022660752),(411,335),(412,599229174639565999459586490502),(413,175937632559150),(417,76171182140359338062487722),(418,842273747645841542),(425,21476802607),(426,1085494517749383337),(428,363),(432,1425521),(441,17531416866987303042629638),(443,76171219020333934464827560),(445,6510313560),(454,34759974995184208725999622),(457,6936818045462168944774),(460,76171219020333935337275560),(477,1058470171944280203),(482,1085491220020134100),(483,130306356682952),(486,139103053766856),(487,851206721006551054),(490,6936818045460759527558),(504,10671579275),(523,1139531116342124698),(525,1085466478122492072),(528,10671579283),(529,1139531116342493384),(547,14698111110),(563,626468388938756412872705859722),(565,626470808745980222817856749714),(566,123709622419609),(577,792729753027223687),(609,11946770586),(610,1135028616763613340),(612,1090001416717295821),(617,914331340006154379),(686,33853944816841031007174696),(722,76473524199153047258488986),(738,1135030266030686301),(763,9335115471769533120691),(768,216055242899462),(771,213308745809960),(773,222652312666118),(774,224851335921670),(775,224853617901608),(776,109412029912708484048838735),(778,1135020363647705166),(779,3514655),(785,3481873),(786,1085491220020134095),(793,139100906021032),(794,3383583),(798,3547423),(805,3186983),(807,3186987),(808,218258695880776),(811,3318099),(812,131953073455153),(813,134706416525492),(814,3481903),(816,3547439),(817,3186995),(821,222656742391880),(822,131951059410991),(827,3547447),(828,129207784038539),(831,134706416476306),(843,3099395317538511470598),(845,76171219020333936612565192),(848,224306009833544),(851,3383631),(852,3481935),(853,3514703),(860,481935743771099215),(862,3514715),(867,3514721),(870,1053937981860438171),(876,3481959),(881,132505379938511),(884,1085481323139809415),(890,1053958323832209555),(906,16912392307),(915,9298244509318241714380),(924,9335151511563212128460),(926,927828394320977935),(934,7600761199081552486428),(935,1094477526070542490),(958,2621617),(960,126447528566823),(998,113813011112078),(1003,3547457),(1004,3547184),(1006,3449209),(1016,1693417239149863000),(1027,15033630809),(1029,26391433527310),(1033,1058448728514674830),(1036,21475762223),(1037,8855419025868775497821),(1038,26391433527334),(1039,8634062630277010899082),(1040,1914089222441812010),(1042,1134993975368638494),(1043,1094477525801844870),(1051,1139543212648366288),(1053,1139543212648317130),(1062,139103322218696),(1069,1080963428250878096),(1070,1085497268005109960),(1076,3383607),(1082,3481963),(1084,932341340804694166),(1085,932341891634380959),(1086,213310893555784),(1090,102815008776326),(1093,842269348257251467),(1097,1139534415481421978),(1105,8929278060856559296542),(1106,8634085096041432768608),(1107,8265123215508995563547),(1109,932347939015483531),(1111,132505715417264),(1113,1099011915446370482),(1122,3449203),(1126,9298244509318241452204),(1127,76171219020309195453202601),(1133,933990),(1134,102816753819802),(1138,8633918497494601515146),(1139,1499250),(1141,13651113095330943262770),(1142,206715971444761),(1144,1666400589322141746),(1145,3416435),(1147,270242369075757070),(1148,213856219643910),(1151,1035941727305842822),(1153,100615985488010),(1156,1666400589322010674),(1157,1139543212648317098),(1162,1139544861244612796),(1170,1139544862318485724),(1171,1859767),(1173,842269349196808334),(1175,96218677321870),(1179,3416427),(1185,824255500577259655),(1186,8634067138824709456076),(1187,21475860509),(1189,1135037413930541228),(1194,102815746965565),(1199,68725987041368),(1200,932332544376094859),(1202,1085491219147604103),(1206,114363102478471),(1209,130307229155533),(1211,936862535235461255),(1221,62129319903279),(1225,76171255940846431783051471),(1227,792729753094414482),(1237,1062978719844114637),(1239,1139543762471190745),(1251,76473192009122789901680778),(1254,986391685037965469),(1262,1139543762806735053),(1275,21475860533),(1276,1139544862318100653),(1281,1103511116020621519),(1282,1089992070801252557),(1286,1094495119531794579),(1288,8117553796212002873523),(1293,76473487395749536770457772),(1302,1058448728716075162),(1307,213308745850927),(1308,13429788193594314203180),(1311,222104838873135),(1312,193520556769360),(1313,102816485294234),(1315,1139531114798727325),(1318,8486322025257252274310),(1319,896312544523829383),(1327,71032730812578761746538634),(1328,1139544311085883549),(1335,103366643761299),(1339,1139531116342476954),(1359,133055739748498),(1362,128108541304966),(1364,126458401448070),(1365,129207784546474),(1367,1008892086827352125),(1369,846779546095444138),(1371,1139543212312354989),(1372,1139543762470928564),(1373,986399381686542483),(1375,1080994218401956011),(1376,101716571013289),(1377,1085495068646342832),(1382,510083890325488161882828259462),(1385,9335151511563211866284),(1386,1058470170803527855),(1390,132503232192687),(1394,1058466322915647630),(1397,9298212923638247186507),(1401,128104850071694),(1405,918845935957803149),(1410,13208386729564038815782),(1415,579425459663898580501503492230),(1423,1058466322848489614),(1424,1058472370161959051),(1426,13355924648408021327914),(1427,8043492070650799120522),(1430,1139540463198101692),(1432,1062978719843836079),(1433,842273747646120104),(1437,1058449279075877039),(1438,990912328102273181),(1439,6899906535768945041562),(1443,9298240006267967250602),(1445,8080516174183870578843),(1447,1139513522210095258),(1453,8486484121854260568154),(1454,8265123242997524987979),(1457,100065758928919),(1463,134704738664600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x65204dc5a5091d 0x1e5c04d813b028a 0x3ac3c483a900fa 0x14a41e285910dc6) (w 0x15b42f48357115e 0x83c0f685bd0a96 0x2b7455982110f3a 0x69456e803d0b7e)) (q (w 0xc400f80450b7e 0x11617880530f3e 0x99c08788ed001d 0x1d0c3cc80770592) (w 0x1f7431186c70f12 0x1b8c07580e30d4e 0x1a34347869107d2 0xd1c3ab80b90d12))) (q (q (w 0x16bc18a83350bd6 0x1e6417482ee801f 0xfa407580e30e86 0x1de2fa80b90926) (w 0x1d0c13080eb0b21 0x14a410b82ef0696 0x1dc2b6809b86ae 0x1e7c2d785bd001e)) (q (w 0x1de4018801f00a6 0x26a007c1d5008a 0x1de42f885f30792 0xb441aa87808137) (w 0x36c33b83e904c2 0x22cc142815900b6 0x26c25c844b0f32 0x17c42b185f30926)))) (q (q (q (w 0x1e7c00f82f10ef2 0x694007878300a6 0x1b34186400f808a 0xa8419780ab169e) (w 0xc400f800f0342 0x1dc3bc400f808a 0x27e418085af0b7a 0x1e7c00783330ade)) (q (w 0x3e018801f00a6 0x1163d18217128d 0x1de10885cb06ed 0x1ca022c00f0089) (w 0x1160228757030e 0x5ac099821f029d 0x26e4fb834b147e 0x12400985b9008d))) (q (q (w 0x3f416982d50bae 0x18d443487dd01ce 0x2d8c04d86890d1a 0x7c2c982f30f06) (w 0x1454018800f0f46 0x1a244a380ee8027 0x1da40ab80690e86 0x11400787a30026)) (q (w 0xc0403b8ab28027 0x3c00f80130ef2 0xbc401880530f3e 0x6a41ca81248027) (w 0x2643c487430ed2 0x181c29d809d0112 0xc9c2ef88750016 0x16e401981670552))))) (q (q (q (q (w 0x7b4013879d0b5e 0x2acc107821115e6 0x3c3d1801f0f06 0x4c0ea82f10062) (w 0x1d0c02f8756804f 0x55c022894705aa 0x1a434487830362 0x3c3d181590cee)) (q (w 0x1e6c01387790067 0x4c029879f0a4a 0xcc46d401385c2 0x1aa013c01f0b26) (w 0x4c0968033814e 0x14c3cf82e1001e 0x11601880270ef2 0x81c4cb813d0145))) (q (q (w 0x16a433c404784b6 0x1140238a2d104e 0x84412b825b004a 0x7c00780130066) (w 0x1de417080530f3e 0x1d5a022c031004e 0xc4c09a8797050e 0x2c3b48799141a)) (q (w 0x21ec01b83db104e 0x1c42c883e91156 0x84412b825b004a 0x7c00780130066) (w 0x1de417080530f3e 0x3e0228031004e 0x402009c0690415 0x12a402d401f80e2)))) (q (q (q (w 0x9e2c985d0804b 0xc4a018c5b10321 0xadc50d403385be 0x11e1ac853c808b) (w 0x252a024ca610521 0x56a029c2390bda 0x1de202fc59911e6 0x84c2a4406b84ee)) (q (w 0x1bd440f40778746 0x2cf204dc009028e 0x79c41b409f896e 0xcd412c40a181ee) (w 0x96c0ee88128147 0x20408c40a78422 0xc2c20d82568153 0x22943d840ab853a))) (q (q (w 0x2e61e18afa8163 0x33605a822f0431 0x232068c8eb0f51 0x228c02f40d78cb2) (w 0x16202fc7750ede 0xa644bb4059800a 0x2dbc2f940e3839e 0x3a60ab874681cf)) (q (w 0x2b0a075c4b51409 0x22bc1e240ef82aa 0x12d44ee40f186ae 0x264083817881e7) (w 0xec0c940f5828a 0x22c37440fd816a 0x43e40c8778821b 0x132208bc3351399)))))) (q (q (q (q (q (w 0x24141411b8792 0x4860048466823b 0x2b2092c1410671 0xf1c1f140ad8822) (w 0x173408d412b8f9a 0x78c3cb411b8ae2 0x1d1a09ec337025b 0x9bc2c5414184ce)) (q (w 0x2aac2b282ff0b1e 0x54657587ae829f 0x12420a7c14f00c5 0x160a0a9c48d153e) (w 0xe4408941558a2e 0x5d604081d282d3 0x2ae20bfc2690b01 0x1e7a0c8c3330346))) (q (q (w 0xb7c12b819386c2 0x64411a8231061a 0x173419982e30666 0xeb41da85368323) (w 0x3dc0508280832b 0x158c4d580628333 0x13c1ad869680c7 0xdc42158427164a)) (q (w 0x13ac17e8119032a 0x1aa41c881690d72 0x58435e816710ea 0xfe083803e8233) (w 0x2740b4c2e104b9 0x71c0b44195838e 0x65403987788337 0x5160a2803e832b)))) (q (q (q (w 0xc1c1e68a030be5 0x150c2a489930256 0x2c7c0a984f50822 0x17341cf85cf15ca) (w 0x11ac211412b8116 0x1ce20cec3cd0b9a 0x1ec20d1c411080a 0x1a4389816d0fe2)) (q (w 0xbc0e3810e834f 0x69c40381030076 0x22c0d185af0f3e 0x5643eb840f07d2) (w 0x4ac20883cd0b9e 0xf640ce410f8816 0x102c208812b021e 0x2cf401a410f880a))) (q (q (w 0x55201ac0690e46 0xbc0e3877904d2 0x1e7c40381030076 0x1b1c52080690dee) (w 0xd41ec879b02c2 0xfa4208840f0116 0x7b4114402f8b9e 0x2c40bf85390ef2)) (q (w 0x19c3db87b50f66 0x21d401780358b9e 0x103c03486f702ce 0x12c2e683e90822) (w 0x1bdc43a810f006a 0x1044207806902ce 0xbe2e6812b07d2 0x24201ac31f0199))))) (q (q (q (q (w 0xd63bc803512aa 0x9740ae82790349 0xa1414e829b006a 0x173c0ad88f30116) (w 0x97413c81d6806b 0xac01a88e505ca 0x61c1f2802d0042 0x1a6a015c5cd0116)) (q (w 0x4ec0a9802b021a 0xbc2e6812b0b9e 0x1a6c1f1402b832a 0xb62e7808b021a) (w 0x9840e889430ef1 0xb40ac80db0fae 0x4ac017808b0056 0x1de2015c007000a))) (q (q (w 0x1bc117812906a6 0x51406d826101fa 0x3ac002802f0116 0x1c0ac87d70056) (w 0x2afc051402d8b9a 0x1c095802d148e 0xb62e6802b01d6 0x12411d82e101f9)) (q (w 0x514016810d10ba 0x142e7802f0116 0x39a016c02b000e 0x26bc2b8810d05e2) (w 0x12bc0c8818d09ce 0x1c095802f005a 0xae2e6802b01d6 0xac0e381c301c5)))) (q (q (q (w 0x65400385cf005e 0x1e7c4c587b08057 0x1044207880702da 0xb63bc819507d2) (w 0xbe0ac87d706a5 0xa22009c8070025 0x15c0b1854104fe 0xf040c583ab0402)) (q (w 0x1ba41f2885d0042 0xac0028965030a 0x64c00981950116 0x4e2e684f5005a) (w 0x158c3d184990061 0x21742a583c10756 0x25b43d087970f32 0x22c01580050dd2))) (q (q (w 0x6340ca84110b9a 0x25b2010c1950026 0x8bc188402d8172 0xb8405a802d046e) (w 0x60401581870402 0x4c0ca808b0076 0x1e7c13482148027 0x8400983e90f36)) (q (w 0x22c0cd85cf0ef2 0x25c06a4013832a 0x9dc12b4021800a 0x216a015c1c7040a) (w 0xd0c2a2402d8342 0xd45a38b3a806b 0xfb435040358422 0x7941bd816d092a))))))) (q (q (q (q (q (q (w 0xee0b086c703d2 0x48c0b580c10221 0xb8a024c1610d7a 0x204a025c19903fa) (w 0x92014c0290046 0x394492402587de 0x19e03682f480af 0x1be0e381c900a9)) (q (w 0x1672033c06701ed 0x23e4328828d0852 0x158408f86ed0dde 0x5411281d90af2) (w 0x92c40e8375009a 0x1b640ac8661160a 0xec40ad88f302ce 0x21f200ac4eb008e))) (q (q (w 0x1db2026c495092e 0x164c55c408b82da 0x25e2e6800e8123 0x1e82051c5930871) (w 0x164c33f40b5854e 0x3362c984f48173 0x1e8206ac5930cb5 0x164c50d40e3941a)) (q (w 0x3ae2c981ac81cf 0x3ca07bc5930661 0x164c09240f38b26 0x38607087a081fb) (w 0x1e82086c5930581 0x164c18c410f8e9e 0x47e2c982be8223 0x54a02fc59300bd)))) (q (q (q (w 0x164c02541238b26 0x1162c980448097 0x8ca04bc0970f41 0x67c46741258592) (w 0x59c27588208253 0x5163c6878f0257 0x21d403e8b5b0a71 0x1b1c092407d82ce)) (q (w 0x16a092c1610d7a 0x28fc06d41538932 0x5762e7800e82ab 0x6a0b6c54d0255) (w 0x4a41bb40138026 0xeec14581b68253 0x17a4273417f838e 0x1ec0938100830f))) (q (q (w 0x64e161830c80f7 0x692043c08702f1 0x844053892b1486 0x65624285f4814f) (w 0x24003817d1599 0x592097c105025e 0x18c01c41658a32 0x173c0e24039829e)) (q (w 0x19400d40638f6a 0x38607e80e080cb 0xe8400480590245 0x3f600785cf11ce) (w 0x2c9429b822103fd 0x249c52f414f8722 0x5f600d809d000a 0x692051c2e70145))))) (q (q (q (q (w 0xac18580ab0326 0x173c066402b838e 0x2b040d28191006a 0x8c015802d11ce) (w 0x6c10882570112 0x284407b4193838e 0x33401a80a3095e 0xb40c985cf05ca)) (q (w 0x84447382570056 0x22404e817d0036 0x5a40e380070046 0x540954023838e) (w 0x44c1d7805a802b 0xae0b086ab07d6 0xb614b82b3068d 0x1d5a051c601044d))) (q (q (w 0x19b207bc137093e 0x1de2089c2610b1e 0x3e43bc416984aa 0x13c028804681f3) (w 0x5f6102877880a3 0x1de20c9c92b0ef1 0x2b543bc40a7814e 0x15c2268a768333)) (q (w 0x3cc033806d06ae 0x6ec027824a80af 0x19e03e8144809f 0x7e2036c00500a9) (w 0x54c4af845d08c6 0x1f603487230932 0x1d72044c0890ef1 0x5520a9c7490316)))) (q (q (q (w 0x1a434489f700f2 0xf9c5278a4c80f3 0x1f62d8807c82ab 0x240a183a50245) (w 0x52e403814a8287 0x1de2041c0830115 0x8443bc408b837a 0x66e0e387788317)) (q (w 0x1de204ec09d0ef1 0x8f405240998132 0x67612b8778814b 0x1de20cfc20f0ef1) (w 0x94c3bc40938126 0x69e12787788347 0x1de2042c0850ef1 0x9d43bc41a984f2))) (q (q (w 0x6c61268778835b 0x271a0dcc92f0ef1 0x2adc3bc41bd847a 0x70656e8778837f) (w 0x1de20e1cac10ef1 0x21e43bc41c794be 0x72e5a587788393 0x1de20e6c30b0ef1)) (q (w 0x8f406541cf8726 0x6de0db87788197 0x23920e8c88b0ef1 0x8f415141d3847a) (w 0x75e516877883ab 0x1de2090c23d0241 0x1dc3bc41d99662 0x26e11e809a80ef)))))) (q (q (q (q (q (w 0x1de2059c0b30ef1 0x2ac3bc40f581ea 0x35e11e80d68157 0x12a0eec4830ef1) (w 0x843bc404b847a 0xd601a87788043 0x1de2014c0290ef1 0x2dc3bc406f80de)) (q (w 0x5fe0bf8778816f 0x1de2097c23d025d 0x5543bc40238046 0x78e04a8b2082ab) (w 0x7220f2c26102e5 0x3f4481800b027e 0x7265878246827f 0x28fa06ac0d5030d))) (q (q (w 0xbcc00d41878cd6 0x1a4344833a83cf 0x27400541ef8036 0x841cf815501c6) (w 0x334473801b0316 0x8600d839f0332 0x12dc20b81b50bed 0x4ec19a809f022e)) (q (w 0x5b43bb409d8036 0x38e14e801a813f 0x6a08bc32f0035 0x52400d41558316) (w 0x51e0a3801a8293 0x6a09dc13b0035 0xc1400d418b8612 0x4c6098801a8333)))) (q (q (q (w 0x6a09ac1350035 0xc4400d41b5861a 0x7e6187801a83eb 0x80a0fdc3350035) (w 0x79c14b41fd83ce 0x2d605a801a83ff 0x6a0bec17d0035 0xa9400d419f833e)) (q (w 0x80e181801a8403 0x6a102c3070035 0x237400d4207910a 0x82e537801a8413) (w 0x6a0dec1bd0035 0x3ec00d420d85b6 0x71e0e3801a81f7 0x6a107c2c70035))) (q (q (w 0x291c00d41938326 0x84e15d801a8423 0x6a10acb330035 0x2aec00d4217967e) (w 0x8765a7801a8433 0x6a0e5c1cb0035 0x73c00d421f8c66 0x32e065801a839f)) (q (w 0x6a0dbc1b70035 0xf5400d41d183a2 0x42e085801a8443 0x6a0e9c1d30035) (w 0x75c00d410f821e 0x47608e801a83af 0x6a0f8c1f10035 0x76400d41218242))))) (q (q (q (q (w 0x26e04d801a83b3 0x6a019c0330035 0x2ac00d40f581ea 0x58e0b1801a8157) (w 0xdca0c8c1910035 0xd400d422383ce 0xa6014801a806b 0x6a112ca430035)) (q (w 0x38400d40bb8176 0x2de05b801a81c3 0x6a0bfc17f0035 0x29c00d4227868a) (w 0x29e0f3814e8037 0x692016c1e70059 0x8940c9814f8372 0x1d7c012878e8327))) (q (q (w 0x6a40ee40258f86 0x77617881f88373 0x4c05b8227028e 0x67c08841e7833e) (w 0xb92112c1c5000e 0x201c0414045808a 0x114076810302d6 0x89408a818b040a)) (q (w 0x20e0e2819b02fa 0x1d5c01282af0f45 0x1c8c04182250276 0x1e64473879f00d2) (w 0x9600781ef03ce 0x89c00581470985 0x1da2041c0fd0026 0x18f4076c0710202)))) (q (q (q (w 0x44408a82b902b2 0x71400280070336 0x9404188e70f32 0x1232012c1ef001e) (w 0x6941d4827b01ca 0x67c0aa811701e6 0x2ac066817e8107 0x2ae0aa81d7021e)) (q (w 0x2c014819b05c9 0x6d410f83410426 0x51c0e5806b042a 0x7340f880ab0292) (w 0xbc40e7402982aa 0x39600780130157 0x20c1d482190221 0x672041c0f3033e))) (q (q (w 0xa40df80830066 0x4a404582e48067 0x80408e808386ee 0xa40be819f0222) (w 0x23c43dc40f38066 0x67403782850162 0x231401980f30986 0x7e2014c02901b2)) (q (w 0x1ac13d82150436 0xa6473802904c2 0x96007802501ca 0x2dc0cd80ed02e5) (w 0x56431e8115055a 0xb840078025028e 0xce18a81b4804b 0x25a035c31503e9)))))))) (q (q (q (q (q (q (q (w 0x57c0e34027804e 0x3b602480a680df 0x3b2079c2490289 0x1efc3e1815109d6) (w 0x18f403d816710ea 0x4c02a40ed82b2 0x40c03681c68207 0x9c01280cd0f32)) (q (w 0x1e62036c02711ce 0x47601381038206 0x1a8402684270d71 0xb24024860d11f2) (w 0x1e241c881e900f6 0x56431e879d0f2e 0x343b480690d86 0x1b4013802500aa))) (q (q (w 0xd6c17b404d823a 0x12403d80a700fe 0x1ecc0588b5d0f16 0x1343b687b10f4a) (w 0x5640b3863d10ea 0x239c012806d023a 0x126c17e4025804e 0xa40e28798804f)) (q (w 0x9407a832b027e 0x2640bc4029801e 0x13602a8049820e 0x1e5c3c480270ead) (w 0x9e0b086bd0f3a 0x2c04c819b041e 0x45409883f10842 0xa43cc8103009a)))) (q (q (q (w 0x842012c00f004a 0x1740c94029813a 0x17610180e6809b 0x1b63b7809f0ee1) (w 0x1e9c3d7816d0f51 0x2760f280da80ff 0x23341bb81e102e5 0x1fe03f87aa813f)) (q (w 0x1dc43b380610ed5 0x1b43b940a78ede 0x3d60f681f480db 0x1df40b9411d862a) (w 0x22c0e182e48253 0x7ec08b8b27034a 0x10209dc155036a 0x139c0648213098a))) (q (q (w 0x634593814d034a 0x106206818908da 0x10407c8065031d 0x8e409d8035039a) (w 0x1dc11381b7036a 0x239c06681d91556 0x3c01280230042 0x33433c402182aa)) (q (w 0x6c0eb810f044e 0x55400780250046 0x9401184468037 0x1ba011c01b001e) (w 0x840078023124e 0x69c2c8401b8036 0x4c0cf81c9154a 0x94206828f001e))))) (q (q (q (q (w 0x8e10a84c28043 0x239a01ac0ab001d 0x67c01a80070222 0xd600d80e5001e) (w 0x804091804d0221 0x39401a810f0986 0x2d201ac00f0036 0x3c0ee80e300ba)) (q (w 0x4f2020c17d0036 0x2a026c07507e6 0x6e43a1405d8336 0x1340ee8215044e) (w 0x104473876901e6 0x3940f6817d033e 0xd4007879f0036 0x234130819c8083))) (q (q (w 0x130c18a82150116 0x3c020819103ea 0x85c07b87a280cb 0x7d418a810f0116) (w 0x6a40d6821480df 0x224042822680eb 0x1d0c03a806f02d2 0x1e5c2618789009a)) (q (w 0xd402080650ed2 0x3c3cf801b01ca 0x8e0c88022806b 0x7ac2f9858501a9) (w 0x3bc059801d0972 0x89c16b82df007a 0x38c0e08203042a 0xd4473810d03ba)))) (q (q (q (w 0x67c0be800f004a 0x69410482e4803b 0x80404181b104f6 0x239c40f811101a6) (w 0x1060cf817d001e 0x5f404581b106ed 0x152c033879c809b 0x1e2409e83e90b1e)) (q (w 0x38c0e0809f00e2 0x5f400e804103ba 0x3c01a88e703da 0xe6200ec01b01ca) (w 0x7d418a808d04c2 0x6c00e81cd0046 0x2cb200ec00f006a 0x5f400d800f0236))) (q (q (w 0x8e012801d040a 0x33c0e481a30089 0x6c0078013016e 0x8140c5819f02fa) (w 0x1e2201ac023003a 0x42406f836f071a 0x58435e8493109a 0x1eec22d81768083)) (q (w 0x152c2b8806712e6 0x404008816a808b 0x104008c1610c2e 0x29c3cb80450bea) (w 0x4540b38875006a 0x2b4c2d7879f03da 0x74102817d0036 0x3c4738023004a)))))) (q (q (q (q (q (w 0x40403881288047 0x51c05b819b006b 0x8c036801d022a 0x1f5c0b0861703da) (w 0x10600d800f02b2 0x3c009801f0391 0x67c00e81150036 0x1d5c19480f6803f)) (q (w 0x2dc0cd8128808b 0x1c40768045026a 0x7c07981010022 0x185c3eb804100fe) (w 0x454036816102b2 0x6c007801d03da 0x4600788e70046 0x2dc05c80131289))) (q (q (w 0x940a384af122a 0x74102801b001e 0x170c2f480f0803f 0x2dc01e80c90596) (w 0x66c0d882d9034a 0x40403881290116 0x185c3eb8875014e 0x840b0815902ce)) (q (w 0x45400d810d003e 0x8140c5817d03da 0x74012801111ce 0x185c01a401f801e) (w 0x1da40ac87d702c2 0x6c008801f009a 0x4600e8115001e 0x7e071819901cd)))) (q (q (q (w 0x53c0e182fb05c9 0x6d408b81a50116 0x6c008801d003e 0x3c473800f0322) (w 0x40403881da803f 0x185c04682610ed2 0x7408a803302c2 0x1c415c40218022)) (q (w 0x8e0b086170202 0x8a012c82500bd 0x74008811505be 0x7c0108285004a) (w 0x3c473800f0036 0x8040e082ac8037 0x4400d802101c6 0x832008c01d001e))) (q (q (w 0x3c02480b705e2 0x76261801b8022 0x5a4130806b0119 0x89c0e8809305ba) (w 0x3c024801b003a 0x26404e401b8022 0xfc4210805d016e 0x7600780110036)) (q (w 0x7410380990571 0x6c1f8842100ba 0x2a008c011001e 0x574008401b828e) (w 0x1ee455780ea8023 0x7e0218010803b 0x166200ac01502dd 0xc2da8665005a))))) (q (q (q (q (w 0xec40ef400383e6 0x92c09580470366 0x7da010c1670cba 0xacc09b85e30772) (w 0x5ba011c0c70446 0x14401181b30032 0x58430b81330202 0x36446285990e46)) (q (w 0x1c4c0b386d902ca 0x8140ca402380d2 0xe448585631076 0xb60f9824a804b) (w 0x49c306803b0145 0xc8c1a34033817a 0xbe0178010806b 0xb2011c02302e1))) (q (q (w 0x99451b864b0376 0x182c325804e805b 0xee1328a3f146e 0x2a412585350b31) (w 0x198c00c801703fe 0x92a016ca37005a 0x400b803d83fa 0x2f451b803b0c9e)) (q (w 0x1aac016400184c6 0x198406c88c502c2 0x242200bc08102b2 0x4cc03c80c50186) (w 0xb606c88c502d6 0xee05f80c10659 0xc54050821503f1 0x9840c188f707d2)))) (q (q (q (w 0x9402b838b03da 0x58c008883b1216 0x16cc0c340418072 0x1043d140438b6a) (w 0x10600880cd0102 0x1160d282150439 0x9fc048873d079d 0x7b413080450342)) (q (w 0x942b1803900ae 0x58c02087951216 0x574066802f001e 0x1408840258022) (w 0x45409080550083 0xd6c0b74045864a 0x99401081ab03e6 0x1f64028803504c6))) (q (q (w 0x1ecc3d880b10eb6 0x2043eb8029008a 0xbb419280bd02b2 0xcc06887a68053) (w 0x6f414287d90086 0xac1648005001a 0x58436382cd00aa 0x20417680d9118a)) (q (w 0x16192811502b2 0x1e940fd80f500c1 0x143d987b1114e 0x4540ad89370052) (w 0xe2c1674005864a 0x12bc08f81230892 0x54a014c10d1126 0xae3d3815702ea))))))) (q (q (q (q (q (q (w 0x13ac08c847502e1 0x44040879d0f2e 0x1e7430887968067 0x16d430786f31472) (w 0x1f6413182650066 0xc940ac815b126e 0xa4015812d0022 0x5843558121000a)) (q (w 0x15dc19281150102 0xd6c00140058022 0x144010823f02de 0x1f64275826304ca) (w 0x2f400287bf0f86 0xb3404082ed064a 0x23140ac87d70aee 0x7ca001c01101b2))) (q (q (w 0xa1400c85990b6a 0x7b411f84c302de 0x14413182650042 0x4043ec8115017a) (w 0x58430b81590266 0x1627580d9118a 0x36c12082430029 0xc3c6878f000a)) (q (w 0xbc2bb800f004a 0x2001c15d0022 0x19843eb87d913ee 0x10fc2ae80308003) (w 0x7fc484842d069a 0x28fc51b86570cc6 0x27dc3ec826304ca 0x231416680058fae)))) (q (q (q (w 0xc9405e815901b2 0x193c01e401585da 0x1f641318a370356 0x5403d80198cc2) (w 0xc9405e800113ee 0x15dc166808105da 0x5643eb81610c2e 0x12000c52f0022)) (q (w 0x185c0808019024e 0x27dc06c88c502c2 0xb401d81590fae 0xb401d8079000b) (w 0x14bc000878d0c2a 0x17740088577059a 0x1eec00b87d88003 0xbb419280bd02b2))) (q (q (w 0x142758022802b 0x27dc00a80058b62 0x5643eb80810b62 0xb401d8078802b) (w 0x1e3430a8005002f 0xc2ee8001002a 0x3c166801102ba 0x63b4802f0aee)) (q (w 0x3f4001c22703a5 0x1c5400b40158022 0x2b442e40178f46 0x1543cc840d0096) (w 0x6600980110ac6 0x1e8c3cd80170009 0x15dc16680110032 0x3c000815d005e))))) (q (q (q (q (w 0x3f400d8014800b 0x5e02a8798802b 0x82c0fa80590299 0x1c9c02984bd03aa) (w 0x162c1a88625046a 0x2a941b58aa9006e 0x54081840d051e 0xbc0ae80050026)) (q (w 0x1da4000800f0022 0x60405280fa8003 0x3fc07040058012 0x7c031400982b2) (w 0x4744054015801e 0x21c336807101ae 0x4400a810702f2 0x49200ac00f0002))) (q (q (w 0x1e443da87ab1036 0x4c41958115003e 0xfc4210800b001a 0x2c0098001002a) (w 0x3c00a83f10842 0x152c089400d8002 0x1d3419481390bce 0x1c8c2e2805b07d2)) (q (w 0x5ec0a5401580d2 0x42c05780a08033 0x8b40bc8197034a 0x4bc00280bb0196) (w 0x2c1138221020a 0x6bc3c440058022 0x1c40b086ab0e86 0x21c09181790716)))) (q (q (q (w 0x50c0028007020e 0x1e007800d0002 0x1e8a00dc9270071 0x1c00d879700fa) (w 0x3c006852f0aee 0x40a18004800f 0x21c0744005801a 0x1c0088005020e)) (q (w 0x72002c00f0002 0x1400d87b90032 0x3c0068001000e 0x26c004800a800b) (w 0x3c02080010022 0x1e00880050136 0x1e22004c5cf002d 0x1e24096879901ba))) (q (q (w 0x5e403881610d56 0x40048107010e 0x160078005000e 0x41400585cf03c5) (w 0x1540a040078002 0x130c0f685cf1016 0x5e41138071011e 0x4008800712c2)) (q (w 0x264818000800f 0x2542e784d311fd 0x3c00280010012 0x244b080028013) (w 0x3c0008011000e 0x14007803f000a 0x60400a40038002 0x741bd88070f46)))))) (q (w 0x34008801b0b8a 0x4001832b0262 0x9c3cc4005801e 0xcac0988115000a) (w 0x81a002c0010006 0xc002800f0026 0x1cc00840038002 0x25c0008003030a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h31 h32 h43 h55 h59 h60 h61 h80 h95 h96 h107 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1046 u17 17),Z2039,Z3319⟩,⟨Z320,(R Z1229 u96 96),Z2307,Z3595⟩,⟨Z544,(R (R Z1473 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨(R u80 Z808 80),(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1083 18),Z2060,Z3385⟩,⟨Z347,Z1268,Z2341,Z3641⟩,⟨Z630,Z1510,(R Z2670 u50 50),Z3868⟩,⟨(R u82 Z907 82),Z1893,(R u123 Z2942 123),(R (R Z4121 u43 43) u107 107)⟩⟩,⟨⟨(R Z190 u66 66),Z1132,(R u34 Z2126 34),Z3489⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),Z2375,Z3756⟩,⟨Z658,(R Z1552 u96 96),Z2736,Z3906⟩,⟨Z950,(R u98 Z1937 98),Z3001,Z4158⟩⟩,⟨⟨(R u65 Z238 65),Z1182,(R u60 Z2239 60),Z3543⟩,⟨Z471,(R u123 Z1383 123),(R u80 Z2474 80),Z3799⟩,⟨Z722,Z1778,(R Z2779 u50 50),Z3957⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),(R (R Z3198 u61 61) u64 64),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1053,Z2043,Z3324⟩,⟨Z332,Z1239,(R (R Z2323 u111 111) u125 125),Z3614⟩,⟨(R Z562 u107 107),Z1490,(R u123 Z2629 123),Z3839⟩,⟨(R u80 Z816 80),Z1850,Z2901,(R (R Z4103 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z128 65),Z1100,Z2074,Z3424⟩,⟨(R Z377 u16 16),Z1280,Z2345,Z3684⟩,⟨Z634,(R u32 Z1516 32),Z2692,Z3876⟩,⟨Z922,(R Z1901 u97 97),(R u123 Z2953 123),Z4128⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3496⟩,⟨(R u65 Z437 65),(R u82 Z1332 82),(R u63 Z2385 63),Z3763⟩,⟨Z664,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2752 u119 119) u125 125),Z3912⟩,⟨Z961,(R u98 Z1948 98),(R (R Z3017 u114 114) u124 124),Z961⟩⟩,⟨⟨Z262,(R u32 Z1191 32),(R u60 Z2243 60),Z3561⟩,⟨Z495,Z1428,Z2488,Z3806⟩,⟨Z742,(R Z1795 u97 97),Z2787,(R (R Z3970 u43 43) u107 107)⟩,⟨(R u82 Z1011 82),Z2011,Z3220,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1064,Z2047,Z3331⟩,⟨Z336,Z1248,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R u80 Z597 80),(R (R Z1497 u95 95) u125 125),(R u123 Z2640 123),Z3854⟩,⟨(R u80 Z825 80),Z1866,(R (R Z2910 u119 119) u128 128),Z4110⟩⟩,⟨⟨Z146,(R u82 Z1109 82),Z2096,Z3452⟩,⟨(R u80 Z396 80),Z1288,Z2359,Z3703⟩,⟨Z647,Z1534,Z2706,Z3882⟩,⟨Z935,(R u34 Z1911 34),(R u60 Z2966 60),Z4135⟩⟩,⟨⟨(R u1 Z212 1),Z1161,(R u98 Z2157 98),Z3517⟩,⟨(R u65 Z446 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 Z2398 63),Z3774⟩,⟨Z670,(R u98 Z1735 98),Z2757,(R (R Z3929 u43 43) u107 107)⟩,⟨(R Z967 u81 81),(R Z1979 u55 55),(R (R u123 (R Z3068 u107 107) 123) u124 124),(R Z967 u81 81)⟩⟩,⟨⟨Z300,(R u32 Z1200 32),(R (R Z2273 u107 107) u124 124),Z3575⟩,⟨Z520,(R (R Z1446 u96 96) u124 124),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3816⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1800 34),(R Z2802 u114 114),Z3976⟩,⟨Z1026,Z2020,(R (R Z3225 u125 125) u128 128),Z1026⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1072 u81 81),Z2054,Z3339⟩,⟨Z343,(R Z1259 u17 17),Z2332,Z3633⟩,⟨Z622,(R u32 Z1502 32),(R u60 Z2655 60),Z3861⟩,⟨(R u18 Z890 18),Z1880,(R (R Z2934 u59 59) u61 61),(R (R Z4115 u43 43) u107 107)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1120 82),(R (R Z2114 u97 97) u107 107),Z3463⟩,⟨(R u1 Z408 1),(R Z1311 u28 28),Z2367,Z3735⟩,⟨Z652,Z1546,(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨(R Z940 u17 17),(R u34 Z1922 34),(R u60 Z2978 60),Z4140⟩⟩,⟨⟨(R u65 Z231 65),(R Z1178 u119 119),Z2166,Z3536⟩,⟨(R u65 Z452 65),(R u123 Z1376 123),(R (R Z2458 u16 16) u64 64),Z3789⟩,⟨(R Z695 u16 16),Z1746,Z2768,Z3951⟩,⟨(R u18 Z983 18),Z1985,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),(R u18 Z983 18)⟩⟩,⟨⟨Z314,Z1214,(R Z2297 u61 61),Z3589⟩,⟨(R Z536 u43 43),Z1464,Z2594,Z3827⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1813 34),Z2872,(R (R Z4023 u43 43) u107 107)⟩,⟨Z1038,Z2028,(R Z3229 u128 128),Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1048 u17 17),Z2040,Z3320⟩,⟨Z323,(R Z1234 u96 96),Z2309,Z3596⟩,⟨Z546,Z1478,(R (R Z2620 u55 55) u59 59),Z3833⟩,⟨(R u80 Z810 80),(R u98 Z1836 98),(R (R Z2884 u55 55) u64 64),(R (R Z4039 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1087 18),Z2063,Z3395⟩,⟨Z348,Z1271,Z2342,Z3644⟩,⟨Z631,(R u32 Z1512 32),Z2679,Z3873⟩,⟨(R u82 Z910 82),Z1894,Z2946,(R (R Z4123 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z195 1),Z1135,(R u34 Z2131 34),Z3491⟩,⟨(R u1 Z423 1),(R u82 Z1325 82),Z2377,Z3758⟩,⟨Z659,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R (R Z2747 u119 119) u125 125),(R (R Z3907 u43 43) u107 107)⟩,⟨Z951,(R u98 Z1938 98),Z3010,Z4161⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1184 32),(R u60 Z2240 60),Z3553⟩,⟨Z472,(R u123 Z1387 123),(R u80 Z2476 80),Z3801⟩,⟨Z724,Z1779,Z2781,Z3958⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R (R Z3199 u61 61) u64 64),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1057,Z2044,Z3325⟩,⟨Z333,Z1242,(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨Z565,(R Z1494 u95 95),Z2630,Z3841⟩,⟨(R u80 Z818 80),Z1852,(R (R Z2906 u119 119) u128 128),Z4105⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1103 82),Z2083,Z3428⟩,⟨(R Z378 u16 16),(R Z1283 u81 81),Z2356,Z3686⟩,⟨Z638,Z1525,(R (R Z2697 u114 114) u124 124),Z3879⟩,⟨Z924,(R Z1903 u97 97),(R u123 Z2954 123),Z4129⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3498⟩,⟨(R u65 Z440 65),Z1337,(R u63 Z2390 63),Z3764⟩,⟨Z665,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2753,Z3914⟩,⟨Z962,(R u98 Z1950 98),(R u127 (R u123 Z3055 123) 127),Z962⟩⟩,⟨⟨(R Z270 u2 2),Z1192,(R Z2245 u43 43),Z3564⟩,⟨(R Z507 u66 66),(R (R Z1442 u96 96) u124 124),Z2499,Z3809⟩,⟨(R (R Z745 u16 16) u31 31),(R (R Z1796 u97 97) u107 107),Z2788,Z3971⟩,⟨Z1021,Z2013,Z3221,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1065,Z2051,Z3333⟩,⟨Z340,Z1251,Z2329,Z3619⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),(R Z2643 u119 119),Z3858⟩,⟨(R (R u80 Z826 80) u96 96),Z1867,Z2912,Z4111⟩⟩,⟨⟨Z147,(R u82 Z1113 82),Z2097,Z3458⟩,⟨(R u80 Z399 80),(R u18 Z1293 18),Z2361,Z3704⟩,⟨Z648,Z1535,Z2707,Z3883⟩,⟨Z936,(R u34 Z1916 34),(R u60 Z2968 60),Z4136⟩⟩,⟨⟨(R u1 Z213 1),Z1167,(R u98 Z2158 98),Z3521⟩,⟨(R u65 Z447 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 Z2402 63),Z3784⟩,⟨Z671,(R u98 Z1736 98),Z2761,Z3930⟩,⟨(R Z969 u81 81),(R Z1982 u55 55),(R u60 Z3085 60),(R Z969 u81 81)⟩⟩,⟨⟨Z308,(R u32 Z1202 32),Z2277,Z3577⟩,⟨Z524,Z1447,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3817⟩,⟨(R u80 Z751 80),(R u34 Z1801 34),(R Z2804 u114 114),Z3977⟩,⟨Z1027,Z2021,(R (R Z3226 u125 125) u128 128),Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1074 u81 81),Z2055,Z3341⟩,⟨Z344,(R Z1260 u17 17),Z2333,Z3635⟩,⟨Z624,(R u32 Z1503 32),(R u60 Z2656 60),Z3862⟩,⟨(R u18 Z894 18),Z1881,(R (R Z2935 u59 59) u61 61),(R (R Z4118 u43 43) u107 107)⟩⟩,⟨⟨Z172,(R u82 Z1121 82),Z2117,Z3465⟩,⟨(R u1 Z414 1),(R u82 Z1316 82),Z2369,Z3738⟩,⟨Z654,(R Z1547 u96 96),(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R Z941 u17 17),(R u34 Z1924 34),(R Z2990 u50 50),Z4153⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1179 u95 95) u119 119),Z2223,Z3538⟩,⟨Z455,(R u123 Z1377 123),(R (R Z2459 u16 16) u64 64),Z3792⟩,⟨(R u80 Z700 80),Z1765,Z2773,Z3952⟩,⟨(R Z995 u28 28),Z1988,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),(R Z995 u28 28)⟩⟩,⟨⟨Z315,Z1215,(R Z2299 u61 61),Z3591⟩,⟨Z539,(R (R Z1469 u31 31) u61 61),Z2598,Z3828⟩,⟨(R u80 Z804 80),(R u34 Z1814 34),Z2878,Z4024⟩,⟨Z1039,Z2030,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1051,Z2041,Z3321⟩,⟨Z329,Z1235,Z2311,Z3602⟩,⟨Z550,Z1479,Z2624,Z3835⟩,⟨(R u80 Z812 80),(R u98 Z1837 98),Z2897,Z4040⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1089 18),Z2064,Z3417⟩,⟨Z349,Z1273,Z2343,Z3651⟩,⟨Z632,(R u32 Z1513 32),Z2680,Z3874⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1898,Z2948,Z4124⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1151 u31 31) u55 55),(R u34 Z2132 34),Z3493⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),Z2380,Z3760⟩,⟨Z660,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2748 u119 119) u125 125),Z3908⟩,⟨Z953,(R u98 Z1942 98),(R (R Z3013 u114 114) u124 124),Z4162⟩⟩,⟨⟨Z249,(R u32 Z1187 32),Z2241,Z3559⟩,⟨(R Z483 u2 2),(R Z1388 u95 95),(R u80 Z2479 80),Z3803⟩,⟨Z737,Z1791,Z2782,Z3960⟩,⟨(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),(R (R Z3200 u61 61) u64 64),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨Z88,Z1058,Z2045,Z3327⟩,⟨Z334,Z1245,(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R (R Z588 u16 16) u28 28),(R (R Z1495 u95 95) u125 125),(R u123 Z2634 123),Z3848⟩,⟨(R u80 Z821 80),Z1854,(R (R Z2907 u119 119) u128 128),Z4108⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1107 82),(R (R Z2086 u33 33) u43 43),Z3434⟩,⟨(R u80 Z387 80),(R Z1285 u81 81),Z2357,Z3690⟩,⟨Z643,Z1532,(R (R Z2699 u114 114) u124 124),Z3880⟩,⟨Z926,(R u34 Z1906 34),(R Z2963 u125 125),Z4130⟩⟩,⟨⟨(R u1 Z207 1),Z1156,(R u98 Z2151 98),Z3505⟩,⟨(R u65 Z441 65),Z1341,(R u63 Z2392 63),Z3765⟩,⟨Z666,(R u34 Z1723 34),Z2755,Z3917⟩,⟨(R Z964 u81 81),Z1958,(R u127 (R u123 Z3057 123) 127),(R Z964 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1197 32),Z2262,Z3572⟩,⟨Z512,(R (R Z1443 u96 96) u124 124),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3810⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z1798 u97 97) u107 107),Z2793,Z3972⟩,⟨Z1023,Z2016,Z3223,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1069,Z2052,Z3335⟩,⟨Z341,Z1254,Z2330,Z3620⟩,⟨Z618,Z1500,Z2647,Z3859⟩,⟨(R (R u80 Z827 80) u96 96),Z1868,Z2921,Z4113⟩⟩,⟨⟨Z158,(R u82 Z1115 82),Z2109,Z3460⟩,⟨Z402,(R u18 Z1296 18),Z2363,Z3726⟩,⟨Z650,Z1536,Z2719,Z3884⟩,⟨Z937,(R u34 Z1917 34),(R u60 Z2969 60),Z4137⟩⟩,⟨⟨(R u65 Z226 65),(R Z1176 u95 95),(R u98 Z2160 98),Z3524⟩,⟨(R u65 Z449 65),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2435,Z3786⟩,⟨(R Z692 u16 16),(R u98 Z1739 98),Z2762,Z3949⟩,⟨Z970,(R Z1983 u55 55),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z970⟩⟩,⟨⟨Z309,Z1211,Z2283,Z3578⟩,⟨Z529,Z1452,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3823⟩,⟨(R u80 Z752 80),(R u34 Z1802 34),(R Z2805 u114 114),Z3978⟩,⟨Z1032,Z2025,(R (R Z3227 u125 125) u128 128),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1075 u81 81),Z2056,Z3359⟩,⟨Z345,Z1262,Z2338,Z3637⟩,⟨Z626,(R u32 Z1504 32),(R u60 Z2664 60),Z3864⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1886,(R (R Z2938 u59 59) u61 61),(R (R Z4119 u43 43) u107 107)⟩⟩,⟨⟨Z187,Z1129,(R u34 Z2119 34),Z3467⟩,⟨(R u1 Z417 1),(R u82 Z1319 82),Z2371,Z3739⟩,⟨Z656,(R Z1549 u96 96),(R (R Z2726 u55 55) u61 61),Z3897⟩,⟨Z948,(R u98 Z1932 98),Z2997,Z4154⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1180 u95 95) u119 119),(R u60 Z2235 60),Z3540⟩,⟨Z459,Z1381,(R (R Z2460 u16 16) u64 64),Z3793⟩,⟨(R u80 Z710 80),(R (R Z1768 u33 33) u43 43),(R Z2776 u50 50),Z3955⟩,⟨(R u82 Z997 82),Z1991,Z3177,(R u82 Z997 82)⟩⟩,⟨⟨Z317,Z1218,(R Z2300 u61 61),Z3593⟩,⟨Z541,(R (R Z1470 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨(R u80 Z805 80),(R u98 Z1826 98),(R (R Z2880 u55 55) u64 64),Z4025⟩,⟨Z1043,Z2031,Z3317,Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1052,Z2042,Z3323⟩,⟨Z331,Z1236,Z2320,Z3613⟩,⟨Z555,Z1481,(R u123 Z2628 123),Z3837⟩,⟨(R u80 Z814 80),(R u98 Z1839 98),Z2898,(R (R Z4054 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1094 18),Z2070,Z3422⟩,⟨Z356,Z1274,Z2344,Z3680⟩,⟨Z633,(R u32 Z1515 32),Z2683,Z3875⟩,⟨Z917,(R Z1900 u97 97),(R u123 Z2952 123),Z4127⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),Z3495⟩,⟨(R u1 Z426 1),(R u82 Z1331 82),Z2381,Z3762⟩,⟨Z663,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z3909⟩,⟨Z960,(R u98 Z1943 98),(R (R Z3015 u114 114) u124 124),Z4164⟩⟩,⟨⟨Z261,(R u32 Z1190 32),(R u60 Z2242 60),Z3560⟩,⟨Z488,Z1423,(R (R Z2482 u111 111) u128 128),Z3805⟩,⟨Z739,(R (R Z1794 u97 97) u107 107),Z2783,Z3969⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),(R (R Z3201 u61 61) u64 64),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1063,Z2046,Z3328⟩,⟨Z335,Z1247,(R Z2327 u125 125),Z3617⟩,⟨(R (R Z590 u16 16) u28 28),(R (R Z1496 u95 95) u125 125),(R u123 Z2635 123),Z3849⟩,⟨(R (R u80 Z824 80) u96 96),Z1860,(R (R Z2909 u119 119) u128 128),Z4109⟩⟩,⟨⟨Z139,(R u82 Z1108 82),(R (R Z2088 u33 33) u43 43),Z3445⟩,⟨(R u80 Z388 80),(R Z1287 u81 81),Z2358,Z3697⟩,⟨Z645,Z1533,Z2700,Z3881⟩,⟨Z934,(R u34 Z1910 34),Z2965,Z4132⟩⟩,⟨⟨(R u1 Z211 1),Z1158,(R u98 Z2154 98),Z3510⟩,⟨(R u65 Z443 65),(R (R Z1362 u28 28) u31 31),(R u63 Z2396 63),Z3773⟩,⟨Z669,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2756,Z3928⟩,⟨(R Z966 u81 81),Z1963,(R u127 (R u123 Z3062 123) 127),(R Z966 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1199 32),Z2267,Z3574⟩,⟨Z518,(R (R Z1445 u96 96) u124 124),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3813⟩,⟨(R (R Z748 u16 16) u31 31),Z1799,Z2794,Z3975⟩,⟨Z1025,Z2019,(R (R Z3224 u125 125) u128 128),Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1070 u81 81),Z2053,Z3337⟩,⟨Z342,(R Z1256 u17 17),Z2331,Z3632⟩,⟨Z621,(R u32 Z1501 32),(R u60 Z2652 60),Z3860⟩,⟨(R (R u80 Z829 80) u96 96),Z1872,(R (R Z2933 u59 59) u61 61),(R (R Z4114 u43 43) u107 107)⟩⟩,⟨⟨Z159,(R u82 Z1119 82),(R (R Z2112 u97 97) u107 107),Z3462⟩,⟨Z406,(R u18 Z1306 18),Z2365,Z3733⟩,⟨Z651,Z1545,(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨(R Z938 u17 17),(R u34 Z1918 34),(R u60 Z2977 60),Z4138⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),Z3528⟩,⟨(R u65 Z450 65),(R u123 Z1371 123),Z2436,Z3787⟩,⟨(R Z694 u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2767,(R (R Z3950 u43 43) u107 107)⟩,⟨(R u18 Z971 18),(R Z1984 u55 55),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),(R u18 Z971 18)⟩⟩,⟨⟨Z310,Z1212,Z2289,Z3579⟩,⟨(R Z534 u43 43),Z1453,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3826⟩,⟨(R u80 Z755 80),(R u34 Z1810 34),Z2859,Z3980⟩,⟨Z1037,Z2027,(R Z3228 u125 125),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1082 18),Z2057,Z3372⟩,⟨Z346,Z1267,Z2339,Z3639⟩,⟨Z628,Z1507,(R u60 Z2665 60),Z3866⟩,⟨(R u82 Z906 82),Z1892,(R u123 Z2941 123),(R (R Z4120 u43 43) u107 107)⟩⟩,⟨⟨(R Z188 u66 66),Z1130,(R u34 Z2122 34),Z3488⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),Z2374,Z3741⟩,⟨Z657,(R Z1550 u96 96),Z2732,Z3900⟩,⟨Z949,(R u98 Z1936 98),Z2998,Z4157⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1181 u95 95) u119 119),Z2236,Z3542⟩,⟨Z460,(R u123 Z1382 123),(R (R Z2461 u16 16) u64 64),Z3794⟩,⟨(R u80 Z713 80),(R (R Z1770 u33 33) u43 43),(R Z2778 u50 50),Z3956⟩,⟨(R u82 Z998 82),Z1997,Z3195,(R u82 Z998 82)⟩⟩,⟨⟨Z318,Z1227,(R Z2302 u61 61),Z3594⟩,⟨Z543,(R (R Z1471 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R u80 Z807 80),(R u98 Z1827 98),(R (R Z2881 u55 55) u64 64),Z4030⟩,⟨(R Z1044 u17 17),Z2034,Z3318,(R Z1044 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
