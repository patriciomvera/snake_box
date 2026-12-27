import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2209193 : Store4 := (node (node (node (node (node (lf 155655) (lf 62128917192721) (lf 3547567) (lf 155655)) (node (lf 237595) (lf 1558297154224209946) (lf 119856431841296) (lf 237595)) (node (lf 3288686631) (lf 136905372803303) (lf 3288686631) (lf 3288686631)) (node (lf 56630151012359) (lf 1135041812513849524) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 109962438189190) (lf 1089990970819895442) (lf 3490135) (lf 109962438189190)) (node (lf 10551960966120767406094) (lf 15101239453) (lf 138548935098396) (lf 10551960966120767406094)) (node (lf 7717953587) (lf 129758144512170) (lf 7717953587) (lf 7717953587)) (node (lf 13490512009) (lf 1711438235534458940) (lf 13490512009) (lf 13490512009))) (node (node (lf 122887) (lf 12617996332616565440534) (lf 3359083) (lf 122887)) (node (lf 434217) (lf 778331) (lf 131955220676686) (lf 434217)) (node (lf 16711622825) (lf 1135037413930401964) (lf 16711622825) (lf 16711622825)) (node (lf 129207314800843) (lf 3482023) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 12013723795) (lf 66526963769429) (lf 3187075) (lf 12013723795)) (node (lf 15637815465) (lf 15705358563) (lf 133056342933606) (lf 15637815465)) (node (lf 16980091037) (lf 134706483716307) (lf 16980091037) (lf 16980091037)) (node (lf 44535523106831) (lf 3178789) (lf 44535523106831) (lf 44535523106831)))) (node (node (node (lf 1204363) (lf 50033618214931) (lf 3293509) (lf 1204363)) (node (lf 1946378251) (lf 14698504347) (lf 133050571571216) (lf 1946378251)) (node (lf 1450033) (lf 136904835915945) (lf 1450033) (lf 1450033)) (node (lf 127008023060679) (lf 13872528070710125068344) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 13624270987) (lf 14564368595) (lf 3490139) (lf 13624270987)) (node (lf 1288081172219478030) (lf 16980287645) (lf 1835104) (lf 1288081172219478030)) (node (lf 12081062034) (lf 68727060930667) (lf 12081062034) (lf 12081062034)) (node (lf 1044953874296258696) (lf 139104597409980) (lf 1044953874296258696) (lf 1044953874296258696))) (node (node (lf 113809185431687) (lf 118761685926038) (lf 3244397) (lf 113809185431687)) (node (lf 1482921) (lf 1843297) (lf 133055269191766) (lf 1482921)) (node (lf 172627352502298) (lf 13577380161132188991568) (lf 172627352502298) (lf 172627352502298)) (node (lf 981897982156300426) (lf 3326221) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 14161436819) (lf 8120967257) (lf 3416479) (lf 14161436819)) (node (lf 368683) (lf 57731273252903) (lf 136355146301546) (lf 368683)) (node (lf 1450145) (lf 133605831098546) (lf 1450145) (lf 1450145)) (node (lf 12322848423038629232654) (lf 3457327) (lf 12322848423038629232654) (lf 12322848423038629232654)))) (node (node (node (lf 9597689991) (lf 120410953392339) (lf 3359055) (lf 9597689991)) (node (lf 221195) (lf 16980386011) (lf 113260167282716) (lf 221195)) (node (lf 11879686289) (lf 1080992019110232232) (lf 11879686289) (lf 11879686289)) (node (lf 963883583378350214) (lf 136905574121688) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 9887797121271134789642) (lf 16443449557) (lf 3408225) (lf 9887797121271134789642)) (node (lf 6509830173) (lf 1135030266031145116) (lf 1982578) (lf 6509830173)) (node (lf 7852171315) (lf 132507057873101) (lf 7852171315) (lf 7852171315)) (node (lf 50033081278475) (lf 8658067553) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 720655664502898824) (lf 1777753) (lf 3457393) (lf 720655664502898824)) (node (lf 6912532487) (lf 12987084341976450596896) (lf 131956025983066) (lf 6912532487)) (node (lf 4094074909) (lf 132507057856689) (lf 4094074909) (lf 4094074909)) (node (lf 7315497035) (lf 3391773) (lf 7315497035) (lf 7315497035))) (node (node (lf 5704491029) (lf 136904298930391) (lf 3408255) (lf 5704491029)) (node (lf 4094009387) (lf 128108608643271) (lf 138554706460786) (lf 4094009387)) (node (lf 1679561) (lf 139104933028083) (lf 1679561) (lf 1679561)) (node (lf 13893157006) (lf 3309875) (lf 13893157006) (lf 13893157006)))) (node (node (node (lf 13355835527) (lf 133605092909203) (lf 3162451) (lf 13355835527)) (node (lf 10478020867438799962132) (lf 16980336845) (lf 128653330300956) (lf 10478020867438799962132)) (node (lf 16174686377) (lf 1630362445917470762) (lf 16174686377) (lf 16174686377)) (node (lf 7047028807) (lf 136904768684216) (lf 7047028807) (lf 7047028807))) (node (node (lf 139279) (lf 48934106488855) (lf 3539297) (lf 139279)) (node (lf 6509830173) (lf 6510338127) (lf 119860592590926) (lf 6509830173)) (node (lf 16443187381) (lf 139104396091597) (lf 16443187381) (lf 16443187381)) (node (lf 120410416455883) (lf 3162371) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 5570224147) (lf 66526963769431) (lf 3309941) (lf 5570224147)) (node (lf 3288670247) (lf 1859683) (lf 131956428636256) (lf 3288670247)) (node (lf 11658900734476825231388) (lf 16175136944) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1941709) (lf 3440927) (lf 1941709) (lf 1941709))) (node (node (lf 5838659603) (lf 1117012018962530504) (lf 3539327) (lf 5838659603)) (node (lf 7315267629) (lf 127008761233574) (lf 7315267629) (lf 7315267629)) (node (lf 1630279) (lf 139104664576181) (lf 1630279) (lf 1630279)) (node (lf 62128917192783) (lf 3522875) (lf 62128917192783) (lf 62128917192783))))) (node (node (node (node (lf 141838208024582) (lf 1728595) (lf 3178821) (lf 141838208024582)) (node (lf 6107144219) (lf 12765570287405265141786) (lf 123154966773776) (lf 6107144219)) (node (lf 166029477363726) (lf 132506789404873) (lf 166029477363726) (lf 166029477363726)) (node (lf 118211393167559) (lf 1135043461982617780) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 5033287691) (lf 1744981) (lf 3359067) (lf 5033287691)) (node (lf 1288081172622163990) (lf 16980385997) (lf 1687630) (lf 1288081172622163990)) (node (lf 7717937171) (lf 129758144315562) (lf 7717937171) (lf 7717937171)) (node (lf 15638143177) (lf 1711436585663037500) (lf 15638143177) (lf 15638143177))) (node (node (lf 5301723143) (lf 119311441748167) (lf 3391851) (lf 5301723143)) (node (lf 434221) (lf 6376054863) (lf 133054732320846) (lf 434221)) (node (lf 136351858458792) (lf 1135039063399170220) (lf 136351858458792) (lf 136351858458792)) (node (lf 120410416439435) (lf 3514795) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 14161207443) (lf 6510288981) (lf 3219847) (lf 14161207443)) (node (lf 15637881001) (lf 16242229475) (lf 136354877866086) (lf 15637881001)) (node (lf 1548465) (lf 134156727894226) (lf 1548465) (lf 1548465)) (node (lf 12322848423588720623686) (lf 3195173) (lf 12322848423588720623686) (lf 12322848423588720623686)))) (node (node (node (lf 9799024774) (lf 63228026183699) (lf 3342661) (lf 9799024774)) (node (lf 6107144219) (lf 120410617757850) (lf 136349106503696) (lf 6107144219)) (node (lf 3288702993) (lf 136905372803273) (lf 3288702993) (lf 3288702993)) (node (lf 127008023109831) (lf 13872528070709319761976) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 11476885643) (lf 1745107) (lf 3539291) (lf 11476885643)) (node (lf 1318945) (lf 16980222109) (lf 1884262) (lf 1318945)) (node (lf 1482805) (lf 13429734148749316948012) (lf 1482805) (lf 1482805)) (node (lf 1663051) (lf 25636634718) (lf 1663051) (lf 1663051))) (node (node (lf 79174434898054) (lf 972895731106496662) (lf 3309933) (lf 79174434898054)) (node (lf 1482925) (lf 12987084341976450662480) (lf 123159932829786) (lf 1482925)) (node (lf 172627352436762) (lf 13577380161132188991536) (lf 172627352436762) (lf 172627352436762)) (node (lf 1053962173263995018) (lf 3457297) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 1220629) (lf 123709622509781) (lf 3539325) (lf 1220629)) (node (lf 352267) (lf 1612345848116297798) (lf 138554169589866) (lf 352267)) (node (lf 12416589985) (lf 2007157) (lf 12416589985) (lf 12416589985)) (node (lf 13893189830) (lf 3522863) (lf 13893189830) (lf 13893189830)))) (node (node (node (lf 11208302727) (lf 133605092925651) (lf 3440975) (lf 11208302727)) (node (lf 745499) (lf 15101288605) (lf 119857237147676) (lf 745499)) (node (lf 16174686381) (lf 1117020816129196200) (lf 16174686381) (lf 16174686381)) (node (lf 1035941177416278150) (lf 136905574121656) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 95118293082253) (lf 2007253) (lf 3473761) (lf 95118293082253)) (node (lf 270353) (lf 1135030266031079580) (lf 2031736) (lf 270353)) (node (lf 7852236853) (lf 132507057873069) (lf 7852236853) (lf 7852236853)) (node (lf 12175256455500821782538) (lf 8658034801) (lf 12175256455500821782538) (lf 12175256455500821782538))) (node (node (lf 792721505079378060) (lf 53332287348821) (lf 3482023) (lf 792721505079378060)) (node (lf 1324114368224616454) (lf 106390194929471083827036192) (lf 136354072559706) (lf 1324114368224616454)) (node (lf 8389107765) (lf 16175169768) (lf 8389107765) (lf 8389107765)) (node (lf 1679563) (lf 3522845) (lf 1679563) (lf 1679563))) (node (node (lf 1237015) (lf 136903762043081) (lf 3441023) (lf 1237015)) (node (lf 3020251149) (lf 127558852821190) (lf 138555109113976) (lf 3020251149)) (node (lf 1745097) (lf 136905641320661) (lf 1745097) (lf 1745097)) (node (lf 53331750412365) (lf 3359035) (lf 53331750412365) (lf 53331750412365)))) (node (node (node (lf 11208417415) (lf 133605361344659) (lf 3277139) (lf 11208417415)) (node (lf 10478020867438799962124) (lf 14698520733) (lf 131951865233436) (lf 10478020867438799962124)) (node (lf 132503030800529) (lf 1630362445917274154) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973352521) (lf 2072701) (lf 5973352521) (lf 5973352521))) (node (node (lf 5301739535) (lf 12617996333166656897094) (lf 3162467) (lf 5301739535)) (node (lf 10805813393) (lf 794719) (lf 123159127523406) (lf 10805813393)) (node (lf 9002857885867424759956) (lf 139104396091565) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 129206509478091) (lf 3187075) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 5570453523) (lf 6510288983) (lf 3252619) (lf 5570453523)) (node (lf 11879653543) (lf 63229100089443) (lf 136354475212896) (lf 11879653543)) (node (lf 12685058205) (lf 132506990739632) (lf 12685058205) (lf 12685058205)) (node (lf 1679501) (lf 3473695) (lf 1679501) (lf 1679501))) (node (node (lf 5838659591) (lf 1117015867454554312) (lf 85771570872336) (lf 5838659591)) (node (lf 7315365933) (lf 1908841) (lf 7315365933) (lf 7315365933)) (node (lf 56630151028807) (lf 139104933028053) (lf 56630151028807) (lf 56630151028807)) (node (lf 53331750412305) (lf 3309885) (lf 53331750412305) (lf 53331750412305))))) (node (node (node (node (lf 1138823) (lf 50033618231379) (lf 3227973) (lf 1138823)) (node (lf 1946378259) (lf 14698569931) (lf 128652524994576) (lf 1946378259)) (node (lf 166029477330958) (lf 132506789404841) (lf 166029477330958) (lf 166029477330958)) (node (lf 127007486189767) (lf 2039929) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 10403045515) (lf 5973385299) (lf 3391835) (lf 10403045515)) (node (lf 1288081172622163982) (lf 15101173917) (lf 1753174) (lf 1288081172622163982)) (node (lf 1378164161628233746) (lf 129207784521898) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 14564270217) (lf 16980549869) (lf 14564270217) (lf 14564270217))) (node (node (lf 647183) (lf 119311441748119) (lf 3457387) (lf 647183)) (node (lf 160532187676712) (lf 778327) (lf 136353267253326) (lf 160532187676712)) (node (lf 4093992987) (lf 1974385) (lf 4093992987) (lf 4093992987)) (node (lf 129206509461643) (lf 3547567) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 12013756563) (lf 66526963769417) (lf 3375485) (lf 12013756563)) (node (lf 15637749897) (lf 16242262243) (lf 138553901154406) (lf 15637749897)) (node (lf 1515697) (lf 134156727894194) (lf 1515697) (lf 1515697)) (node (lf 12322848423588720623630) (lf 3227941) (lf 12322848423588720623630) (lf 12322848423588720623630)))) (node (node (node (lf 1543626759) (lf 12470512451469814947858) (lf 3162443) (lf 1543626759)) (node (lf 221203) (lf 15101288661) (lf 138548129792016) (lf 221203)) (node (lf 7583703057) (lf 136905372803241) (lf 7583703057) (lf 7583703057)) (node (lf 118211393151111) (lf 136905641238745) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 13624369291) (lf 16443416787) (lf 3318163) (lf 13624369291)) (node (lf 270365) (lf 1135030266031145164) (lf 1917034) (lf 270365)) (node (lf 4094074931) (lf 13429788191944845393964) (lf 4094074931) (lf 4094074931)) (node (lf 50033081294923) (lf 8658067577) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 1187857) (lf 118761685827734) (lf 3285391) (lf 1187857)) (node (lf 12081004712) (lf 12986944728738332016672) (lf 126458467762266) (lf 12081004712)) (node (lf 172626681348122) (lf 13577312604388730732592) (lf 172626681348122) (lf 172626681348122)) (node (lf 1679437) (lf 3424531) (lf 1679437) (lf 1679437))) (node (node (lf 1946329107) (lf 136903762043093) (lf 3359103) (lf 1946329107)) (node (lf 876587) (lf 1612345848116297766) (lf 136355548954736) (lf 876587)) (node (lf 103366442483872) (lf 68727597867123) (lf 103366442483872) (lf 103366442483872)) (node (lf 113813011087502) (lf 3178801) (lf 113813011087502) (lf 113813011087502)))) (node (node (node (lf 13355786375) (lf 133605361377491) (lf 3457359) (lf 13355786375)) (node (lf 120407060603019) (lf 16980336853) (lf 123155772080156) (lf 120407060603019)) (node (lf 132503030833297) (lf 1117024664621220008) (lf 132503030833297) (lf 132503030833297)) (node (lf 1035945575462789254) (lf 136905573990584) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 112710479126669) (lf 1761367) (lf 3490145) (lf 112710479126669)) (node (lf 794657) (lf 1135026967093543068) (lf 2064508) (lf 794657)) (node (lf 12416622771) (lf 139104127639757) (lf 12416622771) (lf 12416622771)) (node (lf 12175328513094859710474) (lf 8658034785) (lf 12175328513094859710474) (lf 12175328513094859710474))) (node (node (lf 792721505079361672) (lf 5973401685) (lf 3506545) (lf 792721505079361672)) (node (lf 11275657350) (lf 15101272225) (lf 138553095848026) (lf 11275657350)) (node (lf 8389107757) (lf 132506990739632) (lf 8389107757) (lf 8389107757)) (node (lf 15906480331) (lf 3359007) (lf 15906480331) (lf 15906480331))) (node (node (lf 188435) (lf 136904298930389) (lf 3473791) (lf 188435)) (node (lf 7315234859) (lf 127558852821158) (lf 7315234859) (lf 7315234859)) (node (lf 1745101) (lf 136905641320629) (lf 1745101) (lf 1745101)) (node (lf 44535523155985) (lf 3391803) (lf 44535523155985) (lf 44535523155985)))) (node (node (node (lf 13355901063) (lf 981902380739747986) (lf 3359063) (lf 13355901063)) (node (lf 12684861581) (lf 16980336797) (lf 133051376877596) (lf 12684861581)) (node (lf 16174686353) (lf 1630361895557480490) (lf 16174686353) (lf 16174686353)) (node (lf 14564270279) (lf 1711438235534524524) (lf 14564270279) (lf 14564270279))) (node (node (lf 5301739535) (lf 12617996333166656897046) (lf 3424615) (lf 5301739535)) (node (lf 15100813469) (lf 6376087639) (lf 126457662455886) (lf 15100813469)) (node (lf 1515577) (lf 132507057627309) (lf 1515577) (lf 1515577)) (node (lf 129207314784459) (lf 3293443) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 82814444134824463330082835) (lf 5973401673) (lf 3375481) (lf 82814444134824463330082835)) (node (lf 12416524455) (lf 194621209395299) (lf 138553498501216) (lf 12416524455)) (node (lf 16980091061) (lf 1990771) (lf 16980091061) (lf 16980091061)) (node (lf 44535523139655) (lf 3490079) (lf 44535523139655) (lf 44535523139655))) (node (node (lf 10134634630) (lf 1558297154224275530) (lf 1179664) (lf 10134634630)) (node (lf 15906218155) (lf 66528037642343) (lf 15906218155) (lf 15906218155)) (node (lf 56630687948871) (lf 139104933028021) (lf 56630687948871) (lf 56630687948871)) (node (lf 62127843434513) (lf 3326269) (lf 62127843434513) (lf 62127843434513))))) (node (node (node (node (lf 1204359) (lf 63228026216531) (lf 3260741) (lf 1204359)) (node (lf 50029725442067) (lf 14698569883) (lf 131951059927056) (lf 50029725442067)) (node (lf 166029074677774) (lf 136904835915977) (lf 166029074677774) (lf 166029074677774)) (node (lf 113812943986823) (lf 66528306077785) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 11476787339) (lf 7852466261) (lf 3473755) (lf 11476787339)) (node (lf 1288081172622131214) (lf 16980385949) (lf 1785946) (lf 1288081172622131214)) (node (lf 133602810945683) (lf 1941613) (lf 133602810945683) (lf 133602810945683)) (node (lf 15638012041) (lf 139104664527037) (lf 15638012041) (lf 15638012041))) (node (node (lf 113809185431691) (lf 118761685926086) (lf 3178861) (lf 113809185431691)) (node (lf 1417385) (lf 778319) (lf 138552290541646) (lf 1417385)) (node (lf 172627352502314) (lf 70926084153425) (lf 172627352502314) (lf 172627352502314)) (node (lf 129207314768011) (lf 3383707) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 14161240211) (lf 6510288969) (lf 3391869) (lf 14161240211)) (node (lf 1400875) (lf 1892455) (lf 131957099724906) (lf 1400875)) (node (lf 1515681) (lf 134156727763122) (lf 1515681) (lf 1515681)) (node (lf 12322848423588720590862) (lf 3211559) (lf 12322848423588720590862) (lf 12322848423588720590862)))) (node (node (node (lf 4764917767) (lf 12470512453668838203410) (lf 3342667) (lf 4764917767)) (node (lf 6107127827) (lf 15101288653) (lf 1277980) (lf 6107127827)) (node (lf 11216124826914660876304) (lf 132506789159081) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 127008023044231) (lf 136905641238713) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 13624500363) (lf 1777877) (lf 3375457) (lf 13624500363)) (node (lf 2214830097) (lf 1008926177527169180) (lf 1966192) (lf 2214830097)) (node (lf 3557187605) (lf 139104396091627) (lf 3557187605) (lf 3557187605)) (node (lf 58829979639883) (lf 8658067569) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 82209907429036952849072140) (lf 118211594469526) (lf 3375473) (lf 82209907429036952849072140)) (node (lf 6912548903) (lf 12987084341976450662432) (lf 128657491050586) (lf 6912548903)) (node (lf 1548349) (lf 13577380161131920359472) (lf 1548349) (lf 1548349)) (node (lf 5436448843) (lf 3375389) (lf 5436448843) (lf 5436448843))) (node (node (lf 3557007381) (lf 123709622509769) (lf 3383707) (lf 3557007381)) (node (lf 11544125578) (lf 1612345298024710182) (lf 138554572243056) (lf 11544125578)) (node (lf 178126521466952) (lf 13724918087124272185396) (lf 178126521466952) (lf 178126521466952)) (node (lf 13893189774) (lf 3162419) (lf 13893189774) (lf 13893189774)))) (node (node (node (lf 10134610055) (lf 120410953375891) (lf 3490127) (lf 10134610055)) (node (lf 1286173) (lf 14698586269) (lf 126454307012636) (lf 1286173)) (node (lf 11879653521) (lf 1925227) (lf 11879653521) (lf 11879653521)) (node (lf 1646665) (lf 1121530463204868280) (lf 1646665) (lf 1646665))) (node (node (lf 1171471) (lf 48934106587159) (lf 3514795) (lf 1171471)) (node (lf 6509830161) (lf 6510338139) (lf 117661569302606) (lf 6509830161)) (node (lf 16443154611) (lf 139104127639725) (lf 16443154611) (lf 16443154611)) (node (lf 12175328519691929477130) (lf 8657969249) (lf 12175328519691929477130) (lf 12175328519691929477130))) (node (node (lf 3422740499) (lf 53332287348809) (lf 3391859) (lf 3422740499)) (node (lf 1384489) (lf 15101264032) (lf 128657893703776) (lf 1384489)) (node (lf 8389107741) (lf 16175169712) (lf 8389107741) (lf 8389107741)) (node (lf 13758980237) (lf 3408159) (lf 13758980237) (lf 13758980237))) (node (node (lf 712727) (lf 136904298930377) (lf 3506559) (lf 712727)) (node (lf 4094042157) (lf 127558852591782) (lf 4094042157) (lf 4094042157)) (node (lf 14228750536) (lf 139104664576213) (lf 14228750536) (lf 14228750536)) (node (lf 53331750412361) (lf 3506491) (lf 53331750412361) (lf 53331750412361)))) (node (node (node (lf 13356032135) (lf 1089988771796639890) (lf 3424599) (lf 13356032135)) (node (lf 1812127759) (lf 16980386005) (lf 136349911810076) (lf 1812127759)) (node (lf 1466419) (lf 129758144512202) (lf 1466419) (lf 1466419)) (node (lf 15638012103) (lf 1711438235534524476) (lf 15638012103) (lf 15638012103))) (node (node (lf 122891) (lf 12617996333166656798742) (lf 3309929) (lf 122891)) (node (lf 15100813457) (lf 6376087631) (lf 128656685744206) (lf 15100813457)) (node (lf 16711622837) (lf 1080994218401956012) (lf 16711622837) (lf 16711622837)) (node (lf 129206375243915) (lf 3326211) (lf 129206375243915) (lf 129206375243915))) (node (node (lf 10403111059) (lf 8120901719) (lf 3449251) (lf 10403111059)) (node (lf 15637749927) (lf 133606435250403) (lf 131956831289446) (lf 15637749927)) (node (lf 16980091053) (lf 1666395641519816786) (lf 16980091053) (lf 16980091053)) (node (lf 44535523139599) (lf 3522847) (lf 44535523139599) (lf 44535523139599))) (node (node (lf 1269787) (lf 1558297154224275482) (lf 113259361976336) (lf 1269787)) (node (lf 15906250925) (lf 13282196226605859799080) (lf 15906250925) (lf 15906250925)) (node (lf 47834057990151) (lf 136905641074869) (lf 47834057990151) (lf 47834057990151)) (node (lf 62128917192777) (lf 3350935) (lf 62128917192777) (lf 62128917192777))))))
set_option maxRecDepth 65536 in
private def p2209193 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78a27ac215048d 0x40a27bc1f90572 0x11bc1ea44f98072 0x13b413484d887ab) (w 0x13f604980a289f7 0x10ba27fc2df05e5 0x11b41d5450187aa 0x11bc23643c7878e)) (q (w 0x140e1d5842f08db 0x11bc1f9450585a6 0x11b6236845c87e7 0x7c2283c0df0629) (w 0xf141ef4509802e 0x101422d84488a17 0xeaa202c16f065a 0xf1423c447788ee))) (q (q (w 0xf6a1efc3df0756 0x292286c3e908a6 0x3b4081450f8126 0xf8423083ee8a23) (w 0x2921f7c0c5024a 0x4d4094450d8a1a 0x145619783528a27 0x145e23384690861)) (q (w 0x105228cc4370869 0x10dc20b441588a6 0x146e28082d0882f 0xfda211c46f0845) (w 0x11a41fa451d8786 0x10a228fc3d707eb 0x108c232451d8a3a 0x148e0c581ea8a43)))) (q (q (q (w 0x5da239c4730755 0xfa214fc2a3053e 0x117c20f43e98782 0x8fc292c3d9083f) (w 0x1076237841c8a4f 0x5da1f5c3c507d5 0x96425945298532 0x10ba295c4a9094a)) (q (w 0x11a4233441d883a 0xf0e1e183dc8a5b 0x5ba050c5270141 0xdc41ca43dd8806) (w 0x14c61b883648a5f 0x10bc208c46f0821 0x14d623484248a67 0x7c229bc18b03e1))) (q (q (w 0xdc41c845398306 0x14f620a83da8a77 0xeb426d453f83ce 0xedc26d45418762) (w 0xed425945438766 0xa402545458952 0x29a2a3c1f103d6 0x117c20945278a4e)) (q (w 0x36c06f83588827 0x152e1ef80a68a93 0x150c26c83b509d9 0x15360d183588a87) (w 0x11021e0c3c108a1 0x3b40a5444188de 0x32c0a1446f82ae 0x11841dc4143818e))))) (q (q (q (q (w 0x31400183e10a9f 0x115e234845687c3 0xa2a8c0ed020d 0x3ba1dcc3bb0772) (w 0xf141fc43bb804e 0xfe61f98464878b 0x12a21c5c2fd0715 0xa5429445538576)) (q (w 0x15562298444852b 0x110a2abc0ed0635 0xf140a3444388d2 0x100c23084188ab3) (w 0x1036230840c8833 0xe822adc1c10515 0x9ac0bb455d8652 0x157e12782490306))) (q (q (w 0x158613781830499 0x157c2b1c22b02ed 0x854145455f8ac2 0x159e22f843c8acb) (w 0x5da2b4c02503dd 0x8bc0bb456b851e 0x15be0c181ea8adb 0xc4a2b8c19d0491)) (q (w 0x15ce1a9835701c2 0x9ae135826f02ed 0xe022bac27702ed 0x15de1c883990272) (w 0xe422bcc28d0ad5 0xc422bdc2fb06d6 0x15f61c8839501c6 0x5bc001854f0805)))) (q (q (q (w 0x5d413c82d68807 0x5d4159454f82e2 0x10dc22a41758562 0xace10a82488563) (w 0x7aa22ac23306c5 0x38c1ca457f8382 0x15c412740e38722 0x160601c847c8ae3)) (q (w 0xa2a2c1c501059d 0x1dc051458583a6 0x11a41eb4587858a 0xeac23683888b13) (w 0x140c167438986da 0x162e29a847088db 0x100a2c6c3ab04fa 0x52a2c7c1ad0362))) (q (q (w 0x161e04085870a3e 0xd522c8c1d90681 0x68401045938232 0x16242124015802a) (w 0x82410284028343 0x82623a83aa840b 0xbec1ac442588a6 0x15d613a857488eb)) (q (w 0x16260d780830501 0xd641a980ff0b21 0x10a421b84768b23 0x111422984268b2b) (w 0x165e04080a2888b 0x15402980110041 0x8601685688023 0x10d2016c335063d)))))) (q (q (q (q (q (w 0x7e41a442b18562 0x15a60fb82d2886b 0xeaa2ccc3df09f9 0x64c125459b88e2) (w 0x119c23484708497 0xe74238c3ab08cf 0x102e205816e8b3b 0x1f22cfc3df0145)) (q (w 0x109422845a180c2 0x16841b344258692 0x108621b842088a3 0x119e1d584670741) (w 0x5342d0c3c508f1 0x55c23345a38756 0x91c00e824888cf 0x7bc00c81ea803b))) (q (q (w 0x169628182ca8033 0x91a2d3c1570291 0x6522d4c01d0326 0x29200cc1eb0032) (w 0x9c42be45018a02 0x16b60ec81768b57 0xe622d7c2fd05d5 0xc2618482f501ba)) (q (w 0xbe22d2c1f90b49 0xe42283c2f30a0e 0x24c0a645b18602 0x16d601381ee8b67) (w 0x5ba2dbc0930501 0x4dc1c144098812 0x10122dcc36306d2 0x2d4236440581f2)))) (q (q (q (w 0x16f613885a88b77 0xec0f2853305a1 0x106620c816e8a67 0xeaa214c4370851) (w 0x72221bc1490b42 0x726190831f005e 0x9fa209c4130879 0xb5a21ec3ab0b16)) (q (w 0x62c123458b845e 0x16fe18083528b43 0x2922e0c03b0149 0x13f229fc03b0a7e) (w 0xadc14044fd8582 0x171615b846c8b87 0xa29fc2c70a7d 0xefc00143bd877a))) (q (q (w 0x1761e6805c8007 0x3121dfc3e30189 0x101c0b740c587ca 0xeae23c83aa82df) (w 0x1721e6c46907a1 0x114c1e5405d88be 0xf4620083d28797 0xefa1e9c4610875)) (q (w 0x116c06243bf88c6 0x5be226816e818b 0x10221dec42d0779 0xffc1e443e3885a) (w 0xf961ff83fc8793 0x161a001c3ff0005 0xec42e243fd815a 0x1006289839487ff))))) (q (q (q (q (w 0x158a203c16906ad 0x22c2d3440983a6 0x10ee0ec8356885b 0x62226c1a10149) (w 0x8ac22a44538372 0xd94116836888ab 0x117e29e80a488b7 0x7c40f580290395)) (q (w 0xd6407f834088c3 0x1e4001434186a6 0x16c2231c0a700f6 0x18c10e437386e6) (w 0x5fe0bf8204843b 0x1642102c2d906d1 0x80c1b344698602 0x7922b1c11f08f3))) (q (q (w 0x117e01d81fd08be 0x81608f82030409 0xd6222fc0b308bd 0x9d41b9458782d2) (w 0xdce057853e84eb 0x14861cf852104fd 0x9322d3c0fd0685 0xdac1af45c580e6)) (q (w 0xf8c225435f85b2 0xec050432b8656 0x2b42cf40a182fa 0x59c1ca444b80ee) (w 0x9222e4c22d0b8f 0x20c13f45cb8406 0x5e410182468b9b 0x104421184f704fa)))) (q (q (q (w 0x83620c820c8b9f 0xd5a20cc1af0b19 0xaac0bb458d823a 0x18c11045d18552) (w 0xd4a2e9c24d048e 0x4741ac45d5833e 0x16e616f85b88baf 0xd8a2ecc2df063d)) (q (w 0xa2edc3770426 0x79c0f18023001a 0xcc40de831e8bbb 0x78c01181b68bbf) (w 0x6c06a41b783ce 0x17860c4824683c7 0x145e1cf8517059d 0xbd204ac0950ac9))) (q (q (w 0x7222f1c2f9033e 0x179616f85d903a6 0x91a2f3c18f0499 0x68c28a45d58baa) (w 0x175619785d50bd3 0x7260e483610751 0xb5a2f5c0730b95 0x17a416b45ed817a)) (q (w 0xa6c14b81768bdf 0xc940ec85a6852f 0x140c16845a7863e 0xbcc00f80d48be3) (w 0xcc41a9401f85ea 0x17d618581768be7 0x9b6139826d02ed 0xc042d882330aed))))))) (q (q (q (q (q (q (w 0x5cc18585768bef 0xb60de802c8aef 0xd220dec28f0ae9 0x10cc1e0839d0af6) (w 0xe621a4c4310a5a 0xac4168457b8282 0x5c40b982ac8bf3 0x17f610185a88bf7)) (q (w 0xb5a2ffc33b0751 0x171c16b4601817e 0x62302c3710c07 0xe5200cc1eb033a) (w 0x1424126460786fe 0xdec2be418d831a 0x10340da450982e6 0xcdc1d441b587ba))) (q (q (w 0x3f41dd81ee866f 0xeee0e0831f064a 0x7142dac5b50649 0x182e1b6839e8c13) (w 0xdba306c173055d 0x15b21b7c3e308b2 0x89c1b7445983a6 0x4ce1d0839d0266)) (q (w 0xd02113c1bb03dd 0x143a1cec1770616 0x17a42b645838b06 0x164e18285928c1f) (w 0x24c14081a10151 0x93403185a08c23 0x71407746138316 0x78a0e2c31f0642)))) (q (q (q (w 0x78e179824d01be 0x8f2158c2b1069d 0x14740a54615840e 0x185e147826a8a3b) (w 0x118230cc35d0aed 0x9dc14f461b833a 0x6742f484608c3b 0xe941c8461f82e2)) (q (w 0xa7c18583530c43 0x187630e82d68c47 0x188a312c1670731 0xa7a16ac61d05aa) (w 0xf140a546238346 0x5dc0ec83528c4f 0x7642df80188c53 0x187e30f829e8033))) (q (q (w 0xea2315c3010c49 0xb7c28340ff81fe 0x6c031800a8a0f 0x18b613484b28037) (w 0x12ca317c3670961 0xb7c192463184be 0xe860ab83a08c67 0x18d61b5836d0c5d)) (q (w 0x18de04680910005 0xa8615282a102ed 0x8c6118822906c5 0x8bc2b5463985be) (w 0x149e03b85268ad7 0x8722f9c5f30ae9 0x69c008421d8452 0x2a008c05501ca))))) (q (q (q (q (w 0x5da024c049008e 0x8400540e58346 0xb04052402180be 0x6140bb40838106) (w 0xc8a114c299034f 0x12c0f7463b83b2 0x11bc1fc855c8c7b 0x70c0f543f982ae)) (q (w 0x91c00d824c8c7f 0x1906030800a8037 0xda41b181370251 0x191610a83688c87) (w 0x8541b1813706d1 0x4dc0948368826f 0x16142b64137842a 0xbe406f80d48c8f))) (q (q (w 0x540f840df85e6 0x9242b8864685f3 0x191e0c481768ae3 0xf8606880cf07c1) (w 0x19261d481d9055d 0x932325c3270645 0x8ac10f464d8312 0x193e0cf8194843f)) (q (w 0x2620cac19d0329 0xd4a043c08700da 0x3941c946518616 0xd941b180690a26) (w 0x75419240e58462 0x90c0c841d58642 0x3bc002860901be 0x3240b883310622)))) (q (q (q (w 0x1a40ea81290196 0xc7c0df80ee8323 0x144c06583930322 0x1a407281d50252) (w 0x11fa072c36506c6 0x152a0c8c0450072 0x2042484311808a 0x1826040849a88ff)) (q (w 0xd8c03480e50801 0xedc21a406986ca 0x10062ac83aa81cb 0xa1e143822b0441) (w 0x134a21ac2df05e9 0xdc41d4455984d2 0x195616d84aa8ca7 0x11e219fc1d9067d))) (q (q (w 0x5cc15a447986d6 0xcfc1d4465782e2 0x19660fc82d0867f 0x36e06e80db02d9) (w 0xe5206ec30d0af5 0x110c18c457b827e 0xa0232dc0ed0b36 0x1c0c9465d835e)) (q (w 0x10922e9c2210ba6 0xc62212c3af0652 0x67427f465f81da 0xbc07746618346) (w 0x199600481288cc7 0x13ca333c1c103dd 0x13ce2a084dd076a 0x136e12f825b09b5)))))) (q (q (q (q (q (w 0x16a2334c25b096d 0xd62335c247033e 0xba4082466d861a 0x19be29582ce85d3) (w 0x33200cc4590031 0x19ce08c86718226 0x14425181d703dd 0x14601b80450b02)) (q (w 0x144251811705f1 0x5a401b80450b02 0x12b422c863a80a3 0xfa408180e701da) (w 0x20405680a507b6 0x75e02881710212 0x12d425383b10b05 0x128a17cc5d1052e))) (q (q (w 0xbe22c1c4af03f2 0x123c15284a9016a 0x9440b8805103ae 0x1140f884a283af) (w 0x17a425742f9806e 0xec41db84ad096a 0x10bc08182cf01da 0x29c1ed83d507d2)) (q (w 0x8bc0bb819d05f2 0x12a403b80b504a2 0x75c1368575094a 0x9c425241d78212) (w 0x18ee2a982c50bd3 0x75a33ac081091d 0x71425641d78c76 0xd2c0fc83290946)))) (q (q (q (w 0xb8c1e3844f069e 0xdf41ba84b50686 0x71625783b7019a 0x2dc10085f9069d) (w 0xc1c0e2811108fa 0x12bc1db823302ee 0x38417d83950212 0x12a42a981650732)) (q (w 0x3860b481d705ae 0x19cc185837f02ed 0x75c1cc839501c2 0x2341f040e182ca) (w 0x29407580e9038b 0xfa41e18103020a 0x12d41d8820908ee 0x4ac1be84ab016e))) (q (q (w 0x19cc180858108fa 0x123a095c109023a 0x2042538343852e 0x5c402880a50a1e) (w 0x5a416b855301c2 0xedc1ef40e183ae 0xd2c05a80e08697 0x154c254812b095e)) (q (w 0xe541cc816905ae 0x17c2070c16503ae 0x4ae1d9847d0402 0x44608881170199) (w 0x444339812b095d 0x129c149848e822f 0x4ae052850f0102 0xecc08b84a907be))))) (q (q (q (q (w 0x3842598673095e 0x11f405981110b02 0x9ac16b41178222 0x1294253828f03af) (w 0xd2e2a982c50582 0xeb405683df0105 0xa9425a84a7091e 0x9ac14f856b00a2)) (q (w 0xd2c07084b304de 0x12ba028c16905ae 0xd0404083ad07f2 0x15fc24784b5095a) (w 0x184425382930522 0x1dc17c81eb0356 0x153c0bb819d0346 0x3842598051094a))) (q (q (w 0x5a416b822f0696 0xeb422584a480a3 0x123c25a826b0102 0x12cc1498291051e) (w 0x9fc0bf823e85f3 0x6b40d88535083e 0x18440cb83d707b2 0x8d403b82790152)) (q (w 0x18d20bfc09304a2 0x9fc1cf811f0406 0xfd429a852d085a 0x55c056812b07ae) (w 0xa9425a848f075a 0x1294137826b053e 0x24c11784b302fe 0xd2c16b82f9094e)))) (q (q (q (w 0x38402884a3008a 0x114251405182d2 0x5fe0f784a28257 0xa0401b80450356) (w 0x10bc2858423014a 0x10240f741978872 0xdc02282490946 0xbe605180a500e6)) (q (w 0x5fe01b804502fd 0x7ec257811d08f9 0xb3a1a0c2d10cb2 0xd2c259819704d2) (w 0x1442a284a902d2 0xdac09d419781c2 0x5241cf806b023e 0xf341fa852d0132))) (q (q (w 0xbe4337406b82ae 0x12d403583d70862 0x129c14b8295091e 0x45c0b18165032e) (w 0x151425481690696 0x1402035c0e100a2 0x94422c82cf02fe 0x12a40b4834b00d6)) (q (w 0x1ae07080510a8a 0x9342a380630091 0x60c0c681f1048e 0xd04128852b0946) (w 0x12a40b4834b059e 0x45e07080510a8a 0x60c09dc0770949 0xdc02284a303e2)))))))) (q (q (q (q (q (q (q (w 0x10e428580a3014a 0x5a41a5806b022e 0xa5c281811680d7 0x24c04084a7091e) (w 0x15140b4834b00d6 0x12a405a80e100a2 0x91410e405180a2 0x386033828680d7)) (q (w 0x182a08bc2c10b6d 0xebc2ae4163875a 0x5fe15e861482cb 0x17320cbc2bf0b11) (w 0xb1c2e0421d8582 0xa1e160850e848b 0xfe215ec3b70cb1 0xeb41c442f9875e))) (q (q (w 0xd2e0b884528683 0x149a1bfc3b70b49 0xb142314389858a 0x28616180a087f3) (w 0xaf2161c3af0691 0xae41bf42bd8572 0xdfe15f84188693 0xd9220cc2c708bd)) (q (w 0xbb21c1c45b0706 0x7ec246442d85b6 0x104c0f34431898e 0xbd42f183148827) (w 0xc84331831e85eb 0x1116222831c8643 0xe02225c2a504d5 0x18c42524381845a)))) (q (q (q (w 0x117e10a801c88a7 0x924127819d0ad9 0xdec117839488c7 0x61e0c381ec8a03) (w 0x58a281c33d06ad 0xe7a287c3ad08e2 0x10a4232827f08f2 0x159223cc477078e)) (q (w 0xd52015c02b005e 0x19b21d3c393074e 0xce41ab45278232 0x5da1bdc37b02ee) (w 0xdec1d483390a02 0xe4a19cc3590616 0x124a1a8c3a906a2 0x294143837b8102))) (q (q (w 0xd461a883388a03 0x149c1a8837d0199 0x33219cc3390226 0xce41a8c15d02be) (w 0xe4e1b8839286fb 0x149e25d81af0995 0xe9a1bdc09306f5 0xce41be8119061a)) (q (w 0x4fc19d80cc8673 0x3321bec3390282 0xe9e19c813f0282 0xce41aa838f0bfd) (w 0xdf41d3815f0226 0xf601e84c28673 0x120a1aac0ed0959 0x15c21bec0b3016a))))) (q (q (q (q (w 0x68c27a438f842a 0x70c33543a7833e 0xd9c17880610016 0x8cc22a845f09ea) (w 0x15941d3817708b2 0xe9e10a8585071e 0x9222a3c3af0411 0x1444256455d8c82)) (q (w 0x147628e82808ad7 0x15b604980390149 0x7c22b4c2650ad1 0x155418c4571806e) (w 0x16160e181ee8633 0x151a2c4c0910771 0xeaa2d2c3290632 0xdac29045b78c4e))) (q (q (w 0x147c05445218406 0xdd42bd45c18296 0x17e628582448af7 0xbb4177819905fd) (w 0xd5c2a685ac8333 0x46008835a85db 0x1622177c11d08e9 0x17cc1cc42ff811a)) (q (w 0x15362c582ec88eb 0x15d22c4c2d7023a 0x17ce16b85ad854a 0x6f416b45ff817a) (w 0x184613282ca8c17 0xd5a200c0ed0801 0xfc1de4615865e 0x153416b46278082)))) (q (q (q (w 0xbb611782ec8a9b 0x1872318c3df0151 0x6bc28e4635817e 0x19060d781168c77) (w 0xd5c1ac833d0be9 0x51e0768146867b 0xa1a029c03300a5 0xc3c0bb45f5808a)) (q (w 0x155e0d78556861f 0xd62182c30506b1 0x29a08dc30d0236 0x8dc13f430d808a) (w 0x11b423b859f0852 0x7e415882bc846f 0x8de04982368563 0x124221bc11f086d))) (q (q (w 0x14a32cc4b90116 0x73c1404053822a 0x4562cd85f10a6a 0x18420e7c2bd095d) (w 0xca4260461183ee 0x3b42d94663897e 0x3b422281168b67 0x139c19c84e8888b)) (q (w 0x15b4242466d89d6 0x1140588500890b 0xcfa2b6c4b90926 0xbd2065c0cb02ba) (w 0x3b427342f581aa 0x19ce04082448cdf 0x133a33bc0b10b2d 0x11fc2cf4485890a)))))) (q (q (q (q (q (w 0x9a613484c488ff 0x13ea33cc5f509a1 0xb3c168826903f2 0x2e424842698592) (w 0x19ee05c849a89f7 0x141223fc31108fd 0xa1c26a467d83f2 0xbe617c84908cff)) (q (w 0xcfa340c18b0499 0x57c19b40ff81fe 0xc1608c830482bf 0xcde2cb84fd0925) (w 0x40a341c3290b39 0xf424441038a1a 0xade15b85cc807b 0x15a215dc2bb0ced))) (q (q (w 0xed4308450d8572 0xc4616383108ad3 0x1432308c3b108d9 0xae42b4450d876a) (w 0xafe15f865c8573 0x332158c3b70561 0x38423140fd81fa 0x6860d085cc81c3)) (q (w 0x9e616b858b04f1 0x11ea2b4c08b0941 0x2bc041447b8166 0x123426a84a10072) (w 0x197605685968107 0x140223dc0ad08f5 0x9e233bc4770786 0x153e2a782d70c36)))) (q (q (q (w 0x171230dc50b0a01 0x91424345c582f2 0x158c2e644878c12 0x18261f984230292) (w 0x121e05580bf090d 0x1a160ab80810291 0x5da343c0ad0939 0x9442e545e18bc2)) (q (w 0xdc29b81908b97 0x406946898b12 0x3641df83ef07ce 0x52c08380f7025a) (w 0xfa407685110b66 0x24c1eb83db07ea 0x34e08f85b28003 0x121a06cc1910ced))) (q (q (w 0x60c29440f7817a 0x11b42e5827e820f 0x167c03984770852 0x1940338368877f) (w 0x19e22a82ac80cb 0x12421f3c171053d 0x184c00543ef8742 0xfbe33183ee8a53)) (q (w 0x1292163c2c70945 0xb0425342c5858a 0x5e00b807c8583 0x6a42a4801301a9) (w 0x7b2009c30305ee 0x91c10b8285002e 0x5e0bb81830ac2 0x5a0d4c6170aa5))))) (q (q (q (q (w 0xb1c0d4828d051e 0x161a00bc2c50aa6 0x5c160419f833e 0x74c0ec831e802f) (w 0xee20d4c23302ee 0x52a042c0850112 0xafc26a40898cb2 0x135210bc4eb098e)) (q (w 0x165415f42858ad2 0x124c15f8498851b 0x14d40a581570922 0xdec19b83d707ea) (w 0xebc276428f802e 0xebc26042c1875a 0x5c160847107de 0x5c049827e858b))) (q (q (w 0x79401d848c858f 0xc0e08c80cc83cb 0x3b41d681570b6d 0x131c26284910cb2) (w 0x147219bc017097e 0xee600b808b02ae 0x123c25383ef835e 0x124c194846688e3)) (q (w 0x119e00b82c109a2 0xc6c15f814502c9 0xf1c2aa842908ca 0xca41d7854708ee) (w 0x5c2364145802e 0x13b632084d082cb 0x11e22a3c5950b99 0xad221bc017086e)))) (q (q (q (w 0x179416f81d908aa 0x1526045843688f3 0xa3c2e080ab0d11 0x80c12485a900e6) (w 0x3b41fb84290b9a 0x196425f815708de 0x5c26384b90922 0x11bc28f8500851f)) (q (w 0xfde00b837b008a 0xee424f83ad0b35 0x6bc15f80ed0a6a 0x10da1dcc0170126) (w 0x12642748157075a 0x17d21dcc0930772 0x80c13f842b0a16 0xb5c23480ab0b52))) (q (q (w 0x195c14780930772 0x2ac16b4437802e 0x133c24983f708df 0x10de32b828f086e) (w 0x10ac28586010105 0x135414282bf0107 0x195c147843709d6 0x101e0ec8406851f)) (q (w 0x16a411582d7056a 0x17b432b828f08f2 0xc74102827c851f 0xfcc0d780ed028e) (w 0x51e00b84410846 0xa320f2c43103c9 0x76403342058126 0x16a2033c5e505be))))))) (q (q (q (q (q (q (w 0x45a1f9c2ad0456 0xa3426b443783be 0x5c049828d8976 0x24c00b83be8883) (w 0x5c14643bf8882 0xa3604983bf016a 0xa321dfc1d90ae5 0xec288428d851e)) (q (w 0x12ec084811d0906 0x11541f582ad0876 0x11a408b82e10856 0xec42a084d70a4e) (w 0xfca146c28f051a 0xfce03385fb077e 0x166c29a85fd058d 0x120e03385fb0883))) (q (q (w 0xa3600b828f051a 0xa3c14683b10951 0x1c030824a851b 0x132c2ac846c8497) (w 0x144626580b5002e 0x76408e80bb0021 0x2dc2f8401183b6 0xab4008848103f6)) (q (w 0x144423482e108aa 0x5c25c84cb02ea 0xa3426583b107e6 0xc9c2c641db851e) (w 0x7dc0fd81330902 0x14b42f8846d03e6 0x2d400b83b10b36 0x132c25c81db070a)))) (q (q (q (w 0x4ce147835d051a 0x142c29a84370cfd 0x13541d5859b0be2 0x92c28941db802e) (w 0x13cc05a81da8497 0xa3c09984c709ba 0xab400881e483b7 0x109c170841508aa)) (q (w 0x13ac10b8469035e 0x135426384dd02ea 0x4040cc41e5802e 0x56401880c1009e) (w 0xb740a6814901e2 0xf941e9843f00b6 0xf741f1858f0792 0x6c40d682250816))) (q (q (w 0x10bc08b82c7059a 0xfd429a85670796 0xf5c1ec83db07aa 0xec122818102f6) (w 0x131c218848d0a7e 0xe52018c0170126 0x8ac11983670496 0x123405b8030809f)) (q (w 0x139402782ad0022 0xe140f2831700ce 0x137426a809303b6 0x5d404b85fb0266) (w 0x461ae8345051e 0x1264018c1af0289 0x17b416240c18936 0x4060ab854881e3))))) (q (q (q (q (w 0x3c408085ed0181 0x197a060c0110582 0xb1c101836305b2 0x198c25f859d06d6) (w 0xb042cd84430a6a 0xc427640f1802e 0x16402280a88063 0xb1c13081ad041a)) (q (w 0xd2415c8093022e 0xc426b84e709d2 0x142c29a851901e2 0x8d41d5859b08ee) (w 0xc600b82c106ba 0xc2078c5550aad 0x119a018c0110182 0x1092060c4cf0bda))) (q (q (w 0x7e41a48683070e 0x133c06084cb002e 0xc425c84d109a6 0xb1a018c0110582) (w 0x1102060c59b0a6a 0x44160865708f2 0x4a2099c0170062 0x17b409941458432)) (q (w 0x4416080310906 0x12fa018c4a7002e 0xfba099c4c105f2 0x5d6273849b0cde) (w 0x5c273866f0c75 0x666030851282f7 0x24c2de85210af9 0x186a0d6c0170cae)))) (q (q (q (w 0xe7c16b846b0156 0x4cc022860306d6 0x109a0d8c0170126 0x126415f832901e2) (w 0x6c4099815702ea 0xc400884790126 0x34c1b240f18bda 0x111421582d9078a)) (q (w 0x34e04981af057e 0x128c25680170409 0x512078c0f100ce 0xe541b18365027e) (w 0x16ac2ff86568267 0x6b40ab848e828b 0x17b4008803101e2 0x6c600b80c0835b))) (q (q (w 0x6b42fd85a90406 0x11e40ba40f181e2 0xebc26c84c10bda 0x5d600880f10762) (w 0x16f407b82030341 0x130432b82d70936 0x5d42f680170022 0x3c41d883af09b2)) (q (w 0xfda078c0310022 0x11e416b84cf0156 0x3c425c85ed0926 0x11ac1bd85f881ef) (w 0x2ac05f839f0902 0x12e424982d702ae 0x3dc0a2836b0bda 0x4407884d1075e)))))) (q (q (q (q (q (w 0x2d415e40f78062 0x133c19482c3028b 0x132c0fc803100ce 0x3c426884b901ee) (w 0x1a0c26741758022 0xebc2d483610b4e 0x15f41b580f109a2 0x13c15681d30022)) (q (w 0x3dc01885fb02ea 0x5c2e74031802e 0xa140418216809f 0x20e01885ed08f2) (w 0x13c078c42f0289 0x137403384eb035e 0x4427784d50106 0x1232027c031098e))) (q (q (w 0x2ac05f850b048a 0x80c2e682d70856 0x195c25082850b52 0x17b400b84d5098e) (w 0x3c2033c04f0062 0x16a410182c70846 0x13c03385fb09ba 0x131c00884ef09aa)) (q (w 0x3b423840118062 0x11e419b83b9099e 0x123a018c01104e2 0x15cc160404f8202) (w 0xc40ec84a7009e 0x9c4137844b04d6 0x16ea018c4a90022 0x9441d8804f802e)))) (q (q (q (w 0x132a008c0110062 0x4425a40318bea 0xdfc2e684988023 0x5c2cd8535002e) (w 0x4e0c4801280cf 0x1252041c017078d 0x22c0bc849b09ee 0x105c10182bf048e)) (q (w 0x166c23b80670a6a 0x1242078c017035e 0x3de25d84b9056e 0x45a080c01704d1) (w 0xda20a2c4d70a4e 0x5d6124864300c2 0x14d428c82690289 0x68600b859b08ee))) (q (q (w 0x124410680590b2d 0x77c28041ad802e 0x4540cd8225035a 0xb1c14082d1059e) (w 0x14d41e18519028a 0x5c049859b08ee 0x7642ed82ae828b 0x18320d6c5e505be)) (q (w 0x8ac15741db82e2 0x77e14f85a9077e 0x79600b85470929 0x9840728405069d) (w 0xae40fc834905fa 0x3dc24f849b092e 0x10bc22784290b9a 0x5c16483c708ee))))) (q (q (q (q (w 0x132c06984ba840b 0x34c273421789ae 0xf7a125c4d10982 0x5c269856d076a) (w 0x9a41ae814484d3 0x34c3364145842e 0x512135c3b5098a 0x9a41358145816a)) (q (w 0xd141cd8235042e 0xa04009829e8503 0x9ac26942818022 0x4a2135c217076a) (w 0x176c14f864902ba 0xb841b1821906ca 0x532142c0110502 0x142c1e2848501da))) (q (q (w 0x5c049827f0856 0x140428f814c851b 0xa3426780ed06f6 0xb5c05580bf0322) (w 0x47c101828503b6 0xa04170836506c6 0x3c425d414d802e 0x85a140c54309ae)) (q (w 0xa7c2a18235028a 0x13020a2c011029a 0x139a10bc4c50766 0x1342142c4e90766) (w 0x1142146c4d30766 0x18c2147c249003a 0x6c425c837b008a 0x34c26941b1802e)))) (q (q (q (w 0x6c41d98217050a 0xb840c4824d00e6 0x80c10c812906ca 0x34e065824b051e) (w 0xd8c0d8c5e105c1 0x512125c17302e2 0x34e008814d01a6 0x11dc21482c7094d)) (q (w 0xd141358145802e 0x92c10182a70736 0x53606980110ba2 0x684055814302d9) (w 0x150c0b080ff067e 0x440a680d3054e 0x3fc32d84ce81ff 0x150c094836505b2))) (q (q (w 0x92c10c814d0196 0x5841d483270ba2 0x5c00880d3054e 0x164c338843a81a7) (w 0xe941bb81770ae6 0x3fe00880d306f2 0x644049844d04fd 0x5d410184a7002e)) (q (w 0x4c05580bf05c2 0x4e07f81db05ae 0x3de00b859501ed 0x5c24880b108fd) (w 0xf0c15d849881ff 0x3fc00b847701e2 0x132a078c5430502 0x92403980f104d2))))))))) (q (q (q (q (q (q (q (q (w 0x19e2a1806681e3 0x124c26880b10579 0x20c21780670996 0x150c078820301ee) (w 0x19e0098011053e 0x122a078c1b102e9 0xb5c05f84870766 0x10ac285846f048a)) (q (w 0x85c14682c70126 0x5c40788203028a 0xddc009806703b6 0x512009c01101a6) (w 0x150c06040678a8a 0x80c03340c1802e 0xaac153837701e2 0x4e06980110026))) (q (q (w 0x1852033c11306b5 0x17940ef85ef02d2 0x76c0ef40d3865e 0x34e19785e501a6) (w 0xb5c05580bf01b1 0x78c2f140d9802e 0x137a078c2df0312 0x12ba07bc4e30766)) (q (w 0x10540f382eb068e 0x2a41ec83db0ace 0x5d4039817905b2 0x3fe00b8249048e) (w 0x10ac285846f050d 0x3dc07f8203058e 0x36410b828d0126 0xa7c07886010322)))) (q (q (q (w 0x366008801301a6 0x3de2a1820503c9 0x7e42b680b10a35 0x12e4265849309a2) (w 0x8ac15781cd01ee 0x6b42a185a90406 0xe6c06980d903b6 0x5c0088013062e)) (q (w 0x7242ea817681a7 0x16bc25e40d9865e 0x2a402284c50982 0x11cc1e185670126) (w 0x16ba054c01708ee 0x133402281f90826 0x12e426984cb09a2 0x1cc0bc82d90152))) (q (q (w 0x150c124824702ea 0x5dc07882a701b2 0x34c15582a902c2 0x2a600b80130022) (w 0x2a410180c1094d 0xaac154816101b2 0x4400980d3054e 0x2a604981488027)) (q (w 0xbc40bb822b048d 0x194c17081d9060e 0x4fc066835102be 0x14bc1c880e30266) (w 0x4e008801306e2 0x9ea060c26f053d 0x19a069c22f03b6 0x30425440678676))))) (q (q (q (q (w 0x4a06cc0110026 0x34e06c82c901a6 0x94423685d706f9 0xb24117827b0346) (w 0xc0c1ad40e3802e 0x38c13583a506f2 0xe6c13d81a300ce 0x3641648013045e)) (q (w 0x13a033c011068a 0x19c027c2c90a86 0x19e06c801304a2 0x34c155860f009d) (w 0x94400880d900ce 0x3b428e404f8026 0x135c24a85270116 0x222033c01704e2))) (q (q (w 0x10e421783c5028e 0x13ec167808981da 0x1822069c017097e 0x22424c80d98116) (w 0x19ea044c017085e 0x34c16782cb03f2 0x22c0bd40d3802e 0x34c1db84c10936)) (q (w 0x94403383390112 0xdc41178649029e 0x4c02782710022 0xce41a484d080cf) (w 0x94403384b90996 0x44027801304e2 0x13c13980110ba2 0x182424840678026)))) (q (q (q (w 0x362044c0170cb2 0x158c163408b802e 0xf5c1fa85350152 0x125425d80ad0062) (w 0xd2424d403186e2 0xb1a044c0890116 0xf5c0388535041a 0x19e40fb8099010e)) (q (w 0xb341db84c10936 0x10bc05a8093059e 0x5c1ae8089079e 0x94411a83390062) (w 0xc60a7837104e2 0x1bc0c080850131 0x112420680c5036e 0xac407c832d088e))) (q (q (w 0x10441e082fb01ca 0x10bc219839307a2 0xaf406b81410872 0x57426880cd03f2) (w 0x133405c833902be 0xc425c84cb0926 0xabc32481cd029e 0x9c4117839b035a)) (q (w 0x4c027801106e2 0x174400b8067062e 0x44009804f04e6 0x4e10e84908023) (w 0x2dc00b81fb0a65 0x13e22585ec8063 0x19e115822f0b51 0x174a037c0170879)))))) (q (q (q (q (q (w 0x1c600885a900ce 0x29a042c0170145 0x5c11d4087802e 0x22e00b82d28113) (w 0x292051c017059d 0x5c13e40a5802e 0x2a600b82d0814f 0x90205bc017047d)) (q (w 0x5c11e40c5802e 0x35e00b828281a7 0x7a206cc01703cd 0x5c2a540e3802e) (w 0x3c600b834081cb 0xeaa07bc0170b2d 0x5c23940f9802e 0x4ce00b859a81ff))) (q (q (w 0x8220a0c01708ed 0x5c2ee4143802e 0x51e00b85a2828b 0x14120a6c0170b3d) (w 0x5c2f8415d802e 0x58600b859c82bf 0x143a0bdc0170a01 0x5c28e4181802e)) (q (w 0x6b600b85a48343 0x18420d8c0170801 0x5c11b41b7802e 0x45600b81148393) (w 0x40a0e6c0170b6d 0x5c33b4103802e 0x77e00b865c83b7 0x145a0f1c01708fd)))) (q (q (q (w 0x5c33e41e5802e 0x7a600b859883cf 0x171a00bc0170619 0x101c16b81770466) (w 0x642ba41f785ae 0x15da00cc1f704e2 0x9dc328830b0c42 0x5ac23a40198032)) (q (w 0xc04179835905ca 0xe24050817909c2 0x130c05f84890076 0x1382050c0770032) (w 0x5ae128817d0bee 0x3cc1b7832b0745 0x65c04c809b025e 0x16c0b7841b041e))) (q (q (w 0x5ac29f80c503ea 0xff4050825d04aa 0xd1434281570102 0x14d41fa83cd070a) (w 0xf6420f83d70a5a 0x122401d8077010e 0x13c400c84c3017e 0x15e4038405b85aa)) (q (w 0x132413885770bee 0x264055805a8133 0xe2202dc01905aa 0x16fc270803d02fa) (w 0x15d417681d9023a 0x26426182d704a2 0x6602d801905aa 0x6600c80970d0d))))) (q (q (q (q (w 0x6600c85ff0939 0x2da01ec13f0c0d 0x44c19e405b8842 0xc2c31282d68133) (w 0xb8419983568137 0x334089827508aa 0x5dc00c80dd0af6 0x37406681130876)) (q (w 0x6600c857b0136 0x6600c805105d9 0xce40de85770af1 0x4a04dc01906ba) (w 0x4e25b84b9040e 0xbca050c09b094d 0x9440bc85b106be 0x115c20f817f018a))) (q (q (w 0x4ec27e83d707b2 0x81c05582350602 0x87424b40b78032 0x81c11a801302fa) (w 0x7ac0d580a68027 0x107c06281790026 0x13f41eb83d90a6a 0x6404d8207016e)) (q (w 0x28409d80ab017a 0x2862528013846a 0x2403884090c79 0xc041168221000e) (w 0x15dc05f8399072a 0x9240b382710672 0xd7404d80a104e2 0x172411040078032)))) (q (q (q (w 0xd7404d806b00c6 0x64a031c0070032 0x7412385770c56 0x129400c835d0672) (w 0x18c00985e90026 0x72c0d485c680d7 0x2402581ef03a6 0x1c05f801d00fa)) (q (w 0x26c05e865700c6 0xce403585f705c6 0x4c252801906ba 0x21a003c0130bd2) (w 0x171406c40138076 0x98c133840a803b 0x18e02280d88097 0xa035c0810149))) (q (q (w 0x142c07c407180ea 0x286064831480fb 0x15fa053c0ed028d 0x43427c40b7833a) (w 0x376103806e818b 0x34a079c1fd06e5 0x3d40a5412f8a4a 0x20c21740f581f6)) (q (w 0x97c03b80d281f7 0xd601a805480ef 0x69a069c5550285 0x51e0f781f10372) (w 0x22a0a5c2010151 0x19cc247408b83f2 0x2ac05f80bd08fa 0x894011840282d7))))))) (q (q (q (q (q (q (w 0x45410e811700b2 0xf0c052800d0852 0x66c040814d0282 0x102a006c15f02ca) (w 0x12aa011c25304ae 0x45e25983b30716 0x58202dc05b0281 0x67422c416186da)) (q (w 0x5f60f781f102df 0x7bc0f8816f05ad 0x34e069831c82df 0x2920bfc07d050d) (w 0x7042da407d80fa 0xe601c81028327 0x14f4071c04501c5 0x40524017802e))) (q (q (w 0x20401c40018126 0xb5c148861e8073 0x65e18783588207 0x3820cdc2590145) (w 0xdc41b140e18532 0x52e1db814a834f 0x792045c3b70115 0x5cc03341a98762)) (q (w 0x5861d6816080cf 0x21a0dcc3b703cd 0x6641b341bd80e6 0x3be33280ee8333) (w 0xa2a07dc0fb0201 0x3f41924101843e 0x8bc31440fd863e 0x2560e380948397)))) (q (q (q (w 0x2220e3c5750731 0xc2407e4089883a 0xdd403440fd85be 0x75e15281d683a7) (w 0x79618081cb0bed 0x3660c882e901b1 0x45e09e8453022d 0x129a0f3c0ed0399)) (q (w 0xa429441f58126 0xa60c6852303e2 0x178a0c6c5650021 0xb7c0c486610036) (w 0x116c118855c8037 0x195425641f18426 0x8bc05b817683ef 0x18e43308176816f))) (q (q (w 0xc4c0d182d683f3 0x6660cc839683fb 0x5d612382f102e9 0xd9c1788061049d) (w 0xe340ba420586c6 0x4640cb4175840a 0x53402c80d6832f 0x1660a08429011e)) (q (w 0x12a047c1ab0b85 0x55c0c0404b80e2 0xa60c5802880e3 0x4e01d801d0025) (w 0x15541d483270aad 0xafc0d08427029e 0x12c200ec0ed035e 0xedc254403b8c8a))))) (q (q (q (q (w 0x3b401c40d7895e 0x606247847d095a 0x62e25a83af095d 0x68625783b30965) (w 0x6be25483b10969 0x8160d783390a89 0x81e25a83ad0965 0x181201cc0af0071)) (q (w 0x1c2a642098aea 0x8360288207035e 0x1182107c3690961 0xa7c1488103033e) (w 0x814251820d0546 0x24c00e84ac8207 0xe942538103041a 0x76102820d0522))) (q (q (w 0xd4c0b4862305ad 0x834102801d06ae 0x25c0578180803b 0x74257847d021a) (w 0x2bc153848e815f 0x2be00e80d70c6a 0x682065c3790195 0x62a057c01d015e)) (q (w 0x62a00ec0af003a 0xcc419040af8c3a 0x162c19c8099056a 0xd7432b81e505c6) (w 0xce400c809b0be6 0xd3200cc01d015e 0x77406c81ab0c96 0xeec251841901e6)))) (q (q (q (w 0x39c040801d05c6 0x12ac23e810d0072 0x26e1f382088133 0x48c036820b00b9) (w 0x52202ec08100ea 0x129a036c1510242 0xb9c1f0809900ba 0x41401c80eb01d2)) (q (w 0x12c42c0847d021a 0xa7c18381c68073 0xe425581670546 0x105404d84b100da) (w 0xf6c1fa83c107d2 0x1ac04083d707b2 0x12bc0c5848f0b02 0x1c05e80bf0156))) (q (q (w 0x6610380078032 0x1c00e86150341 0xa7c0b485ee8073 0x6600c8039003a) (w 0x1e00c80070341 0x35a00cc2df0641 0xce40d7401d800e 0x1c2a28007003a)) (q (w 0x18540898320800f 0x11403e401d865e 0x8542584039800e 0x17609384b0808b) (w 0x12c2036c2df0961 0x1c051407586c2 0x26610984b080fb 0x12c204dc21b0961)))))) (q (q (q (q (q (w 0x1c05440a38432 0x2be003839e8153 0x12c206bc00701c9 0xd7417140d98aca) (w 0x39e003816481cb 0x12c2074c5b90961 0x13fc25840eb8bb6 0x20e003808281e7)) (q (w 0x3fa07cc00701f1 0x1c09940ff800e 0x41600381408207 0x532086c0070285) (w 0x17642584123800e 0x4ce27a84b0824f 0x12c20a0c5070961 0x1a42584137826e))) (q (q (w 0x50e003815c80d3 0x12c20a6c5310961 0x117c25841518706 0x57e003815e82bb) (w 0x12c20b2c6430961 0xe9c258402b8056 0x5a61c784b082cf 0x12c20c0c0070361)) (q (w 0x1c0e4418b8c66 0x6860038310833f 0x73208ac0070229 0x1c0ed41af800e) (w 0x71e00383a08363 0x7a20e4c00703c5 0x19425841cd800e 0x4600884b080cb)))) (q (q (q (w 0x1ba018c0070061 0x1c06e406f800e 0x69e0d384b081bb 0x12c20edc53b0961) (w 0xd741c041dd8af6 0x79621a84b083c7 0x32069c00701a5 0x1c0cd400d800e)) (q (w 0x16e003805a8337 0x402070c35d01c1 0x1c07d410186ba 0x6360c684b081f7) (w 0x12c207ec0fd0961 0x1c05341d383a6 0x5fe003817e814f 0x12c204ac0950961))) (q (q (w 0x1c0f3401b8036 0x7a60fc84b083cf 0x12c20ccc1990961 0xacc25841f183e2) (w 0x5d60ba84b083f3 0x12c2003c00700b1 0x6425840598196 0x43416d83188033)) (q (w 0x12a405c80e68197 0x1c425a80c10173 0x1c624782510966 0x94403882710171) (w 0x16040354071891e 0x3060dc84ae8173 0x4ea086c13b0245 0xf0c0ef407180e2))))) (q (q (q (q (w 0x1c6038848f020a 0x58a028c05102d9 0x119405e8051029e 0x9440788083027a) (w 0x16b425940f180e2 0x12d2078c07101e2 0x1c603880f1054e 0x123a078c41f01fd)) (q (w 0x47c31740ad815a 0x12bc17b8116823f 0x3340cb805101b6 0x44402a8033013a) (w 0x6740d2808308ba 0x8bc22581a304ee 0x2b405582a1054a 0xcc059847c8067))) (q (q (w 0x2d4254403388de 0x11ba019c03300ab 0x27605a84a900e2 0x129410180f100ed) (w 0x15404e81d70c5e 0x4fc2598139026a 0x2ac056815b00a2 0x4ec06b40338066)) (q (w 0xcc09d81cc80a3 0x15414984a680ab 0x1a0409d4055809e 0x1c416b407780e6) (w 0x5fc253409d817a 0x21e0978086815b 0xec032806102d1 0xdac08f403b826e)))) (q (q (q (w 0xcc0ab81a90292 0x63403f8061896a 0xa5c14a8459091e 0x22c21c83c5008a) (w 0x94425186170952 0xcc07d40658066 0x19413986170952 0x1842474065895e)) (q (w 0x1cc231829b0532 0x142c022807f010a 0x12a403e8439078a 0x18612880330c2e) (w 0xc4042c5d708f9 0x1840b380d90356 0x19425186170952 0xa240de81688063))) (q (q (w 0x12a403e84390a16 0xdc12880330c2e 0x36403f80a480c3 0x142c0be803700c2) (w 0x185c254807d0872 0xc601882510066 0x168417080210ab5 0x7e40ae803b008a)) (q (w 0x73c25440218062 0x71c25a82910a2a 0xf5c1ea852d085e 0x123c19180f7064e) (w 0x17c00580950056 0x1cc0ae80330512 0x1b433584a303f2 0x11401880210076)))))))) (q (q (q (q (q (q (q (w 0x3640d580168057 0x4cc0bc80330056 0x128c01881f900e6 0x142c07b40178042) (w 0x1cc01980af08d6 0xa5c247815703f2 0xb840c48295096a 0x8601881330076)) (q (w 0xdac0cc862d01cd 0x7e402280330042 0x6242bc84a905e2 0xc4099803b05c2) (w 0x8609d8017802e 0x12a4128803301cd 0x304254402b80e2 0x12ea018c0330946))) (q (q (w 0x15c406b40458cd2 0x2ec08e803480bf 0x1860898502806b 0x4a403680c9003d) (w 0x7e401681e8803f 0x7a4326402d80da 0x6ec008406582ee 0x1940168335024e)) (q (w 0x62008c06d01d6 0x660a0833100c2 0x3cc00c838d00d1 0x179c0c7801b03d2) (w 0x3a200cc06d000a 0x1b400480a303e2 0x4a4050801e8037 0x54406482f4803f)))) (q (q (q (w 0x2640328171003e 0x6400d806d02ca 0x19404c8248803f 0xcc400f402d83d2) (w 0x2c0178127005a 0xb40ea80190036 0x74c07e401b80da 0x6fc06f81650486)) (q (w 0x1b401680190012 0x3ba00fc0110036 0x79402e80d5018e 0x2c0518175041e) (w 0x75400c801b003e 0x46008806d005a 0x6602d81e10285 0x11f2006c0b10019))) (q (q (w 0x6e25784a90296 0xa2c115810703d9 0x1614023837c803f 0x1614023847b0526) (w 0xb401b8050805b 0x70c2bc856f0b0a 0x1614023801a805f 0x41428c802f005a)) (q (w 0x15ac084843a80a3 0x5dc02880f907d6 0x3940c9863f0306 0x3642c280370a46) (w 0x70c14582110386 0x12bc100815e80a3 0x136c043405d88fa 0x193c0ca81db0276))))) (q (q (q (q (w 0xbc01680370452 0x4042c28005094a 0x8ac10180510012 0x70c0f581c30516) (w 0xe7429580e680c3 0x1614023805d0696 0x8ac028802f005a 0x12a40e1828b00c2)) (q (w 0x16fc00d405d805e 0x20c0db842f0a56 0x5dc25a81d90952 0x11c02e81eb030a) (w 0x144017802d0b0a 0x1840e1828b0456 0x14ac044819a808f 0x5e432783910966))) (q (q (w 0x76405b84a503d6 0xc8c0c5819300ea 0xa2c1018047004e 0xbc02880090202) (w 0x140e18585005a 0x1612002c02f0952 0x292002c005004a 0x2608283c30b02)) (q (w 0x123c25a8157035d 0x6406b402586aa 0x9e0f9815e8033 0x116408c852303f9) (w 0x153413782710396 0x17ac037402d85ae 0x8e40a2402f8246 0x7fc0a1404780f2)))) (q (q (q (w 0x17612c80e680a3 0x105c023c0470045 0x123c00684a680c3 0x944009400d8952) (w 0x49431383f08027 0x1a6096805700cb 0x2a2036c03702fd 0x105c009406f83e6)) (q (w 0x3e408281430a16 0x18dc03780228027 0x20c0918043085e 0x48a021c0d70032) (w 0x4a03ac48f0102 0x98403e401383f6 0x1e6037850d0816 0x157a043c2930391))) (q (q (w 0x15425440898376 0x25629c81768117 0xba044c08903dd 0x712017c3ff04a2) (w 0x18640bb40998122 0x3942ef806704da 0x8e01180e680cf 0x11a050c1ab01c5)) (q (w 0xc42c1804300de 0x105c041842f0946 0x18040c84031820a 0x20401c404380d6) (w 0x11e2518055091e 0x1be0fa80390945 0x160c0fd83010109 0x84432340858946)))))) (q (q (q (q (q (w 0x39a051c249049a 0x5401a4045808a 0x1ac2c1848f060a 0x11f40bc812b00c6) (w 0x128c00980a3049a 0x41420b83c30056 0x12a4037813b00e6 0x4e25181a1008e)) (q (w 0x14ac00c806f0042 0x129425180470952 0x560378013002e 0x50c0d0802700c1) (w 0x129400a8085020a 0x12a42518013002e 0x1da009c04700de 0x17a00ac0130056))) (q (q (w 0x12a412d805b02f2 0x5407b848f00aa 0xa425281050786 0x200ac0130056) (w 0x14dc25384ad006e 0x1cc09d80170022 0x600a801305ce 0x204247805d0115)) (q (w 0x4625984a50246 0x51a00ac1cd094d 0x5cc1a14019806e 0x35c09180190102) (w 0x400a80010026 0x4e05e854e8003 0x12d2000c0330001 0x12b42578355035a)))) (q (q (q (w 0x38400f401983ee 0x1ac039813b006e 0x6ac14e848f0576 0x3b40fb84a9063a) (w 0x40c22181050786 0x7e25680010032 0x4ac035829d091d 0x6408283c3003e)) (q (w 0xef41fd401f8002 0xfc02b812102b2 0x16cc0f380f50082 0x2b40658097039a) (w 0x12ac00684a703ea 0xcc07c83c501da 0xe6c019801f0002 0x6625680010032))) (q (q (w 0x26c0058049030d 0x16002828b052e 0x2e002807f0219 0x6ac00586750049) (w 0xc425a83290636 0x110c00c803b094a 0x31423e84a90206 0xfac25680ed095e)) (q (w 0x2e00082e101f2 0x69c0a6809b0251 0x2c02c805d0966 0x6401d84a50952) (w 0x2e019800105c2 0x734053806903cd 0x12b40fa84a7015a 0x2e019800b0032))))) (q (q (q (q (w 0x7d41dd82bd0945 0x14240f1857c8033 0x7e0b9803d0492 0xa012c26500a1) (w 0x9420581b5000e 0x254111801f0966 0x129c08a80dd094a 0x10401f82270776)) (q (w 0x2942518073006e 0xf0c00c80390246 0x20c0158105085e 0x12bc000831701ca) (w 0x704002801a8007 0x128c01081a0800b 0x123c041842f000a 0x1603f808103ea))) (q (q (w 0x12d411382a90129 0x5fc01784a3006e 0x129c2548039001a 0xc0028021000f) (w 0x1292006c00b0952 0x84253800d033e 0x48c00584a90006 0x2c2548003000a)) (q (w 0xbbc2c040038066 0x1f2002c551085a 0x103c0d981a10096 0x10bc04980910c6e) (w 0x12ac06581d10106 0x22005c00101da 0x14068800b0b1a 0x34c193856707d6)))) (q (q (q (w 0x7dc06580ff01f2 0x1600084ab01da 0x54c0c08131015d 0x15ac2a8810b0132) (w 0x1194255847d0b02 0x2607c83eb0106 0x30c0aa81250301 0x33c1f683f1021e)) (q (w 0x15ac2a882ff077a 0x244255809f00f6 0xfac00b84a5011a 0x414e84b501f2) (w 0x2e0fa8081091e 0x94402981dd0199 0x4407380370236 0x13405d800b01ae))) (q (q (w 0x5c14e84b50012 0xd1404081f5091e 0x292004c0050002 0xf0c02b812d00ca) (w 0x41405381e70246 0x12b400280090017 0x199c02240058006 0x2606b80370342)) (q (w 0xc9c00780a1063d 0x3603c81610c6e 0x19c25283f90045 0x684013800d0966) (w 0x7d41dd84a30256 0x12d4041842f0122 0x105c1e180e5003a 0x23c0f7400d820a))))))) (q (q (q (q (w 0x128c01b83bb094e 0x10a40068039014a 0x3607281050786 0x7d400b80210011) (w 0x140008003001a 0x3400b80068013 0x2400280010006 0xcc2548009021a)) (q (w 0x6c430085808007 0x3941dd8071013a 0x1d2000c0030002 0x4001802100aa) (w 0x4ec03680888003 0x40018073094e 0x123a000c001002a 0xc038809d0086))) (q (q (w 0x1600081050786 0x4002802100dd 0x540438002800b 0x60198001000a) (w 0x5ba002c2930005 0x2040054007806e 0xb5c256848f00e2 0x2600280010006)) (q (w 0x12bc1aa80c508f9 0x3e41f58009017e 0x2e01980010006 0xa4413c81a30b21) (w 0x3601682d70c16 0x2fc14980b9091d 0x2c08283c3001a 0x2fc23d80030002)))) (q (q (q (w 0x2c0008293001a 0x5ac251400d8006 0x3408283c30012 0x162423d40098006) (w 0x2c00280090156 0x13c00940058006 0x400280030bfe 0xf0c003817a8013)) (q (w 0x5ea003c003020a 0x2e08283c30b02 0x1e0048005000d 0x1c00180bf0015) (w 0x1e01980050012 0xafa001c0550005 0x129c25181050852 0xdec0038001095a))) (w 0x50006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2209193 : (runProg 5 (evenMask 217) (s2209193,get4 s2209193 0) p2209193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h55 h59 h61 h76 h95 h96 h97 h104 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u12 := (R (R (R Z3923 u27 27) u76 76) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u23 := (R (R (R Z4017 u27 27) u87 87) u91 91)
  have u29 := (R (R (R Z4034 u27 27) u91 91) u93 93)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have good : Claims4 f s2209193 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2031,Z3620,(R u1 Z9 1)⟩,⟨(R u29 (R u15 Z621 15) 29),(R (R Z2300 u46 46) u61 61),Z3908,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u23 Z1130 23),Z2678,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z1765,(R Z3016 u114 114),Z1765,Z1765⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z2115 u97 97),Z3722,(R (R Z191 u66 66) u76 76)⟩,⟨(R u15 Z746 15),(R u110 Z2368 110),Z3960,(R u15 Z746 15)⟩,⟨(R u29 Z1242 29),(R (R Z2748 u119 119) u125 125),(R u29 Z1242 29),(R u29 Z1242 29)⟩,⟨(R u98 Z1829 98),(R (R Z3201 u46 46) u61 61),(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R Z2196 u59 59),Z3801,(R u23 (R u15 Z317 15) 23)⟩,⟨(R u18 Z891 18),(R u63 (R u15 Z2398 15) 63),Z4110,(R u18 Z891 18)⟩,⟨(R u96 Z1438 96),(R Z2804 u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z1892,Z3335,Z1892,Z1892⟩⟩,⟨⟨(R u65 Z446 65),Z2235,Z3866,(R u65 Z446 65)⟩,⟨(R u82 Z1009 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4155,(R u82 Z1009 82)⟩,⟨(R u96 Z1542 96),Z2946,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z1965,Z3488,Z1965,Z1965⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2077,Z3639,(R u65 Z28 65)⟩,⟨(R u29 Z626 29),(R u110 Z2311 110),Z3915,(R u29 Z626 29)⟩,⟨Z1182,Z2682,Z1182,Z1182⟩,⟨Z1780,(R Z3094 u59 59),Z1780,Z1780⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z2145 98),Z3739,(R u65 Z233 65)⟩,⟨(R (R u15 Z750 15) u31 31),(R u110 Z2374 110),(R (R Z4041 u27 27) u91 91),(R (R u15 Z750 15) u31 31)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2755,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨(R Z1850 u104 104),(R (R Z3225 u125 125) u128 128),(R Z1850 u104 104),(R Z1850 u104 104)⟩⟩,⟨⟨Z333,(R (R Z2219 u111 111) u123 123),Z3813,Z333⟩,⟨(R u82 Z907 82),Z2435,Z4121,(R u82 Z907 82)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2880 u55 55),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩,⟨(R Z1900 u97 97),Z3380,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨(R u65 Z452 65),(R u12 Z2242 12),Z3875,(R u65 Z452 65)⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2604,Z4160,(R u29 (R u23 Z1025 23) 29)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z2964 u123 123) u125 125),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R Z1984 u55 55),Z3540,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2091,Z3680,(R u65 Z115 65)⟩,⟨(R u29 (R u15 Z632 15) 29),(R u110 Z2358 110),Z3949,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u96 Z1222 96),(R Z2696 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z1794 u97 97),(R (R Z3118 u123 123) u128 128),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R Z272 u2 2),(R u98 Z2157 98),Z3759,(R Z272 u2 2)⟩,⟨(R u15 Z781 15),(R u110 Z2378 110),(R (R Z4047 u27 27) u91 91),(R u15 Z781 15)⟩,⟨(R u18 Z1297 18),Z2782,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1867,(R u63 Z3267 63),Z1867,Z1867⟩⟩,⟨⟨(R Z401 u104 104),Z2223,Z3829,(R Z401 u104 104)⟩,⟨(R u23 Z936 23),(R Z2459 u46 46),Z4129,(R u23 Z936 23)⟩,⟨(R u29 Z1506 29),Z2898,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u34 Z1911 34),Z3452,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u12 Z472 12),Z2255,Z3882,(R u12 Z472 12)⟩,⟨(R u18 Z1081 18),Z2623,Z4166,(R u18 Z1081 18)⟩,⟨(R u98 Z1735 98),Z2992,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R (R (R Z2009 u104 104) u111 111) u119 119),Z3560,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R Z2009 u104 104) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2106,Z3697,(R u65 Z127 65)⟩,⟨(R Z694 u46 46),(R u110 Z2363 110),Z3956,(R Z694 u46 46)⟩,⟨(R u96 Z1226 96),(R (R Z2722 u55 55) u61 61),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u34 Z1802 34),(R (R Z3122 u123 123) u128 128),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z2179,Z3764,(R u23 (R u15 Z308 15) 23)⟩,⟨(R u12 Z790 12),(R u63 Z2390 63),Z4104,(R u12 Z790 12)⟩,⟨(R u82 Z1329 82),Z2793,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1880,Z3317,Z1880,Z1880⟩⟩,⟨⟨(R u1 Z421 1),Z2229,Z3848,(R u1 Z421 1)⟩,⟨(R u18 Z971 18),Z2488,Z4137,(R u18 Z971 18)⟩,⟨(R Z1526 u32 32),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u110 (R u98 Z1948 98) 110),Z3463,(R u110 (R u98 Z1948 98) 110),(R u110 (R u98 Z1948 98) 110)⟩⟩,⟨⟨(R u15 Z525 15),(R Z2273 u76 76),Z3886,(R u15 Z525 15)⟩,⟨(R u18 Z1089 18),(R (R Z2646 u119 119) u123 123),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1746,Z2998,Z1746,Z1746⟩,⟨Z2019,Z3596,Z2019,Z2019⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2064,Z3632,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z622 15),(R Z2302 u61 61),Z3909,(R u15 Z622 15)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2679,(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨Z1777,(R Z3017 u114 114),Z1777,Z1777⟩⟩,⟨⟨(R u1 Z207 1),Z2117,Z3733,(R u1 Z207 1)⟩,⟨(R (R u15 Z747 15) u31 31),(R u110 Z2369 110),(R (R Z4038 u27 27) u91 91),(R (R u15 Z747 15) u31 31)⟩,⟨(R u29 Z1254 29),(R (R Z2750 u119 119) u125 125),(R u29 Z1254 29),(R u29 Z1254 29)⟩,⟨(R u98 Z1839 98),(R (R Z3202 u46 46) u61 61),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u15 Z318 15),Z2198,Z3803,(R u15 Z318 15)⟩,⟨(R u18 Z894 18),(R u63 Z2399 63),Z4111,(R u18 Z894 18)⟩,⟨(R (R Z1444 u76 76) u91 91),(R Z2805 u114 114),(R (R Z1444 u76 76) u91 91),(R (R Z1444 u76 76) u91 91)⟩,⟨Z1893,Z3337,Z1893,Z1893⟩⟩,⟨⟨(R u65 Z447 65),(R u12 Z2236 12),Z3868,(R u65 Z447 65)⟩,⟨(R u82 Z1011 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4156,(R u82 Z1011 82)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z2959 u123 123) u125 125),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R Z1979 u55 55),Z3489,(R Z1979 u55 55),(R Z1979 u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2083,Z3641,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u29 Z628 29),(R (R Z2328 u111 111) u125 125),Z3916,(R u29 Z628 29)⟩,⟨(R u23 Z1185 23),Z2690,(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨Z1789,(R Z3096 u59 59),Z1789,Z1789⟩⟩,⟨⟨(R u65 Z237 65),(R u110 (R u98 Z2148 98) 110),Z3741,(R u65 Z237 65)⟩,⟨Z777,(R u110 Z2375 110),(R (R Z4044 u27 27) u91 91),Z777⟩,⟨Z1288,(R Z2776 u50 50),Z1288,Z1288⟩,⟨Z1852,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1852,Z1852⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z2220 u123 123),Z3816,(R (R Z347 u79 79) u87 87)⟩,⟨(R u82 Z910 82),(R Z2456 u46 46),Z4124,(R u82 Z910 82)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2881 u55 55),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩,⟨(R Z1903 u97 97),Z3395,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨Z459,Z2250,Z3879,Z459⟩,⟨(R u29 (R u23 Z1037 23) 29),(R (R Z2615 u55 55) u59 59),Z4161,(R u29 (R u23 Z1037 23) 29)⟩,⟨(R u96 Z1649 96),Z2965,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2005 u104 104) u111 111) u119 119),Z3543,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R (R Z2005 u104 104) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2093,Z3683,(R u65 Z117 65)⟩,⟨(R u29 (R u15 Z634 15) 29),(R u110 Z2359 110),Z3951,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u96 Z1223 96),(R Z2697 u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z1795 u97 97),(R (R Z3119 u123 123) u128 128),(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z287,(R u110 (R u98 Z2160 98) 110),Z3761,Z287⟩,⟨(R u15 (R u12 Z782 12) 15),(R u110 Z2379 110),(R (R Z4048 u27 27) u91 91),(R u15 (R u12 Z782 12) 15)⟩,⟨(R u18 Z1306 18),Z2783,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z1874 u33 33),(R u63 Z3269 63),(R Z1874 u33 33),(R Z1874 u33 33)⟩⟩,⟨⟨(R Z403 u104 104),Z2224,Z3830,(R Z403 u104 104)⟩,⟨(R (R Z941 u17 17) u27 27),Z2460,Z4131,(R (R Z941 u17 17) u27 27)⟩,⟨(R u29 Z1507 29),(R (R (R Z2906 u104 104) u119 119) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u110 (R u98 Z1936 98) 110),Z3458,(R u110 (R u98 Z1936 98) 110),(R u110 (R u98 Z1936 98) 110)⟩⟩,⟨⟨Z512,Z2257,Z3883,Z512⟩,⟨(R u18 Z1082 18),(R (R Z2641 u119 119) u123 123),Z4167,(R u18 Z1082 18)⟩,⟨(R u98 Z1736 98),Z2994,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2013,Z3589,Z2013,Z2013⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2109,Z3703,(R u65 Z128 65)⟩,⟨(R Z695 u46 46),(R u110 Z2364 110),Z3957,(R Z695 u46 46)⟩,⟨Z1227,(R (R Z2724 u55 55) u61 61),Z1227,Z1227⟩,⟨(R u34 Z1810 34),Z3177,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨(R u15 Z309 15),(R Z2191 u59 59),Z3765,(R u15 Z309 15)⟩,⟨(R u96 Z817 96),(R u63 (R u15 Z2392 15) 63),Z4105,(R u96 Z817 96)⟩,⟨Z1337,Z2794,Z1337,Z1337⟩,⟨Z1881,Z3318,Z1881,Z1881⟩⟩,⟨⟨(R u1 Z426 1),(R u12 Z2230 12),Z3854,(R u1 Z426 1)⟩,⟨(R u82 Z997 82),Z2499,Z4139,(R u82 Z997 82)⟩,⟨(R u96 Z1538 96),(R (R Z2911 u104 104) u128 128),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u110 (R u98 Z1949 98) 110),Z3464,(R u110 (R u98 Z1949 98) 110),(R u110 (R u98 Z1949 98) 110)⟩⟩,⟨⟨(R u15 Z530 15),(R Z2275 u76 76),Z3896,(R u15 Z530 15)⟩,⟨(R u18 Z1094 18),Z2647,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1752,Z3003,Z1752,Z1752⟩,⟨Z2020,Z3603,Z2020,Z2020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2065,Z3635,(R u65 Z24 65)⟩,⟨(R u29 Z624 29),(R u110 Z2307 110),Z3913,(R u29 Z624 29)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2680,(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨Z1778,Z3071,Z1778,Z1778⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z2119 34),Z3735,(R u65 Z231 65)⟩,⟨(R (R u15 Z748 15) u31 31),(R u110 Z2370 110),(R (R Z4039 u27 27) u91 91),(R (R u15 Z748 15) u31 31)⟩,⟨(R (R Z1259 u17 17) u27 27),(R (R Z2752 u119 119) u125 125),(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩,⟨(R u98 Z1840 98),(R u110 Z3220 110),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z2200,Z3806,(R u23 (R u15 Z320 15) 23)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 (R u15 Z2401 15) 63),Z4112,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u29 Z1455 29),Z2859,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z1894,Z3339,Z1894,Z1894⟩⟩,⟨⟨(R u65 Z449 65),Z2240,Z3873,(R u65 Z449 65)⟩,⟨(R u82 Z1012 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4157,(R u82 Z1012 82)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z2960 u123 123) u125 125),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z1982 u55 55),Z3491,(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2088 u33 33),Z3661,(R u1 Z99 1)⟩,⟨(R u29 (R u15 Z630 15) 29),(R u110 Z2356 110),Z3917,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u23 Z1192 23),Z2691,(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z1790,Z3111,Z1790,Z1790⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2151 98),Z3756,(R u65 Z238 65)⟩,⟨(R u15 (R u12 Z778 12) 15),(R u110 Z2376 110),(R (R Z4045 u27 27) u91 91),(R u15 (R u12 Z778 12) 15)⟩,⟨(R u18 Z1293 18),(R Z2778 u50 50),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1854,(R u63 Z3265 63),Z1854,Z1854⟩⟩,⟨⟨Z353,(R (R Z2221 u111 111) u123 123),Z3823,Z353⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2457 u46 46),Z4127,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2882 u55 55),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩,⟨Z1905,Z3405,Z1905,Z1905⟩⟩,⟨⟨(R u12 Z460 12),Z2252,Z3880,(R u12 Z460 12)⟩,⟨(R u29 (R u23 Z1038 23) 29),(R (R Z2616 u55 55) u59 59),Z4163,(R u29 (R u23 Z1038 23) 29)⟩,⟨(R (R u96 Z1658 96) u128 128),Z2966,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2006 u104 104) u111 111),Z3545,(R (R Z2006 u104 104) u111 111),(R (R Z2006 u104 104) u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2102,Z3684,(R u65 Z118 65)⟩,⟨Z653,(R u110 Z2361 110),Z3952,Z653⟩,⟨Z1224,(R Z2699 u114 114),Z1224,Z1224⟩,⟨(R Z1796 u97 97),(R (R Z3120 u123 123) u128 128),(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨Z288,Z2170,Z3762,Z288⟩,⟨(R u15 (R u12 Z784 12) 15),(R u110 Z2380 110),(R (R Z4049 u27 27) u91 91),(R u15 (R u12 Z784 12) 15)⟩,⟨(R u82 Z1316 82),Z2787,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z1875 u33 33),(R u63 Z3270 63),(R Z1875 u33 33),(R Z1875 u33 33)⟩⟩,⟨⟨(R Z405 u104 104),(R u12 Z2227 12),Z3831,(R Z405 u104 104)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R u110 Z2474 110),Z4132,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R u29 Z1509 29),(R (R Z2907 u119 119) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u98 Z1937 98),Z3460,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z2261,Z3884,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u18 Z1083 18),(R (R Z2642 u119 119) u123 123),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u98 Z1739 98),Z2995,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2015,Z3591,Z2015,Z2015⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z2112 u97 97),Z3716,(R u65 Z129 65)⟩,⟨(R u110 Z717 110),(R u110 Z2365 110),Z3958,(R u110 Z717 110)⟩,⟨(R u96 Z1228 96),(R (R Z2726 u55 55) u61 61),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u98 Z1827 98),(R (R Z3198 u46 46) u61 61),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u23 Z310 23),(R Z2193 u59 59),Z3787,(R u23 Z310 23)⟩,⟨(R u96 Z819 96),(R u63 Z2394 63),Z4108,(R u96 Z819 96)⟩,⟨Z1394,Z2795,Z1394,Z1394⟩,⟨Z1886,Z3325,Z1886,Z1886⟩⟩,⟨⟨Z429,(R u12 Z2232 12),Z3858,Z429⟩,⟨(R u82 Z998 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4140,(R u82 Z998 82)⟩,⟨(R u96 Z1539 96),Z2912,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z1959,Z3465,Z1959,Z1959⟩⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R (R Z2297 u46 46) u61 61),(R (R Z3901 u27 27) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R u82 Z1109 82),Z2652,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1763,Z3004,Z1763,Z1763⟩,⟨Z2021,Z3604,Z2021,Z2021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2076,Z3637,(R u65 Z25 65)⟩,⟨Z625,(R u110 Z2309 110),Z3914,Z625⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2681,(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨Z1779,Z3085,Z1779,Z1779⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z2131 34),Z3738,(R u65 Z232 65)⟩,⟨(R (R u15 Z749 15) u31 31),(R u110 Z2371 110),(R (R Z4040 u27 27) u91 91),(R (R u15 Z749 15) u31 31)⟩,⟨Z1271,Z2753,Z1271,Z1271⟩,⟨(R u98 Z1841 98),Z3221,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z330,(R (R Z2217 u111 111) u123 123),Z3810,Z330⟩,⟨(R u82 Z906 82),(R u63 (R u15 Z2402 15) 63),Z4113,(R u82 Z906 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2876,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩,⟨Z1898,Z3341,Z1898,Z1898⟩⟩,⟨⟨(R u65 Z450 65),(R u12 Z2241 12),Z3874,(R u65 Z450 65)⟩,⟨Z1023,Z2594,Z4158,Z1023⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z2961 u123 123) u125 125),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R Z1983 u55 55),Z3500,(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z2089 u33 33),Z3670,(R u1 Z103 1)⟩,⟨(R u15 Z631 15),(R u110 Z2357 110),(R (R Z3944 u27 27) u91 91),(R u15 Z631 15)⟩,⟨(R Z1208 u32 32),Z2692,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1792,Z3112,Z1792,Z1792⟩⟩,⟨⟨(R u65 Z239 65),(R u110 (R u98 Z2154 98) 110),Z3758,(R u65 Z239 65)⟩,⟨(R u15 Z779 15),(R u110 Z2377 110),(R (R Z4046 u27 27) u91 91),(R u15 Z779 15)⟩,⟨(R u18 Z1296 18),Z2781,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z1866,(R u63 Z3266 63),Z1866,Z1866⟩⟩,⟨⟨Z377,(R (R Z2222 u111 111) u123 123),Z3826,Z377⟩,⟨(R u23 Z924 23),(R Z2458 u46 46),Z4128,(R u23 Z924 23)⟩,⟨Z1500,(R Z2884 u55 55),Z1500,Z1500⟩,⟨(R u34 Z1906 34),Z3451,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R u12 Z471 12),Z2254,Z3881,(R u12 Z471 12)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),(R (R Z2620 u55 55) u59 59),Z4164,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2989 u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R (R Z2008 u104 104) u111 111) u119 119),Z3553,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z2008 u104 104) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2103,Z3686,(R u65 Z125 65)⟩,⟨Z671,(R u110 Z2362 110),Z3955,Z671⟩,⟨(R u96 Z1225 96),Z2700,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1799,(R Z3121 u123 123),Z1799,Z1799⟩⟩,⟨⟨Z300,Z2174,Z3763,Z300⟩,⟨(R u15 Z786 15),(R u63 Z2385 63),Z4103,(R u15 Z786 15)⟩,⟨(R u82 Z1323 82),Z2788,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z1877 u33 33),(R u63 Z3272 63),(R Z1877 u33 33),(R Z1877 u33 33)⟩⟩,⟨⟨(R u1 Z420 1),Z2228,Z3835,(R u1 Z420 1)⟩,⟨Z970,(R (R (R Z2486 u104 104) u111 111) u128 128),Z4136,Z970⟩,⟨(R u29 Z1510 29),(R (R (R Z2909 u104 104) u119 119) u128 128),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u98 Z1938 98),Z3462,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z2266,Z3885,(R u15 (R u12 Z519 12) 15)⟩,⟨(R u18 Z1087 18),(R (R Z2645 u119 119) u123 123),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2997,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2016,Z3595,Z2016,Z2016⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2114 u97 97),Z3719,(R u65 Z130 65)⟩,⟨(R u15 Z735 15),(R u110 Z2367 110),Z3959,(R u15 Z735 15)⟩,⟨Z1235,(R (R Z2747 u119 119) u125 125),Z1235,Z1235⟩,⟨(R u98 Z1828 98),(R (R Z3200 u46 46) u61 61),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R Z2195 u59 59),Z3799,(R u23 (R u15 Z314 15) 23)⟩,⟨(R u96 Z823 96),(R u63 Z2396 63),Z4109,(R u96 Z823 96)⟩,⟨(R u96 Z1433 96),(R Z2802 u114 114),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z1888,Z3327,Z1888,Z1888⟩⟩,⟨⟨(R u65 Z443 65),(R u12 Z2233 12),Z3861,(R u65 Z443 65)⟩,⟨(R u82 Z1000 82),Z2525,Z4154,(R u82 Z1000 82)⟩,⟨(R u96 Z1541 96),(R (R Z2933 u59 59) u61 61),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z1962,Z3467,Z1962,Z1962⟩⟩,⟨⟨Z618,(R (R Z2299 u46 46) u61 61),Z3906,Z618⟩,⟨(R u82 Z1115 82),(R Z2673 u50 50),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1764,Z3007,Z1764,Z1764⟩,⟨Z2028,Z3613,Z2028,Z2028⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2209193 ok2209193)
