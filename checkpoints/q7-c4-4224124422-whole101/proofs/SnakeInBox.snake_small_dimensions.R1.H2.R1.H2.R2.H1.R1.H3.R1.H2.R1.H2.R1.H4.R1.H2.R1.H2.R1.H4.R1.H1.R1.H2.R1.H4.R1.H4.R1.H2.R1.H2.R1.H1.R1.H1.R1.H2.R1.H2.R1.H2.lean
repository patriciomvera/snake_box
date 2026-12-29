import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2335082 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10603749406) (lf 90119) (lf 90119)) (lf 1417261) (lf 114363102478534) (lf 68727597867123)) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 118211661586583) (lf 3211543)) (node (node (lf 6107144219) (lf 133056342933606) (lf 6107144219) (lf 6107144219)) (lf 4094009373) (lf 6376087639) (lf 3293523)) (node (lf 88521357598865) (lf 127007486173319) (lf 1630361895557480490) (lf 3359103))) (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 132505178595533) (lf 8121131113)) (node (node (lf 14161240211) (lf 1876035) (lf 14161240211) (lf 14161240211)) (lf 16443154581) (lf 991305) (lf 3211559)) (node (lf 981871590655615122) (lf 1135012671898681516) (lf 1089997568963535010) (lf 3318163)) (node (lf 1384611) (lf 1044949476249747592) (lf 68727060930605) (lf 117657408552976))) (node (node (node (lf 5033385995) (lf 16241680498) (lf 5033385995) (lf 5033385995)) (lf 132503030849705) (lf 102158438020455122562727954) (lf 139104060407996)) (node (node (lf 47830836371475) (lf 138552290541646) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558569) (lf 990912328639266970) (lf 3391803)) (node (lf 8117414157133615939724) (lf 11806492703664302850080) (lf 1612345848116068390) (lf 3359083)) (node (lf 127005875314855) (lf 129206375243915) (lf 9298226494919463764140) (lf 117657945423896))) (node (node (node (lf 2080514059) (lf 16241770610) (lf 2080514059) (lf 2080514059)) (lf 3557187603) (lf 7852433491) (lf 3195139)) (node (node (lf 118209782145159) (lf 14630715482) (lf 118209782145159) (lf 118209782145159)) (lf 4094058539) (lf 139103053766869) (lf 3293509)) (node (lf 35736342749209) (lf 125358554317000) (lf 66528037642313) (lf 3539315)) (node (lf 11879653513) (lf 14027432139) (lf 1990771) (lf 113260167282716)))) (node (node (node (node (lf 1335431) (lf 10604027934) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 1712209) (lf 68727597867061)) (node (node (lf 3422740499) (lf 12885729344) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 118211594469526) (lf 3408159)) (node (node (lf 50029859659787) (lf 133056611369066) (lf 50029859659787) (lf 50029859659787)) (lf 68723839311925) (lf 6376054815) (lf 3473751)) (node (lf 864779649745649808) (lf 1035945575462789254) (lf 129758144512202) (lf 3473791))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 96768768688294) (lf 132505178595473) (lf 2072701)) (node (node (lf 10182981059645284720658) (lf 16241279043) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11437233557518980268054) (lf 1794139) (lf 3309867)) (node (lf 1286173) (lf 1499311) (lf 860261) (lf 3514795)) (node (lf 1482921) (lf 58829979639883) (lf 139104396091627) (lf 131951059927056))) (node (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (lf 106114751766673) (lf 133605361361107) (lf 8658067577)) (node (node (lf 84023517438318590189256710) (lf 126458199326806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279136281) (lf 120410617757850) (lf 3350935)) (node (lf 18144022454295) (lf 581699) (lf 128108608413863) (lf 3178861)) (node (lf 6715398561535624495238) (lf 129207314768011) (lf 62129454063665) (lf 128653061865496))) (node (node (node (lf 5301854215) (lf 12214362166) (lf 5301854215) (lf 5301854215)) (lf 63225610002451) (lf 7852499029) (lf 3326211)) (node (node (lf 84122774184073) (lf 15704342629) (lf 84122774184073) (lf 84122774184073)) (lf 1414163271698956314) (lf 139103053766813) (lf 3293511)) (node (lf 4362346527) (lf 56630151012359) (lf 108807751488355205353373736) (lf 3252619)) (node (lf 15637749897) (lf 14832771277) (lf 1666395641519816786) (lf 15369207836)))) (node (node (node (node (lf 89070240874630) (lf 131951999451166) (lf 89070240874630) (lf 89070240874630)) (lf 11879686315) (lf 7583965263) (lf 112434676557187076642734132)) (node (node (lf 5570453523) (lf 131954281152576) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 8120885333) (lf 3522847)) (node (node (lf 87421711769747) (lf 16107110512) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138589) (lf 663585) (lf 3359067)) (node (lf 417827) (lf 663625) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 110512261243017) (lf 1876003) (lf 110512261243017) (lf 110512261243017)) (lf 35737416572945) (lf 941365585509941392) (lf 14020102025498824769596)) (node (node (lf 117108525703317) (lf 119860592590926) (lf 117108525703317) (lf 117108525703317)) (lf 1396146124410372118) (lf 12765570287955625001034) (lf 3277107)) (node (lf 86322065875085) (lf 1581121) (lf 1908965) (lf 3309923)) (node (lf 1876149) (lf 99739700883462732043010058) (lf 139104127639725) (lf 85772107743256))) (node (node (node (lf 909820593553113227) (lf 13825851470) (lf 909820593553113227) (lf 909820593553113227)) (lf 132503030800529) (lf 133605092909203) (lf 8658034801)) (node (node (lf 87421443301511) (lf 14362280022) (lf 87421443301511) (lf 87421443301511)) (lf 66524816023577) (lf 8389369947) (lf 3473729)) (node (lf 10805829787) (lf 630857) (lf 1044962122311188646) (lf 3375473)) (node (lf 3825541159) (lf 1679437) (lf 13577380161131920359472) (lf 138548666662936))) (node (node (node (lf 114910844559501) (lf 12214640694) (lf 114910844559501) (lf 114910844559501)) (lf 133602810945683) (lf 14295916693) (lf 3514795)) (node (node (lf 828750302635278484) (lf 16241279077) (lf 828750302635278484) (lf 828750302635278484)) (lf 172626681348122) (lf 995415378645057692) (lf 3244363)) (node (lf 2214830097) (lf 118211393167559) (lf 1049465172316979368) (lf 3187075)) (node (lf 7181000715) (lf 15906480269) (lf 134706483716307) (lf 133051376877596)))) (node (node (node (node (lf 581639) (lf 1425443) (lf 581639) (lf 581639)) (lf 12685025453) (lf 5436448785) (lf 139104664330421)) (node (node (lf 10403111059) (lf 13825065027) (lf 10403111059) (lf 10403111059)) (lf 12416622741) (lf 8120885321) (lf 3260709)) (node (node (lf 120407060603019) (lf 16912449656) (lf 120407060603019) (lf 120407060603019)) (lf 139101174472861) (lf 106993846205060452603936802) (lf 3539291)) (node (lf 1466531) (lf 15638012103) (lf 68726792478797) (lf 100065222246416))) (node (node (node (lf 221195) (lf 15704342563) (lf 221195) (lf 221195)) (lf 11216124826914660876304) (lf 63228026216531) (lf 139104127525053)) (node (node (lf 30238650343447) (lf 128656685744206) (lf 30238650343447) (lf 30238650343447)) (lf 12282290327) (lf 121510733439179) (lf 3424567)) (node (lf 121508719730829) (lf 35737953509409) (lf 57731273482311) (lf 3457383)) (node (lf 56628540137479) (lf 129206509478091) (lf 139104127393965) (lf 100065759117336))) (node (node (node (lf 95118293082253) (lf 1876142) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827363070096) (lf 1089990970819895442) (lf 8657969217)) (node (node (lf 118209782161559) (lf 126458467762266) (lf 118209782161559) (lf 118209782161559)) (lf 106115288604825) (lf 8389369933) (lf 3178821)) (node (lf 1318945) (lf 1876169) (lf 66528037642343) (lf 3359091)) (node (lf 11879653543) (lf 6241787981) (lf 132506990739632) (lf 11678220316))) (node (node (node (lf 936845489248239752) (lf 131953610063926) (lf 936845489248239752) (lf 936845489248239752)) (lf 1089970077883973778) (lf 1098999269653364884) (lf 3244303)) (node (node (lf 1269787) (lf 16912449637) (lf 1269787) (lf 1269787)) (lf 4362575901) (lf 778331) (lf 3490127)) (node (lf 4362346513) (lf 118210990497927) (lf 58830516477995) (lf 3416479)) (node (lf 129204361715851) (lf 5436465227) (lf 134156727894194) (lf 10940039198))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113260301500446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 13960339658) (lf 66528306159701)) (node (node (lf 1543675923) (lf 113262583201856) (lf 1543675923) (lf 1543675923)) (lf 7852171315) (lf 14430126278) (lf 3490077)) (node (node (lf 2080595987) (lf 15436021862) (lf 2080595987) (lf 2080595987)) (lf 8389107757) (lf 6376087631) (lf 3342675)) (node (lf 88521223381137) (lf 127008023044231) (lf 130307900334283) (lf 3383707))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488486540) (lf 114912858316945) (lf 8121131065)) (node (node (lf 14161436819) (lf 15435874371) (lf 14161436819) (lf 14161436819)) (lf 1499191) (lf 598041) (lf 3309863)) (node (lf 981871590655615114) (lf 1581239) (lf 1089999767986790562) (lf 3375457)) (node (lf 1417379) (lf 1663051) (lf 110016382146554406048989228) (lf 119856431841296))) (node (node (node (lf 5033517067) (lf 983075) (lf 5033517067) (lf 5033517067)) (lf 106114751783057) (lf 120410953392339) (lf 1139544861982818492)) (node (node (lf 30238650327047) (lf 119861129461846) (lf 30238650327047) (lf 30238650327047)) (lf 35737953558553) (lf 120960977617050) (lf 3440955)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 1612345298024710182) (lf 3391851)) (node (lf 127004935774343) (lf 129207314800843) (lf 9298240007367613317292) (lf 119856968712216))) (node (node (node (lf 2080514055) (lf 1425528) (lf 2080514055) (lf 2080514055)) (lf 7717953587) (lf 761941) (lf 3227907)) (node (node (lf 6715326495144419672198) (lf 138553095848026) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094058523) (lf 121510733455517) (lf 3342661)) (node (lf 2214846489) (lf 1630279) (lf 66528037642281) (lf 3277173)) (node (lf 15637815465) (lf 14832738507) (lf 64329148555315) (lf 117658213859356)))) (node (node (node (node (lf 1204363) (lf 15369224222) (lf 1204363) (lf 1204363)) (lf 3288702989) (lf 5436465229) (lf 66528305913909)) (node (node (lf 5570224147) (lf 15369502784) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 14430027926) (lf 3440927)) (node (node (lf 6107160603) (lf 15704457322) (lf 6107160603) (lf 6107160603)) (lf 35738221912093) (lf 6375989279) (lf 3490135)) (node (lf 864779649745617040) (lf 1646665) (lf 129758144512170) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 14362632278) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 132505178579089) (lf 68727329366077)) (node (node (lf 86321931657363) (lf 983107) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828646) (lf 51133398278219) (lf 3211569)) (node (lf 51131384569883) (lf 1499295) (lf 893029) (lf 3539297)) (node (lf 1876137) (lf 50033081278475) (lf 132507057873101) (lf 133050571571216))) (node (node (node (lf 11476885643) (lf 12215238710) (lf 11476885643) (lf 11476885643)) (lf 132504104607917) (lf 120410819158163) (lf 8658067569)) (node (node (lf 84023517546404981246148614) (lf 128657222615126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 35737953542169) (lf 1810525) (lf 3375425)) (node (lf 2214846491) (lf 614467) (lf 127008828350631) (lf 3244397)) (node (lf 8486322021408760414342) (lf 981897982156300426) (lf 13577380161132188991568) (lf 131951596797976))) (node (node (node (lf 1216014781417340934) (lf 113261912113206) (lf 1216014781417340934) (lf 1216014781417340934)) (lf 7717937171) (lf 7852433429) (lf 3350935)) (node (node (lf 101715094462613) (lf 15705350250) (lf 101715094462613) (lf 101715094462613)) (lf 172627352502314) (lf 139103053717661) (lf 3342663)) (node (lf 35736342732825) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3375481)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 1666395641519816754) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 133051511095326) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 5436465169) (lf 139104664576213)) (node (node (lf 10403094675) (lf 133053792796736) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 712777) (lf 3178789)) (node (node (lf 87421711769739) (lf 138554572243056) (lf 87421711769739) (lf 87421711769739)) (lf 139101174472885) (lf 12987084340327048937504) (lf 3391835)) (node (lf 811043) (lf 7047094345) (lf 68727060930667) (lf 86871082516496))) (node (node (node (lf 900812294115631238) (lf 1876131) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446953) (lf 1080978823225868432) (lf 14020102025498287898684)) (node (node (lf 954862087519248530) (lf 13825253454) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107957927) (lf 12765570287955625000986) (lf 3391797)) (node (lf 103914386137229) (lf 35738222010417) (lf 1941733) (lf 3342691)) (node (lf 1026919682631073954) (lf 99740291179273090748661770) (lf 130307900154029) (lf 86871619387416))) (node (node (node (lf 86321394720907) (lf 14362722390) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607889) (lf 133605361344659) (lf 1056889)) (node (node (lf 100615985504407) (lf 138552827412566) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719513) (lf 6241869853) (lf 3506497)) (node (lf 10805829783) (lf 11953940565911115726914) (lf 127558852591782) (lf 3408241)) (node (lf 7046766631) (lf 5436448843) (lf 132507057856721) (lf 86871887822876))) (node (node (node (lf 114910844690577) (lf 15369420854) (lf 114910844690577) (lf 114910844690577)) (lf 133602945163411) (lf 16443482325) (lf 3547567)) (node (node (lf 828746454143238280) (lf 16242221170) (lf 828746454143238280) (lf 828746454143238280)) (lf 1548349) (lf 1135028616763703452) (lf 3342667)) (node (lf 4362346525) (lf 127007486189767) (lf 1080992018976014504) (lf 3219847)) (node (lf 10994736873683535806474) (lf 8707854109071898132620) (lf 134706483716275) (lf 10469965852)))) (node (node (node (node (lf 2617434119) (lf 1425571) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 7583965257) (lf 1135041812513980596)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 16443187381) (lf 8120885273) (lf 3309861)) (node (lf 120407194820755) (lf 139100905971869) (lf 106994141370980030466244642) (lf 3244381)) (node (lf 1859747) (lf 13490512009) (lf 68726792478765) (lf 105562780467216))) (node (node (node (lf 352267) (lf 16107044899) (lf 352267) (lf 352267)) (lf 97318524526737) (lf 63228026183699) (lf 139104597410012)) (node (node (lf 47830836387863) (lf 131955220676686) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 121510733373595) (lf 3506487)) (node (lf 6936696433977169445004) (lf 11806492703664571351088) (lf 57731273482279) (lf 3178857)) (node (lf 10846928731713944436742) (lf 113813212455051) (lf 9298240007368016167116) (lf 105563317338136))) (node (node (node (lf 112710479126669) (lf 15436464230) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 1744981) (lf 1056833)) (node (node (lf 118208171532435) (lf 128657491050586) (lf 118208171532435) (lf 118208171532435)) (lf 864792845495992488) (lf 6241755165) (lf 3195205)) (node (lf 18144022470681) (lf 1745101) (lf 62129454243913) (lf 3391859)) (node (lf 12416524455) (lf 7315529805) (lf 132506990543024) (lf 100066027552796))) (node (node (node (lf 936845490254913676) (lf 133053121708086) (lf 936845490254913676) (lf 936845490254913676)) (lf 1089971177395601554) (lf 1761367) (lf 3326223)) (node (node (lf 17044376608787) (lf 16913309820) (lf 17044376608787) (lf 17044376608787)) (lf 8389140541) (lf 778327) (lf 3211601)) (node (lf 88521357631641) (lf 127007083520135) (lf 1630362445917470794) (lf 3473789)) (node (lf 783720904639398026) (lf 5302214727) (lf 134156727763122) (lf 11678236702))))) (node (node (node (node (node (lf 1138823) (lf 117658348077086) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 13960339654) (lf 66528306159669)) (node (node (lf 5570207763) (lf 117660629778496) (lf 5570207763) (lf 5570207763)) (lf 4094107701) (lf 118211594469526) (lf 3522845)) (node (node (lf 50029859659795) (lf 138553901154406) (lf 50029859659795) (lf 50029859659795)) (lf 8389107741) (lf 6376087583) (lf 3408215)) (node (lf 106113677893785) (lf 963883583378350214) (lf 130307900137643) (lf 3408255))) (node (node (node (lf 11208417415) (lf 13825064995) (lf 11208417415) (lf 11208417415)) (lf 11879702699) (lf 132505178595529) (lf 8121032761)) (node (node (lf 7748434236364146507923) (lf 15704342595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772796967) (lf 991257) (lf 3326247)) (node (lf 981870491076804746) (lf 1581231) (lf 1876069) (lf 3408225)) (node (lf 1482915) (lf 50033081294923) (lf 110016824868412175078228012) (lf 15369109520))) (node (node (node (lf 10403029131) (lf 1335416) (lf 10403029131) (lf 10403029131)) (lf 132504104607919) (lf 133605092925651) (lf 1056863)) (node (node (lf 47830836371463) (lf 14362124374) (lf 47830836371463) (lf 47830836371463)) (lf 66524816023607) (lf 120960977551514) (lf 3506491)) (node (lf 8117414157133615890572) (lf 12953460897) (lf 128108608643271) (lf 3457387)) (node (lf 127005875364007) (lf 120410416439435) (lf 1974385) (lf 15369175064))) (node (node (node (lf 5301854225) (lf 16912859260) (lf 5301854225) (lf 5301854225)) (lf 3691405331) (lf 958549) (lf 3260675)) (node (node (lf 7896026205551422750854) (lf 15435874405) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4093992987) (lf 139103053766861) (lf 3162439)) (node (lf 35736342749201) (lf 56630151028807) (lf 108807456308923179341512744) (lf 3309941)) (node (lf 12416524425) (lf 15906480331) (lf 64329148424243) (lf 119857237147676)))) (node (node (node (node (lf 1335435) (lf 126454441230366) (lf 1335435) (lf 1335435)) (lf 7315267629) (lf 62127843434573) (lf 112434528969722038816768052)) (node (node (lf 3422773267) (lf 126456722931776) (lf 3422773267) (lf 3422773267)) (lf 93091568025198314593337364) (lf 118211594469526) (lf 3473695)) (node (node (lf 6107127827) (lf 138554169589866) (lf 6107127827) (lf 6107127827)) (lf 68723839311917) (lf 761937) (lf 3539287)) (node (lf 319523) (lf 598087) (lf 129758144315562) (lf 3539327))) (node (node (node (lf 92919001391241) (lf 14630469667) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 132505178546321) (lf 14020102025498824900700)) (node (node (lf 117108257235091) (lf 16912449603) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501828630) (lf 51133398278171) (lf 3244337)) (node (lf 85837127663781805736280084) (lf 1433759) (lf 958565) (lf 3162467)) (node (lf 1482925) (lf 58829174300683) (lf 132507057873069) (lf 9664659472))) (node (node (node (lf 13624369291) (lf 12886327360) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 133605361377491) (lf 1056893)) (node (node (lf 87421443301523) (lf 131955757547606) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023605) (lf 6241869909) (lf 3408193)) (node (lf 2080595991) (lf 680003) (lf 127558852821190) (lf 3309933)) (node (lf 1384489) (lf 1053955576194228362) (lf 13577380161132188991536) (lf 133051108442136))) (node (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 92487031301390908245950482) (lf 14832804051) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 16107044965) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 172627352502298) (lf 139103053652125) (lf 3162443)) (node (lf 2214830105) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3424633)) (node (lf 1400875) (lf 14027432077) (lf 1666395641519685682) (lf 128653330300956)))) (node (node (node (node (lf 188423) (lf 10604183582) (lf 188423) (lf 188423)) (lf 11611234445) (lf 62127843434513) (lf 139104664576181)) (node (node (lf 12013707411) (lf 12885884992) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 991319) (lf 3195173)) (node (node (lf 120407194837147) (lf 16241328242) (lf 120407194837147) (lf 120407194837147)) (lf 106115557073053) (lf 1859683) (lf 3440987)) (node (lf 1368227) (lf 860233) (lf 62129722712141) (lf 10939924496))) (node (node (node (lf 1138699) (lf 15435874339) (lf 1138699) (lf 1138699)) (lf 62126769446929) (lf 1728595) (lf 139104664527069)) (node (node (lf 1237015) (lf 15369617486) (lf 1237015) (lf 1237015)) (lf 12282388631) (lf 12765570287955624935450) (lf 3359031)) (node (lf 121506572181645) (lf 35738222010401) (lf 2007269) (lf 3359079)) (node (lf 1368103) (lf 99740291233316286277107722) (lf 139104396091597) (lf 10939990040))) (node (node (node (lf 95117487743115) (lf 14631157850) (lf 95117487743115) (lf 95117487743115)) (lf 7084346957107568115856) (lf 981902380739747986) (lf 8658034753)) (node (node (lf 118208171548823) (lf 14630559834) (lf 118208171548823) (lf 118208171548823)) (lf 101717107875993) (lf 68725718605853) (lf 3522881)) (node (lf 10671579287) (lf 1679561) (lf 127008761233574) (lf 3457393)) (node (lf 3825606697) (lf 6241755211) (lf 132507057660081) (lf 10469269532))) (node (node (node (lf 792721505079361672) (lf 126456051843126) (lf 792721505079361672) (lf 792721505079361672)) (lf 819754100241744018) (lf 14832803989) (lf 3383707)) (node (node (lf 828750302635278472) (lf 983141) (lf 828750302635278472) (lf 828750302635278472)) (lf 4362575925) (lf 1135028616763637916) (lf 3359055)) (node (lf 2214797329) (lf 113812943986823) (lf 1925227) (lf 3375485)) (node (lf 129204361732267) (lf 1695823) (lf 134706483585203) (lf 138548935098396)))) (node (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 7583965201) (lf 1103514964915290292)) (node (node (lf 14161207443) (lf 14630469699) (lf 14161207443) (lf 14161207443)) (lf 12685058197) (lf 991317) (lf 3326245)) (node (lf 120407194820747) (lf 139100905906333) (lf 133606435250403) (lf 3293533)) (node (lf 434221) (lf 15638077641) (lf 59930564993069) (lf 9664225296))) (node (node (node (lf 614411) (lf 16107462768) (lf 614411) (lf 614411)) (lf 132503030849709) (lf 102157552558725185994768402) (lf 139104597409980)) (node (node (lf 47832447000599) (lf 133054732320846) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558581) (lf 120410684874907) (lf 3522871)) (node (lf 8117288054694580748428) (lf 11806492703664571351072) (lf 1612345848116297798) (lf 3309929)) (node (lf 10847144904496058220550) (lf 129207314784459) (lf 9298240007368016167084) (lf 10201096216))) (node (node (node (lf 918828891648401546) (lf 15704899690) (lf 918828891648401546) (lf 918828891648401546)) (lf 3691421747) (lf 696403) (lf 3162371)) (node (node (lf 118209782145171) (lf 131956025983066) (lf 118209782145171) (lf 118209782145171)) (lf 864792845495992472) (lf 8389369885) (lf 3227973)) (node (lf 35736342749213) (lf 1876173) (lf 66527500755017) (lf 3424627)) (node (lf 15637749927) (lf 5436448781) (lf 132506722107568) (lf 105563585773596))) (node (node (node (lf 936845490254913672) (lf 12214796342) (lf 936845490254913672) (lf 936845490254913672)) (lf 1482805) (lf 5839151127) (lf 3277077)) (node (node (lf 2080612379) (lf 128658296356966) (lf 2080612379) (lf 2080612379)) (lf 4094074909) (lf 778319) (lf 3162451)) (node (lf 88521357631633) (lf 127008023109831) (lf 1630362445917470762) (lf 3506557)) (node (lf 1053936882281627786) (lf 12322848423588720623686) (lf 133605831098546) (lf 100066161770526))))) (node (node (node (node (node (lf 1204359) (lf 119857371365406) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 13893189830) (lf 68727597867093)) (node (node (lf 1812127763) (lf 119859653066816) (lf 1812127763) (lf 1812127763)) (lf 3825639445) (lf 14430126230) (lf 3359007)) (node (node (lf 2080595979) (lf 131957099724906) (lf 2080595979) (lf 2080595979)) (lf 35738221977629) (lf 6376054863) (lf 3424599)) (node (lf 106113677861009) (lf 1035941177416278150) (lf 129207851638955) (lf 3441023))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 114912858284177) (lf 13872528070710125199416)) (node (node (lf 46732801122323) (lf 16107044931) (lf 46732801122323) (lf 46732801122323)) (lf 31339772796951) (lf 12691900401952093700120) (lf 3244331)) (node (lf 981871590588432522) (lf 1581215) (lf 827491) (lf 3490145)) (node (lf 1417385) (lf 58829174317131) (lf 110016824881924623227781164) (lf 126453501706256))) (node (node (node (lf 11476770955) (lf 16912449571) (lf 11476770955) (lf 11476770955)) (lf 132503030849681) (lf 118211795902611) (lf 25636634718)) (node (node (lf 47832447049751) (lf 15369683030) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 990912328639266970) (lf 3522875)) (node (lf 1302559) (lf 869298094524989600) (lf 128108608643239) (lf 3506539)) (node (lf 127005338427527) (lf 129206509461643) (lf 62129722499121) (lf 126454038577176))) (node (node (node (lf 5301854219) (lf 105565330604086) (lf 5301854219) (lf 5301854219)) (lf 7717969971) (lf 696341) (lf 3293443)) (node (node (lf 3825410069) (lf 15436914790) (lf 3825410069) (lf 3825410069)) (lf 3422904347) (lf 121510733389981) (lf 3211591)) (node (lf 2214846481) (lf 56630687948871) (lf 108807751456828358694338600) (lf 3342709)) (node (lf 15637881001) (lf 13758980237) (lf 63228563054643) (lf 10469810204)))) (node (node (node (node (lf 1335443) (lf 128653464518686) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 5436465225) (lf 112434676543674628493180980)) (node (node (lf 5570256915) (lf 128655746220096) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 712789) (lf 3490079)) (node (node (lf 6107127819) (lf 133057014022256) (lf 6107127819) (lf 6107127819)) (lf 68723839311901) (lf 761889) (lf 3211609)) (node (lf 352291) (lf 7047028807) (lf 129207784521898) (lf 83572547584016))) (node (node (node (lf 110511187435657) (lf 14631067738) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 1080978823360118984) (lf 14020102025498824900668)) (node (node (lf 99516339658901) (lf 117661569302606) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501730326) (lf 51133398212635) (lf 3162419)) (node (lf 85837127663781805736280076) (lf 105565331505310) (lf 1876195) (lf 3228003)) (node (lf 1876141) (lf 58829979607051) (lf 139104127639757) (lf 138548129792016))) (node (node (node (lf 13624500363) (lf 1425475) (lf 13624500363) (lf 13624500363)) (lf 106114751733905) (lf 120410953375891) (lf 8658067521)) (node (node (lf 118207768879251) (lf 133055269191766) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023593) (lf 6241869901) (lf 3440961)) (node (lf 10551960966121102983190) (lf 811075) (lf 127558852821158) (lf 3285391)) (node (lf 3288670247) (lf 1053962173263995018) (lf 13577380161132188794928) (lf 10201530392))) (node (node (node (lf 114908697043081) (lf 119858981978166) (lf 114908697043081) (lf 114908697043081)) (lf 133602945179827) (lf 16443416787) (lf 3482023)) (node (node (lf 720660063086346376) (lf 16108003440) (lf 720660063086346376) (lf 720660063086346376)) (lf 172627352436762) (lf 1135028616763703500) (lf 3195211)) (node (lf 35736342732817) (lf 98531217821732469624815622) (lf 132506789159081) (lf 3449251)) (node (lf 7181017131) (lf 15906611405) (lf 1666395090623021106) (lf 131951865233436)))) (node (node (node (node (lf 319495) (lf 138549069316126) (lf 319495) (lf 319495)) (lf 15906218155) (lf 7583965261) (lf 134706483601589)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 12685090997) (lf 712729) (lf 3227941)) (node (node (lf 120407060603027) (lf 138554706460786) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472877) (lf 63229100089443) (lf 3490139)) (node (lf 1400995) (lf 14027399367) (lf 62129722712109) (lf 11678122000))) (node (node (node (lf 106507) (lf 15436374118) (lf 106507) (lf 106507)) (lf 11215908654132547092496) (lf 63228026200147) (lf 139104664395965)) (node (node (lf 17044108140563) (lf 126457662455886) (lf 17044108140563) (lf 17044108140563)) (lf 100617327796375) (lf 12765570287405265141786) (lf 3408183)) (node (lf 121508719730837) (lf 35738221944865) (lf 1892455) (lf 3424615)) (node (lf 56628540153895) (lf 120410416455883) (lf 139104396091565) (lf 11678187544))) (node (node (node (lf 112709673787531) (lf 1425509) (lf 112709673787531) (lf 112709673787531)) (lf 8855301943827497320616) (lf 1089988771796639890) (lf 1056881)) (node (node (lf 118207768879239) (lf 15369715802) (lf 118207768879239) (lf 118207768879239)) (lf 106115288703129) (lf 8389369941) (lf 3547567)) (node (lf 87971601793174) (lf 1745097) (lf 1908841) (lf 3482023)) (node (lf 7046832169) (lf 7315497035) (lf 132506990739664) (lf 10940022812))) (node (node (node (lf 936836693155217544) (lf 128655075131446) (lf 936836693155217544) (lf 936836693155217544)) (lf 1089971177462849698) (lf 16443416725) (lf 3211535)) (node (node (lf 828750302635262088) (lf 1876088) (lf 828750302635262088) (lf 828750302635262088)) (lf 4362575917) (lf 1135028616360984732) (lf 3457359)) (node (lf 4362346521) (lf 127008023060679) (lf 59930565173323) (lf 3391869)) (node (lf 129204227498123) (lf 44535523139655) (lf 134156727894226) (lf 10603487262)))) (node (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 101553901283135817486237712) (lf 1135041811574325428)) (node (node (lf 12013756563) (lf 827459) (lf 12013756563) (lf 12013756563)) (lf 16443220149) (lf 696345) (lf 3162407)) (node (lf 711654513434574986) (lf 864795044384964764) (lf 1053968771944571042) (lf 3342685)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 68727060930637) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 16241279011) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 102158438002440724053245970) (lf 139104597278908)) (node (node (lf 30238650327059) (lf 13825409102) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136309) (lf 120960977617098) (lf 3359035)) (node (lf 8117414157133615939732) (lf 11806492703664571285536) (lf 1612345848116297766) (lf 3342697)) (node (lf 127005338443943) (lf 120410282221707) (lf 8855504637150434525356) (lf 113259898847256))) (node (node (node (lf 918828892453707914) (lf 16107552880) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610018867) (lf 6241820755) (lf 3187075)) (node (node (lf 118208171532423) (lf 133055537627226) (lf 118208171532423) (lf 118208171532423)) (lf 864792845495894168) (lf 105181121517887267174711324) (lf 3260741)) (node (lf 2214846493) (lf 1876181) (lf 66527500754985) (lf 3506547)) (node (lf 12416589993) (lf 7315628109) (lf 1085497268139327664) (lf 10469531676))) (node (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825639475) (lf 12617996332616565440534) (lf 3162391)) (node (node (lf 50029859676187) (lf 131956831289446) (lf 50029859676187) (lf 50029859676187)) (lf 8389107765) (lf 778271) (lf 3277139)) (node (lf 106113677910173) (lf 118211393151111) (lf 1630362445917274154) (lf 3539325)) (node (lf 1053937981793255562) (lf 114912858300615) (lf 2007157) (lf 105563719991326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169248dc44d0905 0x8d4426491d8a56 0x13f41fe491f8f2e 0x14fa491c4111243) (w 0x100a492c18d0326 0xe5c20149278812 0x1e0c39a4929880e 0x1a1e3c186869257)) (q (w 0x24be0a7892d8d96 0x1f2a498c7830d95 0x53a499c911094a 0x13e40b489358216) (w 0x100a49bc8e1102a 0x19cc36a49398846 0x1db63b7876c8dab 0x8d41a0493b8d9e))) (q (q (w 0x24fe28e854c927b 0x191a4a0c6870e45 0x1e024a1c6750f02 0x251632387230f06) (w 0x1a6a4a3c7830d7d 0xd4c0cf86e10e42 0x252e33787389293 0xf0c25f494d8a86)) (q (w 0x25461b18406929f 0x15ca4a9c481080d 0xdfc203495583ba 0xd841dd801092af) (w 0x10124acc37106fe 0x1e0c3a8495b87c2 0x108c213836092bb 0x25861dd836092bf)))) (q (q (q (w 0x1d2a4b1c6730d21 0xd4c2d286dd0ed2 0x259620484048b4b 0x1e323c5c78b0c8d) (w 0x259e34886470ce6 0x1f924b4c2f90fdd 0x122a4b5c33d05f2 0x13fc403496d81ae)) (q (w 0x18942e8496f89f2 0x1b2c3a8834112e3 0x1a4c3b886ae92e7 0xaaa357c19f04da) (w 0xbec19d4975858a 0x25e614d861e92ef 0x192430482ff0c5d 0x25f61cb848a92f7))) (q (q (w 0x25762e5895d0e69 0xe5c1c3842106c1 0x2606147827492ff 0xbac4c1c9470d95) (w 0x19340b482fb067a 0x261e2d485d6930b 0x16224c4c1c50a9d 0xb5c0d9498b8b52)) (q (w 0x1ddc3bc8724931b 0xc9c19287fa931f 0x264e41580109323 0x3ba4cac6750ee9) (w 0x1ca4393499781aa 0x1bda4ccc6d30e4f 0x1ca437c46f78eae 0x19b633686b88df3))))) (q (q (q (q (w 0x1b3235cc9410a25 0x201a4a0c7770ef2 0x464008499b8a02 0x1e0c388499d822e) (w 0x1b124d0c723133f 0x1de436049a38ce2 0x1c5a4d2c6890d83 0x20bc00849a39346)) (q (w 0x269e4248010905f 0x1a624d4c8230021 0x2a40cf867d0e9e 0x19f61be84008153) (w 0x26324d5c7870c8d 0xf14441498d85b2 0x13941db84c4935b 0x14d418f863c935f))) (q (q (w 0x26c60d781b10a66 0x4824d9c4fb1109 0x22ba090c1230016 0x2012091c8030a12) (w 0x48e091850b0a0e 0x42419c8330021 0x1ad24dac11b023a 0x26e636589b78f06)) (q (w 0x1aea4ddc25b05d9 0x1aee34782af0ce2 0x1a2c383c76f0e0d 0x26fe336868a937b) (w 0x234240fc81f0021 0x2706442886d058a 0x21f24e1c4e506c1 0x1dda4e2c86d092a)))) (q (q (q (w 0x19c434749c78ef2 0x231c41581b28ce3 0x20ae36c83528d1f 0x272629985350c79) (w 0x212647d88490365 0x19ae0cf866b0d39 0x1a7629785350bf1 0x162a4e5c09f0021)) (q (w 0x1e0c37a49cd8a3a 0x273e3bc87128deb 0x10124e8c37d0809 0x16d42ed49d386e2) (w 0x196c329889493ab 0x6fc2b6855293af 0x11d409b80b293b3 0x142c3fd49db853a))) (q (q (w 0x266c402450b90a2 0x142428288c29337 0xf1425f499b9336 0xbec17c87f493bb) (w 0xcfc498878093bf 0xbe43f849318c8e 0x278e2ac854093c3 0x424f2c81b0021)) (q (w 0x13fc4024827904e 0x13fc40649e789f6 0x27ae28b880e93d3 0x27be27f89ed9026) (w 0x1fe24f8c4ff1015 0x14d42fb49f389fe 0x111c24349f58a5e 0x7640ee85dc93ef)))))) (q (q (q (q (q (w 0x17641ce857093f3 0x194c48849fb8bb6 0x19bc3aa49fd8cae 0x280624a886293ff) (w 0x15ac1d04a0390a6 0x87c2c64a05884a 0xfac2e14a078426 0xd6c2194a098a66)) (q (w 0x1e0c3a04a0b86ae 0xb7c0d482dc8e83 0xb7e3b7875c85bb 0x11c03a46c38d86) (w 0x28363c187588ebb 0xb6a507c37f0809 0xcf2508c1a7035a 0x1dd2509c6311282))) (q (q (w 0x1d423a0c57b0e82 0x1de435b4a15941a 0x26543ac4a178eb6 0xc142f586310eb3) (w 0xe824cac64504ce 0x36c0084a1983ce 0x14cc2e04a1b81be 0x287e4c182ec943b)) (q (w 0x1dc432e4a21867a 0x67c00186931447 0x289e3008814944b 0x223a3adc7790eb5) (w 0x205a514c90b058a 0x19740014a27944e 0xe5c1c4465d8cbe 0x1d4e4e387528cbf)))) (q (q (q (w 0x17b2515c0270809 0x197c2014a2d8c02 0xb143e7465f880e 0xb144264a2f8586) (w 0xedc2034a319096 0x28d621283609467 0x18ca339c6730d8d 0xf0c4ab46c78b22)) (q (w 0x66c2978520946f 0x28e617d88828a43 0xbb451dc9470ee9 0x28fe1e38406947b) (w 0x2906025804d0b1d 0x101a521ca3d0c61 0xe742184a458786 0xd02523c5d90bb6))) (q (q (w 0x16a42c54a49858a 0x19be33786d09497 0x1b4627e84ff1005 0x18ea526c96f0786) (w 0xbe45104a4f8bfe 0x19bc3aa4a218c8a 0x29462d4863a8cdf 0x1eca510c2671441)) (q (w 0xb143ff4a5389fe 0x295e27f87fc94ab 0x17a252cc2670bdd 0x13844e14a5b8c42) (w 0x4252ec4bf1387 0x33c24249f393e6 0x17a42c88a4e94bf 0x298627f87fa949f))))) (q (q (q (q (w 0x270a531c5ff0c7d 0x13fc4074a6586e2 0x1d163ab874494cf 0x29a6320829f0c75) (w 0x18ea535c26705d9 0x1de43a14a6d8b22 0x29be23784568e87 0x16fa538c4250809)) (q (w 0x19cc1754a738baa 0x29de2b585d694eb 0x190253cc5910bad 0x1dc437e4a7b88e6) (w 0x1bb253ec6d90dfb 0xec436c86ed8ee2 0x18044604a7f86a6 0x2a0e1e184c89503))) (q (q (w 0x18ca49ec6451279 0xb2444a4a858b26 0x2a261b8848a950f 0x173a545c44d0991) (w 0x1dbc39b4a8d8b26 0x2a461be8406951f 0x1002549c3050fb9 0x13e44434a9586e2)) (q (w 0x13f44d68886952f 0x6b412c49ad89f2 0x2a6e24589b29533 0x175c2ed81e30ae1) (w 0x2a7e1bf848c953b 0x110c22789590915 0x220c24388231116 0x256654b89b309fa)))) (q (q (q (w 0xfa4243846d06c1 0x100c550c371098a 0x220c3ff837f136a 0x13e427e84ff110e) (w 0x222c4ac8a9b1366 0x26b44a949599046 0x13fc3ff88231436 0x13244ac84fd1106)) (q (w 0x1ffc50d89ad023a 0x208e4ac882309fe 0x25664468517111d 0x15ea4d6c3ff0905) (w 0x13420149b5949e 0x208e4118a96949f 0x1d0632287410c65 0x26ca54bc7450afd))) (q (q (w 0x1ed400848239046 0x19d43ba86328f6b 0xc51186d88ceb 0x99451246d986a6) (w 0xa7c30f426584ba 0x68400846378c6e 0x26ce17986408343 0x141e428850710a5)) (q (w 0x1406429850110a9 0x214228fc52f0a3d 0x196c44b4a2389fa 0xd6c27a4a9b8c9a) (w 0x113424344f389e6 0x13941de84c49547 0x2a9e23985f6954b 0x1002554c4490986))))))) (q (q (q (q (q (q (w 0xf8c2614aab8786 0x152c2904aad8992 0x2abe3bc86888a97 0x12c4558c9cf0f09) (w 0x19342688ab38c8e 0xeac36c4ab589f2 0xe5c2a943ab874a 0x14742fb4ab7873a)) (q (w 0x2aee4d282ee9573 0x130c25f804d0799 0x17061f785c0957b 0x2afe2c082e70bdd) (w 0x1c4625886750e21 0x15ea560c48108f1 0x2abc3894ac38b26 0x42c25a89350e27))) (q (q (w 0x1e263c48646955f 0x1ce639c87578eae 0x17742eb821b0b81 0x1c5c394878a8b83) (w 0x2b1e07e814e958b 0x2b261b084430795 0x12d2246c37d0919 0xe8c2014acb89a2)) (q (w 0x17a4394875e959b 0x7940194acf8e2e 0x19a436486f283cb 0x1622379c0030766) (w 0x2b4e1dc8ad18b5e 0x156e2ad841b0b95 0x185c0d985ad0ae5 0x2b5e4df82ac95ab)))) (q (q (q (w 0x14256cc4110b95 0x15b42a74adb80a6 0x1eda56fc1c115bb 0x50c3ec4ae182c6) (w 0x18b431784d505e6 0x2b964b3893495c7 0x1e12573c7850c8d 0x191c3c2c7770ef2)) (q (w 0x1344575c62d15d3 0x2bb62ff861310ca 0x1eda371c6e306a5 0x1dd43174aef81e2) (w 0x170c0e18adc95e3 0xa42a741c38366 0x70c0d38ad50a9a 0x14742fb86170c26))) (q (q (w 0x259c0a74add86b6 0x156439c853c92cf 0x3643db4af390be 0x218c252848715eb) (w 0x164427c8aec95ef 0x25064a0863295db 0x2be617d8177067a 0x172a57dc9911099)) (q (w 0x1cd43c18751124e 0x164442f85590a7a 0x1024289473590b6 0x1ad43c184030e46) (w 0x21345188169055a 0x94c01946b59096 0x13cc0c280f7068e 0x6a4149829108f2))))) (q (q (q (q (w 0x134435a898d04ea 0x1cd42d485ad10ca 0x12943db80d50ff6 0x121c1b180b50136) (w 0x17dc28a84f90906 0x218c57685fb04b6 0x215457b881b10b2 0x1cd64ae853c8d6b)) (q (w 0x101a493c2fb1099 0x1cd21c4c6b50712 0x1c2a35ac5590822 0xbec33a470b8e52) (w 0x2644323884d0f02 0x191c3c286328ceb 0x1e06579885a8e6b 0xe241c384831405))) (q (q (w 0x1e5c03287fa8713 0x2576339878c8f0b 0x18ca4c6c64705e2 0x96c18282ed1476) (w 0x206c4ce87d901f2 0x138423988650bf6 0xe2426484bf0996 0xf1c00843898b22)) (q (w 0x120c24383870136 0x206c2fe8a03133b 0x1af21c4c3890b06 0xab43c686bd8dae) (w 0x9c2434a3b8c8e 0x10242004aed8906 0x2bde5768a0295e7 0xaec31343898712)))) (q (q (q (w 0x2bfe4c8892695fb 0x2142580c323124d 0x254429e4b038806 0x6cc56f827492a3) (w 0x2b7e28e82170b86 0x212a582c0d50ff5 0xadc0e44b078562 0xade28e8ad50a9e)) (q (w 0x153c15a81b5160d 0xadc0d385c30ada 0x2b8c3bb87790d6e 0x2b7c2c78049009a) (w 0x121c05a809b0022 0x216456e835b0b22 0x11dc30b85ff1036 0x21942fe825b08e6))) (q (q (w 0xe2428e85f70c26 0x2b5635e82b0856f 0xade42a82b71405 0x2aa425f804d1395) (w 0x17dc2fe8473056e 0x206c1c4851d15ba 0x195c42f42b790b2 0x16a432688648713)) (q (w 0xade15b83898712 0x272e57683870905 0x192c2fb85ff15d5 0xd8c2414add90ca) (w 0x214443186b515bf 0x216c42f864b0806 0xd9c35a886295c7 0x2b8c429840310a2)))))) (q (q (q (q (q (w 0x145442d885f0c96 0xfac1f2859115ba 0x134427c85ab10be 0xadc1b085af10ca) (w 0x10442e746b590b2 0x2b8e547853c95bb 0xf9435a84bf10a9 0x216415b836107de)) (q (w 0x17f414a861e8d6b 0x2c2628e8b078bee 0xadc1b085af0d6a 0x268428942b790b2) (w 0x42c0b484b30d6b 0xc8c3fd884d1343 0x100a585c4f90656 0x1d5c3aa4b0d87d6))) (q (q (w 0x10443abc5cb0eab 0x13e42c88b0d10a2 0x216c43185590cae 0x11145014b0d90be) (w 0x2c34588c361161f 0x2c42586c2b710b2 0x21645868b138b56 0x59c3fd4b0d856e)) (q (w 0x2c5e2028850962b 0x216458683e51621 0x31c0a74b0d856e 0x21542268a029623) (w 0x2c3615b8b0d1633 0xd4a58dc5590a79 0x56407846dd8dba 0x153439284810a26)))) (q (q (q (w 0x6a43bb85730ef2 0x25e430f82a10c5a 0x1d4c31647778bfe 0xe0c0e447538b96) (w 0x6cc2a6854f04de 0x2c2c13a4b1d8ae6 0x17e458e81a91036 0x1edc42884110eee)) (q (w 0x280c25284510cfa 0xfac2d9886509a2 0x206c1b083e50b5e 0xadc21a859110b2) (w 0x218c42f8b0d0a3a 0xa41c245b389f2 0x15523bbc54d0a9e 0x2c3c2d94b0b8702))) (q (q (w 0x25542aa45b3856e 0x16cc58c49558a9a 0xf1c20145b3856e 0x216458985b2961b) (w 0x2bfa15bc389056e 0xbac17883898216 0x2b8657087fa8b67 0x206c0088a1b019e)) (q (w 0x59c0bc8afa9437 0x1632589c797161f 0x5e43cb4b198746 0x2c7e08584b4963b) (w 0x1dbc39b8adf0a79 0x162428a86470f0e 0xadc42c83610772 0x218c2ac865109f2))))) (q (q (q (q (w 0x17ec0d6861e8e6f 0x12c008809f03f6 0x163439b8855155a 0xadc40d83b912ae) (w 0x1cde314885906c2 0x272a370c6e106a5 0x280c42f885b0e6e 0x145439c89508e6f)) (q (w 0xd8415b83b90b12 0x19444e584f910b2 0x216c42f88630ab2 0x1dbe1de8a5c8e73) (w 0x1dbc42a87391405 0x21641b0873710ca 0x1ce610685a48e6f 0xee43b7c4210805))) (q (q (w 0x150c0e985688f0f 0x33c3db49518a7a 0xd8256fc4a5090e 0x1cde39b88590f0e) (w 0x1cdc590c9cb1405 0x29f653e83528e6f 0x59c42682530f2d 0x7b42d94b2382d2)) (q (w 0x1ca438b45b384b6 0x25764ae8646964b 0x1622593c0c70559 0x17cc5018aed133a) (w 0x24d2594c2b71036 0x144c39586d70d22 0x1a463cb84d102ce 0x1fec06a84a50f6d)))) (q (q (q (w 0x2a7420484290d22 0x120c05a83630f02 0x280c4318859090e 0x1cdc3098865056e) (w 0x2c8459485fd0a2a 0x12fc1e18b208d23 0x1cdc239869110aa 0x21540aa84c28d23)) (q (w 0x2ca624384f914c2 0x2ca4280894f0a0d 0x140639b84730d22 0xbb2283c0b108f1) (w 0xd1409d469192ba 0x18f421484f504aa 0xa443c089fb08f2 0x9d420181a90526))) (q (q (w 0x1634025804703ee 0xad41b1899d0022 0x120c57689cb0136 0x206c2548a03090e) (w 0x1cdc1ad82b710b2 0x17dc28a85fb10c6 0x6b413a40478a02 0x27c08f81fb0656)) (q (w 0x138c2c684c90096 0x18ea1a2c94f0786 0xd1459044f589c2 0xadc40d804710aa) (w 0x11e28085fb0e6e 0x288c1a284f910a9 0x206c28085fb008e 0xf2a023c737056e)))))))) (q (q (q (q (q (q (q (w 0xd162c58589009e 0x213451882d115e9 0x1cde31d88648a03 0x11a4aec4cb09a2) (w 0x12ca023c8630ca6 0x248a4cec6471562 0x84c0fd4a3186ce 0x27c57b80109563)) (q (w 0xf2c2fe881b1552 0x2b2a57ac35b009e 0x1dd438b86310712 0x1afc36287830e52) (w 0xe2626884f90b66 0x21522d9c37d0905 0x219457a83c30712 0x17f42ff89cd0c26))) (q (q (w 0x14742c483a30bee 0x219235fc047056e 0xf8c42a86410712 0x216435f8361077a) (w 0x2ac41d185f70bfe 0x14742fe8589009e 0x206c15b8047139a 0xe263298862808f)) (q (w 0x66c28f4047808e 0x9e60cc82788a3f 0x18720e4c1950391 0x66c291461d8a6a) (w 0x7ee0cb81fa8a47 0x72a0fec19703f9 0x66413d41cb832a 0x186e29a861a84f7)))) (q (q (q (w 0x9d213bc19904ed 0x14d44bc42758332 0x187e29a861e8d7f 0x16fa0ffc19703fd) (w 0x14c42b945bf8a66 0x170e29985c28ae7 0x16f22ddc5330b75 0x14c42b845bd8a66)) (q (w 0x1c5e0cc89808ae3 0x7ca31bc4730c6d 0x14a42b241f3831e 0x183e296860e8acb) (w 0xed21b7c34906dd 0xd2c1d943b58696 0xec61a583b08767 0x15a22b3c5290acd))) (q (q (w 0x14b430845698a52 0x1836296860c8c23 0x6ea136c19104d9 0x14ac2d341bb831a) (w 0x168e29585a28b4f 0x10f2220c34d0881 0xd3421f443d869a 0x6f60c681bc887f)) (q (w 0xdaa1b6c34906d9 0x64c28c436b8692 0x146e0c9851a8a33 0x28123c1c0cf13ed) (w 0x14cc539481b86e6 0x24d6282893492f3 0x1aba4c0c4f91595 0xd2c37946af8322))))) (q (q (q (q (w 0xeae1a583aa8de7 0x70a4b9c65512e5 0x199c00141c38012 0x19a633480028ccf) (w 0xa330c6610005 0x199400146638cc6 0x1996349819e8007 0x67a349c695033d)) (q (w 0x1a640cf46958d2e 0x67e34d819e8d2f 0xd4a146c6b30519 0x1b7c1a946998db6) (w 0x191e3c6864686a7 0x1a0a146c7790519 0x1b5c34246838e52 0x1a6e3b8872c8d0b))) (q (q (w 0x19fa359c7710dc9 0x1dc434f467f8ee2 0x1b5e3b986ee8d3f 0x1a4a330c7730cc1) (w 0x1dcc34c46938ee6 0x1b6e3b4872e8d33 0x1a52331c7690cc5 0x1da436e46958ed2)) (q (w 0xe3a780028dbb 0xd4a34bc74f0d2d 0x1c8437443538e9e 0x1b9639087008dbf) (w 0x199a374c7210e39 0x1c8437046678e42 0x19ee364867a8dc3 0x19a2352c6c90d49)))) (q (q (q (w 0x65400846698d92 0x6960d28010832b 0x420cdc19b0021 0x6640084197832e) (w 0x68e0d180108333 0x42364c7f90021 0x210400846ef906e 0x1c7641e80108e03)) (q (w 0x42390c7d70021 0x1e540084729908a 0x2600481b28023 0x6ca006c00d0365) (w 0xd3c28c400f801e 0x14661a7851a8367 0x14620d9c5270365 0x14bc29145198a4e))) (q (q (w 0x148e29a86368a37 0x25da31bc3eb12f1 0x1424588472d8c9e 0x1cbe2828aae8a13) (w 0x11520e1c5330385 0x1d3e05181990706 0x17723b4c6c105d9 0x287410d81a70ae2)) (q (w 0x3400481988ee3 0x1de61dd84028ee7 0x17e23c6c2f90679 0x176a3cac4550146) (w 0xe444a447d787de 0x20de2da8a9c8ff3 0x20f62ae855f1291 0x173a420c9430d95)))))) (q (q (q (q (q (w 0xb942bf47558eaa 0x25de17d82ec908b 0x25e617c80fd05d9 0x2a9a3b4c7690d11) (w 0x11bc2fe49f788da 0x1d143c44a058bf2 0x287642e885f1586 0x18fc539c21f0b7d)) (q (w 0x2abe186866a954f 0xd02558c4450b65 0x250419f4acb9082 0x2bd633487029283) (w 0x34007800913c9 0x2c4621a85fa95ef 0x1cd2590c1ef1291 0x2ca642e885f0b26))) (q (q (w 0x130a3aac5930ea9 0x2cb607c8b2b886a 0x12d4597c43b0755 0x18c2598c5030966) (w 0x259c3fd4b3395d2 0x2cde420833c966b 0x1d4a2f2c5e50c61 0x11bc31f47538b22)) (q (w 0x2cee0a787fa9673 0x163c59ec2170b85 0x14845a0c589167f 0x2d0e24185b307fe) (w 0xaec28082d115dd 0x16a41a24aef909a 0x168c370874c968b 0x27925a4c20f168f)))) (q (q (q (w 0x2d2e2438aed0132 0x2d3625f84c3009a 0x12f42014b4f8886 0x2d4e17c8b3696a3) (w 0x297e52f80d713c9 0x2d562d0859f1291 0x2d5e08e811b13c9 0x2d6633486eb06d9)) (q (w 0x12fa553caa70c75 0xf0c5a04b5b8746 0x2d7621a84869683 0x2d7e1a0866f0ba1) (w 0x1cde2ff86010e6d 0x18725b0c29f0c81 0x2b3c2584b63853e 0x18ec5b18640959f))) (q (q (w 0x18fc15b8a7296c7 0xd8430984cb12ba 0x10d42414a7390b2 0x248c258836316cb) (w 0x2da637a899f16cf 0xcfa5b5c3e30b11 0x175c115842b163a 0xbcc18c884d0bb2)) (q (w 0xc740fd858a963b 0x257432087d90be2 0x169a5b6c4cb09a6 0x16045b7c57b040e) (w 0x16d458e864096e3 0x2c7626987d90996 0x10fa57bc85915ed 0xf042c44b7394fa))))) (q (q (q (q (w 0x2db64ae8b6d0be2 0x2aca5bac3a90961 0x641b74ab38752 0xbba5bcc92316ef) (w 0x18fc0cf82f30406 0x206442b85ff0c0a 0x12ac2f44b7b8996 0xea425781b316f6)) (q (w 0x1b84373873116f2 0x15642b185610d32 0x213c42b85cb0b9e 0x19cc20884cd099e) (w 0x1be44d582df0c8e 0x15864a187510f16 0x15ea5bdc2671095 0x16a442e83a90a2e))) (q (q (w 0xcf44264b7d8b22 0x11dc179831915de 0x218c4ae8b630c82 0x2dfe26987d90996) (w 0x15ec1fe851716ed 0x217c2d4885d0752 0x1be45bf85910ac2 0x2b9c3c586d50e86)) (q (w 0x1b9c43185e10c8e 0x133c287850d0d32 0x1284501884f10ae 0x1586431849d092a) (w 0x2e0600c86690dd5 0x248c5bc843b007e 0xea4559857f096a 0x1be45738743139e)))) (q (q (q (w 0xe45c04b838f16 0x12d44918b790876 0x3542434b818962 0x2e1403487fa970b) (w 0x17a421a843b0756 0xe9437087310366 0x18842ac8b831702 0x206442788570b96)) (q (w 0x1edc24e84950942 0x273c4d582df094a 0x1d443c586f915ce 0xd825c0c4111286) (w 0x19045c1c4eb09da 0x1f644268319170f 0x2e2642c815f02d2 0x10d425980f902ad))) (q (q (w 0x2e243fd80d5170a 0x144c5c085911717 0x273c25287b70822 0x2e363c5872715ce) (w 0x2e145c7c10b0ff5 0xea455984b5086a 0x18f25c8c5a910ba 0xd041798aef0542)) (q (w 0x93457b884d067e 0x1e5c115825104a6 0x144c20484130bb6 0x217c5c88b8b0543) (w 0x12943db8851171a 0x2b9c4e786470daa 0x17ba577c78b0e4e 0x15845774b8d8a2a))))))) (q (q (q (q (q (q (w 0x218c501885510a2 0x2e140a587fa95df 0x1c9c21a84b50a26 0x2b9c3c58ab3139e) (w 0xadc42e814b8752 0x2e4620884a50f6e 0x273c3938b8b0a25 0x12c25c5cae70f16)) (q (w 0x147421a85890746 0x2e445c54b93808e 0x12943db88550822 0x1d1c5928b1e972b) (w 0x2e1428a87fb0af6 0xea430984450bee 0xadc2da885d06c2 0xa823a3c8590b22))) (q (q (w 0x2e2c36a87270a22 0x1edc3a386470f16 0x2e5442f8851094a 0x218c501885510a2) (w 0x14464328aef10c2 0x2de449185390b95 0x1d0c37c87510af6 0x14e6573878b1286)) (q (w 0x164415b885d0752 0x11a3a3c4950942 0x29ce4308a7316da 0x165c19e82cd033d) (w 0xea432385390daa 0x21340e68a7310ba 0xbcc18c831d15ee 0x1d1c4ae86410c2a)))) (q (q (q (w 0x218424a881910be 0x1f64286850f0996 0x1b8434c86e709a6 0x12744278857099e) (w 0x111428345398942 0x7a407a4a738c26 0xcf415d8b1d0a02 0x257430a8af705e6)) (q (w 0x190418c884d063a 0x134c3ec84cb0b6a 0x14e453983611082 0x132c28784d30fb2) (w 0x1edc57788610a22 0x218c42c8a03094a 0x1406432885510a2 0x144642c8b931539))) (q (q (w 0x2dda29ccabf096d 0x143434c83fd0dce 0x5dc19e48418942 0x2bbe4e3862c92bb) (w 0xadc430860115d5 0x7543134b1d8b22 0x6ca5b6c5630ba2 0xa142f586270ab2)) (q (w 0x1cc45b6819f0502 0x18c42d0859f0dc2 0x27fc250849d0c5a 0x1e2416f876d138e) (w 0x104430089ab15ce 0x23415f82ac8503 0x6ec1d5819f010e 0x14fc2d08369039e))))) (q (q (q (q (w 0x14642e585d10f02 0x216c35087310ab2 0x2e4c25986990dc2 0x27fc250849d074a) (w 0x2ad435e8a8f139e 0x191c4d58ae70f12 0x11c21a8b1d0822 0x134442f828110c2)) (q (w 0x217442b884f1032 0x164c316408790c6 0x13443008281011b 0x14025bccae7138e) (w 0x218c5bc84a907ea 0x2e2e42b884f1032 0x60c426891f12e5 0x12943ec87b7030a))) (q (q (w 0x6160ac851309a6 0x6cc1bb8b650bd1 0x17442ac862110b6 0x1d2c398891d041a) (w 0x213c42b86dd0dc2 0xe945b3491d8716 0x280c24e8411123a 0x2c9437c814b10c6)) (q (w 0x20645bc89ab05be 0x6145c58857109e 0x10443c587271286 0x280c5c084a50f6e) (w 0x2476431878913fe 0x20645bc856110c9 0x1c9c0c28857109e 0x218c20889430f16)))) (q (q (q (w 0x73c0cf4561923a 0x120c04e8458923b 0x2d9e1bb891f8916 0xd541ab83450a42) (w 0x280c43285010b52 0xd1c2ab8afc96f3 0x5a4591884d0bb2 0x16441798aff15fb)) (q (w 0x2de4300862d0c62 0x271c4d5876d0bc2 0xa8257fc86315ce 0x83c2d14b798b52) (w 0x18045c0c62d0c62 0x1b743a58b7910ca 0x215c57f85130816 0x1b5442f83f5109e))) (q (q (w 0x280c57389c70c8e 0x2174431849d0942 0x259c00a8b3095ff 0x6043ec87fb01fe) (w 0x144c20987970306 0x3fe40c885702b2 0x1532598c74b0b45 0x2e2e1bb8b798ad6)) (q (w 0x1fec08480690cd1 0x12d440c884f170a 0x10d43c58b250752 0x102c3718ab30876) (w 0x1edc07f8aff0296 0x280c250849d094a 0x1584254884f10ae 0x218c3c58727164a)))))) (q (q (q (q (q (w 0x29e62ab8a7881ff 0x72257fc35716cd 0xea44204b6781b2 0x215c2d48b7d10ba) (w 0x219426684cf109e 0x1e125bec49509a2 0x21945bf818302f6 0x280c26987d909a2)) (q (w 0x218c25287b70a1e 0x1be436a874316fa 0x17843c5864715ce 0x158442f80ff10c6) (w 0x15861bb854c81ff 0x155c2ac885b0a3a 0x52c4ff885d0b96 0x122a3c2c4110f12))) (q (q (w 0x1e145c84b7d81b2 0x2dfe25287b70b22 0x10d406a8b8f0965 0xd8c5c7c4830916) (w 0x273c28a851d0f02 0x10440a5885d15ce 0x14041aa834510be 0x52c393818510ba)) (q (w 0x12a41fa878b1286 0x2dfc20884a50f6e 0x3fc4308a0310be 0xddc245418590c6) (w 0x182415f862696ff 0x17440e781bb033e 0x1e042ac83690a7e 0x2a3c40c885710b6)))) (q (q (q (w 0x1e244ff89ab0eda 0x14741a24b9190be 0x1a8439885191722 0x16842cf86990dc2) (w 0x21c1aa87850b22 0x213c42b814b10ba 0x127425084a907ea 0x1edc07f88611406)) (q (w 0x217c2088863094a 0xd541a24087830a 0x41437f843e830b 0x2e1425a83530ff6) (w 0x52c21a89cf0816 0x215c1d48ab315ce 0x14745c5414b909e 0xb6416b8af68f0b))) (q (q (w 0x2c8c0b4884d068e 0x10fa5c8c1590cea 0xfdc55a8981011e 0x1bfc39885190a7a) (w 0x144c20583530dc2 0x18cc31082f31722 0x273c4e387270c5a 0x26ac573878b151e)) (q (w 0x16b42c8884f10ae 0x1e1442d85a910ca 0x1edc0a5885d056e 0x128424a849d094a) (w 0xe5c2eb43f790c2 0x14045c78b918732 0x18ea280c4a902b2 0x60c57b84f10c2a))))) (q (q (q (q (w 0xd541ab81e3049a 0x14442ed85d70f2e 0x144c15084090826 0x1b544e787270a02) (w 0xfd43238ae70f16 0x52c42e88610952 0x125424e84a50f6e 0x280c04383f70942)) (q (w 0xa86432886301fe 0x11141b0842b1625 0x140642c80470a22 0x2e3e2ed839d0bb1) (w 0x2c8c3fd80d50915 0x14062808b91171e 0xcfc0e8830d033d 0x213413e853f0682))) (q (q (w 0x94c42d8af70a32 0x155c2b78731049a 0x1b843cb87850456 0x104c28885db0bae) (w 0x140428984090816 0x1b5454789cf0e4e 0x191c4d58ae70f16 0x218440c884f10ae)) (q (w 0x12943db814b10ba 0xfdc2508495093a 0x218c07f8a03010e 0x2ddc1fe40878542) (w 0xa861c1896c8297 0x2172186c2530bb9 0x21041bb83a9127e 0x172c2ab855910b6)))) (q (q (q (w 0x1e2c3c486f913fe 0x1b9c28684950e8e 0x213c42b84a10d32 0xfde2c884cd099e) (w 0x12b40458b851669 0x3540ab4501886a 0x1fec3a3c17b0a23 0x140425b80f9020a)) (q (w 0xff41b4803b0cd2 0x1d0c37c857f1082 0xea4573878b139e 0xfdc42f85a910ba) (w 0x134443288190b22 0x143c24a84d30fb2 0x215c25086e30a1a 0x1edc26684cf109e))) (q (q (w 0x14742c443f7894a 0x2c8e11589308a03 0xbbc175810d04d9 0xb34162819f0406) (w 0x1b54339833d067e 0x213457b81cd0c8e 0xbcc18e83190636 0x132c40c83f70c82)) (q (w 0x134443284d30fb2 0x3fc4308a030a1e 0x12841a986b10dc2 0x133c427885710c6) (w 0x17da043c087099a 0x154a07fc613088a 0x18542fc426d86ee 0x16a42da8abc87ef))))))))) (q (q (q (q (q (q (q (q (w 0xf641ea83fc8d63 0xf400a8668966b 0xb3c0cf4b7787fa 0xcfc1a0827d0616) (w 0x94c128884d15ee 0xc2e40c88570456 0x2bee0af817315f5 0x2e4e08c83c90989)) (q (w 0xc2e3cb824d0615 0x137a5cac11713c9 0x10f238dc6dd0e36 0x2e5e2f585e90122) (w 0x12fc26183c91695 0x16ac1de85889733 0x16a45a78b629737 0x113c08c89e4973b))) (q (q (w 0xed25cfc4bf098a 0x1da5d0c3fd007a 0x35c5704ba387ce 0x25b250dca1b01be) (w 0xf241b089e506ee 0x2e7a570c859077a 0x216c42083a30542 0x127423d884f10ae)) (q (w 0x2e9626584a50f6e 0x25b45d3c44f13c9 0x2e7a5d4c3c91732 0xd8c2458ba901ae) (w 0x2e9428b885d1742 0x215c36e86f10a1a 0x1edc250849d109e 0x136442a84cb094a)))) (q (q (q (w 0x1be45cb84dd0fb2 0x1bf44d5878b05be 0x215c26c86011056 0x1274250847b109e) (w 0x16d45c58360974b 0x21645ce8b630a36 0x2e84000836e9757 0x210437386f1076a)) (q (w 0x127425086990dba 0x25b45cf40018a1a 0x136c59a87d906c6 0x2e642278ae10002) (w 0x11ec42788570aea 0x216c5a784a50f6e 0x2cea000c4cb10aa 0x26321dac0b501aa))) (q (q (w 0x2ddc13585ef0af2 0xe0c5ab87fb12ce 0x3e41da848b06c6 0xe8c25f84c5086a) (w 0x213c42b86e31082 0x128423d84cb1032 0x1edc286850f093a 0xb7c3238963094a)) (q (w 0x216c3c586f91356 0x17b4131819e8af3 0x18842b186df0406 0x173c0a5857f086a) (w 0xf7c1ea8abd0b96 0x442e857907a2 0x216c5a78bab10be 0x11ec1fa881910ae))))) (q (q (q (q (w 0x26ac16f850d0942 0x1e2c37c8ae70e86 0x2e94432878913fe 0x132c50185e110c6) (w 0x1ce2000c08710aa 0x15642e585d107be 0x84c1e481fa8ac7 0x16a432085890b16)) (q (w 0x215c2ba856310be 0x21942658863109e 0x122a2bcc5370a42 0xed429e86df86c6) (w 0x13142f480f90c42 0x15ec55e83a3086a 0x2d3c5b185910b6a 0x217428b85e110c6))) (q (q (w 0xf7c1ea857a9083 0x258c420885487ab 0x26ac16f8a8f0c8e 0x2472420cae70e86) (w 0x217c2e585d10b2e 0x1814310853f1082 0x1b8441586fd172e 0x15e442e851707aa)) (q (w 0xb7c3a189ff0002 0x26ac5738789151e 0x215c2f08ba510ca 0x132c1fa8819109e) (w 0x21c42a8a0308f6 0x1434287849d0942 0x643184a50f6e 0x21822bcc44d1699)))) (q (q (q (w 0x132c50185790002 0x1f62000c08710aa 0x19ac39f484195f6 0x2a2c08c84f6923b) (w 0x2c160af8b0495f7 0x11c59dc3770905 0xc141338a42969b 0x132407c81190fb2)) (q (w 0x279406c83c91096 0x1edc56f848715da 0x2e5a521c601094a 0x1bf40d98b810eb2) (w 0x1b8441587310e9a 0x10b40b3879696af 0x3541d085130ff6 0x7243af80310e4e))) (q (q (w 0x122c2a985e901b2 0xddc2b5851512da 0xf4420583611716 0x290c21a844316ae) (w 0x213c42b88590aea 0x215424e84950942 0x18042e284a50f6e 0x3ec3ec40318a6e)) (q (w 0x1a41b0865d09c6 0x3e401a84c3155a 0x2e141da89e50ff6 0x216456f848715da) (w 0x12943db8819109e 0x176c12989268ebf 0x52c20484130f2e 0x1b9c37e8b970aee)))))) (q (q (q (q (q (w 0x16442cc86991056 0x271c37c862d0c62 0x26ac573878b05be 0x215c29b803110ba) (w 0x127424a84a1109e 0x2ea2018c8610c02 0x12e456489e506f2 0x1edc42c8a43089e)) (q (w 0x16241e483bd094a 0x1804316859107ea 0x290e53e8b96924f 0x249c42e85170b32) (w 0x2b9c16f89c70c5a 0xc442d85211356 0x213c42b88610c02 0x127424a84a110aa))) (q (q (w 0xd541ab8afa8063 0x249e22680470792 0x20ac3af815915f9 0x18c42c8859905e6) (w 0x128442788570c5a 0x1edc5c287fb093a 0x1db43238963094a 0xddc57389c71356)) (q (w 0x96c51d475f8906 0x29f62ff86230bf6 0x1d7c28f89f7160d 0x212c493885d14fa) (w 0x2bb405a80d913ca 0x11342bc8adf090e 0x442c86290062 0x1edc04388551406)))) (q (q (q (w 0x2d9a018c863094a 0x25b4245855303b2 0x270c1bb856b171e 0x7662d48859173a) (w 0x1d7e320821303f5 0x270c5c88a5f0909 0x2d8a3afc8590ebe 0xf243af84430972)) (q (w 0x76429085890b16 0x2d3c5d541d98b52 0x1d7e42c8b8b1386 0x17ac5cb809115e9) (w 0xd431081b90bd2 0x2794425853d0a86 0x120c57680d906c6 0x20644278adf090e))) (q (q (w 0x12943db849d092a 0xe9c2ce857a8123 0x19a432e86e30cca 0x279413481b7006a) (w 0x122c06c80d71096 0x14f429f836306d2 0x17a42f786210c0a 0x215c0488435089e)) (q (w 0x12742508819109e 0x145c25287b710aa 0x1d0c3af859d90b6 0x26ac5738a8f05be) (w 0x21840ec885d0a36 0x218c25287b71406 0xc4432808710aa 0x177c333830a83b3))))) (q (q (q (q (w 0x3ec03280690daa 0x17dc4b386470c6a 0x261c01a851f02be 0x27943fd83770fb2) (w 0x13a405a83970732 0x120c5768b851386 0x11342bc8adf090e 0x2164018886503b2)) (q (w 0x21545018819109e 0x218c25287b7010e 0x2e641bb89c28063 0x158207dc8590906) (w 0x16bc2e583610aae 0x122a0ecc5890b22 0x13a41bb87d9160a 0x172c2c88b631386))) (q (q (w 0x76428a85e90c42 0x10d4227844315c2 0x12943db885901f6 0x3ee501886110c6) (w 0xf244918a1b0dbd 0x172c2c885890746 0x3ec42d85210ab2 0x215c2ba828110ca)) (q (w 0x21545018819109e 0x26ac16f8863010e 0x144c3c489ff0df2 0x1044000878b0e4e) (w 0x3ee430803110be 0x2d6a046c6010119 0xd8c1bb89231386 0x3645bd41d98906)))) (q (q (q (w 0xe8c5cf88408503 0xe0c1bb89231386 0x17b2185c85906c6 0xa044258a3b0c46) (w 0xc2c24580b501b2 0x280c42c81d9086a 0x12943db808710aa 0x144c37c89ab05be)) (q (w 0x2194208878b0e4e 0x218407d885d011a 0xc442f8ae7138e 0x21742ce88630002) (w 0x21c501886101f6 0x26ac16f8a8f10c6 0x2a2a046cae70e86 0xe8c3ec80fb8232))) (q (q (w 0xd8c3fd892302be 0x121c2418b851436 0x1c9c289808d089a 0x217c208878b0df2) (w 0x215450180010062 0x218c25287b7010e 0x15541cc854e8003 0x14041f183448063)) (q (w 0xe0c24540878a3a 0x7665c88482811b 0x762140c6b9029d 0x17c431e41d98b52) (w 0x158636583408617 0x167606b80cf13c9 0x115a185c30b0689 0x1cb22efc4c50142))))))) (q (q (q (q (q (q (w 0x24c235cc233059e 0x2c22a46df85f6 0x188c318475f8796 0xb3c119833a9083) (w 0x18c4304860716aa 0x167c2e54a5f8c66 0x2d72206c40d0b3f 0xe8c2624a7d816a)) (q (w 0x2bee2da8b6295c3 0x2c05083cd0989 0xd8257ecabd08ae 0x2cf2582c4e709c6) (w 0x2cf62c4858f07de 0x1a9e34a86a703e5 0x144a5abc0df0119 0x2dde2088b5b928a))) (q (q (w 0x212c13382f905d9 0x2dee193832b109a 0x1ea5c0c26b0bd9 0x263c3194b99843a) (w 0x263e26e83050a26 0x26d25cec0290391 0x130c26284350746 0x153c5ce854c936b)) (q (w 0x2e962d58588973b 0x12fa5d4c04b03f5 0x281c32045df8bbe 0x16bc1b04a078b62) (w 0x281c5d4858e9757 0x2e9c2414a07898a 0x2ea617d833c974f 0x113c5d6c1170985)))) (q (q (q (w 0x2ebe5cf83bf13ca 0x2b425d8c2fb067d 0x171c3194ad1877a 0x26ac16f85e89767) (w 0x2ede2ab854c976b 0x12ca5dcc4351709 0xc743204bbb8216 0x3d25dfc5b1177b)) (q (w 0xc7457b4bc1805a 0x10ec3344af78636 0x1334371853903e2 0x20644278857099e) (w 0x2e243fd45398b02 0x10de21b8b2e9713 0x1f62597c15900ed 0x2efe26584d3177e))) (q (q (w 0x17f25e1c4090bb5 0x87c31f4bc588a6 0x2f1e05c814e843f 0x272a5e4c3e906c1) (w 0x16403a4bcb886a 0x2f3e2db863c979b 0xd823cac7950bed 0xd6c2ef47798ef2)) (q (w 0x100a2efcb41167a 0x45814bd18786 0x2f4e1be854c9607 0x7ea53fc04314fd) (w 0x145c29e4bd5842e 0x19f45ebc36310b6 0x2f5c2414bd98802 0x25225ebc4350b66))))) (q (q (q (q (w 0x1a4c3554bdb839e 0x2f5c2584bdd8472 0x101a5ebcbd90746 0x10d42588bdf8746) (w 0xffc2c44be18906 0x1c8c4cf8be397c2 0x102400088510a26 0x1c942c88aee97cb)) (q (w 0x1c96204851317ca 0x1bb641586ed0765 0x17a42f782830c21 0x2bbe56684b08507) (w 0x21425f2c5b10c79 0x253a5f3c001148a 0x2e9a5f4c47308de 0x2f6429e83c506c6))) (q (q (w 0x19a25d3ca0f0a2e 0x17bc425803504d2 0x10d406c8a1b0dd6 0x74241848b06d6) (w 0x14f429f8363071a 0x9a64298819109e 0x1bb25eccacd1569 0xf0c2ef40418082)) (q (w 0x2fae58284c48bbf 0xe8c2c18737159d 0x25542368515080e 0xdf457f8435123e) (w 0x218443188590b66 0x44288a0310aa 0x279421a8ade8e6f 0x2c0c1d183c70962)))) (q (q (q (w 0x2c940008851141e 0x286c2454acf8f16 0x16442c483ff078e 0x2b3c20485130b96) (w 0x1e2c393800110a2 0x1564501878913fe 0x217c39b885b0a42 0x2f8239bc85510c6)) (q (w 0x4428878b164a 0x2154000885106fa 0xd5c1b8891e9437 0x27942238ade959f) (w 0x2a742d58361161a 0x21444318859141e 0x180439244478002 0x21942d48be28e4b))) (q (q (w 0x144c391899f0e4a 0x10242148797161e 0x286c2908acf088e 0x2154000885110c6) (w 0x111e39b8a0310c2 0x14841b88b1d0b11 0x21441e189d10802 0xdf45f347258002)) (q (w 0x162239bc00110a2 0x216c29085590ea6 0x180439284090e6e 0x21441e1886310c2) (w 0x2f9a392c85f0002 0x148450389c306e2 0x216439288650e6e 0x280c00088510786)))))) (q (q (q (q (q (w 0x2c4c2894725888e 0x1c9c5e884090852 0x2194300862d0efa 0x14842c485910b52) (w 0xf0c43088630e6e 0x1c940008851088e 0x1c964e18a50888f 0x1eda223c4471405)) (q (w 0x1d4e252848b0b3a 0x27923bec3b91749 0x131250dcb0d141e 0x2b7e1e1894f16a2) (w 0x122c3db800516cd 0x774581c4a50ea6 0x218c1be8bd30aaa 0x442884470a36))) (q (q (w 0x2c5e0008b16963b 0x280a5b3c6010c61 0x2b342bd4b1d963a 0x10141b88a9d0b22) (w 0x15645eb4acd90b2 0x2c94000885110be 0x216c4d58a8f0f16 0x2144566885510c2)) (q (w 0x2b9c3a185170002 0x2b36430886310b6 0x10d42f48621174d 0x214456684a90122) (w 0xb7c54785170002 0x2184431885b1356 0x1e5c5c28b148123 0x217c2f48429086a)))) (q (q (q (w 0x1edc13485590c42 0x2442048513094a 0x145c000885108f6 0xb7c54789430e46) (w 0x2184431885b1356 0x1b9a048c85d1406 0x2c7404842698d32 0xd5c2784091888e)) (q (w 0x8bc119866a888f 0x157c0db853e959b 0x2c7618c863e962b 0xdc4023843517b1) (w 0xdc40234ba5880a 0x2f5e1cc8404974f 0x2f6637087650c19 0xd5c4938b9509ed))) (q (q (w 0x253c4ab84c906aa 0x249e22683c3008e 0x2554228839d1435 0x216428e8b4d127e) (w 0x2c9425a4b4d86fa 0x102450d4b958f16 0x2e9e5d384829437 0x2c4c42c895f1749)) (q (w 0x11442228a1b0a26 0x214c4938855174e 0x2194048800110a2 0x1e2c5928bba924f) (w 0x215406a87fb1627 0x16cc48d848b086a 0x280c25287b706fa 0x249a5d2c00110a2))))) (q (q (q (q (w 0x249e4318495128a 0x73c2a0801906d5 0x1b8434c819f0dce 0x18b420b82090c12) (w 0x1dd454785cb0b9a 0x250c4d58b290ea2 0x2194493885d0b26 0x128440c884f10ae)) (q (w 0x1564000849d092a 0x217c0488ba510b6 0xf5c020492790c6 0x2c942e584b30962) (w 0x1064a1878b0ea2 0x1021ebc3b91271 0x113422888551436 0x215c2ba8ba7086a))) (q (q (w 0x15640008851109e 0x2e141b88b888083 0x741b549398906 0x15dc3c089458a7e) (w 0x1b9c49c84350962 0x172c2c885950d32 0x156442788570a26 0x1d44391885f10b6)) (q (w 0x2a3c3c58b251286 0x15de00088511356 0xd42a081b900d5 0x3642ce83631096) (w 0x2bba2cec4870906 0x1b8c33d859d086a 0x15dc204841d082e 0x156424a884f10ae)))) (q (q (q (w 0x127442d804110ba 0x1e2c592885f0942 0x12943db89ab151e 0x2e9400088511406) (w 0x246c53285788083 0x10442a457790b2 0x218c50189270aee 0x106048800110a2)) (q (w 0xd822bbc4211469 0x2e9c22288590ede 0x19ee2128a948b3b 0x11a3b7c451090d) (w 0x249e42c8361088a 0x15da49cc0c71269 0x21642d989d1088a 0x16741dc89269437))) (q (q (w 0x28d621289d28b3b 0xf4436c459d8b3a 0xd8400d80bf006a 0x111415582ad13ca) (w 0x17dc425825b0146 0x17fc3118b010bf2 0x164433a862d0c66 0x213c42b8859153a)) (q (w 0x271c4d5866d1032 0x12742048a0f15ce 0x1c8c28f85130942 0x214450d859d1286) (w 0xf943b846758002 0x10a454e84030ee3 0x216433a8b0f0f2e 0x4428859d1436)))))))) (q (q (q (q (q (q (q (w 0x44288a3510ca 0x19d614882748b3b 0x280a3b8c7711539 0x218c02080910b3a) (w 0x147c07f83608b3b 0xdf454e82b70b6a 0x44288859162e 0x3fc2d9851e856f)) (q (w 0x10841b08927088a 0x44288859056e 0x10a420242b79406 0x214451a82b6924f) (w 0x1042ce8a030002 0x156c53f40418122 0x28743a189ff0afa 0x215c28b8ae70f12))) (q (q (w 0x217c2c98001109e 0x15b4581409190ba 0xade1be8bd30aaa 0x16761e18957173d) (w 0xe740128baf06c1 0x2d3c4e8848b0aaa 0x24442d837d17a6 0x132c42c859d0a36)) (q (w 0x13743ec84d909ae 0x10443284d110aa 0x246430800110a2 0x280a2cec381080d) (w 0x110c50140918122 0x253c210842506c2 0x2154265885915be 0x4428804109a2)))) (q (q (q (w 0xade15b8862943b 0x218c30084a11485 0x216c28b8ae70eb6 0x213c42b8853056e) (w 0x10426884d909ae 0x2174432800110a2 0x24450e851b1402 0x1602048c86510c2)) (q (w 0x132c2bc4a1d83e2 0x134442a80910af3 0x2eb2048c04110ca 0x244501486588a6) (w 0x28d61be8a3e8123 0xdf4245809d0b65 0x299623785b29487 0x29fe05080990919))) (q (q (w 0x16242c583c703f5 0x1d4a54ac5a9177e 0xdf42038863078e 0x143425085628ea7) (w 0x250c3a8886315bf 0x216c2908a9510be 0x213c42b85750ea6 0x10442a84cd0c52)) (q (w 0x25523a9c00110a2 0x21641be8aff056e 0x145c3c08862856f 0x2d94141478190b6) (w 0xdac00e853f0ab2 0x20ac37086b30eca 0x217c3c08363071a 0x244314884f10ae))))) (q (q (q (q (w 0x214c02084cd099e 0x2b9c3ad85170002 0x1e0642d89ab151e 0x1fec25780630a71) (w 0x1edc24580d5076a 0x1e5c43184a1094a 0x145c42a84050852 0x12ac5b843b590ba)) (q (w 0x1d344a886210bd2 0x14f41ca86e10e7a 0x1e042e283b506c6 0x2c943a1875b151e) (w 0x1e2c57389ab0ce2 0x146c15b885b0a2e 0x215c429875310ba 0x18a40008851109e))) (q (q (w 0x218426684cf0122 0x2bea15bc04110aa 0x280415b43b586b6 0x2d3c5198360856f) (w 0x146c5e989d1073a 0x132c42c837d0e6e 0x442882b70082 0xf0c50345399406)) (q (w 0xadc00088510996 0x10429c85210122 0x293c5a58a028e6f 0x27745a5475396a2) (w 0x1e5e1f583608f03 0x101c2ff83970c76 0x1e0421a84bd0bd2 0x259a3c0c859169e)))) (q (q (q (w 0x2dec14187fb08fa 0x124c370871b0eca 0x1d4c3c08853092a 0x12a4314884f10ae) (w 0x3e41ea86c108c6 0x24428b8743136a 0x1042658ae70eb6 0x14e442d873710ba)) (q (w 0x442882b710c2 0x15bc21289868507 0x19042f88af7008e 0x132c54a85a914a2) (w 0xd82023c4d30fb2 0x3fc4e982b7906e 0x2d3450145398a3e 0x18ec0d385be8e6f))) (q (q (w 0x2f4c15c85f10392 0xd84002839d156e 0x101c22283e1079e 0xdf44e885b30916) (w 0x244141873710b2 0x442880410996 0x21441418a031436 0x251429e47378002)) (q (w 0x2b7c28c87511256 0x1d4e2ac84a1092a 0x213431382cd0cd5 0x2bdc18c85ff039a) (w 0x16442cb86410c76 0x250c3b687510b96 0x217c2ac87531356 0x18a426580011032)))))) (q (q (q (q (q (w 0x1f6404882830bc2 0x216c371850d09a6 0x128441586b30d36 0x133c2668857109e) (w 0x15dc29c47538082 0x1edc5398753008e 0x218c50184a50e6e 0x132c000885110b2)) (q (w 0x134c3ec82830122 0x102000c04110aa 0x600082830af2 0x280a023c3750809) (w 0x143c02040018002 0xf144f240018002 0x2464d182ee8083 0x1134141c3710905))) (q (q (w 0x15e630a863c8a73 0xbba000c3890001 0x86c31e43898ce6 0x1d4e1d18a308e6f) (w 0x1e06304860716a9 0x12ca3ecc3e700b9 0x14744aa48198202 0x9404e8194906f)) (q (w 0x1f6c26e887e832b 0xa1c04280a890af 0x75410580e708ce 0xcfc097812d0966) (w 0x1b54342899f067a 0x21617c872b0e46 0x207a054cbb90965 0x164c43b40e78222)))) (q (q (q (w 0xa1e168887c8223 0x271425280d50f71 0x14742c7446790fa 0x216e18286328d0b) (w 0x2a7c1bf84bd080d 0x217e1bf848a90bb 0x2a32073c11301cd 0x19411c49458cde)) (q (w 0x19a211cc6930d56 0xcf2355c103020e 0x169a500c2cd0612 0xb2c19e4a0387b6) (w 0x10ac4ea42cb85ea 0x3c006881e93ab 0x89c2a94a0790e6 0x281e0048a069437))) (q (q (w 0x219a519c06510d5 0x5e454ac7fd064e 0xf43794adf82ce 0x152e2f0854a8de7) (w 0x2bbe26280a1097d 0x2f0a57bc31b0c7d 0xf841e74afb8b22 0x281e4398a069603)) (q (w 0x512581c3150622 0x1902049c1410126 0x72a587c2190436 0x147459f4b1783ba) (w 0x8642ed4b298a02 0x4fc10e805c967f 0x293c40f4b4b827a 0xb645034b4d8132))))) (q (q (q (q (w 0x100c3684b4f85ae 0x1b4454889e696a3 0x2dc60b887d296cb 0x17ec319825b1479) (w 0x16345a18591147b 0x6d411582289687 0x150c5468a6116f7 0x1dec4f7892b13fe)) (q (w 0x147c54289f70eea 0x12c1828b4314ce 0x1f4c4f489f306c6 0x2642418aed102e) (w 0x270c58280f916ca 0x12fc26484cb08e6 0x121c40884090c8a 0x1b444b783610886))) (q (q (w 0x1b444d689f113ce 0x279c4f883610886 0x108c213842912de 0x1dee5a884238da2) (w 0x121a495c3050fa5 0x2a3622789ad8132 0x279c2118a0f13e6 0x1b444b7877b078a)) (q (w 0x2d464e184c29687 0x2d441be8a4d0ee1 0x113c20283711686 0xf142118a0f13e6) (w 0x25bc4f386d10ef6 0x108c202477193e2 0x3844f94b438da2 0x2d0a06ec9e701ba)))) (q (q (q (w 0x2d0e4f386d106e2 0x26d63a1875b1369 0x27ca5b2c48313cd 0x2d941bf89ad935a) (w 0x270c2218b898986 0x279c4f88b4306c2 0x25bc3bd83c5076e 0xc3c3e94b438da2)) (q (w 0x132c58288230e82 0x2aa44f784c31322 0x27cc1b0844f151a 0xdfc1b889e90a3e) (w 0xe8c4f389f106fa 0x1b444b783c5076e 0x20445a188170b26 0x1dec5268a670ee2))) (q (q (w 0x1d062528814861f 0xc3c3b8c4050da1 0x264264430f8846 0xdfc4b789f3090e) (w 0x108e4f386d116ca 0x295c06c84a514a5 0x205c40a8a27132a 0xdc458287d30996)) (q (w 0x27c44b789e70da2 0x25ba3bdc9ef1026 0x27dc3bd49958992 0x293c1f4848706c2) (w 0x14dc28f89f1132a 0x279c3688b6506e2 0x1b4421189dd0846 0x1d04529442392de))))))) (q (q (q (q (w 0xdc41db83610f06 0x108c1e289f313e2 0x279c5b2837f12de 0x28542e544238da2) (w 0x205451385590bd2 0x25fc3bc47418c8a 0x27c41bf837113e6 0x108c221844f0a6e)) (q (w 0x1de636889e712de 0x27c43bc85770ee1 0x25bc21184430da2 0x164c3a0477193ce) (w 0x27bc3b88811083a 0x108c21a844d1026 0x1e4c4b789e714ce 0x2c32211c817061e))) (q (q (w 0xdc44f9836107d6 0x16244f389f106fe 0xd823a0ca4d0da2 0x2aac1f58a090cf6) (w 0x16242c782170e82 0x113c22684430a42 0x25bc36889e713e2 0xc1451e4771949a)) (q (w 0x163c2c685210b22 0xd844f98be90096 0x191424383e90132 0x132407c84cb12ae) (w 0xdc458287d3149a 0x1b444a789e70906 0x26b2322c9f112de 0x255c2648645149e)))) (q (q (q (w 0x205c2118a4d0ee2 0x14dc4b786d113ce 0x120c1b88a5c8847 0x14843a084068c8b) (w 0x1914227844d0886 0x1b444f389f1149a 0x101c368464592de 0x8640e582288e83)) (q (w 0x2d8a3b8c31f034e 0xd842628a4f07d6 0xdfc1b889f31386 0x108c36889f10e82) (w 0x279c221844d089e 0xb0c49e437f92de 0x26d419286cd1046 0x25f440880dd14ae))) (q (q (w 0x204c5338405084a 0x108c322844d13de 0x5d425c84bd0a6e 0xf144f9896d14a6) (w 0x110c1b08371089e 0x1b441bf83b713e2 0xc3c3c989e712de 0x27745c440dd94c2)) (w 0xc3e4b786d113ce 0x37418782831385 0x1b444f389f10846 0xdd92de)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425502),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(24,127008761258150),(32,8080606261019757658246),(35,114363102470279),(66,480499971768771389965455551803583145156634),(67,73450951463264434129682638),(70,127008022642823),(72,190769294295066),(73,8117414157133615882380),(84,856719492815041154414180786202),(110,86868331585566),(115,6715331001493094449206),(125,8966104026352293486731),(127,1139544311555875029),(136,8633895950355312517174),(144,119857371906203),(145,117661569892447),(165,6775131975356348764950071230414920),(194,8707921672962785788105),(202,116009685147786),(203,94018043199622),(204,98416089710726),(205,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(217,194620672491619),(221,1324087979945549830),(222,1324114368224616454),(225,623993417178057513059625566343),(228,819750800968704134),(229,1035927981128999046),(236,9335137998014275797193),(242,900821639964467334),(249,1342130966025822218),(253,95669055742090),(254,128654404575370),(255,128654538793098),(271,1139544862049927341),(284,2271877487495047783010237644292127),(306,2028404385074964498368057458114566),(308,12064621030353373036610),(310,1044962121573015718),(314,100067639189650),(315,133053122248883),(316,133052988022930),(317,133053122240658),(320,316941063208379509286795165718),(323,819690870134980633),(326,126034796609696959604080660),(336,127008022667399),(347,76473450457222096153608392),(357,11806492703664101392409),(366,105565532897432),(367,3449203),(389,5132051339918259620950751416254652),(390,1085495067505336465),(418,8707921672962785788108),(425,14794739153262386675778),(437,12027664488512367419398),(438,12027736546106405347334),(439,12027736550504451858438),(452,238048294289434),(469,2028466290842674116885172300431366),(472,12175256455500821782538),(473,12175328513094859710474),(474,1139543762806735053),(490,1630361895557636173),(491,129206509478033),(507,1139544311555596466),(518,111225898334040836526432333),(539,2332724719933924086383570313297926),(542,12470404365078758055954),(543,12470512451469814947858),(544,12470512453668838203410),(547,995415378108162204),(563,100066229674038),(582,1040449725517127830),(633,138553297944732),(634,1139544861982810325),(640,1094504467595583690),(643,9003002017000365203609),(644,10551929453568162258970),(645,113261375897695),(648,968361891486449817),(652,194621209395299),(653,16242262243),(655,15705358563),(656,16242229475),(657,16443482301),(668,1094495120404373705),(677,124807925784691),(685,13577380161132188983369),(688,15200693613226860347424),(689,33615965075103633936962293803352315611877976113218),(690,13282160193960348811304),(691,13282196222757367775272),(692,13282196226605859799080),(696,128108541313192),(697,131957033337000),(699,1085492868750647503),(700,1139544312226742453),(718,127007486197895),(719,111225898334040836526440525),(721,13429734148749316948012),(722,2515288693821595292415957181939756),(723,13429788193594314162220),(729,127008023134415),(733,1135039063399416012),(734,1135039063399415980),(735,1080994218401956012),(736,76171219020335037466517712),(737,1135039063399170220),(751,623994928667413969166757707983),(754,940873120095320660024565923891),(774,13724918087124272185396),(775,13724936101522781667380),(776,13724936103172250435636),(781,138554908754100),(782,134706416484532),(783,138554908508340),(795,1067481768574460076),(803,28992077918),(814,14351864145614343323654),(815,1035945575932575878),(816,14499438098204019736582),(817,14647012050793696149510),(818,14315123789751604543522),(819,14942159955973048975366),(820,15089733908562725388294),(821,15089887040847405711394),(822,3449143),(823,3023169),(824,3514655),(825,3547451),(826,103916064104594),(829,1085485721589465289),(830,1040449725382910154),(831,3186967),(833,3514653),(834,1094503917571096746),(835,3383583),(839,963869287847886934),(840,576512433376870426),(841,14499591230488700059682),(842,14647165183078376472610),(843,14794739135668052885538),(844,14499591248083033849922),(845,3187043),(846,16309330098),(847,3186983),(850,3350823),(851,262473513392650549699564290058),(853,15089733908563597942790),(855,282280554095039643588122443794),(856,76473450488742895968469198),(857,3187015),(858,12802616899589953421344),(860,11806479223655571660841),(861,1292563883072208918),(862,3547447),(863,138554908508345),(864,3416379),(865,3039547),(867,14020592919508079575100),(868,711649014735487006),(872,13825720415),(874,3547457),(875,3219787),(876,2028448957264014187361744988487686),(877,3252579),(878,14647165200672710262850),(879,4722929484504475500576),(880,14942313105852063088706),(881,15052993570294320398402),(882,3318099),(884,3318109),(886,2150183031385254387290908018622474),(887,1035908187906162790),(889,32039412254177977467813894),(890,3383631),(891,3481935),(892,3514703),(894,3187027),(896,1089951383434608754),(899,3449175),(901,3514711),(904,2596457946921700691196017059119164),(905,2842911),(907,101717040849042),(909,2515266406971510306941989988876316),(910,1080944184179867760),(912,702641815480746012),(914,76473561187229983676522696),(915,3514721),(916,80273610948728),(918,1441220604597829680),(919,3394610777812726177814),(922,4722929492203003412540),(923,1139544858761240749),(924,2515288693821595292415957181939761),(929,3416427),(930,3481963),(931,968361341596418201),(935,69823509818040105039192202),(937,12323339334091656585295),(938,38690238422652149052342320),(939,4722875449008146071632),(940,3121523),(941,3416435),(942,6494024117452704669832),(943,65894353330339971014951115),(948,157783945527322),(950,3449209),(951,133605092409491),(952,4665429634943430185911639445045382),(953,8412526043962317013138),(955,8560329705974331457736),(958,1085496717980852429),(960,20771641895413477735266988153133924386),(961,118211795427475),(962,8966203116541158547657),(963,132506923425997),(964,28455207006),(965,28723642462),(966,11806492703664302719005),(970,9003105606939157643476),(971,1067478470241165512),(986,684627416971264024),(1003,1085489020191482032),(1004,914325292021031050),(1020,2028448958775319035842518483009570),(1036,12765570287955625000989),(1037,1085494517682479240),(1039,819735405792378934),(1041,12885680192),(1043,927821796849270862),(1045,14315123807345938333762),(1047,981864992377716826),(1049,125903880405126),(1051,73451099037217024275710150),(1054,20106703344301110340738612848971055138),(1056,114852675792889121291599929),(1058,13355929156954310025243),(1060,1135006073687965820),(1067,1135007172125237302),(1069,14020102025498287898653),(1070,8080642292014524842119),(1071,118211392749703),(1074,1094495670428213395),(1165,133605361377478),(1166,13318999609771288756258),(1167,1089990971021230278),(1168,1504246261309063238),(1169,1504264403250921542),(1170,196819561537571),(1171,132505044304017),(1172,13893189833),(1173,711654511420612638),(1174,2629919),(1175,11843233051280771596310),(1176,4722789856972772868128),(1177,16107372656),(1178,1288079523354763286),(1179,10552519481750102482966),(1180,10551947485560401297439),(1181,3088705),(1183,1094503917638443206),(1184,316950432973831394361021431840),(1185,27717009502),(1186,97021019953568943924969520),(1187,3383611),(1188,2028448957264014187371642338213922),(1189,3481959),(1190,1914086473058533414),(1191,1058466873409683663),(1192,7302553858654636807934968194465862),(1193,968389932254576791),(1194,8855477612254001168582),(1195,118211393175687),(1196,8634112159971199967296),(1197,113813212455110),(1198,11806492703664571351065),(1199,1026937277300465809),(1200,8412670174545636294795),(1201,3547423),(1202,13893156945),(1203,4722789838828884672534),(1204,1080949679992610877),(1205,792347517355773034457530302496),(1206,118210788794503),(1207,14631026783),(1208,111225898316026436406157360),(1209,124523824041323385426673696),(1210,11437526296992653131814),(1211,1414199006833557530),(1212,1414166020477935645),(1213,1711436585998581813),(1214,118211527385238),(1216,1558314196654440474),(1217,2629947),(1218,4611978783192848351263),(1219,1139543212648366288),(1220,1044962122311065775),(1221,1139543212648317130),(1222,576512432705716250),(1223,38690238400127003149991965),(1224,1581086),(1225,963850593868234838),(1227,7932820615056929751176),(1228,2892097),(1229,119861130018911),(1230,4722789871818260496410),(1231,3383643),(1232,316941063208429076373775589407),(1233,2842939),(1234,2580767),(1235,1134987379708313724),(1236,864771402066083904),(1237,28186771550),(1239,1139531116141191322),(1240,139103590416540),(1241,139104060407869),(1243,3383607),(1244,2629943),(1245,172635338539034),(1246,2810143),(1247,2547999),(1248,963875885588070457),(1249,1139536064883155144),(1250,14362787894),(1251,3416445),(1252,16980418748),(1253,1035946125889749192),(1254,1094504467595583658),(1255,3416411),(1256,127008023118031),(1257,118211460325577),(1258,1139543210634641553),(1259,1572993),(1260,1085494517078286505),(1261,121508719665298),(1262,990912328639307915),(1263,138548934615101),(1264,1089956879381569597),(1265,13208413754460270542886),(1266,95667310641286),(1267,14362591327),(1269,8633787858466026315806),(1270,8929278060856559296542),(1272,15369224287),(1274,16309330130),(1275,133605831188693),(1276,132505111175335),(1277,8892393619499202773160),(1278,1966209),(1279,3481969),(1280,96718788498669681859010592),(1281,13429788193594314203180),(1282,133605831123122),(1283,819754099772031030),(1285,131955691233424),(1286,3383667),(1287,118211460325511),(1288,105565532897453),(1289,316950433268979299540374323232),(1291,3039543),(1292,7674750867052342616200),(1293,1044962120431968431),(1294,1630361895557480459),(1295,176475643199514),(1296,284754923422182272069789786138),(1297,13825851487),(1298,2028404384168011861222355525255174),(1299,1134993975368638494),(1300,1053947873034969143),(1301,114363102060679),(1302,13651153631026661179442),(1303,83567246254135),(1304,12322934004626561294410),(1305,927841582420582417),(1306,1058472920455176331),(1307,1058466323385409671),(1308,927847084743835709),(1309,4722789852024635015190),(1311,129206509420683),(1312,129207784136843),(1313,127008023109779),(1314,129207314800838),(1315,8892393606303452627088),(1316,96718788480624496352821280),(1317,1139543212648317098),(1318,129206240657503),(1319,114363102093451),(1320,1139544862318485724),(1322,7084261359569871495198),(1324,1666395090623021111),(1325,13651135613328945856594),(1326,9335079442422691348680),(1327,34714232180086052712446159812967899255549509206050),(1329,139102986403957),(1330,1103508916728930511),(1332,139104060407989),(1333,1414193508939915290),(1334,139104597278829),(1335,1103514963975757970),(1336,132505044328646),(1337,76473524199155247959220377),(1338,238048294354986),(1339,1085497268072218825),(1340,132505110683753),(1341,1139545411738575036),(1342,14429085719),(1343,1040449725315375251),(1344,9298086821201158496334),(1345,1058466323049865370),(1346,114852675792884724251983932),(1347,864726316652879897),(1348,118211393167510),(1349,1094495120404332698),(1351,3449191),(1352,127008023109834),(1353,864776898751234109),(1354,100059853537310),(1355,1914089222441615402),(1356,8855301946026721869968),(1357,16913006721),(1358,8892393619499203035336),(1359,968389382498336903),(1360,4624931672357262328885694738677910),(1361,133605361377430),(1362,1139539913039519898),(1363,9335151511563212128460),(1364,1094498968963555482),(1366,120410617782426),(1367,1012672734756945604285477224482),(1368,1094501717474189519),(1369,38689574254288856049926223),(1370,68725584314442),(1371,127007620407462),(1372,1099011915513651410),(1373,157783945461786),(1374,8634067138824709456076),(1375,916185041101089603360561643547),(1376,73752592532275843088703636),(1377,13356005721448725102666),(1378,23287824478),(1379,10551960966121103007766),(1380,564565645462391544464620978314),(1381,4722789856972504432672),(1382,123616834470152191827386402),(1383,1089990971021189321),(1384,1139539913509396685),(1385,1139539913509298381),(1386,1950088878576943126),(1387,1292563883072307222),(1388,13577380161132188991567),(1389,7453250304037310570635),(1390,13577380161132188786736),(1391,100059182276625),(1392,120960977158219),(1393,1896072624640639046),(1394,4722789871264544841750),(1395,27918336094),(1396,25569525854),(1397,4722929496601989464156),(1398,14430126215),(1399,120960977551507),(1400,15200693646216236204092),(1401,113813011087441),(1402,12507189738243388162054),(1403,1139544860908757149),(1404,38690238400125902631927833),(1405,132502963200081),(1406,599233709292125307270466224332),(1407,1089998118048161993),(1408,1053962173599539338),(1409,7121294492848293650486),(1410,1026942225773822109),(1411,9298253513218558951634),(1412,76171292811814382176207058),(1413,1040455772629418119),(1415,139102986313901),(1416,134156727500883),(1417,4722789871818260496415),(1418,13208413748962376736809),(1419,1049465169229701254),(1420,129758144053323),(1421,13208413754460270772294),(1422,1139544860908855453),(1423,12765570287955624935455),(1424,17780452892580513814275791073520713762),(1425,6530723914526893768736),(1426,3514715),(1427,11437373169657520209951),(1428,76171292834334579537576138),(1429,120960977158227),(1430,120960976576539),(1431,936828446482432033),(1432,14610325769466728251436),(1433,4722929496601049923644),(1434,12322848430735546228806),(1435,4722789856972772933664),(1436,1139531666299707580),(1437,127008023134409),(1438,9298240006267967611082),(1439,1085497266528559277),(1440,76171182131347190535807180),(1442,76473450479738995181469900),(1443,2271899778577775247328590166507564),(1444,2271899778577775247328590166507581),(1445,544755278406032920444406988938),(1446,62871780391747587306209334),(1447,7121276478450052571190),(1448,9335079442422691332250),(1449,4722789856972504301597),(1450,20771479616325677961960456857401491490),(1451,127008022716551),(1452,2068998919981883390543564107759622),(1453,576512435524599840),(1454,14429634643),(1455,316946806048744554688024018976),(1456,1139545411738632373),(1457,1139543762471190740),(1459,114852675792889122835365948),(1460,1022603456381915942991790989386),(1461,1062978719844114637),(1462,931042135440921994812029796393),(1463,7383693401798483610300883088785451),(1464,711654505246343185),(1465,2312442308819152052944432278290450),(1466,104576031423286146071412815),(1467,4722875441310759247904),(1468,1085494518957547718),(1469,96218676338727),(1470,118210789040281),(1471,127008023060630),(1472,1666395641519685651),(1473,1139536064882999453),(1474,118211594150041),(1475,9335115476166841434269),(1477,1085494518957662409),(1478,1666456664415027250),(1479,132506990485680),(1480,132506990485703),(1481,1058466873409249419),(1482,4722789871818260430874),(1483,916177787583101432530488442964),(1484,7674696811761380884625),(1485,1085496717980950733),(1486,8560329705972183711912),(1488,6775141880085588885621298107613254),(1489,7674768884197953249416),(1492,11806492736650255728672),(1493,9335119983616638746824),(1496,11806492736650255663136),(1497,940873120095311652825176965169),(1498,4722888963654916227154),(1499,127008761233513),(1501,12765570287955625000991),(1502,1139540462862180509),(1504,6789163015433339715729),(1506,1094498968963268755),(1507,86441664338047417159204889),(1508,1026942225304133832),(1509,1035946125621264467),(1510,6494033124652764766344),(1511,1139544862318100653),(1512,129207314809039),(1513,1044962122311327951),(1514,130303806234762),(1515,128107064975561),(1516,2434178864865468816033824912195636),(1517,16617053857906804222948496783695994914),(1518,277328793864097631546246447120),(1519,13893156939),(1522,1139544861915447469),(1524,1103511116020621519),(1525,8412701696994047139994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2335082,get4 s2335082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2335082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4406e85b31019 0x2a44406428393ce 0xc3e4f386d101ba 0x146c1b081950061) (w 0xc3c52683b7078a 0xa0c22684430916 0x20341be896f13e2 0x3764f386d101ba)) (q (w 0xa0e24181950915 0x27ea06ec4ff01b9 0x10c2187c1a7047a 0x26c0cc437f87c2) (w 0x13142368bc88847 0xa5413a46458992 0x1d062fe85f70da3 0x1de62038b010809))) (q (q (w 0x17f23bdc59b0c5d 0xa542fe493d889a 0x17f24b7c44d0bee 0x25be226896f04ea) (w 0x251611a89451761 0x7224bfc32d01b9 0x26562a6855503ba 0x55a4d6c97f10a9)) (q (w 0x5dc3e149b58226 0x27a605580f093cf 0x27be5c2847101e1 0x1f24d6c4f91359) (w 0xddc4ca49f184a2 0x163c5ea858893e7 0x28561be85549413 0x2e1407884430165)))) (q (q (q (w 0x1ed615d82c30f6a 0x1c043da81731441 0x1c840cd81a512de 0x217442847b5903e) (w 0xcac27e897f0f6a 0x55c08e811501f2 0x3741938823135a 0x1ed627d897f10a6)) (q (w 0x208e27d897f10a5 0x101c20183970c89 0x27941e2811d0c8b 0x254c264485d81be) (w 0x21724f2c3c5023a 0x214406f89e51066 0x25fc06e87b51046 0x214a06fc4fd135a))) (q (q (w 0x37c08d815701b6 0x13ec4d6897f01ba 0x1ed61be899481bf 0x17b2361c6c30bd9) (w 0x54406e483384ce 0x54c06e485181be 0x2a8420340dd81be 0x9a41b540df8806)) (q (w 0xfa421941538692 0xdae3ad85ec84d3 0x102219c2670555 0x215424380df089e) (w 0x37442c84f910be 0x239a020c85112fe 0x376297853117a6 0x122a06fc2c91205))))) (q (q (q (q (w 0x149c512485186fa 0xe642454855869e 0x25fc0208a2290b3 0x21763ad85ee8083) (w 0x29c2020c0411045 0x11245a8437586ea 0xbfc175482386c2 0x145c2f5497f84ba)) (q (w 0x162c1f2858e935b 0x142e285800093cb 0x28863ff81670f35 0x288e40880fd0fdd) (w 0x251ec5ad0b15 0x192c2e54a4d8082 0x295e32b8ad894a7 0x298617d8a750c8d))) (q (q (w 0x202c004800d0d91 0x26a2533c80b001e 0x222c004800d001e 0xa3c15982da94e3) (w 0x14742aa41db83b6 0x29d628e854e8567 0x1872546c46d08a9 0x87c31d4a7b94f6)) (q (w 0x2a862db830e843f 0x2aae0fa85b10b15 0x22ea30dca7b0c35 0x1fd253dc413083a) (w 0x1f0a56cc4d109a6 0x1762580c8e1094a 0xea41fe4b0d8b52 0x132455683cc87fb)))) (q (q (q (w 0x1f9426e88e2879b 0x2a0445e44c995b2 0x2ab628b88749503 0x1d403e83ed00bd) (w 0x1b1e4e386c695b3 0x2c422dfc3ef0b7d 0x164c4074b118bfe 0x18f42df863e9687)) (q (w 0x90411e8a668b7f 0xfa44e184f096cb 0x28f25c4c4731706 0xf643fc4b9f83ea) (w 0x172c10481d5050a 0x192c2e6862f0c5a 0x2e9608c84c48ff3 0x144a5d3c35b0861))) (q (q (w 0x15642e64bad8822 0x15341cb89f8975f 0x299a5dcc56f0a9e 0x3ba5dfc24d04a2) (w 0x29942bb4bc3805e 0x16a45b08a5094cb 0x18f45c4864096c3 0x2cfe2db8b3e9713)) (q (w 0x16dc5c7823d0ff5 0x28f42a382289793 0x1eca5eac5d90426 0x1ff401982c301ee) (w 0x2cc08f8329000a 0x69c0d684c515de 0x144c26988070576 0x1e2c36a8727067a)))))) (q (q (q (q (q (w 0x196c1ad83e90c8e 0x104218818906fe 0x5bc17984090ff6 0x1ffc18e87d30f26) (w 0x16dc5e48b89062e 0x125440240b39016 0x20544fd8a6517c3 0x202c2bb84e10c76)) (q (w 0x404042851294cb 0x2994403808589a6 0x5bc05980410cb6 0x69c40487f70f26) (w 0xc743e982190812 0x2f245c483170ffe 0x212059c80b0b6e 0x196c0b988090fee))) (q (q (w 0x5be026811e810b 0x1ecc3c184bf16a2 0x202c24a84a5100a 0x138431d846f102a) (w 0x1041b08085100e 0x1f4c3ff80b30856 0x2f245c4831d062e 0x2162db880b0812)) (q (w 0x1fea059c5a90c79 0xea44034a6596ca 0x2f261d484b496cb 0x1d5a5f1c42d06c1) (w 0x1e4a3abc64b0b26 0x13444034be782f2 0x2fbe37b892297db 0x6fc13a800b1411)))) (q (q (q (w 0xbcc0a141c18382 0x7042a74bf18fa6 0x2ca410b8a670ada 0x70628e85010b1e) (w 0x20525f9c4a50f65 0x2fde4028bf5892a 0x121c1c24bf986fa 0x7ec0df803117f7)) (q (w 0x13c5fc851d14ce 0x2e741cc8bfa97fb 0x26c5fe81a703ea 0x1c051827104e6) (w 0x299a5fecbf90a3a 0x15b432085db0432 0x69c19481fa97ff 0x9d45ff85731803))) (q (q (w 0x1d3c58387950c2a 0x21c1e5835b07c2 0xe0c3bb85851016 0x13c5fe86c906f6) (w 0x24aa3a7c51d17f2 0x1b0407c82eb0286 0x8541098ae7131a 0x205c3248c0114ce)) (q (w 0x185c23b861304ea 0xd844fb84490bee 0xdec091874f077a 0x202c5fe86c90706) (w 0x7b440a8bf90a3a 0x11523a7c25b009e 0x1b22495c385000e 0x24aa5fec38308a2))))) (q (q (q (q (w 0x1b225ffc361077a 0xd541bd834508a6 0x17f45028bfd17fe 0x202c2c2804f0e9e) (w 0x1b223a7cbf90a3a 0x1d7c5ffc4530792 0x299c0df87fa8ebf 0x17f458382950b62)) (q (w 0xdec018875f0bee 0x2fe4405835706ee 0x14743a789e50b16 0x1c04d8bfa8ebf) (w 0x69c51e857297f7 0x1b241c181c30eee 0x17dc30b861317f6 0x162c5fc83c90892))) (q (q (w 0x27943af8361140a 0x2fee28e880b0e9e 0x18b431784d517e1 0x11dc32489430eea) (w 0x3fc2fb88170bfe 0x1240268385088a 0x201c1e58503000a 0x1d7c1b089f717f6)) (q (w 0x1d3c2c589e50b22 0x2fe4401851d1016 0x185c0e0474f902a 0x281422280ff0bee) (w 0x1fea0e0c51d06b6 0x14743a7858f03f2 0x7045d58b068ebf 0x140428e880b17fa)))) (q (q (q (w 0x16bc58341c18e9e 0x24ae28e83611256 0xb243ff84d115f1 0x1ff407987b3064a) (w 0x9bc147829303f6 0x164440b81c30c92 0xd6c2c78501042e 0x1eca147c51d140a)) (q (w 0x11c4079c0f30936 0x184c2b985f703ce 0x9c495828f0b52 0x20143bb83850046) (w 0x202c403875f0382 0x140440a8bf90a3a 0x184c0e141e78e9e 0xd6c22485f70c2e))) (q (q (w 0x124424c86dc851f 0x1d4437a8ba10de2 0x1e43c984150b96 0x20442b9865103c6) (w 0xf445cd83f107d6 0x155c011828f06c2 0x20140918777070a 0x15d440488011016)) (q (w 0x20545fc880306c6 0x163c28082170b22 0x79c254851d0e9e 0x2a2c02581c08247) (w 0x1d3c2c781e70246 0x18d426341238a3a 0x17dc2fe8b07013e 0x25c07941c188a6))))))) (q (q (q (q (q (q (w 0x6fc50440f3832a 0x140410b861514ce 0x3ca0f3c51d0b1e 0x1e540f38b070d7e) (w 0x20143af86c90382 0xddc1bd839b0062 0x1d3c280812306ae 0x3ce28e880b102a)) (q (w 0x48e2d5856b06c1 0x48c2b983551651 0x9bc2fc8a050c2a 0x7dc280899514ce) (w 0x202c002804f03f2 0x24fc28e855503ba 0x71c36441c181e6 0x17dc2fc81fb0146))) (q (q (w 0x1b242288be083cf 0x185458387fb038e 0x6b40f388150c2e 0x3cc28e85551016) (w 0x132c32041c18382 0x21604285da83cf 0x70453381f50ff5 0x24fc28e855503ba)) (q (w 0x1e43c941c181e6 0x17342e5822b082a 0x200c28189430ea2 0x2ffc1e38049100e) (w 0x17dc3fd81c70d92 0x19441ce839f0c2a 0x2054408857314ce 0x7742ab85a90b62)))) (q (q (q (w 0x163c079893f0aaa 0x14740e0858b0b22 0x6b40e2827480f3 0xd5c30f85f90ff6) (w 0x24fc2aa81dd0ae6 0x27942e181ad01e6 0x14740e0858b00f2 0x17dc2228be080f3)) (q (w 0x48c40a8a670c2e 0x7744058079147a 0x162c079893f0aaa 0x281203cc51d0382) (w 0x28f40918a6704e2 0x24fc2aa81dd1016 0x14740e0858b01e6 0xd5c41b41c580f2))) (q (q (w 0x9c453385b1160e 0x15540ee880b0146 0x7042c580f3127e 0x1e60e280790a3a) (w 0x7d653385b10c3d 0x7d40d686150b85 0x71403c85f9140a 0x7740e0858b13ca)) (q (w 0x1474079893f0aaa 0x3ce026812680f3 0x24620e0c2b90915 0x190a0e2c64d0ca6) (w 0x1e220facb83063a 0x2e520fbc517129a 0xe742b9426f8202 0x125424b87ce851f))))) (q (q (q (q (w 0xae625287c08527 0xa542fa80a304f1 0xa4c15c88d084f3 0xdee05084868573) (w 0xe6624183991395 0x17220ac0d91009 0xad436843f187e2 0x111424385f70136)) (q (w 0x1e440942b5940a 0x56e0ad8bc68923 0x212a24bc16917cd 0x93c5034499864a) (w 0x2bc07b449b8492 0x17d65198798898f 0x4ea30cc61906c1 0x131c077829702aa))) (q (q (w 0x34440f46bf815e 0xe7c07b46d1819a 0x86c31b45718ae2 0x1bd602487d88c6f) (w 0x2d3a24cc3230931 0x125c51042d385a6 0x34e06986d0892f 0x2ec227ac61309e9)) (q (w 0x141458f46d18c9e 0x1d7e00787728e9f 0x2a123b9c64916cd 0x6bc55047778c96) (w 0x1f663248a008f2b 0x2eb23fdc19310a9 0x14cc09148378cae 0x212e32d895c8247)))) (q (q (q (w 0x2dca42ac9f5160d 0x14b45ec492b869a 0x1bb61a586ec929b 0x7d24a2c6591289) (w 0x5ec35f41f5835e 0x25763288b6c8d7f 0x2d52500c64f1425 0x14ac3c04a138a56)) (q (w 0x20f6294883c8f03 0x29ca2adc6570ab5 0x192c2064a2189d6 0x13f627e8836881b) (w 0x2aca187c1af061d 0x19344c748378a06 0x1b7e32786de931f 0x158a519c64f14c1))) (q (q (w 0xbe449845638ca2 0x198c33c806a947b 0x29860af87f48cf3 0x29ce502861f0bf1) (w 0x2a160028007023d 0x1912550c5170a7d 0x152458b4ab38786 0x104c3f040298052)) (q (w 0x85c0fe45498f22 0xf2a57cc585009e 0x14cc1a243cb87c2 0x14c429985d8960f) (w 0x2ca6027865e963f 0x153e2a780310ae5 0x15ce48285591231 0x162c2c4804f03f5)))))) (q (q (q (q (q (w 0x159e48e8566969f 0x170a48ec3c31251 0x18fa5aac58b13ca 0x3c3944b67863e) (w 0x2db647b8009001a 0x16025b9c3a9096d 0x16dc0424b958752 0x2e862378486810b)) (q (w 0x17a220ac4150f65 0x186c5e74bab8872 0x12e42414bad8b6e 0x34007819a9763) (w 0x189a5e3c52f0012 0x11342fb4bd98ab2 0x2f862268aec8bef 0x17aa5f3cacd0dc5))) (q (q (w 0x1d643b94bf18eb6 0x192457487728eb3 0x12cc588863097f3 0x250c59287751623) (w 0x99c1564bfb8f16 0x12c0278a8a97fb 0x1ede19687b697ff 0x3e421a86c305e1)) (q (w 0x65a361c4c5097e 0x1f92600c00f0012 0x1f02601c10b01fa 0x2d6a602c0c70172) (w 0x42c3e946538ca6 0x2ec4364c078202 0x1bba05dcc050f72 0x239c006800f0012)))) (q (q (q (w 0x239e21485dc8ddf 0xaba602c64b0f11 0x3f40ad4c09818e 0x302e211848682b7) (w 0x303616181610679 0x303e06780d7032d 0x95a419c4391065 0x2c13a425783be)) (q (w 0x2b2e1628aca9823 0x1ea609c0910969 0x1b8260ac2210436 0xb444254c1789ae) (w 0x306e2048bd09833 0x167a184c309155d 0x2ecc5ad459f882e 0x136426b86e2955f))) (q (q (w 0x30760f68b549767 0x2c2a60bc4d9182d 0x6c0de41c7838e 0xb1c15f866a9617) (w 0x307e029813a857f 0x1692610c3c50c89 0x1d142be4c2387be 0x309e1e18aee984b)) (q (w 0x284a1cfc39f00f9 0x54a614c49d0942 0x652615c49d0942 0xf142014c2d878a) (w 0x30c6083865c985f 0x13fc17d864f166d 0x30ce44289c102d2 0x201234ac6951661))))) (q (q (q (q (w 0x270459b4b319866 0xe261c486469867 0x30d627f8169166d 0x1632519c0411465) (w 0xe3429e43b98772 0x16ac1de858c986f 0x1b2c0a4833c9873 0x30ee4a186911476)) (q (w 0x115261ec0170561 0x2cc222ac5fd140a 0x273c5884b31865a 0xc945984b11938e) (w 0x30fe02086469663 0x1972620c33f0daa 0x7b41144c438186 0x541c886d8988b))) (q (q (w 0xf7401b846b0106 0x4b40a785130c62 0x19c43938775025e 0xbb436289470d06) (w 0x13fc18280fd09ba 0x15b458640838c9a 0x8ac56588d0825b 0xf76442865b10da)) (q (w 0xbd4235c41717cd 0x2b2c61a8653093a 0x231444d88d11382 0x221432c886d1052) (w 0x196c0208c32988f 0x2e3c4e14c33910a 0x259c1718a3a9893 0xf7602083dc9897)))) (q (q (q (w 0x2cda626c02f00f9 0xbcc627c0410cb6 0x189a628c9c1110a 0x250c332876b03ae) (w 0xbdc083865d1596 0x312c06180bf05ea 0x133c2594c538caa 0x67c37f86e1087e)) (q (w 0x127431381d70d2e 0x2b9c3b589cf0942 0x315632a8acb1286 0x22bc1b08427008d) (w 0x19c1e889930f42 0x1974370803500c2 0x189c0eb8665033e 0x250c3b584a1093a))) (q (q (w 0x231c462889b1596 0x230c43286551052 0x2fc0618c5318aa 0x231444d80411896) (w 0xbdc32a85e11052 0x23444e08c3305ea 0x21b431f85ff0c26 0x2672023c805110a)) (q (w 0x2332457c5fb086a 0x22bc31a8b8f188e 0x266c1c5810b0cb6 0x132c2748b831186) (w 0x231c1ee8c51008e 0x2cc44698805110a 0x10432d8930808f 0x23462698818915f)))))))) (q (q (q (q (q (q (q (w 0x1f8c44282f91865 0x11843084047808e 0x24c634f86648c23 0x2fc061803b0cb9) (w 0x264e0858935131a 0x22144cdc9c11875 0x196c43688cf04ce 0x30ce0208805110a)) (q (w 0xb0411481b50555 0x264c4c6866503da 0x1af43c586710216 0xb0421949938c8e) (w 0xec11487fb036a 0x263405f80c303da 0x230c26180f912ce 0x17ac2f684351326))) (q (q (w 0x2b9c323875b0d7a 0x99c41488c51136 0x18fc2ff865b119e 0x30cc17982f705ea) (w 0x234c436804107ba 0x11c40288851662 0x264e0208ae687bb 0x21b2619c2ed0d82)) (q (w 0x10412d88851336 0x221432d83dd100a 0x190c0c183f09337 0x6b414a813f0286) (w 0x9dc005809f012a 0x8841f8427784f6 0x25409f81430306 0x9e43a0800b013e)))) (q (q (q (w 0x9dc31f86410be6 0x266c17982f90fc6 0x221459888d307ba 0x99c02388ce8443) (w 0x56a023c86d04b6 0xae20adc0fd0ed2 0xf4c36c42218442 0x30c01e827788ba)) (q (w 0x1d3c2598513017e 0x19c45928727126a 0x42c32d82ed0d8a 0x13a45c188c30716) (w 0x231c462889b0082 0x9e626588051052 0x197213dc0fd143d 0x2b1c05f80c3006e))) (q (q (w 0x19c4097820b0cca 0xaf417686c50d06 0x226c19f833d0582 0x22144368829118a) (w 0x9ec32d80fd0996 0x221443682790fc6 0x9da01bc041100a 0x144c05f80c30076)) (q (w 0x53c178874f0966 0x1a1c4a3899f0e4e 0x4be08586cb0da6 0xf417889a30e9d) (w 0x2fc061865d0076 0x3132105c10b029e 0x1e844668183085a 0x82c33282310466))))) (q (q (q (q (w 0x8ac41488c51136 0x8c41d4841e8417 0x67c56686fb03e6 0x1b8437186990d52) (w 0x144c021845d07a6 0x1c8c178874f0966 0x1a2434386c1139e 0x4bc4e083410416)) (q (w 0x230c1c5810b0cb6 0xbd43f184e91706 0x226c01b82f705f2 0x21b441488c7118a) (w 0x1042658805110a 0xbdc22e8bda806f 0xd041e984b30552 0x273c3368c0d0596))) (q (q (w 0x1a24345812f0502 0x42c49a872f0cb6 0x13a45c188c30716 0x20a446388c51136) (w 0x56a097c2c30996 0x2ec09787e305f2 0x88402080370f82 0x2cc4469886d008e)) (q (w 0x20140b48805110a 0x17fc5284037910a 0xde1968036808f 0x2ee365894714d5) (w 0x4be49482690805 0x2d6a0adc65117b1 0xc9401b420b89a6 0x150c1c78568806f)))) (q (q (q (w 0xdc42942218a7e 0x9a60818c30806f 0x17ba13bc0bf1885 0x6cc13cc5eb0c22) (w 0x1994335869b0ece 0xa5655b8a7684f7 0x67c0d986050bd5 0x9d42fc42a98e62)) (q (w 0xe3e05182748597 0x176a1eec6130c7d 0x42c58843f18b52 0x196c61a441f89a2) (w 0x163c02586448a87 0x17ce1e18a090ad3 0x107e08589bb083d 0x129e34c870f094d))) (q (q (w 0x1846108821b0b19 0x214a215c42b17c5 0x1b7a341c0370652 0xa5c31e468b8082) (w 0x10b453b429b8536 0x189c232860e8df7 0x15ac21685dc8c1f 0x1da637d8b868e1f)) (q (w 0x1f6a139c2731789 0x134447047a1858a 0xd3423f47c19232 0x8c41a048058692) (w 0x1422429c2c11053 0x1992436c0c715ae 0x10443d44885857a 0x1eaa463ca7b0f3e)))))) (q (q (q (q (q (w 0x1254488499b80ca 0x2cca4ddc513083a 0xa1c3dc49c189a2 0x2a1c3dd4287945e) (w 0x346004a09945e 0xee62d783b8943f 0x259c592847d0965 0x27d44794a2f8f16)) (q (w 0x123c26d894894f7 0xb143cc44db8926 0xf242c64a878f5a 0x1ebc26887a295af) (w 0x2cc65f688169623 0x1c6a599c65d0e91 0x20dc4524b8791aa 0x19aa5e2c34d113a))) (q (q (w 0x42c5174307860e 0x2f6e12d8690945f 0x2f8e45881010fc1 0x20543fe82c5166d) (w 0x230c063886e97db 0x18c41ed8b489187 0xf4c25a462d8c5a 0x133c5738b5b139e)) (q (w 0x300602c81409693 0x2c8a618c40900fd 0x16c09e4b2385e6 0x300618e8c00986b) (w 0x3ce1f9809301e5 0x30ee27180b10279 0x4fa621c0af01d9 0x209a623c0af0636)))) (q (q (q (w 0x2d82413c119022e 0x15b42ee4c4b8996 0xb5616a8bc098a3 0x2532065c6810195) (w 0x15bc47346818726 0x14c03b456f84a2 0x3ce07981409783 0x21e2629c2670d21)) (q (w 0x5e43c84c5589fa 0x10dc2594c5782e6 0x11d40774437896a 0x316e01d866698b3) (w 0x317645c85931175 0x22fa3d0c7a10fe5 0x2db262fc86b058a 0x1902630ca07058a))) (q (q (w 0x5cc51e4c6389d2 0x229c4a44a3d8cb6 0x4f2632c83b11da 0x199a10ec321043a) (w 0x295a633c10d021e 0x1f725dbc363176e 0x134c3ee4c6982be 0x4241d784b698d7)) (q (w 0x8461088a1e98db 0xc5c5d641e383c6 0x57c0b3879098df 0x11563af84548f23) (w 0x1e4a530ca61102d 0x2b1a3c8c79116e2 0x1b1c2ed4b7182be 0x31c62998b4e8d8f))))) (q (q (q (q (w 0x31ce3d78065102d 0x31d60b481630f75 0x31de0b481770f65 0x115263cc31b14e1) (w 0x1ec222ac00f178e 0x1f4a3d8c16302be 0x5b63d887b302da 0x1ec63df84a5117d)) (q (w 0x104c3d684a50f1d 0x246263dc5130f62 0x134463ec7d1094a 0x10444994c7b98f6) (w 0x1eca3d8c5130f62 0x1e3a63fc16702ea 0x31fe63f879302c6 0x31764608c5d0c65))) (q (q (w 0x2d3a637c1ad18dd 0x31ec5804c818b52 0x320e08588e298f7 0x13ba642c3e50bb5) (w 0x30b433e4c8787d2 0x255414785b315fe 0x14dc1be80dd17a6 0x1cdc2df428f8a9e)) (q (w 0x16fe18b8be48a9f 0x1eb230ecba10c39 0x1f9233ec8bf00ca 0x2baa39bcac7126a) (w 0x65c2c749558b26 0x2f963bb88dc9743 0x16f42dd83eb1829 0xff628183fc8b77)))) (q (q (q (w 0x2dc22dec4f911a1 0x141463648d189fe 0x167e325859e8a0b 0x27ea328c651175d) (w 0x14a42b349fb963e 0x2dc60d68bac8acf 0x1a525a3c52b168d 0x14ac61146958a56)) (q (w 0x2e1e44e8b86975b 0x20a140c4ff0501 0x644132408382be 0x13fe32689c084cb) (w 0x107a27dc4fb1375 0x196452f441f89f2 0x27062818bc89377 0x1d5252fc6551595))) (q (q (w 0x13e427f47558c96 0x10de281843689f3 0x2e9a20fc64d083d 0x85c50f44ff86ae) (w 0x2b2e402889a8a07 0x2469c49511a5 0x740a94ba78652 0x284c3fc4baf8a7e)) (q (w 0x21440ee828e8ff3 0x12fa147cbd3142a 0x2cec1b04bc9889a 0x244424a88cc9677) (w 0x308e26988e0982b 0x30b66038c03100d 0x1ffa5aac19716a9 0x1e6a636cc7518ee))))))) (q (q (q (q (q (q (w 0xbec60c417582ea 0x306644889130f96 0x100a63ac4730bf5 0x2cf45774c89809e) (w 0x60c60f4b3d8786 0xdc44d78360983f 0x5d60ba87ba935f 0x300409f831b001d)) (q (w 0x2ac016802f1706 0x125424386829917 0x31a663487fe991b 0x1052647c02d0019) (w 0x17ea20ac0b512ce 0x60c09d4c91888a 0x31ae63588869927 0x32560b981690fa5))) (q (q (w 0x5a44014c6998d2 0x13a42614c979106 0x22340b4880c9933 0x221c5b988829937) (w 0x5a43644b73911e 0xf43764c9d9352 0x67c00a8c5a993f 0xb34167820318b7)) (q (w 0x259c51e85430712 0x9fc5f34ca185f2 0x2d24348841b08ba 0x40410585bd067a) (w 0x250c36582f9147a 0x2aba105c78b164a 0x1dd436f82fb09a2 0x22c495427f9286)))) (q (q (q (w 0x2abe27487f28dbf 0x1e2c5928b5d0965 0x2f9e03483aa96bb 0x2d72651c32910c5) (w 0x17ba5aec967016a 0x1ffa652c1910326 0xb3c4144ca795ca 0x292c1098b709053)) (q (w 0x292c5394ca99902 0x66c0cb81a50332 0x2bce1d18af29957 0x10861ad8421056d) (w 0x3202656c5ad061d 0x3122640ca4b0426 0x15dc2024c498c72 0x10062bb8400995f))) (q (q (w 0x2f72357c2030d5d 0xcb40004cb1859e 0x27c05085fc9967 0x5e40bb878e996b) (w 0xadc42c89868f1f 0x46408b8c9c996f 0x32ee4fb84ee9973 0x315c3ee81710f35)) (q (w 0x202c0b4888a82e3 0x30be2148c2e9117 0x107e36082fb083d 0x31c25b3c21f16cd) (w 0x324262bc52f035e 0xefc25f4c718c26 0x14c429985d69923 0xa0c0cd8a14997b))))) (q (q (q (q (w 0x2af2141c37d1486 0x28d428d4a439922 0x3246192850a946b 0x27e411380210391) (w 0x15ac2ee85530742 0x72606d876e8043 0xe860cd81a316a9 0x120a5aac3cf080d)) (q (w 0x19bc19d4cbf872e 0x2cae5958a2c8cdf 0x238a660ca0910cd 0x330e48688c11382) (w 0x236a662cac51381 0x1045f64be597ca 0x19243258910998f 0x200c41b880e9993))) (q (q (w 0x1045dd4ccb900e 0x333649a87131777 0x1dda667c0b5086a 0x12943dd4cd185f6) (w 0x1c9c63d4cd3912a 0x31ee02086d10da6 0xcf411586c70d99 0x334c17d828718f6)) (q (w 0x13fc64346c79536 0x5fc54d851289ff 0x2d720bfc04102b2 0xbec6634c7b8216) (w 0x5a44474c878ffe 0x335e0b4888699ab 0x33663d18179110d 0x203a66bccd7100d)))) (q (q (q (w 0x91c2854cdb99aa 0x201c0ae87e499bb 0x4041828c1299bf 0xb943bb4ce18082) (w 0x2c943ba857f1382 0x30143c589430e8a 0x338e02085930c96 0x2f924f3c9e7110d)) (q (w 0x2fea5f2c88705f6 0x24ba5fdc04117b6 0x24be0208c0d0172 0x32ca583c52f160d) (w 0xd5c2774c0d8082 0x10d441b4ce586aa 0x1514067874099cf 0x2c4a674c483090e))) (q (q (w 0x10454d84cb086a 0x2c4c67489ca9627 0x33942658c870d8e 0x303424b84ff1536) (w 0x13fe27f8cbd0b82 0x22c43d1841316b5 0x125c54d84cb09fe 0x41948041181a)) (q (w 0x42c5fd44ff8082 0x2a6c2658c870b83 0x1045d346c785f6 0x1b1e60686c71627) (w 0x2b9c2a189c71081 0x321e47088418082 0x132c17d86c7100e 0x3312674ca9b181a)))))) (q (q (q (q (q (w 0x1ffc4478cc58216 0x132c67488871106 0x33a60208a9b181a 0x132c2ed85910e69) (w 0x166449547358082 0x1d0c086857b0942 0x20545738bfb1996 0x13bc22d89f70a2a)) (q (w 0x1784265873507d2 0x10440783a91012 0x1666606847b048e 0xcbc06c8ce7090d) (w 0x132c4078c6d0b32 0x33a464b84ff1536 0x13ba2ccc2fb181a 0x176c2fd83e908da))) (q (q (w 0x91c12d85ff0b22 0x417686310c66 0x1c644cf86730eea 0x132c66a810b1382) (w 0x2a7239ac0411536 0x1662673c3e907de 0x33a464b84ff0e6a 0x1ffa27fc2fb181a)) (q (w 0x223c6068c97198a 0x13fc0208a9b0996 0x30346748cd719d2 0x14741f78cba89ff) (w 0x11b44e54599810e 0x73c51244ef89de 0xcec29f8369041a 0x188431185150a7a)))) (q (q (q (w 0x164454e83e9068a 0x43c08686090c66 0x13e436a89c7151e 0x191c57389ab17f6) (w 0x202417d84cb102a 0x203440587f71002 0x166454d8ce50082 0x30343638c9709fe)) (q (w 0x2a6c26582fb0b82 0x273c5e58bba821f 0x166467284cb15ce 0x303408787ff0082) (w 0x1f5a087c4ff1536 0xbec64344ff87d2 0x132c0878807110e 0x2eea087ca9b181a))) (q (q (w 0x2048c10b0122 0x17060208001864a 0x43e0878c0d1921 0x330a277cce709dd) (w 0x1040e284cb158a 0x7142cc84ee838b 0x205c08588fb19ca 0x43e08788e3181a)) (q (w 0x71644182fb18b9 0x2fec4e082fb111d 0x13be0208ae7139e 0x224444783a919c5) (w 0x1b1e4fa8b3a8c13 0x13be5fd84ef1471 0x26ea39acae917c9 0x20e4483890b0942))))) (q (q (q (q (w 0x1f5e66486330a56 0x20444888b851831 0x1f5c41b8593086a 0x2f1430482fb0c66) (w 0x1b544e3810b038a 0x33243238ae709de 0x132c39a84cb0082 0x716020810f1992)) (q (w 0x712277cbbb1995 0x1d1c60c41c58b82 0x12843c046099022 0x278a3a3c8350e6b) (w 0x249439a47d78372 0x12c41a587470ab2 0x1cd602089cb086a 0x1cd435c8cb30ffd))) (q (q (w 0x18c407c810b0c12 0x191c36a8bfb0c66 0x2a3c57389c7139e 0x2572304c0411356) (w 0x295c24e8a130c56 0x22342ac84110942 0x208444188811122 0x1dac30482fb05fe)) (q (w 0x332402089430ea2 0x205428887ce85ff 0x107c0ac817701f2 0xbec573827f17f6) (w 0xbfc48888950082 0x132c2798ce50b32 0x9fe0e2810f1992 0x10d45dd83271029)))) (q (q (q (w 0xeac1b487d685ff 0x1fdc3fe84a1093a 0x2044404880d1006 0x12cc258810d064e) (w 0xc8c4e584351776 0x273c672827f0996 0x16644d58a8f15ce 0x1040878cc9038a)) (q (w 0x43417f89ca821b 0x33242658ae7139e 0x7142cc8ce504fe 0x189a086c041021e) (w 0x1e045098631050a 0x1a6c28c853f039e 0x12842e8849d1056 0x2a3c206841114ae))) (q (q (w 0x26ac4e387510ed6 0x17842658ae71286 0x20b446a889d0aea 0x166446c85591162) (w 0x43c46e8cc9038a 0x436020810d11c2 0x1d3a0e2cb431021 0x9fe02081690d6a)) (q (w 0xcac1a082c310fd 0x1ebc39582350daa 0x5ec0be817f0fa2 0xea413f881702b2) (w 0x19644608411121a 0x1045b4417f91c6 0x55c06a87d085ff 0xbfc39184fd02ee))))))))) (q (q (q (q (q (q (q (q (w 0x2d5c4d3811302fe 0xea413f88170392 0x13cc2cc8411121a 0x196447188c10996) (w 0x43c0868913112e 0x1f4407c851082ff 0x273c0ac81770966 0x1042658ae716b6)) (q (w 0x9fc4d0881684ff 0x33944e58411086a 0x196446088e30996 0x43c0868913112e) (w 0x104000804102fe 0x4365ba880e8003 0x2372087c32910cd 0x9fe458817f8822))) (q (q (w 0x10441b88190fd9 0xbfe0208ae7139e 0xddc2a981c10041 0xb445a9440d8ad6) (w 0x220c45f87e10f7e 0x2d439b441f8082 0x270421a880f090e 0x2b9c4e78c0705fe)) (q (w 0xbfe020878b0ce2 0x13ce42c8ccf0731 0x250a2ccc37912d9 0x5cc3f246098082) (w 0x16f43f0462b910e 0x325c5ae45bd9162 0x10460389d71006 0x275c63482fe8cb3)))) (q (q (q (w 0x1966265865905ff 0x27542788bdb18e1 0x300c03287a319ba 0x221c3f2880705f2) (w 0x1044eb86591162 0x22ea32ccc0d0002 0x220c3f08c970416 0x275c4598899104a)) (q (w 0x2372105c2ff0082 0x31a410588b116ee 0x30344eb84cb0cb2 0x32f45c1420b8082) (w 0x26c2fe42ff881a 0x2e9c206c4870e82 0xbfc28f84ef086a 0x2b9c4e78b5b0812))) (q (q (w 0x82c60689d70996 0x103232cc0410002 0x1ad621a848701b2 0x10b417f851f09de) (w 0x132c636888b1706 0x125c10589d70002 0x275c32c8ac5181a 0x20f4307442d8082)) (q (w 0x196619e82f705ea 0xb1407a80d910dd 0x60c01786590576 0xbfc3d1876511b2) (w 0x102420584130dc2 0x1b543b58b01093a 0x132c323894316b6 0x235444e86290bc2))))) (q (q (q (q (w 0x2e0c1c588e1105a 0x335c17fc04111ae 0x421688b1110e 0x10b61058c0d13ae) (w 0x1b1c06c851f0819 0x1ec42778435090e 0x2b9c3c589cf0e4e 0x2eec08646598082)) (q (w 0x132c32c410d8082 0x196600084eb09da 0x1b1c21a8ac50219 0x13ac27689d70996) (w 0x1ad4636410d8082 0x10457389cf09de 0x196464b810d0a3e 0x30344eb80010996))) (q (q (w 0x194a086c42d0416 0x238446e8cd70822 0x3034216810d1162 0x53a086c0410996) (w 0x1c3a105c0410d76 0x33c077442d848e 0x22434844ef8156 0x10417c8ca112ce)) (q (w 0xd8419589f28cb3 0x14cc1f780ff065a 0x1a46043851d16ae 0x1045f180a9083d) (w 0x122c05a8ccc8153 0x1e43638377086a 0xcf4168841480f3 0x1f4c40a82f917da)))) (q (q (q (w 0x121c05a8ca715ca 0x273c36a84b3086a 0x301c23d8ae70c8e 0x1e41b044158082) (w 0x147429983ef01fe 0x1e600084cb010e 0x13c220fc5a9171d 0x21c28e83ef01fe)) (q (w 0x13f415b87ee87df 0x273c39380a91032 0xd741f48ae70f16 0x272c21a846d09e2) (w 0x2a602089d70996 0x2372223c355088d 0x3543938cb709fa 0x129419e87c30da6))) (q (q (w 0x1f9443782f9058a 0x2a445888e1110e 0xd744eb84cb0656 0x272c23684f107d2) (w 0x408683ef088e 0x201c60186588153 0x20b447088870fca 0x2a420a889d11aa)) (q (w 0xb2a054c9d70996 0x2e0c0d8852f0a6a 0x2c8c18542cb8656 0x1042d481d9083e) (w 0x284412b807e882b 0xcb409ac0f5026a 0x354017832b132e 0x10543d888c702f6)))))) (q (q (q (q (q (w 0x2d6c3c584090e4e 0x10427689d70996 0x1eec06a8cb68967 0x225420884a51122) (w 0x2d6c25984091106 0x1a4427589d70996 0x724165804106b2 0x12ce00080a9021a)) (q (w 0x1cac05a8ad510dd 0x96c24581b50382 0x17e41bb803109fa 0x18d44588b8311ba) (w 0x147403c85330b52 0xc600084cb010e 0x10446b8c7b1015 0x261c27987fe80f3))) (q (q (w 0x10463d41c1882a 0x200c2088810882b 0x10240e0841509e7 0x5fa0e0c04116b6) (w 0x1042658b5b05fe 0xbfe166866482ff 0x704458817f110d 0x275c26580791706)) (q (w 0x12cc018800109da 0x13c2018c10d0152 0x111c4e58ce708da 0x1e62d489b1010e) (w 0x127452b87390ba1 0x1fac25084110ab2 0x1fcc3f387df0fde 0x1d4459288190b7a)))) (q (q (q (w 0x18ac02089430f16 0x10d423684f107a2 0x1e41f784471396 0x275c2ba86290996) (w 0x1e6000810d0062 0x94407b878f02e9 0xc745e381df03c2 0x107c185831b026e)) (q (w 0xd14583836103b2 0x13ac27681590b52 0x222c0e482ca8153 0xbc26341379706) (w 0x24fc0ee81db0ebe 0x18d42fc849718da 0x1a441bb85550b62 0xd640ac80870a3a))) (q (q (w 0x18f409c8074810f 0x8ac19c86270bfe 0x1dac52b85d10b22 0x13cc4a185590ea2) (w 0x325c0b488151022 0x1040ac8c9b092e 0x8341d285a48273 0x127452b85d10e9e)) (q (w 0x10442ac8751164a 0x225444889430f16 0x10444488810ffe 0x31b464d802f0272) (w 0x132c6068c97092e 0xe2c4eb85750c52 0x1e40548137010e 0x21e000810d0062))))) (q (q (q (q (w 0xcac4be813501dd 0x335c06a802f065a 0x4dc04389e719b2 0x43400080790152) (w 0x62e0803102b2 0xc613a8717098d 0x2cda03cc9691121 0x11b463a40878082)) (q (w 0x4360208b5a8153 0x1d2a09ac04114bd 0x5a440a41378db6 0x5d60b487fc8273) (w 0x203a0bfc0411339 0x2a0445f41c196ca 0xd045bd82ae8393 0x53a0ecc6d50d7a))) (q (q (w 0x10425a414f8082 0x77602084b083b7 0x11fa0f0c0410a25 0x10425b42cb8082) (w 0xce602087108617 0x28ea1acc041158d 0x1044d543ef8082 0x12c6020878a88ff)) (q (w 0x52a259c0410f11 0x1044c6414b8082 0x12de0208966896b 0x263a289c0411669) (w 0x10413745a58082 0x16c6020881884df 0x7da2dec0410ead 0x1045da41f78082)))) (q (q (q (w 0x19660208aea8c8f 0x304a348c04117f1 0x10432946b58082 0x1ae60208c048ca7) (w 0x28ba35dc0410ea9 0x1045a446c78082 0xe2602083888db7 0x1ec2387c0411009)) (q (w 0x10451e47118082 0x1cae0208c528e2f 0x2b2a39ac04112a9 0x1045b947378082) (w 0x1060208ae48e73 0x1ad226ac4d519c1 0x26f416546b58202 0x1d2e1148a4c8e8f))) (q (q (w 0xc2a3aac0530279 0x128c371475794fa 0xc9444944a3893e 0x1e06194887a8ecb) (w 0x1d440f083df0b9d 0x7823c4c4170e46 0x266a3c5c40b099e 0x2dc334478f848e)) (q (w 0x117c04786d8816f 0x1236227848c88bf 0x5a4409832d10c1 0x1d963b288608f63) (w 0x42c46f47b18f62 0x1b543ba89ba8faf 0x193c17d8c3f0c12 0x20664e38992900b))))))) (q (q (q (q (q (q (w 0x23ee02981130279 0x24fe165848f0881 0xc2a4a1c43902fd 0x1c4c18549558872) (w 0x257659985a68e27 0x2ca211ec23d1499 0x14224b3c1fd000a 0x32240284969934a)) (q (w 0x7c40f7895c80a3 0x83c10382ee92bb 0x26361438cc092db 0xac24c7cb1310cd) (w 0xcac43c499784ce 0x267611e8b8e9337 0x2686241846f14a1 0x15824d5c5b71779))) (q (q (w 0x112c23c45618c12 0x43214ec29d034a 0x16a45c4447993ae 0x16241f083449363) (w 0x17ac16f847e9377 0x24be0b0892e937b 0x220a4e0c9ff0965 0x27fc4b849e798be)) (q (w 0xb2a4b8c4b30ac2 0xdac4c949f38e16 0x63c0c9858086d7 0x284e21485da93eb) (w 0x2cba517ca970965 0x1d142594a398056 0x192c3048af09477 0x10740f04a3d8b26)))) (q (q (q (w 0x2a062f3830a94bf 0x12c2110c2a50441 0x2a3c23f42a58df2 0x28be1d48a2e952f) (w 0x10e454dc3a90615 0x2b16437886b10ee 0x31c5fe86231065 0x1c5416f87190d7a)) (q (w 0x18ce40c86328e2b 0x20664eb896b110d 0x22c22e803d0db1 0x2c9436d85b10e9e) (w 0x3f425b84b1002a 0x22322d8c10d0722 0x7bc51246d99636 0x12dc177803b002a))) (q (q (w 0x199a4b5c9930d82 0x289649180390032 0x2b1e24784930dc5 0x193632684dd0219) (w 0x1962319c2fb0c65 0x8c417f46598c02 0x8c619f833d045a 0xbfe25f816f0985)) (q (w 0x264a565c15d0f19 0x337c4434ad593ae 0x160651d858095cb 0x28ee4eb85610ffd) (w 0x237240ccae51031 0x16dc4fd4ae58216 0x99c25a49fb834e 0x2ba632584b095cf))))) (q (q (q (q (w 0x26e65fe89b91751 0xd2c1a7857b1149 0x6e4589887a95d7 0xbd45664af19202) (w 0xb1409a8543160f 0xcb440983251126 0x23c445484170dc6 0x128443d87b1107e)) (q (w 0x245a591c915093a 0xf944848b630b7a 0x1e0c1b083d707c6 0x101464483710e02) (w 0x12d2594c8f30806 0x12c13286450fae 0x1e0c3808035009e 0x8a40f68b2912be))) (q (q (w 0x1294115822f0f9a 0x23cc47888a916be 0xb1419688130f62 0x6d448a85591126) (w 0xc944eb853715e2 0x2c8c194887b036e 0x12943e6404f8652 0x30823ebc85f01ae)) (q (w 0x10410588df01f2 0xbd42a1420b91e6 0xd410582770cca 0x22a44af87830e02) (w 0x1ec4479883f11e2 0x21ec192889313ae 0x82e19688130652 0x10141b18a9713c5)))) (q (q (q (w 0x12943e6820b0e03 0x2d7c119822f009e 0x1ec4194887b058a 0x224c48a855913ae) (w 0x1024380420b864a 0xc944eb804f0416 0x13e48a87d7122a 0x42c18584350b65)) (q (w 0xf0c0ec88df0e32 0x146c1d18587016a 0x24041478a9110a2 0x1ec448a82c5009e) (w 0x21ec192889313ae 0x171419688130652 0x24d40858756809f 0x85c2c281fc83b3))) (q (q (w 0x2c5c0fec2291912 0x10142ee85db06fa 0x10a41238a0f0806 0x13e194804f121e) (w 0x4d43c0420b949a 0x1704449823510c2 0x1ec410587ab122a 0x245c2658cd08417)) (q (w 0x10d44848c990986 0x237c16587f117a2 0x24e406380f901fa 0xcb443d88130a12) (w 0x10141b187b10652 0x82c4678893149a 0x11fc3838993138e 0x82e2e08c3f12c6)))))) (q (q (q (q (q (w 0x18cc31784690c19 0x85e304877505f6 0x233a105c4090415 0x204c3d884150d8e) (w 0x2bcc14042cb981a 0x237a20ac10b0e5e 0xbec48b84e90596 0x132c19889d713c2)) (q (w 0xcc44eb87b11882 0x19042c88adc8597 0x310448b875105e6 0x1ec445e868b0c12) (w 0x1616165833113ae 0x19042c8820b0b9d 0x310448b875105e6 0x275c3d8868b0c12))) (q (q (w 0x82e2c282cb0662 0x13c46784951229 0x199415e8b26809f 0x19c034826904ca) (w 0x20fc47888a90a12 0x21ec60688130f62 0xaf4512819e8597 0x161641f88f11152)) (q (w 0xb8c332827707dd 0xe8c2c2833d05ea 0x3e40838103098a 0x1ec441f88f11152) (w 0x18243658c0d1026 0xcc44eb84b10df2 0x161e17a819e8b0b 0x19c132866705da)))) (q (q (q (w 0x19cc25b80bf0186 0x183619889d7187e 0x237c2c284cb09f9 0x13c45e860d0216) (w 0x23c445486090e46 0x303440987b1107e 0xca443d833113ae 0x8d411788610f56)) (q (w 0x7f2027c20b0466 0x284c20184050052 0x10a4194824711ce 0x13c4878a4d0053) (w 0x82e162891483fb 0x9dc17682f50cc9 0x9a44424585829a 0x9942c284b707de))) (q (q (w 0xcc44eb8c3f0ce6 0x8b417b8c4084cb 0x1824365885304ca 0x184031833113ae) (w 0x1ec441f88f11152 0xca443d8c0d1026 0x7f60fe87ab149a 0x16161e381f90b1d)) (q (w 0x189c2ab878f1619 0x23cc4e18a510bfe 0x1b3c3b68c0d1026 0x24e40ec88ce8e03) (w 0x245438088df03b3 0x303440987b10416 0xca443d833113ae 0x1a1c2d4858d0746))))) (q (q (q (q (w 0x286a380c6cb133e 0x16a45c8841f0ad6 0x8ac10583408e0f 0x275c3d88b0d0e33) (w 0x1c64114472f8662 0x1c1c380872f0a8e 0x275c3d88a4b0a42 0x151e194887b0662)) (q (w 0x42c2ff872511bd 0x251c3b682ef0c4e 0xb1419e86cb0d9e 0x155c4d882f3122a) (w 0x89420f8b0d07e2 0x1ec4479854703da 0xcc44eb8c0d1026 0x151e194887b117a))) (q (q (w 0x1ec4365820b1751 0x245c304833113ae 0x275c194887b0a8e 0x151e526890f0662) (w 0x42c46f84431579 0x22a4165860d119e 0x204c3d8883f11e2 0x1af44b188bd181a)) (q (w 0x21ec19889d7187e 0x2b8446f42cb86b6 0xbbc517857f01f2 0x19cc1048203041a) (w 0x1b3e4c98743187e 0xbcc4678b39090d 0xcf460480b5122e 0x73c0ea82af1752)))) (q (q (q (w 0x204c3d886cf0596 0x1b2c48488bd181a 0x275c61f86bd0c12 0x992165c87b0662) (w 0xbdc160806700d2 0x1824365833f0682 0x1fc2380c33113ae 0x42c07e88df09c6)) (q (w 0x674104896a8e0f 0x53c05f87010c1a 0xcc44eb8c3f12c6 0x2d424388ce833b) (w 0x11b4383814f0a12 0x275c61f89630596 0x22f443d87010662 0x20fc3d88c0d1026))) (q (q (w 0x245a165c8a911e2 0x7543d58ba913aa 0x1824365860d00ca 0x1c04115833113ae) (w 0x20fc3d88c0d1026 0x3212306c8a911e2 0x42c46f84c507c2 0x13fc367860d01f2)) (q (w 0x1c04115833113ae 0x20fc3d88c0d1026 0x76227fc8a911e2 0x303440987b10752) (w 0xaac170833c83b3 0xcc44eb81cf03aa 0x6741d388448c1b 0x189c24e855f107a)))))))) (q (q (q (q (q (q (q (w 0xbd44c987430ed6 0xcf4179863f0bfe 0xcc44eb86090d96 0x82c5d48917122a) (w 0x1b3c57e8b8b1202 0x164430486cb0a36 0xd840ec88df171e 0x243c27f88f30596)) (q (w 0xca443d87010456 0x1ec4606881310c2 0x2c9445488f1107e 0x275c61f89630962) (w 0x13c2a389090662 0x2b2a0cec1fd117a 0x13a448a87f1058a 0x6742658633122e))) (q (q (w 0x2e3c2c881d911be 0x8ac27f82cb06c2 0x2184194887b0e02 0x12c43658963164a) (w 0x151c4848609187e 0x13c48781fd117a 0x23c4454833113ae 0x204c3d888f3107e)) (q (w 0x2942027c765181a 0x10942bb89c317d2 0x7661e18568833b 0x1020fec3e11745) (w 0x60c5e1420b8172 0xfc420f89b08597 0x61e0c3807e874f 0x2b1a27fc5171379)))) (q (q (q (w 0x26b446d45478cd2 0x15a623784588abf 0x1b3e0ac8075092d 0x2b52383ca351429) (w 0x204c40689ed17e2 0x1c9626886c68e33 0x21f2397c35b16a9 0x256c20347578652)) (q (w 0x1e0607c813c8ecb 0x224a3c7c76506c1 0x275c447888d09fe 0x1eae4af840489ff) (w 0x2d423d8c2470bb9 0x29323e6c3570886 0x14cc28147d7848e 0x1fc664c8c688a07))) (q (q (w 0x2ea2272c4e50769 0x5f447d48138c9e 0x20fe32b8a5e82fb 0x1e22422c9dd1485) (w 0x195441446578cae 0xd7e1af87cc8cab 0x2e223c4ccbd1539 0x63c35347cd9392)) (q (w 0x28e05184868d4f 0x1cd2414c64f1371 0x16d4320464b8c96 0xa7614f829c8e6b) (w 0x10ba22fc34d08bd 0x63c4ae486186ae 0x196e32d884090f7 0xcfe19889d7067d))))) (q (q (q (q (w 0x1962051c09b0145 0x193c31946498c92 0x193e1ad88608c67 0x196616c82d70011) (w 0x100a420ca550ff9 0x1dea3cbc9290f2e 0x164c2d2477b8606 0x2186598810c8b4b)) (q (w 0x26ec2ed81e30bad 0x5120f1c9e50b56 0x1160938121008a 0x22c2090c21d027d) (w 0x2a6a10ec8030216 0x30440fd48858216 0x59c209810c83f7 0x192e268864a8827))) (q (q (w 0x205209cc1391129 0xb1448848939082 0x2052454c8791122 0x16c245ec80d17b2) (w 0x78c5a245b189a6 0x10ac1cb8430919f 0x236e2ec85dd0b6a 0x1e4a46fc2c51025)) (q (w 0x13ba3c9c811046a 0x62407a48e78306 0x23ee06780a491e7 0x4fa480c61515ed) (w 0xbec4a04045808a 0x1624281858e9213 0xc2c4d182f08a07 0x245a487c43904ce)))) (q (q (q (w 0xbbc17882fb04ce 0x2456063868285df 0x245e44884111105 0x17f207dc3c901f5) (w 0x130c21180990336 0x113457683c9090e 0x60407745fd9792 0x31c1ac49418056)) (q (w 0xfc10186a692b7 0x32ba01fc2ed05d6 0x1cd41b0495d86e2 0x2f8434147359706) (w 0xca443c499f892a 0x26b619688109347 0x223c43b8a491215 0x22345ec88949363))) (q (q (w 0x18243b585611122 0x2f5c3c449b993ae 0x164c52949bd8bae 0x3d414c80ee93bb) (w 0x1f8417c88828533 0x27b6085886e93c3 0x1fba096c2410259 0x173a0aec81102ba)) (q (w 0x2ebc29e45cf8cde 0x286e54580008cdf 0x15ea512c1790f59 0x32d21e9c3d307b6) (w 0x11142434a2f8a3a 0x11146058a04946b 0x2254504884a940b 0x13ac1ee484b8f9e)))))) (q (q (q (q (q (w 0x27464e8800087bb 0x21da0f1cb9b03c5 0x35c4d44a43955a 0x2dac5a24a49819e) (w 0x1c545dd4a538b52 0x180441947158872 0x295606881569067 0x11245428b05129d)) (q (w 0xc2a52fc3571566 0x27042e84a978216 0x23c45d588c48ba3 0x2316296852711aa) (w 0x232646484951205 0x3ba478c1691021 0x38454f49c188e2 0x27404c8a8281c3))) (q (q (w 0xeec02b8050953b 0x171c3194051949e 0x2a6202bc68b021a 0x18943fc43bb8352) (w 0x17ea2e3c2cd059e 0x217a291c6750a46 0x19d650a87b5004a 0x44e88ab10aed)) (q (w 0x1fe665f89ca8f6b 0x3761be80dd0f1d 0x3a1bec5b3088a 0x29e2188c311062a) (w 0x2e5441c43158812 0x85a0c9c18f0326 0x2b342f182178ece 0x164c4bf857d1466)))) (q (q (q (w 0x30fc33986b90e8a 0x85a3c7c2fb147a 0x5241564217959a 0xaf412e88131866) (w 0xbec61f86bd0daa 0x2b3420d86e28293 0x9760a4863307b2 0x1e3c2f186810b99)) (q (w 0x27fc4bf857d1466 0x30fc33986b90e8a 0xf6417d8a3d08d2 0x2c82340c5930c66) (w 0xb041ec86810726 0x27fc39686bb0b9a 0x11a461f86d50d72 0x164c31982fb147a))) (q (q (w 0x22ac1ca86e28727 0xbec51e846911ea 0x159a340c5930c66 0x1a041a883d50a2e) (w 0x2b3431986b90e8a 0x17146648593042e 0x23d41198843045e 0x159e1968814842f)) (q (w 0x293410b85bd04ba 0x23d445588430726 0x28f423485c51992 0x242c2c9863305f6) (w 0x9762b38862842f 0x171466482170292 0x53c03182688293 0x12dc045830a80c7))))) (q (q (q (q (w 0x85e2588b25020a 0x128a1c9cc4914a1 0xa2404340b7816e 0xa265668309147a) (w 0xe4424e828b1291 0x1db419e86270412 0xc2630486cb08fe 0x12dc04382e307dd)) (q (w 0x2132043c33113ae 0x1f72234c3230652 0xe8c55f41018202 0x1a0618286908acf) (w 0x257235cc6011479 0xa941fe472d86ae 0xff62378aa6854b 0x1a4439584ad06d5))) (q (q (w 0x13a256c60104ce 0x133c41542b38566 0x1edc63b478f899a 0x257c4e983608f6f) (w 0x24f649e804e909b 0x99c5738b2d06d5 0x27f427d87ac9293 0x2576505840489f7)) (q (w 0x2f63e580bd10f1 0xd542da87cd0bb5 0x176c5c787cc92ff 0xbf413182ec93a3) (w 0x97407e87f285fb 0x275e2e089d693a7 0x28ea3b7c76f009d 0x224c3c9c7ff0f26)))) (q (q (q (w 0x1e40ae8c4093fb 0x17924ffc9d71122 0x1824619817f0eea 0x1edc3dd45e593ae) (w 0x17464eb85d08f6f 0x191a51dc20d0d29 0x28f64eb84390c02 0x22424bbc10b12ed)) (q (w 0x185c55c46d98db2 0xaf401f46179612 0x169201fc1d504ce 0x273402745a582be) (w 0x29e65f98814939b 0x13a226c44d009d 0x1854027427184e2 0x17e62fc804e8c2b))) (q (q (w 0x13a2fdc5fb009d 0x178428d451d8a3a 0x17c62f8804e8a37 0xcea1a0c9d70681) (w 0x178422c433b93ae 0x184e309804e88b3 0x13a313c9d70c4d 0x11240274445888a)) (q (w 0x115e2f084568893 0x13a229c453009d 0x275c2e5445188a2 0x17364eb85cc8b97) (w 0x782317c9d70c5d 0x275c31841e193ae 0xcf64eb833c8c63 0x29ba545ca8b009d))))))) (q (q (q (q (q (q (w 0x17842904a6f8bc2 0xce64eb83388a43 0x13a54ccaa9009d 0x275c1f7485590aa) (w 0x2a7e584804e87df 0x247a554c5e116c5 0x3fc027491f8bc2 0x1e163c2804e81ff)) (q (w 0x13a304c9d70c11 0x275c61f4a219442 0x11fe4eb847e955b 0x12c24c9c9d71325) (w 0x275c25944b193ae 0x20de4eb88368967 0x13a25ac9d70969 0x13d402749f793ee))) (q (q (w 0x12de4eb84b689eb 0x2bfa280c501009d 0x246c0274ab18bc2 0x2b762f08afc9237) (w 0xed2567c5e1159d 0x14e402743b58bc2 0x177e2f085de8a73 0x13a432c865009d)) (q (w 0x208c027496f92de 0x186e2f0861a9047 0x7da137c9d704dd 0x275c32341f793ae) (w 0x29ce539804e8c8f 0x13a578cbe1009d 0x275c08645f78bee 0xa064eb8280821b)))) (q (q (q (w 0x13a579c5e116e1 0xfdc02742b5856a 0x1d063a0804e87ef 0x30ca57bcbff009d) (w 0x2a8c0274afd93ae 0x183e4eb860e9547 0x331a342c685009d 0x275c3634aff93ae)) (q (w 0x18b64eb862c8d8f 0xe2236dc9d70db5 0x275c429438993ae 0x1c464eb871090a7) (w 0xa3a395c9d70e55 0x178430e428f8bc2 0x2ae655c804e8c3b 0x216a584c5e118dd))) (q (q (w 0x9cc027485b93ae 0x2c5e2f08ca884e7 0x1392020c9d70081 0x32ac02744e58bc2) (w 0x2c8e65a804e9643 0x13a497c9d7125d 0x103402740018002 0x2ca65e4804e881b)) (q (w 0x332a0bfc9d702fd 0x17840e44b2d93ae 0x1e2e4eb878a8393 0x13a4a1c9d71285) (w 0x275c2b0445588aa 0x2b2e4eb8aca8ac3 0x25aa573c9d715cd 0x275c105496b93ae))))) (q (q (q (q (w 0x1e364eb878c8417 0x105253aca75009d 0x275c4b8441593ae 0x8c64eb823092e3) (w 0x16c22c0c9d70b01 0x275c39245b193ae 0x13fe2f084fe8e4b 0xdaa38cc5e10e31)) (q (w 0x1784383436b93ae 0x1a7634e804e8e0f 0x1dea2b4c5e10ad1 0x17f4027477b93ae) (w 0x286e50d804e8bfb 0x2422480c901009d 0x275c45e490993ae 0xbbe2f082ee917b))) (q (q (w 0x21824cfc99f009d 0x3ec027486193ae 0x173e4eb85ce81f7 0x13a4d8c9d71361) (w 0xf7402747b58f6a 0x28be517804e87bb 0x15a291c523009d 0x275c209405793ae)) (q (w 0x17862f088c48827 0x13a1bec37d009d 0x28d402748c5940a 0x28d652f804e940b) (w 0xa2210bc9d7042d 0x275c184428993ae 0x2a6054804e8613 0x12b2152c9d70549)))) (q (q (q (w 0x275c4a444ad93ae 0x15e62bc804e9293 0x1e6a027c617009d 0x80c19f4617950e) (w 0xa9c33282f705d2 0x19cc36a82c1057a 0xf3622683cc85d3 0x8ee11f823b0019)) (q (w 0x8fe36589b717f9 0x190431f85b50c31 0x145c61246198362 0x125447049d78966) (w 0x2a1e17d862e94bf 0x2a82597c4351109 0x106c2354aa18ab2 0x219c13384fe8837))) (q (q (w 0x2cce13383ee88d7 0x22443e588790586 0x2c942508436966b 0x5cc54a44378962) (w 0x13743404b3782be 0x1a06304872289bb 0x219a59cc03d12a9 0x17f455e44998932)) (q (w 0x2cee594844d07c2 0x1ee40b181771529 0x26d42cc881e952b 0x271401780d511ce) (w 0x34a473c8731706 0x2d0e0ab807700a6 0x239c24cc1750931 0x2cdc3ed8adf0f32)))))) (q (q (q (q (q (w 0x2712473c159152a 0x3d25a4c15701aa 0x34c1968b0f04ae 0x2c42158b490226) (w 0x3b212bc32710e6 0xc740698a0703be 0x95c0a2817d0636 0x4c44a0417d80ea)) (q (w 0x14c069815701ce 0x34c4a0417d82fa 0x2d0c02980e70262 0x281a0bec17d00ee) (w 0xb40738c01188e 0x56424c817d0056 0x2cdc3ed417d91ce 0x219a0bec17d04af))) (q (q (w 0x5f43dc832702ee 0x239c0b187fc91cf 0x1ff20bec17d0f72 0xc9c0be879902ce) (w 0x239c0bc886691cf 0x1b2a0bec17d0f32 0x3c219dc33b0c12 0x34c24c48e788ea)) (q (w 0x219a076c15901da 0x4c424d8b4302ea 0x1f402980ed015e 0x3b612b815900ee) (w 0x207c4338a5502e9 0x4cc09880ab068e 0x3dc12b805302b2 0x3da038c07102b2)))) (q (q (q (w 0x864190413382b2 0x25060ac8b488643 0x250408980d301e9 0x2bc24d886702ea) (w 0x3b403880750266 0x17ea038c25702b2 0x295440f40ed813e 0x34c07780ab0262)) (q (w 0x5d412b805302b2 0x95c02c82d310ce 0xc84649413180e2 0x34c08980750d7e) (w 0x5f40ac833102ea 0x1c4075813104ae 0x44e24d807481d7 0x219a099c15905ae))) (q (q (w 0x4c4038813301d6 0x173c308811081d7 0x55c08a82fb0796 0x281c43c8175136a) (w 0x77c204895f0856 0x21cc03a80770456 0x1c415d817d10fe 0x3bc05882990262)) (q (w 0x1c612b815901d6 0xa64038811310cd 0x1c60ac813101d6 0x55a075c29705b5) (w 0x219c0ba80e708ce 0xac12b81591606 0x34a088c071005a 0x39c0ab80e9183e))))) (w 0x1c4015825702b2 0x1e62038c4990222 0x1c654a807115be 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,8892371089404626256054),(20,132505044115601),(24,55012729447506277779521672),(27,14362787926),(31,6368961373795884011952043695988785),(32,50029926801430),(34,544759510679432752772762730642),(35,1139543212648267893),(39,76170997645893153838243954),(40,936862535705043083),(43,563012082002829344),(49,963203791195251657568768147473),(56,12214255649),(60,1080969474155085885),(65,37782621509036969098993693),(66,9335137965575863779358),(67,2398328961400091959318),(70,127008022642823),(72,3394610782212651827231),(73,8117414157133615882380),(81,14429872275),(84,121510330515570),(89,1139544862318485692),(91,2028429147199668962060237315063814),(93,1445718706331508762),(94,8855256894083166822423),(101,118477903405421912725274630),(110,8523364152535823220838),(111,1035883993213886489),(112,968389382498607239),(117,864795044720591016),(118,1098993768202395762),(121,39216688545572550453213172169052496012),(125,8670956121169920614514),(127,1139534964968824946),(128,864776896469532699),(134,6174670880),(135,105564860842038),(144,623988277804270923362629533844),(145,8892398125847945208020),(150,9335137998015349252265),(151,1080985420496978064),(154,544971292731113504),(155,2990435),(156,105563720450081),(164,8633639242427772969015),(165,827042477460455760500823244872),(167,1288047087694594070),(169,247614002861602096447494873094),(173,13872496542763753201720),(174,8855148809891133005857),(182,86871888822305),(183,914317596245057682),(184,105563586428961),(190,139100435169313),(191,50583642456090),(194,8707921672962785788105),(195,62871263855890825760309384),(201,1630431714076123171),(202,116009685147786),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,76473450479740094760231119),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(217,194620672491619),(221,1324087979945549830),(222,1324114368224616454),(224,8634058098081557733406),(225,623993417178057513059625566343),(226,8855491084563197567006),(227,1040455772629491847),(228,1135020363647705166),(229,1035927981128999046),(236,8670996659618042208395),(237,1558296054712582170),(238,1558296054712647754),(240,193520221159456),(241,72846451628441024945823924),(242,900821639964467334),(243,139104060145757),(249,1342130966025822218),(250,9335151509361906786461),(251,517972787932479526),(253,6715425589181172514987),(254,923349534779777160),(255,128654538793098),(261,409857804808216601),(264,1026919682966642856),(267,409868250168680467),(270,981897979068268571),(271,139104597278893),(272,59822521210098784730594229708680224808),(280,7870367244415686452791706793541649),(284,2271877487495047783010237644292127),(285,8412526042863006523531),(286,16174686381),(287,1445718706063073302),(302,983070),(306,136123914217833421882641177194564117676038),(308,14351864145615215878150),(310,1044962121573015718),(311,50583642390557),(312,99517816004722),(313,1017933924591100018),(314,100067639189650),(315,117570471175457090184601610),(316,921139219441970303187357696050),(317,4125806661722910743014263376384913609589063714),(319,1080983771161509969),(320,3394561215127013769238),(321,1040449725315235974),(323,100065759207481),(324,67959316865511071794822338479277752352),(326,126034796609696959604080660),(327,8855477611153751400563),(329,1245271),(330,1085497268072161446),(332,815239503753166984),(333,139104060121269),(334,66499000712079526019022982),(336,127008022667399),(338,481935193277063238),(340,549957784193497929607120731413282958934050),(345,1058472919313989746),(346,124259244089458),(347,76473450457222096153608392),(348,1753240),(351,123617129618052973334986786),(357,7416298266895443984529),(362,6752269527285920612497),(366,105565532897432),(367,3449203),(372,71952335094392443473864382451326074903),(375,94909974516711234795290650),(382,1414193508469940250),(383,8117553796209922244754),(387,1012665177679282903948303024157),(388,1349336658592734821139891561664246735689760800),(389,1558295504352788506),(390,1085495067505336465),(391,1085497268004839597),(392,8412584596254762442899),(394,132498466873425),(400,1135012671898681521),(412,37782916774058281973399612),(413,35738154893360),(414,1441187618913452064),(415,1441187618913386528),(416,1441187618644951072),(418,8707921672962785788108),(425,14794739153262386675778),(428,1288047087694618646),(431,1139531116678127770),(437,63779392602162),(438,12027736546106405347334),(439,12027736550504451858438),(442,132505044328583),(445,118207903088787),(446,8523364149786573684838),(447,941365585442832528),(452,4026875930),(455,116010692018355),(457,626471413245788026278073835696),(460,1049465171444646094),(463,8597119597583875178641),(464,9298240006262598221958),(467,9335137998015148032176),(469,2028466290842674116885172300431366),(472,12175256455500821782538),(473,12175328513094859710474),(474,1139543211641512051),(476,1139539912234213546),(477,1080969475833340048),(486,70730241089747271422132338),(489,1630361895557537869),(490,1630361895557636173),(491,129206509478033),(494,1139527816330846322),(503,30790016974870),(504,1139543212648169648),(507,1139534962686836850),(510,76473413581743949264609484),(512,8892357580805170086086),(518,1017931727380070514),(521,50582836731921),(522,62569216490091444418371606),(525,2292159898610926715681485860773922),(527,1139543212648112304),(528,76473450457222095818039496),(529,98416425255046),(533,1085492868750647441),(534,1085494517279613073),(537,1396179110161997862),(539,2454456318477427859907135211257862),(542,12470404365078758055954),(543,12470512451469814947858),(544,12470512453668838203410),(546,118211795902578),(547,121510666248348),(548,120410819158130),(550,120410953375858),(552,118211661160562),(553,120410684416114),(554,68916815462319288170643570),(555,963886882650996851),(556,981901281160478835),(559,2028471242300489109506482273075206),(563,100066229674038),(564,1499200),(565,70730646814520904912887872),(572,105559290937376),(575,420),(582,8523382168583599734931),(584,1058472916629209118),(587,105563720646689),(593,1837523628649365529),(595,297135835747199956538173702168),(598,4612231017210325729335),(600,428),(601,424),(602,3355787290),(603,17594266632214),(611,6789217058629136621704),(612,138553096110173),(618,562999986166775837),(621,2028471243509045904173143140089885),(622,68727597850653),(626,1139543211574403187),(631,7932820613957418115208),(633,1080977170870444062),(634,1139540462795399282),(636,68727262109756),(637,106394327211827071172665376),(638,1585329197416046624),(639,70730646814484620961644594),(640,1062978720179503218),(641,1058470170803470504),(642,12765628834200420605963),(643,9003002017000365203609),(644,10551929453568162258970),(645,13825851550),(648,968361891486449817),(649,1504253408134668358),(652,194621209395299),(653,15705333875),(654,129208120270962),(655,15705358563),(656,15436898419),(657,8154406740417433452658),(668,986406529787306098),(673,35738154893343),(675,247614304797855028636538716166),(676,927827294809628700),(677,124807925784691),(679,9335151511563211866289),(685,1657386792527913033),(687,916146359274931756155043266610),(688,35737886392352),(689,4103505916690493054526937070523963172245274690),(690,13282160193960348811304),(691,916185044347752594079337824283),(692,1103501769634365555),(695,1085481323140030609),(696,70428415323580756971954324),(697,1135033558256984169),(699,1085492868750647503),(700,1139540460714762354),(704,58830449360938),(706,1058470171138973835),(707,122105197422659802392494114),(716,118210990121095),(718,127007486197895),(719,1657393389933232205),(721,13429734148749316948012),(722,4612194984014521819165),(723,13429788193594314162220),(728,30226503095043413757911069),(729,127008023134415),(733,9298240007368015610001),(734,563012083009781840),(735,1139544861915488429),(736,193),(737,1135039063399170220),(739,34714767393886764328940354632155995598598684745762),(741,1657386792527921232),(742,1657386792527921200),(744,62129386946608),(751,623994324019996184869802205299),(752,1666451723256750181),(754,4612203982968177786906),(760,134705409843314),(761,8670996659618042208430),(762,927841588460568607),(763,1099002568590942322),(764,134155586650226),(765,134154512908402),(766,1058466873409724530),(772,413),(774,792375319291987964199147216928),(775,931043344219167655751412285492),(776,129206173704365),(777,139104664330354),(778,139104664068210),(779,864791193677406224),(780,9335137989766931775669),(781,1103511663695790195),(782,1103500118286581875),(783,138554908508340),(787,1693419988130267192),(789,981890282352754721),(790,517249969260297448407461202620828797698114),(791,1711436585663037500),(792,1711436585662906428),(793,68726725247041),(795,130307833077937),(802,1026941125456904346),(803,63779392733266),(804,563016481593196636),(805,563013732679901275),(806,68724845707293),(807,131955691233486),(808,13577348635934797389872),(809,66526628151328),(810,11806461178465904492561),(811,1855545174051389472),(812,8412584594056007590023),(813,4612231004564197179423),(814,14351864145614343323654),(815,1035945575932575878),(816,14499438098204019736582),(817,14647012050793696149510),(818,14315123789751604543522),(819,14942159955973048975366),(820,15089733908562725388294),(821,15089887040847405711394),(822,3449143),(823,59485062437019639940397353020015870024),(824,3514655),(825,3547451),(826,8523413693780991590574),(828,23576488605835282576654342),(829,1085485721589465289),(830,113259362320415),(831,3186967),(832,353),(833,1753174),(834,1058472919582457970),(835,3383583),(837,68723839205408),(839,963869287847886934),(840,563016481593065532),(841,14499591230488700059682),(842,277331515939561726010775109666),(843,14794739135668052885538),(844,14499591248083033849922),(845,3187043),(846,15369388146),(847,3186983),(850,3350823),(851,32040223802813787805122570),(853,15089733908563597942790),(855,2312442299146564760276648040136722),(856,76473450488742895968469198),(857,3187015),(858,3394610777814605316125),(860,4612231017211802509372),(861,563012083009585200),(862,3547447),(864,3416379),(865,66499000662499793513627690),(867,414381199335882783),(868,711649014735487006),(871,7084342444709699977249),(872,1441220604597764128),(874,3547457),(875,3219787),(876,886437612163876186140134916160),(877,50032946708506),(878,14647165200672710262850),(879,282280555275775397087943393303),(880,14942313105852063088706),(881,15052993570294320398402),(882,3318099),(884,3318109),(886,262473514573395310948597170186),(887,1035926881885814886),(889,32039412254177977467813894),(890,111611974123661),(891,3481935),(892,3514703),(893,1085497268072161425),(894,3187027),(896,2028436574841048480573492880998431),(899,8523364149784292188275),(901,3514711),(903,188022327369750),(904,12987588805061992218656),(905,1292583126337929242),(906,36574249208860685067804703),(907,4362469405),(908,579425458704447166655320440862),(909,2515266406971510306941989988876316),(910,1080944184179867760),(912,702641815480746012),(914,562999987039109151),(915,3514721),(916,80273610948728),(917,63225945579546),(918,1085492868951957705),(919,8634058128326718439562),(922,76473450448206100000374941),(923,188030850195478),(924,856725237389638869256136818714),(928,1017928976721657970),(929,3416427),(930,3481963),(931,1292580927314640918),(933,11812552870),(935,1558296054712582175),(937,12323339334091656585295),(938,66496823744058005491163275),(939,11745034294),(940,13688047119174080364604),(941,3416435),(942,6494024117452704669832),(943,1026919683100868776),(946,13893214406),(948,626470506366937860168507170961),(950,3449209),(951,118207567519858),(952,4665429634943430185911639445045382),(953,14020088512500852293692),(955,14020088508102268911676),(956,1053962173465280650),(957,1711436585663029293),(958,1085496717980852429),(960,8117288054694178029595),(961,118211795427475),(962,8892389116448459006066),(963,132506923425997),(964,1085497268005109960),(965,1585317101915709472),(966,1441187618644819997),(967,14315123812294747291714),(968,86871888756769),(969,72542633438249964670287902),(970,1139543212312354989),(971,1067478470241149130),(976,819740898450939932),(981,1026937277166174353),(984,1085495067505189009),(986,72846304054485687295729778),(987,105563317084184),(992,138553095815261),(998,1139540462124204220),(1003,16174686353),(1004,11806479223652350337056),(1016,76472638710391065552306209),(1020,1035946125889773774),(1021,29922832695026112912244742),(1026,2535600816101810032318700660989986),(1033,1441220604597829664),(1036,96722109214364471684448312),(1037,1085494517682479240),(1039,819735405792378934),(1041,76472970792323388858908786),(1043,8080601732130087682126),(1044,37783174906858880702349334),(1045,14315123807345938333762),(1047,981864992377716826),(1049,111830250545370408986271799),(1051,481935743771099215),(1054,2454431560583041301546289728946210),(1055,1585329197415661585),(1056,7084369466306188484638),(1058,1053963273782313099),(1060,1135006073687965820),(1061,11806780981873505435703),(1062,8412683688093565943953),(1064,127008023109782),(1065,11806208971389213605905),(1066,1135031365140103282),(1067,1135007172125237302),(1068,128107534688406),(1069,1711436585126035485),(1070,1878064273109434418),(1071,118211392749703),(1072,9298140884735168348190),(1074,990912325082046578),(1078,26296202859679909463449626),(1085,2515296122368783587791313867784198),(1090,12765628834200420999199),(1093,125906967576609),(1097,864791194616930334),(1108,1080969475899916345),(1111,35738154827808),(1118,113647513257681569198833694),(1121,8043744286519219970071),(1122,8338896712343852466290),(1123,131955220938833),(1124,15436791910),(1127,626470506330030860124707995828),(1128,157232243384342),(1129,138552827412601),(1133,626470506219350387985063927984),(1135,11806479223652350353440),(1139,8154420248466060157078),(1144,1080950779504238625),(1145,475424591503162071460095328392),(1149,64987511238522682488291475),(1152,1139531664151781490),(1156,4612172457769041264672),(1159,34759975013195857113989146),(1162,117651435413527),(1163,1080977173152145472),(1165,120410953269362),(1166,129207314800841),(1167,981902930495455347),(1168,1504246261309063238),(1169,1504264403250921542),(1170,196819561537571),(1171,132505044304017),(1172,13893189833),(1173,282280555275775397087943393298),(1174,2629919),(1175,2398346975798534291481),(1176,10884029392041627942946),(1177,16107372656),(1178,1288079523354763286),(1179,10552519481750102482966),(1180,10551947485560401297439),(1181,3088705),(1182,1017933926738837618),(1183,846853145309220564801958363154),(1185,517964540790104090),(1186,37783101309046965024325649),(1187,3383611),(1188,8117553744529989230634),(1189,3481959),(1190,297140974714950986839901093940),(1191,1058466873409683663),(1192,7302553858654636807934968194465862),(1193,968389932254576791),(1194,12765664862997775466522),(1195,118211393175687),(1196,8634112159971199967296),(1197,10551929453568162258973),(1198,1080981022450434192),(1199,1026937277300465809),(1200,8412670174545636294795),(1201,3547423),(1202,13893156945),(1203,8634112172072002486443),(1204,11621840609843316252698),(1205,145657469730896576173971670838614411132946),(1206,172630640795674),(1207,8338914727844826464370),(1208,4464621016580431937568),(1209,124523824041323385426673696),(1210,11437526296992653131814),(1211,11585118278275161276447),(1212,1414166020477935645),(1213,1711436585998581813),(1214,118211527385238),(1215,1139543210634739888),(1216,1558314196654440474),(1217,2629947),(1218,4611978783192848351263),(1219,1139543212648366288),(1220,1044962122311065775),(1221,1139543212648317130),(1222,105565331324985),(1223,12885426230),(1224,1581086),(1225,416),(1226,8523413684433464967302),(1227,1396179110094749718),(1228,2892097),(1229,131952066560054),(1230,132506990485677),(1231,120405583929458),(1232,76473450479735696445317318),(1233,131953140301878),(1234,2580767),(1235,1134987379708313724),(1236,864771402066083904),(1237,1139543211641249949),(1238,131953140301854),(1239,626466576730762747728709083290),(1240,96722699510188021173846048),(1241,139104060407869),(1242,720663362091008139),(1243,3383607),(1244,72544035543906560764149792),(1245,8707921672962785812686),(1246,1085497268005109967),(1247,2547999),(1248,7859263322892843270280),(1249,1139536064883155144),(1250,14362787894),(1251,3416445),(1252,16980418748),(1253,1035946125889749192),(1254,1062978720179241074),(1255,3416411),(1256,1139543212715114672),(1257,10469965851),(1258,1139543210634641553),(1259,517973337956999210),(1260,1085494517078286505),(1261,121508719665298),(1262,13577366650333239771216),(1263,138548934615101),(1264,927847086824210493),(1265,13208413754460270542886),(1266,129207784546474),(1267,927847088569040953),(1268,6789122481387425939603),(1269,8633787858466026315806),(1270,981884777949028379),(1271,64987621946012021447401622),(1272,8892267485169968095368),(1273,1932092074401251350),(1274,199018785882147),(1275,124259646742642),(1276,132505111175335),(1277,1139543212312363181),(1278,72542633546344058214154270),(1279,8855301933380928405552),(1280,37783211921949166198521888),(1281,13429788193594314203180),(1282,118211795402866),(1283,819754099772031030),(1284,105563317280823),(1285,131955691233424),(1286,3383667),(1287,118211460325511),(1288,105565532897453),(1289,1085497266461343889),(1290,1040455773166624934),(1291,3039543),(1292,7674750867052342616200),(1293,8154429267762761384050),(1294,1630361895557480459),(1295,1026919682631098536),(1296,9335020892325443477618),(1297,1080950782457413659),(1298,79172890796065),(1299,1134993975368638494),(1300,1053947873034969143),(1301,114363102060679),(1302,13651153631026661179442),(1303,1058472916428152946),(1304,12322934004626561294410),(1305,68723839221802),(1306,581900735316480047881017942130),(1307,1058466323385409671),(1308,7674534665130150518817),(1309,277331515939561726011110653986),(1310,4612231017210795745367),(1311,129206509420683),(1312,129207784136843),(1313,8634112154473641828406),(1314,129207314800838),(1315,8892393606303452627088),(1316,7932964726946336424000),(1317,1139543212648317098),(1318,174),(1319,114363102093451),(1320,1139544862318485724),(1321,76473450479738995382894798),(1322,720663361889706119),(1323,1657386792527921231),(1324,1666395090623021111),(1325,13651135613328945856594),(1326,9335079442422691348680),(1327,14630469719),(1328,1134993977985957921),(1329,139102986403957),(1330,1085466478122352670),(1331,810742502202261534),(1332,139104060407989),(1333,1414193508939915290),(1334,139104597278829),(1335,1103499570611110003),(1336,864790096045736000),(1337,1135031362992357490),(1338,1058473471284396146),(1339,1085497268072218825),(1340,10604445726),(1341,15369650290),(1342,14429085719),(1343,1040449725315375251),(1344,104576326593708772664172570),(1345,1058466323049865370),(1346,86871888846983),(1347,1711436585663037505),(1348,118211393167510),(1349,986406529451376754),(1350,995415378779332754),(1351,3449191),(1352,127008023109834),(1353,864776898751234109),(1355,1558295504352788511),(1356,1017933926604423282),(1357,12765628834200420999194),(1358,1058466322848080019),(1359,76170997645893153972699250),(1360,108203325485551235583762470),(1361,120410952876146),(1362,1139539913039519898),(1363,9335151511563212128460),(1364,1139540462862499955),(1365,1139539913509036205),(1366,432),(1367,1139532216457429020),(1368,1040451375120064627),(1369,1058471271456170138),(1370,68725584314442),(1371,127007620407462),(1372,1099007517198532722),(1373,157783945461786),(1374,8634067138824709456076),(1375,916185041101089603360561643547),(1376,73752592532275843088703636),(1377,13356005721448725102666),(1378,7018293144695921571928420030791706),(1379,1837523629387644994),(1380,564565645462391544464620978314),(1381,1441187618644811805),(1382,123616834470152191827386402),(1383,981902930159935603),(1384,1139539913509396685),(1385,1139539913509298381),(1386,3408064),(1387,1062978719373934731),(1388,53199082463666751790989448),(1389,7453250304037310570635),(1390,579422437386274564424498511987),(1392,120960977158219),(1393,1896072624640639046),(1394,1080983764852793371),(1395,63225609928730),(1396,28723617905),(1397,199027308986435),(1398,14430126215),(1399,120960977551507),(1400,120410952753266),(1401,1139543209493766259),(1402,12507189738243388162054),(1403,986406527370879090),(1404,15906463915),(1405,132502963200081),(1406,4026941466),(1407,6715326447309556023326),(1408,14630977626),(1410,1026942225773822109),(1411,123616834470152192431366178),(1412,1139543209829310579),(1413,1324114368224616471),(1414,1139543212648366256),(1416,1135026962529230864),(1417,183),(1418,13208413748962376736809),(1419,9335137998015013699699),(1420,129758144053323),(1421,13208413754460270772294),(1422,1139544860908855453),(1423,16175112368),(1424,8892389069714046894194),(1425,124255217016946),(1426,3514715),(1427,11437373169657520209951),(1428,990912328974811250),(1429,916142128071627735384957280306),(1430,70730204155700334916419614),(1431,12766097217358364532767),(1432,1135026963468754974),(1433,63225677144086),(1434,72542633546340757733769238),(1436,12765664862997775073291),(1437,8117553798962124275826),(1438,76171182131347190535807123),(1439,1139543210836074669),(1440,76171182131347190535807180),(1442,76473450479738995181469900),(1443,277331515939597768003812868140),(1445,544755278406032920444406988938),(1446,62871780391747587306209334),(1447,1062978719843729580),(1448,9335079442422691332250),(1452,2068998919981883390543564107759622),(1456,1139543212648267957),(1459,9335151500565276950684),(1462,98967590600824),(1463,7383693401798483610300883088785451),(1468,1085494518957547718),(1470,118210789040281),(1471,127008023060630),(1472,1666395641519685651),(1473,1139536064882999453),(1475,539779337260333621221463228444),(1477,1085494518957662409),(1478,1666456664415027250),(1479,132506990485680),(1480,132506990485703),(1481,1058466873409249419),(1482,13355924648408021327914),(1483,916177787583101432530488442964),(1484,7674696811761380884625),(1485,1085496717980950733),(1486,8560329705972183711912),(1487,1085496717980590253),(1488,8670987639219748421766),(1490,990912328102027403),(1494,307042076882487431396084695084),(1496,995415928602190022),(1497,15053106169082238533698),(1499,111229698818183583326920775),(1500,1085494518957547689),(1501,1558296054712647711),(1503,8892141388778314014750),(1504,7674566196924947456136),(1507,124806650757288),(1510,6494033124652764766344),(1511,1139544862318100653),(1512,129207314809039),(1513,1044962122311327951),(1514,596758434229920705695758803117),(1518,277328793864097631546246447120),(1519,13893156939),(1523,2028466290842674116885172300537874),(1524,1103511116020621519),(1525,8412701696994047139994),(1527,1914091969341636678),(1530,10603913246),(1531,14362591262),(1534,1396179110161997846),(1537,119857236664347),(1542,159),(1543,968367938397724810),(1546,16107880560),(1547,14942425704639981224002),(1549,129207314800721),(1550,9298240006267967209515),(1553,119854821253149),(1555,1058466873409659027),(1556,309521583996843500562431672354),(1557,36573695779509728453386246),(1558,119857371906075),(1559,1085487920612253835),(1560,6493974569610130817105),(1562,66498483964537087903039633),(1563,1612345848116297801),(1564,1085496717511073962),(1565,66196547657538609962229900),(1566,1396146124410241031),(1569,55617266144289887205113992),(1570,96768768655403),(1572,76473450448211049077776560),(1573,1139543212647948381),(1574,7674750854956036858001),(1575,35738154893344),(1576,1085494517749383337),(1578,106394327382948462977269792),(1579,15772459182),(1580,8154420235271450837128),(1581,2028404384168011874736454016098322),(1584,6715425585332478287929),(1585,1139540462795194525),(1586,594245071879327059109264850984),(1587,14942272563556993163270),(1588,105563720744993),(1589,981890282352779328),(1590,105563720712225),(1593,1134993977180651599),(1596,76471642491624498616574016),(1598,16912679036),(1599,86871620321313),(1600,9335137998015013822638),(1601,1135026961186545691),(1604,114363102224523),(1605,5132014178744612506526785484234889),(1606,14094090361),(1607,68915413320603656676008073),(1609,56825306493165181198278796),(1610,86871888109601),(1611,927847086958428193),(1612,1139531116342124698),(1613,1035933478015516705),(1614,7084261373319203307553),(1615,32040223946947669793529928),(1617,1499256),(1618,203417369329699),(1622,1085496718249025709),(1623,1085492868750631110),(1624,20106845313730116569565395107298164752),(1628,66195772885280314973274145),(1638,3394610782210772688918),(1641,12886147136),(1642,1053947873034772511),(1643,981890282486972449),(1645,1053947876525031457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2335082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c443f82fb189d 0x39e268810c81a7 0x2b1c19f8853060d 0x210c3f988950f5a) (w 0x1b2c24a88ab11ea 0x2672088c1710c12 0x44e0d789c30b6e 0x21208ac21913f5)) (q (w 0x131407c8509181a 0xdc18b89ab02e2 0x15dc215837f1652 0x2e3c0d782a3167e) (w 0x13d408986410432 0x44e55689630b6e 0x456089811515e5 0xda098c32d18d1))) (q (q (w 0x3e453f8a6b12d2 0xa8c5a882ff157a 0x2934098832d010a 0x31241b0821f08de) (w 0xbcc2728b09035e 0x16dc08a8b8f063a 0x2160898af30432 0x21408a85b717a9)) (q (w 0xcbc0898af30432 0x4c60898b090546 0x5440aa80f10571 0x6b416d813116a2) (w 0x11dc58481a70546 0x2e3c272836108de 0x6bc04285b70726 0x120c0898af30432)))) (q (q (q (w 0x15141c9836108de 0x2e3c2ec80850b16 0x2bcc10c8213022a 0x16dc0d7811309ca) (w 0x2aa418e8446810b 0x4561ab85b715e6 0x4c644a81730fe5 0x2ccc23e826706d5)) (q (w 0x4c2099c2a3006e 0x16dc0fa8151892a 0x17fc58482a3006e 0x45604281150266) (w 0x2252099c31d15e5 0x125401b4155944a 0x5ce12581550546 0x5cc0bac5b713a1))) (q (q (w 0x7d612589d082e7 0x9340ba424b8b6e 0x2e620b9c17302eb 0x239c15c42578432) (w 0x11b429185fb0136 0x95c21586130c76 0xc7418b82db02e2 0x6b4151811502e6)) (q (w 0x5642db81af034e 0x5ce25287b6822b 0x10ac06a815913dd 0x31a412b813102e6) (w 0xc740ac81af02e2 0x69c0d6831705b6 0x15dc4de40d58546 0x18f400087b50c26))))) (q (q (q (q (w 0x16dc0d78af30c82 0x21408a80d502e7 0x26d40ba8170822b 0x5d60ac824b0346) (w 0x1f7463583a904dd 0x4c431582c5111e 0x279c0ff822300b2 0x934509832d074e)) (q (w 0x2c04285b7035e 0x4c6151824b022a 0xaec09889e902e1 0x56412581151412) (w 0x55624a81548263 0x92c0428173006e 0x2f3409241718546 0x5c41268a550056))) (q (q (w 0x2140988175000a 0x4540ac824b1412 0x1ec01787cc824b 0x16dc126805500ea) (w 0x34406681a302aa 0x5cc01b8a09024a 0x5641258115010a 0x125409c40558546)) (q (w 0x2140b9803701a3 0x15602a82a30496 0xdc18b831d02a1 0x156151805501aa) (w 0x2de206ac4cb0219 0x1e5452641159722 0x29dc2048478824b 0x1540d781250e6a)))) (q (q (q (w 0x4cc32084cb07ba 0xc740fa85b7063a 0xc5c12541258b6e 0x1f8417c8c4e8263) (w 0x88413c41339106 0x1a5c33587630e7e 0x313a0a8c2bd0582 0x35431d41558f42)) (q (w 0xb14080888682e3 0x35410f85ff0c4e 0x1764204855713a6 0xbcc10c8b3f14d6) (w 0x49402a85b715e6 0x11fc3b68aad0ce6 0xcf206ac131010a 0x40616286271276))) (q (q (w 0x132c2ed84090219 0x404611815482e7 0x214151810d18d6 0x155c098812500aa) (w 0x16dc2ed84090bb2 0x44401b4155847a 0x7820bac7b50223 0x5ca0fac6d30e4e)) (q (w 0x2f3c2db863b0432 0x55602a81550bfe 0x6bc21080010221 0xa8c11583d10402) (w 0xfa42ed8131049a 0x111c31e847309e2 0xbcc0928641010a 0x5d406a85b702aa)))))) (q (q (q (q (q (w 0x4c410081af0546 0x176c126822b07a2 0x18f423984f107d2 0xbcc0928641010a) (w 0x35606a85b702aa 0x11d407881e518b1 0xab458582aa8223 0x56414d84c6824b)) (q (w 0x20dc66a4131805e 0x17ea0aacc97165a 0x55421a843904e2 0x132c09885a90c6a) (w 0x13bc34184e919ae 0x125c4458b83005e 0x197a098cc6d02b2 0x1c2d483cf1036))) (q (q (w 0xbc27784e90016 0x3a0aacb8309da 0x175c12685710536 0x15bc0aa86fb1426) (w 0x222c2158b8302b2 0x31b405584eb092e 0x16403f41318262 0x27c40074155849a)) (q (w 0x10ac017813102aa 0x125c4458c6d1706 0xc32098c4eb02b2 0x2c7c39a842b073e) (w 0x3a0aac31904a6 0x3e07882d705b2 0x2ac09d80991392 0x1540aa8c7f00ba)))) (q (q (q (w 0x4c4191831902fa 0x2c0ac84eb09da 0x202c0af87e880bb 0xd8401781868263) (w 0x17ea0aac2530856 0x33c04e87e30e2a 0x1fcc00580070846 0x5cc056800e82e7)) (q (w 0x55423984e10fca 0x5ce00584cb00be 0x5ca0bac25313a9 0x5d4098816d02be) (w 0x5f402a81590f22 0x5ce02e8c690646 0x33c0c3c4950d05 0x5b40aa80ad001e))) (q (q (w 0x5d402f8173102a 0xc8c0be80550262 0x2c02e8c690f22 0xac07b400f82b2) (w 0xb64006405d8cb2 0xc4c647405f85ae 0x1b2402f834701ee 0xd8202ec47500ba)) (q (w 0x5b402e842b189a 0x5d41298131001e 0x5f402a81590f22 0x3da02ecc690646) (w 0xc4c2ec800d03d2 0x17c1a3863913b6 0x2b60af872080bf 0x17c056802b15b1))))) (q (q (q (q (w 0x5f402a805d02da 0x1e44098832304a6 0x3e007815918d2 0x1f2008c1670021) (w 0x125c636802f02b2 0xd8421584970fae 0x13b427585c1092e 0x1f5c24b4055801e)) (q (w 0x222c18c89c880bb 0x31b2007c00f00aa 0x1af455640558b82 0x4c617989c880bf) (w 0x5561148af9080d 0x25bc49e809b1545 0x207c04c8aa28137 0x2ca4261804d15e2))) (q (q (w 0xa043fe4173889a 0x207c5a6811d0812 0x147c5418a9d01f2 0x26c22680710b66) (w 0x2d457881730996 0x261c62a41759546 0x271c391885b10fe 0xd642c886890d0e)) (q (w 0x2bdc3fe87db0b1a 0x26440f811d01f6 0x5cc26580710976 0x21ac55180b515e2) (w 0x26c28e87f90732 0x128a04cc44d02ea 0x102c03480670cd2 0x5f634686f71242)))) (q (q (q (w 0x78427e849f0c59 0x21fc30487230eea 0x5f41ac87db09d2 0x1c4434881d10e2) (w 0x2d41b181730996 0xe1c1c5886b0aea 0xe8c0ba891b0a3a 0x1ff406787b90102)) (q (w 0x17fc04d819b01b6 0x2a2c1e484230bf6 0x11345788aa30132 0x36e23387fc8133) (w 0x18c43bf896306b2 0x2a8c05a84cb00e2 0x21fc58287db060a 0x26c28f83771386))) (q (q (w 0x5d60b988731236 0x17ec12d808301b5 0x207443881750bfe 0x1f6c551844d10d2) (w 0xddc4e1887f160a 0x21cc48d809b0a3e 0xd8204cc09902e6 0x2e6c2d484f5022a)) (q (w 0x2644e240db8a3a 0x5d616f847e82e7 0x264a0bec7591065 0xb1419e41e9939e) (w 0x8064f984b083ff 0x4de0d981370b45 0x87e4ef8a93112d 0x1ddc110c9c71325))))))) (q (q (q (q (q (q (w 0x8f619488728447 0x29ea125c9990681 0x9360d8869d071e 0x91c3d281790d15) (w 0x21245388b1f0456 0x29340d881af0356 0x1e940bc88ae84a7 0x293458f822b048e)) (q (w 0x6bc0d881ab14e2 0x932098c2530262 0xcb4445424d9626 0x6ac6278a7084a7) (w 0x43212bc1af0362 0x132c09a826f8836 0x127417982f50c86 0x14cc292853504ae))) (q (q (w 0x4c447788a11062 0x6c45388c6111ee 0x8f40d782a30356 0x1f1211eca4d04a6) (w 0x5640bb888b0a22 0x6bc0d881ab14e2 0x5dc0ff88f682ef 0x2c4c439872b01f2)) (q (w 0x29c411e884905f6 0x6ac0d786090d96 0x156c5d941778362 0x20c429285930512) (w 0x6ac53882331142 0x4c447781af0362 0x140c3a988b484af 0x235c12b88eb1682)))) (q (q (q (w 0x14bc02b86d109a2 0x2ba437c8a7106ba 0x8f4424813111de 0x94c0d881af0356) (w 0x1b2c3a881770d1e 0x6bc0d586ef0c12 0x28ca02bca4d0362 0x21240988a71183a)) (q (w 0x6c40d781ab047a 0x262443982670a5e 0x15c298852f18ae 0x23ac35c88f680af) (w 0x23bc53882fb00ae 0x6ac11e88490262 0x170412681b1035e 0x1cb44b0840080af))) (q (q (w 0x42c389413180ae 0x1c1c55b837c82ef 0x5dc49a41ab8a6e 0x2adc224836082ef) (w 0x291451587650a36 0x4f20d7c0570aaa 0x1d52026c049009a 0x4ac38d41b18306)) (q (w 0x8f646989188257 0x25144ee85591129 0x40c60a8679047a 0x1cdc46489f50072) (w 0x1c2c3a88743096e 0x12c4304899313fa 0x39400980b5092e 0x125444a424d813a))))) (q (q (q (q (w 0x195c09588ae84a7 0x23d427d8235091e 0x305412984950f5a 0x1c2c39384b70e6e) (w 0xdc258860913fa 0xe2c1268629092e 0xfd422483610aee 0x10243b284a9016a)) (q (w 0x9c20383a31456 0x15c589809d01ca 0x18dc0aa8a4c8257 0x22bc129424d8c76) (w 0xc3c4b382290456 0x55631b815484af 0xbcc37a8143043d 0x940aa8257061e))) (q (q (w 0x29345158027080e 0x29bc2388a0b049a 0x9401b812b08ae 0x12e425e8a2b148a) (w 0x2740728027080e 0x242a095c4971626 0xdc0958155892a 0x2740728027148a)) (q (w 0x8f2095c5c11626 0x232428b8ac3154e 0x264c3a18c1502aa 0x10a44af846f0892) (w 0x1d9452280370256 0x101c25c83a31456 0x2c4c04e80e5004e 0x9c01281af00ae)))) (q (q (q (w 0x4ae589809d01ca 0x151a0d7c9371129 0x424082884311ea 0x7741858495099e) (w 0x12c43858b250e6e 0xe8c5fb8013016a 0x39401b8027080e 0x297c04e84351626)) (q (w 0x9e58980370256 0x9c22284810f55 0x44020410980ae 0x101c1e386c9105e) (w 0x120404e80b501ae 0x5c2095c109004e 0x26e20b8c5f10b06 0xeec13a85f90bfe))) (q (q (w 0x7764c682290456 0x287c1fb82910af1 0x77457c822503d6 0xc9416e81711556) (w 0x111450785770812 0x18c415417180ae 0x136444e882d11aa 0x2c443388c8309a2)) (q (w 0x43425884b708c6 0x31fc05a817110c2 0x94159801f0212 0xe741c58409080e) (w 0x1114240876506c2 0x38c5268027141e 0x15c04e8b130256 0x4266018280804b)))))) (q (q (q (q (q (w 0x205c3d982c31051 0x132408487ff0ffa 0x49c192818b1696 0x38c0028c7f016a) (w 0x293404e856914a2 0x38c50784091416 0x11c41ad809d1626 0x1204012891f08da)) (q (w 0x134420a4109804e 0x20ba093ca3f134e 0x1b22093c127147e 0x1b22093c127147e) (w 0x2572008ca3f0022 0x35c008812714a2 0x2742b480b50212 0x1204012891f08da))) (q (q (w 0x25942e54011804e 0x18242c885590ea2 0x294438e858b0e52 0x134466641098336) (w 0x20bc3778109134e 0x6840d181a50506 0x2d406b8c0f0d92 0x11b404e8569086a)) (q (w 0x9c2408025123e 0x1045fe87fc8213 0x293405a8325131a 0x4245808aad0d7a) (w 0x2b62084c0251626 0x16fc31f83430632 0x5640718c6d003e 0x2b458e8c9c803f)))) (q (q (q (w 0x7e00f80d70d92 0x7c06b89270741 0x247c23680110212 0x9c01285690902) (w 0x1caa056c09d1626 0x2ad440b40e38216 0x1f0a071c3a301c6 0x112093c80702c6)) (q (w 0x5b40ac80e305e6 0x2b42038471024e 0x15a42368011003e 0x4245898071013a) (w 0x9c0128481123e 0x9c2408a3f086a 0x460138481148a 0x12da00fc953004d))) (q (q (w 0x1c443b8a43157e 0x264c3a1847f05be 0x11fc16f8a58804b 0x1f24252890a815b) (w 0x1f1c06f8bfc81c7 0x35c05680e30a2e 0x285455686bd016a 0x96411440ad8a36)) (q (w 0x65c0d081a3064a 0x2d45268025015a 0x28541d1809d086a 0x146c00f83c5032a) (w 0x9c2268b130022 0x9c2218481195e 0x110c24087ab00ae 0x205a012c057004e))))) (q (q (q (q (w 0x15ec2ff81c5154e 0x27ac3a183750c8e 0x203c364880d1326 0xd840ca8a15004a) (w 0xe8c25c83b7078a 0x1134221851b003e 0x44013809d086a 0x2644420401f80ae)) (q (w 0x18243b58815117a 0xc9444940259022 0x2b612d82ad149a 0x17e2012cb130049) (w 0x17fc3fe80b5015a 0x2ab435e851f004a 0x2962012c0111626 0xb7c21a802513d6))) (q (q (w 0x2c4c3fe880d08fe 0x29b440b40258022 0x264c3a18ab50af6 0x15a44f5846d17be) (w 0x201c4078435123e 0x15dc50786c8815b 0x9405684450262 0x9c240809d101a)) (q (w 0x9602b801f0022 0x14dc0ca8ab701b9 0xac2056c481080a 0x2c9435e830b05ce) (w 0x14542588aad0b02 0x6d41d1839d17a6 0x10d40d58a9101ba 0x2b42228537100e)))) (q (q (q (w 0x1ff400f80b5088a 0x1014008880f1626 0x2b601380250902 0x205a06ec51b051d) (w 0x125c3ff88931052 0x10a42e989910c76 0x146c236854d01ba 0x1014056891f0ad2)) (q (w 0x27405a87fd004a 0x4401384811626 0x5dc4374025803e 0x221c1628086815b) (w 0x2b6056817711c2 0x1360ac804d18d1 0x101c19283a3015a 0x9421a80b5149a))) (q (q (w 0x120448f846d08e2 0x3765898027003e 0x9c240872f123d 0x4600f80dd0022) (w 0x2b206ec0e91781 0x293420383a3064a 0x9400f80b5086a 0x7e58980270902)) (q (w 0x257c012c5c1092d 0x7c0138011088a 0x9c240840500ae 0x2bfc3ff4011981a) (w 0x9e0088482803f 0x2bc30f80310bf5 0x50409d847501d2 0x2b6571847e8063)))))))) (q (q (q (q (q (q (q (w 0x8f206fc4590001 0x37a071c6270c02 0x78a084c35b09ce 0xd82093c77d00ae) (w 0x15c4e1412b80ae 0x5b602b8ac88263 0x320b8c057153d 0x15c004400d80ae)) (q (w 0x5de02b8b048013 0x19120c5c0571705 0x15c3af41a180ae 0x69602b88228347) (w 0x2d420d5c05714b9 0x15c2bb41c580ae 0x78e02b876883bb 0xada0f5c05717d5))) (q (q (w 0x15c4d7424d80ae 0x96602b842a84af 0x84212dc05708a9 0x15c4af421180ae) (w 0x67602b819c84f3 0x1e5a0ecc05703b1 0x15c32c428380ae 0xa6e02b8734851f)) (q (w 0x2aca155c05711b5 0x15c46742b380ae 0xae602b8cae856f 0x17ca169c0570621) (w 0x15c1c942d780ae 0xb6e02b8a3485b3 0xe9a027c057009d 0x15c42642dd80ae)))) (q (q (q (w 0x8ee02b823a860b 0x36a183c0571915 0x2bd4220405780ae 0xd9c100845d011e) (w 0x23e25b803900d2 0x36e44d80c70e6d 0xc362d9801110a1 0x1d0c4908afb15d5)) (q (w 0xd2425889930df2 0x2002187c5750696 0x91c3ce832d00ca 0xc3e44c8a4d061e) (w 0xcf2188c32d1001 0x2c9c0b4850905c6 0xb1445543139102 0x258c35e8313062f))) (q (q (w 0x31c387870d0daa 0x220460688010627 0xc3444d43198b82 0xd62187c30f0632) (w 0x31c387870d12c6 0x17fc3008ab88633 0x48c45681010886 0x176c1f888ab0aae)) (q (w 0xc8e18788a50bba 0xbfc05a84cb0501 0x9642218783090e 0x24bc3de83230812) (w 0x51c192888105f2 0x1f7c07e824702be 0x2274269817e8503 0x1e741a680fd0502))))) (q (q (q (q (w 0xc6444d87df00ca 0x242140c7df02be 0xbec4f284d103da 0x26c440812b113a) (w 0x14743c28325056a 0xc944404091869a 0x204c01f86d085ff 0xc94440831985f6)) (q (w 0x17bc3b086d50ce6 0x227c1a7809104ce 0xc3c45282a3069a 0x8ac17982dc8123) (w 0xc8e162834103fe 0xbcc0c580470201 0x176416e841f0aae 0x29644e640478b52))) (q (q (w 0x1b2c5068047044a 0xc9444088ab0646 0xd3c04888ad0b52 0xa0418788a5069a) (w 0xa060b482fe8123 0xcc61a6834f14b1 0x22b444088df1155 0x22741988057064a)) (q (w 0x1b544b1875b1272 0x31c387870d0e0a 0x229414080911136 0xc4c44d4091861e) (w 0x24444c8881061a 0xd2c54b4091864a 0x5d41984281869a 0x4ac23985fc82eb)))) (q (q (q (w 0x14743c28b9b0bee 0xcc606382008627 0x2f42048c091109d 0x6b45a7419d833a) (w 0xad409585ab024e 0x2444008785065a 0xd0e18788a50a3a 0x50c44e84d50fbd)) (q (w 0x25404f89f71532 0x29cc456812b04ea 0x3541098215024e 0x4545a781ed035a) (w 0x1474151834b139a 0x200418788a5065a 0xffc4fc40958122 0x15b45dc838514ea))) (q (q (w 0x7ec0d189950d0a 0x16a428e8a730386 0xce204fc5ad0b56 0x48c224889d09a2) (w 0x27c0d4804f173a 0x16442d488ad05f6 0xcb41938881012a 0x2004151834d0696)) (q (w 0xc3c452851d0122 0x5da027c1750686 0x11341e1894f0cf6 0x197c16d81dc8123) (w 0xa0444e83c317a2 0x1cdc38289cf1002 0x13c1968801018e 0x1ec43ce40959136)))))) (q (q (q (q (q (w 0x1942048557013f 0x1bdc4a589210a7a 0xd2406387370e12 0x228c44d834f0696) (w 0x25444c8311009e 0x194204809e812b 0x1f7c04888991242 0x1b541408acb113a)) (q (w 0x1bdc2588aad164a 0x20041a583490966 0x2541928881065a 0xd3c1a480ad0aae) (w 0xc42048c04f1146 0x5d404840958502 0xc5c17f4091909e 0x15ea048c84f0122))) (q (q (w 0x1d1429e8921062a 0x11fc2598a8f0dee 0x228c1a7834b0692 0x27e04888a5009e) (w 0x1b5418b81790681 0x1e742ec822b155a 0x14f42ab85d70852 0x16441a4847f151e)) (q (w 0xd3c25987450af6 0x13c4518091114a 0x27e04f88990696 0x176404f82451101) (w 0x14f42bd85570b22 0x11fc2598a8f0e8a 0x22941a7834b0692 0x213c02788a30122)))) (q (q (q (w 0xd245f784b2809f 0x102432640918696 0x22b43ef8a4f02be 0x2a740d58177023e) (w 0x2a8c29c85fd1506 0x27e0a3844d0786 0x2b644e81e90501 0x2c94140409f813e)) (q (w 0x147c04d80ac822b 0x213c18882a3013e 0x2b6196884e813f 0x226c05683311001) (w 0x5d41a68349013e 0x2b606d8310813f 0x229c04f80911131 0x114c5414091809e))) (q (q (w 0xbcc631409f945e 0x5a456581ff0fbe 0x2204162832d1002 0x1644455884f064a) (w 0x12cc36a874515d6 0x45440040db955a 0x2b208ac32d0962 0x1c2c04a889d0136)) (q (w 0x5d428e84b1164a 0x246151884f0122 0x22b406d81151139 0x229425987451586) (w 0x229c1a7834b0122 0x21a2027c84f009e 0x264a027c04f0652 0x5b4261409190ba))))) (q (q (q (q (w 0x13c4274095877a 0x15d44ac8580809f 0x36e12c85da815b 0x4560a7892d0679) (w 0x48e11a81650ac1 0xd8c093c4350911 0x154a0a1c53d0bde 0x2340ca816d0ad6)) (q (w 0x121a0b2caed0706 0x110c095416d889e 0x1314577811e82eb 0x4ac22181aa823f) (w 0x68e2cc812a832b 0x65a0e1c0ff0255 0x5d424341fb88a2 0x42c55d814e8427))) (q (q (w 0x223c300864a842b 0x91644a8887112e 0x5e60bc824b107d 0x92e027833704dd) (w 0x1e32137c163102d 0x2dfc095416b82d6 0x121c04681fa8503 0x27942d785010782)) (q (w 0x7ee28e80ff0502 0x2c22888c502e1 0x237c48841718a3a 0xbfe489889110f2) (w 0x2932140ca050501 0x2340b8819703f2 0x7ec28e828113ca 0x41400c8b5882e3)))) (q (q (q (w 0x12dc10084930072 0x30da01cc04f0872 0x294c5b041fb8aba 0x1e3c1c682a48503) (w 0xada187c04f0a1a 0x26fc0a742818502 0x216413642b7855a 0x1fbc0af881084db)) (q (w 0xc5658988788623 0xc5e4488079189d 0x98c10181d518b5 0x2bf41c4831713fe) (w 0x2044476883b096e 0x13c448815d00f2 0x233406384b682bb 0xc5c1538afc866f))) (q (q (w 0xca443c8079096e 0x204407c85c1149a 0x46e08d81170622 0xc4655180cf1265) (w 0x3052121c2431499 0x28c60a43118622 0xce625c81a08147 0x23fa0aeca2302b9)) (q (w 0x145c0da839d0aa2 0xd8c2f782b1080a 0x11fc100875b0cda 0x233421a80c71326) (w 0x241c1968811089e 0xc4408d82b30a36 0x112c1db812b1346 0xcf61338878865b))))))) (q (q (q (q (q (q (w 0x1314188832d0652 0xcb6526811b0672 0x30f219cc6c11325 0x1994134847f0cda) (w 0x23b441d82c1057a 0x2ccc02788911022 0x2a0c48381ef04ce 0x2d419c82ed05d6)) (q (w 0xbec606831104ce 0xcb464c89131122 0x58441442ed8236 0x2ac3e582c30172) (w 0xc4444882ed014a 0x244c0518c0d1022 0xc9408d832d1932 0xc940ae40a5949a))) (q (q (w 0xc440408c0d014a 0x121a052c315149a 0x144c0864161819e 0x2b1c0de840b06ce) (w 0x1a433386690d46 0x12c437c84b7020e 0x170444842c3809e 0x74416182ed82d2)) (q (w 0x11fc1f7866d0562 0x22ec476883b0102 0x31c1888267014a 0x25e2161c811119a) (w 0xc52196c8d1134a 0xb2448842c38586 0x20443e580b907de 0x57218ac87904ce)))) (q (q (q (w 0xc5447d80ab0b82 0xc4408d80811626 0x206161844f0146 0x4fa051c15902ad) (w 0x2ac0bd891309d2 0x313c18b881305e6 0xc9c44886090d96 0x7820aec11b0102)) (q (w 0x231c38b822d09b6 0x13c3d488ed1076 0x55c0bd81810fde 0xc9c44882bd0582) (w 0x5b60b688cc82af 0x294051815d02ae 0x20406686090e46 0x28e040899b0236))) (q (q (w 0x202066c32b0101 0x2f40b64081864e 0x3340408b35016a 0x1e32040c3110146) (w 0x99c15b40a3847e 0x31c08a40bd95ca 0xea45b78b94819b 0x21e445480cc8237)) (q (w 0xbb419b40cd9122 0x30344088b1310f2 0x11440b0893282af 0x13c331415782ae) (w 0xe027800282bb 0x19a20b6c04f0ccd 0x13c2b1417b809e 0x8fe027871a8303))))) (q (q (q (q (w 0xd4a161c04f0db9 0x13c37042ed809e 0xc56027882a8623 0x1a6218bc04f0dc5) (w 0x13c32e4327809e 0xcde02786608657 0x1aaa19cc04f1299 0x13c41e4343809e)) (q (w 0xd260278b46868f 0x2eca1a5c04f182d 0x13c041434d809e 0x9de02782768107) (w 0x2eb2134c04f04d1 0x13c316434f809e 0xd760278c6686a7 0x21ea1b0c04f1009))) (q (q (w 0x13c4b54367809e 0x996027826486eb 0x129a1bec04f0e01 0x13c563437f809e) (w 0xe1602785b08707 0x106a1c5c04f0cf1 0x13c2e3438f809e 0xe660278c288727)) (q (w 0xc22031c04f00c5 0x13c3c74309809e 0x2de02780b6873b 0x2a32027c04f011d) (w 0x57c1c2408f81be 0x54060817a81bf 0xe161cd807682bf 0x19021cdc0fd0711)))) (q (q (q (w 0x110c1418a690ee2 0x46449481ab0262 0x2a44589804b064a 0xdd21cfc005078a) (w 0x1ff443b807110e2 0x1cac0c8826304d6 0x140e581cd15fa 0x73639588668323)) (q (w 0x644114822b115e 0x87c07c852103b2 0x12c1928c69073e 0x4741e28a911626) (w 0x175411441918232 0x6a40d681cb0b86 0x13dc2c680a904ea 0x2ca404d83e90a3e))) (q (q (w 0x12c08c839f0322 0x2a44201800b000a 0xf140d08b13078a 0x64647982928153) (w 0x6b606387470a11 0x69c50880330321 0x9e45348641063e 0x39420189290506)) (q (w 0xd6c1fe4033806e 0x3c414940338066 0x18fc5b382970323 0x7740c4846f08e2) (w 0x6ac0988033185e 0x3941e284031252 0x47419280050016 0x2c4c05480370232)))))) (q (q (q (q (q (w 0x27040f280f08067 0x62401b829308e2 0x21140888292834f 0x30bc0ee8189034e) (w 0x3941e284031252 0xdc08e80050016 0xc9408c8b130152 0x223c08a880e8223)) (q (w 0x305411e82231452 0x88c43f4115938a 0x2fd406680c710ee 0x21fa08ac037022a) (w 0xcc443b87db0b4a 0x10d400f821f019a 0x44408a84cb097e 0x101c1b18033043e))) (q (q (w 0xdc1e284030812 0x31a407c8b130152 0x7e08c811d064a 0xa5c1dd80730321) (w 0x4c431f8b6708e2 0x175430885c30356 0xfac141822917d2 0x7642c686850a96)) (q (w 0x101c4948325003e 0xf1432f80370806 0x47407281190096 0x2a458980050016) (w 0x242a00fc3c50342 0x243443b888f11be 0x7e00f8a4c8067 0x66c00f8c271741)))) (q (q (q (w 0x130a039caef003e 0xa3c62140a9889a 0x1d412782491092 0x1ebc44b802b00b6) (w 0x564530816702d2 0xb4c04940cd902e 0x33403a89a7005a 0x1f440b4889702b2)) (q (w 0x59c3d7805b02c6 0x1ec1f48a61102e 0x59c3d7805b02b2 0x225a049ca61102e) (w 0x1ebc0b480930486 0x269a049c81702ce 0x2c404b812b06f2 0x8c3c189a6812f))) (q (q (w 0x25c16580ef0256 0x564530848b090e 0x8e13787d10126 0x205c01181670f5d) (w 0x24e1d68a1c8047 0x182c05382610519 0xc9c34982f5059a 0x25e0dd86a1066e)) (q (w 0xbd433282771359 0x2242053c83b11da 0xa9c25b40cd91e2 0x2ec19f411195fa) (w 0x8ec0578c928177 0x252c16f8150822b 0x11fc2b0851705ee 0x4d434588af0966))))) (q (q (q (q (w 0x47641d88ed120e 0x9920b1c8510d05 0x1b2c35e81f10c1a 0x59e3048aad15ce) (w 0x20ec47688ff023a 0x59c1be411d920e 0x23b408e830d1176 0x313a08ec9071076)) (q (w 0x2f4061811d05ee 0x99c572886d0d06 0x4761958664817b 0x1d020b3c3730041) (w 0x5a444b41898a3a 0x91c5864191902e 0x69e0fc8ad68343 0x99c16480b9056d))) (q (q (w 0x29ac4c181fe8357 0x72e13b839c8377 0x211c47c80670942 0x62c30c41d989a2) (w 0x2b3418b41e58636 0x90e08588868447 0x641c6832b0739 0x19c08284af1242)) (q (w 0x32e19b80ca820b 0xc52124c4d10c91 0x93e0338277093a 0xbd417b81cf17b9) (w 0x9860ff813512ea 0x9be06b802b0531 0x13e202fc05f0865 0x42c2f242758bfe)))) (q (q (q (w 0x3b622880ec8507 0xa3603e83ed00e9 0x4ac00483791431 0x125a02cc05b00b2) (w 0x31b460685c11472 0x152147cc0d0b82 0x2c402c4055981a 0xac13780f501de)) (q (w 0xa3c02a80d7092e 0x31a460685c102b2 0x9202ccc0d0b82 0xac636428f981a) (w 0xa3e60685c1051e 0x8c35d858d19b5 0x7f420480050c82 0x864108822b07d6))) (q (q (w 0x9bc07a81df0012 0x3342cc812b051a 0x35c07780b104b2 0x1646348c6d051e) (w 0x30340ac85c1092e 0x1664576812b0212 0x3bc0588279000e 0x31b4147815901ae)) (q (w 0x1704606849718d2 0x45c260400580b2 0x2e9464e4007889e 0x17046348005000e) (w 0xbac1798114800f 0x293456d81ed0eba 0x5641338aad0ce6 0x31a40028c9d00a6))))))))) (q (q (q (q (q (q (q (q (w 0x170424b8c6d005e 0x3644be80768013 0x14c0ac800900e2 0x125c6368177005e) (w 0x464003801f1436 0x17046348005193a 0x2ac16581768013 0x31b40038009019e)) (q (w 0x1e2e0849718d2 0x113c08b87f10045 0x31a4636800b019e 0x8ec52640098b82) (w 0x4ac017800b80ea 0x1341df80af0162 0x64464e84e900a6 0x31b400281590012))) (q (q (w 0x1c2e0849718d2 0x50405783208013 0xe5c5d880530362 0x4ac017807700ea) (w 0x56402983bf1876 0x170424b8c6918da 0xbc27740238c52 0xa44090405982ee)) (q (w 0x113c47d8059027e 0x5640118c9d0156 0x125c6348c6d000a 0x2465c86290b82) (w 0x142e08c69000e 0x9e42014007981a 0x8e236812a8013 0x3c4077802d01d5)))) (q (q (q (w 0x1d60a4891880b3 0x3ae39583351665 0x3be27780a1060d 0x42618e831b0019) (w 0x1dd44bb8b310ee5 0x17b43b08a0d0ce6 0x5c421a82670c02 0x12b208ac2fb090e)) (q (w 0x33c240818905f6 0x1c66b8c6d022a 0x1704606819100e2 0xe5c00283870272) (w 0x45660685c11626 0x45408bc2a519b5 0x325c0038cd70812 0x4561b18c0d0b82))) (q (q (w 0x2aa419781a10c9d 0x336c4dd851d0a8a 0x10241b1818b054a 0x141c38cd7192e) (w 0x17046348497072e 0x10ba08cc007181a 0x336c08c83eb0b52 0x10241b18b13054a)) (q (w 0x30340038cd7192e 0x4561cb81150b82 0x120a08ccb1300e1 0x1e040754121888a) (w 0x122c24180b508da 0x3ae058812102b2 0x12c19d822b0e95 0x4fe022813d05e6))))) (q (q (q (q (w 0x4fc05780e90015 0x31a40298c6d02b2 0xb1415781b5092e 0x1af403880b50272) (w 0x32746368b7d155a 0x120c047848b000a 0x1c08a85c1181a 0x1464e805301d6)) (q (w 0x2df4038849718d2 0x17046068c6d022a 0x2c067848a8017 0x17046068c6d022a) (w 0xfa41bd813c8017 0x13bc165806f0256 0x23e05580cf02b2 0x31b2075c4690399))) (q (q (w 0x170424b8c69011e 0x140408b408f981a 0x1a9c0e882b0822b 0x2ab415282850d7a) (w 0x99c5738b33040a 0x2d406c8071039a 0x90c4448459090e 0x170460687ff000e)) (q (w 0x4ac1f083eb022a 0x10241b18397070e 0x1c64b8cd718da 0x23c64e80350016) (w 0x4562e08005181a 0x14740fc83a30b1d 0x2c9439c830b149a 0x1c1218cd70962)))) (q (q (q (w 0x23c64e800b0ffe 0x10d42e08c0d000a 0x1b6208bc1150906 0xfec2c781390a2a) (w 0xc2c52681f90746 0x11fc5928a8f0e72 0x120c21a81170962 0x1ffc003824319ae)) (q (w 0x325c005849704b2 0x454002808f193a 0x45448f85c1181a 0x12845f3408f800e) (w 0x2eec0ed81390876 0x4562e08cd70996 0x10d424380d90399 0x17043ff8c6d1776))) (q (q (w 0xb412886ce822f 0x45c26881910212 0x31b40ac804505e6 0x1ffc003824319ae) (w 0x31a40028c9d00a6 0x4542e08c0d092e 0x1c12188891042 0x7a460685c10ffe)) (q (w 0x2c422d8c970f06 0x30342e08c6918da 0x141c1798274822b 0x11143c180450322) (w 0x10bc08a80011442 0x23c1ab835b0162 0x31b46348cd70016 0x303400385c102b2)))))) (q (q (q (q (q (w 0x16f42cf86ec8017 0x260409c85590942 0x12c43048b250ea2 0x28140c88a49006a) (w 0x31a41fa84091442 0x326c13c845b19ae 0x1ffc00382431112 0x10a4636830d1122)) (q (w 0x17040058c0d092e 0x91458c8980811f 0x13ba08accd70322 0x62c022814500de) (w 0xbcc2c881ed022a 0x1c40e685cb15ce 0x2c9409c8b130ab2 0x23c30484b10ea2))) (q (q (w 0x5643ff82431122 0x109c2148409000e 0x326c63482790162 0x2c6368497061a) (w 0x162037c5c1181a 0x62c32185070022 0xd842c885ff0322 0x143c25085cb02b6)) (q (w 0x156430487510ed6 0x56409c8b131126 0x31a463680b1092e 0x3340b487f71012) (w 0x1bc2e0830d1936 0x125c214842704f2 0x2c2048c0d0b82 0x1e0c02d812a8017)))) (q (q (q (w 0x32241128c9d00f6 0x1704634800502b2 0x14464e4011804a 0xad4206812b08a2) (w 0x16442c58cdb0a2e 0x44114822b0b9a 0x2c6c0da85150652 0xa4066855913c6)) (q (w 0x1d44002840506c6 0x9423f8a8f0c12 0x303464d81390016 0x3272008ca4d0b82) (w 0x440178bc109de 0x142e0815918d2 0x31b4606800b004a 0x27a2008cc0d0b82))) (q (q (w 0x162c1e08c9d181e 0x9242c88589068a 0x140ac815b0576 0x335c634852100aa) (w 0x326c00386090ed6 0x170409c86010022 0x6143c44025981a 0x14840058025019a)) (q (w 0x440c882490b22 0x30340038cd70272 0x99c08c40258b82 0x1d6c66d85170bd6) (w 0x170409c860115aa 0x170464d8191004a 0x19ac18b4025981a 0x17ac30286030053))))) (q (q (q (q (w 0x2df40388267162a 0x165c58d836306ca 0x156449285170b2a 0x146295847f151e) (w 0x303c1c380ef0909 0x162c1e08355193a 0x140ac8589068a 0x1662e0849718d2)) (q (w 0x145c1d480510af5 0x1642c88a5680a3 0x14842ac805119b6 0x18243a8813919ae) (w 0x326c56a875b0e86 0x1542e08025192e 0x3340038c0d0022 0x1e22028cc0d0b82))) (q (q (w 0x15ec2c88aa906ae 0x2d1466d85170752 0x335c290800f076a 0x325c64d8ad50e86) (w 0x1c2e0802500a2 0x96008800b181a 0xe1a028c0cf0edd 0x2c0ac848b070a)) (q (w 0x1540288c9d00a6 0x9463480050022 0x1662e08c0d092e 0x5fa037c0e900ed) (w 0x64466b843509a2 0xbc08489cb0b82 0x51407c8077005a 0x14c02c80dd027a)))) (q (q (q (w 0x140ac8497193a 0x30342e08c690016 0x9402880070002 0x30d2008c01100aa) (w 0x1e0c243812b0142 0x1ea012c0cf0156 0x14c02280518642 0x4ec14b805080ab)) (q (w 0x56424380f10142 0x170405580cf0016 0x1e0c0c5812b00b6 0x33c0ac82cb004a) (w 0x30342e084970156 0x16660685c118d2 0xbec26586910271 0x4558818b0322))) (q (q (w 0x31a40088007061a 0x10da047c5c1181a 0x20843ff813900d2 0x1ffc12185c11112) (w 0x335c2658001011e 0xc342e08c97000e 0x121a047cc0d0022 0x2c422c8bc101d2)) (q (w 0xa5c08480548143 0x116405880f1008a 0x56406c82d5090e 0x125c634800b000e) (w 0x146068059193a 0x1caa02ac08f0b82 0x4f402280f905e6 0x2c00381590142))))))) (q (q (q (q (q (q (w 0x1402c8c9d00a6 0x1704606849718d2 0x15602a8071011e 0x16ea038cac10241) (w 0x1c409583f30fae 0x3414f829701e2 0xb401782190212 0x12c03b807b0d0a)) (q (w 0x56409e804d008a 0x14c00880070016 0x31a40028059193a 0x23c2e08c0d092e) (w 0x564037401180aa 0x16464e80530016 0x31a40088497000a 0x3d2026cc0d0b82))) (q (q (w 0x156016807f03be 0x13402a810900a1 0x3274029800b02b2 0x2bc24b800500b2) (w 0x30342e08c690022 0x4ac10d80f2809b 0x1ec016802f001a 0x2bc058804d00ee)) (q (w 0x3274029808f0022 0x17040ac8c69092e 0x2c6068007000a 0x17046068c6d00b2) (w 0x1e110862e800b 0x2e00281550d05 0x4625b8a7d02fd 0xb60b686a903e5)))) (q (q (q (w 0x2b9c395803b0602 0x234407e80c3017e 0x1043c5824e809b 0x12da028c6090e46) (w 0x1be42678105049e 0x104425884a10ca6 0x2c47488391172 0x31c020400b920e)) (q (w 0x15626c838280a7 0x2a8a02cc0690685 0x18fc486406f816a 0x1c626585ff0c02) (w 0x2e5c219853b0365 0x1b941888733099e 0x17b203bc19f0cd6 0x1dc12f82ad14fa))) (q (q (w 0x20e4038862703ae 0x1d6c304876b11d2 0x128455686bd1326 0xbcc24a88cb093a) (w 0x177448340718412 0x8ac31385570b92 0x8c24340778812 0x23f431f85b51716)) (q (w 0x178c05a853f0c7a 0x1af428d8975055e 0x223c23f8a8f155a 0x17fc24a88cb0b82) (w 0x8e300890d0c42 0x73c184841917b9 0x181412589070046 0x1c408680770c42))))) (q (q (q (q (w 0x26c462782f30412 0x20e42e0849d111e 0x1dac36582a311d2 0x640fb40238c12) (w 0xd441d84019802e 0x1de28e828080e3 0x255203fc5050655 0x12c459286db0de6)) (q (w 0xfe199803e811f 0x19c19b40a197fa 0xac416381bd0d42 0x2ab435e826717fa) (w 0x2be06389968157 0xe436d815f0705 0x304062807e8163 0x210c21c86c7073a))) (q (q (w 0x297c0d788151216 0x1fe3418493092a 0x1b0430486cb0631 0x24e443f40cd9326) (w 0x2ce405840d991c6 0x32942588b2513da 0x2c621c89930eb6 0x329405880c70071)) (q (w 0x10e44c9875b0bc2 0x14245624039806e 0x207406f87da8163 0x12dc06388c310e2) (w 0x2ca06ecc030d06 0x36a074c6150636 0xbec57f40ef848e 0x7840178c3081eb)))) (q (q (q (w 0x4160c184cb02ee 0x22fa084c0c702e5 0x49208ac4fd092a 0x3d440b41179262) (w 0x1f6c06f886e81eb 0x76a06fc871103a 0x1fca08cc10d07f2 0x99c3ea87e704c2)) (q (w 0x1b5408c8c6b09a6 0x6ea090caad0d7a 0x221c47087e505f2 0x19419480df0242) (w 0x171456a8a4d139e 0x486601814718d2 0x1fb209dc2d102d5 0x1334269843f110a))) (q (q (w 0x19c00181190dfe 0x2fc4e787430326 0x12dc56a80c70186 0x37c601814718d2) (w 0x37405a81708007 0x7fa09ecc03096e 0x23843f286d505f2 0x4f40018aad110e)) (q (w 0x4840a38c6901be 0x6a412a40039626 0xb7405981e30c36 0x2f1a059c5a915e6) (w 0x1a0a06fc9ab14d2 0x132c0c589431562 0x16a4140812d01be 0x242c13b830e81bf)))))) (q (q (q (q (q (w 0x48603388f510fa 0x4f643b8b2f090d 0x1d24293811b11d1 0x4f413b824f0237) (w 0x1e2c08c81210942 0x2d425880670e4e 0x98209ec193096e 0x4f4341413f84ce)) (q (w 0x18a408580df0162 0x1d0c4e783f50b8a 0xca4258867115aa 0x76443f40b18006) (w 0x12dc08c87c109a2 0x2c40a0c10b027b 0x2c61948ad5139e 0x99c0a2c06504c1))) (q (q (w 0x235444388e110de 0x171419480b1105a 0x2c655686bd0daa 0x92451e896d026d) (w 0x336c1d280df0322 0x10e408588850616 0x143418cd70272 0xfd42e285370162)) (q (w 0x2b544e786c10006 0xcaa058ca4d028e 0x21dc18a83a9042e 0x46a06fc06710e2) (w 0x128406f805104ee 0x1e2c08c8121099a 0x12dc03381930e4e 0x42c08cc4b100d2)))) (q (q (q (w 0x18a42e283290237 0x1dc56a8743139e 0x1de52683f50162 0x2b544e783290281) (w 0x34203bca4d00ee 0x4de0028683028e 0xddc14d407780ee 0x2d446183dd0916)) (q (w 0xb140ff808705e6 0x2c4c55686d510de 0x51c66b888711c2 0xe00180b100ee) (w 0x1b540ff8b1310dd 0xc4718aad05f6 0x1dc66b888711c2 0xbec5354003828e))) (q (q (w 0x1de44a887d1232 0x6ea058c06704ed 0x5c4341414185f6 0x3920a4c0b5018e) (w 0x3dc078802b013a 0x22fc191886a8057 0xc3401c409d9106 0xc29b809d0073)) (q (w 0x2765898aad0daa 0xbdc0e781f104c9 0x4d457384330186 0x21ac4f380410376) (w 0x209410e88bf1172 0x1af40a388831166 0x14dc01c40e5955a 0x2c4c04e80e501e3))))) (q (q (q (q (w 0x237c460409d8006 0x3de44188bf10d6 0x2c4c55686d50072 0xe60018537013a) (w 0x190411382950315 0x2762d480470166 0x8c432a82f70b0d 0x82059c32b02da)) (q (w 0xa6c341897d06ee 0xbcc05a80c707ba 0x279c0998c4f010e 0x220c01c8b1310d6) (w 0x7740b340218006 0xfda099c4eb0316 0x71c12d8b2104e2 0x14740968b9f0b0a))) (q (q (w 0x4cc06e4155861a 0x5660108b13061a 0x3720afc24118a1 0x59e0108b13061a) (w 0x59c0f289ab04b5 0x564202837302be 0x2c4c0a3832f061a 0x27120acc0390042)) (q (w 0x8a40f68215018e 0x96c1798637037e 0x7944d583dd0c76 0x77430980dd0266) (w 0xc343418159084a 0x2c4c0a3832f02aa 0x313a010c0390042 0x230417d8b1313ce)))) (q (q (q (w 0xc3401080031106 0x84392823c8073 0x1a0a010c0390d06 0x22c401cc30d14be) (w 0x230a001c0210006 0xc340c34021861a 0x4ce0b4800281bb 0x22540aac005030d)) (q (w 0xe001813302b3 0x4ce00280d10d05 0x8cc0afc2770cc9 0x10417b82f50076) (w 0x99c57e84b506fa 0x23d4421887d1222 0x128402841678216 0x1164238804480a3))) (q (q (w 0x60c2438ab1004a 0x20ec4768050804b 0x116001816710f2 0x14a43108b810755) (w 0x248c652834f14ae 0x121c1b18435054a 0x2d4341822f0916 0x1be43a8875b00d2)) (q (w 0x1254250849d12e2 0x182456a8041021a 0x18a402284110962 0x4f2022c00302ce) (w 0x42c02284b1164a 0x5e403081ca808b 0x62c012879f046a 0x230425080b51562)))))))) (q (q (q (q (q (w 0x1efc17989e10d06 0x6ec24a8141056e 0x21ac4f382670356 0x22ec4598825117e) (w 0x2c4c0858147008a 0xbcc01240458006 0x1a0c3d184cb016a 0x2c041f78c4f1032)) (q (w 0x125436a8235021a 0x4d42088267058a 0x238446e886f155a 0x51c58980451162) (w 0x10744b940458006 0xfd4078413d846a 0x11401c8b13008a 0x144433403982d2))) (q (q (w 0x222441088831626 0x374078c887008b 0x2ae03480aa82d7 0xe444a815502d5) (w 0x5ae02888788073 0x23b441d88bb1626 0x5ce001891111ba 0x4820bccb07062d)) (q (w 0x486421887d0292 0x10d406f88850015 0x1a0c0b884870326 0x118c09084a1092a) (w 0x1a408586db09fa 0x18243918041016a 0x2b543a184b1164a 0xc01c81731626)))) (q (q (q (w 0x22e4282838a8017 0x52405f892b164a 0x1b6c2588123002a 0x127441288b30082) (w 0x21ac4f384950942 0x51c005821d117e 0x2e01c81731626 0x122c5c383630a25)) (q (w 0x1a0c05a82fb05f2 0x313c37c84a1093a 0x12c424a810d010e 0x21bc13f8039858a) (w 0x2c4c00588b111c2 0x31c0b140038006 0x2712005c041016a 0xc186868300a6))) (q (q (w 0x8404340539626 0x14c470886f058a 0x2252001c0031626 0x11a2010c00301e2) (w 0x2c43340538006 0xc443802100a6 0xc0ac81690007 0x51c194850a8007)) (q (w 0x102c26c81e08017 0xb6423781c48043 0x139416e841f0256 0x37e0d98b9680a7) (w 0x3c62b2834b0e79 0x185c6308c4b0825 0xc8a090c56113ce 0x13a43ed854903ea))))) (q (q (q (q (w 0xbcc17c86410996 0x53415641498b52 0x17d413382c50376 0x52419f86cb136e) (w 0x291c115800b0cfa 0x52600184e50b52 0x58e345813510fd 0x492031c27700c5)) (q (w 0x5c635182a9142e 0xb140a0814d1051 0x19f40a385f518e6 0x23020a6c00b0292) (w 0x534459886b019a 0x5260a4800b0aea 0x40425081d701e1 0x2db2078c6011402))) (q (q (w 0x21f40428a4d025a 0x151424189c4810b 0x4b45868a071556 0x2140dd8a4d048e) (w 0x11bc17984c301f2 0x4ac5288b610c82 0x13942d486fb0262 0x1cc4034816c810b)) (q (w 0x130c21a85ef0366 0xd220a6c5750996 0x7842328207081e 0x840a686311212) (w 0x28344e3872705d6 0x3e40838103128e 0x2ec36586cd0da6 0xbec13385750da2)))) (q (w 0x23d42ba80cc8177 0x37a0a6c87d1232 0xbb424a87310dfe 0x8425084d70696) (w 0x28344e387270ee6 0x21c436586cd0da6 0xdf8c02 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,127008224313375),(2,1761313),(3,68727262249020),(4,116562125734033),(5,13825925151),(6,98967590600843),(7,1139543211708235809),(8,7932514332890752081946),(12,63229100089351),(15,14698537099),(16,1585335793613381664),(17,70726625077493879454228512),(18,314457465226928890064963258063946574340211),(19,118211393142935),(20,247613398103517349159771635746),(21,4340958121495338938979303585644689),(22,32038157726939636452900870),(24,2810179763443621799824465946308431182656798834),(25,96723363782131361726152736),(27,14362787926),(28,4421864902289353990648084708982815),(31,777461105199692872552538366001),(32,50029926801430),(34,62266763804863293951311903),(35,5132046387853694033956232042569760),(38,86442439330994738541355037),(39,2312449737668424247267662166745110),(40,299611716010215628279508107295),(41,76473450479735144071774323),(42,1837537374155546711),(43,9335137998015349612658),(44,1842015680585785371),(46,1085473075192119329),(47,63225677144102),(49,963203790789423287947157970954),(55,120410952581143),(56,12175256455500754657290),(57,8670960626971927199878),(58,9298212921440700211255),(59,94909974863552731895717914),(60,1080969474155085885),(63,57494912166266088619629111759084486688),(64,131956093378672),(65,4612136405880197603357),(66,42041724009314086543860182745629597728),(67,2398328961400091959318),(70,127008022642823),(71,19109802600157536914418208596308410374),(72,63228495937586),(73,1630361895557521419),(74,4766911016672049768654339180806282),(75,38091735754146744303213380939915478966780932734982),(76,986406528108871734),(77,1017933926738870386),(78,2821372338866593700309194748959397224311611424),(79,8671010166567827824754),(80,6369444173131509922949790114914326),(81,34759015642881988864745494),(82,1080984320984899696),(83,39880389572546331324682821042889220106),(84,990912328974418034),(85,2454456319081410992214207551946770),(86,69520318695538267999698986),(87,11437499287489516716063),(88,14351922703955445145623),(89,53171574250566330924441094829604159494),(91,247610978702166955280281190406),(93,21468247400057169099141698294716124690207123701791),(94,39881586497171348556096573186737700895),(101,212942008510136900825406062598),(102,37783175091530655351627808),(104,105563720179745),(105,1135007166018027574),(106,139104395567159),(108,708177872841473378325411135519),(109,1085497266796888209),(110,15503843449),(111,3579517350698925347877485819115964621130219552),(112,968389382498607239),(113,113648325166625140465532984),(114,38884340952091716686639759293243719711),(115,68725584298016),(116,9335137998011993661554),(117,864754354669191194),(118,1098996516981465202),(119,1085497266796880017),(120,1393961290683678002416066883485146312302010400),(121,39216688545572550453213172169052496012),(122,9297978755147576377374),(123,96723363656030572159549472),(125,8670956121169920614514),(127,1139534964968824946),(128,36574286156377732552253472),(130,7139955416177934712275094811541536),(132,8080493622094966546455),(134,6174670880),(135,105564860842038),(136,2213866024262623813658),(137,9335137989215363416119),(138,12987435631543344357408),(139,51509653890049997393332488773183012898),(140,492786361158871087616093167437291880439834),(141,60154585102401255812511372978185043999),(142,247603725516224686323537100806),(143,8117553791811875733642),(144,23112682199990981755431244776107081203375382200351),(145,508942495779119121),(146,93702598165047054264844328),(147,118210788769875),(149,14228750536),(150,9335137998015349252265),(151,1080985420496978064),(152,139103053766856),(153,12886196257),(154,544971292731113504),(155,12885172255),(156,105563720450081),(157,1441218405574352921),(158,15200662114418351669265),(159,435612939698094220827694869585666811101200),(160,37783396492972694387818522),(161,7505377983404543734616880419979314),(162,3568541202006726980074757613232416070268354591),(164,40047760311268013727530961577980461087),(165,827042477460455760500823244872),(166,76170997425157392092897312),(167,1288047087694594070),(168,276899572657911084732245871725231149004965029429477410),(169,247614002861602096447494873094),(170,991265),(171,1080944732324888602),(172,12885426209),(173,13872496542763753201720),(174,1787947744971800582),(175,2028377149487147582856308617043978),(176,118211594100883),(177,9297978734806611394592),(178,596756922334663842718372937863),(179,4868228951322718529614233190268959),(181,39880531571710683910901292091616526367),(182,1823976541990764550),(183,914317596245057682),(184,4504915245878578236202677340433134434696626210),(186,986406530055766216),(187,121510733349021),(188,2292159898610742275262347133460514),(189,1841990940500246534),(190,309521584070553929409848901687),(191,50583642456090),(192,500916249596007452945182747866694723174472),(195,1753209),(197,139103053611165),(202,9335038907826619105480),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,1139543212648259791),(207,14905419600110310195234),(209,968390481808662663),(210,9335038901779036323954),(211,1062978719373975691),(213,36574249042195059503743001),(214,26297162157928485549760538),(217,194620672491619),(221,36574249087246450550898714),(224,8634058098081557733406),(225,9335070433024010682482),(226,1139531116342476954),(227,1040455772629491847),(228,1135020363647705166),(230,7084369442662863306778),(238,132505379938511),(242,1139543210299138205),(243,139104060145757),(245,986399382491603098),(253,1612355193965133897),(254,923349534779777160),(255,11806461178467179749408),(256,47834259308566),(261,409857804808216601),(265,986406529585971350),(267,409868250168680467),(270,981897979068268571),(271,138551351279677),(273,2292159898610742275262346529480738),(284,2271877487495047783010237644292127),(286,16913186940),(287,307039356319764441765379637276),(289,981890276178255899),(293,2292159901028889030869387816869922),(294,9335137995265295384776),(295,2454419173928798364130139305140247),(297,12885614656),(299,76472638732920062094139546),(300,132505379938449),(302,983070),(306,16616668440122389751175401863024558086),(308,1751918948825391110),(310,1040449724912812182),(313,1017933924591100018),(315,14351814606019314769930),(316,116562259992721),(317,4125806661722910743014263376384913609589063714),(320,9335137998015014060238),(321,4612203982968177786911),(323,100065759207481),(324,67959316865511071794822338479277752352),(334,66499000712079526019022982),(336,127008022667399),(341,76473450466220498912600240),(345,129207314800794),(347,16926990841650492131721238),(348,132505379922118),(351,123617129618052973334986786),(353,1787984033285242952),(363,1058470171944542382),(365,71032472535644279485292658),(366,1139543212648005808),(367,3449203),(372,71952335094392443473864382451326074903),(375,94909974516711234795290650),(382,1414193508469940250),(383,96723363809152959490424864),(386,968390482010407057),(387,626446022704158281875865084041),(389,1558295504352788506),(390,15503909071),(391,14315155341340563955791),(392,1824012830304206920),(393,8892389116448727556210),(394,1747451636638908488),(395,1837523629186318408),(401,792358098593123057195991621664),(403,1769969634775760968),(405,1751918947952836614),(406,292761465650389014),(412,36272091640008665385730100),(414,1080963973845483571),(416,1441187618644951072),(417,1841990941372801030),(419,299613227610234533879222730786),(421,1824026575273435208),(422,1837537374155546696),(423,37480722275694266527842348),(425,63140865388219903370051416335550390344),(428,1288047087694618646),(430,1824007879146037254),(431,1139531116678127770),(435,307042983687595652805013159942),(437,63779392602162),(438,12027736546106405347334),(439,12027736550504451858438),(442,17780452833152137192924103201905655826),(446,247611886540337897858333409311),(447,36271464324609369694601240),(449,224307083665484),(452,4026875930),(453,2877845207782699122694),(455,279804675123404139547209375778),(457,4237642504136567911247601883808104931402391586),(460,37783396483989684187627554),(461,32988167659549),(462,1747451637243011144),(464,9298240006262598221958),(473,12175328513094859710474),(476,1139539912234213546),(486,70730241089747271422132338),(489,1630361895557537869),(490,1630361895557636173),(491,129206509478033),(503,30790016974870),(504,1139543212648169648),(518,1017931727380070514),(527,1139543212648112304),(534,1085494517279613073),(537,1396179110161997862),(542,12470404365078758055954),(548,120410819158130),(550,120410953375858),(552,118211661160562),(559,2028471242300489109506482273075206),(564,1499200),(565,70730646814520904912887872),(575,420),(582,8523382168583599734931),(584,1058472916629209118),(587,105563720646689),(600,428),(602,3355787290),(603,17594266632214),(622,68727597850653),(626,1139543211574403187),(633,1080977170870444062),(636,68727262109756),(638,1585329197416046624),(639,70730646814484620961644594),(642,12765628834200420605963),(644,10551929453568162258970),(649,1504253408134668358),(652,194621209395299),(653,15705333875),(654,129208120270962),(655,15705358563),(656,15436898419),(657,8154406740417433452658),(668,986406529787306098),(673,35738154893343),(679,9335151511563211866289),(685,1657386792527913033),(687,916146359274931756155043266610),(688,35737886392352),(691,916185044347752594079337824283),(697,1135033558256984169),(704,58830449360938),(718,127007486197895),(719,1657393389933232205),(723,13429788193594314162220),(736,193),(741,1657386792527921232),(744,62129386946608),(751,623994324019996184869802205299),(760,134705409843314),(762,927841588460568607),(766,1058466873409724530),(772,413),(774,792375319291987964199147216928),(775,931043344219167655751412285492),(777,139104664330354),(782,1103500118286581875),(787,1693419988130267192),(791,1711436585663037500),(792,1711436585662906428),(793,68726725247041),(803,63779392733266),(804,563016481593196636),(808,13577348635934797389872),(809,66526628151328),(810,11806461178465904492561),(811,1855545174051389472),(813,4612231004564197179423),(815,1035945575932575878),(818,14315123789751604543522),(821,15089887040847405711394),(822,3449143),(823,59485062437019639940397353020015870024),(824,3514655),(825,3547451),(826,8523413693780991590574),(829,1085485721589465289),(830,113259362320415),(831,3186967),(832,353),(833,1753174),(834,1058472919582457970),(837,68723839205408),(840,563016481593065532),(841,14499591230488700059682),(842,277331515939561726010775109666),(845,3187043),(847,3186983),(850,3350823),(851,32040223802813787805122570),(855,2312442299146564760276648040136722),(856,76473450488742895968469198),(857,3187015),(858,3394610777814605316125),(860,4612231017211802509372),(862,3547447),(864,3416379),(865,66499000662499793513627690),(868,711649014735487006),(872,1441220604597764128),(874,3547457),(875,3219787),(876,886437612163876186140134916160),(877,50032946708506),(879,282280555275775397087943393303),(884,3318109),(892,3514703),(894,3187027),(901,3514711),(904,12987588805061992218656),(907,4362469405),(908,579425458704447166655320440862),(910,1080944184179867760),(914,562999987039109151),(915,3514721),(916,80273610948728),(917,63225945579546),(928,1017928976721657970),(929,3416427),(935,1558296054712582175),(939,11745034294),(941,3416435),(951,118207567519858),(955,14020088508102268911676),(956,1053962173465280650),(957,1711436585663029293),(958,1085496717980852429),(963,132506923425997),(964,1085497268005109960),(966,1441187618644819997),(969,72542633438249964670287902),(976,819740898450939932),(992,138553095815261),(1004,11806479223652350337056),(1021,29922832695026112912244742),(1033,1441220604597829664),(1043,8080601732130087682126),(1044,37783174906858880702349334),(1047,981864992377716826),(1056,7084369466306188484638),(1058,1053963273782313099),(1061,11806780981873505435703),(1065,11806208971389213605905),(1066,1135031365140103282),(1067,1135007172125237302),(1068,128107534688406),(1071,118211392749703),(1074,990912325082046578),(1078,26296202859679909463449626),(1090,12765628834200420999199),(1097,864791194616930334),(1108,1080969475899916345),(1111,35738154827808),(1128,157232243384342),(1135,11806479223652350353440),(1152,1139531664151781490),(1159,34759975013195857113989146),(1162,117651435413527),(1163,1080977173152145472),(1166,129207314800841),(1169,1504264403250921542),(1170,196819561537571),(1179,10552519481750102482966),(1182,1017933926738837618),(1183,846853145309220564801958363154),(1187,3383611),(1188,8117553744529989230634),(1191,1058466873409683663),(1192,7302553858654636807934968194465862),(1195,118211393175687),(1196,8634112159971199967296),(1197,10551929453568162258973),(1206,172630640795674),(1208,4464621016580431937568),(1209,124523824041323385426673696),(1210,11437526296992653131814),(1212,1414166020477935645),(1213,1711436585998581813),(1215,1139543210634739888),(1216,1558314196654440474),(1218,4611978783192848351263),(1220,1044962122311065775),(1221,1139543212648317130),(1222,105565331324985),(1223,12885426230),(1225,416),(1231,120405583929458),(1232,76473450479735696445317318),(1235,1134987379708313724),(1236,864771402066083904),(1237,1139543211641249949),(1241,139104060407869),(1243,3383607),(1250,14362787894),(1256,1139543212715114672),(1258,1139543210634641553),(1259,517973337956999210),(1260,1085494517078286505),(1264,927847086824210493),(1265,13208413754460270542886),(1267,927847088569040953),(1269,8633787858466026315806),(1270,981884777949028379),(1274,199018785882147),(1280,37783211921949166198521888),(1281,13429788193594314203180),(1282,118211795402866),(1286,3383667),(1289,1085497266461343889),(1290,1040455773166624934),(1296,9335020892325443477618),(1297,1080950782457413659),(1299,1134993975368638494),(1300,1053947873034969143),(1302,13651153631026661179442),(1304,12322934004626561294410),(1305,68723839221802),(1307,1058466323385409671),(1309,277331515939561726011110653986),(1312,129207784136843),(1313,8634112154473641828406),(1314,129207314800838),(1315,8892393606303452627088),(1316,7932964726946336424000),(1317,1139543212648317098),(1318,174),(1320,1139544862318485724),(1323,1657386792527921231),(1325,13651135613328945856594),(1329,139102986403957),(1330,1085466478122352670),(1331,810742502202261534),(1332,139104060407989),(1333,1414193508939915290),(1336,864790096045736000),(1340,10604445726),(1344,104576326593708772664172570),(1346,86871888846983),(1347,1711436585663037505),(1348,118211393167510),(1349,986406529451376754),(1351,3449191),(1357,12765628834200420999194),(1360,108203325485551235583762470),(1361,120410952876146),(1362,1139539913039519898),(1363,9335151511563212128460),(1364,1139540462862499955),(1366,432),(1367,1139532216457429020),(1374,8634067138824709456076),(1381,1441187618644811805),(1383,981902930159935603),(1384,1139539913509396685),(1385,1139539913509298381),(1386,3408064),(1390,579422437386274564424498511987),(1392,120960977158219),(1394,1080983764852793371),(1395,63225609928730),(1399,120960977551507),(1406,4026941466),(1407,6715326447309556023326),(1417,183),(1418,13208413748962376736809),(1419,9335137998015013699699),(1421,13208413754460270772294),(1424,8892389069714046894194),(1425,124255217016946),(1426,3514715),(1427,11437373169657520209951),(1428,990912328974811250),(1429,916142128071627735384957280306),(1432,1135026963468754974),(1437,8117553798962124275826),(1438,76171182131347190535807123),(1462,98967590600824),(1470,118210789040281),(1477,1085494518957662409),(1478,1666456664415027250),(1479,132506990485680),(1481,1058466873409249419),(1483,916177787583101432530488442964),(1499,111229698818183583326920775),(1503,8892141388778314014750),(1512,129207314809039),(1518,277328793864097631546246447120),(1519,13893156939),(1524,1103511116020621519),(1530,10603913246),(1534,1396179110161997846),(1537,119857236664347),(1542,159),(1546,16107880560),(1549,129207314800721),(1557,36573695779509728453386246),(1558,119857371906075),(1564,1085496717511073962),(1570,96768768655403),(1575,35738154893344),(1576,1085494517749383337),(1584,6715425585332478287929),(1586,594245071879327059109264850984),(1596,76471642491624498616574016),(1598,16912679036),(1600,9335137998015013822638),(1601,1135026961186545691),(1606,14094090361),(1610,86871888109601),(1612,1139531116342124698),(1615,32040223946947669793529928),(1617,1499256),(1618,203417369329699),(1622,1085496718249025709),(1624,20106845313730116569565395107298164752),(1641,12886147136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2335082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7545ee820d000d 0x37c3ec86d11026 0x207443f82fb0c02 0x15d4254853710e2) (w 0x2e4c04a81ea800f 0x3e462282ee812b 0x1fd41368177012a 0x25e40da80b50d06)) (q (w 0x251c4ba8bfd164e 0x99c1a086cb136e 0x73c02f40df858a 0x171417b82f517ba) (w 0x23e442382c500da 0x80c0b6817080bf 0x2ff4175801b039e 0x1b2c4db894712ea))) (q (q (w 0x41c081805f03fe 0xb1413385750a6e 0xb202fc8f9108e 0x1adc36082ef00ce) (w 0x30c5ee81cf0866 0xadc17b82f5017e 0x23e406f805f0376 0x1b42e28575108e)) (q (w 0xb141338a4d048e 0x14a40bd834c80bf 0x40c0c780c30942 0x20a40808a01020e) (w 0xbec3008141130a 0x1c13382c500be 0x5240368085029a 0x1e00185c50016)))) (q (q (q (w 0x28b425084d908bd 0x283450081070186 0x99c17d81411052 0x279c0e488c10d96) (w 0x22cc41280f710d6 0x524042814d000e 0x313a003c0030016 0x1d6c01f827b05ea)) (q (w 0x2b5411782330ce6 0x2444133837d155a 0x2e47a884310fa 0xd0c39981b30121) (w 0x2e4c21a871d0026 0x3e45118c9909d2 0x20441d8575028e 0x2e4c150871c807f))) (q (q (w 0x1e43e5868309d2 0xfc0dd81ab10da 0x20419e88791152 0x15d4314800b0006) (w 0x2074349403f8a6e 0xdbc35386e71292 0x8fc289806700d2 0x18846278acb05ea)) (q (w 0xd3c52b85290c4a 0x1d4437c822f0466 0x12744b884cb0d96 0x182425884950942) (w 0x2c01f8411021a 0x15d425485371626 0x2e31480070006 0x9b427488270129))))) (q (q (q (q (w 0x6d405a87e1011a 0x251c2198bfd12f2 0x2e5a01fc267136e 0x49435b875b14c6) (w 0x1a6c34f86fd0366 0xbd44f0866509d2 0x7fc117823305e6 0x127401f86cb0682)) (q (w 0x279c13384950d06 0x22fc526832910d6 0x2c45d88b3104a 0xc2ba84a90a6e) (w 0x33448c400b800e 0x3c201fc8f510fa 0x22a448980bb05f6 0xfc41d88ed10f2))) (q (q (w 0xe4c43f405f8aea 0xb143118871103a 0x23e417a811680db 0x204c6278267108e) (w 0x8bc119806d01a6 0x1b2c3a887750d7a 0x2ab40b184a1093a 0x2c4c01f805f0c12)) (q (w 0x1c00185750a6e 0x33443540078016 0x22cc4608a4d0652 0x1e2ba800b000e) (w 0xbdc17a8233022d 0xd0c01083828017 0x182425b80690e46 0x23d4421891900bf)))) (q (q (q (w 0x1a0c5898109092a 0x1c00180570626 0x19c034826480af 0x1a61be822f0466) (w 0x20643e80799222 0x1a0c24a88f51086 0xc02b8b130136 0x61a02bc0070a3a)) (q (w 0x26c0c340858626 0x147402b88bf1626 0xaca003c003000e 0x24740bb405781f2) (w 0x1a0c063832d0fe6 0x99c2ce8073061a 0x2c4c06e83c310fa 0x65a039c003000e))) (q (q (w 0x1a1416b81c7013e 0xf0c00f80730a3a 0x2e3a003c003000e 0x16a4098858d044a) (w 0x120c21a836a80e7 0x20c3ee817706ee 0x208403988970c02 0x1ce43382671112)) (q (w 0x26a2048c5a91551 0x7b45c98c390346 0x180404186c30fba 0x12fc2218091112e) (w 0x2084001807315de 0x219c13388951112 0x29342348cd3030e 0x26a2039c007112a)))))) (q (q (q (q (q (w 0x5942438083889e 0xf2466981871492 0x22540018073077a 0x22540018085000e) (w 0x2340414073800e 0x1f745c98a49090e 0x1eec2348867009a 0x129426586710d06)) (q (w 0xc32984b104a6 0x245c44a88210aea 0x11a2026c00700e6 0x94c3414073800e) (w 0x13428e80730136 0x2252026c0070006 0x134003807381ba 0x13608180aa800f))) (q (q (w 0x1c0ac8169000d 0x27144ad87f2800f 0x1a0c2588671092a 0x1dc348887e8107) (w 0x19cc3d080fd14d6 0x87c042caad189e 0x1343ed408d8262 0x12dc65287f30fc2)) (q (w 0x120c05a843511a2 0xb7c25886710916 0xddc046404d88fe 0x14dc5898083009a) (w 0x2932041c4cb0006 0x23628d856b1312 0x21f448c80c700bd 0x125402fc8f51086)))) (q (q (q (w 0x1a0c30486cb01ee 0x1c28d8b8b011a 0xddc5be8710811b 0x125408a8910812b) (w 0x182439180950d06 0x3dc27e82fe812b 0x25430486cb0e46 0x20c2748177011a)) (q (w 0x20e0b484cb0006 0x21f43f9826712f1 0x13940ba8abc811b 0x2140ff8856812b) (w 0x23430486cb043e 0x252042caad0ce6 0x61c04ac51b1716 0xc0468085013f))) (q (q (w 0x2c4c55686730106 0x7bc11c40ab800e 0x204c51981d5057a 0x21f448c826706fa) (w 0x3dc2e288f51086 0x1c30486cb0066 0x23e409f40bb9626 0x32c2069c87f108e)) (q (w 0x1f643bd8871103a 0x34c30088df1026 0x18243ba86cb00ca 0x2ec0b1847f0cda) (w 0xc04a80f70066 0x182436585c50106 0xaa019c0071626 0x8ac62884310306))))) (q (q (q (q (w 0x22bc15d828718c2 0x79431f82f3189e 0x2b741ab847108de 0xae27289ab157a) (w 0x1a0c01584950175 0x51c58980ab0066 0xae04180070006 0x23d44218081117d)) (q (w 0xbd40e781168067 0x4d40ff843305ee 0x23b443c88a9067a 0x19b430486cb1076) (w 0x14a4111408188fe 0x16e40068a5704fa 0x4ac55481bf0b22 0x10d42218229194a))) (q (q (w 0x47c26284bf0096 0xddc49185130746 0x14dc0a3804d06c6 0xb7c25886f90ea2) (w 0x1c8c27e846308fe 0x144a006c22b0c12 0x295a025c3df176e 0x8fa026c5290a56)) (q (w 0x12a4314800d0252 0x13439184fd08c6 0x8fa006c6090ea2 0x21403681291026) (w 0x2934025804d001a 0x118c24a89730d06 0x12a425084fd0822 0x1c8c365851b0006)))) (q (q (q (w 0x1be430487750ea2 0x14dc00380810962 0xd04133800a801b 0x20944f3886b0a86) (w 0x1824365800d1166 0x14dc040847f0cda 0x2e00581fe801b 0xac589800d0065)) (q (w 0x225a006c1690106 0x5dc09887dd09ba 0xae24a86831716 0x84250849d062d) (w 0x10cc0e981248067 0xcc35282bf0c4e 0x1b613386010ef6 0x146c001802b013d))) (q (q (w 0x11a4433806d112e 0x1dac3ba847f0cda 0x223c44186090e46 0x1c4108889112a) (w 0x2c41ac402b8a6e 0x12c040c23f062a 0xac44884fd093a 0x1284234886700da)) (q (w 0x146c00184a90a6e 0x223c44a88891042 0x1dac3a887231106 0x1be433886090eea) (w 0x3423f866d0962 0x3444a8155000e 0x2d42468728801b 0x6d433a82b1038e))))))) (q (q (q (q (q (q (w 0xae43e801f142a 0x99417b81ef05d5 0x2c9c08380170582 0xac34180af0a12) (w 0x99c338866d0ce6 0x21f4258847f155a 0x23d4421890b1626 0x374003851b0006)) (q (w 0x3200bc169001a 0x2b2a006c01700e6 0x1b2c07e82f90222 0x2cec2ed40178c12) (w 0xae22684e90d62 0x2a41e680490209 0x44442580f91516 0xac48c82fb1026))) (q (q (w 0x182439186cb0cfa 0x23d4421837d0456 0x12e00b87f3117e 0x293421689d50349) (w 0x142402f80f90cfa 0x19c4115804b0d06 0x3400184b106fa 0x51c09c884311ea)) (q (w 0x1c45f8ca310fa 0x210c47a88bf00f2 0x328c43e81470272 0x1ca41c089d88097) (w 0x2404197886516da 0x7c43e811309d2 0x18c41ed833880bf 0x1dd417d810d0c66)))) (q (q (q (w 0x1dec335406d8c12 0x1b426c80550672 0xb0415e8493091e 0x31c30480870eea) (w 0x1fcc02f891900ab 0x51c1868683002e 0x1c485884311ea 0x21f202fc00310fa)) (q (w 0xdb449f406d802e 0xd0c37587030926 0x31c28480130206 0x1c2c43286830e52) (w 0x12c4274830d0ce2 0x244403687f300ea 0x12c1fa801f00be 0x210c09c8ca310fa))) (q (q (w 0x1c2548537028e 0x24f2025c003001a 0x219442281990336 0x2af202fc44d09d2) (w 0x1bc043406d8262 0x2c4c0c38099058a 0x12e001800d0096 0x12a037caa30d05)) (q (w 0x1e6234804b82d2 0x91c21689d500d9 0x16425b406d865e 0x30c05f817a80b3) (w 0xf54040408380b2 0x1b444884fd093a 0x24c0418033112e 0x113403285150f36))))) (q (q (q (q (w 0x222441084a90136 0x12c43388867111e 0x12840a38ad50e86 0x61c30487231106) (w 0x2254001800d02aa 0xe0258079000e 0xe001804b00e5 0x3645482c500e9)) (q (w 0x21bc43589ed0231 0x2b5459287431626 0xc29082810962 0x2c5a025c5c50c52) (w 0xc036c5210652 0x1d617c839a80e7 0xbcc64c80f90711 0x244528864108de))) (q (q (w 0x1cc03a87db09d2 0x14842d48a4b03da 0x32c2039c04b0006 0xbf403a820300ca) (w 0x1f6c38b80fd1596 0x2ab433986090d96 0x207443e887110d6 0xb3c173837480cb)) (q (w 0xbcc2c8854313ae 0x98c2ff863f0c76 0x10d42f785e904d6 0x290c03284e9157a) (w 0x21c443e881d10ee 0x11fc16f8b1310ea 0xc02584e500e6 0xa7418f404b8b8a)))) (q (q (q (w 0x291c12c84bb150a 0x16a41f8805305ba 0x904123812080cb 0xa8c0a380650456) (w 0x69c02580d515a2 0x16a42c48281162e 0x2522032c0030a42 0x1942748a510bfe)) (q (w 0x1484525828103da 0x46a032c04b0006 0x2382039c4b1164a 0x1cc41688d5028a) (w 0x19b430486cb0546 0x22c2039c26708fe 0xa8c039807581ca 0x472039cad50e86))) (q (q (w 0x6dc0dc8093017e 0x145c04382f505ee 0x1f9c3d081ff12ea 0x2343f587ed0faa) (w 0x19b430486cb0546 0x99c556867308fe 0x145c4814079802e 0xbcc62781ff1452)) (q (w 0x17bc2f685ff0c7e 0x18243658abd086a 0x1f82042c47f05be 0x5c04284e900f2) (w 0x1d0c03984e504ce 0xc025806515aa 0x11a025c5c50c52 0xbe435a4065844a)))))) (q (q (q (q (q (w 0xffc4d0407989a6 0x2b3c3c4812b0316 0x1df42d4898b0786 0x1e43ed81870a42) (w 0x292c0f6887d10de 0x14844c583c30746 0x1e43f9406d80da 0x251c365832311c2)) (q (w 0x1e22042cc0305e2 0x244244835707fe 0xc2c05a84cb086a 0x19c4592814f0e9e) (w 0x243c17886830d8a 0xe8c52581ed0216 0x99c290898b0b52 0x24403288e08123))) (q (q (w 0xf0c0368267010a 0x292c4c581ed0746 0x12c0018521162e 0x1b633d819480cb) (w 0x16042bd821706cd 0xdfa042c041002a 0x1fc05b839508f6 0x7741b1845b0a7a)) (q (w 0xe8c1d78403080e 0x2c945478743010a 0x2b5436d80150ce2 0x104258851708fe) (w 0x2384481890b0216 0xc0a388f51086 0x12ac52d407f8b8a 0x10241b186530a7a)))) (q (q (q (w 0x2141d18403080e 0x1b6c54782df0e86 0x21dc521847f15aa 0x2c4c43a886f13da) (w 0x1714314800300fe 0x2932042c0650096 0x42c048cae7188a 0x145c3108142812b)) (q (w 0x8c04a88d90abe 0x31c4ba8683036a 0x2a3c16f822b016a 0x11fc09a80870cda) (w 0xc03f82c504ce 0x214032804b0c52 0x3f455784c480ff 0x1c44a8408581f2))) (q (q (w 0x101c39d86f106c6 0x30401e832b02ba 0x1a0c04284b7018a 0xfd42e283a300da) (w 0x2a3c42188f50952 0x26cc627407188fe 0x21f4046815109d2 0x15ec65181ef0b22)) (q (w 0x19cc3a180710b02 0x2ab456a8a8f05be 0x240c485851708fe 0x18a400188f51086) (w 0x21da038c4e50b8a 0x95c202409f9626 0x2ae07c835f03ba 0x25e409d826b0195))))) (q (q (q (q (w 0x18ec534861c815f 0x164405787db09d2 0x290c2c0857b03e2 0x12dc05a80151626) (w 0x1824365847b0156 0x61c4fa8aad0ce6 0x1b40c3409f813e 0x27e272809f0746)) (q (w 0x15ec2bf81f10ff5 0x1a0c2c8806d0746 0x73c4e88023017e 0xbdc0438b270036) (w 0x25d411582f305ea 0x99c09a81ff058a 0x1b2c3368743013e 0xc304847f15aa))) (q (q (w 0x19403f807109ca 0x10d42b3404b8096 0x1b6589887c80cb 0x128424e84110301) (w 0x21c443c807189fa 0x2934194887510d6 0x1c8c025862900da 0x1fe00186090ea2)) (q (w 0x27e4708167117d 0x2b94134804d0cc9 0x2b9a055c147043a 0x6c0e780ab188a) (w 0xbd417b81b5031a 0x7fc4ba822b010e 0x293404f8135058a 0x12c03f82a304ce)))) (q (q (q (w 0x19b430487510d96 0x304047407f88fe 0xec17b802c811f 0x21f4573872b017e) (w 0x24dc08580151626 0x19c40a3884311c2 0x7ec337402d8962 0xc2c25a84cd0bce)) (q (w 0x2c9401e803b0e9e 0xf623f8a8f0962 0x85c33b86d70765 0x23c01e838b00d6) (w 0x10436d813d002a 0x21bc4f688790ab2 0x182443a8871103a 0x2354332403d8006))) (q (q (w 0x244047c10b04d2 0x6d40c6801b039e 0x8ac04382f505ee 0x4d416281ff12ea) (w 0xb4589803d04ce 0x11fc33686090d96 0x15d4025807f07ea 0xca4034887c805b)) (q (w 0x210c47a88bf149a 0x2b9c3ab403d9222 0xf0c2c7808503da 0xf6290803d05ae) (w 0x1d4424e84a10301 0x2ae60d85ca8123 0x2c4c43c833d0289 0x1b2c45d883b11da)))))))) (q (q (q (q (q (q (q (w 0x2be23f866d0c12 0x239441a806910e9 0x1340384069916e 0x92c1c7818080e3) (w 0x7fc17a849d0942 0x1c4459886b026a 0xca40348559124a 0x15d431480af149a)) (q (w 0x1b2c025802d007a 0x2a3c30487510e46 0x3052057c00308fe 0x7c052871d12ae) (w 0xca416b40b18786 0x15c57340b78a42 0x1564055405790ea 0x7b405880b700ae))) (q (q (w 0xf0c2c4858f0b22 0x14843048751015e 0xc025802d007a 0x18a40398878805b) (w 0x16201ec02d0096 0xc5418b809704ee 0x24c29e83d506d2 0x145c0c6822f0466)) (q (w 0x2a844b8849d0ab2 0x13420884fd00d2 0x27c250807f007a 0x1d443918b1300ea) (w 0x1d0c23f8a8f0c12 0xc025802d15aa 0xe2c4298264807b 0x2fc57381ef03e2)))) (q (q (q (w 0x24dc43e810b0186 0x23d442188e11216 0x19c430486cb028e 0x2f443c40578962) (w 0x85c1c540599152 0x1de420380350746 0x2c6c00c836307ea 0x21d440e886f1486)) (q (w 0x4f423f8a8f10ee 0xfd4589805700b2 0xc0168609007a 0x7c41c540198096) (w 0x2fc011808f15ce 0x8cc17a818d0186 0x7fc4ba82ad045e 0x641338135058a))) (q (q (w 0x2c4c02b8059027a 0x1824365803d07ea 0x12c016847f0cda 0x137c041871e8033) (w 0x118c00b809307aa 0x22fc43e851709fa 0x210c481890b1222 0x29a01ec6090e46)) (q (w 0x313c58a809305ee 0x22a443c8517010e 0x2a3c45d88ff120e 0x293456a874308fe) (w 0x7404b40578006 0x24c1ea822f0466 0x104427e85d11636 0x21c45218aa10942))))) (q (q (q (q (w 0x1824391887710d6 0x2a3c2ac89250e86 0x145c0a1405988fe 0x8e34180b50046) (w 0x99c1628495055a 0x15c034855900b2 0x19b43148b13007a 0x1d0c23f82df151e)) (q (w 0xc025802d15aa 0x2a9a01ec0190952 0x17fc21a84bf076e 0x99c27485eb0bde) (w 0x242c43e808d0a2e 0x19cc23f82df1206 0xb140054057955a 0x20d443a8267026a))) (q (q (w 0x182436588ff11ca 0x1a0a005c47f0cda 0x21c59380b510be 0x22a419e88790e3a) (w 0x7c23f866d014a 0x12841ea815280b3 0x9e424a865308b6 0x7420283f50812)) (q (w 0x290c5508b1b06c6 0x1d0c43b88710f32 0x2c304813d15aa 0x1a6001847f151e) (w 0xb1424a8023010d 0x1642ac806904ce 0xf458980570016 0xb423f82df151e)))) (q (q (q (w 0x2e00c80030096 0x8e200cca3b0c5d 0x25d417a82f7039e 0x23e4423826703fe) (w 0xb3c51d402390fe 0x204c3ec862f103a 0x180446f802105f6 0x3dc01f81630046)) (q (w 0x1c8c36585c51626 0x11fc33686090eea 0xa0a011c5750016 0xb648c88e10f82) (w 0xb416b80cd0ead 0x15d447a891905f6 0x12742508352805b 0x18243ba84d101ce))) (q (q (w 0xec306815e807b 0x7fc17782f505ee 0x104589816310fe 0x238c64188f9108e) (w 0x11fc33686090d96 0x1a5201fcaad0ce6 0xb3c26c820d105a 0x1f6432d862f09f2)) (q (w 0x180417d868b1026 0x18243ba86cb007e 0x30c13486648097 0xbbc32a822d05ea) (w 0x21fc06981ff0142 0x2a1a02bc8f9108e 0x16440f680570c02 0x2dc2c4858f02c6)))))) (q (q (q (q (q (w 0x1484016804b0786 0x18243ba86cb0aea 0x2ab4339847f0cda 0x8c2e2800b0006) (w 0x7c51b83a08047 0x230401f8b3d0bbe 0x1824391875100e2 0x148448289191226)) (q (w 0x334036402d8aea 0x12841c9403f91ea 0x22a41628871103a 0x313c3a8877509ae) (w 0x180417d86090cb6 0xc016803f1626 0x8e01185750016 0x19ac04a87030879))) (q (q (w 0xbdc0da80bf08c2 0x2c9c2f785eb05ea 0x10cc58a822b07de 0x58c13382c503fe) (w 0x2a3c16f8b1310fe 0x145c23f86d50d7a 0x23e4423890d155a 0x2c01189051232)) (q (w 0x166c2be402d8006 0x18c5ee403f83de 0x1dc15e81070cca 0xfc526832910fa) (w 0x19c4339874303aa 0x2ab456a868b189e 0x240c48584b10a2e 0xbec2e288f51086)))) (q (q (q (w 0xc0058023005a 0xb341678018807f 0x196c627877509b2 0x20e417d86090d16) (w 0x20740fd80288033 0x1dec521887510e2 0x135c16282cd059e 0x643ba8a8f09b2)) (q (w 0x182423f865b189e 0xfc589860105f6 0xc01185c5005a 0x38c05a81268033) (w 0x99c16283ef0bde 0x2c6c1b18b1310fe 0x243448985170ae6 0x18243b589051232))) (q (q (w 0xa623f82df151e 0xa242c9855b0699 0x240c48589110eee 0x1dd43a888f51086) (w 0x20e41cc402d8c12 0x145c0fd403f920e 0xfc35c88ff18ca 0x18bc26c84d7041a)) (q (w 0xb430087d90cb6 0xbec345881303aa 0x1b2c3ba8a8f0052 0xc00c860908fe) (w 0x172a005c0230016 0xb7200cc3d30b2a 0x31e2011ca4b044a 0x3f402987dd0482))))) (q (q (q (q (w 0xbcc1c480f90486 0x292c65681ed0046 0xc0058521162e 0x3e457082428047) (w 0xca42354029815a 0x1314121402d8c46 0xca40e6403f81f2 0x2932025c4cb007e)) (q (w 0xa44b6402d805a 0x8c0164029840e 0xc0058897112a 0x15e1208a70805b) (w 0x2d402cc4351919 0xb9417084b70bde 0x11fc16f888d13ae 0x1d32031c88f12b2))) (q (q (w 0xe44501849d0622 0x79c034c10d07a6 0xbcc0318591041e 0x1d0c44b85c51112) (w 0x18e447895915aa 0xca4433827717f9 0xf4c1c8849d062a 0x19b44448821021a)) (q (w 0x15ec0218a4d08fe 0x22344eb8ad50e86 0x15ec52683a30096 0x223c4ac8ad50e86) (w 0x3f427487dc8087 0xa64b680290486 0x3f426f845b1551 0x12e26588970216)))) (q (q (q (w 0x2bf400a826b06cd 0x1ba402584b70712 0x1a41ea85a70e9a 0x18c02185910052) (w 0x19cc2e288951112 0xb456a8743155a 0x8c447800312b2 0x30aa011c00b112e)) (q (w 0x94c32985cb07be 0xd8c00e84050812 0x156444486d90a7e 0x1d4444688951122) (w 0x220c23f8a8f0c12 0x3e415982428053 0x1d3c26682c2805b 0x8dc1d188870d5a))) (q (q (w 0x278c0e7840317a2 0x105c20e840506c6 0x19442e582090812 0x10e2ac88890ab6) (w 0x221c1218a810969 0x162c1d183c303da 0x12e2588b250b12 0x1644021802d01d5)) (q (w 0x1c444180290096 0x223444a88910a42 0x2c9430487510e46 0x8c23f8a8f0962) (w 0xb600585750006 0x13a464c8065007d 0x3e412180fd0fba 0x2b543a1847f05be))))))) (q (q (q (q (q (q (w 0x1284127898e807f 0x10e44488211106 0x7c419584a10739 0x208405682170e9e) (w 0x2f7c2588b251112 0x1d0c44780190086 0xd8c304875115aa 0x15644ac853f003a)) (q (w 0x7623f8a8f111a 0xca424e808110cd 0x220c27e84a1149a 0x153a021c8891042) (w 0x293427f82290bfe 0x18e17981ed05c2 0x3aa032cbdf0159 0x74021806500c6))) (q (q (w 0x2b543a180190e46 0x1b641b186090ea2 0x22442ac853f036a 0x12dc23f8a8f111a) (w 0x225c4ac888f007e 0x8c01684b10ce2 0x66001800b112a 0xb8c26184cb0d21)) (q (w 0x180432385eb086a 0x7607c847f05be 0x18bc26582e31655 0x8e07c86010c92) (w 0xb60198083131d 0x8c2c8804b1106 0x20842908107003a 0x1c8c00c88951112)))) (q (q (q (w 0x11fc16f86090eea 0x191a00ec0030016 0x8e05a860100b2 0x219c2a0836316f9) (w 0x1eec0cf82bf03a2 0x1294341834b069a 0xd1c31384950942 0x25ec26c84d70606)) (q (w 0x222441086490c5e 0x18243ba876b0c02 0x5ea01fc47f151e 0x12d4019806704d6) (w 0x162c02581ed1106 0x54011803f0b22 0xf4443801d096e 0x223444488210a42))) (q (q (w 0x1c8c44a80190c02 0x15d4001800b0c12 0xafc4c7401d8b8a 0x127425085a1062e) (w 0x2224410803f0b3e 0x1dac0ad85590ea2 0xc44688910c12 0x2c44a80190c02)) (q (w 0x2c4c235401d803a 0x225400c8601003a 0x27b2005c0030016 0x6dc4ba40199626) (w 0xbd417180c3011e 0xb140ff80870412 0x1b2c085882d026a 0x6423f866d0c12))))) (q (q (q (q (w 0xc08588e111b2 0xd8c15c88be8033 0x21f4063804f0402 0x210c2548a4d0652) (w 0x8d432b401d9206 0x4c1a183830716 0x28c445f801f0e52 0x210c47a8103020e)) (q (w 0x12c437c86090746 0x1124341801d1222 0x32640548865086a 0x246404287f309d2) (w 0x4e07e80f91206 0x26404d83230a3d 0x18243658b13030e 0x2c8200ec00b0006))) (q (q (w 0x267c28f816101f6 0x2a4271885518fa 0x1fd407c823d089a 0x6400980fd003a) (w 0x1f8200ec0030016 0x132c3f784fd0a72 0x11340548c99038a 0x3f40c386090e46)) (q (w 0x2c00c80f90026 0xc2011c01d0006 0x269c0c185230092 0x2a8c54580cf1626) (w 0x267c3d7844d0152 0x244c09e823d18fa 0x182400e80230fea 0xc00c80fd0026)))) (q (q (q (w 0x692009c0f90016 0x320200ccaa5083e 0x16a452886410be2 0x8e063806e803b) (w 0xc633587670c1d 0x77415c83710499 0xfe28f80ff0067 0x19f408c85a901dd)) (q (w 0x12c459288bf10c6 0x238410587cf1442 0x1fcc2e280c70d06 0x2c4c25b887d002e) (w 0x1fcc51080331232 0x238410587cf002e 0x21f425b80c70d06 0x992019c9191626))) (q (q (w 0xdf40338233045e 0x12d415381228087 0xee41eb81ed0f5a 0x2d424583710256) (w 0x18413b82e88093 0x12e25b8aad0246 0x7f43948b23060d 0xe2c1828009006a)) (q (w 0x22fc510884310be 0x147c02587ad0306 0x244402188bf0092 0x1f3c3418a210066) (w 0x31c05f80c30fe6 0x5c1058743016a 0x2c4c43e8ad5096e 0x23d4421891911c2)))))) (q (q (q (q (q (w 0xce009800b0006 0xcbc2fa861301dd 0x51c2d4832314a2 0x4ac42c82aa8087) (w 0x8ac179897f0916 0x1824365813503fe 0x21dc54d886a8093 0x10d4024804b90de)) (q (w 0x10c28f80ff0e82 0x182436580010ede 0x12dc25880b5164a 0x1a0c28489c48003) (w 0x12c433880010087 0x6001800b1626 0x1e1c1b88a050255 0x2ca01fc03f0916))) (q (q (w 0xfc0c3405980c2 0xc25b80b50002 0x5ac46e40018016 0x2362030c83b11da) (w 0x13441a887500a2 0x1d44391806100e2 0x12840bc404d8c12 0x1b6c6278561093a)) (q (w 0x22c44f388b3104a 0xe2026c04d1176 0x2c9403088850822 0x141413240398962) (w 0x22c445988250466 0x7fc10480391176 0x1d0421a804b026a 0x2c9430486cb0ede)))) (q (q (q (w 0x12dc2588015016a 0x13402185750a3e 0xc58984b10ce2 0x4c01980010016) (w 0xd402c838a8073 0x21e40ab871d017e 0x541fa883b11da 0xf5c50283048087)) (q (w 0x70a025c0b50f4e 0x12c58d851515a6 0xd8c1b88043027a 0x1824365848b10be) (w 0x12dc05a847f151e 0x2d442f80428097 0xf8c0c180f28087 0x1f1c17983e507ce))) (q (q (w 0x7fc13c80090fd6 0x21d43d380170172 0x2630486cb028e 0x1ac01a8505105d) (w 0x114439886770a32 0x121c1888327086a 0x2c6c293849d0942 0x4ac1b183d10012)) (q (w 0xfd442f8a890916 0x11fc54784b1164a 0x182409e80b5002a 0x12c28f80ff0086) (w 0xe401980010016 0x2c4c30486cb096e 0xcc0c380130006 0x23e402888c08003))))) (q (q (q (q (w 0x4aa004c8e3108e 0x1ec03e805b005e 0x28140c1800904f2 0x1fd402c87d10f5e) (w 0x2fc05c822b0d06 0x21fc0b180d9002e 0x1b2c33880b51626 0x182425884b7002a)) (q (w 0xcc00088f9108e 0x24f2000c0130016 0x7c22680e10332 0x8c43e400984e6) (w 0x2a8c0c34023816a 0x2c00080238046 0x4c58984b7016a 0x4e05a80228003))) (q (q (w 0x8e27e84cb0bf9 0xbe43e8111189d 0xbec470810b1626 0x237c4f640338002) (w 0x32a01ac6090d96 0xb4440e80890076 0x204c46f8afd0712 0xd425b801505f6)) (q (w 0x11ec58986090d96 0x1aba00ac0330002 0x12dc57e83890182 0x237c16789ed10e2) (w 0x2c4c17d81631026 0x1a0c30486cb0fb2 0x18a40058033002a 0x14ac31740158002)))) (q (q (q (w 0x33c39440338a5a 0x1e8407d8aa301ae 0x26c00b88df0a3e 0x1b2c17d8c4f0132) (w 0x15448540178c12 0x31c02788bf0566 0x12a4421890310fa 0x1a0c30487750066)) (q (w 0xbec627898d002e 0x5400180011626 0x237c4e240358016 0x182436580f9006a) (w 0xbec627898d002e 0x2c00080151626 0x22435740158006 0x2bf41c484b7059a))) (q (q (w 0xcc00a802f0222 0x182462781d50eea 0x458982fb0d16 0x184c52840018016) (w 0x5e1238a12802b 0x219a017ca890255 0x2d4589803f122a 0x225444380450082)) (q (w 0x225c001800b0002 0x128436f40338002 0xf436d817f0c0e 0x222426880410e4a) (w 0x17142ba8243110e 0x2c00088950066 0x4434d839c8067 0xa434184a10a32))))))))) (q (q (q (q (q (q (w 0x22240058071092a 0x90c443888d112a 0x1d4439188910aea 0x400180330c12) (w 0x128424e8c9e8023 0x44268898109fa 0x90c44a88890db6 0x1c8c44388910aea)) (q (w 0xcc2588b250c12 0x141413b40118002 0x103418a8867086a 0x1a0c250849d1626) (w 0x208400586db092a 0x147c12188951112 0x2c944438041111e 0xc00080110962))) (q (q (w 0x744d580568023 0x3a400c8c9909d2 0x7601688968033 0x3f408387dd0032) (w 0x1c8c444882101f2 0xca400940198c12 0x225400c84b7149a 0x220c008800b0002)) (q (w 0x1a0401140138002 0x194a00cc883030e 0x42011c6090122 0x2254448800b0032) (w 0x26a2009c0130002 0xb6c5f4865f01da 0x6615983c3003e 0x2c4c21a81ad10cd)))) (q (q (q (w 0x4bc594894f0d06 0xd8c00c81dd04f2 0xacc5228bd101f2 0x2c00981470786) (w 0x4e00880030002 0x7427480a9030d 0x3e407e81070fba 0x182439188891042)) (q (w 0x76194809a8033 0x743418509021d 0x4444a8019149a 0x12c4338851f0016) (w 0x6600180010026 0x220c0c380090135 0x2c00888950032 0x400980030a3e))) (q (q (w 0xd441ec81808003 0x609b80008013 0x2e16082330681 0x1d4420b80090219) (w 0x9c01740098c12 0x582008c12b06e2 0x2e345204013889e 0xf2425f84c5086a)) (q (w 0xc4200cc0130d92 0x17ac0d9873108ba 0x20542508a27145a 0x8423f82df1012) (w 0x762588727102e 0x70418786b30295 0x202425886f9100e 0x17c009816e803f))))) (q (q (q (q (w 0x132c34180a91652 0x43424a8a79133e 0xa8400c4013902a 0x8c341880d0033) (w 0x2044404881517ea 0x434265847f05be 0x86314857509e6 0x99c5fe80b50285)) (q (w 0x2a3c55686bd13d6 0x2932011c47f05be 0x5c5264027825a 0x160028682802f) (w 0xa2c0cf402997ea 0x7fc0048311045e 0x12841a0800b0c4e 0x1b2c3b58005093a))) (q (q (w 0x20243fb8609092a 0x20442ac85c10ffe 0x203415188930c52 0x15d42e08001102a) (w 0xbdc1ae819e8013 0xbc413e81b9036e 0x251c532843305d6 0x1f4c3658047136e)) (q (w 0x201c24b80790646 0x20243fb819d002e 0x2e13385a90ffe 0x3e4191805d00a5) (w 0xa043048ae70d96 0x162c1d181ed0016 0x203440a85211316 0x170400088930ffe)))) (q (q (q (w 0x2e00485a90546 0x125c0748bbf01b5 0x542d487ff192a 0x18243658323001e) (w 0x1ffc40a80090016 0x313a004c5c10002 0x2e40b82fb02aa 0x2cc4500817d0009)) (q (w 0x3e40b82fb100e 0x1ffc44980090015 0x170400082a3102a 0xbd40184009981a) (w 0x313c3b58233045e 0x2e1628609026a 0x5629685270bd5 0x2fd200bcc0d0ffd))) (q (q (w 0x240038037181a 0xc34016c5c10546 0x84012402f8012 0x29e405a87d30996) (w 0x7417982f90ca6 0x2bfc279879307de 0x205442087ff1006 0x1c29b85750546)) (q (w 0x303413385c10012 0x45a00ec02d005e 0xbdc17a81cf031a 0x1af462785610866) (w 0x11fc16f8015155a 0x289c007401584ce 0x55400e400f902a 0x17040048007102a)))))) (q (q (q (q (q (w 0xc6c533401d981a 0x205406a8027013a 0x132c00c40218ffe 0x1b2c5008a79141a) (w 0x289c00788df05f6 0x20544208021102e 0x3e13387ff0546 0x7b41368c390425)) (q (w 0x251c4ba82eb036a 0x1b2c05a8c2d136e 0xbe43c680a30376 0x125401b800f0fa6) (w 0x1ffc15188151082 0x1c40a815504ce 0x303400e85c10012 0x1c6068490801f))) (q (q (w 0x1e00780090b82 0x204401b85590045 0x2054406889317ea 0x1c15185c10002) (w 0x7fc12e4009981a 0x5a007c6090d96 0x6600485c10006 0x17040018c0d1125)) (q (w 0xe29b80150546 0x342004c0090032 0x24002c0050b82 0x15640054009981a) (w 0x203440a87f71012 0x17040008c0d0ffe 0x2042005c0090c52 0x2c00ac001181a)))) (q (q (q (w 0x400b400b8b82 0x303409940198b82 0x2e00585c1003b 0x13cc1258013003d) (w 0x127417a85611006 0x1fdc40484a101ba 0x203c57f8893102a 0x400387ff17ea)) (q (w 0xa8c00585370b82 0x52004cc0d0012 0x170400e80090b82 0x204c60688168013) (w 0x18243658017001a 0x400380090546 0x262e0801d0b82 0x322005cc0d0051))) (q (q (w 0xbdc332867f092a 0x6c2e08001001e 0xfbc55686bd12ea 0x17bc045815504ce) (w 0x20343028517036e 0x20243fb880f0e32 0xb7c151889307de 0x2ab435e897508fe)) (q (w 0x17040008815000e 0xa006c2670032 0x1704000881502aa 0xc252800c8007) (w 0x170400088150032 0xb841f74003981a 0x1240e080b50afe 0x288400888030056))))) (q (q (w 0x25fc3e980370b22 0x125453c822b13a2 0x15843a182f305f2 0x2054151899315fe) (w 0x1c1518893101e 0x2400c85c10002 0x40058c0d0006 0x407a40038b82)) (q (w 0x303400182a30b82 0xe60680050032 0x40018b130ff9 0xc0d0b82) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h23 h29 h44 h48 h55 h59 h61 h95 h97 h112 h124
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2335082 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3967,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1076,(R (R Z2005 u111 111) u119 119),Z2966⟩,⟨⟨Z406,Z4065,Z406,Z406⟩,(R u18 Z1293 18),Z2211,Z3424⟩,⟨⟨(R u29 Z628 29),Z4155,(R u29 Z628 29),(R u29 Z628 29)⟩,(R u29 Z1508 29),(R u63 Z2394 63),Z3704⟩,⟨Z808,Z1791,(R (R Z2726 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),Z2040,(R u44 Z3085 44)⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1334 82),(R u48 (R u44 Z2240 44) 48),Z3500⟩,⟨(R Z667 u93 93),(R Z1548 u93 93),(R Z2538 u97 97),Z3756⟩,⟨(R u82 Z901 82),(R Z1850 u108 108),Z2768,Z3907⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4012,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1215,Z2089,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z525,Z4113,Z525,Z525⟩,Z1399,(R Z2324 u111 111),Z3591⟩,⟨Z721,(R Z1631 u31 31),(R (R Z2619 u55 55) u59 59),Z3801⟩,⟨Z952,Z1888,Z2804,Z3929⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4031 u23 23),(R u7 Z302 7),(R u7 Z302 7)⟩,(R u29 Z1241 29),(R u34 Z2125 34),Z3319⟩,⟨⟨Z558,(R Z4131 u124 124),Z558,Z558⟩,(R u29 Z1452 29),Z2361,Z3639⟩,⟨Z783,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2664,Z3841⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),Z2912,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1087 18),Z2011,Z2978⟩,⟨⟨(R u1 Z420 1),Z4071,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),(R (R Z2220 u108 108) u123 123),Z3462⟩,⟨⟨Z633,Z4159,Z633,Z633⟩,Z1513,(R u63 Z2401 63),Z3721⟩,⟨(R Z827 u112 112),(R Z1796 u97 97),(R (R Z2747 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3995,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1178 u71 71) u119 119),Z2047,Z3177⟩,⟨⟨(R Z483 u2 2),Z4097,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1362 u31 31),Z2276,Z3524⟩,⟨Z671,(R u127 (R u95 Z1597 95) 127),(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R u82 Z907 82),Z1866,Z2781,Z3914⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1222,Z2096,(R u63 Z3265 63)⟩,⟨⟨Z534,Z4118,Z534,Z534⟩,Z1404,(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z725,(R u34 (R u1 Z1663 1) 34),Z2630,Z3810⟩,⟨Z964,Z1898,Z2878,Z3935⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4036,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1251,(R u34 Z2134 34),Z3327⟩,⟨⟨Z593,Z4143,Z593,Z593⟩,(R (R u29 Z1468 29) u31 31),Z2365,Z3649⟩,⟨(R u48 Z787 48),Z1765,Z2673,Z3854⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3977,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1103 82),(R u48 Z2019 48),Z2991⟩,⟨⟨(R u1 Z426 1),Z4075,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),(R u44 Z2226 44),Z3467⟩,⟨⟨Z645,(R Z4163 u124 124),Z645,Z645⟩,Z1538,(R u48 (R u44 Z2453 44) 48),Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),(R u44 (R u34 Z1810 34) 44),Z2753,Z3896⟩⟩,⟨⟨⟨Z187,Z4002,Z187,Z187⟩,Z1199,(R Z2059 u112 112),(R Z3200 u61 61)⟩,⟨⟨Z498,Z4104,Z498,Z498⟩,(R (R Z1367 u31 31) u59 59),(R Z2297 u61 61),Z3559⟩,⟨Z702,Z1606,(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨(R u82 Z914 82),Z1874,Z2788,Z3918⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4022 u23 23),(R Z244 u71 71),(R Z244 u71 71)⟩,Z1227,Z2106,(R u63 Z3269 63)⟩,⟨⟨Z543,(R Z4122 u124 124),Z543,Z543⟩,Z1413,(R u48 Z2332 48),Z3617⟩,⟨(R u95 Z753 95),(R u34 Z1719 34),(R Z2643 u119 119),Z3826⟩,⟨(R u18 Z972 18),Z1905,(R Z2884 u55 55),Z3939⟩⟩,⟨⟨⟨Z395,Z4042,Z395,Z395⟩,Z1271,(R u98 Z2152 98),Z3337⟩,⟨⟨(R Z614 u108 108),Z4147,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2377 u112 112),Z3665⟩,⟨(R u48 Z792 48),Z1777,(R Z2697 u124 124),Z3866⟩,⟨(R u29 Z1043 29),(R u98 Z1950 98),Z2946,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3981 u23 23),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1113 82),(R u48 Z2026 48),Z3010⟩,⟨⟨(R u65 Z443 65),Z4079,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1328 82),(R u44 Z2231 44),Z3493⟩,⟨⟨Z653,(R Z4167 u124 124),Z653,Z653⟩,Z1542,Z2511,Z3741⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2761,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4007,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1205 u23 23),Z2076,Z3223⟩,⟨⟨Z518,Z4109,Z518,Z518⟩,(R u95 Z1384 95),Z2307,Z3575⟩,⟨Z717,Z1623,Z2597,Z3789⟩,⟨Z937,Z1881,Z2799,Z3923⟩⟩,⟨⟨⟨Z287,(R Z4027 u23 23),Z287,Z287⟩,Z1234,(R Z2115 u97 97),(R u63 Z3273 63)⟩,⟨⟨Z548,Z4127,Z548,Z548⟩,Z1437,(R u48 Z2343 48),Z3632⟩,⟨Z777,(R u98 Z1737 98),Z2652,Z3833⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4046,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1286 u93 93),(R Z2166 u108 108),Z3385⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,(R u29 Z1503 29),(R u63 (R u48 Z2385 48) 63),Z3686⟩,⟨(R u48 Z797 48),Z1781,Z2719,Z3875⟩,⟨Z1065,(R u7 Z1962 7),(R (R Z2960 u123 123) u125 125),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3969,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2968⟩,⟨⟨(R u1 Z408 1),Z4067,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1297 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3456⟩,⟨⟨(R u29 Z630 29),(R Z4156 u124 124),(R u29 Z630 29),(R u29 Z630 29)⟩,(R u29 Z1509 29),(R u63 Z2396 63),Z3706⟩,⟨Z814,Z1792,Z2732,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3988,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1126,Z2041,(R u44 Z3087 44)⟩,⟨⟨(R u65 Z452 65),Z4091,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1341,(R u48 (R u44 Z2241 44) 48),Z3505⟩,⟨(R Z668 u93 93),(R u127 (R u95 Z1586 95) 127),(R Z2539 u97 97),Z3758⟩,⟨(R u82 Z902 82),Z1852,Z2776,Z3908⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4013 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1216,Z2091,(R Z3229 u128 128)⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,Z1400,(R (R Z2325 u111 111) u125 125),Z3593⟩,⟨Z722,(R u95 Z1634 95),(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨Z953,Z1892,Z2805,Z3930⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4032 u23 23) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u29 Z1242 29),(R u44 (R u34 Z2128 34) 44),Z3321⟩,⟨⟨Z559,Z4132,Z559,Z559⟩,(R u29 Z1453 29),Z2362,Z3641⟩,⟨(R u48 Z784 48),Z1746,Z2665,Z3847⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z2921,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3974,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1088 18),(R u48 Z2013 48),Z2981⟩,⟨⟨(R u1 Z421 1),Z4072,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3463⟩,⟨⟨(R u29 Z634 29),(R Z4160 u124 124),(R u29 Z634 29),(R u29 Z634 29)⟩,Z1514,(R u63 Z2402 63),Z3722⟩,⟨(R Z828 u112 112),Z1799,(R (R Z2748 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨Z172,Z3996,Z172,Z172⟩,Z1182,Z2053,Z3195⟩,⟨⟨Z486,(R Z4099 u124 124),Z486,Z486⟩,(R (R Z1363 u31 31) u59 59),Z2281,Z3546⟩,⟨Z681,(R u127 (R u95 Z1598 95) 127),(R u34 (R u18 Z2560 18) 34),Z3764⟩,⟨(R u82 Z909 82),Z1867,Z2782,Z3915⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4017 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1223,Z2097,(R u63 Z3266 63)⟩,⟨⟨Z536,Z4119,Z536,Z536⟩,Z1406,Z2329,Z3614⟩,⟨(R u7 Z726 7),(R u34 (R u1 Z1666 1) 34),Z2636,Z3813⟩,⟨Z967,(R Z1900 u97 97),(R Z2880 u55 55),Z3936⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u23 23),Z4038,(R (R u7 Z323 7) u23 23),(R (R u7 Z323 7) u23 23)⟩,(R u29 Z1254 29),(R u34 Z2137 34),Z3328⟩,⟨⟨Z594,Z4144,Z594,Z594⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2374,Z3651⟩,⟨Z789,Z1768,Z2679,Z3858⟩,⟨Z1021,(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z3978,Z88,Z88⟩,(R u82 Z1107 82),(R u48 Z2020 48),Z2997⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1322 82),(R u48 (R u44 Z2228 44) 48),Z3488⟩,⟨⟨Z646,Z4164,Z646,Z646⟩,Z1539,(R u48 Z2459 48),Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),Z2755,Z3897⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4004,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1200,(R Z2063 u112 112),(R Z3201 u61 61)⟩,⟨⟨(R Z510 u66 66),Z4106,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1369,(R Z2299 u61 61),Z3564⟩,⟨Z714,Z1617,(R u98 (R u82 Z2586 82) 98),Z3774⟩,⟨(R u82 (R Z916 u66 66) 82),Z1875,Z2789,Z3919⟩⟩,⟨⟨⟨Z275,(R Z4023 u23 23),Z275,Z275⟩,Z1228,Z2109,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z544,Z4123,Z544,Z544⟩,Z1426,(R u48 Z2333 48),Z3618⟩,⟨(R u95 Z756 95),(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3827⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),Z2897,Z3940⟩⟩,⟨⟨⟨Z399,Z4043,Z399,Z399⟩,Z1277,(R u98 Z2160 98),Z3339⟩,⟨⟨(R Z615 u108 108),Z4148,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1500,(R Z2378 u112 112),Z3670⟩,⟨(R u48 Z793 48),Z1778,(R Z2699 u124 124),Z3868⟩,⟨(R Z1046 u23 23),Z1955,Z2947,(R Z3959 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3982 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),(R u48 Z2028 48),(R Z3013 u124 124)⟩,⟨⟨(R u65 Z446 65),Z4081,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1329 82),(R u44 Z2233 44),Z3495⟩,⟨Z657,Z1545,Z2513,Z3745⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2762,Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4009,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1211,Z2083,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z519,Z4110,Z519,Z519⟩,Z1394,Z2311,Z3578⟩,⟨Z718,(R Z1628 u31 31),Z2598,Z3793⟩,⟨(R Z938 u23 23),Z1882,Z2800,Z3925⟩⟩,⟨⟨⟨Z288,(R Z4028 u23 23),Z288,Z288⟩,Z1235,Z2117,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z551,Z4128,Z551,Z551⟩,(R Z1442 u124 124),(R u48 Z2344 48),Z3633⟩,⟨Z778,(R u98 Z1739 98),Z2653,Z3835⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4047,(R Z403 u71 71),(R Z403 u71 71)⟩,(R Z1287 u93 93),Z2170,Z3390⟩,⟨⟨Z619,Z4152,Z619,Z619⟩,(R u29 Z1504 29),(R u63 (R u48 Z2388 48) 63),Z3690⟩,⟨Z804,Z1782,(R (R Z2721 u55 55) u61 61),Z3877⟩,⟨(R Z1070 u93 93),(R u7 Z1971 7),(R (R Z2961 u123 123) u125 125),(R Z3963 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3970,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2969⟩,⟨⟨(R u1 Z415 1),Z4068,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1299 18),(R (R Z2218 u108 108) u111 111),Z3458⟩,⟨⟨Z631,Z4157,Z631,Z631⟩,(R u29 Z1510 29),(R u63 Z2398 63),Z3718⟩,⟨Z815,(R Z1794 u97 97),Z2736,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3993,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u95 Z1157 95),Z2043,(R u44 Z3091 44)⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,Z1343,(R u48 (R u44 Z2242 44) 48),Z3506⟩,⟨(R Z669 u93 93),(R u127 (R u95 Z1588 95) 127),Z2541,Z3759⟩,⟨(R u82 Z903 82),Z1854,Z2778,Z3911⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4014 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1217,Z2093,(R u63 Z3235 63)⟩,⟨⟨Z530,Z4116,Z530,Z530⟩,Z1401,(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨Z723,(R u95 Z1640 95),Z2623,Z3806⟩,⟨Z961,Z1893,Z2859,Z3933⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4033 u23 23),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u29 Z1247 29),(R u44 (R u34 Z2131 34) 44),Z3323⟩,⟨⟨Z564,Z4141,Z564,Z564⟩,(R u29 Z1455 29),Z2363,Z3642⟩,⟨Z785,Z1752,Z2670,Z3848⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z2922,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3975,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1089 18),Z2014,Z2989⟩,⟨⟨(R u1 Z423 1),Z4073,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1311,(R (R Z2222 u111 111) u123 123),Z3464⟩,⟨⟨(R u29 Z637 29),Z4161,(R u29 Z637 29),(R u29 Z637 29)⟩,Z1515,(R u48 (R u44 Z2446 44) 48),Z3724⟩,⟨(R u18 (R u1 Z833 1) 18),(R u44 (R u34 Z1801 34) 44),(R (R Z2750 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨Z184,Z3997,Z184,Z184⟩,Z1196,Z2056,(R Z3198 u61 61)⟩,⟨⟨Z489,Z4101,Z489,Z489⟩,(R (R Z1364 u31 31) u59 59),Z2283,Z3547⟩,⟨Z694,(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R u82 Z910 82),Z1868,Z2783,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4019 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2102,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z539,Z4120,Z539,Z539⟩,Z1407,(R u48 Z2330 48),Z3615⟩,⟨(R u7 Z735 7),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨Z970,(R Z1901 u97 97),(R Z2881 u55 55),Z3937⟩⟩,⟨⟨⟨Z353,Z4039,Z353,Z353⟩,Z1259,(R u98 Z2148 98),Z3333⟩,⟨⟨Z612,Z4145,Z612,Z612⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2375,Z3661⟩,⟨(R u48 Z790 48),Z1769,Z2680,Z3860⟩,⟨Z1023,(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3979 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1108 82),Z2021,Z2998⟩,⟨⟨(R u65 Z440 65),(R Z4077 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),(R u48 (R u44 Z2229 44) 48),Z3489⟩,⟨⟨Z648,(R Z4165 u124 124),Z648,Z648⟩,Z1540,Z2488,Z3737⟩,⟨(R u82 (R u65 Z859 65) 82),(R u44 (R u34 Z1813 34) 44),Z2756,Z3899⟩⟩,⟨⟨⟨Z194,Z4005,Z194,Z194⟩,Z1202,Z2064,Z3220⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,(R u95 Z1379 95),(R Z2300 u61 61),Z3572⟩,⟨Z715,Z1618,(R u98 (R u82 Z2587 82) 98),Z3784⟩,⟨Z917,Z1877,Z2793,Z3921⟩⟩,⟨⟨⟨Z276,(R Z4024 u23 23),Z276,Z276⟩,Z1229,(R Z2112 u97 97),(R u63 Z3271 63)⟩,⟨⟨Z545,Z4125,Z545,Z545⟩,Z1428,Z2339,Z3619⟩,⟨(R u95 Z762 95),(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z2901,Z3941⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4044,(R Z400 u71 71),(R Z400 u71 71)⟩,(R Z1282 u93 93),(R u98 Z2161 98),Z3341⟩,⟨⟨(R Z616 u108 108),(R Z4149 u124 124),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u29 Z1501 29),(R Z2379 u112 112),Z3680⟩,⟨(R u48 Z795 48),Z1779,Z2700,Z3873⟩,⟨Z1053,Z1958,Z2948,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1119 82),(R u48 Z2031 48),(R Z3015 u124 124)⟩,⟨⟨(R u65 Z447 65),Z4083,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1331 82),(R u48 (R u44 Z2235 44) 48),Z3496⟩,⟨Z659,Z1546,Z2525,Z3747⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),Z2763,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4010,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1212,Z2086,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z522,Z4111,Z522,Z522⟩,Z1395,Z2320,Z3579⟩,⟨Z719,(R Z1629 u31 31),(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨(R Z940 u23 23),Z1886,Z2801,Z3926⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4029 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u29 Z1236 29),(R u44 (R u34 Z2119 34) 44),Z3317⟩,⟨⟨Z554,Z4129,Z554,Z554⟩,(R Z1443 u124 124),(R u48 Z2345 48),Z3635⟩,⟨Z780,(R u98 Z1740 98),Z2655,Z3837⟩,⟨(R u82 Z1000 82),(R u34 Z1918 34),(R (R Z2910 u119 119) u128 128),Z3946⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z4048 u124 124),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1288,(R u44 Z2174 44),Z3417⟩,⟨⟨(R u29 Z621 29),Z4153,(R u29 Z621 29),(R u29 Z621 29)⟩,(R u29 Z1506 29),(R u63 (R u48 Z2390 48) 63),Z3697⟩,⟨Z805,Z1789,(R (R Z2722 u55 55) u61 61),Z3878⟩,⟨(R Z1074 u93 93),(R Z1979 u55 55),(R (R Z2964 u123 123) u125 125),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2977⟩,⟨⟨(R u1 Z417 1),Z4069,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1302 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3460⟩,⟨⟨(R u29 Z632 29),Z4158,(R u29 Z632 29),(R u29 Z632 29)⟩,Z1512,(R u63 Z2399 63),Z3719⟩,⟨Z820,(R Z1795 u97 97),Z2745,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u95 Z1160 95),Z2044,(R Z3093 u59 59)⟩,⟨⟨Z469,Z4095,Z469,Z469⟩,Z1344,(R u44 Z2247 44),Z3521⟩,⟨(R Z670 u93 93),(R u127 (R u95 Z1589 95) 127),(R u34 (R u18 Z2551 18) 34),Z3762⟩,⟨(R u82 Z906 82),Z1855,Z2779,Z3912⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4015,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1218,Z2094,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z531,Z4117,Z531,Z531⟩,Z1403,(R Z2327 u125 125),Z3596⟩,⟨Z724,(R Z1658 u128 128),Z2624,Z3808⟩,⟨Z962,Z1894,Z2875,Z3934⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4035,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u29 Z1248 29),(R u44 (R u34 Z2132 34) 44),Z3325⟩,⟨⟨(R u44 Z581 44),Z4142,(R u44 Z581 44),(R u44 Z581 44)⟩,(R u29 Z1464 29),Z2364,Z3644⟩,⟨(R u48 Z786 48),Z1763,Z2671,Z3849⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),Z2932,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3976,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1094 18),(R u48 Z2016 48),Z2990⟩,⟨⟨(R u1 Z424 1),Z4074,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),(R u48 (R u44 Z2224 44) 48),Z3465⟩,⟨⟨(R u29 Z638 29),Z4162,(R u29 Z638 29),(R u29 Z638 29)⟩,Z1516,(R u48 (R u44 Z2448 44) 48),Z3726⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z3895⟩⟩,⟨⟨⟨Z185,Z3998,Z185,Z185⟩,Z1197,(R Z2058 u112 112),(R Z3199 u61 61)⟩,⟨⟨Z497,Z4103,Z497,Z497⟩,(R (R Z1366 u31 31) u59 59),Z2285,Z3553⟩,⟨Z695,(R u95 (R Z1600 u93 93) 95),(R u98 (R u82 Z2577 82) 98),Z3769⟩,⟨(R u82 Z912 82),Z1872,Z2787,Z3917⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4020 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1225,Z2103,(R u63 Z3268 63)⟩,⟨⟨Z542,Z4121,Z542,Z542⟩,Z1412,(R u48 Z2331 48),Z3616⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨(R u18 Z971 18),(R Z1903 u97 97),(R Z2883 u55 55),(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z392,Z4040,Z392,Z392⟩,Z1265,(R u98 Z2151 98),Z3335⟩,⟨⟨(R Z613 u108 108),Z4146,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2376 u112 112),Z3663⟩,⟨Z791,Z1770,Z2692,Z3861⟩,⟨(R u29 Z1032 29),(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1109 82),(R u48 Z2025 48),Z3001⟩,⟨⟨(R u65 Z441 65),Z4078,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1325 82),(R u48 (R u44 Z2230 44) 48),Z3491⟩,⟨⟨Z651,Z4166,Z651,Z651⟩,Z1541,Z2499,Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),Z2757,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4006,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1203 u23 23),Z2070,Z3222⟩,⟨⟨Z513,Z4108,Z513,Z513⟩,Z1381,(R Z2302 u61 61),Z3574⟩,⟨Z716,Z1620,Z2594,Z3787⟩,⟨Z926,Z1880,Z2794,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z277,(R Z4026 u23 23),Z277,Z277⟩,Z1230,(R Z2114 u97 97),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z547,Z4126,Z547,Z547⟩,Z1432,(R u48 Z2341 48),Z3620⟩,⟨(R (R Z772 u71 71) u111 111),(R u98 Z1736 98),Z2647,Z3830⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4045,(R Z401 u71 71),(R Z401 u71 71)⟩,(R Z1283 u93 93),(R u98 Z2163 98),Z3384⟩,⟨⟨(R Z617 u108 108),(R Z4150 u124 124),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u29 Z1502 29),(R Z2381 u112 112),Z3684⟩,⟨(R u48 Z796 48),Z1780,Z2706,Z3874⟩,⟨Z1059,Z1959,(R (R Z2959 u123 123) u125 125),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1120 82),Z2034,(R Z3017 u124 124)⟩,⟨⟨(R u65 Z449 65),Z4087,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1332 82),(R u48 (R u44 Z2236 44) 48),Z3498⟩,⟨(R Z665 u93 93),(R Z1547 u93 93),(R Z2537 u97 97),Z3749⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),Z2767,Z3906⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4011,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,Z2088,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z524,(R Z4112 u124 124),Z524,Z524⟩,Z1398,(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨Z720,(R Z1630 u31 31),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨Z950,Z1887,Z2802,Z3928⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4030 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1239,(R u34 Z2122 34),Z3318⟩,⟨⟨Z556,Z4130,Z556,Z556⟩,(R Z1445 u124 124),Z2354,Z3637⟩,⟨(R u48 Z781 48),(R u98 Z1742 98),Z2656,Z3840⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),(R Z2911 u128 128),Z3947⟩⟩,⟨⟨⟨Z405,Z4049,Z405,Z405⟩,(R u18 Z1290 18),(R Z2196 u59 59),Z3422⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,(R u29 Z1507 29),(R u63 (R u48 Z2392 48) 63),Z3703⟩,⟨Z806,Z1790,(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨(R Z1075 u93 93),Z1985,Z2965,Z3966⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
