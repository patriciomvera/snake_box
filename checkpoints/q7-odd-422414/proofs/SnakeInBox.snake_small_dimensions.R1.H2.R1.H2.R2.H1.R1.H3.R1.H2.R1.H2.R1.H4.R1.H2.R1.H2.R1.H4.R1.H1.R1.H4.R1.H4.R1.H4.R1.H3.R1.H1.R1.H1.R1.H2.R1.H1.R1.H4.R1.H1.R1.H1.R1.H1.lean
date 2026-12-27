import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279011) (lf 90119) (lf 90119)) (lf 11879686315) (lf 133605361377491) (lf 25502318700)) (node (node (lf 113810124955783) (lf 131955757547606) (lf 113810124955783) (lf 113810124955783)) (lf 30239992635415) (lf 121510733373595) (lf 3473729)) (node (lf 50029725442067) (lf 630857) (lf 1892455) (lf 3359083)) (node (lf 1400995) (lf 1053955576194228362) (lf 132507057627309) (lf 102264782405656))) (node (node (node (lf 4765048839) (lf 16644423800) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 7852433429) (lf 3383707)) (node (node (lf 14161191059) (lf 15704342629) (lf 14161191059) (lf 14161191059)) (lf 1515577) (lf 53332555767837) (lf 3244363)) (node (lf 120407060603019) (lf 98531217785703672605851654) (lf 62129454243913) (lf 3309941)) (node (lf 10846928731713944436742) (lf 1695823) (lf 16175136944) (lf 102265050841116))) (node (node (node (lf 2885804043) (lf 119859250413626) (lf 2885804043) (lf 2885804043)) (lf 32439284424723) (lf 118211661586583) (lf 3227941)) (node (lf 30238650343447) (lf 1116994424628740248) (lf 995415378645057692) (lf 3490135)) (node (lf 10551960965571011592206) (lf 5436416071) (lf 136904835670185) (lf 3506557)) (node (lf 3825606697) (lf 53331750412365) (lf 1099011914909499570) (lf 102265185058846))) (node (node (node (lf 17043571204107) (lf 16241279043) (lf 17043571204107) (lf 17043571204107)) (lf 1482805) (lf 66526963769417) (lf 3359031)) (node (lf 118209782145171) (lf 103916332482716) (lf 1585320401457348688) (lf 3490145)) (node (lf 10671562897) (lf 58829174300683) (lf 129758144512170) (lf 9664225296)) (node (lf 10994736873683535806474) (lf 50033618231379) (lf 2039929) (lf 12482723875)))) (node (node (node (node (lf 1335431) (lf 12215238710) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 1089990970954121427) (lf 3162371)) (node (node (lf 1187857) (lf 14630559834) (lf 1187857) (lf 1187857)) (lf 1396146124410372118) (lf 120960977551514) (lf 3178821)) (node (lf 50029859659795) (lf 1745101) (lf 1612345848116068390) (lf 3309933)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 62129722695761) (lf 119856968712216))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 7583703081) (lf 16443482325) (lf 3244315)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (lf 8120639543) (lf 6241755165) (lf 3457359)) (node (lf 120409073868947) (lf 113812943986823) (lf 66528037642313) (lf 3408249)) (node (lf 127004935774343) (lf 43435743043599) (lf 64329148555315) (lf 119857237147676))) (node (node (node (lf 5033517067) (lf 128655343566906) (lf 5033517067) (lf 5033517067)) (lf 92484965266054652776169490) (lf 118211594469526) (lf 3260711)) (node (lf 47830836371475) (lf 172627285393450) (lf 6510338127) (lf 3391835)) (node (lf 10671579287) (lf 7047094345) (lf 1925227) (lf 3408255)) (node (lf 11879653543) (lf 62128917192783) (lf 66528306159669) (lf 119857371365406))) (node (node (node (lf 43432789794827) (lf 123159127523406) (lf 43432789794827) (lf 43432789794827)) (lf 7852204085) (lf 103972048106303450790821912) (lf 3522871)) (node (lf 6715326495144419672198) (lf 1499311) (lf 63229100089443) (lf 3309923)) (node (lf 15100780697) (lf 99740291233316286277107722) (lf 129207784521898) (lf 123154966773776)) (node (lf 129204227498123) (lf 50033618214931) (lf 1693419988130267224) (lf 14362001443)))) (node (node (node (node (lf 89070240874630) (lf 14362722390) (lf 89070240874630) (lf 89070240874630)) (lf 11879702699) (lf 1744981) (lf 3260675)) (node (node (lf 1543675923) (lf 133055537627226) (lf 1543675923) (lf 1543675923)) (lf 12416639143) (lf 53332555817045) (lf 3293509)) (node (lf 50031738707987) (lf 56630151028807) (lf 128108608413863) (lf 3457393)) (node (lf 1417385) (lf 5436448781) (lf 1657386792527921232) (lf 128653061865496))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 48934106587207) (lf 3359007)) (node (node (lf 1220629) (lf 131957099724906) (lf 1220629) (lf 1220629)) (lf 8120639529) (lf 123709890977949) (lf 3260753)) (node (lf 1279072873654468628) (lf 127008023109831) (lf 108807751488355205353373736) (lf 3539321)) (node (lf 6715398561535624495238) (lf 12322848423588720590862) (lf 1666395641519685682) (lf 128653330300956))) (node (node (node (lf 13624270987) (lf 13825065027) (lf 13624270987) (lf 13624270987)) (lf 133603213615283) (lf 66526426882133) (lf 3244331)) (node (lf 47832447049751) (lf 12685107379) (lf 6376087583) (lf 3539291)) (node (lf 1302679) (lf 13490512009) (lf 1630362445917470794) (lf 3539327)) (node (lf 15637815465) (lf 53331750395921) (lf 8121131061) (lf 128653464518686))) (node (node (node (lf 113809185431691) (lf 131955220676686) (lf 113809185431691) (lf 113809185431691)) (lf 16443154611) (lf 50033349713947) (lf 3440955)) (node (lf 12416393353) (lf 21475295280) (lf 133606435250403) (lf 3424615)) (node (lf 123155906789528) (lf 129207314784459) (lf 7315742797) (lf 131951059927056)) (node (lf 6862972516324592599178) (lf 102158438002440724053245970) (lf 16712106216) (lf 15033172003)))) (node (node (node (node (lf 2617368583) (lf 15436464230) (lf 2617368583) (lf 2617368583)) (lf 11745452199) (lf 6241853525) (lf 3449251)) (node (node (lf 3422773267) (lf 128657893703776) (lf 3422773267) (lf 3422773267)) (lf 12282388631) (lf 6241869909) (lf 3342663)) (node (lf 120407194837147) (lf 56630687948871) (lf 127558852591782) (lf 3359091)) (node (lf 1368103) (lf 15906480331) (lf 16175169768) (lf 86871887822876))) (node (node (node (lf 900812294652502150) (lf 136351656640566) (lf 900812294652502150) (lf 900812294652502150)) (lf 797232803100295312) (lf 12617996333166656897094) (lf 3490079)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (lf 136901614297241) (lf 123709890863261) (lf 3359063)) (node (lf 8117414155484147122316) (lf 963883583378350214) (lf 136904835915977) (lf 3391869)) (node (lf 3288670247) (lf 113813011087502) (lf 134706483585203) (lf 10603487262))) (node (node (node (lf 7453250302387237781643) (lf 827459) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133603213598867) (lf 66526426882121) (lf 3162419)) (node (lf 118208171548823) (lf 12550758555) (lf 1843297) (lf 3375457)) (node (lf 10671546511) (lf 50033081294923) (lf 130307900334283) (lf 9663963152)) (node (lf 1400875) (lf 62127843385361) (lf 134706483601589) (lf 1425443))) (node (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 1499191) (lf 12765561280206010400794) (lf 3350935)) (node (lf 17044376608779) (lf 581699) (lf 827491) (lf 3178857)) (node (lf 352291) (lf 120410416439435) (lf 110016382146554406048989228) (lf 86871619387416)) (node (lf 7315234859) (lf 118211795902611) (lf 16712007864) (lf 15704342563))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 120410953375891) (lf 25502318684)) (node (node (lf 113811198697607) (lf 133055269191766) (lf 113811198697607) (lf 113811198697607)) (lf 1396146674501828646) (lf 120410684874907) (lf 3506497)) (node (lf 32437539397643) (lf 11953940565911115726914) (lf 57731273482279) (lf 3391851)) (node (lf 1466531) (lf 1053962173263995018) (lf 130307833036972) (lf 10201096216))) (node (node (node (lf 11208302727) (lf 102266795671606) (lf 11208302727) (lf 11208302727)) (lf 3288702993) (lf 14832804051) (lf 3211535)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 3825655861) (lf 6510321741) (lf 3293515)) (node (lf 120409073885339) (lf 98531217821732469624815622) (lf 62129454243881) (lf 3342709)) (node (lf 10847144904496058220550) (lf 44535523139655) (lf 132506990739632) (lf 10469531676))) (node (node (node (lf 5033287691) (lf 123157785346106) (lf 5033287691) (lf 5033287691)) (lf 63225878470707) (lf 14430126278) (lf 3260709)) (node (lf 47830836387863) (lf 1116994424628641944) (lf 1008927826794610844) (lf 3539287)) (node (lf 1288081172555055126) (lf 5973286983) (lf 1080992019110232232) (lf 3539325)) (node (lf 7046832169) (lf 62127843434573) (lf 133605831098546) (lf 10603749406))) (node (node (node (lf 17043571204103) (lf 16643981379) (lf 17043571204103) (lf 17043571204103)) (lf 3825639475) (lf 53332287234073) (lf 3408183)) (node (lf 118208171532423) (lf 1532087) (lf 1585320401457315920) (lf 3514795)) (node (lf 15100797081) (lf 58829979607051) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 96218878664843) (lf 63227757764691) (lf 66528306077785) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 12483674170) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 981902380739747986) (lf 3187075)) (node (node (lf 11879456911) (lf 126458467762266) (lf 11879456911) (lf 11879456911)) (lf 12416639155) (lf 990912328639266970) (lf 3195205)) (node (lf 32437673615371) (lf 14228750536) (lf 1612345298024710182) (lf 3285391)) (node (lf 1384611) (lf 7315497035) (lf 62129722695729) (lf 123155503644696))) (node (node (node (lf 13355835527) (lf 119858981978166) (lf 13355835527) (lf 13355835527)) (lf 7583703057) (lf 16443416725) (lf 3375389)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (lf 66524279136281) (lf 105180088500219139439820828) (lf 3490127)) (node (lf 120409073868939) (lf 127008023060679) (lf 66528037642281) (lf 3424633)) (node (lf 127005875364007) (lf 12322848423588720623686) (lf 64329148424243) (lf 123155772080156))) (node (node (node (lf 13624254603) (lf 131953878499386) (lf 13624254603) (lf 13624254603)) (lf 92487031301390908245950482) (lf 14430027926) (lf 3309863)) (node (lf 47832446984211) (lf 172627285393434) (lf 6510338079) (lf 3440987)) (node (lf 10671579279) (lf 7047159881) (lf 59930565173323) (lf 3441023)) (node (lf 12416524455) (lf 53331750412305) (lf 7852679253) (lf 123155906297886))) (node (node (node (lf 43432789794823) (lf 13825253454) (lf 43432789794823) (lf 43432789794823)) (lf 12416622771) (lf 1794139) (lf 3211577)) (node (lf 7896026205551422750854) (lf 1499295) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 15100780689) (lf 120410416455883) (lf 1941613) (lf 9664503824)) (node (lf 129205167055019) (lf 63227757748243) (lf 1693419988130267192) (lf 14362632278)))) (node (node (node (node (lf 1105927) (lf 14631157850) (lf 1105927) (lf 1105927)) (lf 97318524510351) (lf 5973385299) (lf 3293443)) (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 12416639127) (lf 53332555817037) (lf 3342661)) (node (lf 50031738707979) (lf 43435608825863) (lf 127558852821190) (lf 3482023)) (node (lf 1482921) (lf 7315628109) (lf 1657386792527921200) (lf 131951596797976))) (node (node (node (lf 22541666230281) (lf 128655075131446) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849681) (lf 48934106587159) (lf 3408159)) (node (node (lf 15944596496403) (lf 133056611369066) (lf 15944596496403) (lf 15944596496403)) (lf 8120639513) (lf 121510733455517) (lf 3162451)) (node (lf 1279072873654468620) (lf 118211393151111) (lf 136905372803303) (lf 3187075)) (node (lf 8486285992611741450374) (lf 12322848423038629232654) (lf 1666395090623021106) (lf 131951865233436))) (node (node (node (lf 11476885643) (lf 14362001475) (lf 11476885643) (lf 11476885643)) (lf 133602810945683) (lf 53332287348809) (lf 3309867)) (node (lf 84023517546404981246148614) (lf 103916399648939) (lf 6376054863) (lf 3244381)) (node (lf 1302671) (lf 15638012041) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 12416524425) (lf 62127843418129) (lf 112434528969722038816768052) (lf 131951999451166))) (node (node (node (lf 96216999387271) (lf 133054732320846) (lf 96216999387271) (lf 96216999387271)) (lf 16443187381) (lf 12765570287955625001034) (lf 3473723)) (node (lf 828746454143238280) (lf 2621496) (lf 128658297348258) (lf 3457383)) (node (lf 123155906756752) (lf 120410282221707) (lf 7315742765) (lf 133050571571216)) (node (lf 8633913990596238000266) (lf 102158438020455122562727954) (lf 136905574121656) (lf 15033720928)))) (node (node (node (node (lf 4764852231) (lf 15704899690) (lf 4764852231) (lf 4764852231)) (lf 11745452175) (lf 7852466261) (lf 3482023)) (node (node (lf 5570256915) (lf 131956428636256) (lf 5570256915) (lf 5570256915)) (lf 100617327796375) (lf 6241869901) (lf 3424585)) (node (lf 102814874558611) (lf 47834057990151) (lf 127008761233574) (lf 3391859)) (node (lf 30239321546759) (lf 13758980237) (lf 132506990739632) (lf 10469269532))) (node (node (node (lf 1138699) (lf 12482797626) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 12617996333166656897046) (lf 3522847)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 1008927827197329612) (lf 3408215)) (node (lf 1302559) (lf 1035941177416278150) (lf 136904835915945) (lf 3416479)) (node (lf 3825541159) (lf 13893189774) (lf 134156727894226) (lf 10940039198))) (node (node (node (lf 95117487743115) (lf 15435874371) (lf 95117487743115) (lf 95117487743115)) (lf 6863008549520194945170) (lf 66526426882073) (lf 3277107)) (node (lf 118207768879239) (lf 102816351084699) (lf 53332555800657) (lf 3408225)) (node (lf 10671595673) (lf 58829174317131) (lf 130307900137643) (lf 11678122000)) (node (lf 58827831877675) (lf 62128917192721) (lf 136905641074869) (lf 1425571))) (node (node (node (lf 113811198713999) (lf 14362124374) (lf 113811198713999) (lf 113811198713999)) (lf 31339772796967) (lf 12765570287405265141786) (lf 3375425)) (node (lf 32437673631771) (lf 614467) (lf 860261) (lf 3211625)) (node (lf 417827) (lf 129206509461643) (lf 132507057873101) (lf 10200834072)) (node (lf 3288702989) (lf 133605361361107) (lf 136905574121656) (lf 15704809578))))) (node (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 133605092909203) (lf 25502253148)) (node (node (lf 113811198828687) (lf 136353804124246) (lf 113811198828687) (lf 113811198828687)) (lf 1396146674501828630) (lf 120960977617098) (lf 3522881)) (node (lf 50031738724379) (lf 1679561) (lf 1612345848116297798) (lf 3457387)) (node (lf 1859747) (lf 1679437) (lf 131957301805228) (lf 113259898847256))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 7583703085) (lf 16443416787) (lf 3244303)) (node (node (lf 12013723795) (lf 16241279077) (lf 12013723795) (lf 12013723795)) (lf 3825655849) (lf 53332555702301) (lf 3342667)) (node (lf 120407194820755) (lf 118211393167559) (lf 66527500755017) (lf 3252619)) (node (lf 127005338443943) (lf 44535523139599) (lf 1990771) (lf 113260167282716))) (node (node (node (lf 2885902347) (lf 12483076154) (lf 2885902347) (lf 2885902347)) (lf 63225610002451) (lf 118211594469526) (lf 3309861)) (node (lf 47832447000599) (lf 1531963) (lf 6510338139) (lf 3211609)) (node (lf 1288081172555055118) (lf 7047028807) (lf 1117020816129196200) (lf 3359103)) (node (lf 7046897705) (lf 53331750412361) (lf 2007157) (lf 113260301500446))) (node (node (node (lf 43431850270727) (lf 117661569302606) (lf 43431850270727) (lf 43431850270727)) (lf 7852171315) (lf 66526963769369) (lf 3424567)) (node (lf 118209782210711) (lf 1532079) (lf 1843420) (lf 3539297)) (node (lf 15100797073) (lf 99739700883462732043010058) (lf 129758144315562) (lf 117657408552976)) (node (lf 129204361732267) (lf 63228026200147) (lf 66528305946681) (lf 13825064995)))) (node (node (node (node (lf 1335435) (lf 1425475) (lf 1335435) (lf 1335435)) (lf 15906218125) (lf 1089988771796639890) (lf 3195139)) (node (node (lf 792713258540826760) (lf 128657491050586) (lf 792713258540826760) (lf 792713258540826760)) (lf 101717107957927) (lf 120410617757850) (lf 3227973)) (node (lf 50029859659787) (lf 1630279) (lf 128108608643271) (lf 3375473)) (node (lf 1417379) (lf 6241787981) (lf 62129722499121) (lf 10201374744))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 11216124826914660876304) (lf 1098999269653364884) (lf 3391773)) (node (node (lf 14161436819) (lf 133056342933606) (lf 14161436819) (lf 14161436819)) (lf 3825639449) (lf 123709890978005) (lf 3539279)) (node (lf 6862900449933387776138) (lf 118210990497927) (lf 108807456308923179341512744) (lf 3449251)) (node (lf 127005338427527) (lf 100948774286038799349235726) (lf 1666395641519816786) (lf 10469810204))) (node (node (node (lf 10403045515) (lf 133053390143546) (lf 10403045515) (lf 10403045515)) (lf 92487031319405306755432466) (lf 118211594469526) (lf 3424553)) (node (lf 30238650327047) (lf 172627285327898) (lf 6376087639) (lf 3473755)) (node (lf 1302683) (lf 99135754527527676485877768) (lf 59930564976683) (lf 3473791)) (node (lf 15637749927) (lf 62127843434513) (lf 7852679221) (lf 10604027934))) (node (node (node (lf 9961593089371192508422) (lf 126457662455886) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12685058227) (lf 51133398278219) (lf 3359035)) (node (lf 1253401) (lf 1433759) (lf 106994141352965631956762658) (lf 3359079)) (node (lf 15100747921) (lf 129206509478091) (lf 7584194667) (lf 126453501706256)) (node (lf 129204361715851) (lf 63228026183699) (lf 1693419988130136120) (lf 14630469667)))) (node (node (node (node (lf 1006706695) (lf 15033811040) (lf 1006706695) (lf 1006706695)) (lf 11879702695) (lf 6241820755) (lf 3326211)) (node (node (lf 3422740499) (lf 15033213024) (lf 3422740499) (lf 3422740499)) (lf 101717107859607) (lf 6510321755) (lf 3162439)) (node (lf 85231410240267290920763402) (lf 56630687899719) (lf 127558852821158) (lf 3506545)) (node (lf 1482925) (lf 7315496973) (lf 1657386792527724592) (lf 133051108442136))) (node (node (node (lf 110511187370119) (lf 131953610063926) (lf 110511187370119) (lf 110511187370119)) (lf 132503030833297) (lf 48934106488855) (lf 3440927)) (node (node (lf 86321931657363) (lf 136355146301546) (lf 86321931657363) (lf 86321931657363)) (lf 94300641405253634983526424) (lf 121510733389981) (lf 3277139)) (node (lf 14832345243) (lf 127007486173319) (lf 132506789404873) (lf 3219847)) (node (lf 8486322021408760414342) (lf 113813078204559) (lf 134706483716307) (lf 133051376877596))) (node (node (node (lf 13624369291) (lf 14630469699) (lf 13624369291) (lf 13624369291)) (lf 133603213631667) (lf 66526963769431) (lf 3326251)) (node (lf 87421443301523) (lf 12550824107) (lf 6376054815) (lf 3342685)) (node (lf 10671579287) (lf 127556839325832) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 15637881001) (lf 62128917192777) (lf 136905641320661) (lf 133051511095326))) (node (node (node (lf 113809185431687) (lf 136353267253326) (lf 113809185431687) (lf 113809185431687)) (lf 16443220149) (lf 12765570287955625000986) (lf 3506491)) (node (lf 1269787) (lf 2621488) (lf 133056343859362) (lf 3506535)) (node (lf 1335331) (lf 129206375243915) (lf 7584194637) (lf 136349106503696)) (node (lf 1417261) (lf 120410953392339) (lf 16712106168) (lf 15435874339)))) (node (node (node (node (lf 2617434119) (lf 16107552880) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 5973385237) (lf 3514795)) (node (node (lf 5570453523) (lf 133055940280416) (lf 5570453523) (lf 5570453523)) (lf 12282290327) (lf 6241869853) (lf 3162443)) (node (lf 120407060603027) (lf 56630151012359) (lf 1908841) (lf 3424627)) (node (lf 56628540153895) (lf 15906611405) (lf 132506990739632) (lf 11678220316))) (node (node (node (lf 1006739467) (lf 113262180548666) (lf 1006739467) (lf 1006739467)) (lf 32439284441139) (lf 12617996333166656798742) (lf 3178789)) (node (lf 17044108140563) (lf 136901614182553) (lf 1008927827197329564) (lf 3424599)) (node (lf 17044242358287) (lf 1035945575462789254) (lf 136905372803273) (lf 3441021)) (node (lf 2751782921) (lf 13893157006) (lf 134156727894194) (lf 11678236702))) (node (node (node (lf 918828892453707914) (lf 15704342595) (lf 918828892453707914) (lf 918828892453707914)) (lf 8929061901273753084066) (lf 66526963769429) (lf 3309875)) (node (lf 118209782161559) (lf 846779546229620890) (lf 12986944728738600517712) (lf 3440993)) (node (lf 10671595665) (lf 58829979639883) (lf 129207851638955) (lf 100065222246416)) (node (lf 58827831861259) (lf 101553901283135817486237712) (lf 134706416484532) (lf 12214255651))) (node (node (node (lf 113810124955787) (lf 126458199326806) (lf 113810124955787) (lf 113810124955787)) (lf 31339772796951) (lf 121510733439179) (lf 3408193)) (node (lf 50029859676187) (lf 680003) (lf 893029) (lf 3309929)) (node (lf 811043) (lf 129207314768011) (lf 132507057873069) (lf 11678187544)) (node (lf 7315267629) (lf 120410819158163) (lf 7852630109) (lf 16107044899))))) (node (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 133605361344659) (lf 3129438)) (node (node (lf 6420178585566483398790) (lf 123159932829786) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1396146674501730326) (lf 120960977617050) (lf 3547567)) (node (lf 32437673615379) (lf 1745097) (lf 1612345848116297766) (lf 3244397)) (node (lf 368681) (lf 5436448843) (lf 1974385) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 113261912113206) (lf 10134610055) (lf 10134610055)) (lf 3288670225) (lf 14295916693) (lf 3211543)) (node (node (lf 14161207443) (lf 16643981413) (lf 14161207443) (lf 14161207443)) (lf 3825655833) (lf 6510321693) (lf 3359055)) (node (lf 120407194820747) (lf 127007486189767) (lf 66527500754985) (lf 3375481)) (node (lf 127005875314855) (lf 44535523106831) (lf 64329148555347) (lf 117658213859356))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 63225878437907) (lf 14430126230) (lf 3326245)) (node (lf 30238650327059) (lf 32439015923739) (lf 6510338135) (lf 3359067)) (node (lf 1288081172555022350) (lf 5973352521) (lf 1117024664621220008) (lf 3383707)) (node (lf 89464347826477860678582280) (lf 62127843434569) (lf 8121131123) (lf 117658348077086))) (node (node (node (lf 43432789811215) (lf 119860592590926) (lf 43432789811215) (lf 43432789811215)) (lf 3825639445) (lf 66526426767385) (lf 3506487)) (node (lf 118209782145159) (lf 1532063) (lf 1859683) (lf 3162467)) (node (lf 10537345169) (lf 99740291179273090748661770) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 129205167038635) (lf 63228026216531) (lf 66527500640313) (lf 13825761358)))) (node (node (node (node (lf 1335443) (lf 13825851470) (lf 1335443) (lf 1335443)) (lf 97318524510375) (lf 1089990970819895442) (lf 3227907)) (node (node (lf 1204243) (lf 131956025983066) (lf 1204243) (lf 1204243)) (lf 101717107957911) (lf 1810525) (lf 3260741)) (node (lf 50031738740763) (lf 47834058006599) (lf 128108608643239) (lf 3408241)) (node (lf 1482915) (lf 7315529805) (lf 62129454063665) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 12214640694) (lf 13355901063) (lf 13355901063)) (lf 132503030849709) (lf 1761367) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 136354877866086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120639541) (lf 123709890977997) (lf 3244369)) (node (lf 1286173) (lf 127007083520135) (lf 108807751456828358694338600) (lf 3506553)) (node (lf 127005875298439) (lf 12322848423588720623630) (lf 1666395641519816754) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 136351925076026) (lf 11476787339) (lf 11476787339)) (lf 133602945179827) (lf 53332287348821) (lf 3162411)) (node (lf 47830836371463) (lf 1414162721943142426) (lf 6376087631) (lf 3490139)) (node (lf 10671546511) (lf 15638012103) (lf 58830516477995) (lf 3506559)) (node (lf 12416589993) (lf 62128917192781) (lf 8121131093) (lf 126454441230366))) (node (node (node (lf 96216999387275) (lf 128656685744206) (lf 96216999387275) (lf 96216999387275)) (lf 12148170901) (lf 51133398212635) (lf 3391803)) (node (lf 12416393367) (lf 102266796621982) (lf 106994141370980030466244642) (lf 3408231)) (node (lf 86871888822416) (lf 113813212455051) (lf 62129722712109) (lf 128652524994576)) (node (lf 129205167022219) (lf 102157552558725185994768402) (lf 1693419987324829752) (lf 14631067738)))) (node (node (node (node (lf 1543626759) (lf 1425509) (lf 1543626759) (lf 1543626759)) (lf 11879702671) (lf 7852433491) (lf 3350935)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 12282388647) (lf 53332555816989) (lf 3211591)) (node (lf 85232590957988797898440714) (lf 56629748359175) (lf 1044962122311188646) (lf 3539313)) (node (lf 98967590600866) (lf 14832738507) (lf 1657386792259289136) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 133053121708086) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030800529) (lf 47834326425623) (lf 3473695)) (node (node (lf 117108525703317) (lf 133057014022256) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297269) (lf 123709890928797) (lf 3342675)) (node (lf 14832607389) (lf 127008023044231) (lf 132506789404841) (lf 3375485)) (node (lf 1384489) (lf 13893189830) (lf 134706483716275) (lf 136349911810076))) (node (node (node (lf 13624500363) (lf 15033172035) (lf 13624500363) (lf 13624500363)) (lf 133602945163411) (lf 53332287348761) (lf 3211569)) (node (lf 118207768879251) (lf 12550824091) (lf 6375989279) (lf 3318163)) (node (lf 10671579279) (lf 1663051) (lf 1630361895557480490) (lf 86871082516496)) (node (lf 15637749897) (lf 53331750363153) (lf 136905641320629) (lf 136350046027806))) (node (node (node (lf 96217938927759) (lf 119861129461846) (lf 96217938927759) (lf 96217938927759)) (lf 9002857885867424759956) (lf 12765570287955624935450) (lf 3522875)) (node (lf 17044376608787) (lf 21475295280) (lf 133056612294818) (lf 3539303)) (node (lf 319523) (lf 129207314800843) (lf 7584194605) (lf 85772107743256)) (node (lf 3288703019) (lf 133605092925651) (lf 136905574121656) (lf 15436374118)))) (node (node (node (node (lf 4764917767) (lf 16241770610) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 7852499029) (lf 3547567)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 6510321749) (lf 3195211)) (node (lf 102814874558603) (lf 56630687883271) (lf 66528037642343) (lf 3539315)) (node (lf 56628540137479) (lf 15906480269) (lf 16175169712) (lf 100066027552796))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 63225878454323) (lf 12617996332616565440534) (lf 3195173)) (node (lf 17044108140551) (lf 833265998702641304) (lf 1008927827197264028) (lf 3473751)) (node (lf 52228882915351) (lf 1646665) (lf 136905372803241) (lf 3473789)) (node (lf 7046766631) (lf 113813011087502) (lf 134156727763122) (lf 100066161770526))) (node (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (lf 8929061901273685835922) (lf 53332287332377) (lf 3326259)) (node (lf 118208171532435) (lf 103916332548252) (lf 1585320401457348696) (lf 3473761)) (node (lf 15100797085) (lf 50033081278475) (lf 129758144512202) (lf 102264245534736)) (node (lf 10994520700901422022666) (lf 1728595) (lf 136355885252788) (lf 12215148598))) (node (node (node (lf 113811198697611) (lf 128657222615126) (lf 113811198697611) (lf 113811198697611)) (lf 31339772698647) (lf 121510733439131) (lf 3440961)) (node (lf 32437539397651) (lf 811075) (lf 958565) (lf 3342697)) (node (lf 1368227) (lf 981897982156300426) (lf 130307900154029) (lf 100065759117336)) (node (lf 7315234829) (lf 133604958691475) (lf 208914994790492) (lf 16107462768))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6a45ec4010885 0x13241d548bf8456 0xbfc28248c18792 0x5f428348c385f2) (w 0x1d1c37648c582ee 0x23263a38630918f 0x23360a188cb8cf6 0x50a467c7470cf5)) (q (w 0x13c04348d1821e 0x235603d83ba91a7 0xbdc46bc61f0d09 0xbdc30e868291b3) (w 0x1cb439548db8c72 0x210a46fc67f11bb 0x13c428948e1821e 0x239639686dc91c7))) (q (q (w 0x132c27148e78e56 0x23ae28f85e891d3 0x23b6445810f108d 0x181a477c8c90db1) (w 0x23ce30e88f18e9e 0x23de0a388f58c72 0x23e631087450c0d 0x1d1c39348fb8e4e)) (q (w 0x23fe47788e891fb 0x181c36c87470e89 0x19b2481c4e31203 0x1b5c32249058e8e) (w 0xc0c483c1890d22 0x242e47d85ec9213 0x50a486c61b0de5 0x23ec47548ff91fe)))) (q (q (q (w 0x244647e8660921f 0x151a489c3770909 0x10042424915839a 0x246601383bc922f) (w 0x18ea48dc7470e19 0x16d42af491d8c3e 0x24861868438923f 0x248e3de81eb0f81)) (q (w 0x112a492c3db09c5 0x43c0a2492781b6 0x24ae02684889253 0x24b626284cb0f91) (w 0x24b444384d10f95 0x179e2f38596925b 0x1b6438682f709c6 0x964008492f8cf6))) (q (q (w 0x1ccc32c49318306 0x92e0c4824b0c7a 0x1bb232cc2730bbd 0x96a376c5911236) (w 0x241433d491b84d6 0x24d617982c91267 0xc0c36987250d19 0x6ac28a46d38956)) (q (w 0xbd44658146926f 0x1ce439d86da9273 0x5a43e5493b89c2 0x24fe3f58010927b) (w 0x1b824a0c6210e6d 0x251634189438dc6 0x1c4c354494789c2 0x1aae37186aa9293))))) (q (q (q (q (w 0x138230cc6190cc9 0x1cec33e466591de 0x253617a894b8e72 0x424a7c4cd0f91) (w 0x1b1a4a8c11d0242 0x255636c89538e8e 0x19ba4abc61d0ce9 0x256e31989598e76)) (q (w 0x21024abc9570d9d 0x424a8c7e312a2 0x46c08f87ef8fde 0x1cda08dc9510246) (w 0x1fcc008411f92a6 0x1f8e3f1801092a3 0x181a4aec331076d 0x251417a495f8e96))) (q (q (w 0x133c269887692c3 0x2044263881492c7 0x1f1426a886492cb 0x135c26987c692cf) (w 0x1d1c330496792ce 0x25ae46f85ec92d3 0xa1c4b6c9690cf5 0x25c611d82ca92df)) (q (w 0x18e4143861d0ccd 0x25d639686bc92e7 0x1d1c35c49778c6a 0x18d24bdc72712f3) (w 0x187c38b497d8c32 0x19ea342c6850b2e 0x25fe17a871791f2 0x22123efc7df0021)))) (q (q (q (w 0x20e24c0c8290552 0x260e416882908aa 0x1ce24c2c9790db1 0x187431c49878e76) (w 0x188433682ca8c3b 0xaa444f49898cf6 0x1cd431f498b905a 0x65a4c6c1890cd6)) (q (w 0x1a2418147eb8fd6 0x62430b8646931f 0xc0c13389068c2f 0x191e053848684cf) (w 0x241e26a84c70f95 0x111a4c8c90109c1 0x7ac2b249938806 0x2656054801083d7))) (q (q (w 0x13824cbc4f10ac1 0x1d1c3534999898e 0x1b224cec6d91337 0x1aee35d899f8e76) (w 0x18da4d0c3250779 0x14cc43e46379292 0x135440849a39102 0x14404349a58f7a)) (q (w 0x1ef24d3c3bd076e 0x1f1a4d4c80f09ae 0x134443b494f929e 0x12124a7c94f09aa) (w 0x134444949ab86f2 0x147c28449ad8fae 0x1f5c26b8874935f 0x1f5c26a88849363)))))) (q (q (q (q (q (w 0x236e46d81469367 0x2636453898d0569 0x424dac7db0021 0x132c3e347e78fce) (w 0x1f3a483c90710f2 0x1f424dbc8970996 0x26ee3ea89b989d2 0x22744dec4e91131)) (q (w 0x2e24dfc9bb0996 0x132c3dd40b984de 0x15fc2b147f38fe6 0x111a2b1c36d03ca) (w 0x5fc0d949c187f2 0x7240e685a08367 0x1d3e371874e9387 0x186c38846398c72))) (q (q (w 0x204422a8820938b 0x1c063a38700938f 0xcd41de49c98e4e 0xb0c0c982c09397) (w 0xb0e396871c8583 0x1d1c38c471d8ce2 0x273e0e78238939b 0x180c4e8c94b05e5)) (q (w 0x2756380873693a7 0x1cec33149d78aa2 0x250438c49d98e36 0x250648287268e33) (w 0x276e07180df0021 0x17fc394c9870e51 0x19ec17949dd8bd6 0x26264c482f293bf)))) (q (q (q (w 0x18f44f0c7330c11 0x1f5a4f1c1890006 0x1cec38d49e58b8e 0x182c30480028e37) (w 0x182e4c3870e8c13 0x1802387c02f0779 0x171c2d849e78b8a 0xa1c48885ee93d3)) (q (w 0xa9c15487969223 0xbcc49982cc93d7 0x27be154880893db 0x27c601380a30021) (w 0x181230fc61f0ced 0x171c30149f38ad6 0x13d60c284f493eb 0x15a24fbc9050e6d))) (q (q (w 0x18024fcc05300aa 0x147c2f749fb8ad6 0x186e30d868093fb 0x27fe26484cb0f89) (w 0x27fc43484d70f95 0x2806496837713ff 0x1e2a30dc61b0e21 0x1efa501c7790996)) (q (w 0x16ca502c82d0996 0x1fcc0084a078486 0xbcc4b682848fe7 0x205426587bc92db) (w 0x226426587d09413 0x1c1638987049417 0x1c0a506c2430595 0x109420647038e76))))) (q (q (q (q (w 0x28462748556941f 0x145a509c61f0591 0x15ac2cc45178332 0x1ace39986b2942b) (w 0x1ccc34e4a178d12 0xc0c1b286890d3b 0x20404289b49433 0x28761bb848c9437)) (q (w 0x207250fc45b0bdd 0x15b43024a21917e 0x28964bc870c9447 0x112a513c56d0b29) (w 0x108c2724a29864a 0x111c516c30b1457 0x10042464a2f9452 0x28ce39686f09463))) (q (q (w 0xeea51ac331077d 0xc94185404d809a 0x28e6257830a946f 0xeea51dc4af0909) (w 0xc941db4a3d810a 0x23f647e86a6947f 0x1512520c397090d 0x290e2cc859f03a2)) (q (w 0x1112522c3330899 0x108c185444588fa 0x17e413985dc948f 0x12b451c4a498be2) (w 0x292e0a983ba9473 0xafa526c51d0bf1 0x7542a14a4f84d6 0x1812528c5f10bea)))) (q (q (q (w 0x1c142aa49d793ae 0x295639b860494a7 0x278434446218c42 0x278a4f0c3030006) (w 0x224a52bc23d0482 0x4252cc875099e 0x133c413418b8316 0x13344324a5b9056)) (q (w 0x1d8a4b1c96310ce 0x204252ec76509a6 0x21c252fc80f09a6 0xb2a530c88109a6) (w 0x13344094a638c3e 0x13343c44a659022 0xa9c3be4a678f0e 0x29ae1428a699012))) (q (q (w 0x29b640784c91029 0x12fa537c96109bd 0x1c5225ec4bd0612 0x100422344bf8dc6) (w 0x29ce21485ba94e3 0xeda53ac3fb090e 0xc644078a7786ee 0x29e618684f11032)) (q (w 0x29ee2f881d50be9 0x10841ca81ff1211 0x180c30282af0562 0x1cdc17981310266) (w 0x12321cac67b0c56 0x1cec319462b9482 0xb2c4ad81449483 0x29fe2e3890a94fb))))))) (q (q (q (q (q (q (w 0x1d22540c90109bd 0x181c2398a83933e 0x2a1e2628495150b 0x2a261ac835f13c1) (w 0x16ea1cac0fd0729 0x256c1664a8b89e2 0x121402a8380951b 0x25f40a34381890e)) (q (w 0x25ac1794a8f850a 0x2a461ce858292d7 0x11cc549c6210d8d 0x2a5e2b68550952b) (w 0x138a54cc5330b41 0x1b2254dc43d130a 0x11dc4688a419482 0xf844f04a9d821e))) (q (q (w 0x148c0d04a9f87d2 0x181a550c50b0a0a 0x2a963898aa38e9a 0x192c5508aa78de6) (w 0x33c00186130dae 0x3241af831909ae 0x642908a9f087e 0x1aa428585050762)) (q (w 0x1cb438986bd0de2 0xc6426b874b0e9a 0x1682554c35906be 0x17bc1108aab8a3a) (w 0x11da556c2b305ee 0x2a42557c35d01fa 0x2a462d085990412 0x138a479c8f30d9d)))) (q (q (q (w 0x19c1e5814511de 0x2ace07d81429563 0x2ad618583f506fd 0x11da55bc3310899) (w 0x1540264ab9892a 0x181c31c8144809b 0x185433c86a48c73 0x1b8255dc00306ce)) (q (w 0xf542c844bf897e 0x15f42a34abd8a42 0x2afe2ec85d5032e 0x2b062e2823b0b7d) (w 0x50a561c0b70f39 0x25f414248f591ea 0x2b162be819692fb 0x17d453d8a5104d6))) (q (q (w 0x1af447284de958f 0x2b261e4859091cb 0x138a565c5370a29 0x12545404acd878a) (w 0x1ba42778504959f 0x2b4e08788f495a3 0x1d3e303874f0d81 0x1b6c26f4ad5887a)) (q (w 0x17fc56bc7390e76 0x1d243034ad9892a 0x2b762538a8095b7 0x2b7e3de8ad31015) (w 0x1d6a570c5c515b1 0x12fc2c84ae3811a 0x1cec3a444bf89be 0x17fc572c6070e72))))) (q (q (q (q (w 0x2ba62e2849515cf 0x137a349c6930605 0x2bae3a386d9092a 0x1802576c0f50285) (w 0x2bc63a38aef8e6e 0x2bce40a89c715c1 0x65c2c281a91595 0x144c01885149597)) (q (w 0x17645658191157e 0x2bd618484f10b76 0xb8c3de84d115bd 0x2b7e22380bb01ca) (w 0x147c57bcaa70a09 0x294257dc81d15f3 0x17d2562ca7b158a 0x3bc15f4afd9236))) (q (q (w 0x2bf41288ac495ff 0x16fc22380a51603 0x13145744b038baa 0x139440a4ae98ad6) (w 0x2ba62148ae9160b 0xbcc583c94b0c09 0x2bee57d88189613 0x27bc547805f0775)) (q (w 0x2ec40487bd09a2 0x1bb637685049617 0x44585807d0775 0x16fc11d8447014a) (w 0x2b7c581882115d2 0x2b3a56fc8130fb6 0x3440a34ae9938e 0x164455287109607)))) (q (q (q (w 0x2b7c19e83b6954b 0x2c2e2678ace95bf 0x17c2586c4951321 0x1bc4587c5050a3a) (w 0x2c46303874b0e5a 0x1f6c2ea8ac70b7d 0x147c1e486ec9627 0x1b0637186c08ddb)) (q (w 0x1d1256ac0d115a9 0x133c310c6070c42 0x24c258ac56b092a 0x12743ce4b1783de) (w 0x188458dc15f1633 0x133c2b58ad50f7a 0x2064404880f0632 0x181c5788744963b))) (q (q (w 0x15ac58fc5c515e3 0x2c86409880f099e 0x1ef43a8810f14c5 0x202c531c2eb0c0e) (w 0x8ec592c2551647 0x2c745908b278b7e 0x204458a8815099e 0x2b7c407833b0886)) (q (w 0x139c57b4b219026 0x12743a383949653 0x181c3de879d0e8a 0x1f64406816302d2) (w 0xe5640784cf102e 0x123c24e8ac30859 0x116c1ca877c9587 0x20544108b2108b2)))))) (q (q (q (q (q (w 0x110c4088b13162a 0x204c56f880f0676 0x96c00581f095bf 0xb3c30f87509627) (w 0x178c2824b158c0e 0x1cb439b86f10bfe 0x2c863a2874b0e8e 0x2cae16589f70c09)) (q (w 0x2a4008812b1016 0x16fc3ed80f50476 0x1234242848f0852 0x4256fc56b15be) (w 0x111c19d80a506f6 0x15ac5704b2d8886 0x2cc6487881c965f 0x2bc2599c73b15b5))) (q (q (w 0x16ec2e2856b14ca 0x26542434b358ab2 0x10a45968b3506fa 0x15643ed85bb0b86) (w 0x235c1794adf95be 0x19a63438668966b 0x2cde30382850ea2 0x21a59cc0c50556)) (q (w 0xbc2234b3b82da 0xc341db4b3d8886 0x2d0621484e4967f 0x2c9c2148b2f1609) (w 0x2b7c4098b3d14ca 0xeec01583b6965f 0x2d1648084dc9687 0x2b3c40a8b431639)))) (q (q (q (w 0x2cf44088a65165e 0x2c0258ecadf1026 0x17d2597c5d50fb6 0x1df42df8b2f0572) (w 0x1c4e384570baa 0x2cbe56f8b3d1022 0x11643be8b430729 0xe562ea882108b6)) (q (w 0x123c590cb210c0d 0xc64580882109ca 0x16fc2738b43101e 0x15ac3ed83950b76) (w 0x2b7c59e8811000e 0x2c0659788151032 0x20545808395164d 0x20445328b1d165e))) (q (q (w 0xe564098adf167a 0x29141998027077d 0x27bc0688b369603 0x96c40482e70f7a) (w 0x2994592823b0fb6 0x8ec59e88211022 0x16ec2e185d90baa 0x1c40983950ab2)) (q (w 0x15ac310439595be 0x204440a84c7163b 0x121424784ad167a 0x2bc2592c39515be) (w 0x16ec2e28b3d14be 0xe54592855906ee 0x7c21cacadf0ad6 0xa244044adf85b6))))) (q (q (q (q (w 0x145414d81b0964b 0x2c9214dc4f1157e 0x14dc28a82990332 0x198c14d81910b0a) (w 0x2ec30087390e76 0x2bd4184856b088e 0x170c11d85c50fb6 0xa6e1ca84f10b76)) (q (w 0xa6c53284e515e5 0x1754214856b1026 0xa6e1ca84f10b76 0x29d424280551329) (w 0x16ec2e184290536 0x1f6c1ca84f115ea 0x2cf419d84428537 0x198e1e484e0872b))) (q (q (w 0x16ec39cc5c515cd 0x294457c8820932b 0x206440e83b7061a 0x2bce1868442957f) (w 0x203c52888210dda 0x2afe40c881d157e 0x2bd61db8b430679 0xc643768a511041)) (q (w 0x2afc4088af5101e 0x512376c819103a 0x43c1ed84e111de 0x1f403887bd0eb6) (w 0xeec5a1805f0022 0x2afe40584c50fb6 0x139c26285b70dd9 0x1bb439c85be8ddb)))) (q (q (q (w 0x15ec1cc856b132a 0xa6c1858495098a 0x13c58b81f08ddb 0xe743768b04932b) (w 0x1392376c29b0616 0x2c961858af9873a 0x204a56fc05315bd 0xe741cc86ed090a)) (q (w 0x2c4a376c29b0616 0x145401881a7162e 0x65c2ef853b0a26 0x16ec2e1856904e2) (w 0xe642bf86ed09e2 0xa6e3ed829b0616 0x1bb62b5873914a1 0x43c23a895509c1))) (q (q (w 0xb8c175880b0f7a 0x24ec2ff4739898a 0x24ec30249558b8a 0x131424a86ec9277) (w 0xf6c59084be9627 0x1c42b4875b09ce 0x101455f801103de 0xeec5a18af5061a)) (q (w 0x13142b587db076e 0xa6c40c851f092a 0x1c4c36f84e0957f 0x203c1e485910e22) (w 0x147c262856b157e 0x2c4c24a88191042 0x10e236fc81d102a 0xf2418c8591144a)))))))) (q (q (q (q (q (q (q (w 0x289457a880e944b 0x1df422b8b0a944b 0x2b1457a82bb101e 0x2afe40887db0bea) (w 0xc6421c8aeb0d71 0x2afc4e38af5101e 0xc2c1fb84251022 0xa6c1ef86df0af6)) (q (w 0x1b7e40a84c51032 0x1b6456389c709bd 0x125423986c70e8e 0xc2c1fb84250b7a) (w 0x1b7c1ab85590732 0xa6c1ef87db098a 0x129c37646df902a 0x14c0f881230f3a))) (q (q (w 0x131c3ed85b50ad2 0xe642bf839d0912 0x20441fd830b0af6 0xa6c36f88130802) (w 0x3440a146ed902a 0x15ec3768a50957f 0x1b7c40983fb0616 0x147c51246ed8536)) (q (w 0x20743768821138e 0xc2c26383990af6 0x204c20083fb1022 0xf7c2b588150dbe) (w 0x2c9236fc8190536 0x5ac58c46ed87ee 0x1b9c3998688944b 0x2be436f46898606)))) (q (q (q (w 0x2b1e1ab8a94958b 0x2bae3ce8569093a 0xa6c36f8ac51459 0x2b1628f85048dbf) (w 0x17e2585c28b0be9 0x2c4e29d85150396 0x16f42fa82d51235 0x1ce458981970bae)) (q (w 0x15fc0cb4b198fb6 0x2c8621285d70616 0x2c9e2788b130bea 0x1452597c1f10ad1) (w 0x2b625a3c53b034e 0x2b1c2b44ad9898a 0x2b1e1848585040e 0x15fc2b48adf0911))) (q (q (w 0xfec1858399073a 0x1a341814adf89e2 0x13c45898b208d1b 0x2d263ed829b0dbe) (w 0x15a440783c91631 0x102c1cc857f12ba 0x1b7c27883df0616 0xa6c056849508d6)) (q (w 0x12545a485bd158e 0x13c41ef856b098a 0x2b1e14d881d0dbe 0xb44106813915d5) (w 0x109c21182d705aa 0x9ac205825b032e 0x2c842de80ad0516 0x1bb45898b2714ca))))) (q (q (q (q (w 0x15ac2358ac7102a 0xa6c36f84f107be 0x6a400842d18fb6 0x122429d80530a2a) (w 0xe641ce8b210ad2 0x101c56f830b0b7a 0x1f6c168881307f6 0xb4636f84f10536)) (q (w 0x137a563c5c515b1 0xf245a24ad98db2 0x102c4ae880f15d7 0x11ac56385bd015a) (w 0x2b1e24a84f1098a 0x164458cc60b0bfd 0x93c19b81b09643 0x151c0cb85130a2a))) (q (q (w 0x1ce416a825a964f 0x2c5c12d47398fb6 0x64c39c4b45834e 0xf244aa85bd164e) (w 0x271c202895d101e 0x15fc2b48495158e 0x15ac3ed830b0732 0x1b7c278829b07be)) (q (w 0x1ce626282d1103a 0xc4008837b0671 0x151c2b485130a2a 0x6c24aac191040e) (w 0x144c28a824f066a 0x2d12563c547032e 0x13c42898515066a 0xc419c4b278326)))) (q (q (q (w 0x2d262898b458a2a 0xcd428d4b4b8a3a 0xdec00881a9169b 0x2d3e4ca83ba8353) (w 0x2c9c0e6851b066a 0x2b1c0d484f10ad2 0x1afc21c41a989e2 0x146c388830d0e26)) (q (w 0x14742a381cd0b22 0x6a440783c91692 0x20444e385bd12aa 0x1ce41ff83f7084a) (w 0xa6c1ef856b0fb6 0xb4440e86df09e2 0x245428d41a9898a 0x2d0c5a546bf8a26))) (q (q (w 0x14c2e280110bd2 0x100456f84890b7a 0xe642b4839d080e 0x1c9c27883fb0616) (w 0x131c21c86b90e8e 0x204c2008811138e 0xa6c1ef87db0352 0xb4435f830d1042)) (q (w 0x19ba0d4c6df09e2 0x1c46166866f9666 0x2052376c6ed0535 0x161239cc1a9164a) (w 0x1ce418483ff12aa 0x2054376829b0fb6 0xb4436f84f10352 0xb4629985f08353)))))) (q (q (q (q (q (w 0x441bd8b4f0ad1 0xa41de46ed89e2 0x245619a851b0e73 0x2cba376c4f10dda) (w 0x6c428d495586fe 0x9444aa80050672 0x2d2429b8197049e 0x1f6c376495589e2)) (q (w 0x10942de89550afa 0xc2c1ff83fb07ee 0x1f6c0d4857d0af6 0x6a636f84f10536) (w 0x1ef214dc4c5159d 0x17c03c86df91ee 0x13841ed83bb0eb6 0x181c3a287470db2))) (q (q (w 0x2ec1b684c5092a 0xc2c1ca881d088e 0x1344f8844680f3 0xdc41ca87db0776) (w 0xc2c03c88130c56 0x204c26888f680f3 0x17c0a984af0f7a 0x2ec1b683bb09ca)) (q (w 0x1e440a8447072a 0xc3422440798616 0x1d1c36c89988893 0xdb457a46ed8e8a) (w 0x2a24065843e92ab 0x13bc285819f153e 0xc0c34886d70dd2 0x2304229844f06be)))) (q (q (q (w 0x1af437886a909ba 0x1d1c39687130db2 0x131c3a2874b0e9a 0x203c30383c90632) (w 0x205c3ec880d12aa 0x207418583850a92 0x204426388091032 0x1bb430340cb892a)) (q (w 0x123c57a880f0792 0x32c4098371090a 0x204440e830b098e 0x1bb64aa830a8197) (w 0x29444ccc5c50c05 0x27c63a287470e6e 0x34421f84710285 0x1ef458d8602958f))) (q (q (w 0xeac52885c5158e 0x1d143a387370632 0x1af43a886870c76 0x1c4c354874b0e5a) (w 0x18ee40c86070e9a 0xf344f88a250eb5 0x204440e86070c76 0x1bb452f880f1012)) (q (w 0x1e42d280cb102a 0x17fc2e28a508c77 0x157c27385050b12 0xc64272848f072e) (w 0x1bc43a287470e6e 0x2064303874b0e5a 0x28ea35ec1a9103a 0x289640989f186e2))))) (q (q (q (q (w 0x169406588150c76 0x142a065c0790616 0x192c2778aa10032 0xc0c34886d70dd2) (w 0x13741d88453089e 0x1c4c36c86f10d52 0x1d2c3a687470e5a 0x205c3ec880d0e8a)) (q (w 0x18ee1e48319098e 0x184c29086d715a1 0xfa400b8003153e 0xec421c843d06be) (w 0x1bd435386b91182 0x1b8436c86e30e8e 0xf2418c84c709ba 0x18ec4aa880e8d4f))) (q (q (w 0x15242d284950c0e 0x9e440c881d070a 0x181a35cc811098e 0x123c57a880f0c76) (w 0x1ae44098371090a 0xe142a485a5098e 0x207403c88110616 0x18ee06582791032)) (q (w 0x1ae61e6816b0eb5 0x170c1d584e71551 0x298c389823b0d52 0x181c3de880b0e9a) (w 0x203417582e30d7a 0x9e418588170fb2 0x203c18c8a5f0196 0x204431d88150dda)))) (q (q (q (w 0x289440c881d00f2 0x1e6185863b102a 0x11da065c4e70a09 0x2bcc282463b821e) (w 0x181c3a5872d0de2 0xc2c1b6855f09ce 0x208428f84c50352 0x6542ef46a9902a)) (q (w 0x4a405481f10b7e 0x204c31580530022 0xdb458085650d52 0x1aa618581a90fb6) (w 0xc44348c6910605 0x139c32285050dae 0x17440e085bb0312 0x17bc2cb85c50b9e))) (q (q (w 0x1cbc37a871511d6 0x13742bb86e10dc6 0x12fe1e4851f097e 0x207440c86a90729) (w 0x276c22346a980f2 0x181a35ec7db0f7a 0x28ec40946e189a2 0x1c4c3a686bd0dc2)) (q (w 0xc3402785050de6 0x15941db83bb09ce 0x207428f836d0abe 0x139c2dd46bd9032) (w 0x170c13885de8dc3 0x23ec2f746f38b76 0x1aa435e83948deb 0x1e4410830b0352))))))) (q (q (q (q (q (q (w 0x203c18c8af68d53 0x208428f84cd0dda 0x1bcc2738819103a 0x1af6354881100f2) (w 0x203c52f89c7097d 0x123c2578af5102a 0x1af44098371090a 0x205c3ec880d0d52)) (q (w 0x207418583851032 0xbca03cc0791042 0x239c2f444bf8566 0x26542eb85be8d53) (w 0x167c29f8201032e 0x15941dd8b430b32 0x6fc29846bd86da 0x7c2389c5050a16))) (q (q (w 0x158416a83750402 0xc6459485c30abe 0x167c28e83951022 0x1af440784cf0b32) (w 0xc2c40c81a90fb6 0x35c3be46bd80f2 0x290a38ac465088e 0x1af635e80790352)) (q (w 0x19c1d7899d09c1 0x8042cf472f8796 0x18ac16c805303e2 0x1d161b885650fb6) (w 0x204a3a6ca170605 0xc2c03c86bd0e8a 0xa6457e40798352 0x2cb4008856503de)))) (q (q (q (w 0x1f6c2238b3d014a 0x1d162ea8a508d7b 0x1b1c142843308e5 0xbdc33d87470cc2) (w 0x17d4150828b1012 0x2bd41108357159e 0x1d1411d85d50b3e 0x6a42358a651022)) (q (w 0xb244054661892a 0x239e11d81d905aa 0x141447dc51d0b31 0x1d2c39686f1132b) (w 0x198440783190c0e 0x299440c88110e8a 0x1b3a330c1a908d6 0x198440a46cf8dc6))) (q (q (w 0x3f431881428cc3 0x19ec3de874701a2 0x88415f82f702c6 0x139425b859f0f3a) (w 0x9ac14588090542 0x19845288a7b0bea 0x11ac35e881114ca 0x16fc2dd84e70352)) (q (w 0x1232145c0790baa 0x4457e86318256 0x17d40528293165a 0x2bf2330c447167a) (w 0x123416a80a91616 0xb9c3de46bd8aca 0x2c423a2c80b0de3 0xddc407831914be))))) (q (q (q (q (w 0x1f6c33088110d7a 0x6a414588131032 0x17542dd84e70b7e 0x233c363428b80f2) (w 0x1af606882848cc3 0x1b1e59e8b2d0abd 0x7c4100859f1661 0x157c2b0837b05aa)) (q (w 0x1d2e40c88210fb6 0x1a9e24a85750d4d 0x1a9c467ca431039 0x271c3a5880f15c2) (w 0x20342db86c71022 0x169440b87db0fb2 0x206414581a90a92 0x290c57d45b78b8a))) (q (q (w 0x2084221830d0d4f 0x290c59888188d8f 0x20840d486c7138e 0x170c27385c50516) (w 0x23f447545b78b6e 0x271c18c88cf1182 0xddc40783951022 0x16dc409848506ae)) (q (w 0x206414588210352 0x16de03c84290b8a 0x2c12363c2b312d5 0x16de03c84290b6e) (w 0x28244098155090d 0x111c58284d9098a 0x29944898a5e8e97 0x10a42db874b8e96)))) (q (q (q (w 0xb8c59145b780f2 0x1d12467cb391012 0x10b23a2c0fd020a 0x1e7425b80b7816e) (w 0xd5c56184770e8a 0x19dc36488e70aca 0x1d443a486870e76 0x8ec46786070efa)) (q (w 0x16dc41080790b7e 0x2052216c1a90516 0x2044145842d15d2 0x19be33782ca885b) (w 0x159433bc04f0775 0x29459680110d0f 0x10b42238b3d072a 0x16dc2df81a90fb6))) (q (q (w 0x208418c86a6885b 0x96a353c8111032 0x4b40f882eb032a 0x123416a80530152) (w 0x244c1bb84b30aca 0x203c1ca86a685ab 0x1f6c216881305aa 0x16fc14580790352)) (q (w 0x10b62db85bb09ce 0x2622353c39514bd 0x27bc25b879d0e8a 0xb9c175874b1016) (w 0x131426888150f7a 0x10b435382d51026 0x1f6c2db85bf0476 0xa2c41080790352)))))) (q (q (q (q (q (w 0xa2e540881480f3 0x15842af805706fd 0x2064562881c85ab 0x16de2478990885b) (w 0x1a9e3038a8308e9 0x2302364c3190755 0x80c0f847498632 0x2d042dd42d385a6)) (q (w 0x233e1cb84e48e97 0x13c42af874b0616 0x202a3a5c1a900f2 0x29d407a82db059e) (w 0x17a2167c23b03b2 0x20845a489c70a3a 0x1cb433882ce91fb 0x4459e88fd0e56))) (q (q (w 0x17143ed8a750152 0xdfc2dd85d50b86 0xb3e40a830900ae 0x19b43a387370c05) (w 0x110a336c49511ce 0x19b440946718662 0x265c16783770cdb 0x157c2dd85c30b8a)) (q (w 0x205403c81a909e2 0xdc433642cf8e96 0x1d2c40a82cf0616 0x170c2af85bb0b8a) (w 0x6a403c899709e2 0xb3e299859880f3 0x1e2336c0670289 0x27c05c472b945a)))) (q (q (q (w 0x13ce0c284f28173 0x13da0d8c17f0361 0x6040f844f7830a 0x7ce0c081f283e3) (w 0x97a0dac17f0369 0x60c12e425f8306 0x96e0c1825a84bb 0x286a3a3c1831235)) (q (w 0x60c169474b80fa 0x7860bc81e085a7 0xc8a296c4fb0a59 0xbec1b4432385f2) (w 0xd9e17d836686d3 0x14ba1b2c2fb06c9 0x13ec298452f89f6 0x174e27f85d28a63))) (q (q (w 0x922126c17b0499 0x5dc0d0424982f6 0x15e627e85788343 0xfba1f9c2fd07e5) (w 0xbf41f843ef85fa 0x77e0bc81de87e3 0xc820d1c1770345 0x5f4276432185f2)) (q (w 0x13ae0be84ea89db 0x2702277c17d09dd 0x134446847db81ae 0x239e2628ab891a3) (w 0x92a47ec4cb1251 0x20144c6424b82f6 0x262625b84e49237 0x2a6a4c6c2fb1575))))) (q (q (q (q (w 0xbec54449c1898e 0x27be26b8ab093b7 0x2bb247fc4cb11fd 0x245654a178996) (w 0x184e30980029437 0xa30ac6150005 0x183c001460d8c1a 0xe30880028c1f)) (q (w 0x622308c63d0311 0x19040c4463d8c7e 0x190632181888c7f 0x71a0c4c6450311) (w 0x1a2c18141c78c9a 0xc0e34783028c87 0x181a1a6c69b0699 0x1cec31646078ea2))) (q (q (w 0x71e39681c68c5b 0x18ba1a6c72d0699 0x1ccc373462f8dc6 0x193639986948c8b) (w 0x1a7a327c7330c9d 0x1cd4306468b8e6a 0x18f639a863c8c1b 0x183a321c7350c85)) (q (w 0x1c9431f460f8e4a 0x1a36392868c8c7f 0x1ac2324c70b0c91 0x1c2c001468f8e16) (w 0x190638586408007 0x1a8a181c70b0605 0x1b5c30946958dae 0x1a4636b86908c27)))) (q (q (q (w 0x197a32ac6790ca9 0x19e430a465f8cf2 0x5fe0bf80108c2b 0x420c7c18f0021) (w 0x5d40084185830a 0x6060c0801082eb 0x420c1c1830021 0x1eec008418d831a)) (q (w 0x1a6e3fb80108cf3 0x4234fc8030021 0x201c00846a38ffe 0x463fd80108d63) (w 0x65a004c009032d 0x3c0cb400d801a 0x65e17f84ec801f 0x13ba275c2ff09d5))) (q (q (w 0x13e40cb44ed85fe 0x13ae27c84ea832f 0x2afa276c4f909d9 0x134454e44ef89aa) (w 0x1b8e26a8ad48daf 0x17c44108a430859 0x257c51985050a3a 0x20640d485bd09ce)) (q (w 0x16d4467855e885b 0x1e439581a9085a 0x11642288690885b 0x203c18c842c8dcf) (w 0x204420586ed015a 0xc2440c807914ca 0x1d14353442d8e56 0x1c2e24784b90f3a))))))))) (q (q (q (q (q (q (q (q (w 0x1cac1ef872589ca 0x13c4da472d80f2 0x1d2c1dd404f8776 0x203c3de836d0e67) (w 0x101439684cf09a2 0x204c216872b00f2 0x10fc09e83b2885b 0x267c4ba894908f6)) (q (w 0x1cb656d895f1546 0x3d416c87111015 0x1594257848903b2 0x10043768a5f06e2) (w 0xc2403c81a9085a 0x6bc12d442d8e56 0x1cd64678a2c8e57 0x6a4278855f00f2))) (q (q (w 0xcdc205442d885a 0x1b2239dc0ad0306 0x15b42c846c986ba 0x6442a285a08ea3) (w 0x290c2a2c5830412 0x1fde08282ca8f77 0x16ea147c28f0e8d 0x2d043fdc42d09e6)) (q (w 0x1ffe1858a2b0616 0x200e00680090305 0x12e423a81050f39 0xd745424807891e) (w 0x1cce39987bc944b 0x1c9426784d1101e 0xe5c1ef85bd015a 0x10b43ff84f309ca)))) (q (q (q (w 0x102c05685bc8e4b 0x204c39287fa9457 0x1fee1ce859e8e4b 0x1ef405d80d914d5) (w 0x23e453284d1088e 0x1fdc40582551012 0x1d0c39b86690c3e 0x13cc2e1823b1026)) (q (w 0x12e43ce8603085a 0x1ffc39285c5091e 0x123c3014a2d89ca 0xf7c38588129477) (w 0x298e46b82f48e17 0x204c38584d10de1 0x203c20287328de3 0x201c2678a6509a2))) (q (q (w 0x202c51d873712a6 0xf7c40983970de2 0x28b42e287ff09ca 0x184c32e46f18e4a) (w 0x1c9625784e48e17 0x1cce2f6897b0875 0x2bd2403c0fb0595 0x1c94378497b86d6)) (q (w 0x108c53946f18ffe 0x16f421285c28fff 0xecc31b8144945b 0x1b3c3a284768c6f) (w 0x1ef2535c35d11e2 0xb9c02f8a73828a 0x1fdc1ab880b0776 0x1874367895908ee))))) (q (q (q (q (w 0x2a0e3a288f115b6 0xedc542c0510705 0x2a0c4074a89877a 0x206c409848f14d6) (w 0x203a535c5bf0476 0x2a0e2678a650ce2 0x10a4409879d14d6 0x29ae25684b70846)) (q (w 0x16642d082090b05 0x2a5c3828aa28b07 0x139254dc81b103a 0x10b4378830b14d6) (w 0x33c064861494d7 0x11da54fc147153b 0x12740828605023e 0x2aa62ea82d09543))) (q (q (w 0x2ab2558c49d155d 0x1b8255cc77d08b6 0x27142ca46e187be 0x1d6c45f873f079a) (w 0x2aba39fc1650c0a 0x15b439f87bd1526 0x1cfe25c879d091e 0x1d1423b8a630da1)) (q (w 0x1cfc40e859f0442 0x123c1ce84b90f3a 0x206c53584e506ba 0x18e43de442d885a) (w 0x1e7402f81530e8a 0x13941cb84b90776 0x1cfe38b82f68c73 0x203a531cb0705e9)))) (q (q (q (w 0x10b6535842d0c72 0x170a31cc6b90f39 0x182c3004a9389ce 0x29a6534873e955f) (w 0x17ba490c3df1241 0x88428e82f711be 0x1ada46fc59f0b32 0x244da4abb8c2a)) (q (w 0x16fa55fc00d001e 0x2b1e11d8ac387be 0x2b2e28e81990a31 0x25fa567c67b05e9) (w 0x76c4844ad19442 0x18862b6862095ab 0xb3256fc81b103a 0x14cc54849f793ee))) (q (q (w 0x15ac1108a6295c3 0x14cc2cc8ae98b42 0x113419b89b495db 0x204a0a4c149024a) (w 0x10b6535842d0e4a 0x121a392c16515a1 0x10142264ad187be 0xcc41de874b01be)) (q (w 0x133c268880f0f7a 0x1d2a226c81314ca 0xdac1dd8485080e 0x26a2579c9a514be) (w 0x12141b9836b0292 0x12bc57984010c56 0x1bc4535842d089a 0x10b61f689da8293)))))) (q (q (q (q (q (w 0x1136267847508ee 0x23d2378c30d0755 0x2b943014a6b8176 0x2bde2e3848f15e7) (w 0x1cc257ec149103e 0xaac588c5eb166a 0x364072877d1012 0x299426884470f7a)) (q (w 0x12b4409842315fa 0xc2c0a4881f0b8e 0x39640c881d0a3e 0x17fa57ecafd1041) (w 0x15ac1598b1b93a2 0x1ef40b18a430efa 0x123c0728afd09a2 0x20842e384ad1026))) (q (q (w 0x3961858149103e 0x1cca541ca831025 0x23d43de4733818a 0x2a0c57e4b2382a2) (w 0xc2c256842301ca 0x15b41ae8a9481cb 0xbcc33084749507 0xa843ce83e70e8a)) (q (w 0x2ec3a28b228cc3 0x1e743308811088e 0x10a4211848f0bea 0xc2c2568813096e) (w 0x3960728149103e 0x167a330c71705e5 0x88430287178ad6 0x1d1656d897f130e)))) (q (q (q (w 0x134422381510f79 0x204c21180e514ca 0xeca072c30b095a 0x23643a14afd9292) (w 0x1419e83bc91b3 0x16ac23a4b2380a2 0x180a593c6030fee 0xb8c4054b298b56)) (q (w 0x2cbe2b5855e965b 0x171c24e894d0c05 0x2cce0a187bc9663 0x110a072c0e509c9) (w 0x81c2c246f18de2 0x157c5a5c5691683 0x235c25f877c969f 0x180c45f874302da))) (q (q (w 0x2d462e3849d1662 0x10ea5a9c0bb0895 0xaac3994b55818a 0x2d5e34886fc8e67) (w 0x2d662bc86910e11 0x26d25adc067028d 0x272454b4b5d80a2 0x23ae2e384e911d6)) (q (w 0x111c59e80a31369 0x121424380551393 0x26d25b0c3f516bf 0x120e241804d1686) (w 0x25aa5b1c1510895 0x15d44844b658b8e 0x4944da4b678aee 0x187c3fb4b69824e))))) (q (q (q (q (w 0x2db606188f696d7 0x1a6630a86990641 0x111a5a7c377169d 0x17142fa4b6f87be) (w 0x111a5b9c2a116e3 0x17145904295852a 0x12740828b269643 0x1a1634282f4964f)) (q (w 0x2dd607e849d08e9 0xbd2598c2211661 0x1d341f84b778442 0xc8e00d832296f3) (w 0x14b25bdc06b13c1 0x2dfe2f48b7d838a 0x90c404490b9216 0x111a5c0c2eb1016))) (q (q (w 0xd5c2394b8381b2 0x13c41ef8b858abe 0x8d455f4b8780f2 0xeac34b83229713) (w 0x118426d8643075e 0x207c2e38ae68647 0x17fa34bc56b0352 0x22fc4974b8b8ada)) (q (w 0x11943ce877d02ce 0x22fe27084e3092e 0x2e3618683df0885 0x250c45f4b8f88e6) (w 0x22fe1e488f111f2 0x112c22180a7081d 0x51400b844c9723 0x1e743de80fd11ea)))) (q (q (q (w 0xf2c3ad816702c2 0x11363ec881709c2 0x144a383c7070af1 0x2e561958b938a6a) (w 0x1174232844d0ef9 0x250c367861d08c2 0x1136540882111e2 0x111a5cbc0dd0361)) (q (w 0x12542264b9982a2 0x2e6e1958512889b 0x22fe41088bf1039 0xfc25cec30505a9) (w 0xc0c3de81090d6a 0x267c1e08b8308ee 0x289456d899107be 0x2e7e406881706ba))) (q (q (w 0xfc25d0c4f11729 0xe8c54388e70136 0x1ad437484ed0a0a 0x13841e083030d22) (w 0x261c4a185ff0bc6 0x2b6c4788a33133e 0x15ac406881712be 0x206c0d48ba11032)) (q (w 0x1174232877d173e 0x2e7e40f846108aa 0x167a5d1c34f0b31 0x181c46b8b7796ee) (w 0x271c45f8b9f174b 0xbda226c821089a 0xcdc49348bf8442 0x13c45ce8b86973f))))))) (q (q (q (q (q (q (w 0x11345404b8788d6 0x2e7627886f2889b 0xc6c21e80170765 0x2ea6278855e974f) (w 0x1df2226c4950899 0x3742254bab82ce 0x5413f81a0975b 0xec428485ef037a)) (q (w 0xc0c1e28525069a 0x28cc40688170c92 0x171c300401591ba 0x5435a83f3037b) (w 0x2b6c4c3856b0946 0x25c20a88f10d56 0x257c4ba8439087a 0xe241d5434d8632))) (q (q (w 0x5c30a4649871a 0x2ebe1d883ab0086 0xfcc2e388fb0bd1 0xd3432480150d6a) (w 0x10e421e8415012e 0x23c44ba88dd0d56 0x1134410831912be 0x238a00ac9c71022)) (q (w 0x14d42c18b9d1242 0xfca1a6c305060e 0x23ee21c843d012e 0x6a440d85510746) (w 0x206440f8197069a 0x2dfc53f434d8ad6 0x1ba4359834d0b8e 0x190c348898f0df6)))) (q (q (q (w 0x205c1e283c1093e 0x20442268821101a 0x25d400a8587138e 0x2b6c381895f11ba) (w 0xfcc5d786b6802b 0xd3621c843d012e 0x250c4e3801509c5 0x2374485401591e2)) (q (w 0x242e32186fb12be 0x23ea00ac0151749 0xfec03c49218e9a 0x4642434b7f8616) (w 0x17a45be85ec974b 0x2ec632186fb16fb 0x240a5d9c3df0b75 0x5440e8bb58792))) (q (q (w 0x2741f74015938e 0x27225dbc5af0b5a 0x2ee6242848706fa 0x2eee2bd83710abd) (w 0x122420181211369 0x7f417a4bbd890a 0x205c15781890c02 0x10c1b44bbf8fb2)) (q (w 0x2efa1b4c3b10756 0x17a429385250d22 0x203440b8a7f0b8e 0x257c46e860711ae) (w 0x127c2518adb130e 0x185405e8baa94ff 0x1a4c0a2814300d2 0x1f644068817078a))))) (q (q (q (q (w 0x129c3ce849f0946 0x27bc3ad84e30026 0x15408e87bd136a 0x121424380f50232) (w 0x129c3ce848f0802 0xf2453f890a9757 0x128c4068817078a 0x207c27185c7093e)) (q (w 0x113440988211756 0x250c303891d002a 0xf24271490b91e2 0xd5c5cf8bbc94ff) (w 0x203440b88190646 0x11943be845d085e 0x100c4da4323891e 0xdf45dc8927173f))) (q (q (w 0x249c06d8bbc924f 0x206c1b4830d0896 0x1a8426d832309d2 0x117440688170d1a) (w 0x123c232877d08c2 0x129c3ce84a31026 0x23c416186ab176e 0x171c4c786b312be)) (q (w 0x10bc40688170946 0x2cca191c45d08c2 0x112a599c0bb01b2 0x15425d5c505061a) (w 0x525dcc3930712 0x2084485844d0646 0x242e2008b5e8647 0x544858323103d)))) (q (q (q (w 0x562268813091e 0x2dfa191c6170dfd 0x239421c4b5f86e2 0x2f0600a8a80977f) (w 0x2f0e51881210985 0x1e7256bcad70c05 0xc2c30484b301ee 0xec243862b00d6)) (q (w 0x26d43de80f50766 0x2cf45c18b33061a 0x203438a84470886 0x2f16232877d0fb2) (w 0x207c5e3c5c715e5 0x2f2e3a68bb69793 0xdf418283071785 0x2f125e1c40100f2))) (q (q (w 0x2ec2708147074a 0x1df45c187bd088e 0x17fc2b8898f08ca 0x1174230880d102e) (w 0x2b6c4c38607123a 0xcac47889430d56 0x8ec59b4bc58886 0x2cde2e285e50b7e)) (q (w 0x2f1427987ff0de5 0x20245e1881b166e 0x2cf405d80dd136a 0x10044858715088e) (w 0x271c00a84d91792 0x11943be844d1026 0x2aea00ac8211782 0x16b42d78bb7013a)))))) (q (q (q (q (q (w 0x142c01d85e3033e 0xc344da88090a0a 0x111c2218b3d01ba 0x11543ec880d0e2a) (w 0xee232877d08ba 0x28c2226c5c71715 0xc142c24b378242 0x2ea42b481a9040e)) (q (w 0xd3c28a4b8b89e2 0x129c26f4bc18a36 0x2f16091879d1787 0xb525e4c06913c1) (w 0x2f362788ba9072e 0xc2a5e7c3370895 0x19940a1432d865a 0x2f4633d82f68ccb))) (q (q (w 0x2f4e06d80d71369 0x103624480ab0819 0x2082582c0151609 0x2bde40f8b0515ee) (w 0x121c2df80f512e1 0x8a415882f097ab 0x18142b58b7697af 0x123c3a24b77930e)) (q (w 0x2f5c5b34bd9960a 0x181430185d10b9e 0x2b6c46b898717b7 0x123c5ec881d0c0e) (w 0x1f644068817160a 0x2bdc0a4833f1042 0x25fa00ac015102a 0x2c2054af78442)))) (q (q (q (w 0x33c4ed4b0586fe 0x2f7618c843897b3 0x2f625efc5e50c05 0x11d421f84730212) (w 0x28ee51d84e497b3 0x2f862e38adb130e 0x2e725f1c22905e1 0x16425f2cb8b08fa)) (q (w 0x2e421e1c3c30aea 0x160a5f3c3070656 0x2dba5f4c3050a6a 0xf7c2d84beb8176) (w 0x2fbe1ab848897db 0x2e925f8c0bb11ed 0x129c21c879d07be 0xc644af8a8112ea))) (q (q (w 0x17d415082f2974b 0x12d4259830a97e7 0x15a41ce8b4097eb 0x17142f94b418abe) (w 0x7825fcc2a117ef 0x7dc5fdc63f0ca2 0xbd402281c10546 0x235c16482cb05e6)) (q (w 0x90c56d860712b2 0xb9c175880b1012 0x1ef440f87d9102e 0x1a744c74bfd8a92) (w 0xc641c48bff86d2 0x10641e4874908a6 0xc44e181b08713 0x14cc289851505d6))))) (q (q (q (q (w 0x128c5ab852e8e93 0x138c0e1834b093e 0x250c2c8859509c2 0x2d5e55188f1138a) (w 0x20741e48c018ada 0x203440b85010e92 0x300e40d80150bc2 0xd5c602c5fd0aa1)) (q (w 0x4643598489176e 0x136c3ce898f174a 0x203440b84a7093e 0x257c16184e91026) (w 0xf041e28adb0e06 0x30142d64ba58e8a 0x121c24483df06ae 0x3016253879d0232))) (q (q (w 0x13841e48ba51039 0xb0c3818943180a 0x13a44af8adb11e2 0x1ef44098c031032) (w 0x129c49d4ba59036 0x129c0ae879c9277 0x20743a283cb0eb6 0x2e9440f47458792)) (q (w 0x2e965fe84f7102a 0x2e025fec0310361 0x2ff42894b8185ce 0x2b8440e4bfd8a2a) (w 0x235c5f94c038792 0x1714604c607180f 0x302e56d89870c06 0x23c44a1874509c1)))) (q (q (q (w 0x112a3a2c48f0f7a 0xa8417b4c0d8656 0x20543a28ba4981f 0xb442128a488e8b) (w 0xa445fe4ba58a66 0xa4628a8b130bf2 0x2e9424285590b31 0x304600a85330522)) (q (w 0x16cc0d782451011 0x13ac04783eb136a 0xc3c4c786450c12 0x10445b0851b1022) (w 0xc2c186801b00d2 0xdc41be88c1075e 0xf0c2b5855f06ae 0xa4428e85390b22))) (q (q (w 0x15243ec880d102e 0x285a0d7c3c90a02 0x10444c786090192 0xc2c187801b00d2) (w 0xdc440888c1075e 0x1214243844306ae 0xf243ec880d102e 0x16b42fe84e08c8b)) (q (w 0x16441e1864507be 0x5428e85390a1a 0x27144a4895f0586 0x23c44a1861d1546) (w 0x2baa50bc4e70792 0xc3421886450946 0x16b424283571182 0x2d842e284251022)))))))) (q (q (q (q (q (q (q (w 0x285c52485f1060e 0x207c00a81af09ce 0x27144a4895f0586 0x2074478861d1546) (w 0x10fa0d7c8151822 0x180a322c3eb0192 0x18244c7849f0b96 0xf04034806b0c8a)) (q (w 0xc641d583b3078a 0xd5c1be89c91022 0x203440b8485090e 0x6cc14f49c98fb2) (w 0x283c29f8271000e 0x17d42fc84250bba 0x3443be88090572 0x10e421f84570176))) (q (q (w 0xf7c40c88110632 0x283e2bd855e8573 0x292450bc53d0615 0x207c4e482b916c2) (w 0x272627a8bbb1032 0xf8c1e283c11791 0x191421c83ab0766 0x13825d3c319174e)) (q (w 0x25242a484e30712 0xf2447889431546 0x16c412286089793 0x117c2fe8809131e) (w 0x26d427184e101ce 0x112c3be83df0806 0xc4403489270886 0x23041d7830d063a)))) (q (q (q (w 0x15ac2af835706fa 0x292428e85910786 0x1f64406881716c2 0x2f2440883c9103e) (w 0x206427a89c9103a 0x25244e28943035e 0x23c44ba82c3130e 0x205c4af8adb1546)) (q (w 0x1d1440a8015101a 0x14c0f841af9026 0x157c2b4857f048b 0x272629c8512924f) (w 0x13725cdc5391735 0x303a5e4c49f089e 0x1a45bd4c1191ae 0x19145d383b3089e))) (q (q (w 0x2dee1e083c50632 0x2e9e00a848f15d9 0xb44609c4291491 0x8846074c158a66) (w 0x15f416c8244981f 0xd5c2af8569091a 0x205c40882b916f6 0x206440f87d9101a)) (q (w 0x14f4524424589ea 0x291c1ca42b9860e 0x2eec1d082450572 0x257c4ba801509ea) (w 0x13845d38aa31292 0x9164788943091e 0xbca16cc5391491 0x1bc25d3c60316e6))))) (q (q (q (q (w 0x16da378c35708fa 0x2054122881d0792 0x6be4098745035e 0x1212122c1cf157d) (w 0x22fc2cf440d881a 0xfd414a45b78542 0x2d242fc851517fa 0x14cc15c8b131492)) (q (w 0x203440b8b56852b 0x110a60bc5010bc2 0x4742434b9f973e 0x306e2b68c169833) (w 0xe8414a881d0792 0x307640d84f7002a 0x17c418484250701 0x1a43044c1f9492))) (q (q (w 0x308647b88f50132 0x16cc1c285cb131e 0xf7c18580bb0b5a 0x20442218b610896) (w 0xc3418c831d0622 0xae460f851d0a0a 0xe843ec880d102e 0xb0c51984e9002a)) (q (w 0x205460e881912be 0x16ba5b0c81b103e 0x185c0ef85cd047e 0x19563ec88170caa) (w 0x1a4c24f85cb0bfd 0x16540fb85230caa 0xd6c55e85530b22 0x2a6c1e4856d06c2)))) (q (q (q (w 0x13a44068817103a 0xb0c47c87370e1a 0x206c56d870312be 0x307440c8b610a47) (w 0x1d1440a8813103e 0x14cc1484595835e 0x1aac5bd83aa8cab 0xa7a5b0c3190d82)) (q (w 0x184c3254b7b8476 0x6fc00e81a18342 0x1914371843d06c2 0xc645b085050a16) (w 0x13a43ec880d102e 0x306c40e41bf8d82 0x541d08c03052a 0x1c4a14ac81b09ee))) (q (q (w 0x114c22786910dfa 0xc645b081bf06b6 0x13a43ec880d102e 0x112c05d8c20837f) (w 0x14144c7830d063a 0x172c28e8385078a 0x16cc524830b09c2 0xe541ef84230b5a)) (q (w 0xb0c0df88110572 0x257c2c386d91466 0x13a429188f911e2 0x203440b82951032) (w 0x542f083a10fb2 0x1654247881b103e 0x1d1440a8813035e 0x6fe02e808c835f)))))) (q (q (q (q (q (w 0x147429e85911039 0x19c02e8ae2852b 0x51c0f381ef00be 0x165c05d85670442) (w 0xa5440e844b0ad6 0x147429e834f06a6 0x13940d741ef802a 0x1ef415c8724863b)) (q (w 0x204c18e84af01ca 0x1812291c015035e 0x1cdc4bf85678b1a 0x1854352459591f2) (w 0xec41b4806900d6 0x202a392c3190c8a 0x1bc405d81ef1566 0x165439288110896))) (q (q (w 0x14741a7881d0786 0x1f644068a490572 0x13d4258879d091e 0x1aac30e88f90e1a) (w 0x206440f88f10d82 0x12b425780e505b2 0x540d78813063a 0x77a0f7c5230a92)) (q (w 0x29220efc6110c9e 0x15b414a45238a3a 0x292415c881d0b2a 0x23e4386848f1036) (w 0xc7425684af01ca 0x7bc00a81af1026 0x257c16185ac835f 0xc7603388da83df)))) (q (q (q (w 0x14042758b810b65 0x198c40e464f8a92 0x6bc24a8c0a8de3 0x17d2392c815002a) (w 0x5743ad4745856e 0x2b8e100823891b7 0x12743ce816b0ac2 0x23c43678b850b3e)) (q (w 0x2924299853f09ea 0xae407283090af6 0x207c1f380150e4a 0xc240724b61835e) (w 0x2545d74c1b860e 0x1bac348830f087e 0xd7c0d04c1d8dd2 0x2540dc801d0502))) (q (q (w 0xc6421f85090756 0x16b42d88c1d09d6 0x1ae42cb85910bfa 0x205c24c849d0f3a) (w 0xf0c1f387d9101a 0x15ac2ca85908343 0x193a140c8f90e1a 0x2f6434887bd0dd2)) (q (w 0x203440b83c70746 0xd7e1f384730fb2 0xc3c21f80170761 0x8943088b670c12) (w 0xd7c2cb85910452 0x16cc2e585cd0132 0x205c2af84e70b5a 0x11c1e187d9101a))))) (q (q (q (q (w 0xf9c239835708ea 0xb0c0d086cf0502 0x1aac360895f1466 0x147447c870d11e2) (w 0x2d8440e8c1b1492 0x6bc2a48725002a 0xf1c4ed435f903e 0x2cbc2ff85910b96)) (q (w 0x10fc2848093003a 0xd7c40c84f50632 0x68423a847306ae 0x1b043678a330586) (w 0x257c38687370d56 0x207428e88f911e2 0x1f6440b8b611492 0x1c9460d80150a92))) (q (q (w 0x24e0d7881f07ce 0xe5c0d0c4f50abd 0x39427285330af6 0x123c272435f869e) (w 0x1474140855e8b2b 0x1654467835f103a 0x29241a780e50a1a 0x204460d846b1722)) (q (w 0x6bc39280150126 0x150c0c985dc8503 0xd7c140864f94a2 0x20445248b91069e) (w 0x540d7846b0126 0x157a049c7251836 0x127431c42818a1a 0x28942d385fe86bf)))) (q (q (q (w 0x1c3439b859106be 0xd7440f88f91536 0x20742b68725035e 0x147429980931036) (w 0x1c9460d80151492 0xc645c8881086bf 0x15442b58995061a 0x2b6c54d8a330e06)) (q (w 0xd7c40c84e912be 0x206c1ae881f08d6 0x1c9460d81af0126 0x6be1f2842c8127) (w 0x20521afc3e717b9 0x1d3c1af43e58536 0x1e41a7844286bf 0x18e62eb8744885b))) (q (q (w 0xf2c2cf82350eb5 0x1c9615089d28d73 0x10b23a2cb1317f9 0x2d7c5c5442d8802) (w 0x101c2e1474f8a72 0x2d7e2c08abe965f 0x12125b0c0c10285 0x2c825ecc39d0732)) (q (w 0x143440e85bb0ada 0xd3c1ca8c030a66 0x123c40d83a10a3a 0xf243a84b218886) (w 0x1b0424f834c97bb 0xc644788aeb0d56 0x28542ff434d8792 0x171447c84950e6e))))))) (q (q (q (q (q (w 0x2bac40e853305a2 0x285640a8495002a 0x164440d856b170d 0x1c3436783c917ba) (w 0x14cc47c88f1103a 0x24c00a83a10a3a 0x1bc2601c815092a 0xd0c1d54c1d85a2)) (q (w 0x104c04d8b79078a 0xd74512857111ce 0x17fc2b58b871036 0x1aac3678c1d0b8a) (w 0x23e447886d90e6e 0x16941d0880d102e 0x205424a80150126 0x2ecc5124a15942a))) (q (q (w 0x1bc25c3c81b09e6 0x23e436c8815092a 0x14141d184e09767 0x11cc1ab855f09ce) (w 0x2e1c03c81a907be 0x540498bb30a7a 0x23e436c8815092a 0x257c51988f10d9e)) (q (w 0xe8e28e8a151032 0x1e41ef85b51709 0x2de41e28b0c942b 0x289447384130136) (w 0xe1450a881b06ba 0x198c40e853d0616 0x17142ea85ff0ad6 0x169440688170746)))) (q (q (q (w 0x205424a80150126 0x1b3c47c87370db2 0x198a1d1c3e511e2 0x23e440a84950db2) (w 0x1d6c0e78b8887cb 0x20722d1c3cb0b46 0x17fc2b583e50b6e 0xe8c2f885f90b8a)) (q (w 0x5447c867b0e6e 0x1a421d1c815092a 0x11cc229844f06b2 0x16ec37483df0872) (w 0x139c2d2854909da 0xfc00c89e086b3 0xf841f483c50782 0x289436488e70766))) (q (q (w 0x1b3c355849506ba 0x28521f0c31911e2 0x17fc2b586f10a7a 0xf8440d83590b8a) (w 0x28cc18c85050a12 0x1b6439b86c10d9e 0x23e4478895f1032 0x203440b851d1806)) (q (w 0x125400a80930fb2 0x17c400a4359902a 0x23e439b83591332 0xd661d18815092a) (w 0x1004485842d1641 0xf862e287248747 0x10b62fc83e58be2 0x20541ac88130746))))) (q (q (q (w 0x2eea1d1c0150126 0x20645bf83190196 0x32e28e85330a7a 0xda418c874f1031) (w 0x2f24229868d0d42 0x20741e48aeb0786 0x203440b85490196 0xd644098815002a)) (q (w 0x23e438686d90126 0x257c51988f10d56 0xf0e28e83a31022 0xeaa2dbcbf30029) (w 0x2afc2b5854b0d72 0x16dc2e285d70bfe 0x14fc40c83190a0a 0x206c5ee881d0a66))) (w 0x24c00a851d0786 0x1cdc386867b102a 0x28cc47886ab11f2 0xe8e1d1881112be))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(10,136351119556687),(29,4126125181804858188639876288527372633315688537),(38,13892804747),(39,7637861869309471637638),(60,1094503916161794222),(73,133052584673359),(91,9003002017000365203609),(92,116560246309013),(101,59488003733078000122726697586733539407),(114,123708749971630),(141,707150362641645626),(143,3121499),(164,133605763907758),(186,80273610948643),(191,91819019944070),(192,94018043199622),(193,98416089710726),(194,124804368777350),(196,14905419600110310195234),(197,92918531571846),(198,95117554827398),(199,99515601338502),(203,194621209362531),(208,1090000867968205002),(209,1324114368224616454),(212,1094505017351143598),(215,2332724719933924086383570313297926),(216,819750800968704134),(217,1035923583082487942),(218,1035927981128999046),(222,208915330392172),(223,505132735110880798464608911496),(227,127243279689435022388150280),(239,247605539200120032794440384522),(240,1342130966025822218),(245,1062978718233223343),(247,522480785271013458),(248,837765199746654346),(249,1053944578930204810),(290,833264898989736108),(292,11289668611578937106450),(293,282280554095039643588122443794),(294,11289920815357093109778),(301,837769598330101906),(302,1089973376620331187),(303,1089973376620322962),(307,16617053857906804222971012032785301525),(320,8707921676811948867783),(325,1008901980351594584),(327,837771247530205330),(328,1121523866068074670),(330,111230362932543817203417168),(333,6510305368),(348,136905439977673),(352,136351858475160),(353,3449203),(359,136905372827879),(360,136905574195431),(361,851278747542053002),(362,8707921672962785788108),(364,1121529363626098889),(385,14794739153262386675778),(398,28412671598735401207119889),(400,12027736546106405347334),(401,13318999609771288756258),(406,968390481809039495),(422,155187536750716779232824575945164668289058),(428,1008901980351586383),(431,34760417766588171598618703),(434,12175256455500821782538),(435,12175328513094859710474),(436,6775141880085588885621298107613254),(448,8634067138824709456076),(452,30510106815683154811114206097345949617165221617730),(458,1035946125889749192),(465,8597191640329002647631),(496,16443187292),(498,136904768430172),(503,12470404365078758055954),(504,12470512451469814947858),(505,12470512453668838203410),(518,8929215044004330766538),(534,16712007772),(546,8154447287109140660374),(548,118211594076231),(550,14020070494803673833564),(577,8080624277617290469522),(606,123160135155868),(607,21475827737),(629,194620672491619),(630,194621209395299),(631,1288077325875011610),(633,15705358563),(634,16242229475),(635,16242262243),(651,1044962122311188519),(657,136905439740009),(662,13282160193960348811304),(663,13282196222757367775272),(664,13282196226605859799080),(674,74962293214232306819629256),(689,8670987641972487217325),(691,1711429986982436913),(700,13429734148749316948012),(705,132506856521932),(714,1843293),(721,4888645092303118915360401562148943),(731,1441286032854859855),(745,13724918087124272185396),(755,111225640025567413313937456),(771,3539038),(772,14351864145614343323654),(773,3121521),(774,14499438098204019736582),(775,14647012050793696149510),(776,14315123789751604543522),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,3449143),(781,3023169),(782,3514655),(783,3547451),(784,62129588387932),(789,120410617782426),(790,3416349),(791,3514653),(792,986403780672577675),(795,28412671679812289127727118),(796,136905506611381),(797,104575551798932479471476767),(798,14499591230488700059682),(799,14647165183078376472610),(800,14794739135668052885538),(801,14499591248083033849922),(802,103367400751573946060759059),(803,990912324880752787),(804,12322848430735546228806),(806,3187015),(807,75264561576134360658772168),(810,1121528813870399662),(812,136355885252793),(815,3350835),(816,770104),(817,12987016787982040137807),(818,29319919527915763146113046),(820,3547447),(822,10551960991959626235921),(823,51681006338074),(824,127008023134415),(827,113813010866315),(828,711649014735487006),(834,62129386946608),(835,1062978718568890507),(836,13097638698481107927106),(837,3219787),(838,14647165200672710262850),(839,3285329),(840,14942313105852063088706),(841,15052993570294320398402),(842,3318091),(843,71637525682697013197258844),(844,2068998919981883390543564107759622),(845,1035908187906162790),(846,3187019),(847,1089951383434608754),(849,1080944184179867760),(851,423388948615282714),(852,1589837196700745816),(853,3514703),(856,1116972981198831736),(857,3187027),(861,2842967),(862,11437373169657520209951),(863,9150666051479267770566),(864,3514711),(867,66528238829593),(871,3514715),(873,2028478672963555933725056765018140),(875,3394610777814538117142),(879,783713202889474062),(880,134156726853715),(881,396364600662482975),(883,122408203798455938494070850),(886,8671005660219757420744),(889,1117026313418997970),(890,544992735825428536),(896,3383659),(897,3416427),(898,3481963),(899,14610325769466728251436),(901,11326598117525976858630),(903,113809588076679),(904,51681006272538),(905,7302553858654636807934968194465862),(906,64987511220504433540210777),(907,16174678125),(908,3121523),(909,3416435),(910,3039547),(914,12416090204),(916,3121529),(917,69822329082286605218234503),(918,232760233658150531925342208031),(919,29319919527915216276021265),(921,299616551824215101230518034457),(922,123709219758280),(924,113812742398087),(925,69823509818040105039192202),(927,6308692016),(930,9187523510829667762350),(931,837771247731761298),(932,9187564043226314031263),(933,113810124980367),(934,12507342888122402275394),(935,616567590663156595023752683694),(936,1657386792460812368),(989,9150670556728431050952),(1005,118211795427475),(1007,819735405792378934),(1009,837749804301860922),(1011,927821796849270862),(1013,963869287847886934),(1015,981864992377716826),(1017,8264852994036614611039),(1019,1414180314733232157),(1021,132505983885488),(1023,133605831188693),(1025,810746350761476242),(1027,1414162721943052317),(1118,133605361377478),(1119,21476286520),(1120,12322934001327489499206),(1121,196819561537603),(1122,196819561537571),(1123,3383655),(1124,3383583),(1125,2629919),(1126,1445707159513022486),(1127,15101173963),(1128,1288079525166702614),(1129,6420237140058287759494),(1130,113813010899089),(1131,3547457),(1132,25568935984),(1133,95668183212048),(1134,3449209),(1135,1085497260689260600),(1136,8264979067335235330075),(1137,1094503917638443206),(1138,1544788004811014232),(1139,1558298803491651610),(1140,1585320401054597151),(1141,36574249303445074409619530),(1142,8486484160886587252763),(1143,2892063),(1144,3506270),(1145,2842718),(1146,51679127093270),(1147,51679127060494),(1148,3383390),(1149,6937420966373282454330931436748870),(1150,10551974509357457203214),(1151,3579064711049407315990),(1152,2891870),(1153,53332622901328),(1154,3383611),(1155,123159664902239),(1156,2028448957264014187371642338213922),(1157,1094495670428688558),(1158,3481959),(1159,4464634545523806421080),(1160,36573843362457421347078166),(1161,1058466873409683663),(1162,127008761307271),(1163,1094495670428688586),(1164,113812742267015),(1165,614054529363309102598229131288),(1166,3547423),(1167,9039999100585275711690),(1168,3813582614325309221811945441273082303073534018),(1169,1058439931279917086),(1170,12987016787982040104977),(1171,71032730754029767500349595),(1172,10551960998558575091726),(1173,990912328101912715),(1174,123159933337695),(1175,124523824041332733221929008),(1176,1094477525801844870),(1177,2629947),(1178,32439351525418),(1179,1044962122311065775),(1180,423364755332448270),(1181,486442092378849309),(1182,711655063055761438),(1183,963850593868234838),(1184,3088699),(1185,3514721),(1186,2892097),(1187,1445708813008863312),(1188,3481935),(1189,3121473),(1190,3121200),(1191,119861130018911),(1192,1008886590141939808),(1193,3383643),(1194,8671005660219421860040),(1195,2842939),(1196,3416379),(1197,2580767),(1198,127008023109834),(1199,3440734),(1200,2891824),(1201,119861130412127),(1202,123159665033311),(1203,117661569892447),(1204,3383607),(1205,66528238829624),(1206,30790016974870),(1207,1445686270402805782),(1208,172635338530842),(1209,1292563883072208918),(1210,3449175),(1211,2810143),(1212,3383639),(1213,8486488679886425268424),(1214,1292563883072307222),(1215,770096),(1216,1117010367546572857),(1217,9150593984536427307062),(1218,2892119),(1219,3416445),(1220,15101239453),(1221,1117015865104793657),(1222,262466865186225991416331452422),(1223,14315123807345938333762),(1224,53332622934096),(1225,120410952876179),(1226,13208954254035520340038),(1227,1094504467595583658),(1228,25503375452),(1229,3383631),(1230,2892111),(1231,3416411),(1232,118211393167502),(1233,9187528005075795230806),(1234,117659422408799),(1235,7637843854910089724038),(1236,113261375897695),(1237,990912328639307915),(1238,1117012564959494239),(1239,13208413754460270542886),(1240,1117005967889727583),(1241,1117010365936238687),(1242,95667310641286),(1243,1035951070201561183),(1244,8633787858466026315806),(1245,8929278060856559296542),(1246,8634085096041432768608),(1247,73148646171804746002489439),(1248,3579064714900986707990),(1249,16174620839),(1250,3481969),(1251,1117010367009792089),(1252,1121523315976511686),(1253,127007485706375),(1254,3383667),(1255,833263249520951440),(1256,3121208),(1257,7785381944),(1258,3121515),(1259,486447590205521994),(1260,3039543),(1261,2028466290842674116885172300431366),(1262,4464634542775094444088),(1263,3375160),(1264,2028448957264014187361744988487686),(1265,2028404384168011861222355525255174),(1266,1116979576859156510),(1267,25503375468),(1268,1666398390298755122),(1269,136349642858551),(1270,32439351459866),(1271,3579064710499651502097),(1272,1058469622188753101),(1273,25503309916),(1274,208915330392156),(1275,209460924858394),(1276,129207784136843),(1277,25503309940),(1278,13872496541113814548536),(1279,123159128031327),(1280,1058469071358771295),(1281,1008893188150911000),(1282,1008906382693097526),(1283,13651108582383788974135),(1284,123156980547679),(1285,1053965468711075935),(1286,1414193508872806426),(1287,1085496717980836042),(1288,13355960682153647882282),(1289,238048227246122),(1291,1121528814004502732),(1292,2028463814962558657141726528421898),(1293,71637378225854510466957447),(1294,1058466323049865370),(1295,13872496536164938219545),(1296,131953073455153),(1297,208914793455708),(1298,3948026620722459328591),(1299,1657386792460615728),(1300,118211393167510),(1301,73753441132045579415355603),(1302,133605831123122),(1303,1013428127551553686),(1304,1094495120404332698),(1305,3449191),(1306,1040449725315760270),(1307,968390482010407111),(1308,123709890977992),(1309,25503211636),(1310,113813010899103),(1311,118211393175753),(1312,2842911),(1313,1117025214578606280),(1314,968389382498336903),(1315,121510196510920),(1316,136905439903956),(1317,13893189791),(1318,16711614569),(1319,833265998635532440),(1320,1121530463741853896),(1321,1914089222441615402),(1322,27649736796),(1323,16616688732438838669006218255830958086),(1324,1117012568180719711),(1325,981897980679020598),(1326,963883579619401744),(1327,117661570023519),(1328,1080981572138434655),(1329,7248511024),(1330,119861130149983),(1331,981902376712265752),(1332,819750799894364208),(1333,83019436384282),(1334,123159128162399),(1335,436900847076180016),(1336,133605361377430),(1337,10552321323364753031182),(1338,1094498968963555482),(1339,129207314800838),(1340,73450914533740889466658887),(1341,16712106153),(1342,3468253625725281845262),(1343,12987016787982040105039),(1344,53332622934104),(1345,34156102430733996644778063),(1346,1053962173263995023),(1347,53332421525578),(1348,1053962173465329862),(1349,1099011915513651410),(1350,157783878352922),(1351,28411823044005510452002830),(1352,132506856521949),(1353,133604757094499),(1354,3984920108869878431818),(1355,1630365194696540234),(1356,136905372786864),(1357,8855491093357478527050),(1358,123615875086320927760375818),(1359,8296213658008971232580548327227402),(1360,3984920108318981578781),(1361,3473502),(1362,508966138500857936),(1363,2941022),(1364,1121529914053157077),(1365,16174678121),(1366,13873392827809613414425),(1367,24764121196),(1368,104576031423285595509874717),(1369,10551960980964509982742),(1370,64987548258139110620332170),(1371,1040449725517127830),(1372,113650834045445494444859479),(1373,12507189738243388162054),(1374,13577312604388663763017),(1376,133604756594739),(1377,134156727500883),(1378,13208413754460270772294),(1379,134156726722611),(1380,13577312604388730871887),(1381,127006881423399),(1382,12986944728738332008521),(1383,3375152),(1384,120960977158227),(1385,423388396711567382),(1386,145657470096019569166547312004427082432546),(1387,522470889397911640),(1388,1855536379099578456),(1389,3407966),(1390,53332622901277),(1391,1080992565107081308),(1392,1121528814071767261),(1393,797232803033186448),(1394,3121246),(1395,63778922938460),(1396,132507057848412),(1398,136905372786780),(1399,27649802348),(1400,7785513054),(1401,7785398364),(1402,1035945575932575944),(1403,1450078),(1404,15906644173),(1405,72544035462844519069499462),(1406,15680155844453767626766),(1407,833265998702641303),(1408,968389382498762887),(1409,10551960996359283400718),(1410,65894353330339971014951115),(1411,21542830172),(1412,7248511032),(1413,136905573720243),(1415,13208990287230585815110),(1416,66528238960696),(1417,136904701657257),(1418,423370803921633306),(1419,8966176068551625236614),(1420,202867680837724),(1421,63778922922040),(1422,15905570908),(1423,16442556510),(1425,8486466158039729242251),(1426,130307229122760),(1427,940939013525358918276846411805),(1428,1711431086494081075),(1429,486439341250723866),(1430,12282347578),(1431,1094498968963268755),(1432,797203662216323101),(1433,86446128986108139034886170),(1434,3547192),(1435,8966104026352293486731),(1436,4464535452035131523097),(1437,68008497531913405362946182),(1438,14430126215),(1439,13893189703),(1440,1080993118353596618),(1441,13893189767),(1442,70126220951341723301773511),(1443,1121523315976364201),(1444,8560329705974331457736),(1445,8855504637700056121546),(1446,1040455772629418119),(1447,8855495625552529318092),(1448,68008497365259326415659037),(1449,14430027799),(1450,103366625961301253300871193),(1451,2434168959531839662615117181878338),(1452,2271899778577775247328590166507564),(1453,10551960991959626203153),(1454,914326391666892934),(1455,8892398109351713554600),(1456,10551960978765486702617),(1457,14430027935),(1458,66528171720760),(1459,2292182186367447838471540521107490),(1460,986383986577334406),(1461,1950108670390321181),(1462,423386195809214478),(1463,14429634643),(1464,16711614581),(1465,16711065657),(1466,12765570287405264789533),(1467,229269651202140),(1468,2312442308819152052944432278290450),(1469,828762947891413043),(1470,931039717331005828323848421448),(1471,8966176086145489240238),(1472,95668182868019),(1473,118211594150041),(1477,8966198612941531070638),(1478,14429085767),(1479,104580015920006067334496327),(1480,1089990971021230278),(1481,1085494518957547718),(1482,1085494518957662409),(1483,64986183027920525952475270),(1484,14430126239),(1485,1121523315976626377),(1486,9150679564477508780242),(1487,8080642287067997487238),(1488,8966203116541158547657),(1489,132506990485703),(1490,1121529364297343187),(1491,208928686153820),(1492,1094504467595583690),(1493,13208837113166275862626),(1494,118210789040281),(1495,67963555842068352477073370509482319890),(1496,511804786775564539325184919369362346410050),(1498,508960090515767375),(1499,916177787583101432530488442964),(1500,1630361895557636173),(1501,1085496717980950733),(1502,66499000721093871629738118),(1503,29319919527920164951179334),(1504,127008761258150),(1505,1585320401457315869),(1506,871575983245397609597494870104),(1507,66528171769948),(1509,503637179181652529255754080857739783372866),(1510,73450951463264434129682638),(1511,127008022642823),(1512,27649310768),(1513,968369587665166474),(1514,94909679945352030904270907),(1515,175929981542441),(1516,130306826453197),(1517,7708107967586952862389626926022690),(1518,13577312603838975057999),(1519,1711434385029013561),(1520,123703179239518),(1521,175929444204585),(1522,5030639293108927146997937920966830),(1523,1089998118048161993),(1524,132506856513737),(1525,14429085719),(1526,1666447868389384242),(1527,120960977158219),(1528,83019436384270),(1530,121510733349021),(1531,136904768422005),(1532,136904767873081),(1533,262473513392650549699564290058),(1534,8560329705972183711912),(1535,3724368744495445259213762556098501381221564482),(1536,2434168959229608207711459888201794),(1538,503678055072470576503757541921892072169565),(1539,29060178164),(1540,16712106078),(1541,16710877276),(1542,127008023060630),(1543,21476352177),(1544,29059653680),(1545,1121531013631901917),(1546,1121529364297343197),(1547,616563961450178025523558203472),(1548,990912328638898323),(1549,15101239470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e436c86631029 0x15ac2d184e08787 0x17e42e285d70bfe 0xe8c1e1881d0be2) (w 0x24c47c86d90e6e 0xd321d1c815002a 0x206c3a788190712 0x203440b858717ba)) (q (w 0x1c3440a85a50fb2 0x204447886ab11f2 0x541d1848f1216 0x147404983591026) (w 0xeac2a58600869b 0x1714282881b0e6e 0x32c28e83190b6e 0x14cc40c895f1466))) (q (q (w 0xe8c247890b1022 0x23e433d88f10d56 0x207404983591026 0x2482065c015069a) (w 0xc6406583c509b6 0xd3440e85331032 0x1b042d2880d102e 0x2054251849f11e2)) (q (w 0xe8c247890b1022 0x24c1ac8813002a 0x17e415086608127 0x912049c0150126) (w 0x32e2cc85a10afa 0x52122ca2b0b75 0x171457940159812 0x13c41484015802a)))) (q (q (q (w 0x24c2ca80148523 0x11cc1ab8b3e802b 0x2b644bc89530872 0x2d04184840c8127) (w 0x55c539434d969e 0x10e41ef848d01ea 0x1b9436c891d12f2 0xeec186805f09be)) (q (w 0x55e00a880f076e 0x28621acc3310a25 0x1d2c53943898092 0xdb418543a380be) (w 0x3d45b48a728787 0x17c21c83df091a 0xedc1dd8b43061a 0x168e10381f08b2b))) (q (q (w 0xc3440c84e90a09 0x1ae61db895d0b6f 0xf7c33885b70885 0x8b431e86568b6f) (w 0xccc48c844a845b 0xd5c2db84728caf 0x109418545b78d72 0x1d403889b48d93)) (q (w 0x263c34e836680e3 0x10a421289128d3b 0x1d3e22b8b548de3 0x2e7a485c2290c2d) (w 0x1ae42828379061a 0xef2490c65709d2 0xcc44ae865716ba 0x2866023869c942b))))) (q (q (q (q (w 0x28ae33884031429 0xd32539c1470f79 0x2fd4244434d86ee 0x10e400f8320957f) (w 0xf9c049401f8876 0x2854053844a8127 0x24a50ac6710662 0x205450a8811138e)) (q (w 0x207c00a880f1816 0x2ec0ac8a728127 0x24c4094a7380be 0x157c19286968127) (w 0x5440783b70d2f 0xf7c38a8a8095b3 0xd5c1bd8473136a 0x54407865715b2))) (q (q (w 0x2a0238ac8f10d9e 0x13d438a8ad9938e 0x302c41088150126 0x285440740939026) (w 0xc945c84715802a 0x19dc2b44aeb860e 0x1a5a590c37b161b 0xddc51583b709ea)) (q (w 0x1a5e4108015101e 0x2042515c327076d 0x203c1bb89c702ae 0x1a5c40a8c0b002a) (w 0x1df2049c0931816 0x55e232844b17a6 0x120a34bc36d141d 0x244c24484838156)))) (q (q (q (w 0x145cb4a0f86ee 0x11940ab844b0efa 0x205438a8ad882af 0x113440e47159816) (w 0x2cfe40f88f90e6e 0xf7c2388b33088d 0x178c2b585ad0aa2 0x1df459f85b71486)) (q (w 0x204c540846515d6 0x18742748015101e 0xb0c51988f10d9e 0x206456d870312be) (w 0x2482238c81f1042 0xec1ef85ad0bc6 0x203c238846b1502 0xb0c51984e9002a))) (q (q (w 0x207c410881912be 0x24c38a881b15b2 0x242a01dcc0b102a 0x6742834093844a) (w 0x98c12544718a4e 0x16de1ab83ba8a4f 0xc2a38ac32500f1 0x26d403c890b87fe)) (q (w 0x174a490c335064e 0xc82390c6910e42 0xddc5c54b338036 0x2d561ef8a86967f) (w 0x2484471853900f2 0xd5c1b6837b1026 0x208456f8b8b167e 0xeda490c015101e)))))) (q (q (q (q (q (w 0xdec1dd4b3f869e 0x2e1603889b516d3 0x2e1e20280e1088d 0xf6c32b8b850eb5) (w 0x17542dd475b89c2 0x110a5c4c3f7170b 0x10143ad47158e2a 0x5440788110e2a)) (q (w 0x1d6e40e803b102a 0xddc5c5ca871025 0xc3421883b706ae 0x162437484ed0a0a) (w 0x205c1e786050d22 0x113c2298549101a 0x257c39b8a3309c2 0x206440e85a511f2))) (q (q (w 0x24043ad8015101e 0x205401d828b1242 0x24043ad492195be 0x2054145892108aa) (w 0x1d6c310881a8eb7 0x16d41ac475b903a 0x240629982d10ce2 0x2486185853d0b05)) (q (w 0x6a42b28657009d 0x111a027c715080a 0x14cc1484b97880a 0x255618289548523) (w 0x17c42fc85d70195 0x175c0e78b5e8197 0x17e42cc85a10b06 0x16ea5afc53305a2)))) (q (q (q (w 0x2bd4591838307f6 0xe0e49083070baa 0x26d429e837b009d 0x1c5420286570196) (w 0xf7c2008b8a9647 0x29cc28284470a96 0x152e1db83bb061a 0x11cc047841316f1)) (q (w 0xdac1b78813136a 0x166428e854b06ae 0x13841a386050ad6 0x10bc2d2880d102e) (w 0x23e439b86d90cae 0x28cc47886cf0c3a 0x206c480881912be 0x5440788211646))) (q (q (w 0x2943a3454b870a 0x152c5c4892094e7 0x20844808b2309e6 0x1b422a5c015101e) (w 0x88423985f51822 0x167c40985d506ae 0x2dfc1858af507be 0x32c29e80790352)) (q (w 0x54407829112aa 0x25ec4cc82448353 0x1cdc1c183050612 0x6a45af84f311f2) (w 0x5440788210a96 0xe0e04c86088353 0xec40a81a90515 0x73c2d041a98eb6))))) (q (q (q (q (w 0xa2e27987fe839f 0xcc44ae8a850779 0xc2c1fb80788a97 0x1b4606888d080f3) (w 0x240618283251511 0x13e027836d00f1 0x195c1de8b5d076d 0x1c54202804f064a)) (q (w 0x178458e8a42809f 0x1e600a880f142a 0x2a222a2c3990a89 0x1e41828325117a) (w 0x13e00a880f009e 0x290a03cc5e115b1 0x17142df45458a8a 0x205402780788e2b))) (q (q (w 0xee0d4875b0076 0xe22027c397148d 0x1c0c4e28553157a 0x13a456d8aa31536) (w 0x15b400a880d102e 0x23da03cc81b103a 0x257c4ba843d1666 0x155402181448353)) (q (w 0x6a21c4c1dd0216 0x1a4c4c7864d153a 0x128c24f84db07aa 0x1d6e29983588353) (w 0x1414523c51d0b05 0xef41dd830d06d6 0x146c29b8156950b 0x2d3a0abc33106b2)))) (q (q (q (w 0x9c5e784f5124e 0x2ef40918333077e 0x2062493c3770912 0x123c4938079142a) (w 0x129c3ce84a3093e 0x205401d84951026 0x249e40f8015101e 0x2b4254ec335077d)) (q (w 0xc844058439178a 0x263c00083890c9a 0x205c27183d50352 0x127c24787d9101a) (w 0xec24a88130946 0x1b642b68015102a 0x23c4360861d11f2 0x271a000cadb0e06))) (q (q (w 0x206400084db182e 0x283c40d80790ada 0x203c40e89271022 0x128c24f848f002a) (w 0x205401d84951026 0x123c5074001903e 0x54407803b0353 0x12540d488128643)) (q (w 0x5440788150076 0xdac1fa89208353 0x51407a8489090e 0x1d321c4ca8500be) (w 0x171c2f48bb70692 0x28cc27183891042 0x1b64393861d0e36 0x23e44788adb12be))))))) (q (q (q (q (q (q (w 0x205c50a881909d2 0x128c24f848f101a 0x205401d84951026 0x5440788111036) (w 0x1d6c0ab88208e9b 0x171c2308bca82af 0x1c6c51983891042 0x23c456d895f0c3a)) (q (w 0x1d340ab881909d2 0x123c40688171022 0x125440984a3093e 0x5440788150076) (w 0x13dc32a41579036 0x17a41a48bb08713 0x1d3636c872709c6 0x26d407a83fd090d))) (q (q (w 0x17c014830b028a 0x144c1de851b0a6a 0x26d41ef8c1887fb 0xff418683350872) (w 0x123c2ca837906d6 0x125440984a70f3a 0x25e44648015101e 0x161c28085c70e9a)) (q (w 0x205401d849f0946 0xe244108817101a 0x40d484f702ae 0xd244c74389903e) (w 0x10dc02085050c12 0x3d447a8145019e 0x16b404e83df090e 0x155c2a885fd0b5e)))) (q (q (q (w 0x28cc271859506ae 0x187436087030e36 0x23c456d895f0db2 0xe2440c84e911f2) (w 0x123c3ec880d102e 0x125440984a3093e 0x5440788150076 0x6a427b81571036)) (q (w 0xe0a1c4c81f0002 0x16cc47b88f5007e 0x1c4c2188435063e 0x2b6c4af871b1466) (w 0x1bf432a881909d2 0x271c229898f0d22 0x55c217838908aa 0x161c0d4881b09ee))) (q (q (w 0x1f6440688170002 0x205401d84a3093e 0x90c4b64001903e 0x249422a8b5682af) (w 0x15b447c86d907b6 0x203440b881d00f2 0x7742ab40799036 0xc2c3a589a08353)) (q (w 0xdac24383f50806 0x43de81190912 0x203c24784a70f3a 0xec24a8813002a) (w 0x1e446d431f902a 0x27345c085b080f3 0x1d2441085c70e9a 0x13dc40688170a02))))) (q (q (q (q (w 0xc7c40880790b0e 0x12241bb848707be 0x203c409848f0232 0x207c00087bd002a) (w 0x127c25184a70f3a 0x1e640a803b092a 0x2b6c381871b1809 0x12241bb881b09d2)) (q (w 0x123c253879d0232 0x205401d84951026 0x20721c1c015101e 0x11544e387491802) (w 0xe0c40c807909b6 0x206c27b831f1022 0x1ef408c848906ee 0x203440b881f0002))) (q (q (w 0x204c253879d091e 0x203c40a803b092a 0x29ac5224001802a 0x46408e87bd136a) (w 0x10044d5848701ea 0x203c253879d091e 0x12544098001002a 0x2a6a03cc8150076)) (q (w 0x14040cb859506ae 0x1b0430e8015101e 0x101c60c419791e2 0xf543448196863f) (w 0x207447c86d909c6 0x14620cbc80d102e 0xc2c19a85350e72 0xde41b583fb136a)))) (q (q (q (w 0x2f521c1c489090e 0x14cc410874d0b8a 0x18cc464851912b2 0xef424183a30052) (w 0x161c280880d102e 0xcd4091880b01ea 0x65c1c18121136a 0x169403c88110642)) (q (w 0x418f849f0946 0x125440984a70f3a 0x203c01d848f102a 0x42c5964197802a) (w 0x1ef40688a9f1012 0x1a4c02f874b0746 0x10e41868315077a 0x1f6440688170876))) (q (q (w 0x8ec0208b14862b 0xc2c35a8a2d0006 0xc34194809711f6 0x1ef41de8143028a) (w 0x48c08c83a31016 0xc541ef848701ea 0xde41b589b50026 0x23c430e86c10b2a)) (q (w 0x65c40c832109e6 0x128c24f87d9101a 0xc7c03c88110b4a 0x1e7400a880f0002) (w 0x205424a8813094e 0xd520cbc03b091e 0x23e42b6870d052a 0xc2c40e8329006a)))))) (q (q (q (q (q (w 0xfec40d89b51242 0x121c1bb837906d6 0xd600a880f0912 0x51430a80410599) (w 0x23d430e89590192 0x1ef400988f115b6 0x48408c880b136a 0x1df401a80f50246)) (q (w 0x271c22984570d26 0x204418f819709b6 0x204c3ce800100f2 0x1254253849f0946) (w 0x20543ec880d102e 0x19c2000c03b091e 0xd6198844b014e 0x17e201dc6a909c5))) (q (q (w 0x272203cc53b057a 0x270c28a4123864e 0x4943de41978a6e 0x17c07a83a3028a) (w 0xc564b885be852b 0xbda0acc1590dbd 0x19ec27185ef0b1e 0x257c47c894311ba)) (q (w 0xf9c21d432191e2 0xe261f384388707 0xe8e19284050885 0x20421fec16b0001) (w 0x1394000443796da 0x11cc35d843e8907 0x17f65108a688b2b 0xdec2ad893105b9)))) (q (q (q (w 0xb8c2fe85830b32 0x202c2ca83e7103e 0xca440880c30dae 0xd5c1868325069e) (w 0x5440783bb077a 0xb763be800101ca 0x10dc1928657134d 0x1ef43be82dd00be)) (q (w 0x4d409b815f02d2 0x12e425880e51026 0x203c0008483091e 0x208209ac3fd002a) (w 0x206c22686b90a46 0x2b6c51989870abe 0x204c24e881d12be 0x169427a8af90f3a))) (q (q (w 0x4d4260839712ba 0x203c0008c1b09ca 0x16940d04137802a 0x68600a880f12ba) (w 0x68440d8aa70d71 0x2be409b85990a3a 0x139409a84c1072e 0x400a880f1836)) (q (w 0x6864ab82cc826f 0x2d4441082811491 0x2be42d2881d15be 0xe5c1828af5076e) (w 0x203c60d84e50982 0x1e74409849d002a 0xa0609a8001026e 0x30542cf8b311041))))) (q (q (q (q (w 0xe5c09b8af50502 0x1394260830515f2 0x203c0008c1b1026 0x169409a879d002a) (w 0xa065f08820826f 0x111402f80bb02b1 0x203c19283bd076e 0x425780e5002a)) (q (w 0x13d41a68ade82b3 0x13940ac848f0b4a 0x4dc0008015101e 0xb7416c828085bb) (w 0x139425780e50b4a 0xa0600081371836 0x2ae216cc5a50571 0x1cf40b188d711ba))) (q (q (w 0x22c2ff88d30e86 0x13d42d0856b0ad2 0xeec193834f1746 0x16941bb8b43076e) (w 0x10c42f442dd8b8e 0xb0c46e85050b5a 0x1474274895f1466 0x206c5f48a911032)) (q (w 0xb6441085c705ba 0x39414081591022 0x4dc272848f095e 0x4de00a880f0002) (w 0x4d460d84c109c9 0x4dc40f8149060a 0x13940ac81358002 0xa5424641598002)))) (q (q (q (w 0x181c2f8891d0b6a 0x2d3c1db83bb069e 0x52409a830506ee 0x207c00a880f0002) (w 0x13942478adf026e 0x29e457d42818002 0xc145f28b4f09ce 0x4dc40f81350292)) (q (w 0x544078c1b09ca 0x20840ac88110002 0x13942478adf0502 0x32c49041598002) (w 0x2e8a065c3050a7a 0xa061db834f15d2 0x11f45f484f30de5 0x564065828106ee))) (q (q (w 0x4dc40f81350292 0x203c60d84e5091e 0x110a000c001002a 0x2a3a00ac401064a) (w 0x173c5b340cb8182 0x41423a41358ba2 0x56627886be826f 0xa062ef81950b09)) (q (w 0xa5601680a702fd 0x99a16ec3330895 0x7040fd8391083a 0x20e20fdc1330262) (w 0x3643bf42678566 0x12544a382f487fb 0x260c23283fc883b 0x15a21fec4d91072)))))))) (q (q (q (q (q (q (q (w 0x14ac5b3443189e2 0xddc41544378a52 0x120e30d8a26888b 0x1852291c4651501) (w 0xbca295c1070216 0x9a43014595855e 0x12dc18545b585e6 0x186e27285fd8972)) (q (w 0x235232ac2ad05e5 0x343ef468986da 0x2a42df46a9801e 0x1aa600486a88d73) (w 0x121235dc07f077d 0x6d236fc4890156 0x13c45a541b5839a 0x24c459747139752))) (q (q (w 0x175c2de47398fbe 0x1b8454b474984a2 0x28c02687de8dc3 0x1d36193830a8e97) (w 0x100c3adc0a3088d 0x27da3cec907125a 0x17142b2860303b2 0x20c50447d989e6)) (q (w 0x27fc4838333077e 0x205e05187f29017 0xef240cc48d1259 0x2cd203ac33300ea) (w 0x2a142fa86f70542 0x39c3f9481b8a8a 0x1bca40ec90701c2 0x23ac3ea840114ea)))) (q (q (q (w 0x241a469c7d708ca 0x85c2cf48db8886 0x111c051848c91d7 0x236c199892d0fe6) (w 0x17c2492c90713fe 0x13440c49279826 0x234a40cc92513fe 0x206c28087d314a2)) (q (w 0x12043ff8429137e 0xd5c28084f31416 0xc2c3ed8a03076a 0xde43f9832506d6) (w 0x236c199892d1032 0x206e3e589ff120e 0x206c469c75b090d 0x24b440c83790fe6))) (q (q (w 0x27fc48388db0666 0x193e3278a489033 0xeec40dc07f1411 0x1fcc185836f124b) (w 0xfd42018333064a 0x27fc483892d1032 0xde432b87f2928f 0x24b448383b7136b)) (q (w 0x2064201894713fe 0x1fca40cc907125a 0x27fc48383331642 0x100c20084f514ee) (w 0x251e49689ff120e 0x1234026875b0fe5 0x206450089471602 0x140449689ff120e))))) (q (q (q (q (w 0x206631f86a08eb7 0xa842d689d9050d 0x251e2f885f90b8a 0x271e22182950895) (w 0x1f3c19884f70a36 0xde450089070eb6 0x24b445e89ff125a 0x27fc3ad87cf0662)) (q (w 0x100c3f949c9920e 0x27fc19884431016 0x24b44e4875b0f9e 0x27241df881b120e) (w 0x1d6c3e789070662 0x664488475b93fe 0x202e289851b0a3a 0x24464ff8671120d))) (q (q (w 0x210c2e187d90b7d 0x1343f981290152 0x2f6424280f5091e 0x1d6c265836b0c56) (w 0x27fc46d83331222 0x2caa3ecc92d120e 0x4ac2b288430ad6 0x28c11d87f300a6)) (q (w 0x123c22385bf01ea 0x280448986f11462 0x1f64185892d0666 0x241c4ff88db064a) (w 0x1fca4e4c75b0996 0x1ffc22380a51356 0xc2c4e484f3145a 0xccc488892d0fb2)))) (q (q (q (w 0x241c4ff88db064a 0x2434542889a8fb3 0xb2c4eb86730ada 0x27fc42180fb0486) (w 0x26fc505889d125a 0x28143ad84cb136e 0x26dc1728a08936f 0x20742468357076a)) (q (w 0x12cc22387ab0146 0x1f643ad84cb091e 0x236c19987f31222 0xed6483892d13fe) (w 0x24b41da879d090d 0x241c46d83330fe6 0x1fc1dd43b593fe 0x24b41bc89248eb7))) (q (q (w 0x205a1dac3b513fe 0x15a4246844700a6 0xccc49683b51402 0x13d44ff890711b6) (w 0x1fca1dac9110fb2 0x1234199804d0f3a 0xc941da830b06d6 0x241c49689ff11b6)) (q (w 0x1e7640d87f2876b 0x195c1dd892b0fe5 0x24b41da840313fe 0x100c4ff89b5120e) (w 0x1f66483892d076a 0x100c5a1879d0775 0xed43ec847d13fe 0x25b21dac907125a)))))) (q (q (q (q (q (w 0x25bc17b479d854e 0x1fce05281828fb3 0x16ec40bc27104b5 0x15cc300481b8b86) (w 0x236e20085c2903b 0x10042dd82710b85 0x241c12d85c2920f 0xbb41da49078802)) (q (w 0x120e24182f49223 0x1f620dfc195037d 0x7340d847d9854e 0x1e72492c5130a36) (w 0x168c2af492b8486 0xcc428d45a38ad2 0x25be186850a925b 0x24924dac32b0615))) (q (q (w 0x13a42d649b78662 0x27260a883b4937f 0x14742e28aaf0b25 0x17c24fbc5f90bea) (w 0x1c6c2d849ff8b8a 0x205426288128b63 0x28061218282902b 0x112a40ac9111029)) (q (w 0x13e44f14a038662 0x28a41854a0585fe 0x282e22383f51413 0x2724505836b0775) (w 0xd3c2254815902a 0x20544888a6c9393 0x146a1dac3b502a6 0x2592014c0290056)))) (q (q (q (w 0x1802015c3b51222 0xca41de43b58e52 0x160c1a783bc8e53 0x24462998514902b) (w 0x1f6211ec23d0591 0x171c44847d9818a 0xcf61a7833c92cb 0x282e4a782ed14c9)) (q (w 0x2ce08080b30261 0x1662080c4e90b5d 0xe642b44a0f8a7a 0x26a40004a158ac2) (w 0x165e1e68596948b 0x1e92532c0d10875 0x29a641e87c501f6 0x212c3e980fb0f65))) (q (q (w 0x29b62be856094d7 0xdfc00283391249 0xdec48a818294f3 0x2e241fd82e514f2) (w 0x28545368a510616 0x200c3a381e70ad2 0x2b453d85f504d6 0x291253cc5bd0b76)) (q (w 0x9145a782e705ca 0x16f42dd80ad0e8e 0x2a1457f89c8950b 0x29b450a8a79060e) (w 0x9ac401874703ce 0x2b42f88a7b0bea 0x181a53cc5bd0b76 0x184c3294a139426))))) (q (q (q (q (w 0x3400487e2950b 0x108c2074a8f801e 0x3433c447f88fe 0x288a54dc00f0012) (w 0x17aa553c49d11b2 0x13c428d43b5876a 0x2ae62788514955f 0x2b461e583db10e1)) (q (w 0x2b6644984650f11 0x1b3256fc35d0755 0x1b36239830d15fa 0x21ca574c3f90615) (w 0x171c3b94afb8b8e 0x2396472838295fb 0x27ca57fc4e91061 0x171456149f3930e))) (q (q (w 0xc1418384c09587 0x2c762b687d09603 0x2c8e2238b3d01d1 0x2a6a595c2071535) (w 0x29b2596c231045e 0x4842444b3183ca 0xba43de4b3386fa 0x2d2e3ff84e4966b)) (q (w 0x2a6a5a8c51f0b25 0x166a11bc235046e 0x1540964b578a66 0x13640158a8096bb) (w 0x73e29f81ce96bf 0x2db656d87030aa5 0xcea5bfc35d08ed 0x103e2078b91000e)))) (q (q (q (w 0x16f2552c56d1549 0x2e062ac8a791616 0x168a5c5c4950f91 0x69c0d2825b0016) (w 0x175c58b8a9b034f 0x2e7e27885bb0b86 0x175c5d8cb131535 0x13c45904bb389e2)) (q (w 0x2ecc2de80ad0cf2 0x242a5d9c33509e2 0x7a45d4867906da 0xc9c19a8bb3040e) (w 0xc2c1ff86789217 0x242c2b48a1506f6 0x242e193833509e2 0x2a6c5d9c53b0a29))) (q (q (w 0xdb45d4857f173e 0x17542eb830b142a 0xcd4278890b0b76 0x116450c457f864e) (w 0x10e4239847508a2 0x17fc39b897912a6 0x253c09c8799093a 0x1f0c20380ab0f92)) (q (w 0x242e1ef87c70f9a 0x242a50ccb210cf1 0x9142e285df04ea 0x1bcc50c84070142) (w 0x2ea42b5839d073e 0x1524184838506da 0x9d63eb83a109e2 0x1f2c24a8455177d))))))) (q (q (q (q (q (q (w 0xfec3e4894f09ca 0x13c43ff87c707be 0x14dc0d385149217 0x1c4c1038b171536) (w 0x69e2788ba90ad2 0x14743fb89410bd1 0x81409c8bfd0f32 0x8ec0f882d30322)) (q (w 0x14dc2ce42d38f82 0xb4c5988b2d1536 0x65c54d42d38ab6 0x1f2c22a82d314da) (w 0x1e620cbc37b09ca 0x2a84106820b0272 0x2ff2105c56b0b0a 0x8360c881e50a8e))) (q (q (w 0x1de43e584650d8d 0x7540eb80f31696 0x2a6c0f881a50a2a 0x65c1058997041a) (w 0x1fcc12b80a90f82 0xd5c1bd86791262 0x10ac3e4894f034e 0x16ec48985c50bb2)) (q (w 0xc2c3ff8a2d1216 0x1f1c2bf87d704ea 0x13c41988335064e 0x111c19c4197861a) (w 0x7c40d28bc103ab 0x15c0cb84f11536 0x2ff41a781d4841b 0x294106819103ca)))) (q (q (q (w 0x1c056825304ae 0x1bca106c19709e2 0x9d61bf83090e76 0x19e419b89671425) (w 0x7640cb87c1041a 0xc2a106c23b00ae 0x9d4278837114ea 0x83449882db065e)) (q (w 0x83602b819709e2 0x9d619c80070815 0xb4e19b84050cf1 0xb6e185837104e9) (w 0xcbc16a84070cf1 0x28b416982db060a 0x156c02b820d0b86 0x19e2106c19709e2))) (q (q (w 0x2c1416ac40706fa 0xcac19786f3066b 0x83450a8197060e 0x2940ea442b89e2) (w 0x29b42a341d5800e 0xcdc50d8b490322 0x16ec2ec81d50cf2 0x15840cb837d07f6)) (q (w 0x2854215830b145a 0x16ea0eac4f1041a 0x1419c83f7163e 0x7543e4837f099e) (w 0x28542b5842b0616 0x1f14278820d0ac2 0x17640d341d5832e 0xc2451683f70b76))))) (q (q (q (q (w 0x7b43de41a789e2 0x13c40ea8569041b 0xb4c0d386f28857 0x69e0ea84f1066e) (w 0x9d627882750de5 0xaac3e584951611 0x1efc07987791696 0x286c127826b04de)) (q (w 0x15a45d482070ad6 0x9d42788a2d0612 0x69c19c8025005e 0x1f5c0cb87c90856) (w 0x176450d402f83aa 0x9d618483fb0b76 0x1a8422884590d19 0x266c4bc83690872))) (q (q (w 0x1d5c1e685910e1a 0x1bcc0e883df011a 0x2eec1cf87d30a8e 0x9413a830b070a) (w 0x2d2419c851d0052 0x1f343e187c712ce 0x65c3e2830d0a92 0x2ea4103856b0fae)) (q (w 0x11ac27881d50ad2 0x14c0d34025805e 0x15a401780251462 0x1bca012c4f103aa) (w 0x116c3994029880e 0x6ac17185a2805f 0x1de422d87330f7e 0xf7c14a80a101e6)))) (q (q (q (w 0x9142e286f30cb2 0x259c21586790052 0xcbc1a88bc10f8e 0x75401283070656) (w 0x960cb84f10fae 0x2ea42b482071761 0x13c4182832f066a 0x942eb85d5032e)) (q (w 0x2ea429d8b2a8053 0xc2c16d8b49142a 0x65c27882d30052 0xa601285d70baa) (w 0x14ec28a8031173d 0x13c45d482071536 0x2c5c0f840a1804a 0x14ec28a8031034a))) (q (q (w 0x69e01284f11536 0x2ff401882570cf1 0x2dac35641d58a2a 0x1f2c09c88c10f32) (w 0x19e427280a9013e 0x9d611d87c5061a 0x9d40038b3504b5 0x69c10181e70f82)) (q (w 0xe6c3e482cf0fa6 0xd5c1b883970732 0x65c1858a150142 0x170c01285d70baa) (w 0x15ac57740a189e2 0x7540f2856111f2 0x259c5d884f10322 0x170c05085390656)))))) (q (q (q (q (q (w 0x13c42e285d70052 0x29e2014c025032e 0x13c4050c5bd049e 0x2b4585825a834f) (w 0x75627885bb0b7a 0x69c0ea825514f1 0x9427880290b7a 0x15845c085688053)) (q (w 0x13c4012802903d2 0x2f0414685f8834f 0x69c2ea830b0a72 0x2d1c54d81e9142a) (w 0x13c40128029049e 0x7561728744834f 0x2c5c50a830b0a72 0x13c42ea85d704b6))) (q (q (w 0x94014800b000a 0x13c40d38a79034e 0xcac19a4025804a 0x65c2b48a150616) (w 0x28b42e18029000a 0xa410684f1004a 0x15ec29a830a804b 0x151c18287128053)) (q (w 0x28b42eb81978052 0x249454d824f0b7a 0x15c0f681e91752 0x13c428d81cd000a) (w 0x19e20d3c02511c6 0x16f40f880ad035a 0x7a62eb87490b76 0x94433c81ad03e1)))) (q (q (q (w 0x8362dd85bd015a 0x7a410685d9032d 0x734103855b1536 0x9447184f10a36) (w 0xb8c0f84197834e 0x24f43cc42758356 0x11ec2398105092a 0x237415485ea85a7)) (q (w 0xbc3bc82d30d96 0x10143e487c7129e 0x6b4491867905aa 0xf7c13a87bf0f7a) (w 0x1f5c2e285d90de6 0x146c0ca81e9041a 0x94471851d09e2 0x65c5d48357034e))) (q (q (w 0x1c59a8924805f 0x2a6c0f284250816 0x146c47181cd005e 0x19e20f4c4f1004a) (w 0x9d6056820d8e56 0xc2c1b889c703d1 0x16f451685df0a72 0x65c5d481a704ea)) (q (w 0x7340178a9b03ce 0x9447184f10a36 0x1c12b8924832f 0x170a0f4c51b041a) (w 0x7940f381e9032e 0x7340d3802f1536 0x9447184f10a36 0x6ac172825a805f))))) (q (q (q (q (w 0x16f43de8197832a 0x7342a383070bbe 0x65401288e30a36 0xbc2b08a150b0a) (w 0x175453c41a789e2 0x9447185390616 0x79e278802f142a 0x1f040f480550415)) (q (w 0x282c3e481e704aa 0x16ec0cb83fb084e 0x17543ff8a2d1712 0x6540d385390616) (w 0x9428d88e30b0a 0x15a41ab8a150ac2 0x202a0cbc4f1005e 0x1de422a82ab018a))) (q (q (w 0x8c27280f30f96 0x1efc28d8925005a 0x15409c41a78f8e 0x69c0d686790096) (w 0x1f244a78aa10f32 0x16ec3e083f707f6 0x944136826b04de 0x1ffc51685d9049e)) (q (w 0x29b401487d71536 0x146c0e681970a66 0x15a41ab802511c6 0x13c401785610ad6) (w 0x2a6c1298a2c8097 0x146c0e68a6d0052 0xbc2b0802511c6 0x5620cbc04b09e2)))) (q (q (q (w 0xc2a0acc3070baa 0x56437981a78a72 0x9447180ad0b76 0x12c278802f142a) (w 0x14e4140404b832e 0x12c2de8a2d0616 0xbc2b08a15032e 0x96278802511c6)) (q (w 0xeea017c29d0895 0x654170404b86ee 0x116c3c0415985be 0x1c643004197909e) (w 0x110c1a7839483cf 0x82e40c836683d3 0x16ec0528299102d 0x83651683f7088e))) (q (q (w 0x17e2127c3051029 0x209a128c443069e 0x9da136c8350792 0x180c058823b0b8a) (w 0x25644c381310596 0x10bc50540b18c5a 0x9d6055847e84df 0x18ea038c07b00e1)) (q (w 0x3c401427789a2 0xaae26a8a64853b 0x2dd2169c4cd0705 0x135c33642d589a2) (w 0xb7e2678ab085b7 0x1912170c4d11251 0x1354581432f89aa 0xce626588f0866b))))))))) (q (q (q (q (q (q (q (q (w 0x2de21c1c17d1409 0x13fc390439b85fa 0x109617d869c873f 0x25ea1afc4cf06bd) (w 0x13f45b34427860a 0x1076262841c8857 0x4d221bc4fb086d 0x135454f413589fa)) (q (w 0x116626b872c88a3 0x1d3a23fc4c914fd 0x13341c444c7898e 0x133626486628713) (w 0x2a9a29dc4cf1449 0x1894036457f8456 0x177c2de459d8c1e 0x123c2434625945a))) (q (q (w 0x238c2788b448c77 0x198e27485068c8b 0x144601885110369 0x19b628a8bc10a8d) (w 0x15842af805703e1 0xc8e191852e8d3b 0x21a2040c0810e51 0x19e2350c769079a)) (q (w 0x164a363c08300fe 0x28542c246cb9632 0x147c45d47218ac2 0xb4c43c4729915a) (w 0x220a395c89d110e 0xd742ab472d8b8e 0x1cee5c783aa8e67 0x1d1616a811f0c05)))) (q (q (q (w 0x16b201cc3530071 0x3c0c2474987ce 0x5fa3a7c009001a 0x171c45b47f7801e) (w 0x20562e388389007 0x17aa2a1cb3f0a85 0x20c54e48178a3e 0x22b620085ba913b)) (q (w 0x1852485c4011679 0x18c207bc0f901ee 0x26642fa40f986fa 0x288c3058a268c63) (w 0x248e04986928c17 0x18ea494c71b0b5d 0x2b0c301463b87be 0x1b3c39b893188ea))) (q (q (w 0x180249ec8f111f2 0xc643e249418e2e 0x28161bb8af492f7 0x1f54505c0250fa1) (w 0x286e12182849433 0x79e12181e70b5d 0x289602980571461 0xc9c532c1530779)) (q (w 0x13540a9877894db 0x8ac5314a7f8f0e 0x1e4c3a98a9d8ada 0x1e4453f824f02ca) (w 0x12b4185848f06ee 0x13543bc802b095e 0x28f43be4a7f8f0e 0x1e1c26a877914fe))))) (q (q (q (q (w 0x2a7e23e83b694ff 0x29fc550c3250886 0xac25784ad0616 0xeec1cb8a2e94ff) (w 0x299c015815302a2 0x29fc3c484d10ef2 0xef40a7844a94cf 0x29fe1158684829f)) (q (w 0x135c3bc82ed0ef9 0x27d23beca670f0a 0x6024a5c2f51296 0x1ea2533c00f0012) (w 0x14cc5fe4aa781f6 0x2a9e0878aa69563 0x2b0e06880c10f0d 0xac42185230f01))) (q (q (w 0x414087879895df 0x133c26887c49607 0x2c2607e87a0960b 0x2b0c3bf80c31051) (w 0x2c2e1a788bc9587 0x2940c1837903d1 0x242c45e85bf0a1a 0x2c2c18584290ffe)) (q (w 0x121c3158a711462 0x135c31b4b178802 0x2c6606882868c6f 0xbca58fc7f3088d) (w 0x1140f04b2b854e 0x622596c2c90596 0x2cd627f81bb04d2 0x1415d82b701d1)))) (q (q (q (w 0x290416a42b78016 0x2d161218a12967f 0x96a583cb0705e1 0xaa439f4b478016) (w 0x1d1624e874496cf 0x11da12ac2550b7d 0x15ac5314b6b8342 0x139424782211746)) (q (w 0xc2c1a78b758b42 0x1c242bc4b79876e 0x1c2624f86908af3 0xd364a7834d12cd) (w 0x26425c0c0930e45 0x23e439b85678ace 0x127c134839e9713 0x288c30082f30946))) (q (q (w 0x127c3494b8f8ada 0x2af45c74b9f8946 0x23e433d870d0e6e 0x2e042e94b8f8ada) (w 0xdf42b44b8184d2 0x2b362308acc9763 0x2d32384c4a30e11 0x26041794b4d835a)) (q (w 0x2efe1a485e8977b 0x7459681870345 0x25a450d82431402 0x740d14187920a) (w 0x2f261a18134978b 0x18025e5c05f0779 0xe342c849d193a2 0x24c09a8bdb0d26)))))) (q (q (q (q (q (w 0x17bc2e885cf0686 0x261c46e8ac50bd6 0x257c4e2890d11ae 0x8a4551860715b6) (w 0x1dc4b34bd38a3e 0x21dc18f87a680ef 0xc7e2478495094e 0x154a03bc07b00ed)) (q (w 0x12542704bd58e0a 0x2f961bb86de97c3 0x2fce22e84610855 0x1892600cb43127d) (w 0x101c2464c03832a 0x20c03f893e980b 0xa561bc82949813 0xeea608c3771685))) (q (q (w 0x104c1f84c1386f2 0x30660858608982f 0x259a2f9c5330be5 0x132c3304c1b8776) (w 0xa842fa8980983b 0x640a34c1f983a 0xb3429580cd050e 0x2e7c4648969120a)) (q (w 0xbcc4e984610cf6 0x214c442898112d6 0x132c41487e910f6 0x13c40d28bb29843) (w 0x1254087893c834b 0x1ac4f14bb38996 0xb340a381fd0216 0x187c120827d0c02)))) (q (q (q (w 0x284c4bf861d0e6e 0x219419c88f90c0e 0x132c3f4887b10a6 0x86c0254c238546) (w 0x2ecc43b8c23184b 0x6dc43f81d9183a 0x171461085d70fd6 0x7940ec8829183e)) (q (w 0x18fc3834bb390fe 0x2ecc5a288828e0f 0x2d160ec88290996 0x1e9a5d9c06717e1) (w 0xb343c380fb02d2 0x181c33d861f1656 0x2fc60ec882911f2 0x253a60fc21b0775))) (q (q (w 0x21e45f88967184a 0x2d1643f87c7168a 0x140444089a30b41 0x2db62b68b6c97e3) (w 0x1684610c50d0779 0x272c02b893e9847 0x253c203821b0776 0x17cc4c049cb92ce)) (q (w 0x2db433088810542 0x13cc27381d91396 0x8445f84c258a92 0x16f461285be984f) (w 0x2202612c83f168a 0x8845c786010e2e 0x21f447c897f0e6e 0x1faa5c7c4cb10a6))))) (q (q (q (q (w 0x30ae1188c29845e 0x1224616c48f13a5 0x2c02b80530816 0x170c312819503e6) (w 0x27543004c2f945a 0x308c440856d0aa6 0x19844b382110436 0x260461784e709e6)) (q (w 0x30942e2854903b2 0x2502611c83f168a 0x250647c87370422 0x253c617c4271241) (w 0x307a4a0c94112ce 0x23e42aa896706ae 0x15b430087370e02 0x15240ec89411102))) (q (q (w 0x154c4e58a929283 0x180439b870111f2 0x17544a08c270ada 0x20fc5a281d91846) (w 0x167a4a0cc250b8a 0x15ac2b688810422 0x19cc38284e90aa6 0x14524e5c1d90592)) (q (w 0x21f44d18bf1041e 0x5a4029812c8a2b 0x253c1ab84890dbe 0x284c2aa848f0056) (w 0x19cc382856d1446 0x76416489050e6e 0x272c28a4053907e 0x2cac3c38bbd00a6)))) (q (q (q (w 0x90c16489050cf6 0x15244a0888309ee 0x20fc41481d9168a 0x12240908c0080a7) (w 0x125443b848f063e 0x290c5d183bc863f 0xc1c5bc451591d6 0x22fc2d0467395ea)) (q (w 0x18043a188d7117f 0x16f451685c50052 0x25064cb84f10ad6 0x255428a85590ce5) (w 0x25564b386608ce7 0x1f1c60e88790ce6 0x2b924e5c9410b7a 0x15ac1bb8601129e))) (q (q (w 0x255433985150ad2 0x17143e38c1d10f2 0x1c8228ac9411396 0x2f4c39f46739806) (w 0x101c6048c1a8e7f 0x25064b3894f06ee 0x15942b583b50e2a 0x1cfc4b3894f06ee)) (q (w 0x139c278887d0a3e 0x260428a88810ce6 0x1fa443d8853110a 0x15ec1b685648a2b) (w 0x16fc4a086608ce7 0x171461684e48e2b 0x307443c87150e7f 0x8bc2cf47158f8e))))))) (q (q (q (q (q (q (w 0x14fc3f5857d1283 0xa842fa85f90bae 0x9ec59647eb8e2a 0x18fc27386510a0e) (w 0x18042b585770ac2 0x2a8c39b861f121a 0xa8c15288f90c0e 0x1bb41a78a7692ab)) (q (w 0x14744aa8967129e 0x17d42fc85c50baa 0x1fac44087150542 0x21fc3f4887b10fa) (w 0x1cdc4b388f88ddb 0x171418586010246 0x15ac53c8a15145a 0x1454376899709e2))) (q (q (w 0x280228ac87f1052 0x194c0c346ed8cd2 0x31c02286130c96 0x286c16482cb003a) (w 0x90c4b489050506 0x763f4885313be 0x61e2bd83710ac9 0x79c28186ed0e85)) (q (w 0x260439683b50c02 0x79e4148883110a 0x4fe50d813f0595 0x90c4b4890511f2) (w 0x253a1dac9df1106 0x1cdc47c896706ee 0xa842fa85c50c02 0x15a42b581e7076a)))) (q (q (q (w 0x20a443e84f50ac2 0x743e341e78f8e 0x2cb200ec8291106 0x25fc0fb863f0ca2) (w 0xac3038a130c3e 0xd32281c7e910f6 0x273447c85af09ce 0x16bc38e8b2c869b)) (q (w 0x158431f84e70ca2 0x1cdc300856b0aee 0x14cc4d185c5069a 0xa9415185f90bea) (w 0x140400e82a11302 0x21fc3f4887b03ce 0x145441488830486 0x16644758c20803b))) (q (q (w 0x13cc39f85bc83cf 0x1f1c60e88790a92 0x14565c78878869b 0xc2c23e85410a85) (w 0x253c21384e51242 0x30a42cf463f92ce 0x15ac2b688810a7e 0x18fc47c87370c02)) (q (w 0x17142eb85150bf2 0xaa42e185bd145a 0x13cc1a682a11302 0x1f1c2d285491052) (w 0xb3c1cc8582869b 0x129c3d38533063e 0x30ac5ab431f95da 0x17142eb86010ad6))))) (q (q (q (q (w 0x14744ff451585a2 0x22042b68bdd0c02 0x307443c45158a2a 0x1224026893e8c7f) (w 0x12bc1b586519686 0x1bb61fd84070616 0x170c2e289fb03cd 0x19f44c386ed0b7e)) (q (w 0x27420f3cbe905e6 0x123c32846ed8b8a 0x261c54b8a2306ae 0xbcc33d867d0e02) (w 0x16f42df84e7080e 0x79c440856d0dda 0x15243308967129e 0x174a0f3c7c70c7e))) (q (q (w 0x24c300849f0e46 0xc7c440856d1712 0x1c3439b851510ca 0x1fa443d88f912fe) (w 0x21e401585a50a92 0x1d9218fc2a30552 0x15b44fb822b02da 0xc7c28ac5f91346)) (q (w 0xa844c082a70f0e 0x20a41a6850103ce 0x1ad41f741e7803a 0x16bc2d986410b96) (w 0x1c6c0ed8107021e 0xc7e56d8a130cde 0x139421384ad1241 0x123c54e8764869b)))) (q (q (q (w 0xd3444084e502da 0xc7c0158967129e 0xa9415182a70f0e 0x21f427483b51302) (w 0x15243e387e910f6 0xd3641488830486 0x90c4b48905027d 0x220c3e3866113be)) (q (w 0x6447b413f9052 0x41c1c180cd0512 0xc7c33481dd03b6 0xac3038a130cde) (w 0xc7e12187e910f6 0xa8c15387870a2a 0x4fc1508981054a 0x79c441834d0a02))) (q (q (w 0x20fc4148053003a 0x8ac2cb401d8f8e 0x170c516840a80a7 0x76176801c83cf) (w 0xd36302854d08ed 0xed64c3899f1261 0xe3c1a38421073d 0x181427081310c06)) (q (w 0x62228ac4a709be 0xf6c5f0463f8e12 0x1e1c561879c8ca3 0x88c4f146ed9052) (w 0xbd406382a50546 0x187433d814305e6 0x19d4482806300c2 0x182238ac2cb14fa)))))) (q (q (q (q (q (w 0x18c47b471d819a 0xa8c3088609019a 0x25fc60e82270446 0x1d9438a81070216) (w 0x5a40b3802b10f2 0x20a43f4887b10a6 0x1c5641f801d0476 0x145239fc1d9043d)) (q (w 0x171451d45158996 0xa8c28a88790bea 0xbcc15089810552 0x18bc4a1867b0e6e) (w 0x3ec1658675120a 0x214c37687150f4e 0x1f1c00e823b1052 0x140a28ac83f0b4a))) (q (q (w 0x5b401b431f863e 0xc7c07985fb06a6 0x29404f819304e2 0x260415282a3000e) (w 0x97c12e86ed0542 0x1f1c28a8883027e 0x20fc00e823b1052 0xd1c4f0401d85da)) (q (w 0xf42108091002e 0x137c27086030722 0x4cc09881450286 0x18bc30e89430e6e) (w 0x129c1658675120a 0x199201bc4cb01f6 0xf6265810f092a 0x2fb2048c3cf1245)))) (q (q (q (w 0x14f42d041318b8a 0x97e121866e827f 0xc7e33d89051419 0x141c28583450a61) (w 0x7600e88108723 0x1844210c1071831 0x1456063871c8a07 0x1372298c4ed0a0d)) (q (w 0x125430144dd88c2 0x2ec15082848bf7 0x13ac2e485ae8ddb 0x1f1a2e4c6e90312) (w 0x43c1da47159586 0x1c760878971092a 0x1e1e32186c508d1 0x1e7610082090ac9))) (q (q (w 0x167c2d08581142d 0x7417488108b03 0x1f1e27485b28f4f 0x155a3f4c5350b41) (w 0x1fae2748adb0e06 0x17a237fc6ff0721 0x253a43cc5050686 0x95c597488585d6)) (q (w 0x248e175896691d7 0x1e7a498c5c70f69 0x1c2c12649558552 0x1c2e24a8892849b) (w 0x45e3078629022d 0x20d2479c8f305a9 0x10fa4c0c6a90a7e 0x9324d1c2f905fa))))) (q (q (q (q (w 0xbda126c17b0132 0x274615289cb844e 0x25f6068897d09dd 0x45a4efc2a30c21) (w 0x27024fbc06900d6 0x27061878453078a 0x2b443b183c90ee1 0x27fe1f382d493f7)) (q (w 0x219a500c1670ed1 0x137c27184950796 0x29e624a8af29477 0x99e4f582670efd) (w 0x10bc56180c50ef1 0x299e0068a668eff 0x10ce367843308e9 0x23d2549c3c30abd))) (q (q (w 0x10ce54088f10866 0x114c22784a51211 0x1dd4154875c953b 0x2bb6154866095a3) (w 0x223a596c4950ecd 0x17e2597c7b301fa 0x12843494b45939e 0x14ec42e44a1894a)) (q (w 0x1f5a252c2fd10aa 0x10ca5bcc7bf15da 0x19ac15a4433821e 0x2e3e11d866e9713) (w 0x2ef643381050f49 0x17a25e9c1d10471 0x17e25f0c4ff09f6 0x3444154bed8a66)))) (q (q (q (w 0x4244f0487790ee 0x267c1c3847697e3 0x30062498adb1322 0x208a601c2710539) (w 0x189c0694c09821e 0xbe417d863681a7 0x18de1a4839e8c4f 0x26c30786290229)) (q (w 0x13761e284dc822b 0x6be23b81af08e9 0x183e15d85d70be9 0x184a314c3190a15) (w 0x15b44384c198082 0x25543db4c1b90de 0x209c154887492ab 0x228c42f8908983f))) (q (q (w 0x125444649098ffa 0x44408986129843 0x122e1ef848a9847 0x11ea1f1c3e313c1) (w 0x299a1b1c10d06c6 0x79a0e8c1d10402 0x79a612c29d001e 0x27cc2cf4c27853a)) (q (w 0x1d7c07d875493e7 0x3c3a78c269853 0x3400487ee984f 0x119443a400f801e) (w 0x11944274c2b8f0a 0x1dd42328752985b 0x137c2708c2b0796 0x30ae616878088cb)))))))) (q (q (q (q (q (q (q (w 0x1eca616c0c31565 0x12542324c31894e 0x30d660d86049867 0x196261bc3770b45) (w 0x1bc42ef46598de2 0x2cb456c8a3a8bbf 0x167a232c4651866 0xa544ae46f18732)) (q (w 0xcc435f867117ce 0x243fb42958cda 0xf6c5134009801a 0x2acc46887a88cdb) (w 0x1fde2b68ae68d7f 0x1032513c1810ad1 0x28ee18483711682 0x2b663c984571101))) (q (q (w 0x20fa596ca23111d 0x213a22bc78108ae 0x75c01c4be795de 0x21604286c68073) (w 0x1dfa0ebc1771669 0x133c56f46c784f2 0x2b7e2658ab28eff 0x2b321b1c4d106c5)) (q (w 0x13143284acd8992 0xc8e27d83228ca3 0x2d620efc17903bd 0x13f43834b3589fa) (w 0x132e26586648e0f 0x2392332c17b14ad 0x131438e48e5898a 0x132626484dc8e3b)))) (q (q (q (w 0x160226ec4cf16fd 0x131453c4235846a 0x16065dd8a3a898b 0x299a0d7c4cf035d) (w 0x15b444c4a3b840e 0x25ee4bd87ce94af 0x29e6420849d0f41 0x210a5acc9a310a5)) (q (w 0x1eca41fc83f08aa 0x212c3c987d3185a 0xf643484b7f9102 0x2d4e1868b5287b3) (w 0x15b460d8c130021 0x165e28f8b510b2e 0xeea1e9c3d307b1 0x27d21ecc5650426))) (q (q (w 0x2b1c09b4a7994f2 0x2b1e48289530596 0xa525a8c42b0c01 0xd644968a03039a) (w 0xd661ef8394852b 0x22e444084551135 0x20fe41f884e9827 0x30b65818aa70f91)) (q (w 0x264a619c1810e41 0x64c0d94c3981c2 0x177e32c85df053e 0x225fc4bf0f25) (w 0x1654049465985d2 0x1fe442e842a9877 0x30fe50e84f2987b 0x1dc25d8c1ed1761))))) (q (q (q (q (w 0x5c60c4c4182ce 0x12542b34c198312 0x159e47c873712fe 0x310e0bd817d0b65) (w 0x1e5202bc0570ced 0xf9c3e3467782ce 0x1f1e15889ca8f2b 0x6140c781830c49)) (q (w 0xc141cc8a42831f 0x6ca4e5ca89076e 0xd4407941b39386 0x92e0fb824a81e7) (w 0x170a1a8c2ed0001 0x12ea055c0a90156 0xfac1f14c458ffe 0x1d6e1bc875a87c7))) (q (q (w 0x311e17482eb1349 0x21fe3e884d510fd 0x2692624c4e50055 0x135c4334c4b85d2) (w 0x2d0a582cb050f92 0x3940154c4d86d6 0x311c0738a29189a 0xfd419640e585d2)) (q (w 0x21b2196cb3d0896 0x26a2626c7cf09ae 0x3960728c4f85d2 0x31463e984d710e1) (w 0x1e12072c2eb01c9 0x2212629c77909ae 0x13443e7488581ca 0xb745824c559116)))) (q (q (q (w 0x39644280e701ca 0x221644584cf10d9 0x21c2072c2eb01c9 0x1d9a62bc88f099e) (w 0x133c4b24c59899e 0xa642e1496595f6 0x316e20084470802 0x1f9e33c84d70fcd)) (q (w 0x2c5c53a85f90de5 0x9441404c5d8802 0xa6414985650b7e 0x289424284ad0616) (w 0x2e1c223818506fa 0x100462d84f313e2 0xa06072802b188e 0x1fbe33c84d10fdd))) (q (q (w 0x27c644784d10fa5 0x1ef640984d10f79 0xeda5c3c0510779 0xba43de4c5b8882) (w 0x11045c38c5a98bf 0xeec03f87bc970f 0xa061408c5e98b7 0x170a630c3f7088d)) (q (w 0xa02631c257080a 0x135433c428185d6 0x13543e7493f927e 0x13543e9487d90fa) (w 0x2ba42234c659102 0x2e344df4ae99452 0x1cdc46389cd158a 0x171c3008b8d89d2)))))) (q (q (q (q (q (w 0x39400886a30ada 0x5bc03883b898cf 0x28a422180dd08fa 0x12c4493864f069e) (w 0x319c3588c49095a 0xac34f869b0fce 0x30e4625828101ca 0x13443e840719896)) (q (w 0x5b43be43b9911a 0x1c60388c5e98cf 0x30e43f38377144d 0x312c14084f501ca) (w 0xba42d147e780e2 0x384574836d05c6 0x1c43f38b050fde 0x312c14084f501ca))) (q (q (w 0xde4026848880e3 0x28fc18545a380e2 0x2e3422647e79896 0x1c41bc87e6947f) (w 0xac2d184ad095e 0x1f9e26b88728b47 0x2ba63e884d710dd 0xe523f3c7e70fa9)) (q (w 0x171c51f4b8d87ea 0x17fc38c89be947f 0x16c0f180588e33 0x5bc15b806f001a) (w 0x26a438c85c50bea 0xf7c13a847d01ba 0x249c0f489c90a82 0x12bc18584b10ada)))) (q (q (q (w 0x26c401584ad00e2 0x1f9c624848f147e 0x31346288ae90502 0x1222006c5a31896) (w 0xa041be84f513f2 0x274a02cc071001a 0x2d0402c405b8566 0xa0427a800d06fa)) (q (w 0x1f52006cc5f00e2 0x103202cc89109a2 0x32037c3090732 0xcf45ba400d85d6) (w 0x24fc1bc83b715ea 0x253c006802b01ca 0x23ac2038c3e80e3 0x16c633808683c7))) (q (q (w 0x1f5461b89e5049e 0x21e015848f09ea 0x13cc2df80a30bbd 0x23ac12b840703c6) (w 0x2c07289b3010e 0xb8c3d384d500e2 0x109c27284ad0616 0x1c64a7800d0056)) (q (w 0x14f42be82371689 0xae431c813f1242 0x12b41858071141e 0x253c015842709ca) (w 0x3417187a709aa 0x2a84185407185d2 0x1394043c4af095a 0x1fba038c0710056))))) (q (q (q (q (w 0x1eea0f1c443170e 0x272c1928a43073a 0x1c60388c5e846f 0x1c213ac16b134d) (w 0xa06491807185d6 0x9442e2805b1361 0xa641498c530b7e 0xa04200844701ba)) (q (w 0xa7a149c071160a 0x15f44e780f30172 0x27245d185a10b06 0x1df406e816d0896) (w 0x171c17481b300b6 0xa4c3f382b91362 0x12b4257830b001a 0x123c25880e50502))) (q (q (w 0x1c4582802b1892 0x1f45b4400d85d6 0x271c0c2892c80b7 0x14401ac331006a) (w 0x25741988051877a 0x313c623800d01ca 0x20f426b87c0801b 0x36175800c80e3)) (q (w 0x1f640784cf1025 0x1ea205ccc590ec5 0x1212072c7a5099e 0x209a079c38106fa) (w 0x6ce00687bf09ae 0x1c603882e51351 0x146a140c51d0a2d 0xa4e5e78337005a)))) (q (q (q (w 0x20a214cc2a90365 0xa7e00687bf09aa 0x1cb42e384d50fa9 0xcf617289a4856f) (w 0xe663b284d50ead 0x343df84d11055 0xdec32b8034881b 0x13443e0442792ba)) (q (w 0xaa420644d19082 0x1ef417284d089af 0xa7a2d1c2430a2f 0x1b1c38a429f8552) (w 0x152c1b780348bbf 0x1c64626403592ba 0xf7c2e285390ada 0x9442fa85f918a2))) (q (q (w 0x123c14c89b10572 0xdbe15087e71892 0x237414382810bd5 0x2ec3a1873d0cd2) (w 0xcac628844b089a 0x6cc624848f17d2 0x160a140c5c715d2 0xac62484af03d2)) (q (w 0x1c9c52385ea8c73 0x18e41ef89bf139a 0x12bc2478a3f18a2 0x3134624802b0b8e) (w 0x12b4185828115d2 0xa060158c49095e 0x23431cc221160d 0x5bc15f819500ba))))))) (q (q (w 0x12c4257848f001a 0x140138c490056 0x17142fa80ef01d2 0x31341ef84030e32) (w 0x27241a985410ada 0x2924628853903d2 0x3414089b10572 0xdbc27b87e7091e)) (w 0x12bc256830b15d2 0x2cc490056 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(1,14794586003383372562438),(2,73148646149318090859724895),(4,98967590600871),(6,1499231),(7,981883686357368922),(8,1053922586415644778),(10,1094495120404373705),(14,117660227911766),(15,6937391252185562137352696987500616),(18,1094503917570736158),(20,8892398125847945208020),(21,1835103),(23,118210789040295),(26,8634116677871190270086),(27,247617326743437667335059791901),(28,128103306305670),(29,36574286156395327020269648),(30,3579078221850168516630),(37,129207314800782),(38,13892804747),(39,121510196502728),(40,8523364149786775699590),(41,1657386792259280913),(43,13892935819),(44,1089990967195222111),(45,129206509101195),(55,8929291605748087439565),(56,113260301639738),(58,118211392708743),(59,963866537256673375),(60,136904701190297),(62,119860593279071),(64,113812943659143),(66,932341339932188702),(67,1013431426891833551),(72,18777373921608059924081185396179214370),(73,15089945614031377539106),(80,9187577560622870315189),(85,133605830647955),(88,1032498819066746058076244385818),(89,10478165015062468829203),(91,9003002017000365203609),(92,981897978128883728),(101,28411823044005510452027406),(105,118477903405421912725274630),(114,981897978934190108),(121,8117553796213143863435),(123,123615100178952994481725446),(124,1058466323049701515),(128,13651113095330943262770),(138,1683603422718953213516427619811334),(139,1825580289944514897476308764278790),(141,707150362641645626),(143,3121499),(145,1121523315976560841),(152,1666466566462398514),(154,299616854756740847033538379810),(155,104575551798932480008347677),(159,136905372541104),(164,133605763907758),(167,118211393142943),(171,517946396499173398),(172,12685099164),(186,80273610948643),(191,91819019944070),(192,94018043199622),(193,98416089710726),(194,124804368777350),(195,1085496717511073962),(196,14905419600110310195234),(197,92918531571846),(198,95117554827398),(199,1117026308049682566),(203,9150422813659485626426),(208,190769227186202),(209,1324114368224616454),(210,9187573052624927580329),(211,1121524415823773900),(212,13355924648406880313355),(215,57491443542417847953778846112267059206),(216,819750800968704134),(217,113260301639734),(218,1049465169229701254),(222,208915330392172),(223,505134246415729269340753707144),(227,127243279689435022388150280),(231,136905372410025),(232,128105185681579),(234,9187523510829667803318),(235,1819518574713471015),(239,30225285546889652440727562),(240,1342130966025822218),(241,4422097670382173653300720228679775),(243,8966135553199758000274),(244,1049465171444646094),(245,1062978718233223343),(247,522480785271013458),(248,837765199746654346),(249,1053944578930204810),(253,3166841946426044148032764345832170247262806042),(261,17614299378252118969355661541422415882),(262,1094498968695120058),(278,277328793864097631546246447120),(282,1121528812594897041),(283,614091105900292573678773395663),(286,1414162722278776874),(290,9003105606939157643476),(292,11289668611578937106450),(293,2312442299146564760276648040136722),(294,282270278373146871828672757766),(295,1085496166949920910),(296,1121514518809747640),(298,1099011913835569335),(301,837769598330101906),(302,1089973376620331187),(303,517965638153986074),(307,136351656902713),(310,8855364996965891448886),(311,14630510679),(314,68009715197177801167052934),(315,12765561280205473407007),(325,1094503367748329685),(327,837771247530205330),(328,9187573055923731357870),(329,127008761372807),(330,74962330121229603585056975),(332,927828392777867321),(333,6510305368),(334,98968060395688),(335,963857189796831289),(341,12617969311018801094687),(347,8929187988865219993695),(348,136905439977673),(352,136351858475160),(353,3449203),(359,136905372827879),(360,136905574195431),(361,12618090910408166268950),(362,1558295504352436253),(364,136905372541043),(365,1288072926217846801),(366,118211392749703),(367,12765628834200219279389),(368,1288079525166702606),(385,14794739153262386675778),(394,11585654290203432935450),(398,28412671598735401207119889),(399,1445718706264399898),(400,4464621025928227258424),(401,297137347494716228791800496162),(406,986406529585561735),(407,12618090908207934595091),(410,1288077325875011598),(412,28723388447),(414,117660294824031),(422,940939005888312295069405503514),(424,1302622),(428,1035946125621264467),(431,4243215057748501389391),(433,12765628834200420605963),(434,12175256455500821782538),(435,12175328513094859710474),(436,6775141880085588885621298107613254),(448,8634067138824709456076),(449,29922832695026112912244742),(452,12618090910408166268998),(456,891425031574052344718489354278),(458,1035946125889749192),(460,963857191340335120),(461,282280555275775397087943393298),(463,297140974714950986839901093940),(465,1094492920844198035),(474,126039482614137331198418970),(476,1053962170176192607),(481,1058462474557808840),(489,122407908650548009959440401),(492,8707921662516351344815),(496,16443187292),(497,19109680895795185690677187267669344262),(498,136904768430172),(503,12470404365078758055954),(504,12470512451469814947858),(505,12470512453668838203410),(510,74960116147105199498666038),(518,119857371406390),(519,599232500292500700848365093064),(526,53332421509168),(528,117570471193471488694116358),(530,262473514573395310948597170186),(531,129208120172751),(533,279807395206457740615961870370),(534,16712007772),(536,1094503917571096746),(537,29319919527921814218432543),(539,299615645683329272013247643682),(546,8670902071378999722038),(548,118211594076231),(550,14020070494803673833564),(552,1012721393541574235948121702410),(555,7896044216647773003834),(556,27506272499040244306853919),(562,871584749101432061770966245470),(568,13208413748962376736809),(575,1585329197751664719),(577,62129588273200),(581,990912328102002771),(592,123314123386407213708361757),(594,1053962165746786371),(606,123160135155868),(607,1441283832355430512),(610,7785422939),(611,12618009843415447429145),(612,12987052816778924777545),(613,3579082725447916797974),(614,1585329197751697487),(616,981886983952130106),(619,981871588306313273),(622,12765628834750780792858),(629,194620672491619),(630,194621209395299),(631,1288077325875011610),(633,15705358563),(634,16242229475),(635,16242262243),(641,16616688732437931716369072554770653190),(648,128106460790951),(650,117570471175457090184601610),(651,119857371406394),(657,544988887534764057),(659,282280554205729115229634494482),(661,123615100291544634567647238),(662,13282160193960348811304),(663,13282196222757367775272),(664,108211921663782136115421222),(669,481935743771099215),(673,8855486620551492485288),(674,9150670556728431042760),(677,8634116677871190270156),(689,8670987641972487217325),(691,62128917299291),(700,14905473674646081077292),(703,4169446095850024706065),(704,8929282601847367581901),(705,132506856521932),(714,21475827765),(715,4103663826486239844900899282249403020452691985),(718,193138594659002634868287946758),(721,8043492048106783432755),(728,1878064824006098994),(730,208928684867637),(731,13892698187),(740,549957784193497929607120731413282958934050),(745,13724918087124272185396),(751,7896026205551489114135),(755,111225640025567413313937456),(761,1121530463808970936),(765,208914994700379),(766,123709890822301),(771,3539038),(772,14351864145614343323654),(773,508965587939622960),(774,14499438098204019736582),(775,136905506594969),(776,14315123789751604543522),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,3449143),(781,15101132957),(782,3514655),(783,3547451),(784,62129588387932),(786,1117026313418735794),(787,355821206282387470),(788,13208332681419566997542),(789,120410617782426),(790,3416349),(791,3514653),(792,208923920891996),(795,2434178864865653283477311055216692),(796,97314027569208),(797,120406858768467),(798,14499591230488700059682),(799,2028481148842970340620963707944994),(800,14794739135668052885538),(801,14499591248083033849922),(802,73450914556265487358607560),(803,990912324880752787),(804,12322848430735546228806),(806,3187015),(807,9187568551774012473544),(808,1585329197751689233),(810,21475270681),(811,14430101639),(812,1499230),(815,3350835),(816,770104),(817,13208386729564038815782),(818,2028404386284037923462673126735878),(820,3547447),(822,13577312603838504894481),(823,51681006338074),(824,127008023134415),(825,1085496716705767594),(827,1089957431218159640),(828,711649014735487006),(834,62129386946608),(835,1062978718568890507),(836,1058459725644292241),(837,3219787),(838,14647165200672710262850),(839,3285329),(840,14942313105852063088706),(841,15052993570294320398402),(842,3318091),(843,1085496717980852429),(844,2068998919981883390543564107759622),(845,1035908187906162790),(846,8707921672960638042284),(847,1089951383434608754),(848,8265069165717538734161),(849,1080944184179867760),(851,423388948615282714),(852,819754099772031030),(853,3514703),(856,1116972981198831736),(857,3187027),(860,1099011913835307155),(861,932356186829086859),(862,11437373169657520209951),(863,86446239585475346231975958),(864,3514711),(868,134704336044232),(869,4280153591239116816432),(870,492728548786953075409384194062),(871,3514715),(872,10551947485560669921311),(873,2028478672963555933725056765018140),(875,3394610777814538117142),(879,120960977551507),(880,109416789780668749611425866),(881,396364600662482975),(883,122408203798455938494070850),(886,1396217599444312114),(888,132504910127280),(889,1117026313418997970),(890,544992735825428536),(895,1010267275345448851108805279782),(896,3383659),(897,3416427),(898,3481963),(899,277331515939561726010775109666),(900,14942313113000029519938),(901,1117012562409168989),(903,113809588076679),(904,51681006272538),(905,8966198612941531087050),(907,16174678125),(909,3416435),(910,126042102344531422933901343),(912,1080993118353195178),(914,12416090204),(916,9150675058121249792105),(917,846824135148410040490903928854),(918,1089988765688963158),(919,29319919527915216276021265),(921,13355924648408021327914),(922,123709219758280),(924,601707171482019217629267410998),(925,7018540731792951807262755962609738),(927,792729752825872427),(930,522467590057222173),(931,837771247731761298),(932,13651113095330339184727),(933,7637771786870221488182),(934,1040448076048335047),(935,124806650757288),(936,1657386792460812368),(941,120410416210059),(958,121506236194840),(959,12322906976431257542726),(963,2434136767347830231678982132613144),(970,111829881547431942942285874),(974,129206173704365),(979,14362820694),(990,119858445664351),(995,175929980952593),(1004,391843407372533785),(1005,118211795427475),(1007,819735405792378934),(1009,837749804301860922),(1011,1089984370125455455),(1012,132506654941360),(1013,4243233078744483184682),(1015,8043492065152099991647),(1017,98416425255046),(1019,522479686363365468),(1021,132505983885488),(1023,133605831188693),(1025,1090003059340124272),(1027,1414162721943052317),(1029,571996609764109550677930729494),(1034,1116992770998689846),(1035,13872496542763753201720),(1036,12212194965348715659298),(1037,8966135548799832473746),(1038,208914994782253),(1055,9150593984536695742522),(1083,8043744286519219970071),(1084,931039112868096016611281748041),(1086,1035945572643422303),(1087,1053959971152937055),(1090,1035947774887903327),(1102,1040445326933483655),(1110,1099011914909573335),(1118,133605361377478),(1119,175938035580984),(1120,12322934001327489499206),(1121,196819561537603),(1122,196819561537571),(1123,3383655),(1124,3383583),(1125,2629919),(1126,1445707159513022486),(1127,15101173963),(1128,1288079525166702614),(1129,990912328974876819),(1130,113813010899089),(1131,3547457),(1132,25568935984),(1133,1094498968963571890),(1134,3449209),(1135,1085497260689260600),(1136,8264979067335235330075),(1137,1094503917638443206),(1138,34760196396652087829258262),(1139,1558298803491651610),(1140,1585320401054597151),(1142,8486484160886587252763),(1143,2892063),(1144,3506270),(1145,423388398255071261),(1146,51679127093270),(1147,51679127060494),(1148,3383390),(1149,6937420966373282454330931436748870),(1150,10551974509357457203214),(1151,3579064711049407315990),(1152,1053962174002225353),(1153,53332622901328),(1154,3383611),(1155,73450582456316567458594962),(1156,594245071879327059109264850984),(1157,133605361377415),(1158,3481959),(1159,4464634545523806421080),(1160,1121528813870399654),(1161,1058466873409683663),(1162,127008761307271),(1163,1094495670428688586),(1164,113812742267015),(1165,614054529363309102598229131288),(1166,3547423),(1167,9039999100585275711690),(1168,1121528814071611596),(1170,8523413684433464967302),(1171,136905439903965),(1172,1878064824006230066),(1173,517946396431818774),(1174,1040455773166624934),(1175,124523824041332733221929008),(1176,1089956879851757596),(1177,2629947),(1178,32439351525418),(1179,1044962122311065775),(1180,423364755332448270),(1181,486442092378849309),(1182,8965919312239735300122),(1183,7895918112562423578719),(1184,132506990272685),(1185,3514721),(1186,2892097),(1187,616564261504849560192244039702),(1188,3481935),(1189,66528171753520),(1190,3121200),(1191,119861130018911),(1192,1008886590141939808),(1193,3383643),(1194,1116992773615460380),(1195,2842939),(1196,3416379),(1197,2580767),(1198,127008023109834),(1199,3440734),(1200,2891824),(1201,119861130412127),(1202,8929206029652008542303),(1203,117661569892447),(1204,3383607),(1205,66528238829624),(1206,30790016974870),(1207,1612398074918617126),(1208,172635338530842),(1209,1292563883072208918),(1210,3449175),(1211,2810143),(1212,3383639),(1213,8486430102296889712670),(1214,3209985700644520189978),(1215,770096),(1216,75264229273503114548084790),(1217,9150593984536427307062),(1218,2892119),(1219,3416445),(1220,15101239453),(1221,1117015865104793657),(1222,262466865186225991416331452422),(1223,14315123807345938333762),(1224,53332622934096),(1225,120410952876179),(1226,13208954254035520340038),(1227,1094504467595583658),(1228,25503375452),(1229,3383631),(1230,2892111),(1231,3416411),(1232,118211393167502),(1233,1540282755446235158),(1234,117659422408799),(1237,990912328639307915),(1238,1117012564959494239),(1239,13208413754460270542886),(1240,1117005967889727583),(1241,1117010365936238687),(1242,1040449725651321031),(1243,69823804979453883109982342),(1244,8633787858466026315806),(1245,8929278060856559296542),(1246,8634085096041432768608),(1248,436896997912944662),(1249,16174620839),(1250,3481969),(1251,118210788909194),(1252,128107534688406),(1254,3383667),(1256,175925551767569),(1257,7785381944),(1258,3121515),(1259,486447590205521994),(1260,3039543),(1261,2028466290842674116885172300431366),(1262,4464634542775094444088),(1263,117269494108169190139822114),(1264,2028448957264014187361744988487686),(1265,2028404384168011861222355525255174),(1266,1116979576859156510),(1267,25503375468),(1268,1666398390298755122),(1269,136349642858551),(1270,32439351459866),(1271,3579064710499651502097),(1272,1080983767940464735),(1273,229264349069404),(1274,208915330392156),(1275,14955417426364607916704153666395979791),(1276,129207784136843),(1277,1080977169931051089),(1278,13872496541113814548536),(1279,12765664862997775114269),(1280,1008892638462214160),(1281,127008023109782),(1282,8671005662968670707912),(1283,13651108582383788974135),(1284,968390482010407062),(1285,1094501713648107550),(1286,1414193508872806426),(1288,13355960682153647882282),(1289,51681006338090),(1290,129207784546474),(1291,1121528814004502732),(1292,1040418382992457758),(1293,11437499272096421175318),(1294,1058466323049865370),(1295,13872496536164938219545),(1296,131953073455153),(1297,208914793455708),(1298,1094495120404078731),(1299,8670987639219748421766),(1300,118211393167510),(1301,127007486197961),(1302,133605831123122),(1303,1013428127551553686),(1304,1094495120404332698),(1305,3449191),(1306,1040449725315760270),(1307,968390482010407111),(1308,123709890977992),(1309,130304208887976),(1310,113813010899103),(1311,64984227434328242588016732),(1312,2842911),(1313,1117025214578606280),(1314,13825851550),(1316,136905439903956),(1317,13893189791),(1318,16711614569),(1319,833265998635532440),(1320,1121530463741853896),(1321,1914089222441615402),(1322,27649736796),(1323,1053965465691201632),(1324,1117012568180719711),(1325,981897980679020598),(1326,963883579619401744),(1327,117661570023519),(1328,1080981572138434655),(1329,7248511024),(1330,13893157023),(1331,98967590625448),(1332,7600896314770914394139),(1333,8855274911783164182555),(1334,127007486189727),(1335,436900847076180016),(1336,133605361377430),(1337,837771247731761303),(1338,1094498968963555482),(1339,129207314800838),(1340,114855996481561209680584762),(1341,16712106153),(1342,3468253625725281845262),(1343,62129386946577),(1344,53332622934104),(1345,34156102430733996644778063),(1346,11031450212346624032774),(1347,53332421525578),(1348,1053962173465329862),(1349,1099011915513651410),(1350,157783878352922),(1351,837768498281513018),(1352,132506856521949),(1353,8707921672962383143112),(1354,3984920108869878431818),(1355,1630365194696540234),(1356,136905372786864),(1357,810742502202261534),(1358,136129065544308750253478729796626371854365),(1359,995415928333787334),(1361,3473502),(1362,508965588745044048),(1363,981870484633411611),(1364,1121529914053157077),(1365,16174678121),(1366,13873392827809613414425),(1367,1094503917571063974),(1368,75264524642109965081100456),(1369,10551960980964509982742),(1370,64987548258139110620332170),(1371,1040449725517127830),(1372,1094503917638443174),(1373,12507189738243388162054),(1374,13577312604388663763017),(1375,986399382491603098),(1376,133604756594739),(1377,963870386016215063),(1378,13208413754460270772294),(1379,8377239354493023094520142769659930),(1380,13577312604388730871887),(1381,127006881423399),(1382,1585333595798102089),(1383,3375152),(1384,1116992772810154000),(1385,423388396711567382),(1386,145657470096019569166547312004427082432546),(1387,522470889397911640),(1388,8855401009271242760281),(1389,3407966),(1390,53332622901277),(1391,10551974491763392094230),(1392,1121528814071767261),(1393,797232803033186448),(1394,3121246),(1395,63778922938460),(1397,1089990971021189321),(1398,8120942647),(1399,8264979098123574673466),(1400,7785513054),(1401,7785398364),(1403,1450078),(1404,15906644173),(1405,1089984367642452046),(1406,1089950282781990928),(1407,8486321992267675230262),(1408,121510666248348),(1409,711654509138894875),(1410,119860593147999),(1411,59379802374192),(1412,6862891406993494630427),(1413,1094502817254269129),(1414,1058470171139195019),(1415,13208990287230585815110),(1416,66528238960696),(1417,136904701657257),(1418,423370803921633306),(1419,1094502817254269082),(1420,11437373169657520111647),(1421,63778922922040),(1422,1053929181807484958),(1423,968389380619190406),(1424,129207784562827),(1425,7933045807683017572498),(1426,130307229122760),(1427,940939013525358918276846411805),(1428,1711431086494081075),(1429,21475287065),(1430,14020606479783776976986),(1431,8855419025868774957083),(1432,1085496717980590253),(1433,1058466873409249419),(1434,277331515939597768003812868140),(1435,8966104026352293486731),(1436,4464535452035131523097),(1437,68008497531913405362946182),(1438,14430126215),(1439,1292583126337576989),(1440,1080993118353596618),(1441,13893189767),(1443,837769598330101899),(1444,8560329705974331457736),(1445,133605831221461),(1446,1040455772629491847),(1447,8855495625552529318092),(1448,7707602885632002750736850020007970),(1449,14428987415),(1450,116004987035722),(1451,1121528814205984944),(1452,1540348726613663766),(1453,10551960991959626203153),(1454,7490215850328657715346),(1455,6510313560),(1456,10551960978765486702617),(1457,14430027935),(1458,66528171720760),(1459,66526762164272),(1461,28413151371721600143802394),(1462,508965588342390826),(1463,14429634643),(1464,16711614581),(1465,16711065657),(1467,229269651202140),(1468,1116992773749981214),(1469,828762947891413043),(1470,931039717331005828323848421448),(1471,5801363422547628973613459480379486),(1472,2434178864865948503441732438204450),(1473,118211594150041),(1474,1121529913046376658),(1476,118479157797546218477649944),(1477,981871586695684126),(1478,8486488680436583743688),(1479,98412599402522),(1480,1089990971021230278),(1481,1085494518957547718),(1482,1085494518957662409),(1483,133605092409491),(1484,14430126239),(1485,1121523315976626377),(1486,9150679564477508780242),(1487,15052993577442286829634),(1488,8966203116541158547657),(1489,132506990485703),(1490,1121529364297343187),(1491,208928686153820),(1492,1094504467595583690),(1493,13208837113166275862626),(1494,118210789040281),(1495,67963555842068352477073370509482319890),(1496,1058470171944280203),(1497,680095226081304593),(1498,508960090515767375),(1499,916177787583101432530488442964),(1500,1630361895557636173),(1501,1085496717980950733),(1502,8043708243427744768027),(1503,13872496542762075299913),(1504,127008761258150),(1505,1585320401457315869),(1506,1324114368224616471),(1507,66528171769948),(1508,2454461274167221095462690596651042),(1509,13893156879),(1510,73450951463264434129682638),(1511,127008022642823),(1512,27649310768),(1513,1049436031634735248),(1514,1914089222441812010),(1515,175929981542441),(1516,130306826453197),(1517,7708107967586952862389626926022690),(1518,13577312603838975057999),(1519,1711434385029013561),(1520,206716307021912),(1521,175929444204585),(1522,1058466873409659027),(1523,9150593969141251276858),(1524,132506856513737),(1525,14429085719),(1526,136905372786872),(1527,120960977158219),(1528,136128068440738034159215693611858126782470),(1529,2454451369437538270945343481118754),(1530,121510733349021),(1531,136904768422005),(1532,136904767873081),(1533,262473513392650549699564290058),(1534,8560329705972183711912),(1535,3724368744495445259213762556098501381221564482),(1536,436900847008981018),(1537,134702188298408),(1538,1094495119531524243),(1539,29060178164),(1540,6863008500583537827867),(1541,16710877276),(1542,127008023060630),(1543,21476352177),(1544,129207314800775),(1545,9150666047630171045977),(1546,1121529364297343197),(1547,12470512453119216607250),(1548,16616688715104353277841031299877453839),(1549,1080992567254687822),(1550,6510018591),(1551,1117005969499996217),(1552,1053962166686457949),(1553,122407096840672632358789126),(1554,73450582451812417672675496),(1555,8966099522201434030248),(1556,6862891436128740794384),(1557,9150422813660022513722),(1558,981871590654828571),(1559,616566985978863333128791556303),(1560,1080949679992873053),(1561,72544220164500477556375686),(1562,14020606488586513776718),(1563,71032730817082911062605962),(1564,120410953146515),(1565,123624471516800691256827938),(1566,579390094561829717740479741992),(1568,1080950232500273168),(1569,203417369329699),(1570,8966135556498762973388),(1572,1802335),(1574,1035941174596911199),(1576,1080977170870698079),(1578,1035947771666677855),(1579,1080983771161690207),(1581,8043712772321508941919),(1582,8966135553749580972186),(1584,133605092925590),(1585,1094498968694874259),(1586,1080981568917209183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f429c84f51681 0x26c415c82510bf2 0x12b4257830b0532 0xa84002802b1892) (w 0x85401181b080bb 0x168428c83551386 0x2b2c2f540238a6a 0x27343348727050e)) (q (w 0x2d0427385ad0e3e 0xf7c23e80bb0046 0x3419584430896 0x88446c85fe811b) (w 0x7a45d185a10ad6 0x147445f42818886 0x1cf446b88dd0bd6 0x157c2b585ff0e86))) (q (q (w 0x234247828108fa 0x12bc256830b0b8e 0xa0662481b30056 0x111c05d8a1b00e1) (w 0x31240d98b4108fa 0x147c2f587310cd2 0x313427a828118a2 0x12bc18581b3011a)) (q (w 0x171c02e8005095a 0x1763f38c490056 0x7a427a847d1681 0x26c415c8a490a72) (w 0x12b4257830b00ba 0x21c002802b1892 0x2c8a002c02b1892 0x1bcc052825101de)))) (q (q (q (w 0xc2c223800d11b6 0x312420084ad095e 0xa64583405d8056 0x2c8c07785f91362) (w 0x15641108a310146 0x345d185a10ad6 0x13cc5858447091e 0xc2c45e832b00ba)) (q (w 0xac62484ad095e 0x17aa038c0050802 0x19a439382851582 0x147c56286f7118e) (w 0x942043c1b30532 0x314404389b107ca 0x123c02e84e700e2 0xc3458584470176))) (q (q (w 0xc2c45e832b189a 0xac62484ad095e 0xc2a02ec0050802 0x12bc002805d002a) (w 0x160158c49095a 0xadc247829f13a5 0xa7a02ec0051892 0x135400e4071800a)) (q (w 0xd5c54b833d1376 0x31942a0800d0a86 0x21fc29c887d0572 0x26cc524834f14ee) (w 0x12b4257830b00ba 0x1401589671892 0x21c3808a54810f 0x29dc43f856d091e))))) (q (q (q (q (w 0x31944b38a49069e 0xc2c02e89b30572 0xac00284ad095e 0x2a7c379405d9892) (w 0x2fa42c184f3069e 0x2692043c4ad095e 0x12c1a785a1042e 0xc2c4b3808714ee)) (q (w 0xac62484ad095e 0x275a046c00500ba 0xd5c23e86f309ce 0x259c2478327076e) (w 0x17425684af0616 0x140468c650ada 0x26920d9cc490056 0x259c194893f0eb6))) (q (q (w 0x312425684af0616 0x101c1db80050056 0x6cc27986f308fa 0x259c62484ad10fe) (w 0x6ce002805d0056 0x3124128c48f0c09 0x101c35c848c8503 0x15ac2b28057127e)) (q (w 0x1c9c2f585c50502 0x147c37788c7130e 0x139c186887d158a 0x2d3c53b8b430e26) (w 0x23463281b306ee 0xac4b38c49095e 0x144d9807100ba 0x3c40e982be80e3)))) (q (q (q (w 0xd542fc85f104e6 0x23600683270a72 0x17c415085c51635 0x3124038848f0bf2) (w 0x269403b839881e3 0x16ec2e286cb0456 0x123c1db83bd08fa 0x147402e808d09e6)) (q (w 0x31942b680f1069e 0x1c443f89671242 0x312425684af0616 0x10b202ec0050056) (w 0x1c402e8a77069e 0x12b400289670616 0x3124247802b095e 0x25741cb854a800b))) (q (q (w 0x253c624805d846e 0x3152038c005160a 0x1c44f88295147e 0x26b424783b909ee) (w 0x31244a78b0500b2 0x25745214077800a 0x145a078c397073a 0x1d0c0d9c6691436)) (q (w 0x290c05d856b0bfe 0x108c213844709ae 0x253c24780f10616 0x26b462485c7081a) (w 0x2a4a0e9c005160a 0x2c146248309073a 0x6cc3984237800a 0x1420684d70bd6)))))) (q (q (q (q (q (w 0xc2c21184470176 0x315427a851f046e 0x26b462485c7084e 0x2bac03b81d313e2) (w 0x1402c894f160a 0x6ce00287bc80ef 0x13c0c183bb00fe 0x17142dd85bd080a)) (q (w 0x15b424784d713ba 0x147c27983b91892 0x1dc32b803518aa 0x1c44f8894f160a) (w 0x253c4808005135a 0x1fca038c005160a 0x111c2df855918b6 0xc2c1fb84290ffe))) (q (q (w 0x109c32b80f11486 0x2c1403b80711892 0x2d020c1c005129e 0x1ffc37981d3809e) (w 0x18145e489fc846f 0x23144618ac508e2 0x19fc463898711ba 0x274c179867b0cfa)) (q (w 0x27c428f823709ce 0x135c2138c550306 0x1dc4d6840d091e 0x31245828071129e) (w 0x195c0f14071800a 0x1c419283a31452 0x14582894f00ee 0x1c6c2d1810080e3)))) (q (q (q (w 0x2e4418685050dde 0xa842fa85c50852 0x147402c84e9081a 0x144a78071124e) (w 0x231c5d540779892 0xbcc0ab867b0176 0x1dc3de82e509a2 0x315402c84e9081a)) (q (w 0x3124493851d0772 0x2c140388657006a 0x312202cc005129e 0x1fcc2e140778ffe) (w 0x1fc3f78405088e 0xc2c1cb83bb0f7a 0xd4279805900ee 0x31244a78b050cae))) (q (q (w 0xf642cf4059800a 0x6fa03bc397073a 0x5bc15f807b0466 0x3bc07480390016) (w 0x108c21484470bea 0x14fc0d980770616 0x186c624800d124e 0x1c458280590cae)) (q (w 0xe6002894f0056 0x111c2fa8a730b7d 0xb9418583f70852 0x3401c81b300ee) (w 0x2c1403880591892 0x1ef201cc005129e 0xe741dd85650436 0x2944214830b072e))))) (q (q (q (q (w 0x312402c84270072 0x1c4002894f160a 0x1660b48b008073 0x28a402c865701d1) (w 0x3401c8aeb0746 0x253c0158b051892 0xbb403e4005800a 0x1662b68c3c8073)) (q (w 0x15b4038c4cf1119 0x214203bcc571836 0x1c4437407d894a 0xac51c8c4880e3) (w 0x66455c888481df 0x13b42a381c708e2 0x10ac37481b70066 0x17bc53f846707a6))) (q (q (w 0xaa442887e5086e 0x2374115800d14b6 0x1dc62b856d09fa 0x29642e885cf0b4a) (w 0x21543f684368307 0x17440c184cf00a6 0x14e62b8a590b9e 0x27b41cd854d08f1)) (q (w 0x21bc41e80b3177a 0x254c4e984ff10ce 0x261c302862d0cf6 0x2ce07282f30cfa) (w 0x2c407f81030c11 0x66c0a4822f001e 0x15cc0c48033038e 0x133c3f6888d1082)))) (q (q (q (w 0xac4c786910166 0x19fc03e800d14b6 0x181403b89d309fe 0x394179867d130e) (w 0xb9c29b81590442 0x10bc2cc8a430b3e 0x171c0b280b90582 0x15ac4b285d10b9e)) (q (w 0x1814038857100ee 0x119c179867d130e 0x178c00281630efa 0x3124247861b13a6) (w 0x3452d82a90056 0x1dc46f80ef14b2 0x19f44c386050ad6 0x3452d82a905e6))) (q (q (w 0x312424780ef14b2 0x1c64b289d28067 0x15ac5e68a4300a5 0x231c4c389c50c0a) (w 0x19ec33e867f0d02 0xbcc4e9877d0172 0xaa4002816302ca 0x123c52c800d14b6)) (q (w 0xcc077802b1892 0xaa4624848f00e2 0x340778a5b14b2 0x14e51c84e48067) (w 0xce01980ef12c5 0xe5c038ca3d0291 0x1de01580050066 0x1dc2a5828b0981))))))) (q (q (q (q (q (q (w 0xcc002802b02be 0x58c13382f280ef 0x235c002800d0056 0x139203eca230e86) (w 0x224203bc02b00ee 0x2bf440188b30afe 0x1744e989310b8e 0x99c0b2815f091e)) (q (w 0x34015800502c6 0x1dc019802b09ca 0x22e402e84e480ef 0x1edc3ba89eb0afe) (w 0xac0af816302ca 0x20e44498033000a 0x17603b88b5001a 0x1403bc0df172d))) (q (q (w 0x16c32b818f0163 0x12059c0050066 0x2bf44e940b99732 0xc2c21180b881cb) (w 0xac272803301e2 0x13940e980b881e3 0x3c421384f50056 0xce019805d0166)) (q (w 0xca02ec18d1865 0xb9c00e403381de 0x34019826f0167 0xac2728a39000a) (w 0x1400680b28067 0x141958b6281df 0xe601c800481e3 0x1401c832514c9)))) (q (q (q (w 0x3be13780ef0066 0x22a41e6822b0c15 0x3fe436876d1156 0x27142cb88030c05) (w 0xbdc33e8681130e 0x5660a889c88207 0x100c0814183800a 0x3174223832d01ca)) (q (w 0x54c07f88211442 0xc14176814d02a2 0x140b1826702ca 0x2a44279800d0056) (w 0x140b182c10306 0x1394078848f001a 0x39601980ef0056 0x2d042b586390b41))) (q (q (w 0x29c423e84f50abe 0x99c0c18151088e 0x123c006800502c6 0xcc01584e501e2) (w 0x172072c0ef01ca 0xbb452f405d830a 0x21ca072c0e5000a 0x12078c88309a6)) (q (w 0xcc0728325029e 0x3bc043802a81ff 0x62a043c03301ca 0x15f42468239080e) (w 0xd3c5d185a10296 0x29dc025805b147a 0x3bc015816506ee 0xcc00280e50102))))) (q (q (q (q (w 0x29b40024081810e 0xeea043c0e50066 0x14379815308fa 0xcc04384f3060e) (w 0x612081c0ef01ca 0x16c5a1814b180a 0x141bb804b169e 0x3bc0728033060a)) (q (w 0xac27280810206 0x140a9824e8103 0x287a019c0e50066 0x1cb440188dd0e52) (w 0xbcc4e9867f0b8e 0xac002816304ce 0x54c0254103801a 0x22d403e88b88297))) (q (q (w 0x21c0a580330206 0x394077848f0efa 0xac002816301fe 0xce01584e50102) (w 0x5441768a7114bd 0x22f203ec039000a 0x134c4134081936a 0x1702043c00d1052)) (q (w 0x17541fb85f50e8e 0x1304467807081cb 0x57c580800d01ca 0xd427980b1000a) (w 0xac019807d0cae 0x1c61738004806b 0x6140a88697145d 0x1c401a805b00ba)))) (q (q (q (w 0x2c403e80050cae 0x1400680b30056 0xd601584e504de 0xd3c2dd83e10bf1) (w 0xeec1de84f308fa 0x52c51c8153011a 0xcc0158005091e 0x16f201ac07d006a)) (q (w 0x16e2fa8a7b149e 0x28e201ac0351891 0x1401c892702b2 0x6743ec40718056) (w 0x1f9443688650856 0x261c1e6860510a2 0x173433e822b14fe 0x274c1798a610b96))) (q (q (w 0xa9c19f82b90a72 0x297404380f11472 0x594493851d00e2 0x140b1877d091e) (w 0xd4019802b0072 0x292a01cc02b09ca 0xe457580b9009e 0x340598035000a)) (q (w 0x2992006c26f000a 0xd44938a39069e 0xe4015800d000a 0x288c42540058066) (w 0x14272400d9092 0xfdc1ca40058056 0x8ac3af402b9552 0xd61768a208067)))))) (q (q (q (q (q (w 0xe61ca84f11035 0x2232038c6851069 0x267c23a807d965a 0x2de2043c005130e) (w 0x2ddc319408d800a 0x1d9a058c8c90cf6 0x1456988f700ce 0x1408784748167)) (q (w 0x304153831c8173 0x5ac3c0875f0456 0x1d7a072c00502d2 0x2a440b589c91766) (w 0x3be00285fd0f82 0x11944168b67113d 0x1417a86831286 0x8844f9867c81e3))) (q (q (w 0x3c613380f105e6 0x1de207fc00511e1 0x143e587d70a46 0x2ec5b780868207) (w 0x41198766810f 0x1f2455380b105b6 0x4145b540b1800a 0x14310414b800a)) (q (w 0xce0ae8032829b 0x1e84006811f05bd 0x2e3c49e411f9092 0x1ffc260414f800a) (w 0x54e5e684f1073a 0x20aa0acc105029d 0x141a8418395da 0x19ec2e28ac68317)))) (q (q (q (w 0x63600282f313a6 0x66e0028659183d 0x171429983590e89 0xa840cd85f50bf2) (w 0x1f143d28bbd031a 0x2c0c0a7418d90ce 0x224a0d9c18b091e 0x167a0dbc0050306)) (q (w 0xac26080b115f2 0x6cc00082e9036e 0x123c0c58b01031a 0x304466402b800a) (w 0x2912058c0051656 0x1e14058882705d2 0x219c3e2810f02d2 0x17f457b813e831b))) (q (q (w 0x53a0d9c005011a 0x6cc24781bf821e 0x30405941b385d2 0x6cc3e487891056) (w 0x2ce0b5816905d2 0x29120d9c9710769 0xac0c5818d0166 0x2ce002897e8057)) (q (w 0x63618283070975 0x71e30182211299 0x16c1ce85c50b3e 0x2b8421184f30976) (w 0xbac0a880f1088e 0x12f40ae815b091e 0x175c168405b8056 0x74e0ad84bc81e3))))) (q (q (q (q (w 0x167c2cc820117a5 0x13c25d839d0aca 0xe20f1c18d0846 0x5740f1403980ee) (w 0xb1417682eb0072 0x16c015818d097a 0x30744c38bde8073 0x16e0028adb1502)) (q (w 0x2f34278839d1889 0x8844f986da80ef 0x1d5c1e5841d09c2 0x57600287cb0f8a) (w 0x108c214861f0629 0xe7430284bb0e86 0x6ca0f1c48f0ad6 0xbd433d867d120a))) (q (q (w 0x43c0f1859f0442 0x576002848f02ba 0xe7a081c1670205 0x106c1e083c50b6a) (w 0xa6c4c888d7130e 0x143038adb098a 0x1f0c3e281030bc2 0x12f42d2848f0f96)) (q (w 0xe424781bf02ba 0xa8431841038056 0x1456d8c1d130e 0x221c3e4805b1126) (w 0xac01c848f0206 0x43c0d080b88057 0xe5c3ce87fa8073 0x1401a897e8207)))) (q (q (q (w 0x1f4201ac02b02ca 0xd43e9815d829a 0x2a0a01ac02b091e 0x6fc01a41a1800a) (w 0xcfc5ed4035891e 0x2b9403e41b38bfa 0xac247803500fb 0x13245ed4035800a)) (q (w 0x22643fc88b1116a 0x12fa0dfc60509fa 0xf7c3e988b91706 0x18140df853b0ada) (w 0x250c0878c35094a 0x23c40a788d7130e 0x123c002860715b6 0xac247803500fa))) (q (q (w 0x6cc3d24035800a 0x2b6c0ac88d7130e 0x2144435848f0c0e 0x21c443a80050fca) (w 0xe2c1c7873a80fb 0xaa417881fd166a 0x173c3e982eb106a 0x1814301833f021e)) (q (w 0x217c3d985fd029e 0x56401a807d0a92 0x267c30388d7091e 0x23c43558adb130e) (w 0xe0a0d9c0050056 0x1414284879f033e 0x15dc2e8831105d6 0x147c08981111606)))))))) (q (q (q (q (q (q (q (w 0x53c302860317b6 0x1e6c3d18bd70f5e 0xd403e81530f5a 0x181c46b848f02b2) (w 0x257c5198adb130e 0x44600281b30056 0x1fd42fe833f0855 0x13b456241bf90b6)) (q (w 0x2f6c30b83110dd6 0x6fc28f88c51186 0x15dc27e848f17ae 0x78e0af8110837f) (w 0x17442e78025037d 0x53c3028603021e 0x235c2a485a5091e 0x28cc56d89870c0e))) (q (q (w 0x4440f1800512be 0xac01a807d0366 0x43c0af87d6804b 0x56401287b7029e) (w 0x56c25f4025891e 0x1f94105407d8fa6 0x6ce26481348223 0x26ba0dfc8970fea)) (q (w 0xc44611882d033e 0x231409a81890992 0xbec08881bf0a3e 0xbac1ca83df08e6) (w 0x15dc2e884fd0226 0x6ca088c0050aea 0x1f143e587c30f72 0x1f45eb810f0222)))) (q (q (q (w 0x53c3028603021e 0x261c4cf860711ae 0x28cc478894315b6 0x159a03ec00512be) (w 0x227c45c8111800a 0x12f40c6807700fa 0x1524015848f004a 0xc441b44025806a)) (q (w 0x2f340c4888b0d2a 0xf1c2b585770ba2 0x2f6c30286030602 0x235c4c386ab17ae) (w 0x123c3038adb11e2 0x1fb444488550a92 0x224c447800510ce 0x96012802b006a))) (q (q (w 0xae24780051815 0x2941474025804a 0x18cc4ac871c806b 0x17c428685ba80fb) (w 0x4d658e87d28227 0x226a0a7c0051321 0x9ec28541b394ae 0x219c1e4888e837f)) (q (w 0x8061ae8a9683c7 0x170a105c00511f1 0x8de223881b014a 0x8e600289730285) (w 0x1f4a137c2330fd1 0x1842140c7c50792 0x2c0c165428b855e 0xa6600284de851f))))) (q (q (q (q (w 0x13043fd82210165 0xe542868582853f 0xc2421187ff0886 0x80214fcb01053e) (w 0xf7c38086f309ce 0x212c00681a10e6e 0x1982006c83d1092 0x99c33041a1800a)) (q (w 0xb940a442b7800a 0x123c012800d0573 0x3614f8b01097a 0x1456d808711e9) (w 0x3f431087b0810f 0x140468087165e 0x1c0c2e286e0810f 0xd7456d87f70a76))) (q (q (w 0x8044ea8a228583 0x80641e88491096 0x95424782e7010d 0x10a43ff84e70402) (w 0x123c14f800d0846 0x23cc3e0400d804a 0x2c041ca83df0316 0x1401287a102a6)) (q (w 0x8062118394810f 0x522043c0870019 0x13041ce839703d6 0x80404384bd1602) (w 0x36580800d02a6 0x9442082e30305 0x36002800d1126 0x1f02043c0050581)))) (q (q (q (w 0xb94176883d023e 0x2c04012848f0292 0x210208fc4bd053e 0x2c04012811f0572) (w 0x1456d411f897a 0x52212ac99f0307 0x13c2b287fb0422 0x804260839d072a)) (q (w 0x12f4580811f02a6 0xa7e0028af28293 0xe740a4891f14a1 0xe54100804f0982) (w 0x2c04006811f02a6 0x12e45f4830a801b 0x14000404f896e 0x210c1ae872e823f))) (q (q (w 0x20f442487c10ebe 0x526002848f05ca 0x5240b382e517cd 0x34012804f091e) (w 0xb94420404f8316 0x2b84012804f0293 0x452027c0050002 0x11cc26e803f00ca)) (q (w 0x1b644cd8953075e 0x141ae83cb09c2 0x456002872e80cb 0x1b320a9c3df0891) (w 0x14223844b07be 0x3be17680ee8573 0x8cc3af811500c9 0x3bc25d88430ff6)))))) (q (q (q (q (q (w 0x20f4424883b06ba 0x4bc012848f0fc2 0x13c27987ff001a 0x13e002800105ca) (w 0x13c42082e51025 0xb9408f404f804a 0x3be172800080cb 0x45619b81ad0a35)) (q (w 0x20f4424848f010d 0x13c01280ef1096 0x940a4804f800a 0x2d6a027c04f1026) (w 0x1e043af861d0182 0x208c0b4816b11e2 0x20f417682e90f82 0x74c5774087800a))) (q (q (w 0x4be012884f091e 0xaa40978c1d0f81 0x94421884f1046 0xbac02d87c0825f) (w 0x123c0438843025e 0x4012884f001a 0xe5c0f54087800a 0xb94043412f873a)) (q (w 0x17e2043c0050002 0x52629e813f181e 0x1f040a480e51095 0x181c46b800105da) (w 0x940028823107a 0x14077800d0bfa 0x360028659010e 0x8443fd84cd1095)))) (q (q (q (w 0xe5c1ce848f0aca 0x14421883d0002 0x12ec01288f90db2 0x63402780770402) (w 0x47a000c005001a 0x80425d8001025e 0x13c006818d00ee 0x3600286588003)) (q (w 0x1d72012c00512bd 0x145b3404f82ca 0x21e172880880ef 0x21d2072c0050d4d) (w 0x66410f40ef95f6 0x51c143822100be 0x235c48e866905ee 0x140a1412f800a))) (q (q (w 0x51e00281468287 0x138a0c6c0050871 0x140a241d3800a 0x5060028140828b) (w 0x11d2143c00508ed 0x1423942c1800a 0xbde00284e0858b 0x10fa188c0050879)) (q (w 0x1421d4315800a 0xca6002847a863b 0xeba196c005125d 0x141d84337800a) (w 0xd4600283ac867b 0xeca1a9c0050755 0x1449c4355800a 0xdbe00288f686b3))))) (q (q (q (q (w 0x29ba1c1c0051529 0x1453e4399800a 0xeae0028ab28747 0x2bc21d6c0051671) (w 0x1430343af800a 0xece0028aa28763 0x2eba1b4c00506d1 0x1458a43b5800a)) (q (w 0xf1e00288fa8773 0x2c9a1e6c00511e9 0x1432443d3800a 0x1036002893a87cb) (w 0x7a20ec00517fd 0x14481401f800a 0x10b60028a12884f 0x2a9209bc005026d))) (q (q (w 0x140f74439800a 0xee002803a83df 0x2d8221dc005121d 0x14573443d800a) (w 0x11260028bc6887f 0x2db2232c0050cdd 0x141a64467800a 0x11c600287ea869b)) (q (w 0x3002219c0050865 0x143884473800a 0x11de00289a288eb 0x97a065c0050195) (w 0x1435f425f800a 0x11ee0028b7e88f3 0x1bd223ec0051785 0x1456e44a5800a)))) (q (q (q (w 0x12be0028b58895b 0x2ed225bc00515ad 0x1419044b9800a 0x160028ad28643) (w 0x1efa25dc6c10621 0x52a25ecac30bbe 0x175c612414b893a 0x1e742cf44bf848a)) (q (w 0x25dc18a44c98afa 0x18cc4cf82c0899f 0x50c4688b0889a3 0x1356033814689a7) (w 0x24b226bc36b12b9 0xcc41bb84f7138e 0x2d4c19e44df86f2 0x138e47782f689c3))) (q (q (w 0x1a4a285cbeb0651 0xafa28bc45f08c6 0xc3419e427384e6 0x150646582f28a47) (w 0x150e33d88c90755 0x3ec17a88cb0289 0x152e1bc869e8a8f 0x17e42fa853d0d91)) (q (w 0xf0424982f68a9b 0x15fe07d81448acf 0x160e20a809b13c1 0xbda2cbc403156d) (w 0x82454c45a3933a 0x7141914209859e 0x170630e81428b77 0x60a2e8c91d0761))))))) (q (q (q (q (q (q (w 0x235c1d845df930e 0x17fe36a84aa8bc7 0x146a303c9850621 0xf9c194451b8356) (w 0x188652083288c17 0x2b8a318c16d0ee1 0x12c2b4808b0426 0x24740a2408b86ee)) (q (w 0xaec53342138d5a 0x58c3c94639857a 0x1966121884a8c93 0x17e2330c3570c15) (w 0x7e416641cf839e 0x1a0617488348cdf 0xa22342c2eb1069 0x7a42f846958486))) (q (q (w 0x1022168c2d10d3f 0x84c19b4409881e 0x103e2998b488427 0x1886087862105c1) (w 0xb02353c20b17a1 0xf9c18a46ad87ce 0x11e426988408d73 0x134e24782f688f3)) (q (w 0x179a35fc9c50765 0x179e1d986a7138a 0x199a0acc49d02b1 0x1b0418a45c18b82) (w 0x16c62d881828ccf 0x1264194836317e1 0xc6c187899f0936 0xd7422c81830a76)))) (q (q (q (w 0x13fc27c81ee861f 0x5e40be85568637 0xc6c17c830e8933 0x1c0c24c83e708b2) (w 0xc52187c35d0306 0xc6e19481410752 0xeca21ec0fd0879 0x294c1d944999292)) (q (w 0x14ee24a82988937 0x17c2363c5370b41 0x9cc2fc46c98a1a 0x1c141d942738be2) (w 0x1b362b683ae8d97 0x1d3236dc90d0765 0xdae1dd83bd06d6 0x402370c3db05ed))) (q (q (w 0x8ac33646ef8b8a 0x1bd615481a08cdb 0x121a24dc35d0935 0x204216bc5b905ae) (w 0xca200ec01d05ca 0x20cc1f385b986ba 0x181237bc82b104e 0xe5c1db47018bbe)) (q (w 0x104c02189e08e23 0x11cc09b8277012e 0x18740a280170d9e 0xd1c07d83cd01fe) (w 0x278a09bc14f16be 0xb34020801703b6 0x3fc30e83cd028a 0x1a4a13bc18312b2))))) (q (q (q (q (w 0x2ab238ac44f08a6 0x53a38cc67b0e4e 0x8ac059471d894e 0x12ee25d80fe8e53) (w 0x171c21f472d8632 0x88c113828a887f 0x263a145c2f505e6 0x121a397c3d107ae)) (q (w 0x1a8a398c48516ba 0x155a070c0e101ce 0xaa442740e78d96 0x223c087884a8d97) (w 0x1cf61c987068e77 0x10f21dcc2430771 0x256c403443d967e 0xbfc2a8885c8e8b))) (q (q (w 0xaa460e474785f6 0xba437a88368e9b 0xf7c19447639176 0x43c3198671133e) (w 0x137c05d889111a2 0x1ec51a8a0306ae 0xbb43ea82e5109a 0x2344087850a89bf)) (q (w 0x12c36688b28a17 0x29442e2850b1122 0xc941dd83570b0e 0xec44cf891d077a) (w 0x1ec3b184df0306 0xbb43ea82e5109a 0x81c2ad81f289bf 0x6d402bc21f00ae)))) (q (q (q (w 0xef42d0859f0662 0x22dc11980750776 0x1ec17482e509be 0x121c2478a2280eb) (w 0xc5402583df1166 0x1b4406880f51122 0xbb441b87d509de 0x6d61de830d05d2)) (q (w 0x1c04300841f0ba5 0x220a0f9c20b0e6e 0x1d603a807b036a 0x1ed417982a70ced) (w 0x19ec0c587d501f6 0x199416541b58416 0xf340a280cd00d2 0x87e1d8861f123a))) (q (q (w 0x1b0403a8873036a 0xec407f8737123a 0x1f5445288610416 0x1dcc17488370316) (w 0x8a41158225103e 0x15a03ac84d0166 0x167c1dd83bd0a22 0xba4119807b0b42)) (q (w 0x6d62e882e080af 0x1d445b8057023d 0x1446281814489bf 0xb741dd84030a95) (w 0xb844418891088e 0xdbc48e80bb01a2 0x152e0c587d50762 0x277a2e8c13d0595)))))) (q (q (q (q (q (w 0x17441e6896d0842 0x17461d8861f0cca 0x27442e882230165 0x184031820b0cf6) (w 0x200445288610a96 0x14422a5c18b0faa 0x2cc48e80cd0446 0x218415183b106de)) (q (w 0x62c3ea8801114a 0xba441b89d105e6 0x20dc2a5805f0bc6 0x1dcc426811f05d2) (w 0x7b42b444df89be 0x142c441451186f6 0x7f439e450b8da2 0x171430086030a97))) (q (q (w 0xa8c15488bb0bea 0xbd417982a10382 0x82c400867b0e6e 0x47c2a482e9106e) (w 0x3d45f788908ba7 0x7f4166849b0aaa 0x1c0c1d8861f03ee 0x704179449b8306)) (q (w 0x82c33d821f0aab 0x22940c587d50166 0x1bc4244421f90c2 0x87c07a810f1122) (w 0x2cc11087fb0936 0x142a10fc18b0faa 0x126e0c587d506ba 0xa84154854d1175)))) (q (q (q (w 0x82c33d838105e6 0x22dc10f849b1122 0x1b3c40f82e9106e 0x22cc1d8891d01fe) (w 0x137c43980750ba6 0x123c380421f909a 0x167c2b5821f0703 0x1d445b80b30442)) (q (w 0x87e1bb8b0c80eb 0x112a24dc0a30c8d 0x30400244df8a46 0x32e15380ca8a17) (w 0xcd2291c16d0ecd 0xa722a6c0d1099e 0x1e54432422f845e 0x219c439886f10da))) (q (q (w 0x178e4de88968ba7 0x1f443e28bdd0fa5 0x2d7c31d831c8c8f 0x1ae231dc02512ea) (w 0x40444646778632 0x1ae656c889a8203 0x226a378cb8b0f95 0x53a350c9fb0d42)) (q (w 0x24a40c147638de2 0x1d963ea87cf1376 0x1642219c4950865 0xc423b9c341068a) (w 0x1d141d5477d818a 0x2e42d585fa8f0b 0x25644cf89870596 0x1254170810f0c66))))) (q (q (q (q (w 0x1e7622a82988173 0x16823dac45503a5 0xe7403747bb8a7e 0x3ce4d580f280df) (w 0x2fea100c3070401 0x2b4223439d82f2 0x160e17e85828f7b 0x1ef21f1c2fd07c5)) (q (w 0x5843af47bd814a 0x1f9e15487be8fb3 0x10323f4c9450f39 0x46c3d0440d8ada) (w 0x11ac24784a70912 0x250c0e9872a8fd7 0x16fa395c0ff0d82 0x17540894035806a))) (q (q (w 0xb061ef82c08227 0x166203ec07d11f9 0x28542bd859f03a2 0x1e24060882a83a3) (w 0x1e04159884e8b33 0x219c087883c8fdf 0x43c2dc47f78f8a 0x1e2c28588428b73)) (q (w 0x142e3e58887105a 0x200620287bd0b85 0x170a401cb4703e1 0x1f5a407c40504b2) (w 0x1b2c41147e78fce 0x20d415488b88d97 0x4de24b81369023 0x24a24bcb0308e9)))) (q (q (q (w 0xaa417948138546 0x1d5a41bc8931053 0x2ba3abc7d30456 0x1254433484d81ae) (w 0x8be118822e90c3 0x1092432c3190319 0x28ec2b44425870e 0xdf459b48738abe)) (q (w 0x21fe1e4884a90fb 0x220e2788b1310e5 0x282118c2310f75 0x6142e140a18bae) (w 0x111c24387f30146 0x245c2008b3d06fa 0x21ce05088728f77 0xa640e983c5173d))) (q (q (w 0x22460fb839c910b 0x22ce16582c9008a 0x1b4a0fdc34703f5 0xe5c51b46d38726) (w 0x2121cbc3bb077a 0x2006279811f1002 0x22ee247814d0fa5 0x17ca45fc4490fad)) (q (w 0xa843f386030b8a 0x22ec0c181a1130e 0x17ce505800d091e 0x125c39b899f0699) (w 0xd36581820b0306 0x5763e9848f02b9 0x22ee3ea848f117d 0x7ac08f48bf8be6))))))))) (q (q (q (q (q (q (q (q (w 0xf4c3e082c506ae 0x28e43e48183133e 0x17f43cc83b10c3e 0x1cdc302856b0faa) (w 0x123c2f9815d0416 0x17d4376844682bb 0xf7c1f385ab003a 0x22fc30185c502ba)) (q (w 0x82c1d887370cd2 0x1efc51c87c9091e 0x57600685f30faa 0x5742f98c151175) (w 0x7ae2e2829e82bb 0x22ea1e9cc070761 0xa840d0402b8056 0xc2c0818a9a8be7))) (q (q (w 0x17e42ea85d70a7e 0x40e01585f30bea 0x171424781c70ff5 0x13cc3ff830b0bea) (w 0x71e081802b02ba 0x9140008801072d 0x13cc3ff81c707c2 0x57451c848f0206)) (q (w 0x15ac128402b8056 0x177c0ae802b1486 0x3f458187a08057 0x50a07ecaa71082) (w 0x116c38c410389a2 0x71e604882a82bb 0x223c45887951155 0x2572128c881116e)))) (q (q (q (w 0x1282028c65700a2 0xe5e17b88e908a6 0x141a1f0c2b30eed 0xc2a250c1c50376) (w 0xf6c38e44d1827e 0x2ae27880aa8a0f 0x175e1fb8b1f1459 0x211a2efc9eb05e5)) (q (w 0x20ca376c84909d2 0x17c2a6471995fe 0x2d5c0e48ab08eef 0x115421347d59222) (w 0x200608783288ff7 0x226c44c85e3152d 0x22943a4887a916f 0x1d2627f84f91112))) (q (q (w 0x1ebe3c781690f5d 0x1f3c3e487950fa1 0xbcc46588d090f7 0x1c3e013870e914b) (w 0x28721bdc37b0d0d 0x1c02343c0a70146 0x22ee059814f0b1a 0x131245fc9550341)) (q (w 0x230e0d08b5f0bca 0xc823bbc30d0eed 0xac45a848c788aa 0x98c2e448cb855e) (w 0x18042b68577086e 0x17a40e285290e12 0x1e8c3cd87ad0876 0x1cdc393849f0b8e))))) (q (q (q (q (w 0x71601282c30416 0x1cdc0e284611195 0x171c3d1879b0416 0x2d943db41c5893e) (w 0x2edc36684ea886f 0x1c9c40b80250586 0x263c37486b30416 0x10dc22a84610e12)) (q (w 0x125424f84a3038a 0x1edc2e387a30f5a 0x11243db41c58f56 0x1ca43aa41c5838a) (w 0x6820e2c1c502da 0x7163db81c507c2 0x9f4417882504ed 0x89c1318179012a))) (q (q (w 0x68423a8465079a 0x175404043e18166 0x29c40aa862b05a2 0x1d3c48841558802) (w 0xb416e40098012 0x142016c92d136e 0xd42fa40518662 0xcc61fb85d5088e)) (q (w 0x13242cf83d903e1 0xfde339836d0af6 0x6120e7c53f039d 0x18ac07180df024e) (w 0x110a06fc40114e2 0xd42fb40e38d92 0x241c06f8730806b 0x44c22140df8802)))) (q (q (q (w 0x143411b41138616 0x143440742378886 0x1fe211bc443046e 0x10de0bc817d0e66) (w 0x16a40f9c72303e5 0x8f42a9842d0126 0x187c1d987050ada 0x7ca264c6cd0762)) (q (w 0xa8c17941f38126 0x19ce1d888d70a53 0xf54403810f0955 0x1b543498243141a) (w 0xec430f809303e6 0x12ae3398701071a 0x13242d486370b25 0x271411e8553085a))) (q (q (w 0xec430f83b30e0a 0x1c041c686cd083e 0xd2456a423d8ada 0x164c152838d047a) (w 0xecc4e282f10906 0x1b3420f83b111ae 0x1e9a11ec56d0e02 0xd4c0c68875052a)) (q (w 0x1b04355854f0b4e 0x5c18844838b4a 0xd941f78613067a 0x16cc54b846d0136) (w 0xd2c29088af0906 0x218c4028693068a 0x3fc36086ab114e 0x60c38d83b30e0a)))))) (q (q (q (q (q (w 0x1c04366841f0b0e 0x1a9442781dd0ada 0x13a4191433d8d6e 0x163c19e83011772) (w 0x24c38083b30e0a 0x8940c4856d03e6 0xc064538229100a 0x12ac191c2ed0fad)) (q (w 0x283427b83010872 0x7cc08f85a50486 0x218c402823d0992 0x107c1d8861f114e) (w 0x22d42b687010d9a 0xec446b8529109e 0xc8e19188208603 0x51c0a180630841))) (q (q (w 0x5e40be855280c7 0x16345f9803a867b 0x1954281403b8b16 0x1d61728074868b) (w 0x30da236c45508f9 0x25c194421f843e 0x3fc3678109079a 0x123c2d1833688fb)) (q (w 0x120e246848706ae 0xd5c36c84d30909 0x3d40a282131192 0x1d440f42138906) (w 0x120e186860680eb 0x12ae403895b0afd 0x1df2264c3c90e39 0x254542445b88b6)))) (q (q (q (w 0xb34165866f03c2 0xfa4064831a89a7 0x1b3413481a08637 0x11745af42698126) (w 0xf440c487090d22 0x16543e3822307ae 0xefa1ebc20b0cf6 0x20e1bb83330106)) (q (w 0xada10bc217023d 0x1b32199c11f05d2 0x12643bf43e98b8e 0x14a639487528a07) (w 0x153e272848f174d 0x82c33d87370666 0x19c27084d48667 0x163e557807489c3))) (q (q (w 0x124c4c74593861a 0xcc418545a38922 0x12d425980808b4f 0x16a646d8074896b) (w 0x181e3ae8067104d 0x18de3ba806710e9 0x19be3c980c51069 0x1d21c8c6f90721)) (q (w 0x199416445c38b86 0x19ce11f82ca8ccb 0x72348cbcd00e9 0x5a43db46b781a2) (w 0x1b560b483328d93 0x2ca237ccb9700e9 0x82c23280e50e6e 0x82407880088e47))))) (q (q (q (q (w 0xaec2ed85f48013 0x1d3e0fe87068e67 0xc6a3a9c10f0595 0x1764545431b8212) (w 0xa8c45945d9973a 0x13523aac1c10486 0x1d2271c3cb09c6 0x100403a477d932e)) (q (w 0x94e12980748803 0x1d22dec5bd00e9 0x13c403a45bf8b7e 0x17762d285dc89e3) (w 0x1d227bc5a509ed 0xffc03a43fb87f6 0x101e203807487ff 0x972202c40500e9))) (q (q (w 0x175403a425d8b4a 0x96612c80748bab 0x1d212bc25700e9 0x169427a477f9462) (w 0x1f1e2d28a4889eb 0x1d240bca7500e9 0x2e7403a46f38de6 0x20862d28b90903f)) (q (w 0x1d2466cba100e9 0x1ffc03a48cf91c6 0x236651680748fff 0x1d246dc5a51829) (w 0x2ea403a42918522 0x22f645e807491bf 0x2baa122c24500e9 0x5403a48e38b4a)))) (q (q (q (w 0x23a64838074802b 0x193a389c71300e9 0x1ce403a464f8b4a 0x23ae5a580748e73) (w 0x1d2312c62500e9 0x242c03a46458c8a 0x22b6456807491e3 0x1d2106c20d00e9)) (q (w 0x289403a481b9036 0x23d658b807491e7 0x1d247bca7100e9 0x10c403a41e783ce) (w 0x6960d280748863 0x1d214ac5a50529 0x16942c048f99516 0x23ee63180748b03))) (q (q (w 0x1d2037c5a500dd 0x403a418f831e 0x23f648b80748003 0x1d2078c0f100e9) (w 0x56403a40818102 0x3be2d280ee82b3 0x1d2480c5a51749 0x16942044903984e)) (q (w 0x12fe25f80748813 0x1d2483cab900e9 0x16942e942d785ae 0x1d962d287648ba7) (w 0x942485cb8500e9 0x1eec03a42518b4a 0x220e44180748f77 0x1d2050c0a100e9))))))) (q (q (q (q (q (q (w 0x203c03a487d90fa 0x1f603e8074901f 0x1d2439c87300e9 0x2ac03a40df81be) (w 0x5560aa80748157 0x1d22089c11300e9 0xd403a47498b4a 0xcc61988074806b)) (q (w 0x1d22ebc5d700e9 0x1694395490f98c2 0x8de11b80748b4b 0x1d22d3c5a700e9) (w 0x2403a44b5896a 0x183e30780748013 0x1a9a03ac5d900e9 0xa9c0d045d98456))) (q (q (w 0xecc2748bd48e57 0x2461ea8090922f 0x212c42184b91079 0x1e4c4958834923f) (w 0x248e25c88349243 0x171c4fa86d30c01 0xb4c4ba80248da7 0x249e021860a85a7)) (q (w 0x202640482ed0f7d 0x5ac494c7290eb9 0x266c270492b906a 0x14f4139492f9192) (w 0x24ac0b4861b039e 0x24ac0b482b69257 0x24ae24a814e856f 0x97a498c45516bd)))) (q (q (q (w 0x17142f5493981ea 0x24f65d18b929277 0xa0a49fc2a91621 0x23da141c285178a) (w 0x23a647485a9014a 0x123c37987250bf1 0x100447a8817090e 0x1c9627988ad0b8a)) (q (w 0x23a42d482d71159 0x1f7c07c872485af 0x100431588f10102 0x96647485a904b2) (w 0x23a409588f10e71 0x4ac3ff82588257 0x28c47b412b85ae 0x121c02a88f10fbe))) (q (q (w 0x287202ac40111fa 0x100433884f30e96 0x96647b88f10256 0x15ac31989870c09) (w 0x1efc3cf85650756 0x49c43e88f31046 0x120405187df01f2 0x2ec4788055091e)) (q (w 0xa7a07cc40111ee 0x16fc2e28055091e 0x3e43bf837d0fe6 0x3e620088f111ee) (w 0x1efc41a815507f9 0x24744a183ab099a 0x180c25b87430e82 0x209c47b80bb091e))))) (q (q (q (q (w 0x1e7c51c882d04b2 0x4ac279832b17ea 0x2d7a093c055117a 0x8ec01b87bf07fa) (w 0x49c2e285bf006a 0x20943ee882f1046 0x143447b848f0802 0x28e44168bf50f3e)) (q (w 0x22f409584f30656 0xde04380f900aa 0x53c35583e50839 0x109c227845301fe) (w 0x742358825105e 0x1562a483c9006e 0x8245f681cb0d51 0x512043c0f11222))) (q (q (w 0x1acc03483c712ee 0x1a4c4c7852b0c2a 0x127c078c0c9019e 0x1e7456681d3071a) (w 0x11ac41287dd105e 0x191207cc037003a 0x17a4379851d060e 0x6341ef88f90b8a)) (q (w 0x1b6436e897911ba 0x21c41c898301f2 0xe8401b801d09e2 0xf04078408789b2) (w 0x20e44c187fb159a 0x11ac41287dd105e 0x250c26c8037003a 0x139c58740f181fe)))) (q (q (q (w 0xfec078890b0baa 0x3e60128a330822 0x2eec2bd84e71329 0x1e7420a8864824f) (w 0x7441c898301e2 0x250c36084d9006e 0x49c185814901fe 0x9446b8a3301f2)) (q (w 0x20d404388310762 0x201a02ac82300aa 0x256433d82f30a4e 0x18cc4648223044e) (w 0x1d7430382db0a8e 0x12f41d0882f02da 0xdc00e80c90276 0x208c15b879f01f6))) (q (q (w 0x164202ac055105a 0x15fc03483a709a6 0x247415b879f01f6 0xec44e28959105a) (w 0x1f741d981830972 0x152441a8823104a 0x233c28e8435019e 0xdc00e83191062)) (q (w 0x2492043c055061a 0x206c60180071662 0xc2c1fd88d911f2 0x7340438bbb0a6a) (w 0x20c4278858f119e 0x7402a830d0632 0x1bf45be4055806e 0x3c61f3801e810f)))))) (q (q (q (q (q (w 0x20bc3848815010d 0x1d72043c839104a 0x4843ef40f982ce 0x248c4164127823a) (w 0xaec547412b904e 0x55622989da8293 0x3fa0e5c2c30049 0xb6420742598cce)) (q (w 0xaee3f48828853f 0x231a16bc56d122d 0x2f2c1b7437d8552 0x103e35d811e87fb) (w 0x34053870f01d5 0x107653583cc81d7 0x212240c07f023d 0xe0a042c05f06de))) (q (q (w 0x15842b4856b06ae 0x9c0a38678896f 0x134e05380bb00be 0x110407f861d077e) (w 0x3ac220840f01d6 0x1366172883a881f 0x3fc30e84d30779 0x3ac20783790882)) (q (w 0x29c48c867886f3 0xefa207c0eb0882 0xf7c5c582c506ae 0x1b3c3e487cb0882) (w 0x1204075837901fe 0x2ec1fe4379881e 0xde6075844106f2 0xef405380bb0109)))) (q (q (q (w 0x3a2042c0eb0882 0x2141de80271676 0x3ac220800d014e 0x1fc1de402786f2) (w 0x3ac2208027023e 0x14fc2fc402782a2 0x26c55d83f280ff 0xc6439682590826)) (q (w 0xdbc1e6803f00d6 0x2cc20f8b80810b 0x26e366814d0342 0x3a6068854305e5) (w 0x12ba075c75705e9 0x1d1a0a8c85301a2 0x15240c187030e2e 0x1dc167886286f3))) (q (q (w 0x60c38187470ad6 0xde61bc82210a92 0x218a1dfc2ed0f85 0xbcc15082a917da) (w 0x34423b86c311ae 0xff6068825887e7 0x1b0c48e83ab09b1 0x1392207c0d108ee)) (q (w 0x20ec31088550962 0x5ac3b0806705ca 0x189a20fc2fd05f6 0x19c172883b01f6) (w 0x28e41fa84868883 0x2c442a885301ea 0xa43c1843d081e 0x9bc2cf85a102da))))) (q (q (q (q (w 0x1e8c22087610466 0xde442e82fd083e 0x12540ec803884df 0x23a41858855142a) (w 0xbf427888cd041a 0xbd201cc2e51076 0x187c106c2f30eaa 0x90c2d9871f11ae)) (q (w 0xbf442c82ff0072 0x215c172883b04f2 0xe61bc885d04de 0x9be17e82ff140d) (w 0x8cc4148a9910c5 0x1b0c03388d70ec2 0x214c06884770a9a 0xe617e82f90072))) (q (q (w 0x214402883f310a5 0xbec40040398072 0x72c13743f385fa 0xc2c21487ba8397) (w 0x13c44668bbb115a 0xe601c880c84df 0x103e01c82e70f85 0x4e442a814b0f45)) (q (w 0x27c05487ff102e 0x744312830b04b6 0x7640ca8203040a 0x1df449e87d50d3a) (w 0x20ec278827905f6 0xde442e82ed081e 0x241a04fc0390f86 0x189414e85371386)))) (q (q (q (w 0xe0a054c57d09e2 0xfec42b8855092a 0x1d45fe802911d6 0x15ac14880a90326) (w 0xbf417d82ed013e 0x13c401c87c304f2 0xa60e5837910ba 0x1f0c01482e71075)) (q (w 0x12641aa40298072 0x27e0e5883a8073 0x1412054c51d1275 0x218c0128a33149a) (w 0x216c17f82f90552 0xa60d082a10052 0x4e606281630f05 0x1a1c5fa804d0259))) (q (q (w 0x23dc00a87bb143a 0xfca00ac13b0802 0x54026c85504aa 0x5640682e51076) (w 0x132096c2e51019 0x13cc096883b11d2 0x20341df8279002a 0x136176880c802b)) (q (w 0x214c02683fd0f85 0x5617e82f9002a 0x54026c12d013d 0x16241c084e4802b) (w 0x1414460835310ae 0x941d98a331292 0x214417f82fb05f2 0xa442f885b002a)))))))) (q (q (q (q (q (q (q (w 0x20340a883be802b 0x5402880ff0d82 0x4140af87a2813f 0xbec1f983290f86) (w 0x4e43e1410585fa 0x23a44298151095e 0x1b3c360810510aa 0xb9441d84f101fe)) (q (w 0x9e44068015009a 0x27c42888c110ae 0xa442f82fb05f2 0x2a5a00ac0ff0d56) (w 0x5442e83b30e0a 0xa442f82ff05f6 0x541748824802b 0x2ad42434015901a))) (q (q (w 0x13c4475402986e2 0x163c0d6811e809b 0x14400084e4813f 0x4161ff890a8003) (w 0x102a096c3bd06fd 0x4b4005881b009a 0x86410e8431142a 0x13c4492858f05ca)) (q (w 0x170a000c001013e 0x4b62c784f1052e 0x163c278829711b1 0xbc20541398002) (w 0x42c7812d0272 0x654312402f8016 0xb8c0bf81f104ae 0x40d5809f09e2)))) (q (q (q (w 0x170a096c02f0b1e 0x14e443982970e6a 0x163c09681cd09e2 0x5fa096c001119e) (w 0x130209cc8d904ae 0xdfc27282eb04ea 0x4e40968431142a 0x27c00081ab005e)) (q (w 0x207a000c4f10b1e 0xc2c5e0828d0bf2 0x207a017c4f1142a 0x102c017881b03aa) (w 0xcac1bf800b03ce 0x10c41858327069e 0x23ac00084f1142a 0xc9c1e1402f89e2))) (q (q (w 0x27c34884e4813f 0x13c447588df0002 0x4b60268b25013f 0x79c171800b03e1) (w 0x7241078c0317fa 0xcac38985a1048a 0x13c41828bc1069e 0x27c103855b0002)) (q (w 0x6096804d005e 0xbe034810d0289 0x50a026c8ef0a75 0x54c2d9409f8a82) (w 0xfd4185412d8a0a 0x52e1bb877e8273 0xc720a8ca8d0285 0x2a42de41538b06))))) (q (q (q (q (w 0x57e606830a8153 0x2c20285d7103d 0x20a445c419389e2 0x243c0af4195906a) (w 0x6040f6811e82bf 0x57c50a8bcf0326 0x284441419389e2 0x64c278815f06ea)) (q (w 0x6c40c888028143 0x170c48382530432 0x101440788fb046e 0x28545e780a10302) (w 0x1a62050c4f102be 0x114c01f81090036 0xb4c1b783cd04b2 0x20820afc01507ce))) (q (q (w 0xbc20c8c30708d6 0x15cc2b889090372 0x26407b81168327 0x5044c786930842) (w 0x154402483a906b6 0x228c2e58193122e 0x99401084e90ffa 0x7bc2d98871002a)) (q (w 0x112c1ef80bb004e 0x198c28281910886 0xcfc28e834f0542 0x13a452885f10bea) (w 0x1c6c38188ab1162 0x235c0128a330306 0x863e983b1123a 0x1d7a07bc52510f1)))) (q (q (q (w 0x18a43fa411782ca 0x168a0a0c17702fa 0x18741e2802f0a2a 0x5407f842716be) (w 0x168c1a185028323 0xa120c9c01509b6 0x104c16241ab8b82 0x7fc3098578835b)) (q (w 0x25c00b838b0086 0xb5414381330c0a 0x254c31689870286 0x127433d867d1192) (w 0x30642bf4097802a 0x187411f81f70382 0x119423a81a10166 0x228c3fe80ff079a))) (q (q (w 0x543d9884b0fa6 0x6c606883cc8267 0x9f423241b99102 0x212c0e4c3cd0342) (w 0x3d408f82e9106a 0x49609287d30252 0x294094c1eb0b7d 0x494243848f11ee)) (q (w 0x2b6431d40a5880e 0x29444081250cde 0x54031872e8397 0x18742278a6b1882) (w 0x3fc0a78b5f079a 0x212c24788a30ffa 0x62c3e980d10fa6 0x494243889b0396)))))) (q (q (q (q (q (w 0x20d40528881080e 0x261c4cc85be8397 0xeac3c286330476 0x58c15f41cd81a2) (w 0x16fc2fa8a7b04a6 0x1ecc0e687d303d6 0x121c24781cb0962 0x22044258407024a)) (q (w 0x18ea052c835014a 0x6820e5c7d301a2 0x4a20e6c2791022 0x732094c40704ae) (w 0x4a2052c835014a 0x2940928487091e 0x109a052c065080e 0x1ae4094c4bb074e))) (q (q (w 0x22043c980c306de 0x59c35040c39136 0x29ac23241cd8f66 0x19c25541d19096) (w 0x212c3d982ed0fa6 0x18fa0eac77110e2 0x27042718223044e 0x226c068806706b2)) (q (w 0x7540ad81690fa6 0x21c445187fd0ee2 0x1eca0eac015106a 0x8ec0b381e78f0a) (w 0x5843e980d10fa6 0x20d4425823b03aa 0x47c052825d04c2 0x22e20eac881001a)))) (q (q (q (w 0x1e4c11d83ad0bea 0x9ac44081d5106a 0xa620f5c0a504ba 0x11ea0f6c89b0d72) (w 0x123c0f684b105d6 0x3fc36c861d090e 0x75405681250416 0x2c3f9844703d6)) (q (w 0x184a003c0ad000e 0x1af414481d7033e 0x1a040ebc01501a2 0x47c2d782ed0fa6) (w 0x7740ed871b0c32 0x11c42748183004a 0x8ec3fe808f1156 0x29450e88b11096))) (q (q (w 0x2b424683571102 0x304c0e541dd824a 0x2fd425881231136 0x79c3e941cb9102) (w 0x121c42581cb03cf 0x3441a87d301a2 0x77408f82ed1102 0x1c50e84f70476)) (q (w 0x1ef405280ad024a 0x2b65358132800f 0x34412c830d0779 0x1f4c201888107be) (w 0xdbc02f868105da 0x1f4c174883501a2 0x47c201888105da 0x12c3bb8a768397))))) (q (q (q (q (w 0x7ae4ac818283bb 0x1864144801906dd 0xa8c3088421004a 0x1f4c45187fd054a) (w 0x90c0ab80151096 0x212c50e88b103b6 0x2ec0f582cb0592 0x72c0c580a50486)) (q (w 0x55a0f5c84b024a 0x9c412e41ed8182 0x7b20f8c0a5000e 0x2d43c981ed854e) (w 0x212c05281eb015e 0x9e40f8818b0fa6 0x62c05681250396 0x20d2057c0a5011e))) (q (q (w 0xb9405781cb801a 0x26242ee40af823e 0x30e40ea80c303a2 0x8ec003827103e2) (w 0x29403280af10e2 0x13a445840078fa6 0x212c0b481e68187 0x19c06541d180ca)) (q (w 0x90c438816b0ee2 0x7443c9841d106a 0x3441a824301a2 0x294032884b015e) (w 0x53a065c8810fa6 0x68c1e0831907ca 0x184c30a864b0e2a 0xdbc085806b0252)))) (q (q (q (w 0x5407f86ab079a 0x25b430c82890376 0x228c3fe808f004a 0x2bc065889b10e2) (w 0x294032884b0486 0x32e3e9888101a2 0x72a0e8c74515bd 0x38422340cb8196)) (q (w 0x38606584030016 0x1f4c3c980c11241 0x2d405641cb906a 0x23c07081cb109a) (w 0x294032884b024a 0x1e0658403000e 0x88c2138a9d05ed 0x1ff444d86a10166))) (q (q (w 0x58c00a87711146 0xa940ad81610f66 0x264c44040ad8546 0x2bc0d080ad016b) (w 0x1c06a820b0db2 0x1a056c0070d0a 0x19bc05a400785d6 0x2b400389210176)) (q (w 0x1e05280651096 0x2204052c0d70df1 0x19439d80b0815b 0x5a43c9800d106a) (w 0x2c60c587d3000e 0x212c39d82430355 0x32e0b68332816b 0x23c08f82e50265))))))) (q (q (w 0x1f4c00380b1165e 0x6c441a40d58316 0x2cbc056811f05d2 0x1c0c587d30162) (w 0x20d2056c33301aa 0x62c3e9800d0372 0x13602681428163 0x1abc017806107b9)) (w 0x12442d1868d0a2a 0xe1802a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1058472921126355058),(1,14794586003383372562438),(2,50031738740758),(3,131956093378672),(4,1121528813869924466),(6,183),(7,981883686357368922),(8,1053922586415644778),(10,67),(14,14362787926),(15,846849518089030855946956030024),(16,5050924178592620490187385294708848),(17,1085494517279801526),(18,420),(19,14161666199),(20,4766911016672049768654339180806282),(21,8892344074953620176926),(22,8523413693780991590574),(23,1288079526508879883),(25,6862904954079951667249),(26,75264635327069211141005426),(27,986406528108871734),(28,43435675926542),(29,20106926475568271857485316905752657954),(30,3579078221850168516630),(37,129207314800782),(38,3579078226246335938582),(39,1013409982387240976),(40,15503909071),(41,15101288648),(42,4766908530817115286564888622915607),(43,1085481322133446801),(44,70726329902555008782991400),(45,66526963793951),(46,1080993112984207494),(49,963203791195364248658964037649),(50,187),(55,1067473522573025395),(56,8855256867692740001840),(58,9150643533480057020530),(59,8120623152),(60,136904701190297),(62,4206294548001371447310),(63,136905372401833),(64,8523382168583935721586),(65,8670956121173276352647),(66,2312449737668424247285254487007254),(67,511825889608644089368301604118825305440310),(69,8670987648569691218088),(70,136351656951838),(72,2292159902540046377448017102250018),(73,15089945614031377539106),(75,6510930813380877811617165041942543),(77,4427732050177401061410),(79,30788406165526),(80,1058472920454709362),(82,118207768846450),(84,113647624244424871515144248),(85,1058472916428152946),(86,131956496031856),(87,1080984320984899696),(88,131955757547546),(89,48),(90,4868318102952823195198354429829142),(91,9003002017000365203609),(92,4243188036148790550542),(97,8855491060922825105507),(101,1843345),(105,118477903405421912725274630),(106,1080987615492989040),(111,4462672395527901296954936875171954),(112,214020839384269397377847235261587407993978758088548367),(113,9187577554025263587538),(114,50583642456090),(115,58830449360938),(116,3209999211993493659677),(117,1441283832758272030),(119,1117005965138223182),(120,6937391256114866212516770131591240),(121,990912328639283339),(123,113652235457531251960594505),(124,819741454112309264),(126,8043618172539943247899),(127,428),(128,916146359274931756155043266610),(129,3394610782210705539094),(130,1121520566324584562),(136,7584096347),(137,75264155635162102235725938),(138,1040455773166362759),(139,1013412181410529296),(141,707150362641645626),(143,174),(145,1121523315976560841),(147,8080493645739030790198),(148,3579064714900919205903),(149,8855446074959027961910),(150,7505377983404543734616880419979314),(151,130872677099352133174812694),(152,1666466566462398514),(154,1080992564033462302),(155,247617327665806401165731291165),(156,986406530055766216),(159,136905372541104),(160,1612415116274950179),(161,157232243359766),(162,157232243359758),(163,157232243326990),(164,75262495293066586417733690),(165,8670956121173276180594),(166,7584178268),(167,6510313552),(168,265735469839630358),(169,3813563557349565451057300626683036591835922438),(170,136129065503743931046839593349617379590150),(171,517946396499173398),(172,62678270173213),(174,1855615545748676633),(175,2332729673507765141262236760924182),(186,80273610948643),(191,91819019944070),(192,94018043199622),(193,416),(194,124804368777350),(195,1085496717511073962),(196,14905419600110310195234),(197,159),(198,1540279456911474758),(199,1116972981198831730),(200,2028481148239097785172451578339351),(201,960673812940915499691307376719),(202,1441288236308021360),(203,9150422813659485626426),(205,136353266909241),(208,56),(209,1324114368224616454),(210,9187537021625127215218),(211,1121524415823773900),(212,13355924648406880313355),(213,2066283061724846440470),(214,12765561280206480253002),(215,57491443542417847953778846112267059206),(217,1080992568462647392),(218,50031738740750),(219,136354073067610),(222,208915330392172),(223,108202661326179745518772275),(226,1116978477213294620),(227,8043618185727237677083),(228,32439284260890),(230,72543814246048415756197916),(231,16712081577),(232,3578934090167539179542),(233,193520556769360),(235,421969577030705656456758333513648002187274),(238,71032472508556705922474015),(239,30225285546889652440727562),(240,1342130966025822218),(241,8855419053355559501905),(244,1049465171444646094),(246,517946396431867929),(247,63779392733266),(249,297140067983800887304455069730),(253,386577386038335467288934402468910880497690),(256,1035949424760234190),(260,136905372786861),(261,413),(262,96725650642420861550157879),(265,66196436693305054948745230),(267,1450127),(271,8670987648569691291822),(278,277328793864097631546246447120),(279,1085466478256726191),(280,136905372328105),(282,1121528812594897041),(284,2066283055127776673814),(286,19940712114008344720112716849116217378),(292,11289668611578937106450),(293,2312442299146564760276648040136722),(294,282270278373146871828672757766),(295,1085496166949920910),(296,7505085835300621971024521898885170),(300,47834259308566),(303,63225878470682),(307,136351656902713),(308,15089945617882889461794),(310,8855364996965891448886),(311,8892389116448727556210),(313,1121523862779265176),(315,17780452848009533727281872568055971858),(320,8855364983771751915550),(321,93702598165047054264844328),(323,1558296054712582170),(325,14316114619606535258129),(327,11585266932798737309746),(329,127008761372807),(330,74962256293718162583183475),(333,6510305368),(335,75264524642109967228846195),(341,12617969311018801094687),(347,123707273224246),(348,64985297241889629805297678),(349,544988887400505399),(352,1558361475721682970),(353,3449203),(359,136905372827879),(360,9187577559522016379086),(361,517963990832963606),(362,1558295504352436253),(363,517976086736068650),(364,136905372541043),(365,1288072926217846801),(366,118211392749703),(367,12765628834200219279389),(368,1288079525166702606),(379,193520556802128),(384,9150639005135377670199),(385,14794739153262386675778),(391,4243233072146943696927),(392,1540279456911376406),(394,1540278906820018198),(397,856757880895007686586643243027),(398,1540279456911474710),(399,1445718706264399898),(400,544997683829080120),(401,16643981342),(406,15200662114420499546160),(407,12618090908207934595091),(408,1121514519010951282),(409,1843352),(410,1288077325875011598),(411,1504246261309063182),(412,28723388447),(414,199018853261347),(418,435578046347533668746836626380122755375110),(422,5829873747664134955067),(424,12322785372643846045710),(425,1504246261309063238),(431,4243215057748501389391),(433,12765628834200420605963),(434,12175256455500821782538),(435,12175328513094859710474),(436,827043686533867342118183862342),(437,1040451924674601102),(439,2080555022),(445,129758144356491),(446,544997683829071927),(448,1810540),(452,12618090910408166268998),(456,960749673774033640112840310822),(458,1035946125889749192),(459,8276094658304262991257189004599325),(460,53332488683568),(461,282280555275775397087943393298),(462,32040223802813787805122570),(463,297140974714950986839901093940),(465,265739867886141454),(469,1288061931101593622),(471,950380),(472,432),(473,424),(474,8296332496021207130562548075782162),(476,517946396431958042),(483,846853145309220565352855535686),(486,2080587798),(489,2040052),(491,299611716231585570411598069777),(492,8707921662516351344815),(496,6715096760428079038481),(497,2332724718724998253256490438705158),(498,1504253408134668358),(500,66528171925611),(503,12470404365078758055954),(504,12470512451469814947858),(507,8892389103253648261258),(509,120410819158130),(511,117112149532786),(512,120410953375858),(514,118211661160562),(515,120410684416114),(516,69521278363136448215449715),(518,508965588275167261),(528,117570471193471488694116358),(530,262473514573408822846990909450),(531,6510280784),(533,279807395206457740615961870370),(534,3959832618),(536,1058472919582457970),(537,436899197472956447),(539,1630431714076123171),(540,62129588469840),(541,544999334170386520),(543,66528171884636),(546,8670902071378999722038),(548,8121114716),(550,14020070494803673833564),(552,1012721393541574235948121702410),(555,7896044216647773003834),(556,27506272499040244306853919),(557,12618117929805699014681),(562,3959832602),(563,62129588420650),(566,1585333595798167581),(569,53332421484570),(570,3959767066),(572,10552519497145680912406),(574,50032745373715),(575,1585329197751664719),(577,1589880075775041558),(581,990912328102002771),(587,711654509138894890),(589,120960977133715),(592,1612345298024603689),(594,66527433523256),(597,265739867886166030),(598,6510280733),(602,8523391177982414659698),(603,8670987621623938113618),(604,62128917250127),(605,48384350666774),(606,963870386419859479),(607,616562451916671906465533198450),(610,7785422939),(611,12618009843415447429145),(612,62128917176349),(613,3579082725447916797974),(614,1585329197751697487),(615,1292580927314640918),(616,1121528812595151024),(618,1288072926217814033),(619,1040451924875927757),(622,12765628834750780792858),(623,12323393397626606575630),(624,100955858443749603603111953),(629,194620672491619),(630,194621209395299),(631,1288077325875011610),(632,129208120270962),(633,15705358563),(634,15436898419),(635,15705333875),(643,62128916766737),(645,67707889516604968001536096),(648,1058470171138973835),(650,117570471175457090184601610),(651,123314123386405014953541657),(653,1040455772025577647),(657,1013429773194182672),(660,83572548313112),(661,123615100291544634567647238),(662,13282160193960348811304),(663,13282196222757367775272),(664,108211921663782136115421222),(669,193520556793944),(674,9150670556728431042760),(677,277331515939638287204775952418),(679,208928686153953),(682,21475237929),(689,8670987641972487217325),(691,1585320401255915597),(703,1288061931101593614),(704,8670987648570161209459),(705,2028471242300489109506482273075206),(711,1058472919313989746),(713,1058472917166080071),(714,21475827765),(715,8523382168583599734931),(716,8043600154838469697559),(718,193138594659002634868287946758),(721,117269494288334069109948482),(722,67707889642668919230169110),(723,9187446934790850691186),(728,63779392602162),(730,208928684867637),(731,13892698187),(732,104576031409769848825667615),(733,297137347494716231541116469282),(737,124258908258418),(740,549957784193497929607120731413282958934050),(744,136123914096138964260731154650329780404230),(745,7505070978810781986970028349177906),(746,136905641074802),(748,7583760401),(751,175938504687671),(753,8634112177563386011744),(755,544997683292143664),(761,185),(765,208914994700379),(766,123709890822301),(767,123313975794438577060413468),(771,7600878292668978028559),(772,14351864145614343323654),(773,12765664862997775466522),(774,14499438098204019736582),(775,136901345615986),(776,14315123789751604543522),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,3449143),(781,15101132957),(782,3514655),(783,3547451),(789,120410617782426),(791,3514653),(792,1080987615895617552),(795,9150512881256066441231),(796,1121498023584948377),(797,8080367511959618904086),(798,14499591230488700059682),(800,14794739135668052885538),(801,14499591248083033849922),(803,911196413097220814963944988702),(804,1080987616298270744),(806,3187015),(807,9187559539075991535731),(808,1585329197751689233),(810,21475270681),(811,14430101639),(812,8855274888140710928435),(815,3350835),(816,12766061192959392145434),(817,13208386729564038815782),(818,52174227238944232049366363492227039238),(820,3547447),(822,1657386792460754961),(825,1414193508872790042),(827,103367400792108542871592982),(835,1058466322848080019),(836,1058459725644292241),(837,3219787),(839,3285329),(841,15052993570294320398402),(842,11437499272096353927190),(843,1085496717980852429),(845,1035908187906162790),(847,9187577553474702426318),(848,1080987069696835665),(849,1080944184179867760),(851,458800),(852,819754099772031030),(853,3514703),(854,12765664863547799822362),(856,1116972981198831736),(857,3187027),(859,963870379506655255),(862,11437373169657520209951),(863,369),(864,3514711),(867,132506654736553),(868,1117016412914647068),(869,1116994974383554617),(870,7785554027),(871,3514715),(872,10551947485560669921311),(873,63140784256101981538360194239906201628),(874,1843357),(875,3394610777814538117142),(877,359),(879,120960977551507),(880,1585329197751697425),(881,396364600662482975),(883,122408203798455938494070850),(886,8634112156672665083962),(887,13651694059682874056754),(888,1008926173902381086),(890,991287),(891,7018293144695921571928420030791706),(895,1010267275345448851108805279782),(896,884828),(897,3416427),(898,3481963),(899,277331515939561726010775109666),(900,14942313113000029519938),(901,1117012562409168989),(904,121509928083654),(906,123314123386405015691821122),(908,8634112154473641828406),(909,3416435),(910,6510215197),(912,1080993118353195178),(913,517964540789874714),(916,925713),(917,450585),(918,463919145969901590),(920,66499000698567076326113426),(921,136903493329049),(925,8855419042361449373723),(926,277331515939638287204440408098),(927,792729752825872427),(932,1666451723256750181),(934,66526963490847),(935,277331515939561726011110653986),(936,1657386792460812368),(937,1414180314733232159),(938,777461105199692869254003482673),(941,120410416210059),(945,8265123216608574701598),(946,70730646661362233630933022),(953,1657386792527667271),(962,265739867886166038),(963,2434136767347830231678982132613144),(970,111829881547431942942285874),(974,1585333595798208599),(979,14362820694),(983,1035951616198672408),(986,1585333595798167632),(989,1058466873409724530),(995,136904768651379),(1004,837756952133451792),(1005,118211795427475),(1007,819735405792378934),(1009,837749804301860922),(1011,1116992773749678110),(1013,66196141946249930454310970),(1015,1116994972370288697),(1017,98416425255046),(1019,8043708259925788049435),(1021,66526963753040),(1027,1414162721943052317),(1028,12214255646),(1029,571996609764109550677930729494),(1032,1117024661197946937),(1033,123616834470147793982201890),(1035,1017933926604423282),(1036,12212194965348715659298),(1037,8338874179505261527154),(1038,208914994782253),(1039,9150643533480191475826),(1044,21475827767),(1051,1441288234830872631),(1055,9150593984536695742522),(1072,981897974974750798),(1074,12618036865563303231567),(1081,9187537018878160076914),(1083,8043744286519219970071),(1085,7505070978810781734718419558088734),(1086,8670956121169920614514),(1087,8855274878243026100282),(1090,123323420558933362301591618),(1096,32040223802816536584192010),(1102,1040445326933483655),(1106,409860005442084886),(1113,777458384895053156020363075624),(1115,896341132625904374340834295882),(1117,7584096348),(1118,120410953269362),(1119,136351656935452),(1121,66526963794011),(1122,196819561537571),(1124,3383583),(1125,7707615265940159934453341049266210),(1128,1288079525166702614),(1129,990912328974876819),(1130,113813010899089),(1131,3547457),(1132,124259109585010),(1133,1121528813870358643),(1134,3449209),(1136,8264979067335235330075),(1137,981902930159935603),(1138,34760196396652087829258262),(1139,1558298803491651610),(1140,8338914727845095194738),(1142,8486484160886587252763),(1144,120410952753266),(1145,986406527370879090),(1147,120410952876146),(1148,1099007517198532722),(1151,3579064711049407315990),(1152,1121528813870276723),(1153,8043744285425212391538),(1154,3383611),(1155,1058473471284396146),(1156,594245071879327059109264850984),(1158,3481959),(1159,118211795402866),(1160,1121528813870399654),(1161,1058466873409683663),(1162,127008761307271),(1163,517973337956999210),(1165,614054529363309102598229131288),(1166,3547423),(1167,8855446074959296397370),(1171,104576326557677773400432651),(1172,100065222729782),(1173,6510305360),(1174,1040455773166624934),(1175,15237978922789741256721),(1176,66526963794007),(1177,2629947),(1178,32439351525418),(1179,1044962122311065775),(1180,85219869155383),(1183,66528238960695),(1184,132506990272685),(1185,3514721),(1187,616564261504849560192244039702),(1188,3481935),(1189,66528171753520),(1192,1008886590141939808),(1193,3383643),(1194,1116992773615460380),(1195,2842939),(1196,3416379),(1200,2891824),(1204,3383607),(1205,66528238829624),(1206,30790016974870),(1207,1612398074918617126),(1210,3449175),(1212,3383639),(1213,8486430102296889712670),(1214,3209985700644520189978),(1216,75264229273503114548084790),(1217,9150593984536427307062),(1219,3416445),(1221,1117015865104793657),(1222,262466865186225991416331452422),(1223,14315123807345938333762),(1229,3383631),(1231,3416411),(1232,118211393167502),(1239,13208413754460270542886),(1244,8633787858466026315806),(1250,3481969),(1254,3383667),(1257,7785381944),(1260,3039543),(1261,2028466290842674116885172300431366),(1266,1116979576859156510),(1267,25503375468),(1268,1666398390298755122),(1271,3579064710499651502097),(1274,208915330392156),(1275,14955417426364607916704153666395979791),(1276,129207784136843),(1279,12765664862997775114269),(1280,1008892638462214160),(1281,127008023109782),(1282,8671005662968670707912),(1284,968390482010407062),(1286,1414193508872806426),(1288,13355960682153647882282),(1290,129207784546474),(1291,1121528814004502732),(1292,1040418382992457758),(1293,11437499272096421175318),(1294,1058466323049865370),(1297,208914793455708),(1299,8670987639219748421766),(1301,127007486197961),(1305,3449191),(1308,123709890977992),(1320,1121530463741853896),(1329,7248511024),(1331,98967590625448),(1332,7600896314770914394139),(1339,129207314800838),(1340,114855996481561209680584762),(1347,53332421525578),(1348,1053962173465329862),(1351,837768498281513018),(1355,1630365194696540234),(1356,136905372786864),(1363,981870484633411611),(1365,16174678121),(1374,13577312604388663763017),(1375,986399382491603098),(1380,13577312604388730871887),(1382,1585333595798102089),(1383,3375152),(1384,1116992772810154000),(1408,121510666248348),(1415,13208990287230585815110),(1417,136904701657257),(1420,11437373169657520111647),(1424,129207784562827),(1432,1085496717980590253),(1433,1058466873409249419),(1434,277331515939597768003812868140),(1438,14430126215),(1440,1080993118353596618),(1446,1040455772629491847),(1450,116004987035722),(1455,6510313560),(1458,66528171720760),(1464,16711614581),(1465,16711065657),(1469,828762947891413043),(1476,118479157797546218477649944),(1478,8486488680436583743688),(1482,1085494518957662409),(1485,1121523315976626377),(1487,15052993577442286829634),(1491,208928686153820),(1494,118210789040281),(1496,1058470171944280203),(1499,916177787583101432530488442964),(1500,1630361895557636173),(1501,1085496717980950733),(1503,13872496542762075299913),(1504,127008761258150),(1511,127008022642823),(1516,130306826453197),(1520,206716307021912),(1521,175929444204585),(1522,1058466873409659027),(1524,132506856513737),(1525,14429085719),(1526,136905372786872),(1530,121510733349021),(1531,136904768422005),(1532,136904767873081),(1542,127008023060630),(1544,129207314800775),(1545,9150666047630171045977),(1547,12470512453119216607250),(1549,1080992567254687822),(1550,6510018591),(1551,1117005969499996217),(1552,1053962166686457949),(1556,6862891436128740794384),(1557,9150422813660022513722),(1558,981871590654828571),(1559,616566985978863333128791556303),(1560,1080949679992873053),(1565,123624471516800691256827938),(1569,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1a092c0d7088d 0x18cc1cd899f070e 0x12540a181030996 0x35c3c9845f08c6) (w 0x228c04784470176 0x226c0c587d3111e 0x2c4202842f015a 0x304026408f800e)) (q (w 0x40c09287928207 0x20d40588405011e 0x1f4c003888f001a 0x23e056889b0316) (w 0xa056c0150dcd 0x543094003802a 0x40e00a86148163 0xc0a099c01508a1))) (q (q (w 0x544c74143802a 0x6e600a86928363 0x18220e5c0150c85 0x5430641d5802a) (w 0x7ae00a83b483cf 0x10aa0f8c015073d 0x5429541ff802a 0x81600a8b348407)) (q (w 0x2e7a103c0150e11 0x5428a420f802a 0x91600a8420846f 0x27da126c0150499) (w 0x5428b4253802a 0x95e00a827684ab 0x1e1a12dc0150ba1 0x5438a425d802a)))) (q (q (q (w 0x4de00a813684cb 0x242135c0150b39 0x540fd4091802a 0x9c600a888483f7) (w 0x8f213ac015072d 0x54465423d802a 0xa3600a834484ef 0x18a01dc0150075)) (q (w 0x541eb4063802a 0xa5e00a86648523 0x1b4a14cc0150b45 0x54042429d802a) (w 0x2164648144802b 0x3f202bc2e500ad 0x3ec23a40fd8276 0xbcc1158ad0857f))) (q (q (w 0xec446b82c58166 0x34426784ee85c7 0x236c480848485cb 0x1e7c206882c85cf) (w 0x1b843ae42eb9066 0x22d2176c835105a 0x47a178c8331052 0x2f9451342f98eb6)) (q (w 0x1b7c17c818505f2 0xbf6200848685f7 0x198a17fc1d50361 0xdec1fb43038db6) (w 0xf9413243298af6 0xd041c68582868b 0x17b42d58284869f 0xcbc12942858552))))) (q (q (q (q (w 0x6a21aac6770632 0x11416541a986c2 0x9f41e642cb8592 0xc7c17a435988ca) (w 0x2ec50187a6863f 0x212c12180b512fa 0x1041ce40b58e76 0xde60ea861086eb)) (q (w 0x23921bdc4f11035 0x255c356437f892a 0xf2410942cd859a 0x114c22789da8707) (w 0xd7c1f3831b08b2 0x1b3c360861d0632 0xc6401c435f81fe 0xe1e32c88348073))) (q (q (w 0x20a21c5c34b0b75 0x7ea1cbca0d1266 0x53c60e80b30c5e 0x26320fdc33916be) (w 0x239c072804307da 0x3fc36787e510c2 0x51403581ae8087 0xce632681b0835f)) (q (w 0xf340a280e1035d 0xd0c0ea829881c3 0x11bc1a983370036 0x34a19bc02f0212) (w 0x234403580d383ce 0x6c20f3c02f05c2 0xbc11b819108ba 0x382170c0ff0c3a)))) (q (q (q (w 0x18741e083c50792 0x2872070c0ff0d9e 0x1eca1a9c403023a 0xdcc55f41c5838a) (w 0xe7e103818886e7 0x1a8a1d3cc2d04bd 0x9c22140d581aa 0xeb603d811e8753)) (q (w 0x7c21dac6170371 0x230c2da83c50836 0x24ac14d85fb0e46 0x60c4c38473092a) (w 0x3921dfc20b0cf6 0xb82072c3cd17d6 0x82c36c80050ace 0xcdc17083cc8787))) (q (q (w 0x53c30e86ab0926 0x12e41e480ff08c2 0x22c445087f910de 0xfb6068800487af) (w 0x994188834103a5 0x9921f9c4a3041e 0x3d431d43f78206 0x1016035820287fb)) (q (w 0x202205caab0949 0x43c026440d860e 0x11402380e6809b 0x32421a81ea808b) (w 0x1fb400a888a83d7 0x4a6094836e881f 0xc72209c1990b25 0x237430c8975050a)))))) (q (q (q (q (q (w 0x1160228144850b 0x6c01f838d02a5 0xdbc5af86c10682 0x221c07f84bb079a) (w 0xb4c3f688890b4a 0x21ac3f2834e82a7 0x6c0948b5f084e 0xc741e6836f007e)) (q (w 0x12ec169c0ff0d82 0x21a41698310863b 0xd3e07f872d0d82 0xd3c4368129112d) (w 0xdfe1bf8840869f 0xd04078864d0531 0x2d7c21386c10712 0x1acc0d840f181fe))) (q (q (w 0x127c1e283c70713 0x109c4ba894907ca 0xf1e01283b316be 0x10761a7897b0975) (w 0xe21bfc37f1085 0xf8c0348145008e 0x25241f283c510ca 0x109c067891d12ea)) (q (w 0xec401283b316be 0x192a01cc3190e5a 0x2102023c1a30162 0x16bc2d6824307ce) (w 0xf9647088868347 0x51c06781d50515 0x42c37288d7123a 0xf2c4f781d3020e)))) (q (q (q (w 0x1f7441786070eba 0x34434a41d3904e 0x1f9c19087d28517 0xa64370441f8fae) (w 0x22ea14cc1d504d6 0x33c08144218de2 0x57c23982650192 0x123c24540f181e2)) (q (w 0x1f7401c88268857 0xe6068882f01a2 0x10d643684b91155 0xd160f583450999) (w 0x94221ec0390839 0x9460c1871b070e 0xe620e80390869 0x8321c3c7290ecd))) (q (q (w 0x60c4ac820b0cf6 0x20cc187882a841b 0x20ac4ff879e861f 0xadc3cf441d856e) (w 0x3c449381b4886b 0x1b3c4168823038e 0x60c38d8c4301fe 0x57c1f240f187ce)) (q (w 0x310c07880d109de 0x60c30e871b0e92 0x3c600e83e701fe 0x3a20afc4ef0ded) (w 0x20ac3d488930552 0x110604d889881d3 0x11463f888951136 0x20e222cc09b1119))))) (q (q (q (q (w 0x1e9c411898303a6 0x115416986e283a7 0x74c06883350c6e 0xb4e3d380ff0c3a) (w 0xe8e42783a30fad 0x20d2169c2d30119 0x20bc3ee88330136 0x34402a882688bf)) (q (w 0x13343ce887480ab 0x11be22a812888c7 0x1baa238c1eb04c9 0x17f223bc4ed0206) (w 0x2f84453447b8a7a 0x1e7c09b882a8903 0x4de41787dd1046 0xa1e0a783a5050d))) (q (q (w 0xbfa09bc1371059 0x102c1b7845d00d6 0x1a9c566822105c2 0x21143f086cb109e) (w 0x43c08481c70ace 0x1874017894307ca 0x8dc0c942e181fe 0x229c41c88b50322)) (q (w 0x64e07f861d005e 0x18740a28495050d 0x20a4416428781fe 0xf96143889f05ff) (w 0x6c41ae847d03a9 0x1874017882f1066 0xba417041b181fe 0x60c4cf82e907ca)))) (q (q (q (w 0x75608f83b111ae 0x235c414800d1055 0x754170c8930762 0xf960b6875e83ab) (w 0x29e2205c7ef0341 0x60c4c3840b02d2 0x20e2242c1d5109e 0x20bc448448b941a)) (q (w 0x68411f81c10923 0xa3c05983a7092e 0x34a249c18312b2 0x91c2a4830f0566) (w 0x124c1d381a102f6 0x1a400286d5051e 0x60c4ac81b500d6 0x47c174848b0276))) (q (q (w 0x1214087818312b2 0x1b543d040d383aa 0x21240c1899f05be 0xa3e0ea80d30002) (w 0xfc406882df0869 0x11f420a80030d6a 0xbc41ae85b909ba 0x6d4035811f05d2)) (q (w 0xbc147810f000a 0x1c0c30e88d7086e 0x60c07f83b1133e 0x34e0ea80d30002) (w 0xb820eac1690f11 0x2843d340d381a6 0x1e9a147c0bb01a2 0x20a441342df80a2))))))) (q (q (q (q (q (q (w 0x1b2c5b2430f90ea 0x5a40cb43f1909e 0xb5415586d10f42 0x1e9c07883e7083a) (w 0x1b0446b830f00a2 0x3fc1d8899f0c3a 0x34c280800d0306 0x8e1958022832f)) (q (w 0x682155c7111511 0x34e069800d183e 0xb56421883f0a75 0x202a20ec05101a5) (w 0x13c441f82d50906 0xb5642787a70002 0x1e9c42184950575 0xaac27242bb909e))) (q (q (w 0x10d607e809e8557 0x1e040ae897908b5 0xaac186843502d2 0x1b2c06882d50576) (w 0x34c0cb884f1046 0xef20aec00d0f4e 0x1b1a10ec58f043a 0x236403a8903045e)) (q (w 0x874193830b07fe 0x14440c786971662 0x227a03ac4f1169a 0x10cc416418f8866) (w 0xaa406888a4843b 0xd320c7c18f043a 0x20cc15b879f093a 0x1e9c0c7813b07da)))) (q (q (q (w 0x107403a815d001a 0x4ec177819701a6 0x22ea03ac2e1001a 0xf2449540d390c2) (w 0x20f4421884b02bb 0x65e11b8610831f 0x8be087825f1071 0x6461e184610321)) (q (w 0x43c07f86cf050d 0x21d41cb8826850f 0x340c7810f050e 0xe5c44f42ab80ea) (w 0x63c08782ab105a 0x340db800d00ea 0x1764065875e831f 0x20d2155c6cb1096))) (q (q (w 0x34155810f072e 0xb8a15dc075031e 0x8bc15d80cb8196 0x1d40c7800d0556) (w 0x17642918598845f 0x3441582a91436 0x224c44783b10cd2 0x1d40c7822f1082)) (q (w 0x8ac1ed832c831f 0xaae028883e845f 0x1d441a88110169 0x210a05ac00d031e) (w 0xaee42786cb0642 0xe84280805101e1 0xaea16ac00d031e 0xdf416f42ab8556))))) (q (q (q (q (w 0x224c44788871056 0x340c7807505aa 0xb940b580fc85ab 0x14418687a707ce) (w 0x17643af807b077a 0x2d441186cb023e 0x2d60c7800d05aa 0x1441dd86610f4d)) (q (w 0x3fc0da86cf00be 0x2d60c780b5021e 0x3a2170c5d9111d 0x1d9c02887a702d6) (w 0x224c41582a905c2 0x3416a80b51082 0xb7a05ac075031e 0x12074c00501a2))) (q (q (w 0x226c00688350322 0x228c3fe884b10e2 0x63e03a88b9111e 0x6d403386310665) (w 0x21c4425888f031e 0x574421418f80ea 0x20e4147819282bb 0x16e41eb4191900a)) (q (w 0x111c21b83df0362 0x2b343fd87a70142 0x11cc26684190322 0x1ac08783c90972) (w 0x1b6400280bb036a 0x64607f86cf0416 0x6440c9c98b0341 0x340ae81830e06)))) (q (q (q (w 0x57603a80b5031e 0x1b3c437836304d5 0x5c14780c70736 0x1423980ff0bb2) (w 0x20f43f2886b036a 0xdf4190846108ba 0x21d44348827183e 0x3409d815d0fee)) (q (w 0x340db80b5031e 0x5764148822818f 0x6461d888d7109e 0x63c063800d0195) (w 0x63e155884a818f 0x400680c700ea 0x28460941b1816a 0x206c1478027009a))) (q (q (w 0x1d4047889b106a 0x13c4000800d018e 0x1360d8810f016a 0x3441c828f0009) (w 0x2b4203ac1b1016a 0x82c09b822f02ce 0x44c582670552 0x2d403a804d001a)) (q (w 0x20b44c18320811f 0x241c46e80a8826f 0x25f40cc86350476 0x4dc14782390da2) (w 0x23c3d3810f09e2 0x6c4026807500a2 0x3406380b50002 0x1d60068190809b)))))) (q (q (q (q (q (w 0x95a047c0e91071 0x1f7441980050192 0xaa415782b1105e 0x1443d381a1021e) (w 0x31c0268075011e 0xdf43d3404d801a 0x3402681b6811f 0xf0425182f6809b)) (q (w 0x185c12a82708153 0x112205ac0a9055a 0x1802063c7a1094e 0x3a62ca84490e7a) (w 0x3a20d8c4eb176d 0x18cc46489870cf6 0x6de3658c1c81d3 0x8e629682070df9))) (q (q (w 0x8ee00681b71085 0x187411bc23700c5 0x1d5415186750c22 0x194a155c2270446) (w 0x3340f0c1e10162 0x41c1558157126a 0x90c11183a30216 0x201441c87750c6e)) (q (w 0x1382155c13b114e 0xec407f891d0d56 0x17244ec828285ab 0xb5416942838c96) (w 0x1f7a169c3cb0276 0xcac2018bf51666 0x74c2258bcf088e 0x13542bf80bb0f3e)))) (q (q (q (w 0x1d74111822701d2 0x161c2a4804d0fba 0x3a62e3823b001a 0x5e40fb82070505) (w 0x274c27d81c30696 0xaa449f893516ca 0x14042e380e90486 0x3411d80b30556)) (q (w 0x4f40ab40e98a92 0x3a430382a9072e 0x3411d80b30556 0x83441340e98a92) (w 0x1524074886b03a7 0xa72074c23b001a 0x19f420c834b130e 0x2d944e9893f044f))) (q (q (w 0x171c12188290956 0x1da4416898b00ce 0x3a444a889f10d2 0x34026846b0476) (w 0x11840e1823881d3 0x171c5b289d3127e 0xf1418983508387 0x1ba4058820700d6)) (q (w 0xf7c1ab85b309d6 0x152424784870912 0x7e41e282048473 0x180c53182f70836) (w 0xb2405482390732 0x266c4e689871286 0x3d40858107120a 0xc7c33d867d0d06))))) (q (q (q (q (w 0x7e6121854905ea 0x20e445385490419 0x1ba435a81b0840b 0x21c103814308aa) (w 0x27d40548acd093e 0x27344c388dd1286 0x19ec33e867f0d06 0xeba0a1c5c7105e)) (q (w 0xbcc0e0822d03fa 0x171c0a1859505ea 0x11ac280882f0fba 0xa455f41438a92) (w 0x40c10740299666 0x5e4066846109f6 0x24fc4e9810b020e 0xe5c49a815716ca))) (q (q (w 0x50c12182a90b8e 0x3a40448075040a 0x3a60268587001a 0x27a423084a30b05) (w 0x2d944e9810b019a 0x90c1cb8157139a 0x209c60f80ef0cf6 0x3a443587e5061e)) (q (w 0x3a60068075040a 0x24fc4e980fb044d 0x171c1cb882916ca 0x225444f882d1316) (w 0x11ac006807501d2 0x30ec10740e9809a 0x53c23085e70cf6 0x210c1e484b90416)))) (q (q (q (w 0x1f8441e884f1096 0x20e2077c0e9108a 0x7e20a1c8a7041a 0x228c41a88110386) (w 0x6c62a481430ffa 0xaa42f287dd04ed 0x117433d873705e6 0x70e25c820b08c2)) (q (w 0x140400681430362 0x3bc074804d0a92 0x47c17481d281d3 0x3bc2a480e910d6) (w 0x19ec00682fe81d3 0x3a4077c89f0416 0x6c600681b681d3 0x1b6410180a904c9))) (q (q (w 0x4a410583cd00d6 0x229c40281b786de 0x1e9c006805508de 0x8ec074804d04de) (w 0x1a4035825a83a7 0x2cc1b782250452 0x201441c88b903f3 0x1542378205914e)) (q (w 0x74c00688e90f4e 0x8ec07484f1009a 0xce400f40ef81de 0x1e741ef8349071a) (w 0x250c47c85ef0f6a 0x17142e7897911ba 0x25ac33d867f0d06 0x66c22a850105e6)))))))) (q (q (q (q (q (q (q (w 0x21ac026826f0f4e 0x23a4047401f90ea 0x7c438800d104e 0x13c4077887510d2) (w 0x55a00fc04d01d2 0x3a63d3808f81a2 0x47424683df03b9 0x1e9c06881d10f6e)) (q (w 0x47c44e86b100a2 0x213c41c889f0486 0xa12077c2f906ee 0x24c43d3411d81a2) (w 0x47a0abc48f00a2 0x74e17d819b913a 0x3a20abc37702ae 0x210c416898b00a2))) (q (q (w 0x7c00680ef02ae 0x2ac50e40e9809a 0x87c5a68181080e 0xbe407484f10862) (w 0x7e026801f06ee 0x8e27280231471 0x14d42d082211295 0x1e5a074c48f1472)) (q (w 0x90c0f687850d92 0x1e9c427883901a2 0x3bc07484e481df 0x34026801f0046) (w 0x3a60a1884e8047 0x3a437a80cb1069 0x7c2a4800d0046 0x2f0410a85a08047)))) (q (q (q (w 0xdea065ca390a6a 0x13c440b83fb0156 0x139406582ee8157 0x3ec1e640cb89e2) (w 0x3a610286f50f3e 0x81407486f5056d 0x1e9c02a80cb0322 0x8c00684f111d2)) (q (w 0x32e00f813b009a 0x25e458c84130629 0x307c187867b12d2 0x207c1ef80cb104e) (w 0x23a43d380550156 0x13401184f1001a 0x74c5158a388047 0x13400f802306ee))) (q (q (w 0x213c0638842803f 0x3ec224848a8047 0xec40d0861f12aa 0x8e006848f0046) (w 0x13dc29a8937023d 0x32e41f83f0818f 0x227c074c0d1036d 0x3be45388051072)) (q (w 0xc3c077879d05fd 0x55e105867b0db2 0x2e5406387a70196 0x47a063c01f09ee) (w 0x22e2065c32b0a36 0x226a0c8c79d08c6 0x64444c889f089a 0x1b6439b80cb0f4e))))) (q (q (q (q (w 0x227a065c4f70416 0x65417884cd089a 0x19ec36c8737061e 0x2fd406380cb0416) (w 0x123c00f804d0046 0x121c1b981388047 0x99413840c78242 0x1edc12188068197)) (q (w 0xb4a090c84f1072 0xa8c0ed822d0112 0x2cc179842d0382 0x213c41c889f0486) (w 0xc3c2c388a7100a 0x7c105867b05e2 0xf2c16a4089801a 0x1f74158822c8273))) (q (q (w 0xbcc2ca881d105e 0x4e40c8c5c71052 0x2cc10587370cf6 0xc3c178808905fe) (w 0x34105867b0b0e 0xf2c0c841d3803e 0x82c39b867b0ff6 0xbc404482ff0166)) (q (w 0x19ec0e987a7061e 0x7c2c3800d0416 0xcac06386b08113 0x454223844b0806) (w 0x7e405d80d10f4e 0x20e445c811f0242 0x229c4028875109e 0x4861d8861f09ee)))) (q (q (q (w 0x646105867b02b9 0x82c33d88291069 0x13ec27e8ac883a7 0x70e0e181d283bb) (w 0xbfc0e18c1f1839 0x34105867b0242 0x8c00f804d0112 0x2264c5808e8047)) (q (w 0x2b340dc845d04e1 0x165c358408f8152 0xb41448b4d0176 0x20e417c892d0332) (w 0x96c0ed82c8805b 0x1af40858019054a 0x1e9c14584ef066a 0x187430c861f005a))) (q (q (w 0x3fc01283b10486 0x213c45a800d1072 0x13dc02688a7100a 0x5ec216402d803e) (w 0x171c5df80868243 0x1fec3ce8455023a 0x1b6401285870a02 0x1443d3820b0e4e)) (q (w 0x21c044882c810f 0x340ae80510f4e 0x8c01683b111ae 0x22e41808838805b) (w 0x104404882f4810f 0x1154240867b06d6 0xeb43fd820b0e4e 0x4dc11782af0eba)))))) (q (q (q (q (q (w 0x115408e87dd106a 0x1af2044c20b004a 0x224416898b0486 0x1864006818f010e) (w 0xb414a87a7004a 0x8c00f84f7009a 0x18dc1e582128047 0xbca016c8750eea)) (q (w 0x82c33d80fb06b2 0xb40b385de810f 0x1edc105867b0802 0x3bc3d3402d810e) (w 0x213c011804d005a 0x21d40068839113e 0x180c1c781f0805b 0x82c39b814f0e02))) (q (q (w 0x7c440e86168113 0x22425183f301df 0xa8c31d8453089e 0x1cdc36080f5054a) (w 0x3fc1e681a10db2 0x1e9c044c0d10416 0x22d440288a700a2 0xb40268839003e)) (q (w 0xb6011889f001a 0x51a08ec74d006d 0x80c12b4137819a 0x165410787dd0562) (w 0x34406480cf05e6 0xbc42408129078a 0x82c33d8727061e 0x115400681570ff6)))) (q (q (q (w 0x47400f802d0f4e 0xb4011804d0362 0x23dc3d34023801a 0x340118192823b) (w 0x4a61fe83cc8047 0x11b414880f90f3d 0x34425e87dd0166 0x115409487fb0902)) (q (w 0x1b6439380510f4e 0xb4026813b0416 0x20b2011c00d0046 0xb400680230dea) (w 0xdbc20283cc8047 0x7c5f48052805b 0x95a026c04d0046 0x1f7407cc263012a))) (q (q (w 0x21c40383ab105e 0x2cc4aa81c101f6 0x187c07f861d0342 0x1bd418041478762) (w 0xbc403a8147056e 0x134105867b032a 0x8e0068023003e 0xdaa026c2fd0f4d)) (q (w 0xaa4180407b80f6 0x5760d081579022 0x20e20c7c73f023d 0x1a2c1b341b1801a) (w 0x9ac036847d0c46 0x914444861080db 0x1a40a241c3821e 0x7b6174883883a7))))) (q (q (q (q (w 0x82c33d88291061 0x8163a7860083e3 0x18043ee82b10e9d 0x20a405482f30b2a) (w 0xc3c0a180b30b8e 0x19ec2c38075001a 0x152410587370db2 0x1804158854a8287)) (q (w 0xbcc05985950c06 0x84e3f8889f0b8e 0x82c33d87370286 0x1c8a0a1c5870a92) (w 0x856449870b021e 0x85410f820d03d9 0x7b62a488a7109e 0x128c0fe87ed0e0d))) (q (q (w 0x16c30084c50562 0x171c05982f30b2a 0x85610587370cf6 0x6f210fc2450c21) (w 0x8541bb855f0ad6 0x1cdc2a484f503da 0x1cdc10980230416 0x161c2a4820b0cf6)) (q (w 0x20c3f141438286 0x17aa0dec2f906a6 0x1cdc22e846104ee 0x171c105843b0e4e) (w 0x213c42588470a3e 0x8340d841ed8fc2 0x83441541b1914e 0x118413b42139112)))) (q (q (q (w 0x2044154843b0fba 0x6840f88737093e 0x342e3820b00b6 0x152401181ed0362) (w 0xba441641b18286 0x171c28f811f127e 0x6c444f88971136 0xf720a1c0230286)) (q (w 0x10fc0a785710522 0x1a3c103808f0166 0x23e32d865d0cbe 0x27404788290491) (w 0xb0c2ca80f70b5e 0x235c4a187271466 0x7bc10580250b0e 0x7b41d885c701fe))) (q (q (w 0x213c42488470dda 0x154a047c8450fc2 0x8b20d8c1db0ae6 0xa8c0858611046e) (w 0x47c17488390916 0x187c38181c10362 0x60c05981a10c3a 0x22d407f84e90762)) (q (w 0x161c4538805115e 0x23e0118143011e 0x128c15782b10409 0x2cc02d81a10e6e) (w 0xed20f6c7f90416 0x20c441787dd01ee 0xabc158881d0e32 0x28cc251849f0552))))))) (q (q (q (q (q (q (w 0x6840f687270e6e 0x171c105802500b6 0x50c2c3808f001a 0x2af4107408f8046) (w 0x816134856d03db 0x22bc45a88b91446 0x1cdc38688a7100a 0x1fe401d42078416)) (q (w 0x13a407b403b9162 0xec1f488ab1212 0x1804251849f03fa 0x81c2e3859500b6) (w 0x28cc05982f30382 0x9433d87270e6e 0x50c011808f0416 0x2ee420a83b48077))) (q (q (w 0x165407b881d0382 0x28cc38181a10892 0x7bc33d87270e6e 0x82c01281830166) (w 0x225444f88970b8e 0xec2f188990fe2 0x154a01dc0230286 0x51202dc1db03fa)) (q (w 0x2f414680b100c2 0x18441168063017e 0x8ac1f240638312 0xafc1ba857e811f) (w 0x782058c0ff0c3a 0x7dc0208017048e 0xeac2bf880702f2 0x187c07f861d057e)))) (q (q (q (w 0x88c03140bd8762 0x1e5c32a816b0eea 0x70405e87b702d2 0x201442780b305e6) (w 0x82c33d8587114e 0x1d3a05fc0ff0c3a 0x112430082b10952 0x5a43d081a10166)) (q (w 0x1cdc2c387e10816 0x152405f85950b8e 0x50e105867b0076 0x166c383851d1189) (w 0x15ac0fe83930f5e 0x8840e080bd0566 0x2cc17984490c02 0x2fc2e385950286))) (q (q (w 0x9433d87371466 0xec2c380230416 0xab403140bf8a92 0x19cc48d40638382) (w 0x51c3db827901f6 0x16c031879702d2 0x187433d861f0e06 0xec40c181a10382)) (q (w 0x2cc07f820b09d2 0x2014457884f116a 0x161c01d8023114e 0x15cc3204063817e) (w 0xac4124865b0c02 0x6843f088450552 0xb0c2ca85af013a 0x940f7867b0e6e))))) (q (q (q (q (w 0x171c42486ed0416 0x50e3fc8706813b 0x50c0b4800d028d 0x18041c981fd0666) (w 0x112439b81c1055e 0x161c10580b30342 0x2fc031809d0b8e 0x712031c0230076)) (q (w 0x1dd42a480bd02d6 0x22e442780b30e52 0x14843b98504813b 0x9a45dc85cb0372) (w 0x15b4274814d0d9a 0x2434382809d116a 0x22e41d980b3138a 0x2764538805115e))) (q (q (w 0x26bc4f4819916f5 0x2eb4223830d07be 0x62405687a701ba 0x1fbc15885750aee) (w 0xebc2ca82a10d96 0x1c9c51982c30bd6 0x82c012851f0cf6 0x1f84423884b0876)) (q (w 0xada056c5c7108a 0xaa405e81c5001a 0x2f6059809d0342 0x7bc07b84151211) (w 0x2f42b688ab09d2 0xabc300839303fa 0x1c9c39b8a330382 0x9405981a10892)))) (q (q (q (w 0x27405685c70416 0xee01180630076 0x119404a823f04ad 0x8840c74063879a) (w 0xf2419b84cc813b 0x2ec068811c815b 0x2fe4d0830a817b 0x1a4114822504b5)) (q (w 0x123c3dd40dd8166 0x72441c40f7899a 0x224c087800d023b 0x20a40e34143909e) (w 0x12420a6c20b0cf6 0xbcc41484750562 0x152403481910166 0x514105867b0b2a))) (q (q (w 0x3fc30e8143029a 0xdb41dd4189801a 0x112c192890f0616 0x17c0c4830f0176) (w 0x18740a683cd028a 0x3410580ff0cf6 0x9320a6c1430076 0x2c6435e810d033e)) (q (w 0x210441186cb09de 0x62601d8023108e 0x119423a80c90495 0xac40e3882f079a) (w 0x62405982f31052 0x187430c8595001a 0x82c07f80250cf6 0xec0a1814d0f4e)))))) (q (q (q (q (q (w 0x93c2a283ba8287 0x39624a80e4829b 0x63e0e3810f106d 0x5c13581e71055) (w 0xd640bd80950082 0xf342328475028a 0x99c076818f07c2 0x1874217807505e6)) (q (w 0x82c33d82f101fe 0x622020c00d0286 0x872076c84f0b2a 0x63c277882b056e) (w 0x1043d380ed028e 0x19ec30e861905e2 0x3410580ff004a 0x13f430040418286))) (q (q (w 0x26412940ed89fe 0x1ac204cc96d06de 0x21f447b80db01ae 0x21c41484f312aa) (w 0x19ec0d0803711d2 0x5340ab40db8416 0x5402f88750096 0x22bc41c80d1066a)) (q (w 0x3fc30e846b100a 0x68413380db0f4e 0x104011800d00ea 0xd040c641438076) (w 0x121c09983df041e 0x1fec31d848f027a 0xadc0c989830f3a 0x22fc0a188290fba)))) (q (q (q (w 0x19ec07a80fb0216 0x3fc360861d0db2 0x1e9c105873701da 0x1d40d0826701b6) (w 0x8c01d8041001a 0xabc04a824a8083 0xd642328475079a 0x1cdc0768041023a)) (q (w 0x2cc10581a10382 0xee01d800d00ea 0xbcc33d80970109 0x130a020c7e10f42) (w 0x21f439881870402 0x2e200800b11e6 0xcd403ac05f0095 0x12542db86d6810b))) (q (q (w 0x540068054812b 0x17cc5f6405588d6 0x2206dc03b012f 0x228c0704009839e) (w 0x78c39d88710ffa 0x6d400b80dc81c3 0x37208ec82d03f2 0x47444d413380d6)) (q (w 0x1fc444a8869110e 0x1afc0ee411d9086 0x20f412187528287 0x3841d883c90c3e) (w 0x20d2070c26d03c6 0x51e39d884b04be 0xb020a6c92b1081 0x2ec36c844712a6))))) (q (q (q (q (w 0x125401e87a705ee 0x70a01ec10f0866 0x8a411280cd0546 0x97c05981f90342) (w 0x50c01e87ed1056 0xf44334157829a 0x3840a3814d02ae 0xf606d800d023a)) (q (w 0xda2070c87f1079 0x72c1a1834b0ea2 0x34c438411d8d16 0x34e0f180e1050e) (w 0x4da0abc2a517c5 0x34c495413780d6 0x22243f681f881a7 0x11620c4c841111e))) (q (q (w 0xec2f08189051e 0x223c41588890fda 0x36c01e80d310ce 0xa3c2204189801a) (w 0x221c44d882d000a 0x62442187f1112a 0x178406d803d001a 0x2d541ca403d8076)) (q (w 0x19dc1b787a7074a 0x62607f86c11256 0xcec208801313b5 0xe5422582b90812) (w 0x1e9c067835e831b 0x62405d813d031a 0xf140d782d90212 0x3fc495861d0d9e)))) (q (q (q (w 0x1f84423883d092a 0x136c5d3413d908a 0x15ec29e85a68313 0x2fe20c6c59f0b42) (w 0x10e436682f30a3a 0x4f609e8840831f 0x10a0c8c10f01c9 0x43c00b8473077e)) (q (w 0x4f41098005036a 0x3840a640438a92 0x310c0aa88268327 0x182c01c844f0192) (w 0x1e9c3a483e701a2 0x6d40878191002e 0x10c0c98213000a 0x3fc01286cf0586))) (q (q (w 0x3401e803b0276 0x8cc0c640178a92 0x20f409c875f0073 0xc6c1fb834e8087) (w 0x4dc02187a701a2 0x1b043678567005e 0x82c07f86d90c3a 0x1f84420883d1046)) (q (w 0x4e43b340c9908a 0x103a01cc039050e 0xe43d3843310ee 0x55607287a68073) (w 0x1fdc413800501a2 0xbbc064803910ce 0xec006803d0276 0x10cc3d34005802e))))))))) (q (q (q (q (q (q (q (q (w 0x21dc06e84de802f 0x7e406686ab0176 0x219c415888f01fe 0x34c3f6888903c6) (w 0x1600680050326 0x55201cc13d0075 0x1b3c30e810f02be 0x33601c80c981fe)) (q (w 0x75a069c3df05a1 0x171406987a707d6 0x6a402d81010b66 0x2234059824309d2) (w 0x222c3f688671056 0xb0c30c8039019a 0xec0c18703004a 0x974290812c8073))) (q (q (w 0x2ee405d887701a2 0x7e406084e90832 0x84c213814f0486 0x78c433882b111e) (w 0x32444587ed1112 0xb0c38180390326 0x178401281831466 0x14006803d0076)) (q (w 0xa6c60b8a868073 0x994188405b885e 0x16c3d3831901a2 0x4dc00181030d6a) (w 0x1b0423e8567005e 0x3fc1ae86d90c3a 0x20f441188490416 0xe42287e1108e)))) (q (q (q (w 0xe00180170322 0x1fc0e181f5001d 0xd6415282a30c1e 0x1cac17987890542) (w 0x4dc105867b0fda 0x20ac43380ff0c3a 0x64a001c0031082 0x64c00b80030322)) (q (w 0x1164447400f8006 0xc00787ed1112 0xec2f080050072 0x1eaa001c00d007a) (w 0x6d404380671402 0x21a4443882d0a16 0x4ec00680031086 0x236c48084868007))) (q (q (w 0x3e5a08488800b 0x2a406782030195 0x5e3fe88a3036e 0xbe24f85cd0121) (w 0x12e201cc3050819 0x38418c8015068a 0x1b6442288471096 0x50407f86ab0416)) (q (w 0xf3201ec0251466 0xf0413a405b8132 0x1a41aa810307c6 0x4dc229832f04b2) (w 0xc64068833509de 0x211c41e8823087a 0x1b6409d88450fc2 0x3fc360861d0416))))) (q (q (q (q (w 0x77c0fb80b280cf 0x15441818361033a 0x15ac28e8261122e 0x167c11a85a1151e) (w 0x47c42282330462 0x2eec3af88490dda 0x20f4411830b0272 0x1a65c684f5108e)) (q (w 0x8d44c082610459 0x1f1c05981b10942 0x20cc0d0875d0e32 0x161c418882f0fba) (w 0x8b203fc0251466 0x6c40e080998546 0x1dbc05982f309d2 0x19ec3b6876b0eb2))) (q (q (w 0x228410640c18416 0x7040fb80988193 0x2cc179842d01da 0x167c2b580c9067a) (w 0x1fc12180c10466 0x19ec2c3830b1776 0x47c27a820b0e6e 0xb645c680690272)) (q (w 0xbcc5b985ae80ff 0x21b441384e90486 0xc2c5dd807f10de 0x19ec16c8b8d00d2) (w 0x13d401282c30416 0x34407681b680d3 0x40a03fc20b0e6e 0xcbc067820303a6)))) (q (q (q (w 0xc6405481b704ca 0x1fc418882f087a 0x82c36c813b0282 0x28cc07f86c10c3a) (w 0x66404e4099804a 0xa2c059842d00be 0x2644138243066a 0x1c0c03487a700ce)) (q (w 0x940c1861d0c32 0xc01d80db01fe 0xf7c4a34069801a 0x146422180bb0332) (w 0x27629c832b181a 0x306115892f159d 0x24c31e82551711 0x74404f88ff047e))) (q (q (w 0x51204fc22901f6 0x187409b80dd0406 0x1bbc45840cb81fe 0x612010c8ab0042) (w 0x2cf4214849b01e6 0x3361fa80e3088e 0x33606681a70f8d 0x3d4039873f02a1)) (q (w 0x2fd40638abf030a 0x2ec053809f0f3e 0x112c2218221044a 0x1474287850d00e2) (w 0xc241c283710f8e 0x20bc2f080cd060a 0x13dc41188350fba 0x20d413680c10eba)))))) (q (q (q (q (q (w 0x2fd40b84071904e 0x111c05180d7090e 0x4ec5d8805d0806 0x121c20187de80e7) (w 0xbac5fa8127018e 0x1c45cd811500e6 0xc41a826d023e 0x1c601d800d00d2)) (q (w 0x46c1e680bb179d 0x123c04e802901ea 0x212c26484cd0f42 0x139c10586d908d6) (w 0xf7c071409d89ee 0x90c2d785b30b8a 0x27e27380250586 0x27604f809d1079))) (q (q (w 0x212421c834b0a5d 0x4745cd86fb00e6 0x133408f849f022a 0x212c07080a902ae) (w 0x11ac2f08845123e 0x1c3436c867b0a02 0x27407f86ab0416 0x1c401d800300d2)) (q (w 0x2fd449c802880e7 0x50c106409f8f66 0x21c2a48b9b013e 0x7dc0838378813f) (w 0x97c16582a50546 0x228c05982f3085a 0x187c105867b0ffa 0x3fc30e81370762)))) (q (q (q (w 0x63c06440a78486 0x3061e4820b0cf6 0x5e40be84670ff1 0x27c06080a6819f) (w 0x1a4038809d00e6 0x63a039c03b0006 0xbcc24f82a30122 0x21c410688bb0166)) (q (w 0x1cc435883d0fca 0x1a4038820b0cf6 0x2a423840718076 0x1f74095826d036e) (w 0x1b64413882f1046 0x1ce07f86ab0416 0x2cc02d881304c9 0x1f8442584c90152))) (q (q (w 0x34410586d9108a 0xa2c0bb807e80b7 0xc74012861900b6 0x64135407f81a2) (w 0x21c414581070e52 0xfc03f883d0fca 0x1864039833509de 0x1e9c07f80250c3a)) (q (w 0x34001846b00e2 0x3d4014407180d2 0x11a411f833f08ca 0x1b1405a8833056a) (w 0x1e7c24782250cd6 0x127c08e81c1031e 0x132445d80b30152 0x4ac0d0883504da))))) (q (q (q (q (w 0x209c41788230fba 0x1b6433d846b0bc2 0x3fc355820b0e1a 0x1cac12e4029885e) (w 0x2e3432740918832 0x2a42668091067e 0x1784422891f1096 0xa4217820b0db2)) (q (w 0x19ec0c7820c813b 0xf240a1809f8416 0x276014809d014e 0x2ca05ac26903d9) (w 0x834060c8bb040a 0x21ac41e87e510e2 0x1c34014809d10da 0x1ca413540298416))) (q (q (w 0x21c400c803f020e 0xa2c19a84ef0fca 0x1e9c03380730132 0x9430e86190052) (w 0xec034807101fe 0xb3a033c00d0006 0xe4200811317b2 0x132c24780de80e3)) (q (w 0x18ac07a811b0146 0x143401a85d50102 0x23dc47888bd0176 0x384474840108d6) (w 0x2064788184806b 0x1c3d984b5018e 0x77406e40078072 0x4dc0038383019e)))) (q (q (q (w 0x3fc043870d0c3a 0x1e27884010416 0x1f94438809b10dd 0x1c401a800710d6) (w 0x178401b88e909e2 0xec033800d0006 0xd603987a6800f 0x77406e81790241)) (q (w 0xdbc035805b002e 0x1c3436c80d1079a 0x204c1f940178416 0x21c40d080b31176) (w 0x1b0400b886b0fca 0x4a410580ff0db2 0x1e9c06d803501a2 0x34001846b000e))) (q (q (w 0x9940c481ea800f 0x20bc23580a9078e 0x19ec01b87a70fba 0x1aac10587370db2) (w 0x1e9c18c801501fe 0x20c441387dd006e 0x5dc023401788d6 0x286c08382890376)) (q (w 0x17542fa40358486 0x9c3f985c28073 0x236c4808912804f 0x16cc2158a22808f) (w 0xb5c54b82c706ae 0x16e07a88310e32 0x288c1f784a30711 0x16cc0d8841703ae))))))) (q (q (q (q (q (q (w 0x1cdc12184e90202 0x1c0c01282c30c32 0x1fb4083810b0306 0x15b455e810f1112) (w 0x222a035c20b0e1a 0x5f423b407181ca 0x210401e804c80e7 0x12e426680ad091e)) (q (w 0x1b643f08845107a 0x3fc355861d0416 0x282201ec0f51096 0x13618583250752) (w 0xf3453484d51851 0x26607f861d0276 0x212a04ec3e7150d 0x28e420875f0ca2))) (q (q (w 0x492056c2810ec5 0x100c46940c78806 0x1d7c28387a081a7 0x23a43d340d79096) (w 0x286c05d812c81b7 0xec433489b90486 0x37601282c31466 0x1e643e483a702b1)) (q (w 0x3860f2811e81bf 0x47a071c219023d 0x84408f40e58436 0x4062b1811e81e7) (w 0x47a081c8d5023d 0x2cc408f41138d12 0x46e0d2811e822b 0x47a08ec3d9023d)))) (q (q (q (w 0x15c08f4121825e 0x20e041811e80af 0x47a092c941023d 0x1ec08f40438086) (w 0x47e0de811e80f7 0xec046c2790119 0x8bc3ec8c2a824f 0x4ae0c581268253)) (q (w 0x7a208bc22b022d 0x4b62fc85f50262 0xf9c12c801b0531 0x54c42084530212) (w 0x34401f805f0096 0x210c42584ef066a 0x1b643f088450f82 0xe841d8891d0416))) (q (q (w 0x16ba084c279003a 0x1b2097c4ff09f2 0x53442083db079e 0xf3402f803f0096) (w 0x152413f819f06de 0x1b61d088470fc2 0x14242d8851d17ed 0x112c223830d07be)) (q (w 0xec433482890176 0x972098c0251466 0x44c05f829b0822 0x28c42083d5079e) (w 0xdbc02f804b029a 0xa9c036813104fa 0x4242178c1d0542 0x21142f087c100ce))))) (q (q (q (q (w 0x4ac07f89431086 0x1e82036c84b108e 0x58406b40338066 0x684153878102b6) (w 0x832036c84300da 0x9416180bf825e 0x426121854901af 0x2d0417d406d80da)) (q (w 0x1e02098c3771822 0x212c39580b3011e 0x35a036c06d011f 0x42403640d78486) (w 0x4e60b1833280db 0x1e8407a87eb03f5 0x1f8408f814b0106 0x7208fc377108a))) (q (q (w 0x1b413c811f010a 0x6b208fc0ff0c3a 0xeec30281ff06ae 0xa6c24a83d50b6a) (w 0x28c42083ad1256 0x250c36787e1023e 0x19ec0ab873701fe 0x7208fc84b0416)) (q (w 0xf40c984ef01ee 0x18744a1811f107a 0x210c42587c101fe 0xdba01ec06d04f2) (w 0x25bc53b407580ea 0x9ec13e80750f9e 0x3b40e082a31166 0x4c427380b305e6)))) (q (q (q (w 0x82c39b867b0a92 0x9451983b10c3e 0x6e00d8508823f 0x1ca40f9826b0b16) (w 0xd6401f873b11da 0x2cc0128a3306de 0xbcc151873701da 0x1f2a09dc20b0cf6)) (q (w 0x4ec09ec7d30842 0x5ec13d827d0482 0x3b40e082a31166 0xe8408f80b305e6) (w 0xf403685e10a92 0x187c10587370cf6 0x21b208fc12b0762 0x7e4135858b0036))) (q (q (w 0x94519872903e6 0xa8c39b80ed0166 0xbcc1ac810b06de 0x1bfa00dc20b0cf6) (w 0x21c409b802d00e6 0xd64085801b1156 0x5ec0128a33123a 0x22cc120827d04f6)) (q (w 0x7041d8861f0546 0x3b433d82f30166 0x7200dc20b0e6e 0x24c45d80f707e6) (w 0x6c3e987cb0f8a 0xa8c459817b04fa 0x2cc17980ed0382 0x1b6433d854904f2)))))) (q (q (q (q (q (w 0xec430f820b0e6e 0x1f2a016c0ff0d82 0xb4056c003015a 0x1b409585e1023e) (w 0xf6047802d807a 0xa8c03a827d1165 0x2cc17980ed0382 0x82c39b867b0a92)) (q (w 0x6c01e83b10c3e 0x1b409585e10a92 0x5b43bc401b807a 0x6c395806d81d6) (w 0x6e105867b005a 0xd6408781d5154d 0x82c33d872b05e6 0xb600d803d005a))) (q (q (w 0x1cac07581670ef1 0xf400d802d01be 0x6e0c5820b0cf6 0x7404187eb0c09) (w 0xddc2af856b010a 0x2474105873704f2 0x1f6c0b9402d8762 0x2c8418587e300ae)) (q (w 0xb447186570d2e 0x6c42184f50f82 0x2a1c0868424807b 0x741f384ef089e) (w 0x53414d8347007a 0x210c3e0802d1082 0xe842a48279108a 0x42427a83b1123a)))) (q (q (q (w 0x12545d3402d8316 0xf610587370cf6 0x884150803909a1 0x19ec03ac0b305e6) (w 0x4ac00d83290416 0xcc4026402d805a 0xdb408e859e809b 0xb6450240df8af6)) (q (w 0x4362be812481ef 0x15a40c08687088d 0xbe41bb808307ea 0x4760ec84b68107) (w 0x1e0422b80c506fd 0x3164218279003a 0x281410b830709a1 0x17e208fc3290096))) (q (q (w 0x240a01cc039142e 0xe415e8125821a 0x17c04a413b8c1e 0x274420407d80fa) (w 0x22c09f409d9086 0x11e2029c1cf00a6 0xac33a80d10c3a 0x22e6168b01141a)) (q (w 0x10607e80411081 0x6ac00e80bb088d 0xa8402082430116 0x3f421484230bea) (w 0xb64015861b0616 0x13942c3854904f2 0xb427a805301be 0xae0c5812b0036))))) (q (q (q (q (w 0x1060b7847b04e5 0x47c020860f0249 0xac0c5804d00ae 0x9e406f81cf09ca) (w 0xae00d802d0256 0x42442180690f81 0xb60c5801b0056 0x1f0402180550039)) (q (w 0x1f844218847107a 0xdc455f40418316 0x1e9407a8039060a 0xbcc04383cd0542) (w 0x19ec01587c5017a 0xe6095801b0416 0x23a400580a50101 0x10e5dd80748017))) (q (q (w 0x22cc3e7897b037d 0x3b415282a301d2 0x10c27380b305e6 0x1524005801d0282) (w 0x187c10587370cf6 0xe40128a330762 0x62c13c802b0082 0x10e016812b0036)) (q (w 0x914039827b0721 0x4dc459810b020e 0x1de415282a306b2 0xbcc3c7877b0f1a) (w 0x152402180b30e56 0x82c33d85870bc2 0x28cc1d8861f123a 0xac0208039004a)))) (q (q (q (w 0x4ac00d818b04f2 0x9f400a4043805a 0xa8c00588b3003a 0x1cac179878b054a) (w 0x225444b87cb0166 0x10401c80430fe2 0x9e4015854908d6 0x19ec00d802d0316)) (q (w 0x4ac1d8861f0416 0x1f2c01e87c88017 0x62c015800b0006 0x90c05f400b8256) (w 0x1cdc33d854e802b 0x2e095800b0416 0x1f5c3e58455083d 0x2c00f808c8037))) (q (q (w 0x45c03b401f8316 0xb608c8abe8057 0xe601282c30345 0x1f04421807f1079) (w 0x941618549002a 0x176c1e9801e802b 0x38c5338bc10616 0x2c00f87211626)) (q (w 0x34c4fc817e807b 0xa7c01888db000a 0x14cc48880470a26 0x16005801f007a) (w 0x1b7c4fc82930301 0x28542c0800f1682 0x2c0028bbb06e2 0x3d41ef848c800b)))))))) (q (q (q (q (q (w 0xb0c12183b90b66 0x19c3e0400f804a 0x2143e040319086 0x15940ec800f0316) (w 0xf61d8891d06ee 0x139c0ec855d001d 0xf40c58014801f 0x742c284e708d6)) (q (w 0x9e40058005019a 0x15641734015803e 0x2c00f8015059e 0x3941dd4015800a) (w 0xf600a83710aca 0xc4264802d0f41 0x3c4258843107a 0xc140028565007a))) (q (q (w 0xc2007c01506e2 0xb0c2d982430316 0x2f6426b83df004a 0x139c005800f00de) (w 0x2a62002c015000a 0x54002818701e6 0xeda002c00b003e 0xe42e285f70a1a)) (q (w 0x15943c084e70c72 0xf9c1ab84c70abe 0x4244218841013a 0x161400280ff0d82) (w 0x7c0058051003a 0x64c421400f84f2 0x3c00280158212 0xb61158960801f)))) (q (q (q (w 0x212c421875f0146 0x1400781130212 0x522007c005002a 0x140628bed00f2) (w 0x2c00f800f00a2 0x4240c580310212 0x15ac1c082fa800b 0x2c1bb85650336)) (q (w 0x1f02007c00501c2 0x21040c5805101e2 0xe84005850104f2 0x2ca007c109001e) (w 0x20f426480310066 0xda200ac84b1086 0xce35281b90686 0x82400781090029))) (q (q (w 0x23c002800b003e 0x7c04b854901ae 0x40418540058016 0x9c0508105097e) (w 0x46c48a8b2100ba 0x3e27881230262 0x560058005003e 0x21a2013c0071085)) (q (w 0x1fc444a889b0266 0x9c147800706de 0x142a48a19002a 0x26200ac18b0016) (w 0x5b450c8169051e 0xc2c29c82730316 0x4c4589887306e2 0x152400a80010156))))) (q (q (q (q (w 0x9e4005801f09e2 0x7c0028009000a 0x147c06e40018016 0x1f9c00d87d3003a) (w 0xec3eb87cf0f82 0x1d7a002c00104f2 0x2a5c33683570206 0x1bb4424884b1086)) (q (w 0x60c381820b0e1a 0x30400840098002 0x254434d86a302ea 0x1e2a005c20b0e1a) (w 0x2cc380878f016a 0x1c34064856d0e56 0xb0c121812f0416 0x2bc06380cf004a))) (q (q (w 0x24121812f0016 0x401282c30cae 0xa8c0ef400985f2 0x15440ec856f0242) (w 0xfc1dd835701ce 0x34419a84ef00be 0x212442587c102ae 0x82c33d88450dda)) (q (w 0x60c38183b1123a 0x9e4004801d0002 0xd5c0ed8a108023 0x641dd825b006a) (w 0x13bc145805f0216 0x19a448e80d1066a 0x740c187030762 0xb0c121812f04f2)))) (q (q (w 0x2af41cf4015804a 0x4d445d85cd0362 0x1f3c3e589b90eca 0x3240ab80150037) (w 0x19ec00580af019e 0x60c381820b0e1a 0xb0c121812f05f2 0x13a40d8400b804a)) (q (w 0x13bc085803504b6 0x19a448e80d1066a 0x4bc0c187030762 0x7e01282c30486) (w 0x19ec06781570036 0x60c381820b0e1a 0x941618243025e 0x1b8192)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15772106807),(1,1008926177124368415),(2,614090803521236676588558245943),(3,8523404681632524541983),(4,4868347825002398717385044294262839),(5,2676407966338961456236059607519408681650708535),(6,183),(7,9187559541826045730930),(8,39881505382419649997575786693910806583),(10,4340948197118286801053499898740767),(11,41376886865294350178043729658142703647),(13,326709956828486487448419242231429492826118),(14,14362787926),(15,2332742049884662710271616607313926),(16,61481845719325617891637261857251524658),(17,136354945515551),(18,420),(20,2776769486509155362896395655424447358585020447),(21,68008940258257179819589687),(22,23690354705),(23,2373326683992125266893367876657186),(24,8265069188810302971962),(25,67797402372311843970821542283622080588),(26,51509917566327511716459643920892116998),(27,986406528108871734),(29,16644522015),(34,10552019549200142417931),(37,129207314800782),(38,9187446936440386568306),(39,1013409982387240976),(40,15503909071),(41,75264524660124366476632271),(43,16174932113),(44,70726329902555008782991400),(45,34714790017238424358510784356600276217860557553691),(49,284758551490926703669661655066),(50,187),(51,8265069188807417143327),(53,318540519233640451970641996846706515501083),(54,11806997194790343524376),(56,69521278376587316397596698),(61,1040451924674601105),(62,62566117459605061162491926),(65,8670987648570228383951),(67,32439284260893),(68,36390050556047181633719697690964803615),(72,297135836005476897066070900791),(73,15089945614031377539106),(74,62567150477273188897382422),(75,16712081639),(77,4427732050177401061410),(79,75259875531109358165778487),(81,106394327545129730971541562),(83,72539792432461296613908511),(84,193520556695629),(86,8855446081557709144222),(88,262473513650940996078272765981),(89,48),(91,9003002017000365203609),(92,4243188036148790550542),(97,8855491060922825105507),(100,1053905541837316151),(101,1012669107979549809693425942559),(103,15704399907),(106,8855450541172038983792),(109,8338914711901907599446),(111,132506923425997),(114,1400975),(117,1441283832758272030),(118,3113061),(119,4561019642237964655326467752102384205079838754),(120,37222805977165799085346668970703962143),(123,616566986015756821276210618483),(124,17780452830677768677483253257461776407),(127,428),(134,16175161517),(136,7584096347),(138,132506923581613),(142,8670987578742917447723),(143,616566986015756821276210618554),(147,136351925387319),(148,8356966831184890984975997585793082),(150,916150893189923075179802419250),(151,203417369485362),(152,1080993118353580239),(156,1843359),(157,616566986015702775331231572082),(158,1080987070502256670),(160,1612415116274950179),(163,72543592795063481814351903),(171,175929444196393),(174,9150666053125850710071),(193,416),(197,159),(199,1441288777540395088),(202,1441288236308021360),(203,2028377149487147582856308617043978),(205,127007486197895),(208,56),(216,1630361895557357613),(217,1080992568462647392),(227,8043618185727237677083),(230,72543814246048415756197916),(231,16712081577),(239,30225285546889652440727562),(248,126456051998822),(249,297140067983800887304455069730),(252,279804674938837614119545462806),(261,413),(271,2028387053007461865898507810070534),(278,277328793864097631546246447120),(286,2434168959229534236064487764787234),(296,4868357730336064831845895062315120),(303,63225878470682),(306,15052993577442018517068),(320,8855364983771751915550),(325,93695994163116321102151711),(331,6368924221388166768519781139169286),(347,123707273224246),(349,74961665795221624543969338),(351,32438411845661),(353,3449203),(354,1441288232415395953),(357,172627285393419),(358,34760011924705550136590362),(363,517976086736068650),(364,136905372541043),(365,1288072926217846801),(366,118211392749703),(374,106394327572149129712468022),(380,14698537099),(381,8670960626971927199878),(401,16643981342),(409,1843352),(410,1288077325875011598),(428,265743717787492378),(434,12175256455500821782538),(439,2080555022),(451,119856432029786),(453,297137347494792792734781767714),(462,32040223802813787805122570),(470,13892722831),(472,432),(486,2080587798),(496,6715096760428079038481),(509,120410819158130),(531,6510280784),(546,8670902071378999722038),(552,8855491120846745780320),(559,8855491097757001596982),(562,3959832602),(575,1585329197751664719),(592,1612345298024603689),(598,6510280733),(604,62128917250127),(606,963870386419859479),(631,1288077325875011610),(633,15705358563),(634,15436898419),(660,83572548313112),(664,108211921663782136115421222),(682,21475237929),(728,63779392602162),(731,13892698187),(745,7505070978810781986970028349177906),(746,136905641074802),(753,8634112177563386011744),(767,123313975794438577060413468),(775,136901345615986),(783,3547451),(803,911196413097220814963944988702),(804,1080987616298270744),(820,3547447),(847,9187577553474702426318),(848,1080987069696835665),(852,819754099772031030),(853,3514703),(859,963870379506655255),(870,7785554027),(886,8634112156672665083962),(896,884828),(897,3416427),(908,8634112154473641828406),(910,6510215197),(916,925713),(917,450585),(921,136903493329049),(925,8855419042361449373723),(937,1414180314733232159),(970,111829881547431942942285874),(979,14362820694),(983,1035951616198672408),(1007,819735405792378934),(1028,12214255646),(1035,1017933926604423282),(1036,12212194965348715659298),(1044,21475827767),(1085,7505070978810781734718419558088734),(1115,896341132625904374340834295882),(1117,7584096348),(1137,981902930159935603),(1142,8486484160886587252763),(1147,120410952876146),(1156,594245071879327059109264850984),(1163,517973337956999210),(1166,3547423),(1172,100065222729782),(1173,6510305360),(1266,1116979576859156510),(1267,25503375468),(1305,3449191),(1320,1121530463741853896),(1355,1630365194696540234),(1415,13208990287230585815110),(1424,129207784562827),(1464,16711614581),(1549,1080992567254687822),(1552,1053962166686457949),(1559,616566985978863333128791556303),(1560,1080949679992873053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f4c0598555003d 0x19ec064801b0ffa 0x4c005401b8416 0x2400e80110036) (w 0x17fa004c00104f2 0x32c2d9835b082a 0x21a42f188b70e02 0x21c3f881b31136)) (q (w 0x60c38182790052 0xb0c121812f08d6 0x242005c001004a 0x22ec25c80a90a42) (w 0x1f2c3e987c50c8e 0x1b64217800b0f9e 0x142f0820b0e1a 0x941618243025e))) (q (q (w 0x21a2005c0010062 0x3443f8889b03f2 0xb0c121812f00ce 0xa0404f4011804a) (w 0x7400887cb0fa6 0x90c09780c90016 0xb0c13c80090062 0x160028001004a)) (q (w 0x28c54b83ad0b6d 0x1bb4424884b1086 0x60c381820b0db2 0x97a004c0050002) (w 0x1c2005c00100d6 0x221a005c00b11da 0x2c00a40118ea6 0x51c06781570022)))) (q (q (q (w 0x82c33d82790192 0x1400083b10c3e 0x1409e80090486 0x160c58005015a) (w 0xe2a004c1f1115d 0x8940ef400b844a 0x1240d080b30546 0x212c0ab82d7152e)) (q (w 0x211442386ed1092 0x60c381820b0cf6 0x30c45540118002 0xa9c04387ae802b) (w 0x17d200dc1a10f9e 0x5b40d082c50542 0x9e105867b04f2 0xcca014c03b13c9))) (q (q (w 0x13a42d785c5004e 0x9e12180250586 0x704009821f04bd 0x35417981b10b9a) (w 0x9c3fe87d30166 0x19ec00d84e90b5e 0x140c187030416 0x941618243025e)) (q (w 0x4400080c905f2 0x4b435b40138316 0x21b400482a103f2 0x5427481a10f9e) (w 0x90c097827902fa 0x7a004c0250586 0x3ac19a828b0032 0xccc0b6869f003a))))) (q (q (q (q (w 0x19ec13c80cf02ae 0xec4334891d0416 0x16bc2e285b307be 0x9416180c90012) (w 0x29c43840158486 0x16bc01480150fa6 0x9416180c90012 0x4412180050002)) (q (w 0x1ca43b640138026 0x413c815c802b 0x58c3958528803f 0x9e009800502ca) (w 0x4c013872b0c91 0x238c5284013800a 0x16bc3ca85c5003a 0x21c0b587a8804f))) (q (q (w 0x9c3e4888f070e 0x6c27485af0052 0x90c06480250586 0x413c80050026) (w 0x7e200dc18b0022 0x174c43d80d10282 0x4bc5198279003a 0x9e01282c30486)) (q (w 0x82c33d88290645 0x174c18c8b0e8063 0xf7c2e2869f003a 0x9e427485b30b5e) (w 0x90c01282c31466 0x171434f80288073 0x9c2d985af07be 0x90c01282c30012)))) (q (q (q (w 0x4009801b0192 0x59400a40098022 0x14004801f0072 0x4009801b0192) (w 0x4e401040098022 0x90c0048251032a 0x19ec13c80130022 0x401282c30416)) (q (w 0x6401a4005800a 0xcd427780098216 0xc2008c28b01a2 0x279c2fa40138046) (w 0x1cdc0d082a1002b 0xec424856d0416 0x663e080011096 0x7e411282cb032d))) (q (q (w 0x1fc444d8869047a 0xec430f8005000e 0x941618243025e 0x191c005847e8037) (w 0x1ee43e987c50166 0x14280801b0f96 0x4105870d0db2 0x2e15282a30552)) (q (w 0x443e9856d0029 0x9e40058051003a 0x19a448e820b0e6e 0xa8400080c90762) (w 0x6400985010342 0x241e6400b800a 0x19a4121828906de 0x1b343e940098762)))))) (q (q (q (q (q (w 0xf7c22380bb0012 0x90c2fa85c50b62 0x1b2004c1a10542 0x2c004801d0022) (w 0x6840648013054e 0x1428082790032 0x19a448e820b0cf6 0x160c580010762)) (q (w 0x213c15d81290f81 0x2610588430076 0xec427802b0f81 0x462f0809a8017) (w 0x2c42287e10012 0x2613c80011092 0x2442287e10021 0x1400088491096))) (q (q (w 0x2e0c587d28013 0x175425983fb016d 0xc5c284401180f6 0x1642c588a9033e) (w 0x26c24f839d052e 0x33c45d822503e6 0x9451983b10c3e 0xa8c39b80ed0166)) (q (w 0x82c33d82f3054a 0x1cec04480da8027 0x42c00987fd1162 0x9e417980ed06b2) (w 0x7c2f08009000a 0x82c39b867b09e6 0x9ec29840198002 0xb2c2c586eb1152)))) (q (q (q (w 0x4c0f980930136 0x28cc1d8861f019e 0x1cdc07680b3004a 0x82c33d82f30546) (w 0xf4420d89088027 0x1c743018223068e 0x1ecc6188771095a 0x2cc39b815b02c2)) (q (w 0x19ec17982a50546 0x1f4c39587930416 0x2400f85e10026 0x4e00c8001000a) (w 0x994229844f01dd 0x440198c1a8033 0x1ec43c8876f084e 0x1254251858d1842))) (q (q (w 0x24c04d84a7093e 0x33c45d872903e6 0x3fc35580b30bc2 0x46105873701da) (w 0x141ac80890e75 0x3b40d0801f0bc2 0x1ff4004820b0e6e 0x7400580011162)) (q (w 0xa8c008827900a2 0x1400f80130342 0x223a005c0010e56 0x36435088f71256) (w 0x734213401b82c2 0x6c00e8019095a 0x21c400380a90fa6 0x1ff445887930016))))) (q (q (q (q (w 0xa8c15280ed0022 0x1cac0d086d90e6e 0x400282790416 0x1144009801f0bc2) (w 0x7c2f08001000a 0x1eb43cd809a8017 0x21c0b487b10f66 0x17840058009000a)) (q (w 0x26a004c001003e 0x1f4c3e887b90f9a 0x1e4c3bd809a8023 0x4e39580ed0f22) (w 0x4410587370012 0x4002801f0bc2 0x82c39b80128013 0x1784000800b02c6))) (q (q (w 0x60048005003e 0xec448e80610089 0x265b885ae800b 0x1cdc2cf856b0029) (w 0x88400082a10416 0x82c33d82f30166 0x1efa000c18b024e 0xec005c001001a)) (q (w 0x20aa009c18b0023 0x441a882d0222 0x3427a8131002b 0x16c25080628033) (w 0x1f743df80150342 0x1c644198835105e 0x208c418820b0e6e 0x941618a330002)))) (q (q (q (w 0x62c00c81830e06 0x12c00a4019801a 0x6400985e108be 0xeb449440158002) (w 0x340008835002a 0x1d7401682ec802b 0xbec247804b075a 0x6641a83770336)) (q (w 0x22ec0c7802f0d99 0x20cc105867b0166 0x20d441787dd0032 0x3c44154019905a) (w 0x43df80510032 0x5428080130742 0x117a00cc18b001a 0x5400c800f0bc2))) (q (q (w 0x3e00680010026 0x7dc11482630161 0xafc05984650342 0x208c2a4801381f6) (w 0xadc3cf8835105e 0x44048001001e 0x2cc1148062802b 0x441787dd1046)) (q (w 0xec07d85e108be 0xadc3cf88350f7e 0x544198823001e 0x3e006818b0002) (w 0xb7422383f90fbd 0x20c41580950176 0x125408e82cc802b 0x3dc41581c707ce))))))) (q (q (q (q (w 0x2c8441180150f4e 0x416c830b09ea 0x56007803b01be 0x39405c84450ad1) (w 0x1efc27a801500be 0x56000882d1046 0x20ac09d84bd00f9 0x20b400a804d023e)) (q (w 0x1efc01d80df1046 0x130200ac001001e 0x45402986a90e66 0x37c0b784e5039e) (w 0x3c3df803b00ae 0x660008015056e 0x13d4307810d0d51 0xadc0e7816f0032))) (q (q (w 0x1efc01d8057002a 0x560c58001001e 0x5600a8097001d 0x5400cc03b1011) (w 0x8fc40c40158002 0x155c164857106ca 0x2200dc1b1122e 0x704087801b058e)) (q (w 0x1c0c17a83e10542 0x19ec0d0861f0586 0xec40128183000a 0x1f7441187190416) (w 0x44188833105e 0xdc61740058076 0xf8407a81c7102e 0xec02b875d000a)))) (q (q (q (w 0x20cc411800f0742 0x202400a800109e6 0x25c00c40058002 0x340028001001e) (w 0x1efc033882c800b 0x2600680050002 0xec0018007002d 0x1400087bf105a)) (q (w 0x1e0c58009001a 0x26059822b009d 0x11940d0822901f1 0x4c07d80b3079a) (w 0x20d415b87bf0f3e 0x441187dd105e 0x20d2007c00d000e 0x3c00380010012))) (q (q (w 0x19c00b4007801a 0x40068003105a 0xb6c1164003800a 0x24740fb81c104c6) (w 0xafc0d080b308ca 0x209c3cf80fb0762 0x441187dd105e 0x160038587000a)) (q (w 0x12001c0030021 0x340018001056e 0x25c00340018016 0x1940c580010022) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h30 h32 h55 h59 h61 h62 h80 h95 h97 h104 h108 h114 h125 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4011,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1103 82),Z2102,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z344,Z4120,Z344,Z344⟩,Z1355,Z2311,Z3617⟩,⟨Z625,(R u34 Z1719 34),Z2594,Z3801⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1901 u97 97),Z2795,Z3924⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4032 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R u34 Z2137 34),Z3341⟩,⟨⟨(R u65 Z441 65),Z4143,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1394,Z2342,Z3665⟩,⟨Z653,Z1769,Z2653,Z3848⟩,⟨(R Z938 u23 23),Z1958,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3945⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4055,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1247,Z2211,Z3491⟩,⟨Z518,(R Z1443 u96 96),(R Z2380 u126 126),Z3722⟩,⟨(R Z746 u16 16),(R u34 Z1800 34),Z2693,Z3878⟩,⟨(R u18 Z981 18),Z2013,(R Z2962 u123 123),Z3965⟩⟩,⟨⟨⟨Z302,Z4097,Z302,Z302⟩,Z1288,Z2240,Z3572⟩,⟨Z554,(R (R Z1550 u96 96) u126 126),(R (R Z2459 u16 16) u64 64),Z3762⟩,⟨(R u80 Z808 80),Z1868,(R (R Z2748 u119 119) u125 125),Z3904⟩,⟨(R Z1046 u23 23),Z2065,Z3071,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4017 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),(R Z2111 u97 97),Z3317⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨Z631,(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3816⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),Z2871,Z3930⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1200 32),(R u98 Z2160 98),Z3445⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1401 32),(R u62 Z2349 62),Z3684⟩,⟨Z663,Z1779,Z2664,Z3859⟩,⟨Z953,Z1971,Z2921,Z3951⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1256,(R (R Z2220 u108 108) u123 123),Z3503⟩,⟨Z525,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u63 Z2390 63),Z3735⟩,⟨(R u80 Z751 80),(R u34 Z1811 34),Z2700,Z3882⟩,⟨(R u82 Z997 82),Z2019,Z2969,Z3971⟩⟩,⟨⟨⟨Z315,Z4105,Z315,Z315⟩,(R u18 Z1303 18),Z2247,Z3579⟩,⟨Z559,(R u127 (R u95 Z1597 95) 127),Z2499,Z3773⟩,⟨(R u80 Z816 80),Z1877,(R (R Z2752 u119 119) u125 125),Z3909⟩,⟨Z1059,Z2077,(R (R Z3092 u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4023 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u95 Z1157 95),Z2117,Z3323⟩,⟨⟨(R u1 Z408 1),Z4130,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u95 Z1372 95),Z2330,Z3639⟩,⟨Z637,Z1752,Z2630,Z3829⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),(R (R Z2880 u55 55) u64 64),Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,Z2172,Z3460⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,(R u32 Z1412 32),Z2359,Z3692⟩,⟨(R (R Z694 u16 16) u30 30),Z1789,Z2673,Z3864⟩,⟨Z964,(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4079,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1268,Z2226,Z3521⟩,⟨Z531,(R u95 Z1474 95),(R u63 Z2398 63),Z3741⟩,⟨(R u95 (R u80 Z756 80) 95),(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨(R u82 Z1009 82),Z2026,(R u62 Z2978 62),Z3976⟩⟩,⟨⟨⟨Z330,Z4110,Z330,Z330⟩,(R u82 Z1323 82),Z2294,Z3593⟩,⟨(R u80 Z608 80),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z2525,Z3787⟩,⟨(R (R u80 Z826 80) u96 96),Z1886,(R u62 Z2761 62),Z3914⟩,⟨Z1070,Z2088,(R (R (R Z3118 u108 108) u123 123) u128 128),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4028 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u95 Z1166 95),(R u34 Z2128 34),Z3333⟩,⟨⟨(R u1 Z423 1),Z4136,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1379 95),(R u62 Z2335 62),Z3651⟩,⟨Z648,Z1763,(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨Z917,(R u98 Z1937 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3940⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4048,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1229 u96 96),(R Z2191 u59 59),Z3465⟩,⟨⟨(R Z510 u66 66),Z4163,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1430,Z2370,Z3716⟩,⟨Z722,(R Z1794 u97 97),Z2681,Z3874⟩,⟨(R u18 Z971 18),(R (R Z2006 u104 104) u111 111),Z2948,Z3961⟩⟩,⟨⟨⟨Z244,Z4087,Z244,Z244⟩,Z1280,Z2231,Z3553⟩,⟨Z545,(R u95 Z1487 95),Z2435,Z3758⟩,⟨(R u95 Z767 95),Z1854,Z2732,Z3898⟩,⟨Z1023,Z2030,Z3001,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z335,Z4115,Z335,Z335⟩,Z1341,(R Z2301 u61 61),Z3613⟩,⟨Z620,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨(R u18 (R u1 Z836 1) 18),Z1893,Z2776,Z3919⟩,⟨(R u18 Z1083 18),Z2094,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),Z2103,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z345,Z4121,Z345,Z345⟩,(R (R Z1363 u31 31) u59 59),Z2320,Z3618⟩,⟨Z626,(R u34 (R Z1729 u2 2) 34),Z2598,Z3803⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1903 u97 97),(R (R Z2804 u114 114) u126 126),Z3926⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1196 32),(R u98 Z2148 98),Z3384⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1395 32),(R u62 Z2343 62),Z3668⟩,⟨Z654,Z1770,Z2654,Z3849⟩,⟨(R Z940 u23 23),Z1959,(R (R Z2911 u104 104) u128 128),Z3947⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4056,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1248,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3493⟩,⟨Z519,(R Z1445 u96 96),(R Z2381 u126 126),Z3724⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1801 34),(R Z2696 u114 114),Z3879⟩,⟨(R u18 Z983 18),Z2014,(R (R Z2964 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨Z305,Z4099,Z305,Z305⟩,(R u18 Z1290 18),Z2241,Z3574⟩,⟨Z556,(R u127 (R u95 Z1592 95) 127),(R (R Z2460 u16 16) u64 64),Z3763⟩,⟨(R u80 Z810 80),Z1872,(R Z2749 u119 119),Z3906⟩,⟨Z1052,Z2067,Z3085,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4018 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),(R Z2112 u97 97),Z3318⟩,⟨⟨(R u80 Z387 80),Z4127,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u95 Z1368 95),(R Z2327 u125 125),Z3633⟩,⟨Z632,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),Z2872,Z3931⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1202 32),(R u98 Z2163 98),Z3451⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1404,Z2351,Z3686⟩,⟨Z664,Z1780,Z2665,Z3860⟩,⟨Z961,(R Z1979 u55 55),Z2922,Z3952⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4061,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1259,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3505⟩,⟨Z528,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u63 Z2392 63),Z3737⟩,⟨(R u80 Z752 80),(R u34 Z1813 34),Z2706,Z3883⟩,⟨(R u82 Z998 82),Z2020,(R u62 Z2971 62),Z3972⟩⟩,⟨⟨⟨Z318,Z4106,Z318,Z318⟩,(R u82 Z1316 82),Z2276,Z3582⟩,⟨Z564,(R u127 (R u95 Z1598 95) 127),Z2511,Z3774⟩,⟨(R u80 Z818 80),Z1880,Z2753,Z3910⟩,⟨Z1064,Z2080,(R (R Z3093 u59 59) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4024 u23 23),Z88,Z88⟩,Z1158,(R u34 Z2119 34),Z3325⟩,⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u95 Z1373 95),Z2331,Z3641⟩,⟨Z638,Z1753,(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64),Z3936⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,Z1218,Z2174,Z3462⟩,⟨⟨Z460,Z4159,Z460,Z460⟩,(R u32 Z1413 32),Z2362,Z3697⟩,⟨(R (R Z695 u16 16) u30 30),Z1790,Z2678,Z3866⟩,⟨Z966,(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4081,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1271,Z2228,Z3524⟩,⟨Z536,Z1478,(R u63 Z2399 63),Z3745⟩,⟨(R u95 (R u80 Z758 80) 95),(R u98 Z1841 98),(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨(R u82 Z1010 82),Z2027,Z2989,Z3977⟩⟩,⟨⟨⟨Z332,Z4111,Z332,Z332⟩,(R u82 Z1329 82),(R Z2297 u61 61),Z3594⟩,⟨(R Z615 u108 108),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R Z2537 u97 97) u114 114),Z3789⟩,⟨(R (R u80 Z828 80) u96 96),Z1887,(R u62 Z2762 62),Z3915⟩,⟨Z1074,Z2089,(R (R Z3119 u123 123) u128 128),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4029 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u95 Z1169 95),(R u34 Z2131 34),Z3335⟩,⟨⟨(R u1 Z424 1),Z4137,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1381,(R u62 Z2337 62),Z3654⟩,⟨Z650,Z1764,(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨Z925,(R u98 Z1938 98),(R (R Z2907 u119 119) u128 128),Z3941⟩⟩,⟨⟨⟨Z194,Z4051,Z194,Z194⟩,Z1235,(R Z2193 u59 59),Z3467⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,Z1436,(R Z2376 u126 126),Z3718⟩,⟨Z724,(R Z1795 u97 97),Z2682,Z3875⟩,⟨(R u18 Z972 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3962⟩⟩,⟨⟨⟨Z276,Z4091,Z276,Z276⟩,Z1282,Z2233,Z3559⟩,⟨Z547,Z1490,Z2446,Z3759⟩,⟨(R u80 Z804 80),Z1855,Z2736,(R Z3900 u23 23)⟩,⟨Z1032,Z2031,Z3007,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z336,Z4116,Z336,Z336⟩,Z1343,(R Z2302 u61 61),Z3614⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨(R u18 (R u1 Z838 1) 18),Z1894,Z2782,Z3920⟩,⟨(R u18 Z1088 18),Z2096,(R (R Z3123 u108 108) u128 128),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),Z2106,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z346,Z4122,Z346,Z346⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3619⟩,⟨Z628,(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R (R Z2805 u114 114) u126 126),Z3928⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1197 32),(R u98 Z2151 98),Z3385⟩,⟨⟨(R u65 Z446 65),Z4147,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1399 32),Z2344,Z3670⟩,⟨Z657,Z1777,Z2655,Z3854⟩,⟨Z950,Z1962,Z2912,Z3949⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4057,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1251,(R (R Z2218 u108 108) u111 111),Z3495⟩,⟨Z522,Z1447,(R u63 Z2385 63),Z3726⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1802 34),(R Z2697 u114 114),Z3880⟩,⟨(R u18 Z985 18),Z2016,Z2965,Z3969⟩⟩,⟨⟨⟨Z307,Z4103,Z307,Z307⟩,(R u18 Z1297 18),Z2242,Z3575⟩,⟨Z557,(R u127 (R u95 Z1594 95) 127),(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3764⟩,⟨(R u80 Z812 80),Z1874,(R (R Z2750 u119 119) u125 125),Z3907⟩,⟨Z1053,Z2070,Z3087,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4020 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1121 82),(R Z2114 u97 97),Z3319⟩,⟨⟨(R Z402 u104 104),Z4128,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1369,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z633,Z1746,Z2623,Z3826⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),Z2875,Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1205 u23 23),(R Z2166 u108 108),Z3452⟩,⟨⟨(R u65 Z452 65),Z4155,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1406 32),Z2356,Z3688⟩,⟨Z665,Z1781,Z2670,Z3861⟩,⟨Z962,Z1980,(R (R Z2933 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4062,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1260,(R (R Z2222 u111 111) u123 123),Z3510⟩,⟨Z529,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u63 Z2394 63),Z3738⟩,⟨(R u95 (R u80 Z753 80) 95),Z1824,Z2710,Z3884⟩,⟨(R u82 Z1000 82),Z2021,(R u62 Z2972 62),Z3973⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4108,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1319 82),Z2281,Z3589⟩,⟨Z565,(R u127 (R u95 Z1599 95) 127),Z2512,Z3784⟩,⟨(R u80 Z821 80),Z1881,(R u62 Z2755 62),Z3912⟩,⟨Z1065,Z2083,(R (R Z3094 u59 59) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4025 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u95 Z1160 95),(R u34 Z2122 34),Z3327⟩,⟨⟨(R u1 Z420 1),Z4133,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1375,(R u62 Z2332 62),Z3642⟩,⟨Z639,Z1754,(R (R Z2642 u119 119) u123 123),Z3831⟩,⟨(R u82 Z910 82),(R u34 Z1924 34),(R (R Z2883 u55 55) u64 64),Z3937⟩⟩,⟨⟨⟨Z176,Z4046,Z176,Z176⟩,Z1224,Z2179,Z3463⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,Z1418,Z2364,Z3703⟩,⟨(R u80 Z701 80),Z1791,Z2679,Z3868⟩,⟨Z967,Z1997,Z2946,Z3958⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4083,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1274,Z2229,Z3525⟩,⟨Z539,(R u95 Z1484 95),(R u63 Z2401 63),Z3749⟩,⟨(R u95 Z762 95),(R (R Z1850 u104 104) u108 108),(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R u82 Z1011 82),Z2028,Z2994,Z3978⟩⟩,⟨⟨⟨Z333,Z4112,Z333,Z333⟩,(R u82 Z1332 82),(R Z2299 u61 61),Z3595⟩,⟨Z618,(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R Z2538 u97 97) u114 114),Z3791⟩,⟨Z830,Z1888,(R u62 Z2767 62),Z3916⟩,⟨Z1076,Z2091,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4030 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u95 Z1172 95),(R u34 Z2132 34),Z3337⟩,⟨⟨(R u1 Z426 1),Z4138,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u95 Z1384 95),(R u62 Z2339 62),Z3661⟩,⟨Z651,Z1765,Z2647,Z3837⟩,⟨Z926,(R u98 Z1948 98),(R (R Z2908 u104 104) u119 119),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4053,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1236,(R Z2195 u59 59),Z3488⟩,⟨Z513,Z1440,(R Z2378 u126 126),Z3719⟩,⟨Z735,(R Z1796 u97 97),Z2690,Z3876⟩,⟨(R u18 Z973 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2960 u123 123) u125 125),(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4093,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1283,Z2235,Z3560⟩,⟨Z548,(R Z1498 u125 125),(R Z2456 u64 64),Z3760⟩,⟨(R u80 Z805 80),Z1866,Z2745,Z3901⟩,⟨Z1043,Z2034,(R (R Z3016 u114 114) u126 126),Z3983⟩⟩,⟨⟨⟨Z341,Z4118,Z341,Z341⟩,Z1344,Z2307,Z3615⟩,⟨Z622,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,Z2783,(R Z3922 u23 23)⟩,⟨(R u18 Z1089 18),Z2097,(R u62 Z3194 62),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2109,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z347,Z4124,Z347,Z347⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨Z630,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨(R u18 Z890 18),(R u34 Z1906 34),Z2859,Z3929⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1199 32),(R u98 Z2152 98),Z3424⟩,⟨⟨(R u65 Z447 65),Z4149,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1400 32),(R u62 Z2345 62),Z3680⟩,⟨Z659,Z1778,Z2656,Z3858⟩,⟨Z952,Z1965,Z2920,Z3950⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1254,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3496⟩,⟨Z524,Z1464,(R u63 Z2388 63),Z3733⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1810 34),(R Z2699 u114 114),Z3881⟩,⟨Z995,Z2017,(R u62 Z2966 62),Z3970⟩⟩,⟨⟨⟨Z309,Z4104,Z309,Z309⟩,(R u18 Z1302 18),Z2243,Z3578⟩,⟨Z558,(R u127 (R u95 Z1595 95) 127),Z2488,Z3765⟩,⟨(R u80 Z814 80),Z1875,(R Z2751 u125 125),Z3908⟩,⟨Z1058,Z2076,Z3091,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4022 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1156,(R Z2115 u97 97),Z3321⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,Z1370,Z2329,Z3637⟩,⟨Z634,Z1751,Z2624,Z3827⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),Z2878,Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1212,Z2170,Z3456⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,(R u32 Z1407 32),Z2357,Z3691⟩,⟨Z671,Z1782,Z2671,Z3863⟩,⟨Z963,(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4063,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1265,Z2224,Z3517⟩,⟨Z530,(R (R Z1473 u31 31) u61 61),(R u63 Z2396 63),Z3739⟩,⟨(R u80 Z755 80),(R u98 Z1828 98),Z2719,Z3885⟩,⟨(R u82 Z1007 82),Z2025,(R u62 Z2977 62),Z3975⟩⟩,⟨⟨⟨Z329,Z4109,Z329,Z329⟩,(R u82 Z1322 82),Z2285,Z3591⟩,⟨(R u80 Z597 80),(R (R u95 Z1600 95) u96 96),Z2513,Z3786⟩,⟨(R (R u80 Z824 80) u96 96),Z1882,Z2757,Z3913⟩,⟨Z1069,Z2086,(R (R Z3096 u59 59) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4026 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u95 Z1163 95),(R u34 Z2125 34),Z3328⟩,⟨⟨(R u1 Z421 1),Z4135,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1378 95),Z2333,Z3644⟩,⟨Z643,Z1756,(R Z2643 u119 119),Z3832⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1936 98),(R (R Z2884 u55 55) u64 64),Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4047,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1227,Z2185,Z3464⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,Z1424,Z2368,Z3706⟩,⟨(R u80 Z713 80),Z1792,Z2680,Z3873⟩,⟨Z970,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2947,Z3959⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4085,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1277,Z2230,Z3546⟩,⟨Z542,(R u95 Z1485 95),(R u63 Z2402 63),Z3756⟩,⟨(R u95 Z764 95),Z1852,(R (R Z2726 u55 55) u61 61),Z3897⟩,⟨(R u82 Z1012 82),Z2029,Z2995,Z3979⟩⟩,⟨⟨⟨Z334,Z4114,Z334,Z334⟩,Z1337,(R Z2300 u61 61),Z3596⟩,⟨Z619,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2539 u97 97) u114 114),Z3792⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,(R u62 Z2768 62),Z3918⟩,⟨(R u18 Z1077 18),Z2093,(R (R Z3121 u108 108) u123 123),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4031 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1178 u119 119),(R u34 Z2134 34),Z3339⟩,⟨⟨(R u65 Z440 65),Z4139,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1391 u123 123),(R u62 Z2341 62),Z3663⟩,⟨Z652,Z1766,Z2652,Z3841⟩,⟨Z937,(R u98 Z1950 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1242,(R Z2196 u59 59),Z3489⟩,⟨Z517,(R Z1441 u96 96),(R Z2379 u126 126),Z3721⟩,⟨Z737,Z1799,Z2691,Z3877⟩,⟨(R u18 Z974 18),(R (R Z2010 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨Z300,Z4095,Z300,Z300⟩,Z1287,Z2236,Z3561⟩,⟨Z551,(R (R Z1549 u96 96) u126 126),(R (R Z2458 u16 16) u64 64),Z3761⟩,⟨(R u80 Z807 80),Z1867,(R (R Z2747 u119 119) u125 125),Z3902⟩,⟨(R Z1044 u23 23),Z2064,(R (R Z3017 u114 114) u126 126),Z3984⟩⟩,⟨⟨⟨Z342,Z4119,Z342,Z342⟩,Z1349,Z2309,Z3616⟩,⟨Z624,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1900 u97 97),Z2789,Z3923⟩,⟨(R u18 Z1095 18),Z2100,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
