import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362722390) (lf 90119) (lf 90119)) (lf 96218744414351) (lf 1728595) (lf 139104664395965)) (node (node (lf 14295441557) (lf 15435874405) (lf 14295441557) (lf 14295441557)) (lf 101167352135830) (lf 120410684874907) (lf 3359035)) (node (lf 51129505521691) (lf 4094107697) (lf 2007269) (lf 3342691)) (node (lf 1876141) (lf 120410416455883) (lf 9298226494919463764140) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 126456051843126) (lf 2885804043) (lf 2885804043)) (lf 97318524493969) (lf 16309215443) (lf 3547567)) (node (node (lf 10256777044238889312262) (lf 133057014022256) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 101717107974297) (lf 6241820701) (lf 3260741)) (node (lf 17044242358287) (lf 1876169) (lf 7584161895) (lf 3375473)) (node (lf 3288670247) (lf 15906480331) (lf 64329148555315) (lf 133051108442136))) (node (node (node (lf 113810124972175) (lf 13825065027) (lf 113810124972175) (lf 113810124972175)) (lf 133603213615283) (lf 16443482325) (lf 3408159)) (node (lf 119307817394325) (lf 103916399583387) (lf 1135028616360984732) (lf 3539279)) (node (lf 2214846489) (lf 127008023109831) (lf 1630362445917470762) (lf 3449251)) (node (lf 15637749897) (lf 12322848423038629232654) (lf 8389566579) (lf 138548935098396))) (node (node (node (lf 7674638247921714299016) (lf 138552290541646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685058227) (lf 118761685827734) (lf 3162411)) (node (lf 50031738740763) (lf 68723570860061) (lf 1859683) (lf 3473755)) (node (lf 88521357631633) (lf 14564335817) (lf 68726792478797) (lf 3473791)) (node (lf 4094009387) (lf 7583965261) (lf 206715971502136) (lf 1425443)))) (node (node (node (node (lf 1543626759) (lf 15436464230) (lf 1543626759) (lf 1543626759)) (lf 96768768688270) (lf 63228026216531) (lf 2064624)) (node (node (lf 117108525703317) (lf 16108003440) (lf 117108525703317) (lf 117108525703317)) (lf 3825655861) (lf 120960977551514) (lf 3522875)) (node (lf 121508719730843) (lf 175925887434784) (lf 1612345848116297798) (lf 3506535)) (node (lf 56628540153895) (lf 119860593524939) (lf 62129722695729) (lf 86871619387416))) (node (node (node (lf 5033517067) (lf 138550679928886) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 7852433491) (lf 3326223)) (node (lf 100615985504407) (lf 101717040758936) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 10551960965571011592206) (lf 1630279) (lf 7584161865) (lf 3539313)) (node (lf 3288670217) (lf 14027432077) (lf 1666395641519816754) (lf 100066027552796))) (node (node (node (lf 113260302041231) (lf 15704342595) (lf 113260302041231) (lf 113260302041231)) (lf 16308953267) (lf 47834326425623) (lf 3522847)) (node (lf 6789122479188201341064) (lf 103366643826842) (lf 778271) (lf 3277139)) (node (lf 270367) (lf 126458200178887) (lf 130307900334283) (lf 3187075)) (node (lf 58827831861259) (lf 113813078204559) (lf 8389566517) (lf 102265185058846))) (node (node (node (lf 1269909) (lf 126458199326806) (lf 1269909) (lf 1269909)) (lf 12685058197) (lf 119311374647496) (lf 3211569)) (node (lf 102815008792731) (lf 8389107757) (lf 106994141370980030466244642) (lf 3293533)) (node (lf 88521290481808) (lf 14564270217) (lf 110016382146554406048989228) (lf 85771570872336)) (node (lf 7315365933) (lf 7583965201) (lf 68727329235005) (lf 13825064995)))) (node (node (node (node (lf 4764917767) (lf 16912859260) (lf 4764917767) (lf 4764917767)) (lf 3288702993) (lf 120410953392339) (lf 3227907)) (node (node (lf 30238650343447) (lf 16913309820) (lf 30238650343447) (lf 30238650343447)) (lf 466999) (lf 6241869909) (lf 3408193)) (node (lf 6936696433977169445004) (lf 614467) (lf 128108608413863) (lf 3359083)) (node (lf 100617059377319) (lf 1679437) (lf 1657386792527921200) (lf 10201096216))) (node (node (node (lf 112161730035853) (lf 119859250413626) (lf 112161730035853) (lf 112161730035853)) (lf 63225878470707) (lf 7852433429) (lf 3211543)) (node (lf 14429708439) (lf 33539064487963) (lf 121510733389981) (lf 3244363)) (node (lf 720663361889681550) (lf 56630687948871) (lf 132506789404841) (lf 3506547)) (node (lf 12416524455) (lf 1695823) (lf 134706483716275) (lf 117658213859356))) (node (node (node (lf 44533509398543) (lf 117661569302606) (lf 44533509398543) (lf 44533509398543)) (lf 3825639475) (lf 12617996332616565440534) (lf 3260709)) (node (lf 7969822190145161560200) (lf 4094124085) (lf 6376054863) (lf 3408215)) (node (lf 2214830097) (lf 7047094345) (lf 129758144512202) (lf 3416479)) (node (lf 129204361732267) (lf 113813011087502) (lf 134706483601589) (lf 119857371365406))) (node (node (node (lf 1466519) (lf 138552827412566) (lf 1466519) (lf 1466519)) (lf 31339772698647) (lf 1794139) (lf 3309875)) (node (lf 120409073885339) (lf 139100906021045) (lf 133056612303075) (lf 3408225)) (node (lf 417827) (lf 50033081294923) (lf 132507057873101) (lf 102264245534736)) (node (lf 15906218155) (lf 132505178595529) (lf 1711436585662906428) (lf 15704342563)))) (node (node (node (node (lf 109961364504713) (lf 117659958689846) (lf 109961364504713) (lf 109961364504713)) (lf 7583703057) (lf 14698586323) (lf 3350935)) (node (node (lf 47830836371463) (lf 138553901154406) (lf 47830836371463) (lf 47830836371463)) (lf 466997) (lf 68725718605909) (lf 3547567)) (node (lf 8117414155484147122316) (lf 630857) (lf 1044962122311188646) (lf 3244397)) (node (lf 100067236446375) (lf 6241787981) (lf 16175177905) (lf 15369175064))) (node (node (node (lf 43432789794827) (lf 128655343566906) (lf 43432789794827) (lf 43432789794827)) (lf 102816619602099) (lf 14295916693) (lf 3522841)) (node (lf 31338296188951) (lf 1414163272303001626) (lf 1135028616763703500) (lf 3408207)) (node (lf 87421510402190) (lf 98531217785703672605851654) (lf 1925227) (lf 3252619)) (node (lf 11879653513) (lf 43435743043599) (lf 134156727894194) (lf 126454307012636))) (node (node (node (lf 114909770817679) (lf 126457662455886) (lf 114909770817679) (lf 114909770817679)) (lf 7852204085) (lf 118761685926086) (lf 3211559)) (node (lf 50029859676187) (lf 33539064504349) (lf 193520355475536) (lf 3539287)) (node (lf 2214797329) (lf 14027399367) (lf 1941613) (lf 3359103)) (node (lf 128654538801323) (lf 62127843434569) (lf 25233883240) (lf 128653464518686))) (node (node (node (lf 1728691) (lf 128657491050586) (lf 1728691) (lf 1728691)) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3424567)) (node (lf 14698373275) (lf 139100905971869) (lf 958565) (lf 3514795)) (node (lf 1417385) (lf 58829979607051) (lf 130307900154029) (lf 119856431841296)) (node (lf 15906349229) (lf 132505178546321) (lf 16980549821) (lf 12215238710))))) (node (node (node (node (node (lf 1161964990027087878) (lf 14631157850) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 792729753094504590) (lf 50033618231379) (lf 1139544861982818492)) (node (node (lf 12147990677) (lf 15436914790) (lf 12147990677) (lf 12147990677)) (lf 101167352037526) (lf 120960977617098) (lf 3391803)) (node (lf 51131384569883) (lf 4094107681) (lf 1892455) (lf 3359079)) (node (lf 1876149) (lf 129206509478091) (lf 9298240007367613317292) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 128655075131446) (lf 5033287691) (lf 5033287691)) (lf 132503030849705) (lf 16309248211) (lf 3383707)) (node (node (lf 10671562903) (lf 138554572243056) (lf 10671562903) (lf 10671562903)) (lf 101717107875993) (lf 8389369933) (lf 3293509)) (node (lf 10551960966121102983190) (lf 1745101) (lf 62129454243913) (lf 3457393)) (node (lf 3825541159) (lf 13758980237) (lf 64329148424243) (lf 138548666662936))) (node (node (node (lf 113811198713999) (lf 14362001475) (lf 113811198713999) (lf 113811198713999)) (lf 16308936883) (lf 16443416725) (lf 3440927)) (node (lf 119307280490633) (lf 102816351084699) (lf 778331) (lf 3244369)) (node (lf 2214846489) (lf 117661570236615) (lf 1630362445917274154) (lf 3473785)) (node (lf 8560118009301034123400) (lf 114912858300615) (lf 7852679253) (lf 10603487262))) (node (node (node (lf 7674638256168252850316) (lf 119861129461846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16443154611) (lf 118211594469526) (lf 3244331)) (node (lf 50031738707979) (lf 4094074909) (lf 63229100089443) (lf 3490139)) (node (lf 88521357598865) (lf 15638077641) (lf 68726792478765) (lf 3506559)) (node (lf 7315234859) (lf 5436448785) (lf 2072701) (lf 12214255651)))) (node (node (node (node (lf 2617368583) (lf 15704899690) (lf 2617368583) (lf 2617368583)) (lf 96768768655502) (lf 12470404365078758056002) (lf 3162371)) (node (node (lf 954862087519273109) (lf 16241279077) (lf 954862087519273109) (lf 954862087519273109)) (lf 3825655861) (lf 990912328639266970) (lf 3277117)) (node (lf 103914654638229) (lf 175925887369248) (lf 1612345848116297766) (lf 3211625)) (node (lf 56628540137479) (lf 128656686547147) (lf 62129722499121) (lf 11678187544))) (node (node (node (lf 95118293082253) (lf 12482797626) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 5704933397) (lf 3178773)) (node (lf 118208171548823) (lf 101716906541208) (lf 139103053766869) (lf 3260743)) (node (lf 88521357615247) (lf 47834058006599) (lf 7584161833) (lf 3359091)) (node (lf 7046832169) (lf 15906611405) (lf 1666395641519685682) (lf 102265050841116))) (node (node (node (lf 113261375783055) (lf 16107044931) (lf 113261375783055) (lf 113261375783055)) (lf 16308986035) (lf 1540282755446358086) (lf 3178789)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 6376087639) (lf 3293523)) (node (lf 18143888220177) (lf 1646665) (lf 130307900334251) (lf 3219847)) (node (lf 10994520700901422022666) (lf 114363102478534) (lf 112434676543674628493180980) (lf 10603749406))) (node (node (node (lf 1466517) (lf 128657222615126) (lf 1466517) (lf 1466517)) (lf 16443220149) (lf 119311374647448) (lf 3244337)) (node (lf 120407194837147) (lf 8389107741) (lf 133606435250403) (lf 3342685)) (node (lf 88521156264080) (lf 15638012041) (lf 110016824868412175078228012) (lf 86871082516496)) (node (lf 11879686315) (lf 101553901283135817486237712) (lf 68726792364093) (lf 14362001443)))) (node (node (node (node (lf 4765048839) (lf 102266795671606) (lf 4765048839) (lf 4765048839)) (lf 7583703085) (lf 133605092925651) (lf 3285391)) (node (node (lf 47830836387863) (lf 128658296356966) (lf 47830836387863) (lf 47830836387863)) (lf 3825655849) (lf 6241869901) (lf 3440961)) (node (lf 8117288054694580748428) (lf 680003) (lf 127008828350631) (lf 3391851)) (node (lf 127005338443943) (lf 5436448843) (lf 1657386792527724592) (lf 113259898847256))) (node (node (node (lf 1171471) (lf 12483076154) (lf 1171471) (lf 1171471)) (lf 11289668611578937106466) (lf 14564368595) (lf 3277079)) (node (lf 14429905047) (lf 33539064422427) (lf 139103053766813) (lf 3293515)) (node (lf 87971601793174) (lf 47834057990151) (lf 132506789159081) (lf 3539315)) (node (lf 11342766217) (lf 44535523139655) (lf 134706483585203) (lf 119857237147676))) (node (node (node (lf 114908697059469) (lf 119860592590926) (lf 114908697059469) (lf 114908697059469)) (lf 4094074931) (lf 119311441748167) (lf 3309861)) (node (lf 1269787) (lf 4094124077) (lf 6376054815) (lf 3424599)) (node (lf 2214830097) (lf 5436416009) (lf 129758144512170) (lf 3441021)) (node (lf 129205167038635) (lf 1712209) (lf 1103514964915290292) (lf 10604027934))) (node (node (node (lf 1728663) (lf 14630559834) (lf 1728663) (lf 1728663)) (lf 1396146674501828646) (lf 51133398278219) (lf 3326259)) (node (lf 12550660251) (lf 103916399599773) (lf 827491) (lf 3440993)) (node (lf 811043) (lf 58829979639883) (lf 132507057873069) (lf 9664225296)) (node (lf 12685025453) (lf 114912858284177) (lf 1711436585126035516) (lf 16107044899)))) (node (node (node (node (lf 109962438246537) (lf 119858981978166) (lf 109962438246537) (lf 109962438246537)) (lf 11216124826914660876304) (lf 16309199059) (lf 3449251)) (node (node (lf 47832447049751) (lf 131957099724906) (lf 47832447049751) (lf 47832447049751)) (lf 3825541145) (lf 68725718605901) (lf 3178821)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 127558852591782) (lf 3309933)) (node (lf 126455515512999) (lf 7315628109) (lf 16175145137) (lf 126454038577176))) (node (node (node (lf 43432789794823) (lf 131953878499386) (lf 43432789794823) (lf 43432789794823)) (lf 12282405043) (lf 14832836821) (lf 3244315)) (node (lf 10330428900450345598996) (lf 1414163272302936090) (lf 995415378645057692) (lf 3440975)) (node (lf 1318945) (lf 118211393167559) (lf 59930565173323) (lf 3375481)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 134156727763122) (lf 128653330300956))) (node (node (node (lf 114909770817673) (lf 128656685744206) (lf 114909770817673) (lf 114909770817673)) (lf 4094074901) (lf 972895731106496662) (lf 3260711)) (node (lf 50031738724379) (lf 68723570860085) (lf 193520355475488) (lf 3359067)) (node (lf 270361) (lf 14564270279) (lf 68727060930667) (lf 3383707)) (node (lf 128655344107691) (lf 7583965263) (lf 206715971502136) (lf 131951999451166))) (node (node (node (lf 945853788618670228) (lf 131956025983066) (lf 945853788618670228) (lf 945853788618670228)) (lf 101717107957927) (lf 12765570287405265141786) (lf 3473719)) (node (lf 981886983952629915) (lf 139100905906333) (lf 1876195) (lf 3539297)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 132507057627309) (lf 15369109520)) (node (lf 15906218125) (lf 1080978823360118984) (lf 16980484317) (lf 12483674170))))) (node (node (node (node (node (lf 1006706695) (lf 1425509) (lf 1006706695) (lf 1006706695)) (lf 96768768688294) (lf 63227757764691) (lf 3129438)) (node (node (lf 14295474325) (lf 15705350250) (lf 14295474325) (lf 14295474325)) (lf 100617260679318) (lf 990912328639266970) (lf 3473723)) (node (lf 85837127663781805736280084) (lf 3825606689) (lf 57731273482311) (lf 3424615)) (node (lf 125356406571176) (lf 129207314784459) (lf 1974385) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 131953610063926) (lf 2885902347) (lf 2885902347)) (lf 132503030849681) (lf 1744981) (lf 3162383)) (node (node (lf 12282175639) (lf 138554706460786) (lf 12282175639) (lf 12282175639)) (lf 101717040857256) (lf 6241755165) (lf 3342661)) (node (lf 10551960966121102983182) (lf 1876181) (lf 7047274569) (lf 3482023)) (node (lf 2751782921) (lf 14832771277) (lf 63228563054643) (lf 86871887822876))) (node (node (node (lf 113811198828687) (lf 14630469699) (lf 113811198828687) (lf 113811198828687)) (lf 12550856883) (lf 9003002018649834406036) (lf 3473695)) (node (lf 119309428072601) (lf 846779546229620890) (lf 778327) (lf 3260753)) (node (lf 2214846481) (lf 126457663258823) (lf 13355929156955920744490) (lf 3506553)) (node (lf 1400875) (lf 114912858300559) (lf 7852679221) (lf 11678236702))) (node (node (node (lf 7674638256168252850312) (lf 14362124374) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685090997) (lf 119311441764505) (lf 3309867)) (node (lf 10404369013426366930954) (lf 8389107765) (lf 106993846205060452603936802) (lf 3539291)) (node (lf 88521223381137) (lf 14027399305) (lf 68727060930637) (lf 3539327)) (node (lf 4094042157) (lf 7583965257) (lf 68727329366109) (lf 12482723875)))) (node (node (node (node (lf 4764852231) (lf 16107552880) (lf 4764852231) (lf 4764852231)) (lf 96218677297294) (lf 12470512451469814947906) (lf 3187075)) (node (node (lf 1237015) (lf 16242221170) (lf 1237015) (lf 1237015)) (lf 3825655849) (lf 120410617757850) (lf 3350935)) (node (lf 121508719763613) (lf 175925618933792) (lf 1612345848116068390) (lf 3309929)) (node (lf 10846928731713944436742) (lf 128657491853515) (lf 62129454063665) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 113262180548666) (lf 112710479126669) (lf 112710479126669)) (lf 32439284441139) (lf 7852499029) (lf 3277077)) (node (lf 118209782161559) (lf 1531963) (lf 121510733455517) (lf 3424585)) (node (lf 88521357582479) (lf 56630151028807) (lf 108807456308923179341512744) (lf 3391859)) (node (lf 7046897705) (lf 15906480269) (lf 1666395090623021106) (lf 10469531676))) (node (node (node (lf 1187857) (lf 16241279043) (lf 1187857) (lf 1187857)) (lf 1089973376620331187) (lf 1540282755446358038) (lf 3195173)) (node (lf 7969822190145161576596) (lf 102816283967642) (lf 6376087631) (lf 3342675)) (node (lf 2214830105) (lf 5436416071) (lf 130307900137643) (lf 3375485)) (node (lf 10994736873683535806474) (lf 114363102478478) (lf 139104664576213) (lf 113260301500446))) (node (node (node (lf 1728661) (lf 131955757547606) (lf 1728661) (lf 1728661)) (lf 1499191) (lf 119311374549144) (lf 3162419)) (node (lf 12550643867) (lf 95509714816837451367415836) (lf 128658297356515) (lf 3318163)) (node (lf 319523) (lf 8560262142083443769480) (lf 110016824881924623227781164) (lf 11678122000)) (node (lf 12684992683) (lf 132505178595533) (lf 1711436585663037532) (lf 14630469667)))) (node (node (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (lf 3288670225) (lf 14430150867) (lf 3293443)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 3825655833) (lf 8389369947) (lf 3506497)) (node (lf 8117414157133615939732) (lf 811075) (lf 127558852821190) (lf 3457387)) (node (lf 127005875314855) (lf 6241755211) (lf 1657386792259289136) (lf 117657945423896))) (node (node (node (lf 17043571204107) (lf 15369453626) (lf 17043571204107) (lf 17043571204107)) (lf 11289920813158069854242) (lf 14832804051) (lf 3375385)) (node (lf 118209782210711) (lf 32439015923739) (lf 139103053717661) (lf 3342667)) (node (lf 87971601793166) (lf 56630151012359) (lf 1049465172316979368) (lf 3277173)) (node (lf 15637749927) (lf 44535523139599) (lf 133605898215603) (lf 10469810204))) (node (node (node (lf 97316511015049) (lf 13825253454) (lf 97316511015049) (lf 97316511015049)) (lf 7852171315) (lf 119311441649815) (lf 3326245)) (node (lf 17044376608779) (lf 4094124061) (lf 6375989279) (lf 3473751)) (node (lf 270365) (lf 7047028745) (lf 129758144315562) (lf 3506557)) (node (lf 129205167055019) (lf 5436465229) (lf 1135041811574325428) (lf 15369224222))) (node (node (node (lf 1466523) (lf 15369715802) (lf 1466523) (lf 1466523)) (lf 1396146674501828630) (lf 12765570287955625001034) (lf 3359031)) (node (lf 14698143899) (lf 139100906021037) (lf 860261) (lf 3473761)) (node (lf 434217) (lf 50033081278475) (lf 139104127639757) (lf 113259361976336)) (node (lf 15906250925) (lf 132505178595473) (lf 16980549869) (lf 16241279011)))) (node (node (node (node (lf 109962438312073) (lf 12214640694) (lf 109962438312073) (lf 109962438312073)) (lf 97318524526737) (lf 133605361377491) (lf 3482023)) (node (node (lf 47832446984199) (lf 133056611369066) (lf 47832446984199) (lf 47832446984199)) (lf 466985) (lf 68725718605853) (lf 3195205)) (node (lf 1302559) (lf 1679561) (lf 127008761233574) (lf 3342701)) (node (lf 126456052383911) (lf 14027432139) (lf 1085497268139327664) (lf 128653061865496))) (node (node (node (lf 9961593089371192508422) (lf 133053390143546) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 133602945179827) (lf 16443449557) (lf 3522845)) (node (lf 10330428900450345598984) (lf 1414162721943142426) (lf 1135028616763703452) (lf 3457359)) (node (lf 2214846493) (lf 127007486189767) (lf 59930565173291) (lf 3408249)) (node (lf 12416524425) (lf 12322848423588720623630) (lf 133605831098546) (lf 131951865233436))) (node (node (node (lf 114910844559497) (lf 131955220676686) (lf 114910844559497) (lf 114910844559497)) (lf 7852236853) (lf 118761685926038) (lf 3309863)) (node (lf 32437673615371) (lf 33539064438813) (lf 1585318752055590944) (lf 3391835)) (node (lf 270353) (lf 15638012103) (lf 62129722712141) (lf 3408255)) (node (lf 1417261) (lf 5436465169) (lf 25233883192) (lf 133051511095326))) (node (node (node (lf 1243039680132513813) (lf 133055537627226) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 828762948696850582) (lf 121510733439179) (lf 3506487)) (node (lf 1286173) (lf 1135011022429913260) (lf 1908965) (lf 3162467)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 9298240007368016167116) (lf 126453501706256)) (node (lf 97318524510375) (lf 941365585509941392) (lf 16980484285) (lf 1425475))))) (node (node (node (node (node (lf 2617319431) (lf 1876142) (lf 2617319431) (lf 2617319431)) (lf 792729753094504590) (lf 63228026200147) (lf 2072817)) (node (node (lf 99516339658901) (lf 16107044965) (lf 99516339658901) (lf 99516339658901)) (lf 1515577) (lf 120960977617050) (lf 3506491)) (node (lf 103914386186389) (lf 175925887434800) (lf 57731273252903) (lf 3457383)) (node (lf 1368103) (lf 129207314800843) (lf 62129722695761) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 133053121708086) (lf 5033385995) (lf 5033385995)) (lf 132503030833297) (lf 6241820755) (lf 3244303)) (node (lf 14429659287) (lf 101717040857240) (lf 8389369885) (lf 3162439)) (node (lf 10551960966121102950414) (lf 125358554317000) (lf 7047274537) (lf 3506545)) (node (lf 3825606697) (lf 15906513101) (lf 1666395641519816786) (lf 11678220316))) (node (node (node (lf 95668115996815) (lf 15435874371) (lf 95668115996815) (lf 95668115996815)) (lf 133603213631667) (lf 1761367) (lf 3490079)) (node (lf 119309428007049) (lf 103366643826858) (lf 778319) (lf 3162451)) (node (lf 2214846481) (lf 126458200129735) (lf 1630361895557480490) (lf 3539321)) (node (lf 58827831877675) (lf 114912858267791) (lf 8389566549) (lf 100066161770526))) (node (node (node (lf 7674638256168252833928) (lf 15369683030) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443187381) (lf 119311441666201) (lf 3326251)) (node (lf 10671595675) (lf 4094009373) (lf 106994141352965631956762658) (lf 3244381)) (node (lf 88521290514576) (lf 15638143177) (lf 68727060930605) (lf 83572547584016)) (node (lf 7315267629) (lf 5436416017) (lf 68727329366077) (lf 548899)))) (node (node (node (node (lf 2617434119) (lf 16241770610) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 12470512453668838203458) (lf 3195139)) (node (node (lf 17044108140551) (lf 16912449637) (lf 17044108140551) (lf 17044108140551)) (lf 3825655833) (lf 1810525) (lf 3375425)) (node (lf 121508719730829) (lf 581699) (lf 1612345298024710182) (lf 3342697)) (node (lf 10847144904496058220550) (lf 128657491869899) (lf 1657386792527921232) (lf 102264782405656))) (node (node (node (lf 112161729937549) (lf 117660227125306) (lf 112161729937549) (lf 112161729937549)) (lf 63225878454323) (lf 6241820693) (lf 3162391)) (node (lf 12282224791) (lf 33539064487979) (lf 139103053766861) (lf 3162443)) (node (lf 720663361889681550) (lf 56630687899719) (lf 132506789404873) (lf 3424627)) (node (lf 11879653543) (lf 8707854109071898132620) (lf 134706483716307) (lf 113260167282716))) (node (node (node (lf 44532435656719) (lf 16912449603) (lf 44532435656719) (lf 44532435656719)) (lf 1482805) (lf 1540282755446259734) (lf 3227941)) (node (lf 7969822186296669536392) (lf 1548349) (lf 6376087583) (lf 3359063)) (node (lf 2214830105) (lf 7047028807) (lf 129207851638955) (lf 3391869)) (node (lf 102816082665643) (lf 114363102445710) (lf 139104664576181) (lf 117658348077086))) (node (node (node (lf 1269911) (lf 133055269191766) (lf 1269911) (lf 1269911)) (lf 31339772796951) (lf 119311240331416) (lf 3277107)) (node (lf 14698127515) (lf 103916399665309) (lf 133056343867619) (lf 3375457)) (node (lf 352291) (lf 1663051) (lf 139104396091627) (lf 100065222246416)) (node (lf 11611234445) (lf 114912858316945) (lf 1711436585663037500) (lf 15435874339)))) (node (node (node (node (lf 110511187435657) (lf 113261912113206) (lf 110511187435657) (lf 110511187435657)) (lf 7583703081) (lf 133605361361107) (lf 3326211)) (node (node (lf 30238650327047) (lf 133056342933606) (lf 30238650327047) (lf 30238650327047)) (lf 3825639449) (lf 6241869853) (lf 3522881)) (node (lf 8117414157133615939724) (lf 598083) (lf 127558852821158) (lf 3178861)) (node (lf 127005875364007) (lf 7315497035) (lf 16175177937) (lf 119856968712216))) (node (node (node (lf 43432789811215) (lf 126456320278586) (lf 43432789811215) (lf 43432789811215)) (lf 11289920815357093109794) (lf 16443416787) (lf 3490073)) (node (lf 1253401) (lf 1414163272303001642) (lf 139103053652125) (lf 3359055)) (node (lf 87971601760398) (lf 98530627489893313900199942) (lf 1080992018976014504) (lf 3309941)) (node (lf 12416589993) (lf 44535523106831) (lf 134156727894226) (lf 15369207836))) (node (node (node (lf 114908697059465) (lf 15369617486) (lf 114908697059465) (lf 114908697059465)) (lf 4094107701) (lf 118211661586583) (lf 3162407)) (node (lf 32437673631771) (lf 8389107771) (lf 6241787937) (lf 3490135)) (node (lf 2214797329) (lf 12101532530700077023240) (lf 129207784521898) (lf 3539325)) (node (lf 102266259734699) (lf 5436465225) (lf 7852597305) (lf 126454441230366))) (node (node (node (lf 1728667) (lf 126458467762266) (lf 1728667) (lf 1728667)) (lf 1396146674501730326) (lf 12765570287955625000986) (lf 3408183)) (node (lf 120409073901723) (lf 139100906021021) (lf 893029) (lf 3490145)) (node (lf 10773348927599370633250) (lf 58829174300683) (lf 139104127639725) (lf 117657408552976)) (node (lf 12684992653) (lf 132505178579089) (lf 16980549853) (lf 16912449571)))) (node (node (node (node (lf 1812062219) (lf 15369420854) (lf 1812062219) (lf 1812062219)) (lf 132503030849709) (lf 14698602707) (lf 3514795)) (node (node (lf 10256632915856673923078) (lf 138554169589866) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 466969) (lf 8389369941) (lf 3227973)) (node (lf 18144022421519) (lf 1745097) (lf 1908841) (lf 3285391)) (node (lf 1384489) (lf 14832738507) (lf 1990771) (lf 131951596797976))) (node (node (node (lf 96217938927759) (lf 138550948364346) (lf 96217938927759) (lf 96217938927759)) (lf 12550840499) (lf 14564368533) (lf 3359007)) (node (lf 119307817394327) (lf 103916399648939) (lf 1135028616763637916) (lf 3490127)) (node (lf 2214846493) (lf 127008023060679) (lf 1630362445917470794) (lf 3424633)) (node (lf 15637881001) (lf 12322848423588720590862) (lf 2007157) (lf 133051376877596))) (node (node (node (lf 7674566190327676371080) (lf 133054732320846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416622771) (lf 972895731106496662) (lf 3326247)) (node (lf 50029859659787) (lf 68723570860077) (lf 193520355377184) (lf 3440987)) (node (lf 88521357631641) (lf 13490512009) (lf 62129722712109) (lf 3441023)) (node (lf 3288703019) (lf 62127843434513) (lf 25233784888) (lf 138549069316126))) (node (node (node (lf 10537345173) (lf 138553095848026) (lf 10537345173) (lf 10537345173)) (lf 101167352135846) (lf 121510733373595) (lf 3522871)) (node (lf 33537319477275) (lf 1135011022027194524) (lf 1941733) (lf 3309923)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 8855504637150434525356) (lf 128652524994576)) (node (lf 97318524510351) (lf 1080978823225868432) (lf 16980353213) (lf 13825851470))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15aa453c41d08b1 0x8643b648a989ee 0x22b626383ba9157 0xc5428448af87b6) (w 0x5cc28548b1861e 0xd8419348b382da 0xf441e78383116b 0xf441ac83cc916f)) (q (w 0xcec21084589173 0x165245dc383064e 0x1d6c38148bd9156 0x23063ad863e917f) (w 0x231609188c38d1e 0x48a463c75b0d1d 0x1bc16448c981c2 0x23361f783cc9197))) (q (q (w 0x18743a148cf8086 0x1a5a468c7070bb6 0x187c34a46978c42 0x1cfa469c647061a) (w 0x235e34988d58e82 0x11ba46cc2190619 0xf2c2d7845906c2 0x236e2e685f50aa2)) (q (w 0x118a46ec4eb0a29 0x29c23148df8842 0x238e233832691c3 0x16bc2a883831176) (w 0x17342fa850111c2 0x2386460873a9177 0x1cfc472c7410de5 0x1774474c4df11cf)))) (q (q (q (w 0x52426484de91d7 0x148414f85e091db 0x17622f0c7d70f12 0x1c42de48ef8a42) (w 0x1bba478c42108c6 0x23b409388f39182 0x23de3b1860491eb 0x49c47cc6470c3e)) (q (w 0x52447ec4c911f7 0x188c3ac860491ff 0x130c481c73b1203 0x23fc3e887db0bc2) (w 0x23fe3ad873a8bc3 0x23401980b10bc1 0x16bc22c8463116e 0x236c1c388f109d6))) (q (q (w 0x181c2df85011176 0x1d6c37745e18b9a 0x1bbc3ad8758916f 0x236e26f88bb8c0a) (w 0x1424478c8bf0e75 0x1a02482c52111de 0x241e37786818eb6 0x242644a83e90ef9)) (q (w 0x5dc35186ed0ca5 0x240c2ee490b8636 0x130c487c291121b 0x241443d88251223) (w 0x244441049138b7e 0x181c2df891310ee 0x154427083410652 0xe0c2fb84830bea))))) (q (q (q (q (w 0x2446280833b064e 0x143c489c61d0e0d 0x245e0d88280922b 0x6c40c281d10335) (w 0x2cc48cc2850502 0x17d42aa83411222 0x140419d83270706 0xe0c2a885af0b62)) (q (w 0x14042f0833b064e 0x17862e785cd0bea 0x744488c2490331 0x147428a81b5030a) (w 0x744400491b867a 0x147428a81b5030a 0x240c477491d867a 0x188c39d85da923f))) (q (q (w 0x181440c87590522 0x140c29089191243 0x21a2491c5bf0a02 0x16cc0398923123a) (w 0x154c303886d0b9e 0x14042e68383064e 0x15441c388630986 0x248248ec5f50bc2)) (q (w 0x23fc33a49218492 0x21a4290892091ff 0x130c48e85bd1236 0xe1c1c18863064e) (w 0x16fc28085510aa6 0x178443685cf0b9a 0x120a48ec6070bea 0x240c2ed4921870e)))) (q (q (q (w 0x48a492c2911247 0x20bc07085db11c2 0xb243e7815b053e 0x29403780af0f2a) (w 0x142a470c4c3011a 0xa040c3828711a2 0x249440c88e1050a 0x148449088630986)) (q (w 0x13ac2d785b110d2 0x1784436891d09c2 0x17e42fb86070b7e 0x234614382808bc3) (w 0x16f2470c1b50a6d 0x1074241491d8842 0x249e03a8486924b 0xf3c494c39d1169))) (q (q (w 0x24b603884629257 0x24b41a0891f1125 0x16f449388790986 0x181c44d85f70b7e) (w 0x1c82496c5e110d6 0x1084496492f8eb6 0xe32496c5e110d6 0x1bc2378487063a)) (q (w 0x24c62318459014e 0x1dfc3ec815d11e9 0xc9c23783ef0156 0xcc1e983610986) (w 0x120c1e883cb10f2 0x1164231808d1262 0x24b427685af0682 0x17dc28085e110d6)))))) (q (q (q (q (q (w 0xfcc19345e18b9a 0x924140477f87de 0x208a496c0a511eb 0x23d6143829111ea) (w 0x9242de85130509 0x24ce03a85bc9263 0x23d43ce80a51045 0x16fc486829f0522)) (q (w 0xd1a47ac5e1098a 0x192249ac3d11172 0x1ce438c49378c42 0x15ae0bb856b0c9e) (w 0xa0249cc1d50419 0xf4c46d493b848e 0x120c2d78550927b 0x24fe2fb85f5070e))) (q (q (w 0x49418481030f4d 0x1aac3098633013e 0x136c18780110672 0x27e262844b089a) (w 0x40e43d84970f79 0x1b3c34986f3013d 0x1cfc311861b0c7e 0x32c09d85db0e76)) (q (w 0xa0414382ab016e 0xcc0cc811904da 0x6141e781d103de 0x1004039806d00ee) (w 0x6d41b1836b06ce 0x145428e85bd0a3e 0xc9c1a5833d1236 0x140c27585510706)))) (q (q (q (w 0x17dc1d885bf0a02 0x17d42e785cd0bf2 0x2941248918813f 0xa443cd88210c67) (w 0x1404262890d053e 0x1aae04f85cf0b7e 0x1e7a48cc5bf123d 0xa4448c88250c66)) (q (w 0x173c3038501053e 0x27e26286ab013e 0x13140a4809b1191 0x1aae16a87bc8c67) (w 0x4d248cc4c50c09 0x246248dc13700de 0x177439d86230eb2 0x27e2df809f1233))) (q (q (w 0x250612580f30591 0x250e3e281d50f91 0x1e6c41080a30501 0x2434143829f0522) (w 0x6724a2c4c5123e 0x251e104820d035e 0x16fc4a24949808a 0x252e349830c928b)) (q (w 0x246c107861b0276 0x177402282090e7e 0xa040d882870336 0x20924a6c0af050a) (w 0x13144a2894d121e 0xa02487c6070b7e 0x1e6c4108945814a 0x1774143829f0522))))) (q (q (q (q (w 0x234140494d91de 0x1314481894c929f 0x143c0c38284929b 0x186c107894a92a3) (w 0x17740cd873f0412 0xa1414082870362 0x494412808d0066 0x52426286330246)) (q (w 0x2514412463381c2 0xa1c14f82910f3e 0x18fc311873b0bba 0x253443d87db0c66) (w 0x131448f46338c0e 0x243c31988371076 0x154c27585b1058e 0x17e430385bf013e))) (q (q (w 0x23d449f85f50bc2 0x1786022820a813f 0x4922fac0f5090d 0x18fe0a4863381c2) (w 0x9fa47ac92b07a1 0x243e0ca851b037e 0x1f4245ec5211179 0x137a495c4c30992)) (q (w 0xd0443b493f8dde 0x1d24336494590c6 0x5dc11a864b0cdb 0x252e05a8138846b) (w 0x14d24a6c29104e5 0xc1a4a9c35d0a22 0x99c2ea495585ae 0x172416d85ee92af)))) (q (q (q (w 0xd641b0846085b7 0x24be497870292b3 0x244093495b8b1e 0x1a04347495d8286) (w 0x1ebc1c387ba92bf 0x10cc49449618f66 0x258e0cb85169253 0x259618588c3024d)) (q (w 0x259e3a787510de1 0x4ca4b4c2f70591 0x25ae3e288010156 0x205a4b6c0450269) (w 0x1d324b7c7f9008a 0x1be437b49718c46 0x1af24bac69512e7 0x1be435f49778e4a))) (q (q (w 0x19e630d86788d7f 0x1a424bcc8f309b9 0x1f424bdc74f0ea2 0x1d6c36d497d8996) (w 0x1a1a4c0c6ef12ff 0x1d4434146878c3e 0x1b8a4c2c6411307 0x3bc41846878d0e)) (q (w 0x25fc3a6498781da 0x262e1a083ca9313 0x12224c6c75f0c09 0x238a4c7c4af0702) (w 0x134c42848e388ca 0x13443e749918f9a 0x19d24c8c99109aa 0x235c2ee49938eb6))))))) (q (q (q (q (q (q (w 0x265e4c9868e932b 0x1b4a4ccc22b0571 0x2676321899b8e82 0x1d6c367499f889e) (w 0x190a4d1c73b1343 0x1c943b049a58cf2 0x26a64cd86ba934f 0xa124d5c2911031)) (q (w 0x12bc19349ad832e 0x26c64d086ee935f 0x191a4d9c7510e9d 0x184c337461f8c3e) (w 0x612309c651046e 0x1a6c18d464790ce 0x26de4488184936b 0x18660bb86190ca9))) (q (q (w 0x19561658075058d 0x28c09949b9839e 0x16e24dec0f31377 0xc2a4dfc4fb0a02) (w 0x131441749c192ea 0x271620f845c9387 0x4ca4e3c0450271 0x13ac2a949c98162)) (q (w 0x273607a81329397 0x1bbc4e7c75b0d6d 0x274e3a886dc93a3 0x13ac2de49d58da2) (w 0x276619d83ce93af 0x146a322c9770c89 0x1f3a4edc1930a62 0x133c431497d92fa)))) (q (q (q (w 0x8324bec97d09a6 0x102443b49dd832e 0xb543e049df912e 0x231c3ac49e185ae) (w 0x1ee2463c6050616 0x20f24f1c83705aa 0x20424f2c7bf05aa 0x49a4f3c7a705d6)) (q (w 0x13243e749e991a6 0x13243eb49eb898a 0x27be27187d893db 0x27ce26489f18fba) (w 0x16da4fac4c90fa9 0x16724fbc4fb0a02 0x11722bdc3ed0af6 0x27ee23289f9882a))) (q (q (w 0x11a23b1c6f90ec5 0xa02192c321064a 0x27fe05289fd848a 0xffa500c61d0e45) (w 0x1c42501c31f0646 0x281639d87118eb6 0xa9e154817b054d 0xe32154c7410e5d)) (q (w 0x1d6c395472f873a 0x4ca504c68f140f 0x28360558a0b82be 0x121c246839f0715) (w 0xb22508c045141f 0x25ec1844a13848a 0x285e1758a158be2 0x1d3250cc155094e))))) (q (q (q (q (w 0x19da50dc53f0e22 0x1caa50ec72d0ea2 0xb842d485f112e2 0x39c099472b8462) (w 0x287e39d85de92e3 0x1d4a510c6810e75 0x186e39f85f10c36 0xb222c0c4ff0b01)) (q (w 0xae2511c25f04ca 0x182a512c30912be 0xc3258a278e92 0x147c2ed4a2982ee) (w 0x28b62e185dc9457 0x1cb2517c2cf0591 0xda400d472d8ea2 0x28ce2e087de9463))) (q (q (w 0x182e306860b0005 0x177a306c5c10b55 0x76a51ac27711fe 0x257c15d4a3783d6) (w 0x28ee14887f89473 0x131c3d782911431 0x131c42f4a3d8b82 0x29062638816947f)) (q (w 0x214a521c4c710c1 0x1e22522c4c3098e 0xfc41934a47852a 0x292e11882bc9493) (w 0x17c2310c6210d11 0x1e52526c4a705c2 0xa542ee4a4f851e 0x294e039813294a3)))) (q (q (q (w 0x1d32277c4fb09dd 0x187433d4a558d02 0x295e1c383d08c3b 0x177a52cc4c510a1) (w 0x15bc2a94a5b8a42 0x131c26487cc94bb 0x2986495838714bf 0x1e22531c1d50411)) (q (w 0x13243e34a658992 0x26be25589ae94cf 0x3d42464a698906 0x29662638a5894d7) (w 0x29b607c841f0919 0x1f12537c43d0ba5 0x265c13a4a718992 0x29c22d4a738612))) (q (q (w 0x1d243254a7591c6 0x121a53bc1770d8e 0x13243ec4a7981f2 0x1c56392871494f7) (w 0x29f60f681f30411 0x1c1a53fc1af0411 0x187628782730c3a 0x200a540c2310571)) (q (w 0x1d443894a838986 0x2a16110820a8e27 0x21da543c621056d 0x1d243634a898986) (w 0x1aba545c69b0d8f 0xc6c1bd869b0e92 0x1abe2e0886086f7 0x2a361af835d0385)))))) (q (q (q (q (q (w 0x17ca547c18704ed 0x1dc2444a918ab6 0x1c8254ac4831527 0xd6c1a24a979342) (w 0x118254cc46308ba 0x99c1554a9b8676 0x2a7e20e848c953b 0x66a550c7410e09)) (q (w 0xd041e84917922e 0x2a9621d83269547 0x2a9e1d2895908ba 0xf2a554c0450799) (w 0x1bc22e4aab8676 0x4e2557c487155b 0x1172558c0b101ea 0xe7c2434ab386b6))) (q (q (w 0x2ade0378486956b 0xaaa494c92908c1 0x1044554ab982f2 0x2af63a886d09577) (w 0x143255fc41f0909 0x17ca497c595125e 0x1c542a14a1b9436 0x2b0e0cc85169583)) (q (w 0xa12562c04507a1 0x4cc03a8917922e 0x1d342f94ac7815e 0x289c34d46238c46) (w 0x28a2513c31b0006 0x9ac2ea4ac9845a 0x91c14246018c02 0x1ffc26888009597)))) (q (q (q (w 0x2b3e12382cc959b 0x200a568ca2114b5 0x13b2569c8010996 0x131c3ff44ed89f6) (w 0x2b5e1ad834295ab 0x12fa4e0c9c109b5 0x137a25ec4bd0646 0x1be43934ad987d2)) (q (w 0x74c0d8818495b7 0xb34140828504ca 0x117256ec2470592 0x11042db4adf883a) (w 0x2b8e20b848715c3 0x118a572c3870795 0x184c0bb4ab39566 0x117421e85d48c27))) (q (q (w 0x23cc26d4ae78b76 0x2ad42464ae98246 0x134c0498122956b 0x2bb612385bc95d7) (w 0xa02577c51309dd 0x1d443204af18476 0x2bd62e0890c95e7 0x1d7257bc8bb09b5)) (q (w 0x181423a8af993a6 0x2bf6261849515f7 0xdc61b88375144d 0x2bfe1b183590a35) (w 0x49a580c38b0905 0xc22581c275134a 0x16cc2e94b0585d6 0x265418445b384c6))))) (q (q (q (q (w 0x2c1e07b82c8932b 0x2c262a382b50b59 0x188e23a86230db5 0x2c2e22b84550889) (w 0x16dc28f85bf0bb1 0x156c29f4b0d8a2a 0x2c461af801c961f 0x26c426f4b13837a)) (q (w 0x2bcc36e4b15889e 0x2c5e2018a2695e7 0x2c661b980d908f1 0x2c6e26d83030bb9) (w 0x2c76131826b058d 0x494479c8f309bd 0x48a58fc03707ba 0x23a42ef4b2181ae))) (q (q (w 0x58448d4b238a42 0x2bac049899e964b 0xc9c2088388964f 0x2cae1a084629653) (w 0x16ea596c49508f1 0x29fc1064b2f813e 0x11dc4c084da94ff 0x185c34686b49303)) (q (w 0x1fea598c00306fa 0x15d42a84b33848e 0xf3a59bc383166b 0x58c09b4b398082) (w 0x1bda59ec0411677 0x2b6445e8adb95b6 0x22f63b683e902ba 0x16e259fc0a31679)))) (q (q (q (w 0x2bc09c4b41848e 0x148c1f2858e9687 0x6142b98536968b 0x27441dd4b478ba2) (w 0x125c3d34b4989be 0x2d3616487fa9697 0x20425a7c9a504e9 0x136a5a8c80d0ade)) (q (w 0x48a472c6d311ca 0xf6c2c74b5391e6 0x26c4cf812296ab 0x6542988516933f) (w 0x2d661eb84de96af 0x15bc26f83db1019 0x12543ad88110dde 0x2d6e3028af70eb2))) (q (q (w 0x2d7637f84e90a11 0x1b5a5afc1430f15 0x113c3b1c6050ec6 0x2d8e47c88c896c3) (w 0x18125b2c6f109b5 0x129c57b4b678eba 0x1f145b187fa96d3 0x2db617b87a696d7)) (q (w 0x2dbe24a84971022 0x1d725b8c49515ed 0x18145b9c74f0ea2 0x12545bbc5ed16eb) (w 0x2de62df85cd1022 0x1e2a352c6a50635 0x2dee05c813b019a 0x177426d844f050e)))))))) (q (q (q (q (q (q (q (w 0x1d4439e86f10da2 0x204424a85ed0e9e 0x16fc21e85cd0886 0x12541ed8b5096fb) (w 0x113a5a8c4db09be 0x17b4046874f157a 0x1734408849516fa 0x1d342f74abd8b7e)) (q (w 0x133c0a18b6a96ff 0x2cc22e4b6b8f8a 0x269c3834b81887a 0x203429085090c0a) (w 0x2e0e056878a934f 0x2e065c082490b75 0x11725c2c14916e1 0x2e262dd8b8780e2))) (q (q (w 0x2e2e2ac84c316f1 0x177a5c6ca3b0bb5 0x2034290850911e2 0x22dc33a4b8f9012) (w 0x22de13a84db0ceb 0x56c184897b0be5 0x125412587fb05ae 0xca45c7856f1022)) (q (w 0x1c414a855908c6 0x16ec3fc84650f16 0x25ee5c585b709c2 0x20225c8c7610c09) (w 0x25ec5c349a7934e 0x200c5c08b8b0b76 0x256e4ad850892f7 0x13645c0c9670bd9)))) (q (q (q (w 0x16fc2e68811092a 0x1c9433d82749717 0x324391809b050e 0x16402b858f0f8a) (w 0x20341ff85210082 0x15642cb83d31012 0x1ac5b5878b0456 0x1663e2809b0496)) (q (w 0x164020859707fd 0x92440087f900e2 0xf4c5c583230b76 0xd1c1e583d10ab2) (w 0x166401897b15a6 0x1e2c266815b16b5 0x4ca1ffc45908ca 0xf6c4ad467b8276))) (q (q (w 0x1be436b495b8a42 0x2d8604d8b6092f7 0x4cc1b880d31659 0x1364046809d07ae) (w 0x1b5c37186f7089e 0x23dc5ad86f90276 0x1ff43fc8b610f8a 0x125426688050fc2)) (q (w 0x256c406856f1022 0x17ca36bc5590662 0x1fec16b860516e6 0x204424a86d7048e) (w 0x13844ad880d0ade 0x2af421285b70b76 0x20042ac84cd0662 0x1643ff834507fe))))) (q (q (q (q (w 0x1d9202cc8091006 0xffe30282bd0c42 0x120c22080750b75 0x9e202cc059091a) (w 0x1fe45be85070892 0x92403885d908ea 0x1d6c39e86770db6 0x17b43a7874d0ea2)) (q (w 0x16fc1b78559092a 0x173440885bd0456 0x200c40485490b6e 0x2e1c493880115a6) (w 0x16dc2de843d0882 0x2c1202cc0590a92 0x1e9c283c6fb0d2e 0x4ec0af84db1476))) (q (q (w 0x1a6433f46d78266 0x181413a87650cff 0x2d6e04a82950db7 0x2d9a5b5c15b15ed) (w 0x28ec4914b738ea2 0x1be43aa85f29247 0xb8415c47558dee 0x163c56d84d896fb)) (q (w 0x2396472844e9717 0x16dc2de843d170d 0x2e5602c84eb1727 0x5e45a389110a2d) (w 0xca455e491189d6 0x160c0c285310a2a 0x2e544008ad31222 0x201c19185591006)))) (q (q (q (w 0x16dc2e685bd0ba2 0x2b8a488c05909d6 0x16f44888abd80ea 0x116202cc05909d6) (w 0x1043e24911868a 0xd1c1e54b478eda 0x2e5e0598280972b 0x75a5ccc5210b1d)) (q (w 0x2aec3e24b9b8496 0x1d842c88605099e 0x1c1c3ad87250e42 0x138429085090e06) (w 0x20244068b9b0aae 0x1cec13f8b8c9577 0x14240cd87030eb6 0x255c2ea852102f6))) (q (q (w 0x16ec2de85bf09c2 0xf2c1e683291576 0x2aee404880d100e 0x287a5c6c2630ba9) (w 0x287e30287590eb6 0x45a5cec5211476 0x3843d387c502c2 0xae4455849d01a6)) (q (w 0x1d3434485910be6 0x1d943ad86990e42 0xbf416b86050eb2 0x2e7411e82470ff6) (w 0x20341d6822b0a42 0x1ffc26688111012 0xeac1d385791576 0xc9c1d085750ae2)))))) (q (q (q (q (q (w 0x1a262ac8059100e 0x248e29085bf1245 0x5ec491819b04fd 0x1a242dd89570baa) (w 0x156455d87ff099a 0x20342bc83a70742 0xc9c2ba85711012 0x200a0cdc80700b2)) (q (w 0xeac1d0819b0906 0x66e4038059064e 0x13ac2de8b9b0aad 0xc9c1d085790336) (w 0x1f1202cc80700b2 0x1cc140419b8292 0x248e2ba86088d13 0xcc42c78a970895))) (q (q (w 0x2345bd4a9787b6 0x177c22684df050e 0x1c943a186d50dea 0x2e541e9858f0e46) (w 0x10cc4008a970ffe 0x248c19384130872 0x1564403880d0a42 0x130c40480590802)) (q (w 0x3fc08a87a68e47 0x1d0e09d82cf01a6 0x1b7c5a885f308ee 0x1d6c3a086ef0e9a) (w 0xcc422586cf0da6 0x20042cb8b950ffe 0x12542098439086a 0x15bc2b88811064e)))) (q (q (q (w 0x10042ac88070e46 0x10e6261880900b2 0x10e41d0841b064d 0x200a21cc059100e) (w 0x10e602c84390846 0x1182391c09b0245 0x1d2434d4923868a 0x1cda34dc31b0dfa)) (q (w 0xc6c2e586a30dda 0x2aee2908508952f 0xe842bc81d70aad 0x1e42dc4579864e) (w 0x1a7e34f831a96a3 0x14725bdc3430a29 0x1a0a470c51511c2 0x2dce15d868396e6))) (q (q (w 0x17545cdc26b0591 0x15d403b80790b72 0x13ac02c83270af2 0x16420d8439100e) (w 0xf4c1b78b9480b3 0x29c5af87c48873 0x5743b645798162 0x4cc069847896bf)) (q (w 0x1bb45ae4b9d86e2 0xc58b86150a46 0x112c22783750012 0x1adc36788af077e) (w 0x1bbc37c875b0e12 0xcc426284d90dee 0x38423c437587b6 0x113c4d884d88a47))))) (q (q (q (q (w 0xf2c1f7804696bb 0x1424194845911ea 0x18143af87410e0a 0x2ac2374b9f900e) (w 0x1424194845908c6 0x18143af87410e0a 0xe0c2a884e1173e 0x2e7e02c8807064e)) (q (w 0x116423180ad08dd 0x2e7e2618b9e9743 0x5fc2ea4ba38a42 0x3e403a81d70b76) (w 0x15545d18803156a 0x201c19380590706 0x1a8c18d4ba38bc6 0x1424376832d174b))) (q (q (w 0x16dc0bb84e10ca6 0x16fc2e385c9034e 0x1c9c47785df0b2a 0x1bdc37c87450e12) (w 0x14845c584d90ace 0xe14241472787b6 0x1c9c24784951006 0x1ff45d187ff15aa)) (q (w 0xe4440488050fc2 0x2e8e4068807064e 0x14242df84e10b6d 0x1d0439d870511de) (w 0x14843ac875f0eb6 0x16dc5c685bc974f 0x2ea645d84d8971b 0x1ffc1c18b9507a6)))) (q (q (q (w 0x1f843fe84950e4e 0x132c4048391100a 0xa0c3fc4bab9002 0x20345d58326975b) (w 0x1c9a5d5cba3100e 0xe945ca87ff159a 0x200c1c28483091e 0x1f843fe8ba31756)) (q (w 0xc9c1c88809100a 0x18125d1c80d100e 0x20342618809174e 0x240437788ec974f) (w 0xca423180ab0f8a 0x24441ed846f174e 0x14842618b9f0ffe 0x29a25cfc809101a))) (q (q (w 0xfbc45e4a69870a 0x2eae4048383172a 0x1ffc5d3c331174d 0x200c40688091756) (w 0x20445348ad31002 0x29a44018b9f100e 0x201c1938ba31022 0x2e7e47385d895a7)) (q (w 0x2d1a5d1c13f09b5 0x2b9a5a3c14902ba 0x92c03d87a70106 0x1fec06980d9011a) (w 0x201c31f8125024e 0x2b7436b40838986 0x167256ec80701e6 0x75c0bc81eb0a6a))))))) (q (q (q (q (q (q (w 0x2c422e846f15ba 0x1a6432480830f8a 0xcc5a384db0df6 0xfb42aa8b95079a) (w 0x201c19380590706 0x125426185e315a6 0x1f1407387a68107 0x4ec0a4815512d6)) (q (w 0x11bc57b8649888e 0x3c5ce4add9222 0x143c1eb8403011a 0x1c1426c844b089e) (w 0x1f1437786dd0da6 0x5243ad87510e82 0x1d643ae875f0276 0x1f843fe860515ee))) (q (q (w 0x1b7619884c3100a 0x20c3ff8add1002 0x138440484c3092a 0x20e40385e3171a) (w 0x20c3acc6071021 0x2db43fd408395a6 0xdc23aec0e101b2 0x112c292800f0806)) (q (w 0x1b3c284850f0776 0x1be43ad87090d6e 0x13645ae86f70dde 0x5fc5734ad38662) (w 0x3e403a806f03ae 0x1642aa8ab514d2 0x200c4038327070a 0x2a2c18d4add8106)))) (q (q (q (w 0x10ac573c40f1517 0x1424082844b0a4a 0x1d6c384863d0d9e 0x1bec37786f90d32) (w 0x1ffc26d83310dee 0x2b744008b95159a 0x20443d382eb02aa 0x34c24784b1074a)) (q (w 0x1ff455a848314d2 0x13841c8859f100a 0x20c40183850aa2 0x202402c8807064e) (w 0x41637c86e28107 0x10ae16183ff0ff5 0x155424681c501a6 0x26c13a463d8456))) (q (q (w 0x1b8e48f880c8d9f 0xdd624a856506e9 0x2e2a371c6e31011 0x125436e46f78aca) (w 0x4ca36ec8011012 0x2cf43c54a69815e 0xfa405c808d0eda 0x1b5426c84db089e)) (q (w 0x1c1c3ad87250dde 0x14845c785090e06 0x2bda05cc809101a 0x241c26c46d58292) (w 0x2e540e283d3056e 0x39c36b47038aaa 0x136a36bc78b0146 0x56c45b45078a0e))))) (q (q (q (q (w 0x1fe451d86d7012a 0x8ac40084bf0492 0x5545b844bf8bc6 0x56c5b846d78f4e) (w 0x1b5c04487078f16 0x2e143e284bf088a 0x11c40418323092a 0x2e9c40444bf8b76)) (q (w 0xa7c0ad8b228daf 0xca41e7878b07a6 0x1f1405c8041167e 0x203445e88010daa) (w 0x111205cc6071012 0x1ffc05c848f00d6 0x12fc40886070dae 0x20c2db85bb09c2))) (q (q (w 0xe242a844bf9002 0x147c39e85d8916f 0x8a43a7859d0ea2 0x7740f481850be2) (w 0x1a8c376871b0ad2 0xf541ee831b0eda 0x203456983d307ae 0x1ffc45b837509c2)) (q (w 0x201c40287e10ffa 0xdd624a84710a72 0x136c59687430be1 0x125437986df0ea6) (w 0x17741248a3a8d47 0x1cf635187410e7e 0x16fc2d8855106de 0x1a8c21c84d88b63)))) (q (q (q (w 0x1f1221cc4950de6 0xa043c580a9170a 0x17741438a3b053e 0x16c421c87410e7e) (w 0x11044088b7906ea 0x16fc2e885cd0886 0xc8c02c859f097e 0x20044048083084a)) (q (w 0x1db40ae8b7086eb 0x11b45c287c5167e 0xae221cc6dd0ffe 0x1fec3ae84bf8d06) (w 0x2e459f8b6f0f8a 0xb3c45e86d70ffe 0x181c301880d08da 0x138411584391022))) (q (q (w 0x10f421d85b70b76 0x20c02c880106ea 0xf6c37b40b99012 0x1c1a1bac5210e4e) (w 0xc8c4038b8911c6 0x2e0a21cc0b90106 0xf322d8ca3b053e 0x136c1b783d3168e)) (q (w 0x1d0437986a309b2 0x11742d885dd0e7e 0x10f422184411222 0x20c24a84390b7e) (w 0xca44d344398172 0x138430380b908b2 0x10e440885cd0b6e 0x235c18446838106)))))) (q (q (q (q (q (w 0xa7c0ad85df0d47 0x238c301878b059e 0x203429086830876 0x10e440886070b9a) (w 0xc8c02c88070172 0x241205cc8090106 0xcc41ba895b0bca 0x10e61c3863c86eb)) (q (w 0x1f843fe83750ffe 0x16ec4048059100a 0x200c40085b709c2 0x2d221bac80d0172) (w 0xcc41ed87a702aa 0x180c1b787ff020e 0x111424184871242 0x20341ba88110956))) (q (q (w 0x200c400880900b2 0x2b9a083c0830172 0x14241dd852507aa 0x1b4c38286bd0896) (w 0x1d7c3b087410e4a 0xdbc1bac6050662 0x167c40287fd0c7a 0x1fea255c803084a)) (q (w 0x12344f382c30e06 0xe1c24784ad0aaa 0x181c25587ff1242 0x16ec270822b020e) (w 0x202404180590b6e 0x41e40080b91006 0x167c40287fd06e9 0x20241b78083084a)))) (q (q (q (w 0x71421543758172 0x13842de85530456 0x248406987ff06ea 0x41c2208483090e) (w 0x2e4401808300b2 0x12ac3ff41079002 0x16dc2dd892109c2 0x2004083843d0876)) (q (w 0x200c041880900b2 0x248448841078172 0x244421d892686eb 0x20c05c8803020e) (w 0x200c02c84390b76 0xdd2215c5bb0172 0x41c215843d0882 0x20e04180b91006))) (q (q (w 0x130c401838714d5 0x20e0418ad514e2 0x2e63028af908ed 0x41e15f81ed03ad) (w 0x2dec1bac51f0bb1 0x10e655e85bc8857 0xe22255c3d309bd 0x16f221cc3230872)) (q (w 0x130c2db85bf0e7a 0x1a0e1a084588c7b 0x10e41c3863d1005 0x173422184411022) (w 0x13ac2a8836f0b6e 0x2d2a21cc08300b2 0x1d403584d90232 0x22bc35b875b0dde))))) (q (q (q (q (w 0xf6c40388e10652 0x16f408387ff101a 0x1ade52a85f08c7b 0x2b5431e86071719) (w 0xe7c1c183a31006 0x201c21c8327070a 0x272c275855106de 0x492041c0590106)) (q (w 0x14042e94439806e 0x18f627e89528ba7 0x175235ec50112ad 0x13fc2bf45d58a02) (w 0x14de27e85368aff 0x15f22c1c4ff0b05 0x13f429a457d89fe 0x1b4e2808a6e8a6b))) (q (q (w 0x18022d9c5010b65 0x5bc0e646018882 0x14b627a852c839b 0xdfa2e5c4f90b95) (w 0xc441be437f8622 0x8de0b8823686fb 0x632119c1710465 0x13dc2b6418d82da)) (q (w 0x15a627b85688adb 0x102a207c313081d 0xc4c206440b8626 0x72e0b781ca881b) (w 0xce20c7c16d031d 0xc3c19b4339861e 0x139e0b984e6866f 0x13a2272c17309c9)))) (q (q (q (w 0x13244ae44e982e6 0x1b7605389fa8daf 0x2cb237bc4cf1191 0x132431f47038986) (w 0x8d60b882348c7f 0x2c52382c3111661 0xc441b84707898a 0x1c962638b4886e3)) (q (w 0x2dc2393c4d5163d 0x1324593473d8986 0x1d0e1898b168e7f 0x26023a7c4c916a5) (w 0x185400147518986 0x185e30b80028c2b 0xa307c60f0005 0x192c0bb40038c22))) (q (q (w 0x192e32681768c23 0x5da326c64f02ed 0x194c0bb464f8ca2 0x194634e831a82ef) (w 0xd5a18dc6a10635 0x1d9430243578d5a 0xd5e3a083568c0b 0x18e231bc6f90c6d)) (q (w 0x1d2437e46398d32 0x1a663a486a68ca7 0x18ba312c7490c49 0x1d2432b462f8e92) (w 0x19863a486608caf 0x192a307c74b0c1d 0x1d2c328464b8e96 0xe39c80028ca3))))))))) (q (q (q (q (q (q (q (q (w 0x1a7a326c7390c99 0x1c7c32d469d8e72 0x1a7e38f86c48cb7 0xc6a327c71f0c9d) (w 0x1bb4359431b8e3e 0x1a9e37686ca8d43 0x1852356c6ed0dd1 0x1bb45d246158dda)) (q (w 0x18a634686288d67 0x199a32fc68d0cbd 0x1a3433946678d1a 0x185e34686168ce7) (w 0x1392273c31509cd 0xc5427444e5862a 0x139e27984e689d3 0x13a2272c4f309c9))) (q (q (w 0x13ec27844e989e6 0x18f60da863c89e3 0x18022d9c4370b65 0x134c39146018a02) (w 0x1b160a387268d1b 0x2d82365c1430e7d 0x270c46d46e989a6 0x1be62f2858e8ddb)) (q (w 0x11ec22881210781 0x2e444e9899b12ee 0x2df237ecb67131a 0xb54184471f81b6) (w 0x1494293890a8e47 0xb240f681d88e4f 0x1cfe03b8739859a 0x19c23a0c9010d1d)))) (q (q (q (w 0x268c22647498c2a 0x10d4570474b8bba 0x16e421b85bc8ea7 0xf0432281248eb7) (w 0x1d7e09287c48c8b 0x2e423b0c38d0795 0x202c4068b0f0e2a 0xcac1cd8a268ecb)) (q (w 0x151c23a80210666 0x4141de83bb0a7e 0x2e4447b89770e2a 0xdcc3f087fd100a) (w 0x232607482c8917b 0x49c46bc0990c2d 0x254e1748618920f 0x36c2f9898908f1))) (q (q (w 0xc324abc2e1093a 0x6ac30c495b8e82 0x260620085ba92bb 0x262628f81870a35) (w 0x23424d1c08d0261 0x3ac3e249c38456 0x27ee200848693cf 0x187c0914a5581a6)) (q (w 0x1a5c1844a6b91ee 0x1d2e04a874a94df 0xc2255ec1050e11 0x48c3e24acd8e82) (w 0x2b560f8858295a7 0x2542264add8aae 0x253e115894e95c3 0x17723a5c2950e95))))) (q (q (q (q (w 0x1acc38d461b8c36 0x1c2c296471b8ad2 0x10642434ae78c96 0x23bc5028b0e95f3) (w 0x1172502c5c109c6 0x15944854b158162 0x26cc2f74b178ace 0x2c9e16b8994963f)) (q (w 0x120a596c0d30911 0x100422e4b3186de 0x34c11582c8967b 0xccc0108742967f) (w 0x22f42a388af077a 0xf6c3f0880506e6 0x23dc35f8b670e26 0x2d264038184917b))) (q (q (w 0x10325a5c1551381 0xdcc57d4b539516 0x11d41d984d895f7 0x266c4e989730896) (w 0x2d764c68b6711ee 0x14b25b0c3db1751 0x24342ec8b6d835a 0x2de6055845c96e3)) (q (w 0x2df625a84b7064d 0xc2238ec6190e39 0x69c2ed4b8382b6 0x1e2a5c2c52b0b2a) (w 0x2344b84b898c92 0x19244008409089a 0x23b40ad87c50f16 0x2d8424b87a709be)))) (q (q (q (w 0x23dc4b9897b07b6 0x192409d84de8c93 0x19261ed88f712e6 0x11845c5c07308b1) (w 0x15a638c8568971f 0x2e7619f852f0a29 0x20442e08b1b0be1 0x25cc46a89b30c0e)) (q (w 0x203447b898d16ce 0x2e225d2c6491637 0x12543ac4b8982b6 0x1926324880d174a) (w 0x5da5d2c4eb1739 0x1a9c37f4ba785d2 0x2bda353c4e7081a 0x13ac5c64ba99712))) (q (q (w 0x11e400f83c09757 0x143c00783710c16 0x26d437f84e9089e 0x25cc26c83d50d66) (w 0x266c55089d30d7e 0x100c4c68b6711ee 0x20245d7c33116ba 0x16418f834b1756)) (q (w 0x201440385390ade 0x192440787e10ffa 0x2d742008b61101a 0xf025d8cba91002) (w 0x2ece199844f0012 0x941eb83d50e86 0x25cc23c854309b2 0x266c4e987130d7e)))))) (q (q (q (q (q (w 0xdcc4c68b6711ee 0x20142ac8bb11016 0x2ea44008b5d0fc2 0x2ebc27588088e87) (w 0x20c18e834b116e 0x1f843fe88050a72 0x100440784710762 0xcc42734baf96ba)) (q (w 0x7c01283c10a8e 0x26d437f8bb30c16 0x13641eb83d50d66 0x1c4c35f897308f2) (w 0x2d9c47b899b13a6 0x2ebc4058373131a 0x20045ae84030e86 0x1f843fe88051752))) (q (q (w 0x237440544038c92 0x2d7627585508e87 0x11825d7c6071019 0x9642e54bb1867e) (w 0x2e2426f42598bbe 0xf6c47b89731713 0x104c2db4bb3901a 0x9642ec4bb58b9a)) (q (w 0x20443038bb284b3 0x22ba5d9c403092a 0x1d0a5dbc44b08e6 0x203c40484e7117a) (w 0x1ff440286b30dfe 0x1cd412c851f0662 0x2edc194832b0636 0x23dc4cd88d50d7e)))) (q (q (q (w 0x124c3fe8805131a 0x20045d78491092a 0x100c24a88111766 0x2b423044038c92) (w 0x1d0e19f851a8c93 0xa0a45ec5cf0b71 0x2d2414385b1032a 0xb3c17d82f90612)) (q (w 0x2ebe2d78ba08b63 0x69400282710319 0xd5c1df850d0bbe 0x196c18d83d70a4a) (w 0x235455087fd100a 0x95c3598ba6834b 0x17642f781ad0a4a 0x1b2420785c115ea))) (q (q (w 0x181c40884a3034a 0x1f843fe88050ab2 0x1afc5b389b311aa 0x112c227842711ee) (w 0x9c6198898d1336 0xd5e1cc83950775 0xeec01180090c2d 0x2e9c185465b877e)) (q (w 0x135c2ce820f0532 0x1acc352865b07a6 0x17640d6851f0a4a 0x181c40885c115ea) (w 0xd5c0d286c9081e 0x112c227842704e2 0x1a5c4cd88d50d7e 0xcc4302898d11ee))))) (q (q (q (q (w 0x100c3f087fd100a 0x172c48641a59002 0x9642968175035a 0x1944359870b0e6e) (w 0x112a0bac98d11aa 0x196c2274271881e 0x1b9c375869d0656 0x3ac09843578952)) (q (w 0x1b3208fc11f0f8a 0x112c227840f0cb6 0x202c598853e881f 0x23542008b0d09d6) (w 0x200c5b38713131a 0x2372296c329101e 0x202a02cc0590a5e 0xca41d980590a7e))) (q (q (w 0x1bfc36384e704e2 0x20141eb86b3136a 0x203c2ac88090ffa 0x1bae1d0838a8cb7) (w 0xca407580590912 0x196c476840f0f8a 0xec43f087fd101e 0x1aca32dc8091006)) (q (w 0xba426f817707ae 0x17bc14e82990606 0x1e9c32d85c115ea 0x204425384a3093e) (w 0x1ff440285590c0e 0x200424784030fc2 0x1c4c4c6899b034a 0x25cc35f8b671366)))) (q (q (q (w 0xcac207465b91ee 0x23ec4f34b0d87ae 0x279e2008449090e 0x2cc64c688d516e1) (w 0x14c40ee823d1691 0x28ec2ce81770502 0xc2410781a7050e 0x2cc42e485e90616)) (q (w 0xedc4f3844d011a 0x1f8440283d309ae 0x181434b8585091e 0x1e9c404898d1336) (w 0xcc08f49e7894e 0x185a08fc08d0276 0xdbc5ae880b06ee 0x14b4226811f077a))) (q (q (w 0x279c26f8b310bca 0x139c13887a70666 0x1c2c37f86c7094e 0x1acc35289b502ea) (w 0x161424788050ca2 0x200c40789731012 0x266c47b86bf161a 0x5d63fe87e1131a)) (q (w 0x5d60ba84a30eb1 0x14b6328870b1661 0x137c227811f077d 0x1e9c29683d70656) (w 0x204425384a30b82 0x1ff440281750c0e 0x161440084031006 0x1afc4c6899b034a))))))) (q (q (q (q (q (q (w 0x5d632d88f712e6 0x5d60ba849f0eb1 0xc6a0d2ca8b04e1 0x100436480830696) (w 0x1ff4402844b04e2 0x105c041465b901e 0x1772364c807064e 0x1c2c4f3c5d916da)) (q (w 0x294c243470b8ca2 0x164c0f285ee961b 0x16a412881770ace 0x14a435986ff09ca) (w 0x170457a8b850bb2 0x26cc4c688d50552 0x2db65c88a0116ce 0x2dc62c785e50bb1))) (q (q (w 0x203c32d832911b9 0x1ff4402853916da 0x20244c6899b0fc2 0x2e9e1828af4970b) (w 0x77c0bb82db0395 0x139c3b2854106ee 0x202c2ad8593174e 0x1c4c3f08805170a)) (q (w 0x2e445008b671366 0x198c29086ff101a 0x14ac294869d0d66 0x128c24f8b710a3e) (w 0x263446a87fd100a 0x25cc26f8b911402 0xb6e40683db11ee 0x1ff4402815506ad)))) (q (q (q (w 0x3bc24343578fc2 0x11345c2c40116e3 0xe543d383bd023e 0x200c1ab848f094a) (w 0x137c35f898d1336 0x20341ed88f712e6 0x100c400817505b6 0x1a7437384a885b7)) (q (w 0x9bc14087f886af 0xa1c04685ab0456 0x1f1407a84888dcf 0x47c1de836f11da) (w 0x128421387a7089a 0x1afc4b984df05b6 0xf6c4c688f71336 0x200c4008175101a))) (q (q (w 0x169a08fc48f0806 0xe142a841758816 0xf5c5c442db8ae2 0x1ff440285c10a5a) (w 0x140c2c288f712e6 0x2ede20e8b709767 0x47c2478bb3101e 0x127c25184031006)) (q (w 0xc2a5d9c4a70f4e 0x5dc17485ef03ce 0x1f8440284d70532 0xeec011837e9773) (w 0x1414271837f877e 0x1ac43638bb902ea 0x149434e86b3136a 0x2bd42e085d90a4e))))) (q (q (q (q (w 0x181434b87fd100a 0x26cc4c688d50552 0x128c47b86bf16ce 0xe8c02f4505893e) (w 0x1e9c2478bb69773 0x14142964bb7894e 0x1ff440283d707b6 0x14b62e0849f0946)) (q (w 0x111c5d985051011 0x200c08f8bb7101e 0x2e9c2c945058806 0x20344778b6d0ab6) (w 0x170429684df0a0a 0x128c24f8bb7101e 0x200c3f087fd100a 0x235408f84470806))) (q (q (w 0x280447b8973131a 0x2e22282c7591722 0x47c282880d07b6 0x14fa08fc8f712e6) (w 0x2aba282c39b072a 0x2d8458d452d883a 0x1b9c2264aaf823e 0x6b41a58ae68dcf)) (q (w 0x177421581e904ae 0x20142f685f10bb2 0x1b221a5c8090fc2 0x1642978b5d070a) (w 0x171c32d405991ba 0x13ac02c834b0652 0x202440788011006 0x95c30c4059901a)))) (q (q (q (w 0x17640d6870f0ac6 0x243459885ed0be2 0x2d9c4d9898d11aa 0x177c0d583068697) (w 0x179c2b18177053a 0x139c13883b30a7e 0x1acc4da86ff0d8e 0x202c1a585c90b8e)) (q (w 0x1f843fe880500b2 0x2d8440084030762 0x266c3028697155e 0x26cc389898d11aa) (w 0x13641ea83d716ce 0x16608f88f712e6 0x26cc48683030be1 0x171c0d2434b96ce))) (q (q (w 0x201402c83310696 0x2abc40084030ffa 0xf5c4c6899b15ee 0x23dc4b984d907aa) (w 0x2d844068759023e 0xcfc22c4059823e 0x16408f8ba8834b 0x47e4b384da80b3)) (q (w 0x25d426d434b8be2 0xd9c22c44038612 0x20e041833f11ba 0x145a215c0150385) (w 0x76232dc51d06ba 0xb220ecc2cd05ea 0x3c416446c98bfe 0x1d6616a8b4a8e1f)))))) (q (q (q (q (q (w 0x2e8a4b3c26b0ba9 0x3dc3d387c5094e 0xe7c45b4aaf81e2 0x48a58dc4eb16ba) (w 0x92c166497992f2 0x2d2e2fb85ba9663 0xa025b6c07f00f5 0x2dd42f84b8980ea)) (q (w 0x2e9e16b85ee9747 0x2ea610b829d12a9 0x112a5d9c2d7118d 0xb3c2f84bb78662) (w 0xa7410b83069777 0x17c42e485c7162e 0x15942c74bbd8be6 0x2f0619f8b8e977f))) (q (q (w 0x12225e1c42108b9 0x2c0658080770716 0xc9a5e2c24704fd 0x2b525e3c4b1095a) (w 0x2b562a885570756 0x198e32686630399 0x2f26075841f090d 0xf6c5e5c8bb09b9)) (q (w 0x2f3e2f2853e979b 0x2c3607581611619 0x10041b78bcf0b4d 0x1e9c07584870912) (w 0x15c42a84bcf894e 0x10ec1d288b497a3 0x2f4e2ba8326916b 0xc2a5eac2d70611)))) (q (q (q (w 0xe1459a4bd785ae 0x2f660188060966b 0x198630886610395 0x2f6e4c682a90b4d) (w 0x2d225eec2450509 0x2b4a5a4c2f905f6 0x2702569c08d016a 0x10245db4bdf85ae)) (q (w 0x108c2de47638ec6 0xeac1d08482976f 0x2f8e1d2832697c3 0xb22596c48f1659) (w 0x1a6c2744be5848e 0x2d465a885b697cf 0x2fa627486530c21 0x2fae02081610269))) (q (q (w 0x14525f6cad51529 0x15e409b4bef8682 0x5643e2876d0082 0xdea2bcc13b0286) (w 0x10cc490437b8052 0x2fce1c08a9497e3 0x1d7e06980f50ebd 0xcc2258401091a)) (q (w 0x2fd61e583cd0652 0x19a25fbc1f103ad 0x2e3a334c21b0c96 0x1c41644bf98682) (w 0x1f14592876c97f7 0x5540a4815d0f4e 0xf4c5e54bfd968e 0x2fb61c38bec97ff))))) (q (q (q (q (w 0xce2600cbc70911 0x46226844b0022 0x2fc2601c33b171d 0x2340934bf18876) (w 0xc9c20a87c51656 0xcc40383ef0082 0x301e2d98602980b 0x24825e8c38317a1)) (q (w 0x2a4c4904c09883e 0x2cc5954a93870e 0xe0419381990822 0x201c5fc898b06ce) (w 0x20403d4c0b836a 0x303e2e085f0981b 0x2bda608c3c30905 0x2ff602c87ff17fa))) (q (q (w 0xcda473c8e709b5 0x142c32880130d52 0x14841f283e10b86 0x201440689a70dc6) (w 0x2a8440480590ffa 0x77c2a049a7931a 0x68c0bb855f0b22 0x17142ef850b0d66)) (q (w 0x14841f283e10b86 0x1ff4402880d0dc6 0x1cec39084e30fc2 0x1c4c4c68aa11202) (w 0x1aa20d1c80916ce 0xc7c25d46518ca2 0x84c10b86189827 0x149c0c4850a982b)))) (q (q (q (w 0x1f140698124982f 0x306e04d81269833 0x1f1260ec36f0799 0x5245a387a7164a) (w 0x2d1e0068338964b 0x20a60fc39f1549 0x2ccc2dd40838842 0x1f142e685790dee)) (q (w 0x2b405a8ba10f16 0x1a0c5958361011a 0x27c5a845798682 0x177a04fc53909d6) (w 0x249c2dd49899312 0x1232599c417124f 0x2332610c42301f2 0x16fc5dd48cd8706))) (q (q (w 0x29261f68a489777 0x16be34185af17dd 0x9da611c38d1315 0x2d43fc82951312) (w 0x2cac04686f70f8a 0xc8c23449898682 0x26c37b4c25863a 0x30a62ac859c984f)) (q (w 0x17c2615c33b0ec1 0x2eec2dd4c2d85ae 0x1acc39b4bbb8592 0x1d740708b4c985f) (w 0x2b6c26f4b4d81a6 0x147c60583d30b1e 0x30c61a08bef0a3a 0x28042a08b4506f5)))))))) (q (q (q (q (q (q (q (w 0x2d9c5c887650e26 0x1643fe880509c6 0xdee405880d0ab6 0x266c2278b4711f5) (w 0x8c0924765931a 0x23ee0e480dd0a86 0x26d434c88d70ec9 0x128c24f83e50d4a)) (q (w 0x118c1e484848ecb 0x17641e988e891af 0x2d162478c0891d3 0x1ffc5fe84951006) (w 0x30c44044b4780b2 0x202c278837b0ab6 0x127c02c87ff168e 0x2ff424a88030946))) (q (q (w 0x2d1e408880d101e 0x1fec2258aaf13f5 0x447d86990672 0x137c1f28765136a) (w 0x123c3f087fd100a 0x125440184a3093e 0x1bbc2ad805917fa 0x23dc4bd861f1202)) (q (w 0x202c1bd8b670e26 0x20345a388011526 0x127c24780590ffe 0x2ff424a88030946) (w 0x2a4a19cc811101e 0x1ffc5fe837b891e 0xdec401476580b2 0x1643ff8bfd092a)))) (q (q (q (w 0x302c2e088e891f7 0xd045f7851d0a3e 0x5d41a88a8a91d3 0x1cb426f85c10bb2) (w 0x24045b386ef0e76 0x2014474880909c6 0x200c251849f0ffa 0x202c4088bfd092a)) (q (w 0x23a602c87ff1002 0x1c2e2ec83510e15 0x27ee377873b09be 0x1b9e2ee8b850dcd) (w 0xc9c09280d315f1 0x14541e7852f0066 0x2e142254a8b900e 0x2fd41c08a8b0652))) (q (q (w 0x1d144b984df07a6 0x129c3d3848f0dce 0x1643ff84951006 0x27ec50389a11182) (w 0x128c2c285030b82 0x20143fe8bfd093e 0x204447d84f111d2 0x26d219cc80f0672)) (q (w 0x84284860b06a2 0x29ac09280990892 0x169c200848701a6 0xdbc2a3853f0bca) (w 0x2a8426f83d317ea 0x187c4bd87130e5a 0x23dc5b3898d0dde 0xce440484e31202))))) (q (q (q (q (w 0x123c3f087fd100a 0x125440184a3093e 0x202c02c87ff17fa 0x204447d84f111d2) (w 0x1bbc56c4339901e 0x151a224c80d1202 0x2f243e246e78392 0x123c25387a70672)) (q (w 0x2ff440884951006 0x5844d1844c91d3 0x23dc3b6897b0082 0x3ac02c87ff0892) (w 0x2c9c3fd44499006 0x57c3c5873f053e 0x16ac046822b0266 0x27ec4d08a07089a))) (q (q (w 0x1ff440285030b82 0x23a440084490b0a 0x12241c384870802 0x1ffc401848f01d6) (w 0x203c19c87c500b2 0x127c25184a70f4e 0x11264088bfd092a 0x2d9c389872d179d)) (q (w 0x12241c3880b09c6 0x123c25387a701d6 0x1ffc5fe84951006 0x1124404473f80b2) (w 0x203c19c87c50e7e 0x108c5b843399022 0x129c3d383390893 0x123c40884951006)))) (q (q (q (w 0xfcc455433997fa 0x180c5b787fa8e7f 0x10cc21e85491312 0x201c1b088f511c2) (w 0x1bec33f8937091e 0xd041e886f311aa 0x1fe41228b4c9023 0x49431986d70ff6)) (q (w 0x23ee167830a91d3 0x169c2df86031156 0xd9c5f784e10a92 0x2cac2008433064e) (w 0x23a43e280410162 0xe0c47180330f16 0x201c4c58bf9079e 0x203c19c8bfd091e))) (q (q (w 0x22ae02c87ff0682 0x201c40888e30f15 0x20461a083d10706 0x474237815f12d5) (w 0x204460280471406 0x281c4558bf906c2 0x1bec3778697126e 0x2ff424b87a7101a)) (q (w 0x200c02c87ff1002 0x23e447440478672 0xcc3e288e30f16 0x2fe41e780410706) (w 0x2b641e9876d1316 0x2034403804709be 0x1643ff88010682 0x2382023c3391006)))))) (q (q (q (q (q (w 0x14545fc881186ce 0xd04403804709e2 0x181c40080590ffe 0x1bc59540478672) (w 0x200402388ab80ee 0x452023c0590ffe 0x1e2c3ae807f02ca 0x1043e288e9024a)) (q (w 0xa545d6475d8066 0x61c14388e30f16 0x14342ef84451616 0x21437185210b7e) (w 0xca419d8327082a 0x1d741e683cf0706 0x1e9c19c848f100e 0x1643ff8bfd092e))) (q (q (w 0x23dc30f873b1012 0x137c1e9898d1542 0x24043778ad90eda 0x16944d34085901a) (w 0xdbc010847b057a 0xcc00483cd0c2e 0x1fec3e281250dee 0x21407680e701a6)) (q (w 0xf9435281a31016 0x4144c184df07a6 0x23dc5b386ef0c3e 0x1ff4402880d1202) (w 0x1e9c24884930fc2 0x1ffc4008bfd092e 0x203c023860700b2 0x1452023c3391006)))) (q (q (q (w 0x2e7c26f40859022 0x10460c875c888b 0x1a6400840418066 0x1041e746e3936a) (w 0x112c1e9876d0652 0x187c4bd84df15b2 0x203448088f70dde 0x123c02c87ff0c0e)) (q (w 0x2ff424b87a70672 0x200c40780470812 0x137c1f286e28083 0x240447b86ef12f6) (w 0x1643fe8805101a 0x1ffc5a28bfc808f 0x2b4c0cc46e380b2 0x107c2438b2b01a6))) (q (q (w 0x302c0da83d311e6 0x1b8c2788bef0a3a 0x1045fe848f0682 0x102371c0590ffe) (w 0xb5415d475d8eca 0xcc3af476d8392 0x1fec3b6803c8ebf 0x1f1407c81250132)) (q (w 0xca4314844f01ea 0xf941e786a506ae 0x2b643af83d30732 0x187c4bd898309be) (w 0x240447b8b670dde 0x121c0698607101a 0x1ff44028401080a 0x11c42f18bfd091e))))) (q (q (q (q (w 0x1643ff83390082 0x1d7440586e31002 0x170c1ba4629901e 0xe6419480470a2a) (w 0x1cec4bd84df0896 0x181c48088f70dde 0x140c19c8bfd0c52 0x1d7427886e31002)) (q (w 0x68c46d4375901e 0x1ffc3038a931016 0x1045fe848f00b2 0x10640783750672) (w 0x262a0d1c2990c31 0x2d2430183a70742 0x23845d085b5121e 0x181c403831d0646))) (q (q (w 0x1cfc2c943758682 0x180c2098559064e 0x24dc50085b10af2 0x137c37d86f50d2e) (w 0x201c1ba8c2307a6 0x200c24b87a7091e 0x104041880d17fa 0xce430380590ffe)) (q (w 0x15e65d788e086eb 0x308c1b083630b5d 0xdd42e68579063a 0x181c0418341100e) (w 0x1643ff83390082 0x177c2c6830c8107 0x25cc46a868f09be 0xdd647b898d1202)))) (q (q (q (w 0x181c40680831476 0x161c29f40838672 0x194c39b84e704b2 0x137c1f289b50d66) (w 0x11cc4b988d50e26 0x11c47b898d16ce 0x20c400809f1016 0x1ffc3fe88050a06)) (q (w 0x1042cf85e300b2 0x2ff440184910926 0x11e19c8607101a 0x1acc39b890304b1) (w 0x148445d84df07ca 0x181c40680471012 0x201440184930922 0x167c2f18bfd0ffa))) (q (q (w 0x120a023c3390082 0x20e1c0898f00ee 0x108c24388f90ebd 0x20c193833d079e) (w 0xce45fe848f100e 0x1643ff80470082 0x2ff42478b330107 0x27e49e80470082)) (q (w 0x27c2e6893d0105 0x1652041c0410672 0x24cc243409f95b6 0x123c3b284ed0846) (w 0x20c023804117fa 0x11e204844c8083 0x112a041c0e70261 0x125c59241318812))))))) (q (q (q (q (q (w 0x1643ff804117fa 0x166401804116be 0x5543d38b0d0335 0x2ff4247804100b2) (w 0x452020c04116be 0x265202cc2c900d6 0x92c164419b8b82 0x9fa2bcc0ed0673)) (q (w 0x19cc35245af8456 0x24458145b18466 0x1b8e33f82768c53 0x150230dc5c10c35) (w 0x171c58b46f5838a 0x36c23b47378b92 0x1d7627588e08e7f 0x56c3e380a30f19))) (q (q (w 0xbdc3d4475f8292 0x1d9624a84971052 0x25c23b6c49517bd 0x5243d487c70ebe) (w 0x26ea3afc13b02aa 0x1fee0af87e181ce 0x236a283c4a70a0d 0x1ffe26883dd0ebe)) (q (w 0x25ba402c29f0f19 0x1fe401f876f0ffe 0xb5c16488128fff 0x39c3d44807859e) (w 0x202609d81530266 0x107c23183c90919 0x20360ea82cc9017 0x137c4b784c71175)))) (q (q (q (w 0x25bc26383dd1012 0x1fe4058803f0ede 0x155a3ffc7ff1032 0xbac414480989d6) (w 0xaec0e282089023 0x23a631087f91177 0x204c16a820f01a6 0x1bc09b81610f52)) (q (w 0x136a479c76f0ffe 0x125c07988f30df6 0x4ec07a881b0986 0x1bc09b81610f52) (w 0x1d62479c76f0ffe 0x206c40984c3092e 0x5843d480f501e6 0x1dbc3ff806f026e))) (q (q (w 0x3d440d48f391e6 0x83c47448f98986 0xb5426d87590df6 0x1ea440d8813092e) (w 0x1ffc07380f501e6 0x1ea23acc8f901a6 0x23cc3ac80e702a2 0x1314058881882a3)) (q (w 0x23a62fa881a8eb3 0x4e4039848f092a 0x2394479c7ff02a2 0x131409a813b011a) (w 0x54409c80b11032 0x125c47448e58ffe 0x58426d87a9091e 0xfa44d0876f0dde))))) (q (w 0x181c4128707089e 0x206426288e51052 0x4e404680730162 0xca40a881350276) (w 0x204a472c7ff079e 0x16ec5dd85bf185a 0x8e982a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231586822),(8,846849518089057877544720253000),(32,1425502),(35,12618090912057635037206),(44,8117414171977224265882),(65,720663362091008142),(66,8855477612254001307846),(79,1589832797848731696),(92,423388948615282714),(129,1080983767806247005),(130,3514715),(131,103915862737067),(143,209463274078240),(152,12618090912057635037254),(168,100066229706806),(186,916177787583101432530488442964),(187,14905419600110310195234),(198,1324087979945549830),(199,1324114368224616454),(205,563013179366899744),(209,15089887043596184780834),(210,1040450275608510665),(229,1342104577746755594),(230,1342130966025822218),(236,76473192018134937227346074),(281,1378133375436881971),(282,34458075451054643992690728),(283,1378164162030895155),(300,13873626950668336824404),(312,846853145309238580850876645446),(339,12416630936),(340,3449203),(365,1085496717980950733),(397,14794739153262386675778),(402,15369707734),(411,12027664488512367419398),(412,133603280773274),(421,4612208487667383894048),(427,2515266406971510306941989988876316),(440,247615514018881117783834509318),(442,62128715661344),(445,129207314800733),(446,12175328513094859710474),(447,6775141880085588885621298107613254),(511,423370803921633306),(513,423388946534694944),(517,1522266157846528083),(518,1522279351986061395),(519,3813882065134348640283093646355903765662941218),(533,70124486732194071539032209),(540,86441664446133808216096785),(546,522474737688510496),(548,133605428519069),(597,193528073011232),(606,138553297944732),(607,423371354281492506),(626,194620672491619),(627,194621209362531),(628,194621209395299),(630,15705358563),(631,16242229475),(632,16242262243),(642,1630361895557636173),(643,563001634226176029),(657,104575551798932479471476767),(662,1094495670428696791),(666,128108541313192),(667,131957033337000),(692,14610325769466728251436),(693,2515288693821595256373964144181282),(694,13429788193594314162220),(700,133603280773277),(701,8892375592454766067885),(702,1135039063399416012),(703,1080994218401956012),(704,1135037413930401964),(705,1135039063399170220),(727,101167352037427),(728,2028448957264014187374941544284211),(729,16443400371),(741,13724936101522781667380),(745,134706416484532),(746,138554908508340),(752,932341891634348191),(762,120960977617055),(768,16443482301),(770,3539038),(773,1751936541212622854),(774,1666400589322010674),(775,1769950939722104838),(776,14315123789751604543522),(777,282280554242613596177798856738),(778,1823994135250550790),(779,1842008533760032774),(780,15089887040847405711394),(781,563013181514416184),(782,31133455732197912253710374),(783,3514655),(784,3547451),(785,309517654286876930768894509116),(786,3186959),(788,232749654376493142173167067150),(791,3186967),(793,86441664500191847218667534),(795,3514649),(796,3547417),(798,15637995687),(799,1288079525166702606),(802,232756606401022273084432007182),(803,963869287847886934),(804,972895730301067417),(805,14499591230488700059682),(806,14647165183078376472610),(807,14794739135668052885538),(808,12064621030353373036610),(809,3187043),(810,12617998506),(811,3186983),(813,127008761258150),(815,3350823),(816,247605539200120032794440384522),(817,262473513392650549699564290058),(819,3350827),(820,277328793864097631546246447120),(822,3186995),(825,3350835),(826,2892087),(828,3449143),(829,87421510402081),(831,3547447),(832,3383611),(833,1040450275608510671),(835,2842939),(836,116010826260658),(838,10551929453568162258970),(843,3547457),(844,3187015),(845,13097638698481107927106),(846,14647165200672710262850),(847,3285329),(848,3318091),(849,207261968826400),(850,15052993570294320398402),(851,4206317070399367184467),(853,1080949679992578107),(854,3318109),(855,1135020363647705166),(857,14942313105852063088706),(859,1418702609883824188),(862,138554908508345),(863,3514703),(866,43432789884945),(867,3187027),(868,1139532214310420634),(869,391851652568793113),(871,11437373169657520209951),(873,134706416525492),(874,6308986911),(875,1288059732078305294),(877,423369154989801494),(878,14430150809),(881,1950089428668301334),(883,13355924648406880313355),(884,47833453879327),(885,130307833053387),(886,963872580207853600),(890,1630397080600928354),(891,10551947470165694996502),(892,111225787617547597250273360),(894,232760233658150531925342208031),(897,1558314196654440474),(898,32039412254177977467748358),(899,391857152744226838),(901,7626473246915828823034744382521410),(903,986391685037965469),(904,3383659),(905,3416427),(906,3481963),(909,2271899778577775247328590166507564),(910,13466573562360965169186),(911,11585118278274758623261),(913,1441184320109936669),(914,360331405865566240),(915,2129908054257763068531062230843426),(917,309520072913306433269021466653),(918,3416435),(919,128657491894475),(923,2535590912581827826698625258684450),(924,1053945129088696474),(926,8389353504),(927,104575551798932480008347677),(928,2629726),(929,1044962121573015718),(932,1382641371768242182),(933,4280068011299847987225),(935,360305564456271894),(936,414381199000338458),(937,133605831188693),(938,1589839395187032124),(940,819742553490055222),(941,133605831123122),(942,73451099037217024275710150),(943,12214255649),(944,8634058125577939419334),(945,4243215059397970157647),(946,6973711533054328791094),(950,4612109406824099610656),(959,1026937277300465809),(1008,87971601817753),(1021,10671595673),(1023,100066229608502),(1026,100065759141942),(1027,6715416568234733183030),(1028,1094503917571096746),(1029,8080642292014457733263),(1030,1058448728716075162),(1032,1135007165749575709),(1107,1094495120471548102),(1108,13429788191944845393964),(1109,127008023109787),(1110,1504246261309063238),(1111,1504264403250921542),(1112,196819561537603),(1113,196819561537571),(1114,125359158403281),(1115,8707921672962785788108),(1116,113813011112078),(1117,94907170881870340119027738),(1118,1139544311555596466),(1119,3383655),(1120,3383583),(1121,2629919),(1122,11843233051280771596310),(1123,51681073430560),(1124,846779546229530781),(1125,103366643826839),(1126,1058459725644046478),(1127,932357836364963985),(1128,100617260548153),(1129,157783677075488),(1130,3449209),(1131,544759813907237043329574289551),(1132,1441214006923886609),(1133,6308888608),(1134,1094503917638443206),(1135,133605092802710),(1136,8855477612254001168582),(1137,1026940026482163865),(1138,936862534161653814),(1139,207264250822688),(1140,7707917351722048402252571647639606),(1141,522469239190650912),(1142,23622975519),(1143,206715971575911),(1144,3088743),(1145,819742551745208374),(1146,8412692695292820635790),(1147,3506270),(1149,175934544412704),(1150,17594266599438),(1151,3088695),(1152,3383390),(1154,522479686094962758),(1155,67962582286409492337299852447543574538),(1156,1080990364070625361),(1157,2028448957264014187371642338213922),(1158,7785398328),(1159,1040440377856114857),(1160,8486475169637500305608),(1161,3481959),(1162,1914086473058533414),(1163,1035928531555958934),(1164,7785340984),(1165,10738720910),(1166,133605831139506),(1167,63779258556510),(1168,1058466873409683663),(1169,8486475169637231820950),(1170,1094495670428688586),(1171,1099011914506920146),(1172,68916704768359992030445718),(1173,14631026783),(1174,133603012305049),(1175,34155991790795352554471462),(1176,8966158066798841749654),(1177,133605831098523),(1178,1035945575932575886),(1179,3547423),(1180,1058448728514674830),(1181,1094477526137757846),(1183,226505704210464),(1184,133603280773279),(1185,1058439931279917086),(1186,8043712770668483002454),(1187,1035927981598785678),(1188,8486434619096563007647),(1189,968374535870169230),(1190,170427993702438),(1191,101167351095319),(1192,108205613165563492789141574),(1193,123617277192007761833295906),(1194,1441220604195176496),(1195,37782916783065480691146781),(1196,118211527385238),(1197,51680804995104),(1198,123616539322239865447612450),(1199,2629947),(1200,7490080713748104462364),(1201,1044962122311065775),(1202,28411970586423007132172302),(1203,138554908508349),(1204,1139513522008596634),(1206,932341340871843994),(1208,87971601817750),(1209,3514721),(1210,2892097),(1211,3481935),(1212,28413151322158912619364374),(1213,3514711),(1214,119861130018911),(1215,3383643),(1216,134156727500883),(1217,3416379),(1218,2580767),(1219,86322065391674),(1221,1040449725382910154),(1222,3440734),(1223,1139531116141191322),(1224,117661569892447),(1225,3383607),(1226,63775701401632),(1227,2629943),(1228,1414228693312036890),(1229,3449175),(1230,2810143),(1231,28412966809694823701012506),(1232,3383639),(1234,2547999),(1236,2810191),(1237,117659958689849),(1238,1040432131183337622),(1239,1139536064883155144),(1240,2892119),(1241,3416445),(1242,14315123807345938333762),(1243,1135006073687965820),(1244,103366643802285),(1245,87971601793177),(1246,102815075917977),(1247,16309330098),(1248,423388946534629408),(1249,100615380738099),(1250,120411020517526),(1251,932341340804694166),(1252,118208238706842),(1253,1094504467595583658),(1254,120407261962390),(1255,3383631),(1256,2892111),(1257,3416411),(1258,2842967),(1259,1094503917571162290),(1260,968388282987126926),(1261,1085494517078286505),(1262,1040432130981970062),(1263,8929260079443331440723),(1264,138548934582331),(1265,1035930179346415677),(1266,1089973374874959933),(1267,13873572903074627633224),(1268,28411823012470417455759374),(1269,14362591327),(1270,126454441230431),(1271,8633787858466026315806),(1272,8929278060856559296542),(1273,8929278060856559296607),(1274,15369224287),(1275,16309330130),(1276,118761685950614),(1278,102816686727318),(1279,102816686727321),(1280,3481969),(1282,4612203994514123972682),(1283,3383667),(1284,3039553),(1285,716158662750707862),(1286,968361341596418201),(1287,1053962723422486682),(1288,70730241067212231190724751),(1289,103366643867802),(1290,4612208486565724749856),(1291,4612208486565456117789),(1292,68727261823005),(1293,37782916841616125345742908),(1294,3039543),(1295,6980091960),(1296,3088699),(1297,102816753819802),(1298,2213875032012842336282),(1299,247613398103517356855681695750),(1300,247607957051759260403119505414),(1301,206723823337528),(1302,206715904237624),(1303,102816283836477),(1304,119308287082633),(1305,1134993975368638494),(1306,468405151263408150),(1307,128655344148651),(1308,1445688469694529562),(1310,7600761188637400096823),(1311,133054732320863),(1312,113261912252470),(1313,138552290541663),(1314,14631419999),(1315,711652307833905182),(1316,1085492868750647503),(1317,11585073224686030372890),(1318,1711436585662636061),(1319,963853888912826423),(1320,206715971100697),(1321,116009215451290),(1322,120960976576539),(1323,1058466322848465038),(1324,14362984543),(1325,206715770167352),(1326,1139543212648317098),(1327,13825720415),(1328,129206240657503),(1329,1058448728581857422),(1330,86871619919896),(1331,100066162106422),(1332,100616052662426),(1333,423355959239458838),(1334,120410953302203),(1335,238048294404128),(1336,11678236767),(1337,2213861520664204410902),(1338,8412683686993852940441),(1339,12507342870528068485154),(1340,120960977617083),(1341,128653464518751),(1342,103915594293390),(1343,96218677321870),(1344,11585073225236054728730),(1345,14631157855),(1346,788222854663643278),(1347,1950091627960090666),(1348,126458467762271),(1350,7416487435123968778406),(1351,1396207697464320022),(1352,14020088508102268911676),(1353,129207382008015),(1354,14765744330),(1355,2515308503280075497729613917339700),(1356,1035946125889749142),(1357,972895730905194646),(1358,134702590918808),(1359,1094495120404332698),(1360,3449191),(1361,1040449725315760270),(1362,1026942225639637192),(1363,8412710711340798976150),(1364,936862535503962271),(1365,968388282987135177),(1366,118761685926043),(1368,120410952949902),(1369,118211594494102),(1370,120410617782426),(1371,120960977617047),(1372,101716906582168),(1373,1612350795918622790),(1374,2941275),(1375,990912328974811290),(1376,1914089222441615402),(1377,8560329705972183711912),(1378,932356186829086879),(1379,1035928531287408799),(1380,16616688732438838669006218255830958086),(1381,1094477526070509718),(1382,51681073496096),(1383,1094477526070542490),(1384,173180665520184),(1386,9298240006267967611082),(1387,119311374598343),(1388,1585329197549879313),(1390,76171182140359338062610634),(1391,1094495120471548054),(1392,12617996332616565317657),(1393,1094498968963555482),(1394,1058466322915647686),(1395,2271889873848535090615370251567138),(1396,3468402234617380421654),(1397,10551929440923711389721),(1398,1094498968359362743),(1399,133056142303399),(1400,101167352160406),(1401,2842911),(1402,68727195025464),(1403,6308986912),(1405,3948026620722459328591),(1406,68725584314442),(1407,127007620407462),(1408,1053963273782280396),(1409,232749654376493142173167042574),(1410,1441220603993653277),(1411,986391685037965471),(1412,7505387856700126030729720984199195),(1415,13356005721448725102666),(1416,109412682498185),(1417,109413823348873),(1418,118761685926047),(1420,856686849419560108616812060701),(1421,73450951463264434129682638),(1422,134702725243050),(1423,1878069771875745852),(1424,86441664356061815668711446),(1425,4169428083102393499680),(1428,68916704768358342830153928),(1429,1040449725517127830),(1430,120410079993883),(1431,9335146991469098057834),(1432,133603213525146),(1434,1139539913509396685),(1435,1139539913509298381),(1436,936862535235395729),(1437,716156463458951310),(1438,118761685434451),(1439,103366642786331),(1440,1099011914909311159),(1441,100615985512590),(1445,1139544311220289714),(1447,1292563883072307222),(1448,16376553698),(1449,282280555275775397087943393346),(1450,1657386792527921231),(1451,1085494518957400233),(1452,1585318751183118368),(1453,423386197420032025),(1454,1094504467595583690),(1456,62128715956303),(1457,3468397745861227175958),(1458,228704727564320),(1459,3407966),(1460,68725785231389),(1461,6308986905),(1462,7748434238013682426006),(1464,120960977617053),(1465,423371354281426970),(1466,3121246),(1467,563013732344250460),(1468,972895731106177177),(1469,8560329705974331457736),(1470,1139536064882999453),(1471,1855551773738893372),(1472,1589839395724034140),(1473,175925887434777),(1475,118761685926067),(1476,101167351947414),(1477,118761685827735),(1478,9298253513218558951634),(1479,14497276102),(1480,3473502),(1481,1094498968695120082),(1482,8486466158589753508040),(1483,118209849516210),(1484,1657386792527913040),(1485,1103484725191131290),(1486,1085494518957662409),(1489,563013731404709948),(1490,8966203116541158547657),(1491,1711436585663037499),(1492,1441220607819079721),(1493,76171292811814382176207058),(1496,1040450275608436886),(1497,563001634427633696),(1498,1139544311555875029),(1499,133605831172274),(1500,62871706699349633019265160),(1502,63144820480375838162978865977171083298),(1503,13577366650333038248013),(1504,127008090284233),(1505,133605160050838),(1506,1094477526137757862),(1507,1026942225773822109),(1509,51683221176352),(1510,508958441114034208),(1512,1085496717980852429),(1513,9335119983616638746824),(1514,1441220604195176480),(1515,1441220604195110944),(1516,515044718053547159299254501512),(1517,522480785271013458),(1518,102816619479190),(1520,130306826453197),(1521,1026942225304133832),(1522,1094478076094898330),(1523,282282369181081207639739269186),(1524,282282369181081190045405478946),(1525,932332544577454225),(1526,9298240006267967594703),(1527,1044962122311327951),(1528,1058466323519676623),(1529,120960977592525),(1531,130304611565739),(1532,127008090284239),(1533,103366643630231),(1535,114905274089504),(1536,8412701696994047139994),(1537,118761685901513),(1539,9335115471769533120691),(1542,7859258829188887683222),(1543,1711436585595797564),(1544,8117553796213345214663),(1545,995415378108162204),(1546,15089945614031377539106),(1547,1612345298024587305),(1549,86441664482175249685929998),(1550,114363101986891),(1551,1026942225639629000),(1552,133605361270971),(1553,70730683825120790760251596),(1554,14564376781),(1555,86441553801713007995387935),(1556,1085495067505197165),(1557,70730204196260227071967433),(1559,13761721485134651785282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x303c403c151100d 0x1bc44d988e9104e 0x137c039807111e6 0x54409a813b0272) (w 0x23e647283d30ffe 0x1ffc0a887590271 0x10241c3881a8eb3 0x16ec28a882709e2)) (q (w 0x147c2df882107a2 0x177c2ee8b230652 0x235414f8707089a 0x1bcc3c688191342) (w 0x1cc03880b10dde 0x181c41284df0146 0x23941e988f91052 0x4d409d8139011a))) (q (q (w 0x1c1e3ac87ff02a2 0x2094472c3db11b5 0x1d6409a813b0c0e 0x1ffc0a88707102e) (w 0x186c47488268e0f 0x136c37889b3053e 0x1c1c41488f3100e 0x28c03980710f1a)) (q (w 0x54409a813b0272 0x100a0a8c7590ffe 0x37430b4403853e 0xa6417283088c37) (w 0xb4414b83088e0f 0xb2c13082cc852f 0x1ffe40f81848eb3 0xb2a403c5c10b4d)))) (q (q (q (w 0x10cc49348e981e2 0x1d863b0843b087a 0x11a405384211655 0xc8c3b048f388de) (w 0x1d42479c8f30ec3 0x10cc2db48f9892e 0x8941044903887a 0x24f60ea82ca924f)) (q (w 0x2092481c4eb1205 0x87c104496b8c0e 0x3d4051813892df 0x1c1601187049313) (w 0x268e1058a370419 0x145a4d3c2250415 0x5443e349fb8326 0x28de30388289407))) (q (q (w 0x112a51dc045079d 0xe224eac47b13aa 0x155c545c5530742 0x11ac18f846c955f) (w 0x966617825888d7 0x11b617b80ed0229 0x14842ef88f10a19 0x1a408d48f1853e)) (q (w 0x6d40ce4ad3822e 0x2d742758adc95b7 0x2be60c9820495bb 0x44c08a81f7005d) (w 0x3642678124805f 0x2c3619e83269617 0x18740c389a314e1 0x1bc23183290792))))) (q (q (q (q (w 0x24ac2408a5f13d6 0xab45308a7b09c6 0x238c53282950462 0x27ac4958a5f0702) (w 0x29e43e4461d93ea 0x24ac240847f0c3a 0x24cc3ee447f8992 0x298428184ed08fe)) (q (w 0x11fe264892b0902 0x27ac23f88ab0fad 0x27aa23fc4c914be 0x1e92240ca5f1156) (w 0x2a9c608461d82a6 0x1bc246493388c6 0xc9c2088933162f 0x27d44f58a5f1256))) (q (q (w 0x116445a8ab69647 0x297c4998b230786 0x27ac4fa83270822 0x297c1f783f31256) (w 0xfce037848487df 0x27ac22e8b171255 0x138c51989049267 0x24cc21d8482920b)) (q (w 0x24ce4fa892b064e 0x297c49988cf14e1 0xfbc52f89eb1556 0x83c28f859c9267) (w 0x1a043a68a4c9557 0x7142dd82bb0b7e 0x29c2526c55509de 0x107c4994a718086)))) (q (q (q (w 0x2862499c9eb1256 0x1f7c5198281050e 0x1f745338607156f 0x11742de87a508fe) (w 0x107c037807501de 0xf3c530834109da 0x24ac49989eb07de 0x26bc2434b2394be)) (q (w 0x28cc14a8a18964b 0x1e9422e80b314ce 0x29942438bc70876 0xc9c57187dd0dba) (w 0xd0453084ed0702 0xcec5918b250fbe 0x24cc1f7841f079e 0x27d449589eb14be))) (q (q (w 0x16ec0bd85d49433 0x145428d84f10332 0x2c9e39d8a509647 0x286652f8a711431) (w 0x297c1f78a71079d 0x2cce05989ea94e3 0x27ac52f833b14e1 0x11fc5998a6694e3)) (q (w 0x2d164f5845908c6 0x22fc39d88d114b5 0x2ed44f985210a12 0x296e4f5850309da) (w 0x299c52d83410fad 0x1bc03a845d08fe 0x10442438b450652 0x27d45388327135e)))))) (q (q (q (q (q (w 0x24cc1c08a6113d6 0x28643ed8a5f1256 0x16f448287dc94b7 0x1e92482c41f00ea) (w 0x123c5e38a1b05d6 0x241457189f3090e 0x27b42768327083e 0x27d419483410676)) (q (w 0x24ac1c0836f13d6 0x296c3ef855b14be 0x298453d8a190fb6 0x16f43ee49059266) (w 0x107c2318071140a 0xdbc4f5850309da 0x24cc5308a7b1256 0x296c3ef8a190fb6))) (q (q (w 0xd9c5914a05920a 0x214278876111e6 0x2fe42318b3300e2 0x27d41e78043083e) (w 0x1d864958a5f13d6 0x24143b08a0513d9 0x24cc5308a1914b6 0xb243e443ef87de)) (q (w 0x1f740cd82cf05ae 0x13b43ef8b450b7a 0x11644718a6502b2 0xfbc3b589f513d6) (w 0x299c14a80710796 0x238c53284631666 0x297c4fa89eb08b2 0xfce1f9892a8ec3)))) (q (q (q (w 0x22d41f98b45090d 0x118c281892b0ec2 0x1d864fa89eb08b2 0xe041e588b507e5) (w 0x27d422c84630ec2 0xfce4958a5f13d6 0x299a3b0c4831255 0x28cc395819b11a2)) (q (w 0x16f417087dd13e6 0x1f7c07c80750f92 0x54c247850309da 0xfcc19d8bc70f4a) (w 0x27d449589eb14be 0x1d8424683ef0ed6 0x27ac1f9892b08aa 0x1cac58b845c8e57))) (q (q (w 0x285a395c9eb1256 0x2ccc5338a33052a 0x1d4c3d2845d0fba 0x1f7c2478bc70876) (w 0x29940ac850309da 0xcec1c083270dba 0xfcc495872b13ea 0xfbc3b58a5f13d6)) (q (w 0x1f7455b8a668ec3 0x1e9422e875b08fe 0x121c077806f00ea 0xc9c28184ed0ec2) (w 0x1cac4fa833b0702 0x297c4f583f31256 0xfc61f883ca87e7 0x24ac4f5841f07e5))))) (q (q (q (q (w 0x24ac20f89ea87e7 0x2b9445a84588e57 0x29342a847619242 0x10ec170832717c2) (w 0x3e403a845d0f92 0xcec5e387a500de 0x248424680d30ec2 0x1f7c1f98a610e56)) (q (w 0x24ac52f89eb13ea 0x193435843f38a06 0x121c23f8aac8d63 0x11fe49589eb0906) (w 0x118c0c38329125d 0x299453380ad0506 0x2364143829f0522 0x8642ca87290d2e))) (q (q (w 0x1f6c1f4852102ba 0xfbc3b589eb0c0e 0x2d2a1f7c72b07e6 0xd9c5f784f100e2) (w 0x2ccc533847f135e 0x27d459586830ec2 0x297c1f787d70682 0x2121f9c92b13d6)) (q (w 0xe042788327173a 0x1f5c1a089f514c2 0x104420e8a5f07de 0xfca23fc92b13d6) (w 0xfce49589eb083e 0x299c3a382950dc5 0x29940468b330bb2 0x11fc4718b2b1466)))) (q (q (q (w 0x147428f8187171e 0x27d43ee84f10a2a 0x27ac1f787d70682 0x24ac1c08a6107e6) (w 0x16fc59343f394be 0x1c413b85bb1326 0xa541b3851b030e 0x299421d8a67064e)) (q (w 0x238c243808d1666 0x10744538b2b168a 0x24ac4fa838107e6 0x297c1f787d70682) (w 0x22d455f43f393d6 0x262c49589f5171e 0x120452f89eb0682 0xfbe1f787d707e6))) (q (q (w 0x147428f81871469 0x1c42dd43f38a2a 0x120621d848688ff 0xc9a1f7c4c907dd) (w 0x1a0e55a84818902 0x1b8e231845d06b6 0x71416a8a390615 0x4ec105820d041e)) (q (w 0x1cae1478a728e53 0xfba3b0c26105fd 0x2fec09c48d98162 0x122421a8be291e7) (w 0x76a482c359091a 0x251c0ce892b82f2 0x1cbc1e7492f9346 0xf3a499cac50e5f))))))) (q (q (q (q (q (q (w 0x158c2f749299252 0x27ae55883ee935f 0xfbc4e6c0b11399 0x2a624f6ca59148a) (w 0x10742de49f3883e 0x131c4f5885093eb 0x121a4f5ca45098a 0x290c51f8a3d178e)) (q (w 0x131c42b8a45164a 0x107c231845d06b6 0xfbc4f5812b025a 0x291426284c710a2) (w 0xd6c24049eb93da 0x27b620f86e28903 0x2c4231848108b9 0x27ac20e8857156a))) (q (q (w 0x13142638851148a 0x3d41f7448187de 0x120624089eb948a 0x291442b89eb13d9) (w 0xfbc2408a41016a 0x120626284c710a2 0x2d0a4f5c1970505 0xfbc24089ed808a)) (q (w 0xb5c164882e940b 0x16842a34a19859e 0x7541b785f110d6 0xb34246848f038a) (w 0x20bc38889b314f2 0xc24118868f0d22 0xfca2d0ca190e56 0xb24278892f067a)))) (q (q (q (w 0x123424385ff070e 0x293c2d08871164a 0x206404681350276 0x1cc0388867140a) (w 0x11409c80a30f2a 0x131443783ef0902 0x293c50c8a1487e7 0x16fc2fb848f10e2)) (q (w 0x28c1f985bb090e 0x131440c807100e6 0x11409a813b0272 0x2ac450283ef0902) (w 0x3d41f78481008a 0x89443d43f387de 0x3143cb816b11e2 0x1d44a382090502))) (q (q (w 0x118c19488ab1512 0x1ca40c3807708ba 0x1ecc0798831026e 0xfcc262886301ce) (w 0x11409c80d30986 0x2f622d0c3ef0902 0xaac0b5832302fe 0x6440628b1308de)) (q (w 0x2b44525472b8502 0x1e5c43e887b052a 0x153447185bd0b3a 0x24bc56d83830a9e) (w 0x7140fe872b1036 0x34c09b87290b42 0x2a2403a80f31062 0xf0c07387b31156))))) (q (q (q (q (w 0x1dc22e84630676 0x1204022813910ea 0x130c1f9886307de 0xfd443d472b898a) (w 0x2aa409b816b11e2 0x1cac56289450652 0x1204022813901ce 0x130c3cb84c507de)) (q (w 0x2e6443d48f187e6 0x1a142ac85971402 0x21f42778a4b0aa2 0xf4c079883101a6) (w 0x2cbc21e85d48b2f 0x14e40bd85970b76 0x11440d892f033a 0x2b141a08aa901e6))) (q (q (w 0x23c22cbc07700ea 0x7142cb8281018a 0x117439485a1030e 0x39c03a80770f66) (w 0x3cc41880d3026e 0x251443180450272 0x13141f7872b158a 0x2c424084c307e6)) (q (w 0x131426183f310c6 0x6d40cc43f387de 0x200a0ccc5150a3a 0x15422cbc4c307e6) (w 0x14722d0c55717ee 0xfcc40046858682 0x24141e64729898a 0x2734394472b87a2)))) (q (q (q (w 0x2a0a478c3ef0b2e 0xfce1f783f301ea 0xcde1878651066d 0x9ca328c72d0b55) (w 0x236409c49058462 0x220a1f9c3f307de 0x236627d84fd17de 0xd0455189291655)) (q (w 0x10cc22988f49253 0x25161b78546925f 0x1182502c3410a35 0x9ca50cc36706ba) (w 0x160a50dc68f1326 0x17042ed4a3583f2 0x117419f86829473 0x202c2cb468388c6))) (q (q (w 0x1204478812d0256 0x30aa095c3ef07e6 0x1ca2096c31d12b2 0x1cc09c412b8256) (w 0x76416443ef81ea 0xfce038827e83b3 0x1cc2dd44818506 0x1ca62df89948b2f)) (q (w 0x16a2405c0f30271 0xe842ab48f189c6 0xcc41df49598aa6 0x28fe04d844c947b) (w 0x20ec3ed80d70f79 0x290e25384da9483 0xef2522c5730aa5 0x28d41654a4b87b6)))))) (q (q (q (q (q (w 0x181251ac9590aa6 0x1992526c2d7150e 0xb32527c1cb0c2a 0x3d44dd4a5981ee) (w 0x1f544dc81849377 0x297e3ea818494b7 0x1af2530c1cf0309 0x812532c5b90eb6)) (q (w 0x28c4054a67833a 0x29c647385dc9017 0x29a2539c65b0685 0x146a53dc28500ea) (w 0x1472541c36b06be 0x13ac28b4a8789d6 0x2a8e13282c69513 0x812554c0770b75))) (q (q (w 0x1472556c1b70362 0xbd432a4ab78652 0x8340e889a2957f 0x7442bb8552958b) (w 0x73c53e82ca95a3 0x2a8e12f8aa294fb 0x2c4e1ee83e910b9 0x2c5e24a84970f81)) (q (w 0x14d2591c52517cd 0x36c47c4b279432 0x2cce38084e691f3 0x27225a1c3730775) (w 0x108454c4b4581ce 0x272607989c8968f 0x91414282010599 0x107c5088ab09693)))) (q (q (q (w 0x21fa508c1d501ee 0x2ac658b87b3094e 0x17143fb87271131 0x205a58bc4f50b82) (w 0x138c4104b4b8662 0x2abe0ea8aae969b 0x26025afc1d50aad 0x13f45bd49818b7e)) (q (w 0x283a190c4fb0642 0x1e41644a5394a6 0xce25b7c0f9091a 0x286c1834b7b9552) (w 0x88c10f8a5e9437 0x2e660e88a44970b 0x13721fec32307f9 0x76c5564b9d87b6))) (q (q (w 0x14842c84b9f82f2 0x2eb600b80ca9743 0xeee22589a90775 0xef2474c2f711d1) (w 0x13341b988f70d7e 0x2ebe01982089353 0x11e25ddc3730fa1 0xfe41934bc986e6)) (q (w 0x2f3e078848687f3 0x1db25ecc1d10f89 0x12543e8476d8256 0xd9c1ad88dc97bf) (w 0x2e444bb88ae97c3 0x2d743e8836f099a 0x1f545c68575166a 0x16825f1c4eb1206))))) (q (q (q (q (w 0x64c3e24be78326 0x268422547c594be 0x1e9424e85ed0e9a 0x1dc3e8897d0232) (w 0x9ac20087cf0846 0x1b45a885bf0baa 0xeb42ba87df171a 0xe0c5ae85590756)) (q (w 0x2fd627587d50646 0x297c2988be70a2d 0x155c56e81f10496 0x17625f3c4eb16ba) (w 0x1e9428f871f1442 0x5e40f781191586 0x1f2411581d7020e 0x297c298859c820f))) (q (q (w 0x15340838b99170a 0x7be0c3894c820f 0x14c43ab85170cfe 0x29142ac8a5f0bda) (w 0x8ac24a81070aa6 0x4643d241078f8e 0x160c4ab81fb03f2 0x2b0a0fdc7df0ab2)) (q (w 0x1c7e0bc81d10a6e 0x64c28b81bb0415 0x272c38f8a5f03ae 0x1d43e4810703f6) (w 0xf241e1824b0492 0x25f43ef8be706de 0x174422185cd0fa2 0x106c2db89210b7e)))) (q (q (q (w 0x2fd419387530eb6 0x13ac3ea8341067a 0x291c2ed41078652 0x24045f1873b019e) (w 0xca423884cd0712 0x16dc2df81070f9a 0x1a0c3e841fb89d6 0x7041a187db03f6)) (q (w 0x196c28f8531037e 0x297c0eb81930a2e 0x7ee08384eb0faa 0xe2430383231719) (w 0xd741a1871f0d06 0x7ec0bc81d11586 0x1d403580710f8e 0x1f5403c82430492))) (q (q (w 0x297a0fdc10709d6 0xab44a143c397b2 0x108c45b41fb83f6 0x16f42108343063a) (w 0x41c275854d03f6 0x110e211838883f7 0x2e3413185770f89 0x196c22185b70b7a)) (q (w 0x154c08387d5063e 0x110e27581fb12b2 0x1d403886830685 0xc9c3ad8107082e) (w 0x1f540fd89590886 0x7ec4ac838909d6 0x2f9a0fdc10709d6 0x104c5da85b70ba2)))))))) (q (q (q (q (q (q (q (w 0x110e27583230eb6 0x10842218bd31719 0x7ec5ae84eb0faa 0x1e22221c1070686) (w 0x1cc03680cf0e96 0x168412585bd0802 0x6c40ca81930f8e 0x2d740f885cf14be)) (q (w 0x1d5e2df84eb0aae 0x1e243a582810f8d 0x1e4039806d019e 0x1d5c5c686bd0802) (w 0x1f3c4c88b510b7e 0xd6c19f835f0cb6 0x1f540fd8443063e 0xc9a083c10709d6))) (q (q (w 0x2b720fdc5710a5e 0x173c0fd8537063a 0x153452f8b510ba2 0x14740da87d503e2) (w 0xcfe08388dd09d6 0x11d2221c66d0c21 0xa442ed474b892a 0x25f43a586df11aa)) (q (w 0x1f1c21184210fa2 0x1f7c20080730502 0x98c13385cf171a 0x1f545a885bf0ba2) (w 0x41c46e851f09d6 0xf0c19f8b5d06de 0x2374275851d036a 0x90c3ad433f820e)))) (q (q (q (w 0x1f5452281fb14be 0x41c46e851d036a 0x7ee275833f0aa6 0x15dc5c6831f0eb9) (w 0x1f5403c824314be 0x41c46e851d036a 0x7ec275833f0aa6 0x297c2bb85d48787)) (q (w 0x5fc2e785828aef 0xf0c2dc875b0aee 0xcfc2a9895903f6 0x41c46e851d036a) (w 0xe1c1e6410789d6 0x56c147895a83f7 0x138c48a8b90867f 0x15de0578a7a8787))) (q (q (w 0x16f236fc7210b1d 0x1ac41be474b89da 0x71401982028d63 0x41e08387dc8407) (w 0x1d5e0dd81b50415 0xe3618e838d1171 0x13ec27681930309 0x123c2438ab08ebb)) (q (w 0x1ad633386b48f8b 0x1daa45cc35f0035 0x148a48ac14902ba 0x134c51f4523899e) (w 0x11e26580469287 0x2c624abc1d112dd 0x135421c496f899a 0x18ce26786328873))))) (q (q (q (q (w 0x23da4bec4d31835 0x27dc5c649918992 0x28fe1898b529443 0x293a3b1c4cd0ec5) (w 0x3d45294a4582de 0x275626589d4948f 0x1c9a39bc4f70e6d 0x13441dd472789ea)) (q (w 0x293e2e18b168777 0x1bf2483c4d3120d 0x131457046fd89aa 0x4c6265813094a7) (w 0x2e72525c4c71495 0x92c5bd4a7b898e 0x2b762638b609587 0x100a570c4cd15f5))) (q (q (w 0x114499440382b6 0x2bee16a88c69267 0xf20f8c1f10afd 0x16e258bc0030c4e) (w 0x121a58cc75b0baa 0xd0c46e4b53891e 0x2dee0f4890a96c3 0x1caa5c2c4e30a15)) (q (w 0x144456d4b8d870e 0x21841ee87848a23 0x1da41ee87ae973b 0xcc0c3820a97a7) (w 0xa0403c8a9897b3 0x2184198889897c7 0x2fd60738a6897cf 0x2bc5fbc2490509)))) (q (q (q (w 0x30161c6834697fb 0x196c29b49339266 0x2e245344c098a2e 0x10c1e74c0b815e) (w 0x306605481329823 0x4da0ebc1d70aa5 0x25642c14c1b815e 0x148444945838aa6)) (q (w 0x29ce539851c9857 0x2bc4e380af1711 0x30b60cb84809713 0x30be43785c110e1) (w 0x33a618c3730a8d 0x206040807b0866 0x177a619c1d50ca9 0x10dc22e48e791ce))) (q (q (w 0x30d60e88204886f 0x18261bc3a10b01 0x18f41e74c398086 0x2b4140463d8416) (w 0x30f61238a649877 0x22422d3c4090b4d 0x30fe0c2888d0b82 0x612620c4fb0309)) (q (w 0x17044504c438472 0x193c3454c459146 0x311e29085da8d17 0x185a624c41d0b6d) (w 0x23c30b40d581aa 0x313607884889897 0x9fa627cc150d49 0xd6c5524c51848a)))))) (q (q (q (q (q (w 0xa12629c45d08c6 0x154a62ac19700de 0x123262bc58303ea 0x65c13f4c5986de) (w 0x2d4e2008b5298b7 0xa0414181951885 0x317e5ba8c0e98bb 0x260623b89810be1)) (q (w 0x23dc48081050e9a 0x318e19887cc98c3 0x27aa207c331081d 0x8c413a4c65816a) (w 0x2a8c5568c4098cf 0x6fc1f98c5c9547 0xb2262ec1950a2e 0x2e6c5a04c6985e2))) (q (q (w 0x31ae42b81849737 0x21da636c0d70f65 0x3846364c6f89c6 0x61c0e2820498db) (w 0x26c048879498e3 0x31d60958af698e7 0x54e0a9814f0ecd 0x31de06d80e10f49)) (q (w 0x206263cc0d90f55 0x31ce639878d0126 0x150a63dc8830309 0x10743714c7d86de) (w 0xd741b388a68dc7 0xd641b088a686bb 0xc9c220847e914f 0x121c55a86e306ba)))) (q (q (q (w 0x1354322435d883a 0x135604d827688ff 0x19162dd843d0d79 0xc2263fc3f50b39) (w 0x315a640c28f0282 0xa0262bc5530b32 0x165a641c2490b2e 0xb425c459780e2)) (q (w 0x224a642c1150222 0xefc1de833106e6 0x256e148895a9127 0x2e1a643c2470b75) (w 0x5fc55c4b8780f2 0x14ec2a8886a9573 0x14ee1b784e10ab2 0x4ec0a48ac70f9d))) (q (q (w 0x17642e084e8958f 0x322630887270ca6 0xf3431e854d18fd 0x18f61fa80430412) (w 0x16fc6178b41105d 0x235418485db05ae 0x4ac302898d0d2e 0x524645c60710e2)) (q (w 0x32361508c0b0f9e 0x8ac2df85b9185d 0x19fc46a894d0bb6 0x4ac3038605131a) (w 0x323409d8c8a991f 0xa740c28c8f1032 0x219c0cf85270342 0x11409b4c8b9732))))) (q (q (q (q (w 0x17245f44c8d8152 0x30cc4174be98b82 0x21c4647c2cf05ae 0x79c5f44c918c0e) (w 0x17ba5f4c5f10be6 0x1a5c5c14c9383ce 0x322c2ef87950e8e 0x322e6488527053a)) (q (w 0x2e0a64ac49f0d65 0x2bd45914b83853e 0xf5c34d4b238bbe 0x18f42e0885109d2) (w 0x8440f387770bde 0xa641828c8911b6 0x2fa4251849f1646 0x2d9c4c689b311aa))) (q (q (w 0x1fac43288431916 0x200464888710256 0x13844358607041e 0x302c3e7463d90da) (w 0xa1c4d5813b0292 0x181434b83070616 0x21b4435812b1922 0x8dc50d463d8c7a)) (q (w 0x8ac1278b188d37 0x254a34dca1b0d36 0x2b1c4d5495385ca 0x200250dc3070616) (w 0x178c304463d8c7a 0x2fa631e85851647 0x1e544288c8d0f9d 0xf6c4d5813b0292)))) (q (q (q (w 0x1654183830b1706 0x2e443028a010d2e 0x4ac31e85211817 0x11d420384e89913) (w 0x218c329869d0922 0x22a41c387170e32 0x14ec0f488510aa2 0xf941f083db0ab2)) (q (w 0x280408285950b22 0x21944218b9111ee 0x101e095886b09c2 0x1ddc29dc03f1235) (w 0x4ec0a4815d0f9e 0x16441f08b7a8e2f 0x75447447198b2a 0x2fa42038c889153))) (q (q (w 0x4ca203c63d0a42 0x2fa60748b7b97f6 0x29ba203c4071001 0x322609586050e2e) (w 0x170c1f283e10d49 0x263446a88ef11b6 0x305438084e90256 0x210c6448299060a)) (q (w 0x101c40087eb10ca 0x23542ef44e98c7a 0x322e0958a1e9913 0x101c29084e90602) (w 0xf845df44078c7a 0x160c0fc865489d3 0x20042c1c1d50aa6 0x2efe0398aec8c7b))))))) (q (q (q (q (q (q (w 0x325e4178c8d9276 0x31f264cc5850c11 0x10c10483cd038a 0x23bc2168af698fb) (w 0xc3412b829d0e32 0x219442187171816 0x235430286970fd6 0x14842ca83e5131a)) (q (w 0x2004477cb911402 0x31f44284c0b8256 0x236c1e9858b07b6 0x86440087770e2e) (w 0x2e4438a8c0b041e 0x1ec2605c12b080e 0x5240aa87cf17d2 0xc1c18682cf0276))) (q (q (w 0x326e4aa882f18fb 0xb5c5eb87171435 0x20ba50dc60710e2 0xa7c3ca8a1b13fe) (w 0x21c464d82871356 0x1c5c4004a1b8c0e 0x327e16b8309193b 0x15642f58bff0b39)) (q (w 0x128c3934bff8256 0x160418e8b949943 0xf4c1ee859d10a2 0x2ffc2a1836f11b6) (w 0x149c326866b0436 0x7140e78c8b0a3e 0xc2416781e50caa 0x1fac43287170e0e)))) (q (q (q (w 0x2e4438a85390a06 0x1a5c64f882f041e 0x181c438812b0c0a 0x26f43e74b9590da) (w 0x1e5409d8149193f 0x2002651cb830612 0x181434b8a1b172a 0x101c605886d0256)) (q (w 0x8d45264b958a06 0x86a652c53d03ce 0x5dc33586b307ce 0x8ac52681df0c9a) (w 0x171c25185b909be 0x32942f785f30b7e 0x26cc47b897309c2 0xc0414e829116ce))) (q (q (w 0x26ac64b83050532 0x1a5c50d8b95050e 0x181c09588710c0a 0x21944218c0b10da) (w 0x21bc28184e10fd6 0x2f5a10dc40709c6 0x1c5c5634305993a 0x128c24f86a4880f)) (q (w 0xfce1f989ea8cd7 0x286e1438c2d1355 0x3252563ca6504fd 0x4ac3a04b958946) (w 0x20bc182c3051817 0x30bc2e0869a992b 0x65c2f788191356 0x315c1028559030e))))) (q (q (q (q (w 0x21a427081d50aa6 0x1c04339886b0bc6 0x3254156821b09ca 0x1a6e34889b31002) (w 0x21ac34d8c8f1001 0x52464f87948d37 0x1e5262bc13b02b6 0xa6c40c8c8f93fe)) (q (w 0xb941748619051a 0x219464d82870616 0x325434d8c570fd6 0xa6e10d84e50e02) (w 0xc2234dcc911001 0x21a440087171436 0x325610d8c0b05ae 0x81418481971355))) (q (q (w 0x315c40081d51922 0x302c64a882f0c7a 0x21ac2f1886909c2 0xa6e14d820f0436) (w 0x13840cb8249158d 0x240231ec21b10d2 0x24ac1024ac78256 0x26ac184492b9812)) (q (w 0x30bc40087170c7a 0x316c4d5463d8bc6 0x324638b8309050e 0x200264ac3510bb1) (w 0x14f4526822b1922 0xa6c10d88690bde 0x20bc16b863d0256 0xa6e0958b751816)))) (q (q (q (w 0x65c604817918b9 0xa1c4ff89aa8a7b 0x315c5c183090f2a 0x323a31ec29b1816) (w 0x27fe14389ab053e 0xb2262ec53113f5 0x191c647c0ed047e 0x138432a81cf18ba)) (q (w 0x2c8c400821b10d2 0x18f416782eb0f62 0x6fc1f9429b8536 0xfce4b181971812) (w 0x181c10d886909c2 0x2c8e605830c8c7b 0x21c438b863d1356 0x3c0c74c978536))) (q (q (w 0x32964a68275193f 0x8b4184868f1326 0x325c10b8c1505a2 0x219427287010cbe) (w 0x181c436821b0fd6 0x18f44d588190e2e 0x2cca32fc29b10e2 0xb440c38c15120a)) (q (w 0x1a3c10783091256 0x2634480895b0cf2 0x20644d5865f0a72 0x1fac43287170c7a) (w 0x4ac10d886909c2 0xa6c438860710da 0x176231ec801105e 0x200232fc7190b86)))))) (q (q (q (q (q (w 0x195c64f4701992e 0x1c66308894d04ea 0x24ae2ef858d11b5 0x2b1c39d8c570256) (w 0x86c434853d1356 0x200431e886709c2 0x21c4303886d0e02 0x1d5c604421b8536)) (q (w 0x4ac477429b8a2e 0x14f62c283f310d2 0x256a31ec0ed0591 0x206438b87018256) (w 0x203229ec8010a7a 0x153c1e6486780de 0xfa43bb804313ba 0x10c0fd48ef87a6))) (q (q (w 0x110e22182329667 0x23be1ed88ef10a1 0xb3c14388cb1275 0x232e123830b061a) (w 0x23542ee85bf0b2d 0x2f14143830d0d26 0x13b427881971596 0x29e2565cc570a7a)) (q (w 0x10c4d14c978846 0x2144653c197193f 0x20041f4877707b6 0x25160e289449953) (w 0x21c20ecc06f03b1 0x232c4d54305860a 0x109c57b48cb861a 0x5dc2eb86b317b6)))) (q (q (q (w 0x95c169829d0cbe 0xc2c18683e107ca 0x21944218c9d127e 0x1c84347821b0fd6) (w 0xb4c2b5465f8e76 0xa6414e84070616 0x16441f085df1356 0x13ac43485210b2a)) (q (w 0x1fac432865f10de 0x1cec390868f0a7a 0x326409585e3158e 0x27fc63e440790d6) (w 0x2b1c3478407105e 0xc3465489aa880f 0x2b1c3478c9d127e 0x101c29e853909da))) (q (q (w 0x91c0ec456b8256 0xa1c4d5893b1596 0x1a3c64c856b18fa 0x101c29c84f1158e) (w 0xfc09a41d98a7a 0x184432b818e880f 0x2414168800f0a7b 0x1b6c34b867f0612)) (q (w 0x24aa2b5c2310c0a 0xfcc4d5898d11aa 0x4ac40087170b0a 0x2394428465783b2) (w 0x142c0c3820b0086 0x83c10d8b911226 0x1c5c09582190eee 0x197e29081d91002))))) (q (q (q (q (w 0x1dde2908c890d25 0x195c32fc65f10d1 0x206447788da8caf 0x84c3f588650ad6) (w 0x7644008717042e 0x286c275886f0a06 0x4ac32b865f1002 0x1ddc651456b90d6)) (q (w 0x64c0c888691356 0xb3c17a82f10c8e 0x20bc0ea8655040a 0x20041078c990ad6) (w 0x1ec22b5c86b03b2 0x125425388630892 0x1484645465f891e 0x200438b892a8eef))) (q (q (w 0x4ac4c688d503b2 0x26ac1248c909033 0x181434b88190602 0x13c40ec88010256) (w 0x15ac29c865709da 0x15ae37a865483b3 0xa1c4d581971789 0x1bd638a85408caf)) (q (w 0x21c440cc12b1765 0x76443687170c0e 0x24ae095860491df 0x20bc38b8c0b1195) (w 0x2c7c34848cb91de 0xa74174844291df 0x326c18587070b52 0x2d9c4ad868f0e5a)))) (q (q (q (w 0x21b430383048887 0x2002182c82f03b2 0x240422148cb9196 0x4ac10d87eb10ca) (w 0xc1462b82ad10e2 0x181c4658c2f10de 0x16ba182c1d910da 0x1e52221c197050e)) (q (w 0x2e0c14389ab125a 0x4ac480868f0612 0x181c438882f05ae 0x16be0ec886d0e2e) (w 0x5d40d381e714ed 0x127c38383090bde 0x1a3c3a6872d092a 0x30bc4808b6718be))) (q (q (w 0x219438b85af10de 0xc14095821b0fd6 0x181c438882f05ae 0x5d640081d910da) (w 0x34c07c8c6110c5 0x4ac125880d0cbe 0x764436860710e2 0x13b464645af82ea)) (q (w 0xc2414386571356 0x4ac2d789010d1e 0x16be400817518ae 0x21b42d7869b10d5) (w 0x28ac5ff465783b2 0x4ac480873b0bce 0x195c5c887150ad6 0x86c2d782cf0602))))))))) (q (q (q (q (q (q (q (q (w 0x83c30388710256 0x21b40ba8c57060a 0x2f3c3d8456b83b2 0x1254253840110c6) (w 0x86c5ed8c5f091e 0x21bc61781750256 0x21b430388710ad6 0xc04486417583b2)) (q (w 0xc142b58c2f02ea 0x76443686070256 0xb344a2848882eb 0x86e079880c83b3) (w 0xc160cb80af17b9 0x7142b5c2450599 0x195e06e860a8b5f 0x2b322b4c64d0ad1))) (q (q (w 0x2552326c4c90292 0xe0c2aa465f841e 0xe142aa469b8ae2 0x5c19347178ae2) (w 0x1fae06989c68f2b 0x2602041c0a30105 0x82a400c9b313a6 0x25c305482f8066)) (q (w 0x81e0e282069197 0x1cfa49dc3e1189d 0x195c3084945892e 0xc1e347830692b7) (w 0x5dc27285c50b51 0x8c23d44e58dfe 0x260663987ce8dff 0x266424a80e11001)))) (q (q (q (w 0x7d42aa499981c2 0xfdc1fc41f583d6 0x26ae015806287f3 0x15b24ffc4e30b59) (w 0x1c4c2a3456d8e3a 0x9fa38ec4e316ce 0x2eda50dc26104ca 0x6442404a2b8492)) (q (w 0x1efc2e087c094ef 0x2c7e14887a89597 0x17725dbc749046d 0x2ffe39d83090bd2) (w 0xb2416681ed05fd 0xc31d80e49817 0xc3c189845081cb 0x61c10580408c77))) (q (q (w 0x2eda617c20f0066 0x8541864bb782e2 0x1a3262bc28d189f 0xbb25a7c09b169e) (w 0x1a2e12982ed8d16 0x184263ec4950be1 0xec0724c8d8512 0x2f4c26f4c918072)) (q (w 0x129c5ce84de9933 0x6a64cc4db1932 0xf6c3c04c9b86d6 0x2ba2589cb130eea) (w 0xf744294ae981b2 0x2e8e24a8ba2993b 0x2012651c21d0411 0x2543c448058522))))) (q (q (q (q (w 0x82a654c44718e6 0x612655c2210322 0x2ba2656c2270452 0xa443b74ae9892e) (w 0x15362a686ea995f 0x27e1ed809f14f5 0x228a375cbdf0fbd 0x21ea5efc7bd05d6)) (q (w 0x1a92658c7bd01b2 0x12fa252c4a50942 0x13d42ec4cb38456 0xb4c0bb4cb589f2) (w 0x32de3598299053a 0x68e25281a30611 0x2b363e382911599 0x32e6431809b1035))) (q (q (w 0x26aa585c61f1615 0xe4c23c49ab844e 0x124c5b38bcb13a6 0x32f601581169977) (w 0x61265fc9530cd5 0x1cf4414426384c6 0x330e07088129983 0x44a17dc2fb1979)) (q (w 0x28265ec4ad0112 0x8f461d46318c62 0x91431e4cc58542 0x331e11884be8c7b) (w 0x33260aa815d0ed1 0x177a665c3d709b1 0x8430a4ccd8522 0xbcc1778a5e999f)))) (q (q (q (w 0x216c2ad885c99a3 0x3356148881699a7 0x236a3ffc2910ffd 0x5543d74cd787ae) (w 0x2bee0aa8afa99b3 0x1fcc443884b1215 0x227c24a88789217 0xbf40fb811299b7)) (q (w 0x25be24b896e83ef 0x337606f837908f5 0x1eaa0f5c1eb0309 0x4924b7c83912de) (w 0x311c41d4cdf81ae 0x51c3b44c47906e 0x18cc3ef4ce1827e 0x18743b54ce3907e))) (q (q (w 0x56c3cf461d99c2 0x5240ad878899c3 0x339e444818499cb 0x612674c3311129) (w 0x5643b44ceb8ef6 0x1ef20a9c1530f0e 0x17ca676c79f029e 0x1682677c86119a6)) (q (w 0x10b412c4cf1870e 0x338e671887e99e7 0x21fa67ac51308c5 0x11ba67bc83f01c2) (w 0xc8c2374cf986d2 0x217c1ee878299f7 0x228c57a88a099fb 0x2145e088e099ff)))))) (q (q (q (q (q (w 0x2366281834111b2 0x11ba28ac4fd0a29 0x238622e846306b6 0x174a5e0c521143d) (w 0x1b7a21bc6d3086e 0x247c56e89010bca 0x33ca2e9c3db0a42 0x247c39d83e107ca)) (q (w 0x148448088db15ee 0x1b7e0528af08da7 0x228444d8c4511e1 0x2c8437b87b295e3) (w 0x34062ad8b7699e7 0x340e5ce84a717a5 0x34163b483e90f79 0x29a2683ca9110f5))) (q (q (w 0x13f41ae4d0981ea 0x342e1778c8e86bb 0x28f2654c26d1951 0x13345a14a3d89a2) (w 0x251626189449687 0x3372041c15f0105 0x8e45cd44cf899e 0x2d662638b589737)) (q (w 0x1c6a330c16f0cc1 0x13dc2b4471b89ee 0x134e269899e8ad3 0x25e22b6c4f70ad9) (w 0x132c44944c98992 0x224e0b88ac88997 0x32624bcc4c315d1 0x32d412c44c5898a)))) (q (q (q (w 0x2666261899884b3 0x332a4cfc4eb0b6d 0x13345e444c7898e 0x130e2618ba2899b) (w 0x141a4bcc13f12f1 0x1344207450782aa 0x13461ee83bc881f 0x22521fec31f07f9)) (q (w 0x4c44214ac995e2 0x1da2574c30f109a 0x1f5a578c779092e 0xcc443b4ba398c6) (w 0xf7e1ef8a3c9793 0xf0a631c63b1085 0x326644f889917ce 0x17cc2f784a71595))) (q (q (w 0x229464c88709997 0x20fc5b487aa9933 0x142c009833699bb 0x142e06b82b8866f) (w 0x6941934d0d85c2 0x1f0466f87de834b 0x9145cb4cdf907e 0x34460a38ad89a1f)) (q (w 0x2fea689c3291575 0x56c3c74d1580de 0x2e6e5cd8b189a2f 0x29a268cc2d71705) (w 0x30141e74d1b82c2 0x34643cf4d1d8086 0x2cea68cc8a31076 0x47c63e4b3b807e))))) (q (q (q (q (w 0x1e4142411f892a 0x347e17b863c98fb 0x2fa2690c03f02d5 0x2d8c43b4be985ee) (w 0xbea691c8370fae 0x5940644d2596fa 0xbe40c24d2780fe 0x34a65be82fb022a)) (q (w 0x34ae03f8015002e 0x34b607a80e70205 0xf9424886251369 0x236c57b8ad9007a) (w 0x189648086ef11ca 0x186446381e91741 0xa6421686a5182a 0x22cc5e0891f053a))) (q (q (w 0x2a8439085211162 0x240439d8cb5131a 0x18940048d2283d3 0x20dc3eb88770c66) (w 0xf841f281e9108e 0x1cec46d8af7196a 0x189647b861f1202 0x2bdc1f083e503d1)) (q (w 0x104c2dd41e991b6 0x84c1f281a29163 0x231c46d8af70d1e 0x1ee40cf81a39202) (w 0xb3c17b82f5030a 0x220c1228a1318d2 0x7a43f788471102 0x8ac5b689e29743)))) (q (q (q (w 0x49401083ff0576 0x2643cd86570c2e 0x26d435287d70126 0x2342008427138e) (w 0xf3c194844f0896 0xf9448488590086 0x25ec31083d307c2 0x236c57b88e50c3e)) (q (w 0x1fbc0ba88f70c0a 0x2db641b8881108e 0x2842d1829f1219 0x8451f862f07fe) (w 0x124431f847b136a 0x21dc691800101c6 0x20dc44088470c4a 0x23dc082861f15ee))) (q (q (w 0x1f5c46d83e507c2 0x420f8b248003 0xf341e7836f0676 0x242442c8043138e) (w 0x220c46d88e507a6 0x9b45b680b3088e 0x1043048ba103d2 0x2860ea856a8003)) (q (w 0x25fc1e786ef0955 0xdbc4ea847b0652 0x125c57b44ab926a 0x7a443b87b90ad7) (w 0x189600080f901da 0x277c317c539165d 0x216402184ab1a3a 0x236c47283d31212))))))) (q (q (q (q (q (q (w 0x1dc03a80d310ee 0x1040f488690002 0x85c0d144ab8c12 0x3bc3dc89e315f6) (w 0x211c3f780010956 0x18940f488371102 0x2e5c14383748347 0x600080750346)) (q (w 0x68e0aa81490f49 0x121a0f4c1490f99 0x349452f44ab8966 0x118423381490faa) (w 0x61c0c8850d0652 0x2b40d189150276 0x5243eb462599ca 0x242617b8a1290d3))) (q (q (w 0x5400b83251a51 0x2f041438d27019a 0x1894141432580fe 0x29a467280a50dbe) (w 0xa1c5e046258276 0x263455083250c4a 0x2940d189150a42 0x21a409d8a6919ca)) (q (w 0x4ec020860914d2 0x28c406443258002 0xfc0a98625819a 0x2fd413e81370322) (w 0xa1c03a806f00d2 0x4192813b1782 0x2fd43dc41538082 0x409d815302aa)))) (q (q (q (w 0x275607681a282a7 0x1bc43488d11781 0x4192815300ea 0xfc58988da82a7) (w 0x1040578139138e 0x22ee31088ba864b 0x54c1928d2d15ed 0x335c1f3803c864b)) (q (w 0x185c00186a50c4e 0xb4c39340038012 0xa7c5c18297143e 0xc3201ec9010d1e) (w 0x1441f388c7196e 0x9f2028c9010d1e 0xa7c0c8879f014a 0xbd43268ce7050e))) (q (q (w 0x284c12282cf05e2 0x54c3ed80410c12 0xa1c00a8d268c4f 0xb3c17c864d19ce) (w 0x1fc0b282fb022a 0xf4028879f0f02 0x2d8c31f8491011a 0x212c3f9887b0206)) (q (w 0x123c47b861f110e 0xbee57b88db0732 0xcc2718b090249 0x21741c383cf1136) (w 0x228422583290662 0x100420f842310da 0xbec54a848706de 0x2bdc46d848f07a6))))) (q (q (q (q (w 0x1c4c47b897b0c3e 0xbee41d8b670e5a 0x1b744718c03064d 0x182431382fa8c7f) (w 0x54c19287db112a 0x3e40818af685f7 0x18bc450462781da 0x217423d84091a3a)) (q (w 0x21b400180390046 0x29ac443884b0fe6 0xf4c082887b1976 0xe47b861f024a) (w 0xf3431f80c71771 0xc61d8a9908ba 0x1443cf878102ca 0xf4c092803d0066))) (q (q (w 0x2bdc46d861f0922 0x21ec07d88f71976 0x2224443884b0fe6 0x1d406983250fb6) (w 0x1bc03b86271076 0x1824020889505f6 0x24667400382a6 0x77c09280c782ee)) (q (w 0x2dcc30f8299053a 0x23dc5358afb0c9a 0xc07787bd05aa 0x212c3f986271076) (w 0x54c19287db110e 0x1f6a001c2fb01a6 0x5540a487bd17ea 0xe0a980030276)))) (q (q (q (w 0x306207dc2d30c31 0x5cc2d6415382be 0x1a9430b82fb82e2 0x11c0988099065e) (w 0x17142d843258812 0x112c5ed85ad069a 0x229444c84e30812 0x12442498cdb10e2)) (q (w 0x236c39e8ae9196a 0x235447b897b15ee 0x27fa313c98d0552 0x181c313462f8812) (w 0xc050826d055a 0x79418446278082 0x22944278a4f061a 0x287c486868f0926))) (q (q (w 0x21c64808af70e7a 0x1d0418482cf1425 0x189e3138d0f050e 0x75427686071735) (w 0x1043a0c247059a 0x16c2313c0030c4e 0x127c2ec85a90a4a 0x21fa2d8c5c10e0e)) (q (w 0x14142d889df8c0e 0x2114156826d15ee 0xaa446a84e310e6 0x1c4c480868f131a) (w 0x28443c887716ce 0x189c001887d0082 0x16c43a088028b63 0x20fa2d8c0030c4e)))))) (q (q (q (q (q (w 0xa7462746278c0e 0x124424980509007 0x1fdc427878519c6 0x236c30f888f107e) (w 0x14647b873d15ee 0x5bc0b883ff0fc9 0x27b4021805093c7 0x4c41948be7079e)) (q (w 0x1cf44bd83d3114a 0x1040ba88f711b6 0x27fe00186070b62 0x15ea518c73d107d) (w 0x18fc0c28b27044a 0x1b7c5f18a7700a2 0x21c43d1828702a6 0x22443fb884f007a))) (q (q (w 0x12442498ab11132 0x2cc5188af70e7a 0x18fe30380028af7 0x1044ff80030af6) (w 0x181c518457b8b62 0x26ac4db48918006 0xa8415181650066 0x54c140805119c6)) (q (w 0xf4c01e87a3014a 0x187c24884931562 0x236c44c87f7109e 0x92439e88f715ee) (w 0x15ec44880030c0e 0x79c393403d8b62 0x2ecc38385d90bde 0x1a3c24f85c105ae)))) (q (q (q (w 0xe64480874d0e76 0x8122bdc8db15ee 0x15ea448c2230322 0xc4ef87ed108a) (w 0xf4418887d10ee 0xd3428649df8b62 0xa1c496879693ff 0x240434783091706)) (q (w 0x20c4303887f05ae 0xc2d8803d13be 0x16c65f3844a807b 0x17642f7851f1851) (w 0x22742d7854293bf 0x83c4ef85c10bca 0xf4c39d874d0e26 0x236c4808b67118e))) (q (q (w 0xc244836f15ee 0x16be01e8a13059e 0x16bc509c48f15ed 0x123c38981d88b5f) (w 0x2bdc5b3824509c6 0x16bc44c88a5113e 0x28402041d9807a 0x17041a541d983b2)) (q (w 0x76631f81d88697 0x254c30c8c93118d 0x2f6c0b983150cd6 0x32d424383510802) (w 0x123c14c829d0bb2 0x236c57a873b0e9a 0x16be2e0890115ee 0x2e5231fc0790d11))))) (q (q (q (q (w 0x8140bb818713fe 0xdbc2a181c5038e 0x122414e85e50bae 0xf4c383830913be) (w 0x1d345508713091e 0x236c107868f0e76 0x24044c68b6715ee 0x1fd444e82d71766)) (q (w 0x20f444b888b109a 0xa742b645e58b5e 0x171415781c70612 0x2f6c2d685470a7e) (w 0x121c244840106de 0xaa4389848f0732 0x2bdc46d84e30d1e 0x227c480898d16ce))) (q (q (w 0x22643fb88a5107e 0x1dc22f2c5850bca 0x1e54693468987ba 0xe1c67e80730832) (w 0x121c24487a1050e 0x123c3df8b830612 0x2bdc46d8b690d1e 0x20f416b888d1202)) (q (w 0x179427782db0b5e 0x107c2d881748b5f 0x121c2448401070e 0x23dc57b897b091e) (w 0x76402085e50b5e 0x33a0ecc003007a 0x762067c35b06be 0x121a0ecc0030c0e)))) (q (q (q (w 0x284c01e81d90846 0x76652483ca807b 0x3b42d7cab115ed 0x347464c45b1807a) (w 0x236c39e805107a6 0x9f40c385af01ce 0x1d40208871050e 0x14601e85b100de)) (q (w 0x21f443f857b1061 0x9f642287ed10ee 0x1442d7c287172d 0xf403a827d10e2) (w 0x17044ef40518b62 0x82411a803319be 0x83c0d381c503be 0x231c5b9830904a2))) (q (q (w 0xf4c65a89e1097e 0x1a3c39d874d0c3e 0x240447b8cdd11b6 0x9b407a80ef0082) (w 0xc02880f901a6 0x332c43f4051807a 0xdbc2ac82cf08f2 0x7542ab85530caa)) (q (w 0x1bc44bf89b30082 0x3b455884db0dde 0xf402884ef01a6 0x1bfa13ec03d01f2) (w 0x226445283250812 0xc9639e849115d2 0x21f443f857b130d 0x494192884510ee)))))))) (q (q (q (q (q (q (q (w 0xe6465a80e70dd6 0x25ec08282a91562 0x2bdc46d873b0c3e 0x278c48088f7131a) (w 0x8d2192c17501a6 0x23444ca423583be 0x21fc41885c105ae 0x9f4192457b90fa)) (q (w 0x16bc4384325807a 0x15ec01e832500ea 0x9f401e807500de 0x15ee14e8668864b) (w 0xc2402681df04a2 0x340c5b988c7097e 0x123c65a892113c2 0x236c66e868f0e76))) (q (q (w 0x3bc4f1890115ee 0x9f419280d300ee 0xf4001858500a2 0x9f664e877880a3) (w 0x146001860700a1 0xc9603a80770b79 0x16be2768051007a 0x23ac2d8c3d30b39)) (q (w 0x310429a821f0ae6 0x99c35e8191063e 0xa0414285bf050e 0x1bc03b83250b76) (w 0x16bc020860700ea 0xf6001803d00a2 0x1460ae815b0ecd 0x29a22d7ca3317b5)))) (q (q (q (w 0xb5c26145e58276 0x1f743ef87c91466 0x4ec68446f18fa2 0x1e562718c308dff) (w 0x16ba438c7530971 0x10040a487dd13e2 0x284122890900f6 0x339403f80a510d2)) (q (w 0x181c37845af8346 0x1042f285af0292 0x1672378c003007a 0x12e418e83a50a6a) (w 0xbf401581f90226 0x106c0c882a1190a 0x92403d82850502 0x1fc37886070e82))) (q (q (w 0x24540d18225014a 0xf409d85e519ca 0x332217ec0030082 0x1bc0738137007e) (w 0xe4c39345e58276 0x17242e384d90e06 0x243450f86ef13a6 0xe4e24a890116ce)) (q (w 0xe4a378c043124d 0x1f0c3ef8a5f03ba 0xa840a487d10f96 0xa141408191050e) (w 0x21a403a806f0c0e 0xbf406985e519ca 0x7760018041007a 0x16ba17ec1490fa9))))) (q (q (q (q (w 0x1040ee86ff0e82 0xf3a1c9c003007a 0x32822d7c04307ea 0x101462f85ef03c6) (w 0x16ac16b8a4d0532 0x28cc3ef890d0bb2 0x1d3439d87c30f96 0x78e4c682a91202)) (q (w 0x5d44ef83f51531 0x28cc3ef81e305ae 0x89403d822b0956 0x1d3439d807f014a) (w 0x5243e487dd1202 0x10467289150346 0x1bfc43483930006 0x1f320f1c03d03ba))) (q (q (w 0x112c19483310b5e 0x78c200841f02ea 0x21a40a4898d1336 0x1bfc0018041122a) (w 0x1ea0f1c03d03ba 0x1fc0f184230492 0x1bfc0d18ce5014a 0x68c077803d03ba)) (q (w 0xf601e81dd0dfe 0x7764c182d71331 0x243a0f1c0b30dc5 0x6dc5304393848e) (w 0x22c22d7c20b041a 0x92448e45cd8b9a 0x1bfe05989f28bcb 0x237a042c5150109)))) (q (q (q (w 0x107c53c45158166 0x1836200860c8e83 0x2882458cca91301 0x237e27688d18842) (w 0x2342484cb870b79 0x2dea3a9c4ed0ea6 0x2ac59d48d181ee 0x249e0588bc2923b)) (q (w 0x26063c081570f3d 0x261e17585c11429 0x4ac10782090081 0x277e68388789333) (w 0x1f624f1c12b1599 0x27c63e887cd15c2 0x11de09580e108ed 0x100a4f9c0370f09))) (q (q (w 0x27fe095878905ae 0x1dd2509c2d713c5 0x5743bc477582ba 0x293e0a487d0943f) (w 0x2a42534c1490fb1 0x1d342a184cd0566 0x23dc4808715020a 0xace095855b1722)) (q (w 0x277a3cec15b0f39 0x2ac4b849df85ae 0x318253bc13b1a2e 0x2312548c12b1966) (w 0x23160958c810122 0x2b3618e831f0971 0x2ba62638561147d 0x2c6c27583ab10e1)))))) (q (q (q (q (q (w 0x2c9e1da852290e3 0xdcc0568b3d15f9 0x1f343ec89ff1426 0x2cf60708a9093ff) (w 0x17ca4ffc2d713fe 0x26cc4b985c715d2 0x2d9c47b89f10986 0x4ac3ec87d30b3e)) (q (w 0x7a416b844715d3 0xb5c59e848f13fe 0x1a1c15d49ff891e 0x2552343c0e108ee) (w 0xcd40f385090bae 0x17cc26383710e36 0x26cc4b98aa10b8e 0x26342618afd0d2e))) (q (q (w 0x1f5c3028b6711ee 0x1f4c3e587c30f9a 0xcd609582d70d0e 0x15442aa84e1038a) (w 0x12e41c883ab073e 0x21c44888401086a 0x161424789ff0a72 0x31d21b8c927159a)) (q (w 0x123c1b88687949e 0x2c9c6714371924e 0x2d9c5e5893713a6 0x1f7c43f82ad0c0a) (w 0x218424781490256 0xdc438dc9270fbe 0x27fe16b8cee86e3 0xaca593c2d71521)))) (q (q (q (w 0x249c3ed87d906e6 0x123c5b389b313fe 0x692159c12b06e2 0x38459341a593ee) (w 0x277a159c48f0566 0xdc424782b316ea 0x11dc4f842b38256 0x3464055892293bf)) (q (w 0x1ac2491c2ad0fb6 0x131c39b46b18fd2 0x27da4ffc7ef13ef 0x1ac44ff85211166) (w 0x244420084750622 0x159c2e484f701c6 0x248c5d4812b0aca 0x2a442f985f101c2))) (q (q (w 0x26cc4e986050d2e 0x2a8447b897316ce 0x21c416b812b131a 0x14e41b8848f159a) (w 0x62413b40e38566 0xcb41bf45658526 0x2c6c0bb88770d42 0xf642ac85670b92)) (q (w 0x2ef42f985f10632 0x1a5c4d986bf1752 0x123c3028b6711ee 0x1fb443988450a72) (w 0x21ec09582d710a6 0x1c6c07183710566 0xace16b8ae881c7 0x2ac09980d3164d))))) (q (q (q (q (w 0x7a463a431982be 0x38415943718632 0xdc42238319164e 0x11bc43884bd091e) (w 0xace0718acd0876 0x11bc15987fb0d0d 0x10ec56684bd091e 0x7745b242b381c6)) (q (w 0x123c3fd87cd03d2 0x1fec23743198256 0x28fc19a43718876 0x25cc27c85c7098e) (w 0x4ac2cf88f70986 0x13840e2844705ae 0x14e42c285510aaa 0x2d9c0ee87da866b))) (q (q (w 0xcd439e88690ba6 0x123c18c83710256 0x11bc1cf83ab0722 0x293c57b41dd8876) (w 0x11bc46f81dd0ff6 0x12e456684bd091e 0x4ac15980e30876 0x214c1ed887a83bb)) (q (w 0x5243fd87de8567 0x12f4247846f15ee 0x774071843b159a 0x1cfc3dd40e38256) (w 0x2d9c4e9812b15c2 0x23467941dd8256 0x133420087d908ba 0x2d9c4e98c7703ba)))) (q (q (q (w 0x77609588f70c3e 0x38a18ccb6b0f25 0x2f3443d43358c0e 0x214c4a287ae86e3) (w 0x7760d181dc86ff 0x4ac3d781e90ad5 0xdc442941dd83ba 0x123c19a81a303ba)) (q (w 0x24220eec12b124e 0x277c20081a509da 0x123c0958b6713a6 0x249c07184b5096e) (w 0x293c5e641a583ba 0xcd40d2885310f6 0x696095848f124e 0x77603f80a70195))) (q (q (w 0x12ea1b8c5fb1635 0x2c6c27583ab176a 0x11be18e8c1287b3 0x12d63e683db0fb5) (w 0x31d225cc2990c21 0x2b743de44bb891e 0x23dc082873f06fe 0x5543d9437f8256)) (q (w 0x2444200837f098f 0x123c303837108de 0x69607181a50976 0xdfe5be892705f9) (w 0x2454672801703b9 0x6941bf813b124e 0x1ef20d2c0e30976 0x336456e837f82aa))))))) (q (q (w 0xcd4247812b15ee 0x338456e831888df 0x222218cc12b15ee 0xc64471885715ba) (w 0x12dc19a81a5091e 0xc32071c0e308de 0xf6c67041a5900a 0xcd609580408633)) (w 0x12ea120c24114c1 0x24743b8446f8276 0x345c0a4815d0f92 0x2b3c0e31462)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8855473083907778002976),(1,131956831871070),(8,846849518089057877544720253000),(23,66498447071048940483936400),(30,15436537950),(32,1425502),(35,1540294300586926102),(40,10201727009),(44,8117414171977224265882),(64,64382089098023535004270728),(65,87421711753358),(66,1080990919330308294),(79,4169432585602442068000),(80,1058448729051619482),(92,423388948615282714),(99,2028404384168011874736454016098319),(103,7416487435122425118868),(106,123615100178952994481725446),(113,8966113035201688485947),(114,222849156487367541195838406662),(125,123616354679162591376637986),(129,1080983767806247005),(130,3514715),(131,1058472916629209118),(143,4612208487667316785184),(149,95),(150,8634058129426230091926),(152,1540294300586926150),(168,12215115830),(169,824246153520562329),(186,1753174),(187,14905419600110310195234),(198,1324087979945549830),(199,1324114368224616454),(204,1040455772025569454),(205,563013179366899744),(209,10604478497),(210,1441251946517626912),(229,1342104577746755594),(230,1342130966025822218),(235,8707921672960638042284),(236,8892357580805170086086),(238,7969961801733878521992),(241,8966144560948835704986),(244,113260301500449),(245,1026919682966642856),(247,170435509936178),(248,1080994218401956011),(250,129206173704365),(251,5111711970866114490478215791067284),(253,1058466322915647630),(257,792729752825061391),(259,792729752825872427),(269,1058448728716075167),(281,1378133375436881971),(282,282280554095039643588458012712),(283,1378164162030895155),(288,73450656099157882273357992),(300,930968390449340089580170838082),(305,1103507265045233832),(312,846853145309238580850876645446),(318,981897978128842833),(331,1441184319908610073),(333,8855477611151066710158),(339,12416630936),(340,3449203),(345,1080983771161509969),(365,1085496717980950733),(374,2515266397298923014271456770277404),(381,203417369329699),(382,15369224225),(386,1040434330542137503),(387,226503422312496),(396,1080947478889095201),(397,14794739153262386675778),(400,127008962691278),(402,16309305499),(410,174),(411,487301631484064890391735115939970007236679),(412,133603280773274),(415,51680737886233),(421,4612203984067756523552),(427,2515266406971510306941989988876316),(430,1094502817254269082),(440,76473524266718039000170702),(442,62128715661344),(445,129207314800733),(446,12175328513094859710474),(447,131951865233441),(454,1053962173465305230),(457,8966158060200966676649),(477,3210102807980673679430),(481,4243233078744483151910),(492,5132051339615880605609152222970012),(495,100949475365900790123339790),(503,120410684514446),(504,1085481323207401670),(505,1080990919330029743),(508,1085492868750647441),(510,117112015798416),(511,423370803921633306),(513,51683221012505),(515,788217906391629969),(517,1522266157846528083),(518,1522279351986061395),(519,465561775529117575924014466722377843097634),(533,70124486732194071539032209),(539,1103514964042612886),(540,10551893412126692425745),(545,1040432130981044275),(546,522474737688510496),(548,133605428519069),(565,14564376728),(566,9335043396030130528404),(567,1810593),(571,12765561280206010277919),(575,23879015370781403396653070),(576,12349530278),(594,15052993575241854238749),(597,1139531116342124698),(602,1080977170870444062),(604,14315123792500383612962),(605,1810464),(606,138553297944732),(607,423371354281492506),(609,68727262109756),(610,106394770212927811797835808),(611,119857237147681),(612,3394561215127013769238),(613,827014676888993628745944915982),(614,12765628834750780792858),(615,12765628834200420605963),(616,12322848423038628798478),(617,3210048751038095417370),(618,11437373169657520111647),(626,67133518563449852033142546417290903586),(627,194621209362531),(628,1657393389933232205),(630,15705358563),(631,16242229475),(632,16242262243),(642,1630361895557636173),(643,68725785427997),(645,11584825526706189361181),(648,128106460790951),(650,133605092802743),(657,12765561280205473407007),(662,1094495670428696791),(666,128108541313192),(667,131957033337000),(669,96218006151313),(670,252569993078367505851036745734),(678,130305953980587),(690,1396172513025007638),(691,5111768925780508924159889631469659),(692,277331515939561726010775109666),(694,307042983687456028022492430370),(699,100616455323807),(700,133603280773277),(701,277328794048578585831271579664),(702,1135039063399416012),(703,1080994218401956012),(704,1135037413930401964),(705,9298240006267967332527),(715,16376553623),(720,1058470170803519662),(723,13651113095330339184727),(727,68915671633582329186009230),(728,1085497268139065425),(729,16443400371),(741,13724936101522781667380),(742,1139544310817661106),(746,138554908508340),(752,932341891634348191),(754,133605831139511),(762,120960977617055),(768,16443482301),(773,1751936541212622854),(774,1666447868993364018),(775,1769950939722104838),(776,14315123789751604543522),(777,282280554242613596177798856738),(778,1823994135250550790),(779,1842008533760032774),(780,15089887040847405711394),(781,123615100291544634567647238),(782,86871888756769),(783,3514655),(784,3547451),(785,309517654286876930768894509116),(786,55616786528941771532173456),(787,132503634411578),(788,232749654376493142173167067150),(791,111829881547431942942285874),(792,14462634693044667080710),(793,10551947470165694996494),(795,3514649),(796,3547417),(797,1540282755446235158),(798,103366643867805),(799,14161477815),(802,9298253507170171035826),(803,963869287847886934),(804,972895730301067417),(805,14499591230488700059682),(806,4026990623),(807,14794739135668052885538),(808,1878064824006098994),(809,3187043),(810,12617998506),(811,117570471193471488694116358),(813,127008761258150),(815,1441249195926708280),(816,30225285546889652440727562),(817,262473513392650549699564290058),(819,3350827),(820,277328793864097631546246447120),(821,15053106169082238533698),(822,3186995),(825,3350835),(826,2892087),(828,3449143),(829,87421510402081),(831,3547447),(832,3383611),(833,69823878784448976383066262),(834,1040455773166624934),(836,837748700964577338),(837,2515266397298923009767857142906908),(838,10551929453568162258970),(843,3547457),(844,3187015),(845,1085496716705767594),(846,14647165200672710262850),(847,3285329),(849,207261968826400),(850,15052993570294320398402),(851,4206317070399367184467),(853,1080949679992578107),(854,3318109),(855,1135020363647705166),(857,14942313105852063088706),(858,2711851),(859,1418702609883824188),(862,138554908508345),(863,3514703),(866,43432789884945),(867,3187027),(868,1139532214310420634),(869,391851652568793113),(871,11437373169657520209951),(873,307043588298061411508329922592),(874,6308986911),(875,1288059732078305294),(877,423369154989801494),(878,14430150809),(879,101167352160409),(881,8966144560948835467414),(883,13355924648406880313355),(884,47833453879327),(885,1135026963468754974),(886,963872580207853600),(888,1085481321395208337),(890,1914089222441812010),(891,10551947470165694996502),(892,111225787617547597250273360),(894,27506272499040244306853919),(895,1035948325248549047),(896,3691380768),(897,1558314196654440474),(898,32039412254177977467789318),(899,175930249486368),(901,7626473246915828823034744382521410),(903,986391685037965469),(904,3383659),(905,3416427),(906,3481963),(907,1085496717511073962),(908,51509653890049997393332488773183012898),(910,4243233078744483184682),(911,594282251772298576948570202283),(913,1441184320109936669),(914,360331405865566240),(915,259998541189180248672323338274),(916,134694201393184),(917,8412701699742960402574),(918,3416435),(919,8634058125027915120782),(923,309520375071023889232731373602),(924,1053945129088696474),(926,8389353504),(928,120960977658043),(929,1044962121573015718),(932,1382641371768242182),(933,1094503367748239538),(935,360305564456271894),(936,414381199000338458),(937,9298253516517362344151),(938,1589839395187032124),(939,128104850071694),(940,102816485294234),(941,133605831123122),(942,8634098642579275219111),(943,12214255649),(944,1135011021960085660),(945,517970588104056911),(946,6973711533054328791094),(950,562999985160192032),(954,113259361976353),(955,7584145464),(959,1026937277300465809),(970,109412029908202684592807978),(974,128653061865505),(994,1135022565288525917),(1008,87971601817753),(1013,932341340804661275),(1021,10671595673),(1023,819754099772031033),(1024,8458366497383650343857979038072858),(1025,175924612169745),(1026,12215058489),(1027,1666400589322141778),(1028,1094503917571096746),(1029,102815008759950),(1030,1058448728716075162),(1032,1135007165749575709),(1036,68723436552224),(1047,96768768655375),(1075,1058448728716075159),(1076,126454441230369),(1096,1085468127255675049),(1097,2028404386284037923462673126735878),(1107,1094495120404390089),(1108,9335110967618539217053),(1109,127008023109787),(1110,1504246261309063238),(1111,1504264403250921542),(1112,7896026205551489114135),(1113,196819561537571),(1114,125359158403281),(1115,8707921672962785788108),(1116,109412682432649),(1117,130872714015405558066536474),(1118,1139544311555596466),(1119,3383655),(1120,3383583),(1121,2629919),(1122,2213857004418918203417),(1123,51681073430560),(1124,846779546229530781),(1125,117570471175457090184601610),(1126,1058459725644046478),(1127,932357836364963985),(1128,986391685037818015),(1129,157783677075488),(1130,3449209),(1131,544759813907237043329574289551),(1132,1080990919330291919),(1133,6308888608),(1134,1094503917638443206),(1136,968390482211307670),(1137,1026940026482163865),(1138,62128715849760),(1139,468426044467511328),(1140,1139531114798727325),(1141,522469239190650912),(1142,23622975519),(1143,1445724207648178236),(1144,13651113095330943262770),(1145,846779544954421390),(1146,8412692695292820635790),(1147,3506270),(1148,409872650027139101),(1149,175934544412704),(1150,17594266599438),(1151,3088695),(1152,3383390),(1153,1094503917571219669),(1154,11437499272096421175334),(1155,8296213655892576140887563882840074),(1157,594245071879327059109264850984),(1158,7785398328),(1159,1040440377856114857),(1160,8486475169637500305608),(1161,3481959),(1162,10604380193),(1163,1035928531555958934),(1164,7785340984),(1165,10738720910),(1167,63779258556510),(1168,1058466873409683663),(1170,1094495670428688586),(1172,8523422700980246069390),(1173,432),(1174,133603012305049),(1175,8412692696942356586638),(1176,8966158066798841749654),(1177,579425459663930110099156361358),(1178,1035945575932575886),(1179,3547423),(1180,1058448728514674830),(1181,2292159898610926742703633380810786),(1182,1058449279075868826),(1183,226505704210464),(1184,133603280773279),(1185,1540278906819895327),(1186,1558295504352665629),(1187,1035927981598785678),(1188,8486434619096563007647),(1189,968374535870169230),(1190,170427993702438),(1191,101167351095319),(1192,108205613165563492789141574),(1193,15089999657227509891106),(1194,1441220604195176496),(1195,1085496714558021774),(1196,129207784546474),(1197,16616688732437931716369072554770653190),(1198,123616539322239865447612450),(1199,2629947),(1200,7490080713748104462364),(1201,1044962122311065775),(1202,28411970586423007132172302),(1203,138554908508349),(1204,1139513522008596634),(1205,139100435644470),(1206,932341340871843994),(1207,856725236208822013031818412063),(1208,87971601817750),(1209,3514721),(1210,2892097),(1211,3481935),(1212,50029859676182),(1213,3514711),(1214,10551929453568162258958),(1215,3383643),(1216,1080947483117223969),(1217,3416379),(1218,2580767),(1219,4612203982965828747293),(1220,120407194804366),(1221,1040449725382910154),(1222,3440734),(1223,1139531116141191322),(1224,3506207),(1225,3383607),(1226,63775701401632),(1227,2629943),(1228,11409670193),(1229,3449175),(1230,2810143),(1231,1099011915513651410),(1232,3383639),(1233,1053944579131490446),(1234,2547999),(1235,1085463728604979342),(1236,481935193277063182),(1237,72845455256526777952116878),(1238,1040432131183337622),(1239,14020088509751536091181),(1240,2892119),(1241,3416445),(1242,14315123807345938333762),(1243,1135006073687965820),(1244,103366643802285),(1245,120407261962393),(1246,102815075917977),(1247,16309330098),(1248,423388946534629408),(1249,100615380738099),(1250,120411020517526),(1251,932341340804694166),(1252,118210050654367),(1253,1094504467595583658),(1254,120410952958111),(1255,3383631),(1256,2892111),(1257,3416411),(1258,102814941667361),(1259,1094503917571162290),(1260,968388282987126926),(1261,1085494517078286505),(1262,1040432130981970062),(1264,138548934582331),(1265,819741997626818590),(1266,1089973374874959933),(1267,13873572903074627633224),(1268,28411823012470417455759374),(1269,1040432681274695830),(1270,932345739924988058),(1271,8633787858466026315806),(1272,70730204155700334916419614),(1273,9297807599670978142223),(1274,1094498968963571890),(1276,118761685950614),(1277,1044962122311000233),(1278,102816686727318),(1280,3481969),(1281,12214255646),(1282,1044962121573064870),(1283,3383667),(1284,3039553),(1285,716158662750707862),(1286,968361341596418201),(1287,1053962723422486682),(1288,8080642281020750913695),(1289,6715326480294837747742),(1290,4612208486565724749856),(1291,4612208486565456117789),(1292,128107534688406),(1293,103916131229862),(1294,3039543),(1295,119856431841313),(1296,1135040711928479954),(1297,102816753819802),(1298,2213875032012842336282),(1299,247613398103517356855681695750),(1300,247607957051759260403119505414),(1301,133605831172279),(1302,206715904237624),(1303,102816283836477),(1305,1134993975368638494),(1306,76171182131347188388020378),(1307,132503365976118),(1308,1693422187086413880),(1309,936862535235526815),(1310,12322888959833724805134),(1312,8855274911783164182555),(1313,1585335794619645981),(1314,2435231450700189876230),(1315,1053962723153674399),(1316,1085492868750647503),(1317,1504264403250921486),(1318,563001634427650090),(1319,119857371365409),(1320,206715971100697),(1321,1540278906819895321),(1322,120960976576539),(1323,1058466322848465038),(1324,986391134678106271),(1325,56826413414915290053197854),(1326,1139543212648317098),(1327,810742502202261534),(1329,1058448728581857422),(1330,1135040711928258738),(1331,8486322025807343861928),(1332,128653464518689),(1333,423355959239458838),(1334,120410953302203),(1335,238048294404128),(1336,522469239995957280),(1337,1040455773099507878),(1338,8412683686993852940441),(1339,7932937708647509082145),(1340,120960977617083),(1341,1585329197416046624),(1342,842269349196808334),(1343,96218677321870),(1344,11585073225236054728730),(1345,127007083249801),(1346,788222854663643278),(1347,1094503917571063974),(1348,1094503917638443174),(1349,8670987648019868508330),(1350,7416487435123968778406),(1351,1396207697464320022),(1353,129207382008015),(1354,14765744330),(1355,2515308503280075497729613917339700),(1356,1035946125889749142),(1357,972895730905194646),(1358,134702590918808),(1359,1094495120404332698),(1360,3449191),(1361,8375664084311025746090),(1362,1026942225639637192),(1363,8412710711340798976150),(1364,134156727500955),(1365,1085497266527871025),(1366,101716571013289),(1367,8670987648019868377263),(1368,138553096110173),(1369,118211594494102),(1370,120410617782426),(1371,127008760971335),(1372,12416557208),(1373,1612350795918622790),(1374,2941275),(1375,139100771688618),(1376,1914089222441615402),(1377,134156727582907),(1378,837765749569536142),(1379,413),(1380,916151800327122249307646722098),(1381,1135040157474267164),(1383,1094477526070542490),(1384,1139539913509036205),(1385,990895282853224588),(1386,9298240006267967611082),(1387,119311374598343),(1388,1585329197549879313),(1389,128108541165735),(1390,7584055375),(1391,1094495120471548054),(1392,481935743771099215),(1393,1094498968963555482),(1394,1058466322915647686),(1395,2271889873848535090615370251567138),(1397,10551929440923711389721),(1398,1094498968359362743),(1399,133056142303399),(1400,981870490338172944),(1401,2842911),(1402,68727195025464),(1403,6308986912),(1404,1040428282691272873),(1405,51681006321693),(1406,68725584314442),(1407,127007620407462),(1408,1053963273782280396),(1409,232749654376493142173167042574),(1410,1441220603993653277),(1411,986391685037965471),(1412,7505387856700126030729720984199195),(1413,15827716260403152658446),(1414,8523422699330979070151),(1415,13356005721448725102666),(1416,109412682498185),(1417,131955220938833),(1418,118761685926047),(1419,23576488605834182997917702),(1420,1135040711928217778),(1422,134702725243050),(1423,100066027577372),(1424,86441664356061815668711446),(1425,3758489632),(1426,9335079442422691332250),(1428,68916704768358342830153928),(1429,1040449725517127830),(1430,120410079993883),(1431,9335146991469098057834),(1432,133603213525146),(1433,8670956117324985655441),(1434,1139539913509396685),(1435,1139539913509298381),(1436,936862535235395729),(1437,788217356233130129),(1439,103366642786331),(1440,1099011914909311159),(1441,12322906976431257542726),(1442,118208238706845),(1443,1094501167718318230),(1444,6899906538516784529551),(1445,7600878270131204579382),(1446,8486321992267675230262),(1447,26296202859679909463449626),(1448,16376553698),(1449,120406858768467),(1450,1657386792527921231),(1451,1085494518957400233),(1452,193519348686880),(1453,423386197420032025),(1454,1094504467595583690),(1455,1058470170803527855),(1456,73450914556265487358607560),(1457,3468397745861227175958),(1459,3407966),(1460,68725785231389),(1463,120410080772283),(1464,120960977617053),(1465,423371354281426970),(1467,563013732344250460),(1468,972895731106177177),(1470,1139536064882999453),(1471,1855551773738893372),(1472,1589839395724034140),(1473,21475328025),(1474,13208386729564038815782),(1476,932346290217803935),(1477,118761685827735),(1478,8670996655768945770638),(1479,14497276102),(1480,3473502),(1481,1094498968695120082),(1482,14942425704639981224002),(1484,1085496717980590253),(1486,1135020365459718225),(1487,1053944579802652841),(1489,8486430102296889712670),(1490,8966203116541158547657),(1491,1711436585663037499),(1493,76171292811814382176207058),(1494,65289410570967669760229521),(1495,96768768688143),(1496,1040450275608436886),(1498,1139544311555875029),(1499,34456821090472030252384262),(1501,8043492043707663343646),(1503,1094498966815826071),(1505,133605160050838),(1506,1094477526137757862),(1507,1026942225773822109),(1508,8486484108109022879815),(1509,51683221176352),(1511,990912328639144093),(1512,1085496717980852429),(1513,927827294809628700),(1514,1441220604195176480),(1515,1441220604195110944),(1516,96768767614991),(1517,522480785271013458),(1518,102816619479190),(1519,1135039057962598461),(1520,1094503917571219657),(1522,1094478076094898330),(1524,1139513520800653469),(1525,932332544577454225),(1526,9298240006267967594703),(1527,1044962122311327951),(1528,1058466323519676623),(1529,120960977592525),(1530,100616052662429),(1531,133602945056918),(1532,127008090284239),(1533,103366643630231),(1534,133602945056927),(1535,15201558337343147409440),(1536,8412701696994047139994),(1538,70730646931632093518160014),(1539,9335115471769533120691),(1540,1080990919329906854),(1541,9298001285247925452954),(1542,7859258829188887683222),(1543,1711436585595797564),(1544,936862535235526801),(1546,15089945614031377539106),(1547,1612345298024587305),(1548,824246703410593945),(1549,100616052662414),(1550,114363101986891),(1551,1026942225639629000),(1552,133605361270971),(1553,70730683825120790760251596),(1554,14564376781),(1555,86441553801713007995387935),(1557,1053968764226060393),(1558,127005942538415),(1559,51680335159311),(1561,129205234262191),(1562,1058442681200779430),(1563,1135037413930393772),(1564,62871780364736984255660168),(1565,968375087236792473),(1566,9298253512116429856951),(1567,9298248983227028275317),(1568,124806650757288),(1569,8412557571359201657000),(1570,1135040163111411824),(1571,113647882516860699668856888),(1572,1099011914909573335),(1573,123615100178952994213257226),(1574,990912328102273181),(1576,102816686727334),(1577,8412710711340798935190),(1578,1040432131183337627),(1579,1441182120080048145),(1580,120410617364555),(1581,1040432681274720431),(1582,1085494518957334697),(1583,563013181648896060),(1585,1540348726613663766),(1586,8523364137141049614495),(1587,11437499272096421175318),(1588,1139513522210095258),(1589,927840490828922958),(1590,981870484633411611),(1591,8486484121854260568154),(1592,96768767647783),(1593,963870386016215063),(1594,753696),(1595,711654509138894875),(1596,6862891406993494630427),(1597,1035926881885814886),(1598,116010759012502),(1599,8892393620597305114769),(1600,1441184869798633497),(1601,134156727550135),(1603,1099011913835569335),(1604,28253683768),(1605,852024),(1606,117269494108169190139822114),(1607,103366643851421),(1608,1825612478804273427332050008104975),(1610,206715971313737),(1611,133605428519099),(1613,128104380104841),(1615,8634008573885262643345),(1617,788225053955334286),(1618,93702598165047054264844328),(1619,70730683775565250262589585),(1621,824254950418817166),(1622,1085492866602901649),(1623,100065222270992),(1624,8855419025868774957083),(1626,3080293),(1628,8043744286519219970071),(1629,423388397919535130),(1630,66196547657538609962229900),(1631,309515236398254127625273671714),(1632,1135007167762841632),(1633,6863008500583537827867),(1634,1094492919233421465),(1635,4243174508307478405146),(1636,10470162465),(1638,25233784887),(1640,6973711525362110013470),(1641,8855491110951476633678),(1642,113261912113209),(1644,113260167282721),(1648,131951596797985),(1649,708177872841491411418101317646),(1650,10604445729),(1651,1080962878159519856),(1652,8855473044873370263623),(1653,810742502202146832),(1654,1080949682677350433),(1656,8670987648569691291822),(1657,708167594684214036332414230550),(1658,8523418197380820164758),(1659,9298140900131283918875),(1660,119311239938185),(1661,119310770569368),(1663,9298249016208349970488),(1664,4612208498113751269468),(1666,1080949682140225564),(1668,120408805474463),(1669,12550840477),(1670,11585118260681968443421),(1672,1585329197549871121),(1673,1612398075589746786),(1674,12617998487),(1675,102264782405665),(1677,824246153520562321),(1679,139100771770525),(1680,6457085592759994351759),(1683,6789108968389319205000),(1685,626466574553785706363132977289),(1686,1080951332146118749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90616582410591 0x16ea2b5c0b30509 0x174e57c82bf0842 0x18042e982fd0309) (w 0x3b419c82ef05e6 0x272425d8915044a 0x159e25e846f0ace 0x20c44e48a4f0975)) (q (w 0xcd423780e30ace 0x159e0768be488df 0x174e0a48a770f91 0x11be304846f0ea5) (w 0x15022fdc3db1135 0x1816430885b19a6 0xf041df83730bf5 0x29dc57b45fb8256))) (q (q (w 0x4ac07184bd091e 0x1a1c36a87c88d0f 0x1a1e09580e3091e 0x31d2350c12b0079) (w 0xb3c32a46b19a2e 0x42459846d58612 0x11bc0ea84bd0af2 0x10d421d89108213)) (q (w 0x1040848686886b 0x51421c40418256 0x11be0aa8c748213 0x2de43e4814909b5) (w 0x11bc3d584b711c6 0x240435884010dde 0x20e441a848f15c2 0x20c4020812b105a)))) (q (q (q (w 0x148447344bd81c6 0x55424786071076 0x1041ec88370f56 0xa4425e812b01c6) (w 0x1021ecc0e31026 0x974176437186e2 0x23541848c470d0f 0x1bcc10982170d2e)) (q (w 0x148453d809f0df6 0x20dc30385d31076 0x1042f1848f06e2 0x12f4419882d0fca) (w 0x3f407188130522 0x17fc4a0409f87b2 0x31d2071c09f0082 0x38e24780e30346))) (q (q (w 0x1041ecc2f70af1 0x2e204fc0e3013e 0x2eec3ec40b98256 0x4cc690813881c7) (w 0x17dc2108c868ba7 0x10604f8041097a 0x10404f83710079 0x4ac538403d8256)) (q (w 0xa1c1158a248083 0x27e0cb89eb050a 0x49a091c12b0245 0x4ac22541278256) (w 0x112e09584de86e3 0x49225ec12b09b5 0x4ac09441258256 0x11e609584788253))))) (q (q (q (q (w 0x137223ac12b08e9 0x4ac26c44db8256 0x113e095844e89b3 0x1132228c12b08a1) (w 0x4ac23d444d8256 0x1376095893e88f7 0xefa1dec12b0779 0x4ac1e043bf8256)) (q (w 0x137e09589648783 0x2c0a358c12b13d1 0x4ac311471b8256 0x1cfe09589c08c47) (w 0x2bd23a9c12b15b1 0x4ac59048718256 0x1b6e09586da91bf 0x2432473c12b16b5))) (q (q (w 0x4ac4c649018256 0x24360958b669213 0x2e4247bc12b11ed 0x4ac1ff49118256) (w 0x9c6095827087ff 0x100a48ec12b14d5 0x4ac00844038256 0x236e09588da8023)) (q (w 0xf0a491c12b1499 0x4ac5ed43c38256 0x11160958444924f 0xcfa475c12b11d5) (w 0x4ac5e5433f8256 0x247e095891e927f 0x317a4b2c12b16ed 0x4ac25f498d8256)))) (q (q (q (w 0x231e09588c6897f 0x1c72400c12b1001 0x4ac283471d8256 0x27060958c2e8a0f) (w 0x2dca4efc12b1975 0x4ac31d49e98256 0x27de0958afa8c77 0x331a314c12b0c51)) (q (w 0x4ac36949ff8256 0x28960958cfe8da7 0x1342518c12b1a01 0x4ac67944d18256) (w 0x290e0958a42947f 0x318a526c12b16d1 0x4ac1a54a618256 0x47e095811e8697))) (q (q (w 0x2001c12b0005 0x4ac47240018256 0xdd6095837491cb 0x3442535c12b16c5) (w 0x2c2c47b412b8256 0x29de08288f694e3 0x1f1a548c97b089d 0xcd2458cc731162)) (q (w 0x26742284acd8416 0x2b6e56d820495b3 0x132e1b984cb10d5 0x21ae09186f718f1) (w 0x262a574c037024d 0x2cec19a4af58702 0x2bee616833495ef 0x2c2e1848b03850e)))))) (q (q (q (q (q (w 0x81453981d109e1 0x2cc4fc4b1b843a 0x136c1cd859293f3 0x2c861f086ef0e42) (w 0x2c9e1ea849309b5 0x289a59ec0d70249 0x10bc5134b5b884e 0x2d8e20f8b2a885f)) (q (w 0x65429882a30855 0x10ae4e884da832b 0x274607481610265 0x1f740aa89710f7d) (w 0x1e84051813b0292 0x25c60a4815b0fba 0x2d9647b897309b1 0x217a5b3c8b501a1))) (q (q (w 0x187c47b4b698796 0x19a5b6c12916d7 0x15525b9c0cb116a 0x1bc09b4555874e) (w 0x2dde4d9890c96eb 0xb408980c300cd 0xc1e56383068187 0x725bcc1d514fd)) (q (w 0x5843df4b7b86d2 0xd841ad8ae4970f 0x2b9624a847486c3 0x283a397c72f07a1) (w 0x251a5c8c0f900e6 0x65c28e4b9783aa 0x1d5c2cd8c089737 0x15cc51a47578a2e)))) (q (q (q (w 0x102405c45738aa6 0x28d610283348173 0x11ea5d0c40908f5 0x75419a4af395e6) (w 0x2ece02283349753 0x1b0636089370249 0x20ea4abc9570309 0x65c19a4bb98462)) (q (w 0x2f064e38334977b 0x18625e5c2250669 0x1b041de4bcd8422 0x38457986328d83) (w 0x28fc435883095e7 0x15441ce88b690d7 0x2f6e1548908947f 0x23125f1c48f09b5))) (q (q (w 0x265c26a48c58282 0x300e0ea86d497cf 0x732500ca011221 0xa41ca837d0d6a) (w 0xae423b847b03c2 0x1cc43108105057a 0xa607085ad0e66 0x2baa1bec1d11945)) (q (w 0x26c48e43958282 0x132e26583bc88ef 0x289a328c6511219 0x274c24d8499099e) (w 0x243457083330656 0x249a195c3730dfa 0x151a199c4f909e6 0xcaa0b9c16f02e6))))) (q (q (q (q (w 0x102437e8333061e 0xdcc486871302e6 0xcae537892a82e7 0x1232199cc030669) (w 0x2b044884499870e 0x133e24a84bc8937 0x19a35ac8d30249 0x44a1fbc02d07ee)) (q (w 0x1c5448846fd80fe 0x289e5638b7e91a7 0xe045864a6f8ab6 0x2b063bf83cd079e) (w 0x112a575c2530c25 0x75452e4b0d87b6 0x2b9e0d58ae694bb 0x23da0f7c22b03dd))) (q (q (w 0xdcc24d4b7f8d7e 0x49c04b80d48937 0x125449f40d5824a 0xbcc17781849827) (w 0x10241b9847a9853 0x30be40d88171046 0x28a25bbcb770be5 0xaec0108009038e)) (q (w 0x23dc30f891d024a 0x2032618c90d1306 0x129c49f4c4780e2 0x2a4654888f6989f) (w 0x96c5144c5f8662 0x2ec0d4800503ca 0x6a609380bd061a 0x259212dc2d716ed)))) (q (q (q (w 0x85425c49658b82 0x12e618583090422 0xf8e1f183e71369 0xf341e7835b183d) (w 0x2dde09e87229453 0x339a630c1970005 0x339a631c2f105ea 0x2f72639c2a10546)) (q (w 0x6a41844c6198c2 0x18dc30f868f0353 0x23dc563891d003e 0x212c3ed814111fa) (w 0x1e7c14f88870fe6 0x3184057808d014a 0x31e64bd88f698c3 0x234c2a34c8586e2))) (q (q (w 0x113c65c87d08a8f 0x38441d444f8262 0x203419a48d390f6 0xe6e1cd85689927) (w 0xffa64cc1c51245 0x26146864c9d8462 0x32861118af8930b 0x328e633899717a9)) (q (w 0x5da654c92910dd 0x256c0924cb385a2 0x25c144828d05a6 0x23f459188c7126e) (w 0x26c654495b9256 0x1842446c88d011a 0x48446582b905a2 0x1b6c32b8c8c9953))))))) (q (q (q (q (q (q (w 0x18844498ca9123a 0xe401d88939256 0xc344ad82d3051a 0x256e563868f0616) (w 0x69c13982af0611 0x19940e64c8d8342 0x199630388a0839b 0x1ac25d6c1651759)) (q (w 0xb2a358c28f0122 0x18a2074c2f701d2 0x2a92654c28f0282 0x33606480cd06d2) (w 0x2322552c0ed0221 0xdbc59648c985ee 0x32de1078acc965b 0x2b6604d8ad912f9))) (q (q (w 0x81465dc21f0309 0x214211cc2391122 0x217c42d88590c5e 0x2d4c226462f90a6) (w 0x2d4e484899b18ea 0xc2a2aac39d0aa9 0x7542a94bdf97be 0x332e5b58632998f)) (q (w 0x2bb43ad86bd0c7d 0x61235ec2471682 0x29ca576c1b11446 0x2dd44b64ccf832e) (w 0xe741e74b75808a 0x261446f43d187a2 0x24744a784be91bf 0x1ebc1798566929f)))) (q (q (q (w 0xa1c15185071882 0x334e5de8bc4930b 0x21841238b19130a 0x335c1508cd299af) (w 0xdc2669c6070d42 0x321c1948cd78802 0x1a3c2df890f1342 0xbbc5c1899518d6)) (q (w 0x1a842b382cf05e6 0x141c3d7815b048e 0x21446698793053e 0x2f3a428c60710c2) (w 0x123c24a8853083a 0x1ebc2b382cf0806 0x2c622b3c29f0a0e 0x1e4c6628c3b130a))) (q (q (w 0x91c43088510ace 0x16fc02045678c0e 0x68c643828710a3 0x3cc03b82811562) (w 0x91c03780f901da 0xa1c6728728921f 0x27b45e280a50b2e 0xb3c1238197135a)) (q (w 0x13ac35e472997ca 0x1af612387290e72 0x1af228ac3410a29 0x1af63508607121e) (w 0x165c6418aed0509 0x2f9456781ed048e 0x159a394cc8700ee 0x244c48845678d7a))))) (q (q (q (q (w 0x16e42fc8c3c8d7b 0x17e4304490f848e 0xcd24c2c4fb0e52 0x31044c289b99372) (w 0x6c427d872904ce 0x1ca612382850502 0x1ca4487832517c9 0x2efa123c2470502)) (q (w 0x159c1238d15130a 0x7c455f857e848f 0x159e1988cd683e3 0x27d420e8cf509d9) (w 0x1ca625581a28aff 0x1b7a387c2f70e1d 0x39c68d46df8542 0x6561148194921f))) (q (q (w 0x10d2114c1410d61 0x5bc3314435863e 0x1ac627a8ae68cc7 0x24ca0f8c1f10af9) (w 0xc4c5ad457d808a 0x30e0b280c29267 0x15ca227c447089d 0x1a340ba457383aa)) (q (w 0x7e60fc8580930b 0x31024f6c0eb1415 0x1f1a567c2f505e2 0x25d425e4ae78522) (w 0x25325adc30915db 0x270426a4997932e 0x20be107882e977f 0x240216fc2df135d)))) (q (q (q (w 0x2f2443149af8b7e 0x1f72265c4cb077e 0x27cc3ef4863931a 0xf7e5bf83de93e7) (w 0x2f263cb80911035 0x30ee3d18a511051 0x1e3a0fbc1f70229 0x6ec57c4c6b853e)) (q (w 0x3844164c8393f6 0x16f2643c7cd10a6 0x24fa662c4210496 0x204a0a3c14707ba) (w 0xa444124cd38522 0x337624b8c7499b7 0x2f5266fc97311ed 0x8643b54cef8522))) (q (q (w 0x2a341a24cf38fb6 0x33d60538d26951b 0x5467ec8e303b9 0x231a67fc13b19ca) (w 0x12544304d018432 0x341e2a58a349a07 0x20fa686c0a700f5 0x27864f087ab05d6)) (q (w 0x1ac2681cd0310a5 0x88c65d4d0f8e4e 0x344619883709977 0x229268bc0a513d5) (w 0xaec15e82d70462 0x64c11181c29a33 0x33a6674885c9a37 0x3476410809b0fad)))))) (q (q (q (q (q (w 0xc6625e831909b1 0x113441080950f35 0x101c19a4d219a22 0x250c5a58d1c9a47) (w 0xdc45d1844d06e2 0x112c1eb866a9697 0x77c3314d25897a 0xae415b80250cc7)) (q (w 0x34be14f87889a53 0x297e10e822114bd 0x1ac15f8aad0191 0x29cc5d14d3180e2) (w 0x151c35f84e10782 0x1f34019820111ee 0x27c25d1c1c50f9e 0x1943e784090086))) (q (q (w 0x12dc45a88e30fa2 0x32c3ee848f0966 0x1fc68a83d908da 0x68c17b8c330faa) (w 0x4ec672801514be 0x2c643758862896f 0x82c45a875d14f2 0x1f7c0bc87d500ca)) (q (w 0x2e8a3aeca5f002a 0x10c3e68b911776 0x33d406880730eba 0xb3403f80151a4e) (w 0x1d76076880d0fb2 0x14c1fc8cbd0fa1 0x16045d1859d06e6 0x10c1fb87cd19fe)))) (q (q (q (w 0x6c40df85af0c12 0x203416687d90eba 0x5e43ea80ed1a62 0x297c0d18015096e) (w 0x27c2029c2cf0276 0x1f3c5b787d10812 0x123c0168cff0716 0x1f7403f81150222)) (q (w 0x1f5402189d50af2 0xe2e619813b0346 0x1fc0d88b670229 0x1943ea820b01da) (w 0x14c1c58a5f002a 0x24aa029c13b0346 0x5ec029438b8cfe 0x3344647405399ca))) (q (q (w 0x334452d81a300a6 0x2a92029c1a300a6 0x23436d44b780fe 0x108428a874a8b5f) (w 0x331c19a474b8492 0x1f3e125880c8ebb 0xc32266ca770999 0x31dc3d54863827a)) (q (w 0x27c6636883101b2 0x44a52dc2d50f5d 0x206a52fc07500d6 0x25f43d44a779986) (w 0x1f6c09e87bc954b 0xcde19b850896cf 0x2dbe46086ef0979 0x236c5e9849704f9))))) (q (q (q (q (w 0x25462f427d98ea 0x2eee14f87869747 0xc9262ac24918a9 0x119422e4c6d89d6) (w 0x104c5c94c778826 0x323e0aa87869727 0x32f641c84e3106d 0xc9a5a6cb4d1045)) (q (w 0x10ba1b0cbf106c2 0x1adc15d4cc386a6 0x33460518b3a8d6f 0x49267fcc7908a1) (w 0xe2c13c4d3196d6 0x70464d4d33830e 0x1e040a287da9937 0x240c5f083269a6b))) (q (q (w 0x2f8624a8b649207 0x2dc620c8bc716e1 0x5661ee815911b5 0x219269bc0e108f5) (w 0x13cc439888b0b4e 0x6fc62145a789f2 0xa0e27e8283050a 0x21965ea88c30ded)) (q (w 0x310e039806f0931 0x68a69cc0430669 0x30646474d3b823a 0x306609d81a302b6) (w 0x1d8640687611279 0x34f6558841d0f89 0x2f0a69fc9e10655 0xc0ce4bc38b2e)))) (q (q (q (w 0x350e07981a29a83 0xc24348824b1001 0x145a400c0d31a86 0x17dc510459b8b36) (w 0x108c57185b7090e 0x26bc2db45f7864a 0x1ec42df89188b6f 0x246603c84210b72)) (q (w 0x2c7a2dbcb1f0b6e 0x68a31fc2870c7e 0x2462571c13b0266 0x9242db463f8c7e) (w 0x30222dbc63f0b7a 0x33e231fc517037e 0x118c0538597087a 0x14da22cc42108b2))) (q (q (w 0x2b7229bc36b0382 0x1ecc1b78925091e 0x24444bb8b43115a 0xca41a087af07b6) (w 0x16dc275851b0f76 0x1dda48cc5370f7a 0x1ee43de8003163e 0x29c5bd49199232)) (q (w 0x6cc5bdcb8f08c6 0x2e3c2898d40971f 0x16dc48c81b30842 0x6cc350819c9233) (w 0x233402a859c971f 0x1b741fa83270ae2 0x2c4429a83450036 0x31fa29acb7b06be)))))))) (q (q (q (q (q (q (q (w 0x1672588c5b71a0e 0x1b7452483270ae2 0xd7c5468b110032 0x6f40dc81c108b2) (w 0x24643db84210a6a 0x665c785b709da 0x1d45718d3d18e9 0x2c7c48085bf0b76)) (q (w 0x26ba29ac4211262 0x14d40598597163e 0x2464303801908b2 0x116610587a68033) (w 0x326c11188b90a35 0x14d63d389a70416 0x6c2a3805d1839 0x82c10681b9038a))) (q (q (w 0x146c1af83430f4e 0x6427085350a6e 0x1762db84eb0f76 0x33243d289311549) (w 0xdc402180450802 0x146c2cb83290686 0x322c480851f0b7e 0x23dc30f897b0f4e)) (q (w 0x17401980190f62 0x1ef42d88a3c80bb 0x152c48883df12ee 0x1e9c02282050f5e) (w 0x13b43dc80190f62 0x1da401985b700ba 0xf7e00d81b91936 0xf7e1ef803f0f4d)))) (q (q (q (w 0xf3c3c38ba30f5d 0x116202dc05b02c6 0x246c02d801b0372 0xd1c3dc87b107be) (w 0x2ff43d4801900ba 0xc345df897c8037 0x16e34b89370cfe 0x9fc05281bd0039)) (q (w 0x17743a3805b0f52 0x1c42cb85bf0346 0x6c3d280190f62 0x177402d8746803b) (w 0x1763d287b10346 0x6f63d281a300b5 0x6f41a3c6d91285 0x1ec43d285bb0802))) (q (q (w 0x17600c805d0b7e 0x12f44358b250f89 0x19f430f897315c6 0x1d412580790d9e) (w 0x1ea404d805d0456 0x6c3d2801d17ee 0x6e00c87b10f6e 0x195416682cf1001)) (q (w 0x7543d3401d8496 0x325c3d98ab1003a 0xc7c18e87c10982 0x6c54185b709da) (w 0x2cbc03b880c803b 0x2aec19887af0f4e 0x1484666873b117e 0x92c00e86070f7a))))) (q (q (q (q (w 0x13b429c87b909c2 0x1ea400c87b10b6e 0x7600d8a830d42 0x25466480170f0d) (w 0x1db202ecc5f0656 0x167410780551992 0xfc41e789610a92 0x1f044f0805d0f5e)) (q (w 0x1eac3bb87bd0c0e 0xd7c35087a9003a 0x14e43dc836b06ca 0x6c54185b709da) (w 0x9f200dc0190f62 0x108c59d89c715c6 0x2542dd878700ee 0x9dc2cb822b0f4a))) (q (q (w 0x19e42df827309aa 0x1ec40c389091202 0x2e3c0cb87a90032 0x2ac200cc7a70036) (w 0x2c7a00dc48f152a 0x761438bbb125a 0x1d455440198032 0x4ec0d185970266)) (q (w 0x7448083750b7e 0x1084498846280ab 0x1f1460c885080bb 0x26b462a80730b2e) (w 0x1a8400e82490c0e 0x763d380550f7a 0x1dc06486450195 0x2b8c3c3807500d2)))) (q (q (q (w 0x181c00c813b02b6 0x278200cc0550f7a 0x26542478ab1192e 0x1dc2dd85bf0082) (w 0x1ef400e8b1f0c0e 0x15143dd40cb80aa 0xb1c1b7854f038a 0x17ac16787110906)) (q (w 0x265439d848f1562 0x16dc27085dd0082 0x7458f86070f82 0x16ec2df80550f7a) (w 0x9f602d8346837b 0xd1e3d98ab10ea1 0x10743d2827d0f61 0x1ea4303834701ee))) (q (q (w 0x1543de801d163e 0x32a13ec40101a6 0x28bc69f40cb8032 0x7458f86070656) (w 0x32c00c80550f7a 0x181c03a87c48197 0x32c2da80550f7a 0x6600c8c750b6e)) (q (w 0x1a5c5ff40cb80e2 0x6f21a3c6d91342 0xb3c4f082c904fa 0x32c02a87bd0c0e) (w 0x107422687b0837b 0x181c3e08ab1068e 0x16ec2008019011a 0x2c7c0de89950b7e)))))) (q (q (q (q (q (w 0x32c02a87bd003a 0xc2434a8973097a 0x7600e8b1f037a 0x68c0ad80a30f0d) (w 0x174a00cc01d0032 0x26b4350401d815e 0x2bc00e805580ea 0x1560578054803b)) (q (w 0xa1c3038acb11d5 0x23945e989eb0f7a 0x4cc3d7813b0d42 0x7459d8055138e) (w 0x763d38019015e 0x1e9c09d853b1991 0x121c115860c80ab 0x2ac458380f7140e))) (q (q (w 0xb3c4f0873b091e 0x2b2c0cd85dd0082 0xdd43de86070f82 0x2c7c00c87bf00aa) (w 0x21c43e0401d803a 0x1efc1ba87bd0c0e 0x27ac35040198032 0x2eec58f80a500ab)) (q (w 0x68c3d38019050e 0x20546184019803a 0x9440b7826f103a 0x27a425f891d042a) (w 0x7616b88190656 0x19ea065c97517a9 0x273c45641bd81a6 0x24437b427d8dde)))) (q (q (q (w 0xd7e46c8174868f 0xd962c4858b0889 0x10b41a883d51a1d 0x322c46d825d03ca) (w 0xcac63a8b231202 0xa7c0ad884d0fea 0x12cc626436b8f42 0x12441eb86a487bf)) (q (w 0x25cc5938c7511b6 0x10ac1de43f191ee 0x1234243836f091e 0x1bbc5f18482877b) (w 0x49436088c106de 0x177a22cc3bd01a6 0x1c410d44838602 0xf4c46d421b901e))) (q (q (w 0xf4c1948a3a8a6b 0x25c440788db1522 0x14de058886f011a 0x1e0c24b8b87080d) (w 0x2e4463a815910fa 0x1e84079853710be 0x25c440780a30436 0x1c447d82c48437)) (q (w 0x34c0198209041e 0x2b1c48e88fd0d1e 0x21f2162c08d101e 0x29e229bc9710e7a) (w 0x25c403985370976 0x24fc2c585428a6f 0x181c247836f1142 0x36443e8a79091a))))) (q (q (q (q (w 0xb3c17b88c70f7e 0x1c5429b88a517f6 0x1bc0398911123a 0xb140e2889d011a) (w 0x86e4b8821b0fba 0x203c10d807110cd 0xa4461688268437 0xb5c407832b050e)) (q (w 0x1f72162c83d114a 0x14de04680a3024e 0x94c11b80390e91 0x2704446827310be) (w 0x247409280970066 0x19fc49b884d0fea 0xf6c627453b9256 0x11ce23988ac8a8b))) (q (q (w 0x2a522b8c25f1359 0x2f5441e45b186de 0x16de4b8880f1806 0x16da2f5cc2d0d41) (w 0xa4419545b78522 0x236a322c9530c1b 0x15441346c192e2 0x2c8c143880f0e02)) (q (w 0x22945eb883d0436 0x1c464b88ac70d1e 0xa1c38089fd104d 0x1d2610d89711646) (w 0x21bc25484270899 0x27ac04680ad14d6 0x1fec35687dd0d42 0xa7441387a102ee)))) (q (q (q (w 0xb541698701053e 0xe643a4883d13ca 0x203c44587f518ea 0x95c36089091336) (w 0x25c45918287118e 0x199212bc7110bc6 0x203c2f5828706ea 0xd4435844a992e2)) (q (w 0x22842c684828bd7 0x209c14883090c0e 0x242446a89710952 0x95c3608ac70d1e) (w 0xca41d98b688907 0x1e0a1d9c36f07a6 0xf6c1f4885f1822 0x392254c3d3101e))) (q (q (w 0x22745828bd506e6 0x1fd42db8291012e 0x3960138971109a 0x1a84162819717b9) (w 0x23f429b80e5104e 0x1f741b583c1024a 0x203c021803f10be 0x25dc563868f12e2)) (q (w 0x229447b861f1222 0x39601985850906 0xf9c0bb8b9518e9 0x1a3c38388030422) (w 0x65c3504537958e 0x2cfc29d88968ccb 0x19a43ee81ab0a1a 0xb3c0f2808d13a2))))))) (q (q (q (q (q (q (w 0xc2413b87bf107a 0xa444a68b0517aa 0x82c0c38665104e 0x2424550867901ca) (w 0x1c1c4078585041e 0x14dc3c18ac70d1e 0x1b0412b8483114a 0x1fd4426888b12e2)) (q (w 0x4940108a4481cb 0x25c2f38b3f0a86 0x1f742ed894d04ee 0x19a44e881ab0342) (w 0x20f416781e50436 0x2c145ea83090f7e 0x1fd42db8291113a 0x19e446a888b109a))) (q (q (w 0x187c48887151212 0x1a3c4b8870711ee 0xb1210dc783158e 0x1a841b580a517ba) (w 0x1994105804310be 0x3941d9821b104e 0x1fd42c285370f06 0x25c4407888b109a)) (q (w 0x229412b820f0d82 0x160c16240e58906 0x14342a18897113a 0xdbc0c38aef038a) (w 0x10c1e6820b0412 0x12a442f87830652 0xf6c1f4858b0b1a 0x83c24180e51142)))) (q (q (q (w 0x2a844b8880f04ae 0xf4c48887151212 0x14441e740e58d82 0x6bc28d421b8416) (w 0x7cc55141af8376 0xcac15886da84af 0x11453942c5923a 0xece2eb832a86d7)) (q (w 0x81462d8257058d 0x29455c4257832e 0x2a742dd41db83b6 0x12241b78b088907) (w 0x34c25584b30802 0x40407f8c0e8953 0x406170898c81ff 0x2d0a170c5c114dd))) (q (q (w 0x31c415b450d96fe 0x8c433f8621120a 0x146e54380e48a23 0x14ee24884931369) (w 0x136213ec27d09b1 0x39c203447388e6 0x4ec0288ce5191e 0x156412d44d98f16)) (q (w 0x179e4fa80e48b6f 0x8c464e8a550ca1 0x1ab6481852c8ca3 0x1b063b78037102d) (w 0x1c463cf80951049 0x1d263a98af10979 0x392131c50104c5 0x10f44b345bd8b7a))))) (q (q (q (q (w 0x1db60a288c68ed3 0x3923c1c03f0271 0x2d1c07247879662 0x1e862fc89668f17) (w 0xc942dc875b0672 0x33cc59147a78496 0x2d9c46347af95ce 0x1f223d8c83b0d56)) (q (w 0x16523dfc7df12aa 0x79c2b445959402 0x1dac0a087668fbb 0x55c0a287888ecf) (w 0x30ac44d41578ece 0x1e262e089268ecf 0x1fd607082d70571 0x267a400c2ef1881))) (q (q (w 0x34a22e8cbab0ba2 0xa260d382310512 0x392407c21f1869 0x107407248279396) (w 0x8f611e80e4883b 0x392121c24301c9 0x16e407245cf8b9e 0x16ee2dd80e48b73)) (q (w 0x392275c4eb01c9 0x167c278424b8496 0x16d62da80e489e3 0x392209c41301c9) (w 0x106c0724417882e 0x108e21180e48837 0x932210c42101c9 0x924072424d8b3e)))) (q (q (q (w 0x20f64a080e48493 0x13ba426ca9f01c9 0x288407244ef8b3e 0x217e59780e490a3) (w 0x392433cbab01c9 0x2e94072486b976a 0x21f646e80e490df 0x3923adc75b01c9)) (q (w 0x2d44072488b96ba 0x225e61080e4911b 0x392224c44901c9 0x2b0c07243398672) (w 0x228653280e4913b 0x392452cc3d01c9 0x2d8407248b99632 0x237662480e4917f))) (q (q (w 0x30fa47dc59f1889 0x2d0407249198b3e 0x24c65e280e49237 0x39245ec8bd01c9) (w 0xd74072494195be 0x229e45380e486bb 0x392371c6e301c9 0x202407245978b2e)) (q (w 0x258664b80e49013 0x2892496c92d01c9 0x167c21b49718b3e 0x25d64cf80e4886f) (w 0x3924cfc59f1591 0x28ac07245e58bca 0x17362e680e4935f 0x3920f1c1e301c9)))))) (q (q (q (q (q (w 0xf40724325864a 0x15e62bc80e4807b 0x392492c92501c9 0x167c58d42418482) (w 0x272e4eb80e49383 0x3924e8ca8901c9 0x91c07249d797ca 0x18be2cf862e848f)) (q (w 0x3922bfc57f01c9 0x145407249bf937e 0xe4e1c980e48a2b 0x3921ecc3d901c9) (w 0x167c68c452d8a5a 0x1d2e3a580e493cb 0x3924faccc501c9 0x17407249fd98da))) (q (q (w 0x240e48180e480bb 0x3922cfc59f0b4d 0x1f3c07245a79786 0x28065c980e48f9f) (w 0x392510cc7701c9 0x17dc0724a2598aa 0x28ae5fe80e48bef 0x392241c48301c9)) (q (w 0x1e9c07246ad8d5a 0x3962e880e48f4f 0x33222e8c6ab1075 0x11449446ab81ce) (w 0x133624e84cc945f 0xb3c4e4813b0c19 0xca42fd4a3b8caa 0xcc54c846318ba)))) (q (q (q (w 0x271c47b86bf10b6 0x13c407980b10272 0x8fc0c28a1110f2 0x28ec0ea8885039e) (w 0x1174060816a9423 0xb240b5c07b0216 0x4e401f89c91422 0x1832508c0f30162)) (q (w 0x28ee03c82c9059e 0x3cc4e4813b1422 0xce4210816a9423 0xfc4e48a110496) (w 0x5ae07980b10272 0x10fc08582690115 0x22e22e807b0182 0xb22060c291130d))) (q (q (w 0x1a3c36a408b8116 0x8044a682911326 0x92c2788517030e 0x28ec54c808b0456) (w 0x14e44e4813b138e 0x3cc058813902d6 0x147c1488c8a8117 0x2d240a8408b8116)) (q (w 0x3cc04580b10272 0x3d420f86828117 0x5ae20f8a0e8217 0x1bea4c3c13b1689) (w 0x1cfc25e820f1176 0x22ee11886da8e7f 0x1bd648884e30de9 0x15024e4c85910b6))))) (q (q (q (q (w 0x244438a849b18de 0x2344d68cb88937 0x28ee2908b849423 0x136249dc3e51275) (w 0x23944164a4582b6 0xa3c45d4a559076 0x280a532c79f104a 0x29be3d484bb027e)) (q (w 0x31d424b87411035 0x22c3e3813d14de 0x2092537c3350f52 0xa6425086071276) (w 0xcac4fb8c7511b6 0x20543f1881d02aa 0x29bc40987a905aa 0x5545264a6f9052))) (q (q (w 0x33ea537ca6f0f52 0x23944124a83863a 0x4062538100950f 0x24ec30c82e7118d) (w 0x12941ba829d0532 0x2074225896b07ca 0x1ea425088150fc6 0x26ec3c644a199be)) (q (w 0x4ec09f814f0f8e 0x1ea424b881b0942 0x53c23787a8829f 0xb3c468881a829f) (w 0x263405c88130f8e 0x40409d813f01fe 0x1d343d48a4d094e 0x5d40a78829158e)))) (q (q (q (w 0x201443840b994de 0x11e63c804681ff 0x2e4078806d0229 0xbdc07f88288203) (w 0x12ec05c8bcf0202 0x2092080c78d0286 0x52446385d91556 0xbdc41485c105c2)) (q (w 0x208c08b873b059e 0xe141d083a3158e 0x119c2588c01073a 0x2e4078881f11c6) (w 0xa1c43841178202 0x11b40648829029f 0x10cc234807f06d2 0x2d4c247808d179e))) (q (q (w 0x5d405c80f118ea 0x45c080814906d3 0x4940118ba08203 0xd3429d860b01be) (w 0x11c04c88db18ea 0x45e47b81050c3e 0x23dc4bd844f0292 0x20543f1881d02ea)) (q (w 0x2b4a1cec81b0f8e 0x2094095876f005a 0x20a424787650c0e 0x25cc0a4873d18ea) (w 0x207c1ce88e311ee 0xe7640d87c70172 0x181c40283751049 0x50c660878d0286))))))))) (q (q (q (q (q (q (q (q (w 0x40440d839d0f1a 0x13841af41018f8e 0x1a9421389270022 0xb4c32586190d52) (w 0x163441088170616 0x2074412891f161a 0x1a3c40988150fc6 0x23dc4bd8ac70dde)) (q (w 0xa641a88c750732 0x18621afc5d7053a 0x206433585ef03ce 0xd7c303882905ae) (w 0x207414c829d0bae 0x1d3440988150fc6 0xe761a88c75158e 0x2f541ba896b1051))) (q (q (w 0x1a9407d830a8867 0x181c41283e51276 0x17642e185c11052 0x10cc14c829d073a) (w 0x204c40a87e3103a 0xe64563873b0d1e 0x2574591439d98ea 0xecc2eb86a505a6)) (q (w 0x23b21d9c5c30b8a 0x2b1c3778149073a 0x82a1cec1010f8e 0x10ce0c98221007e) (w 0x16ea132c2650549 0x8ac2dd42a580ee 0x11b61c2892488d3 0xf3410d8c370b39)))) (q (q (q (w 0x1eaa10dc04307ea 0x24143e4446f82aa 0x73c53344a189aa 0x1a8c2ed458d82f2) (w 0x206c66587c68baf 0x5543dc46a39026 0xc9403886e291a3 0x268c3fc495d8bce)) (q (w 0x205c2bf847f0066 0x10f41938381070a 0x25042dd832906b6 0x1bc03a87c708c6) (w 0xdbc069896101ea 0x207c3af8925090e 0x16fc234435b883a 0x123c3af8c74887b))) (q (q (w 0x1d7c46d435b86b6 0x2674092446987b6 0x185c363803904e2 0x26435289b50c36) (w 0x9c424f8a3684e3 0x12f45ac844b0732 0x1d7c40a87e3103a 0x11fe1ad817508e2)) (q (w 0x214428f831f117d 0x25d42df86070bb2 0x268446a83710802 0x13ac23f86ef0de6) (w 0x11fe1d8835b02ea 0x236c5ac83d504e1 0x1d7c40a87e3103a 0x25cc1ad817508e2))))) (q (q (q (q (w 0x109c688427191ee 0x5d43af8271097a 0x23dc4b9897b06b6 0x11a4412847f1042) (w 0x11a441242719026 0x98c5cc819888d3 0xc9c20b875b12ea 0x6d423482db0a5e)) (q (w 0x2084275851b10fa 0x207c13883290662 0x279a0ccc35b02ea 0x235438541b58e1a) (w 0x242446d8399093e 0x207428185c118ea 0x14d2138c75f102a 0x10b449344178ebe))) (q (q (w 0xcbc2844469880a 0xb7c119432f86a2 0x16a42ec82510e4e 0x1acc2e088710ce2) (w 0x2d34234832f06ae 0x20543f1881d1042 0x31d41cc80b901fa 0x2a8446a875f11b6)) (q (w 0x24344d989090552 0x32fc17042519046 0x6b4359870d13ce 0x170443885d906a2) (w 0x20543f1881d093e 0x102400841ad8732 0x181c1388828865f 0x9c63af88e5104a)))) (q (q (q (w 0x20745ca85c10369 0x6b441141b5902a 0x140c39e881b06c2 0x236c63a8817103e) (w 0x6b648488d50ebe 0xda4216835f0bb1 0x205440e881b06ae 0xe6448488d501fa)) (q (w 0x11ac0b2837507ca 0x2e446d83e90ede 0xd7e3af882518ea 0xd7c29d8699065d) (w 0x31d440a881d02ea 0x236c1f289091336 0x14ea1afc8250ebe 0x206c04780df0c16))) (q (q (w 0x1f1c1b088fd024a 0x2ce43c684f10066 0xd0447188d9079e 0xf943b781ad06be) (w 0x236c20b861f07d2 0x20742818c7511ee 0x207c3af88150fc6 0x6b451b8825102e)) (q (w 0x113a0d6c271011f 0xecc3434117822e 0x24040d581e506a2 0x20140d28b831916) (w 0x45c0ba88e30f1a 0x266c34781510f8e 0x2b1c46d873d0926 0x207440d8c751212)))))) (q (q (q (q (q (w 0x207c3af88150fc6 0xd5a08bc0b901fa 0x20145168c8b06a2 0x3f440a881d01fe) (w 0xe6448488d50172 0x3fe3af8c7511b6 0x45c238881f11c6 0x23c1b08250834b)) (q (w 0x1dbc1ee8817011f 0x5d4235839d02ca 0x11c405c881f034a 0x6963af88db022e) (w 0x11c440f83b1011d 0x159c243408f822e 0x23c40b81ad1042 0x123c40f88e302ea))) (q (q (w 0x24244cd875f18ea 0x45c0d280b901d6 0x23e08b847101fe 0x2e40b287e10739) (w 0x23a07fc08f1506 0x14dc18541179506 0x181c4018829197e 0x1a3c1f483e7104a)) (q (w 0x207463a8ac711b6 0x1dbc3af88150fc6 0x40405c811702ca 0x89407780c28203) (w 0x23941ee88250ede 0x236c1e98c75091e 0x151c41140c38ebe 0xaf423d88cd0b4a)))) (q (q (q (w 0x84011876f102e 0x260c07080350072 0x332c019890d13a6 0x114c46b41178ebe) (w 0xe041e583cd01de 0x30c1ce8817017e 0x2a0c61287f90172 0xf4c63a848f011e)) (q (w 0xf8a05cc75f11b6 0x2407f876f0c16 0x332c53581170922 0x31d446d80b91036) (w 0x20743e381011026 0x23c3af88150fc6 0x984126408f82a2 0x1d7c54388168173))) (q (q (w 0x21fc14a8870817f 0x1442061c095008e 0x2b1c495868f0cbe 0x24e427840ff85ae) (w 0x45e2048a528203 0xfcc27880f30141 0xdac14d41a58c0e 0xd0c55180ce835b)) (q (w 0x1ac56781af0ba6 0x814074804500e2 0x75449c880d127a 0x181c07981ad09e2) (w 0x5541ba40cf866a 0x1d6400c87ff19ce 0x339a074c0f301d2 0x2014178813b06ea))))) (q (q (q (q (w 0x80440588f3026a 0x33c0c980f301d2 0x33e19a81a50c0e 0x3cc32a820111e5) (w 0x696148830881d3 0x82a0d7c0f30eb1 0x94627880450eae 0xb3c4c9868f0349)) (q (w 0x61c0a888f304ee 0x4ec405880504a2 0x4e4623808d16ea 0x946182804501e6) (w 0x754138c4f114e5 0x1d6465d8608852b 0x814128832101e6 0x33e1288295019e))) (q (q (w 0x80419081af0309 0x33e12880cf0326 0xcac0d7c80b1009 0x82416081350276) (w 0x6bc1834295859e 0x6be1678295041e 0x2a4214ac0e91271 0xa542788175156e)) (q (w 0x4ec3808c2e857b 0x4e409b80d301ee 0xaf2182c90d13a6 0xa540ba8305011a) (w 0x6bc074820b041e 0x333a074c0cf04a2 0x33c07481970202 0xcd2080c33504a2)))) (q (q (q (w 0x2bb40d241af8116 0xa562ad86f484a3 0x1a8215ec5270bb5 0x13ec27e830592c6) (w 0x140427d888c8643 0xda611585b886bf 0x1e621b5c08d0cf5 0x23404a87d513da)) (q (w 0x1edc1c582750d9e 0x26fc11587ff0a0e 0x60c0c088dd0c8e 0x140448d881f02fa) (w 0x199413f439d89f6 0x16a41158871050e 0x221427189090552 0xcd44b18cc718f6))) (q (q (w 0x13fc27e84fb1232 0x6040be89b7073a 0x21c41ce427f8306 0x5f40c187ff136e) (w 0x2c8a13fc18104fe 0x83c112877b02ba 0x1dec0ae893e873b 0x202c17e43b387a6)) (q (w 0x26a46098033148a 0xf4c1d983f510ae 0x125427e839d0b3a 0x5f44db827f10ea) (w 0x331c44281830302 0x9b43ff84ff09f6 0x9fe0c0818302fa 0x13ec13f8305103d))))))) (q (q (q (q (q (q (w 0x207a13fc33509fa 0x140c32883058d42 0x130c43a898d091e 0x8c4182439d85ae) (w 0x154c44284e30b52 0x2424154839d038a 0x13fc27d835f1232 0x5f44db827f106a)) (q (w 0xc1628181830302 0x207c3ff80ff06bd 0xc14441833512c6 0x9fc41a84fd09f6) (w 0x60c0c0817d136e 0xa1c24040ff8c0e 0xc16148837484ff 0x1ffc07f83751111))) (q (q (w 0x604136817d0306 0x33ac01f808281ff 0x57417e8a450f6e 0xc8440f80ff02aa) (w 0xcd40c0818302fa 0x4ec017861c8107 0x1bac51887de81ff 0x115423288f482fb)) (q (w 0x20c19341818106 0xbf604188e28307 0x29d2190c083154d 0x20c59443278106) (w 0xe7604188f486bf 0x6121d9c08310cd 0x20c45a41858106 0xf8e0418bc68797)))) (q (q (q (w 0x24a21f3c08316f9 0x20c39544178106 0x11a60418b2488ab 0x24ba235c0830d05) (w 0x20c524447f8106 0x13ee0418c1e8903 0x1b8a27ec08318a5 0x20c60044ff8106)) (q (w 0x76604181d88a03 0x9020f1c08303c5 0x20c65642418106 0x146e04189568a13) (w 0x2dca1fcc08307f1 0x20c614452f8106 0x15fe0418a288acf 0x3320f5c08303d5))) (q (q (w 0x20c3bf40cd8106 0x8e604182388ba7 0x2b0230bc0831975 0x20c5c646478106) (w 0x197e04189028ca3 0xd82341c08316e1 0x20c35643618106 0x39604180e48d0f)) (q (w 0x42a356c083145d 0x20c695410b8106 0x1b8e0418cfc8d8f 0x283a041c08312b9) (w 0x330c05e470b8846 0x2982386c3990176 0x201a395c8430136 0x1ab23abc313062a))))) (q (q (q (q (w 0x2ebc1e046ad8162 0x23dc2a386bf038a 0x1d6e18a8311061e 0xf04456804f0e01) (w 0xc4418788f70d7e 0x1d6c10782250ee6 0x12f2027c841066a 0x1f2a3adc0f313aa)) (q (w 0x69409d814912da 0x1bbc3ad8339059e 0x11d4372897f0d2e 0xc4c1888845092a) (w 0x180630085ba8eb7 0x2584211877b8672 0x181c427875b01f2 0x1d6e027824b066a))) (q (q (w 0x1d5c503873b0bb9 0x181c42782910b82 0x1eb23adc75b0eff 0x34c0af8a8105aa) (w 0x1e4402289c7026e 0x23404d80950f96 0x1cc4310897b0c76 0xc5411885ad0e66)) (q (w 0x23e442247318626 0x4ec0af80f50f5a 0x2544e381370f22 0x1144158313011a) (w 0x256027875b066a 0x34c23d80f51089 0x1e6618983110f1b 0x57c14887230f59)))) (q (q (q (w 0xcd44b6813b1056 0xa3c54747b7809e 0x1e643db87911346 0x1b4434b867f13a6) (w 0x11404a863b0db2 0x13c3ad83350a72 0x1a341588308812b 0x19fc14886cf0292)) (q (w 0x18ec36c8697126e 0x2543e586d18136 0x211204ac75b1056 0x52457a803315e6) (w 0xc4417e83ed07a2 0xfb65fc83410626 0x84432186b11911 0x8a436b8773045a))) (q (q (w 0x1f9c01980431952 0xcd42818585062e 0x210c1f68791051e 0x13c3ad882b012a) (w 0x35c01787ac8453 0xfd43a7816901a6 0xf3c21d843f07a6 0xd04114839d07a2)) (q (w 0x504048811d17f2 0x25442183ed0f22 0xbe027875b1056 0x210c01786ad0f95) (w 0xbe0278335012a 0x452027c5671865 0x98a04ac3e301de 0x25d44e58b9918ba)))))) (q (q (q (q (q (w 0x20aa0b4c41d09d6 0x2112114cc0317aa 0x281c3ab816915ca 0xa44114868f12fe) (w 0xc4c1888607109e 0x213a0b4c02f1092 0x298c415860719de 0xdc34b8773044a)) (q (w 0x18ec56c86d90066 0x5240b488430136 0xbc4248313061e 0x2fe43688842845b) (w 0x13ac5e8865e84c7 0xe1c5f881d8862f 0xa442188450682 0x98c18b82310e62))) (q (q (w 0xbc4248313062a 0x13a014c22d1082 0xa441581d51942 0x210a027c02f1092) (w 0x298c0198ad902d2 0xbc4248313061e 0x134c1f6884282d3 0x35c16a88c50f22)) (q (w 0x1eb409e81691056 0x8b4420830f009e 0x1d5c5048228809f 0x166442788270522) (w 0xbc42481d50c0e 0x13c1128773028a 0x13c014882a809f 0xc4c1888d368053)))) (q (q (q (w 0x60c2208686809f 0x13ac43782db11ba 0xa601487fc827b 0x16fc4e881ef0b71) (w 0x1cec66685dd0a3e 0xdc436c89a10cfe 0x13ac189830f0522 0x5a6421802f1092)) (q (w 0x1f2c0b4808b0ff9 0x6f415d41ef8052 0x1a5c31081c519de 0x1e4437288270156) (w 0x188c20184750ab2 0x181c42782d7092a 0xa43e583130622 0x21242758083108a))) (q (q (w 0x5a40f7882b005e 0xc543c440298efe 0xf743b9402f8626 0x1d642ce827d0a12) (w 0x21442a785491082 0xd744268499114e 0x3c424783e3095a 0x1074188830f179e)) (q (w 0x3ac506879082d3 0x193419587cb02b6 0x21140b4882b05ae 0x1eb4189831115fa) (w 0x5a6303884f0a0e 0x13b457e80831089 0x213c189831102d2 0x321442141bd8c0e))))) (q (q (q (q (w 0x213c148802f037a 0xa4189830f0c0e 0xc8404684c88053 0x11ec3f587ca805f) (w 0x6f61898311009e 0x7be189830f06e1 0x2340de42299086 0xc3c47b8cff020a)) (q (w 0x2a8455d422d8626 0x212c18a830f1212 0x10aa131c8470052 0x1eb445783db02aa) (w 0xc44187848f0966 0x17742df859684fb 0xc3c45788411656 0xa44014884b0622))) (q (q (w 0x2354114841d04c6 0x23dc48486bf12f6 0x1cc03889ca8577 0x2f6c2d642db938e) (w 0x2343c689c6873b 0xc443958a610f96 0x4144bd87fd0626 0x50c1a343d191ee)) (q (w 0x1e44422882b0f96 0x60452b8c470162 0x23dc30f87fd082e 0xf44455834117f2) (w 0x4ac3b9434784c6 0xd1c02280430f96 0x25cc3fe80291096 0x13c4042434791ee)))) (q (q (q (w 0xf445fc8341068e 0x22ba042c2630052 0x210447b82638d7e 0xc3c014884b010a) (w 0x22bc42040858622 0x212c188830f068e 0xd1e47b86bf0052 0xad40de82910b5d)) (q (w 0x21043d683d91056 0x11ec23a88af092e 0x2c3c42782bb108a 0x21242a389110e2a) (w 0x1afc0828085068e 0xc54188830f11ee 0x1ff4014884b0626 0xc3c1ed83ba8053))) (q (q (w 0x21642183130622 0x6f6484899b03dd 0x13ac4d741ef9086 0x3d447687ca8577) (w 0x2c3c427827d090e 0x1ae438983db1092 0xc4445789cf0dde 0x107418a884b061e)) (q (w 0x2aec42382bb03de 0xc3c45786bb1542 0xa440a83150622 0xf4c017427d9096) (w 0x2dbc092402f891e 0x52401781fb0066 0x123c06980f50f96 0x7bc20e89210932)))))))) (q (q (q (q (q (q (q (w 0x21043a5827d1082 0xa440a81ef04fa 0x1e4414f8168805f 0xbc296838505fa) (w 0x17437f4169924a 0x5a413ec74b0166 0x20520b4c029102a 0x213a13ec02904fa)) (q (w 0x12bc16a81c50d6e 0x20ac3d685bf0e2e 0x9f42dd84fd01a6 0x2cc0f180f901de) (w 0x20540b4848f0492 0xbe20e802f0052 0x7ba0b4c9b10979 0x88c105402f805e))) (q (q (w 0x181c57e884e83c7 0xbc42283130622 0xf6c522872483df 0x7bc4258311061e) (w 0xaee07682fe84fb 0x21401480b31029 0x20521a3c1ef1096 0x1741a38029048e)) (q (w 0x1c221a3c029102a 0xd1c4238abb04c6 0x212c18a8311061e 0x7bc425808503de) (w 0x2160148815048e 0xcd2131c4eb07e5 0x2114042882b045a 0x8b64208843005e)))) (q (q (q (w 0xc4c188814915e5 0x214415802f108a 0x92428a8916868f 0xd1c3e580b5008a) (w 0x210401488150066 0x2af455d4347845a 0x105c069884708f6 0xc4418780b51296)) (q (w 0xa440a8313062a 0xbc42281ef1096 0xeee1a3822d1082 0x2aec42380b3082d) (w 0x1f2c02786e11226 0x210411683470776 0xa440a8315061e 0x7bc425802f108a))) (q (q (w 0x212a116c0851056 0x1b844bb81ef115e 0x20ac0178845009e 0xc44187822d010a) (w 0x57c054812e868f 0x251406987ad04fa 0x22bc35c89d308f6 0x20ac1898311061e)) (q (w 0x8b40178845010a 0xd1c3e581ef1096 0x9f2054c029102a 0x34c014881502a6) (w 0x36c3d6804f0f96 0x214415831308f6 0x1ae44e9802f108a 0x8b405480330782))))) (q (q (q (q (w 0x101a017c311061e 0xc541ce404f82c2 0x8ac017c02f0626 0x2a64d687fc810b) (w 0xc5418786bd0a1d 0x4bc0548846825f 0x2d40428285030e 0xa440a81bd1086)) (q (w 0x4be16a850a8153 0xac41438c511055 0x1f2c0a488c71646 0x2a842878187005e) (w 0xa440a80a91212 0x54e423830f062a 0x54c107820b0ff9 0x2a84019850f030e))) (q (q (w 0xc3c48488fd123a 0x2a43e58149062a 0x25420a9c08d108e 0xbc484822b1542) (w 0xc54187884702a6 0x121a017c029102a 0x262a0a9c38506be 0x49a0decbf90796)) (q (w 0x1a5c49b830d105e 0x1b64059822883df 0x316c046828703de 0x1f2c0a48085135a) (w 0xa440a81970152 0x282014c02f0ffa 0x37c092402f81f2 0xa462540858072)))) (q (q (q (w 0x78e0c981e28153 0x612114c8010481 0x514591422d8542 0x318441d41458432) (w 0x104421a848684fb 0x29f43ac8184861f 0x60a0eac1d516f2 0xe1c426431190d6)) (q (w 0xc5620a8c0c8627 0x1f3a1a3c9330899 0x5e40bd8c330576 0x12545c084ce8577) (w 0x124c2488a9686bf 0xd9c5f743bb8052 0x2cc5b1436797f2 0x138c2d885468783))) (q (q (w 0x5360a687228797 0x13ac4a08b350cbd 0x60c32f8bb087a3 0x100e210845c87db) (w 0x1c7c0eb81930309 0x125c15944118c0e 0x1c7a20acc7511b6 0x12f2215c31d0c0e)) (q (w 0x1d141598973092e 0x46400c85d9088a 0x6fc064813b0bf2 0x10ac0c285310382) (w 0x16fc20889d10a3e 0x16f44ba824300d6 0xc9421089f50bca 0xe8c1cf84031506)))))) (q (q (q (q (q (w 0x25642ba888b0706 0x21ac1e883ed063a 0x28041d941c189d6 0x20ea1d9c4eb0842) (w 0xf46451882519de 0x105a0e0c1c10765 0x14942ec43b3811a 0x3942e7897487db)) (q (w 0x214465853a81cb 0x236c63a861f07ae 0x1602201c02911ee 0x5e4111859d0c0e) (w 0xcc06981d48823 0x28f2215c97d0d1a 0x10fe42e84359626 0x110613a89a50245))) (q (q (w 0x1d0a222c48f0979 0x74c32a44af9432 0x174419541d385e6 0xe1c084885c8993) (w 0x8241be81f50f02 0x1a3c4608b3d0066 0x6c40c28b7703a2 0xa04142828704ce)) (q (w 0x26bc27685bb066a 0x1dc03a806f01a6 0x1ef407c883b0fb6 0x42607780f516ce) (w 0x77c0d380c71679 0x13243d8861f045e 0x23dc48e84bf13d2 0x20ec3ed88870fe6)))) (q (q (q (w 0xa45b385d10f7a 0x3d40698109018f 0x2412084c0ef01f2 0x182c30881890526) (w 0x247459e80970042 0x19e416e82d916ce 0x242425f8c9d0c3e 0x221c3f9823111ee)) (q (w 0x20ec07a87db01a6 0x225407787bd01f2 0x7460148109104a 0xd8449083a503f5) (w 0x179c4a0878b09da 0x7d603b807500de 0x7d4117c47710d9 0x3d43ed80d30066))) (q (q (w 0x34c40e88109104a 0x68c07a87db01a6 0x12fa084c0ef01ea 0x20ec48e84c904de) (w 0x26b441281d18ba2 0x1d403780d3066a 0x2d9c08487db01f2 0x1ce2084c0f501de)) (q (w 0x123c020428198c2 0x2f0457b8b1285b3 0xb5c25588a285bb 0x1f6c0a482510ba2) (w 0x108c0848487091e 0x12ac2e843619076 0x1a5c41283d104a2 0x121a1e8c4bd0df6))))) (q (q (q (q (w 0x142621181090976 0x108c08484ab06fe 0x28c57b87808a17 0xb5c1958ce102ba) (w 0x20ec66d850b1146 0xd86412836104da 0x3424285c1490fb5 0xd861b085090276)) (q (w 0x121c1b0824b0ef5 0x236a1b0c4230212 0xede47e8a91076e 0x524436879f0126) (w 0x174452084be8a13 0x2704001450f9076 0x12c4066827b18e6 0x1ac1b0816503ee))) (q (q (w 0x424255823b00e2 0x1afc21a427b80f2 0x10d642e889511ee 0x10d621a81971589) (w 0x339c0c88c990419 0x1e040248037086a 0x143c25588a304f6 0x20ec03c822b0212)) (q (w 0x1f6c11d886d10ba 0x2c4c1de423b866a 0x4e409d81630066 0x1c4084823b1a12) (w 0xf4211dc85d00f2 0x4ec243827b891e 0x1ef21dec1090c4a 0x10d609d816511be)))) (q (q (q (w 0x2543de8b6711bd 0x8ac21a80c9002e 0x2563ed807100d6 0x12ac2438b6704f5) (w 0x1f6c04d80951146 0x1ac08483bd1676 0x209441d807900e2 0x93412f817b0172)) (q (w 0x21b411d833506c2 0x121c2478318812b 0x1e40848ac70dde 0x1bfa05cc09510ba) (w 0x1e4038823b88d6 0x336c4b8424d8212 0x4242358a9884f7 0x2e603c80710172))) (q (q (w 0x1c455a84fd090d 0x267a18cc0790212 0x1f6c09787bd0956 0x260c3968335138e) (w 0x20ec038822b121a 0x42403c83610932 0x27ac0cb863e877b 0xf42235c335086b)) (q (w 0x1f6c243848f0292 0xef419a89c708d6 0x2e424c84f100e2 0x2e61b080790212) (w 0x21b4222805b0df5 0x11a43948ab319b6 0x29e202dc7db104a 0xd8447d829105b2))))))) (q (q (q (q (w 0x9144128a7900b6 0x1c408489c70a16 0x142a02dc0790172 0xcd216cc13b0266) (w 0x3043de405b80b6 0x3064518825091e 0x33c06685090fb5 0x3040e9810d1546)) (q (w 0x75449e858309de 0xd8419a82d9156a 0x21741228a7900d6 0x2e402d8319141e) (w 0x2ea4084807100f2 0x42403c805b141e 0x17fc49e40c18172 0x283c53c80c1066a))) (q (q (w 0x2e4084807900b6 0x21b420089428183 0xa061228280819b 0x268a063ca41018d) (w 0xb665cd81970792 0x12341408003066a 0xd84084849909e2 0xef628c88948633)) (q (w 0xef21e8c47d08a9 0xf3c271818706c6 0x19e419485ad04f2 0x24344848cff0e5a) (w 0x107c43684010136 0x226c03989c70fb6 0xd84084865109e2 0x2254271839c86c7)))) (q (q (w 0x10041b18825086a 0x1944278889b00e6 0xe040c183610212 0x1db458b43638832) (w 0xf0c104800d041e 0x61c0e281c9055e 0x9f444a89a30e3a 0xec43f98281086a)) (w 0x226c03989c70fb6 0xd84084865109e2 0xa4019836306de 0x73b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1080990366687961120),(1,16108011703),(8,103375185313601849316196424),(12,1277980),(13,138552022368349),(14,450647957179610338971116322833),(20,67),(23,1058466321506164911),(30,995415378846400626),(32,63777848885280),(35,63228026216470),(39,788217356501598353),(40,10201727009),(41,6899870500373311791134),(42,101167352111254),(44,8117414171977224265882),(45,1080984320985161840),(46,1040449723704721522),(64,64382089098023535004270728),(65,124259512541298),(66,10551947481160811274251),(69,118210050777247),(71,119309226369078),(74,594277415441740740236416327792),(79,571983612963129055019895357466),(80,1058448729051619482),(84,15089589791725851959306),(92,1080984319575875696),(95,131955221250102),(96,131956093640816),(97,9298140861096138301465),(99,8855274911783164207216),(101,1589839391898402848),(102,103372012978092501272813599),(103,571992982581065577735075782771),(106,8296213649545309759541139105619982),(113,8634058098081557733406),(114,1058472920119418994),(116,571992982581097104582607364211),(125,123616354679162591376637986),(127,66498447062040091559067681),(128,8523359635189951357043),(129,1080983767806247005),(130,3514715),(131,1058472916629209118),(132,131956093444208),(133,1040451924875534486),(139,12618090910408098897945),(143,563013731203121184),(145,1288047087694594070),(146,1288047087694594062),(147,1288047087694561294),(148,1288046537603203086),(149,193521630044177),(150,8634058129426230091926),(151,1414162721943052317),(152,1540294300586926150),(158,8892389116448727556210),(162,62126165319697),(163,50582836731921),(166,1441184320109912089),(167,12416163955),(168,12215115830),(169,581898317464849825275187888282),(171,86871620321313),(172,5301805073),(180,23019094048),(181,1053962723758031002),(185,37783175096029308653264927),(186,1753174),(187,14905419600110310195234),(190,76170370127770295754121246),(192,8006855315719552426126),(193,14228750536),(194,12081004712),(198,1324087979945549830),(199,1324114368224616454),(202,8892371075658583056529),(204,4766908530817115286564888622915607),(205,563013179366899744),(209,10604478497),(210,175925887426592),(212,3568508561317665513105349144517811958295216138),(214,72544072590570979570532511),(215,14429937823),(218,7626636658930503076377584271425590),(222,1040453024387555530),(224,1058472920454709362),(229,1342104577746755594),(230,1819512526527094794),(232,594267439663483196602566565914),(233,129205167038621),(234,1058448728514576526),(235,8707921672960638042284),(236,1085484072322023622),(237,8633913997743868960919),(238,7969961801733878521992),(241,1085494515534733454),(244,113260301500449),(245,98967926169768),(247,130872677081337733121826838),(248,1080994218401956027),(250,8486488680432690905202),(251,623988277582909994478114914452),(252,1135037413930401981),(253,1058466322915647630),(257,792729752825061391),(259,792729752825872427),(269,5111763977948954719381432126767249),(276,562081301574764766021884788850),(278,833266547921584281),(279,72543444887774695153459226),(281,1378133375436881971),(282,282280554095039643588458012712),(283,1378164162030895155),(284,72844680538322124993282214),(285,66196621669721826150006934),(286,100617462112370),(288,6936818041063652671602),(289,12148170866),(291,102816619053134),(292,12282388594),(293,12550824050),(294,72543629819169217130684528),(296,50581561860128),(299,69823841746828046554751146),(300,930968390449340089580170838082),(301,68726725247035),(305,8855495628298892206194),(306,103916265455784),(312,8634116675671562698867),(317,1135039059707453552),(318,1080964527627829306),(319,12282282041),(320,8855491100510008852592),(321,8597025012095827361942),(324,6368961373795883989433495803322417),(330,4612203994514123972650),(331,1441184319908610073),(333,8855477611151066710158),(338,134152365236338),(339,12416630936),(340,3449203),(345,1080983771161509969),(349,9298217461878128713842),(350,1693417238478389289),(354,2176968032515577339926),(364,579425762190501391540126408879),(365,71032915230462858631528562),(366,8855153312394000908369),(367,14020088509751536082989),(368,563013182924087356),(374,2515266397298923014271456770277404),(381,203417369329699),(382,119311441690777),(386,7583752224),(387,4026990640),(391,8486488680436583743642),(392,9335070433024010682482),(393,8670956121173276180594),(394,7933059316282608001174),(395,8892389116448593272946),(396,8855423559161592864880),(397,14794739153262386675778),(400,995413729243439254),(402,15167873138),(403,968389382297403545),(405,4026990624),(407,846849518568709254457546358856),(409,1441281085924638752),(410,174),(411,59485062437019639940397353020015870024),(412,103366643630194),(415,3691380761),(419,56826525291048662981566872938096967686),(421,563013181514416160),(427,2515266406971510306941989988876316),(429,986406528108871734),(430,1049459124130234482),(431,563013732344225824),(432,131956093108336),(433,4868320586392082749352891999191090),(434,522479686497214496),(435,1040455773166624969),(436,134155586125875),(437,87421509443607),(440,188022327492678),(442,7583760416),(445,129207314800733),(446,1058442131310518414),(447,131951865233441),(453,311),(454,1053962173465305230),(457,8523287577596651708530),(458,1288077324264357913),(461,277331515939638287204440408098),(462,4868320586392082749357292260294671),(473,1040449725315268631),(475,391856600438267926),(477,307044495029306095980255969332),(479,1504246261309030414),(480,1040451924875927735),(481,517972787932479526),(485,8117553743979696939050),(488,8154447284910385479822),(492,139100771557490),(495,1139531115805499549),(497,121510733349021),(499,139103053611165),(502,206715971493961),(503,120410684514446),(504,15052993574142812373024),(505,1080990919330029743),(507,72845344589573134576918664),(508,132505379938449),(510,117112015798416),(511,32438948806682),(513,247615513834305568113009352727),(515,788217906391629969),(517,1522266157846528083),(518,1522279351986061395),(519,465561775529117575924014466722377843097634),(520,72846414752957380297089193),(521,118211795902578),(522,1080983771161034781),(523,1040449725315334286),(525,14295916658),(526,120410953375858),(528,14430134386),(529,14698569842),(533,708172733763010338040922243103),(535,2028471240184721324206693374050310),(537,1040427732532715665),(539,1103500118286581875),(540,10551893412126692425745),(542,115456573587507),(543,827016489392518039677338050574),(544,16926990841650492131721238),(545,1040432130981044275),(546,23624130592),(548,120960977182834),(549,23622975520),(550,188022327492630),(551,103371201177208933120139334),(552,1540278906820018198),(556,66196436616743308373516302),(564,1139531116342476954),(566,8670960626972464095346),(567,102265050841121),(569,106397794961001806547247174),(570,1558296054712647754),(571,391843406298734618),(572,1558296054712582170),(573,1558295504352788506),(575,977399330801049742),(576,132505379938511),(577,7748465774756885626994),(588,1058466323049865370),(589,69521277926230652866912298),(592,767579045237236939775961128998),(594,15052993575241854238749),(596,61484137663792735386316477421599547419),(597,1139531116342124698),(599,1040449724912812182),(602,1080977170870444062),(603,6936818032816577257612),(604,117277610869219154427379729),(605,1810464),(606,23623073824),(607,32989308665882),(609,68727262109756),(610,106394770212927811797835808),(611,119857237147681),(612,8855274910680699306016),(613,827014676889565655717609332750),(614,4612167953620597448730),(615,193522435842080),(616,1504245711217238030),(617,3210048751038095417370),(618,11437373169657520111647),(620,10200817688),(621,193520221159456),(622,27649507360),(623,2213825479221526577166),(626,67133518563449852033142546417290903586),(627,194621209362531),(628,1657393389933232205),(629,129208120270962),(630,15705358563),(631,15436898419),(632,15705333875),(637,121510599155912),(639,986406526230118514),(640,986399382491603098),(642,1630361895557636173),(643,8389066781),(644,8855401009271242612767),(645,131951999451169),(646,481935193277063238),(648,1072109273214080734491128037431),(653,8892389088408227872910),(657,12765561280205473407007),(663,4482848325663525781442146834940040),(666,1712160),(667,309515235955505238910819368977),(669,14315123812294747291714),(670,252569993078367505851036745734),(674,563012081130143773),(675,58830449360938),(678,130305953980587),(682,129206643695786),(690,1396172513025007638),(692,277331515939561726010775109666),(693,118209782366374),(694,307042983687456028022492430370),(696,8523229028602338467990),(697,76170997623352613364146330),(699,100616455323807),(700,103366643654770),(701,277328794048578585831271579664),(702,70730646931632093517963423),(703,995414828620832910),(710,8486344547104082747565),(714,62129386946608),(715,16375799922),(717,1085494518957351078),(719,1666451723256750181),(720,1058470170803519662),(723,134154915864690),(729,16443400371),(730,124808731189362),(731,130300517253179),(733,134154512908402),(741,13724936101522781667380),(742,1139528917520367730),(744,1080966175620202557),(745,116562259992721),(746,138554908508340),(747,522474735406612512),(752,932341891634348191),(757,277330306866190676790396420130),(762,120960977617055),(763,15168397426),(765,100954161428869262558674958),(768,995410979054829682),(770,896344759624742151614636867626),(773,1751936541212622854),(774,4026982432),(775,1769950939722104838),(776,14315123789751604543522),(777,282280554242613596177798856738),(778,1823994135250550790),(779,132503232192687),(780,15089887040847405711394),(781,123615100291544634567647238),(782,86871888756769),(783,3514655),(784,3547451),(786,55616786528941771532173456),(787,132503634411578),(788,16926990841650492131713038),(791,7505070978810781986970028349177906),(792,14462634693044667080710),(793,10551947470165694996494),(795,3514649),(796,3547417),(798,103366643867805),(802,123617277192004462493057056),(803,8523382166934332252302),(804,972895730301067417),(805,14499591230488700059682),(806,4026990623),(807,14794739135668052885538),(808,1058466322848104590),(809,3187043),(810,12617998506),(811,117570471193471488694116358),(813,127008761258150),(816,30225285546889652440727562),(817,32040223802816536584192010),(818,12282355879),(819,3350827),(820,277328793864097631546246447120),(821,15053106169082238533698),(822,3186995),(825,3350835),(826,2892087),(828,3449143),(829,87421510402081),(831,3547447),(832,3383611),(833,120410819068061),(834,1040455773166624934),(836,837748700964577338),(837,2515266397298923009767857142906908),(838,10551929453568162258970),(843,3547457),(844,3187015),(845,1085496716705767594),(846,14647165200672710262850),(847,3285329),(848,1884343),(849,65893320177534707198853134),(850,15052993570294320398402),(851,4206317070399367184467),(853,87421577461793),(855,1135020363647705166),(856,277330306866150144393750085666),(857,14942313105852063088706),(858,2066251526631850197006),(863,3514703),(864,7600878292668978028559),(866,43432789884945),(867,76470461755878696518033545),(868,1139532214310420634),(869,391851652568793113),(871,11437373169657520209951),(873,37480906774665699646783520),(874,1441254696504721440),(875,1288059732078305294),(877,30790016974870),(878,14430150809),(879,12282405017),(881,7933018773990558343304),(883,13355924648406880313355),(884,47833453879327),(885,1135026963468754974),(886,963872580207853600),(888,1085481321395208337),(890,517973337956999210),(891,10551947470165694996502),(892,111225787617547597250273360),(894,8117288054694580789388),(896,3691380768),(897,1558314196654440474),(898,32039412254177977467789318),(899,175930249486368),(901,1053962723153625202),(902,3122240456194974104802940117492367162062487558),(903,1139531114798792861),(904,8855256894083166822423),(905,3416427),(906,3481963),(908,51509653890049997393332488773183012898),(909,16926990841650492131688462),(910,517972787932512298),(915,259998541189180248672323338274),(916,9335038905074752634913),(918,3416435),(919,1053962173465280654),(923,309520375071023889232731373602),(926,8389353504),(927,52895743897821114932658202),(928,120960977658043),(932,12987489698381862674464),(935,360305564456271894),(936,414381199000338458),(937,193521630052369),(938,1589839395187032124),(940,102816485294234),(942,129758144512187),(943,12214255649),(944,76170997447705630625464474),(945,517970588104056911),(946,6973711533054328791094),(947,1080992568865276009),(948,138554908549309),(954,113259361976353),(955,7584145464),(961,788217356300238993),(963,102815746965618),(965,1035946125620854898),(970,109412029908202684592807978),(974,128653061865505),(976,16443408573),(979,15168135282),(983,8855256897383848738846),(991,96723363565939879458504734),(994,1135022565288525917),(999,1058448728514576498),(1006,277331515939561726011110653986),(1008,87971601817753),(1018,11585118278274758623263),(1021,10671595673),(1025,175924612169745),(1026,12215058489),(1027,1666400589322141778),(1028,1058472919582457970),(1030,1058448728716075162),(1031,1085496714558021798),(1032,1135007165749575709),(1036,68723436552224),(1054,103366643671154),(1071,9334998371030180708458),(1073,1441182670305615901),(1074,37782289436121743336136726),(1076,126454441230369),(1077,1139534964968824946),(1080,8389550136),(1094,16376414322),(1096,1085468127255675049),(1097,1115127104275570395223909618900013957127421958),(1099,120410080764018),(1102,134153036587122),(1104,1135031363327901810),(1106,9298176929482153582706),(1108,9335110967618539217053),(1109,127008023109787),(1112,963870386419859479),(1113,196819561537571),(1115,8707921672962785788108),(1116,1135031362992357490),(1117,517946396499173398),(1118,1139534962686836850),(1120,3383583),(1121,2629919),(1123,4026925088),(1124,1139513522008613021),(1125,117570471175457090184601610),(1126,1058459725644046478),(1127,932357836364963985),(1128,126454307012641),(1129,8855419042361449373723),(1130,3449209),(1132,1080990919330291919),(1133,655392),(1136,968390482211307670),(1138,7583948832),(1139,47832447205401),(1140,1139531114798727325),(1141,63777043578912),(1143,1445724207648178236),(1144,13651113095330943262770),(1147,428),(1149,1135039055345377392),(1150,17594266599438),(1151,3088695),(1152,950328),(1154,11437499272096421175334),(1155,8296213655892576140887563882840074),(1156,420),(1157,594245071879327059109264850984),(1158,416),(1159,100615985537169),(1160,424),(1161,3481959),(1162,10604380193),(1166,17594266632214),(1167,7785554023),(1169,68723436568618),(1170,990912328974811250),(1171,63779392733266),(1173,432),(1174,101167351930994),(1176,842274297670320242),(1178,1035945575932575886),(1179,3547423),(1181,279804675123404140096965189666),(1182,1058449279075868826),(1183,6174670880),(1184,986407080079573106),(1187,1035927981598785678),(1188,8486434619096563007647),(1190,170427993702438),(1191,55617339480852335115362330),(1193,15089999657227509891106),(1194,1441220604195176496),(1197,2028436574840827119644608366379039),(1199,2629947),(1200,120960977428594),(1201,1044962122311065775),(1202,68727195140188),(1203,138554908508349),(1204,1139513522008596634),(1206,932341340871843994),(1207,856725236208822013031818412063),(1209,3514721),(1210,1099007517198532722),(1211,3481935),(1212,50029859676182),(1213,3514711),(1214,10551929453568162258958),(1215,3383643),(1216,1080947483117223969),(1217,3416379),(1218,10552501410720838311962),(1219,118208171581473),(1220,120407194804366),(1221,1040449725382910154),(1222,68727195009084),(1223,1139531116141191322),(1224,3506207),(1225,3383607),(1226,63775701401632),(1227,176475307655206),(1228,11409670193),(1229,3449175),(1231,916151800253308249208303517746),(1232,3383639),(1233,1053944579131490446),(1235,1085463728604979342),(1237,72845455256526777952116878),(1238,1040432131183337622),(1239,124259512279154),(1241,3416445),(1242,14315123807345938333762),(1243,1135006073687965820),(1244,12617998509),(1245,120407261962393),(1246,102815075917977),(1248,571992983282041853086264336499),(1249,100615380738099),(1250,120411020517526),(1251,932341340804694166),(1252,70730646877534465519370282),(1254,120410952958111),(1256,1058473471284396146),(1257,3416411),(1258,102814941667361),(1259,846779546565034098),(1260,968388282987126926),(1261,1085494517078286505),(1262,1040432130981970062),(1263,50032946708506),(1264,138550948626493),(1265,819741997626818590),(1266,94909974516707936260407322),(1268,32989308600346),(1269,1040432681274695830),(1271,8633787858466026315806),(1272,8043618172539943247899),(1273,9297870661063897899023),(1274,124259243876466),(1275,3959816221),(1276,118761685950647),(1277,1044962122311000233),(1278,129208119681138),(1279,517946946456313882),(1281,12214255646),(1282,1044962121573064870),(1283,3383667),(1285,716158662750707862),(1287,1053962723422486682),(1288,571994192503022884788084400151),(1289,6715326480294837747742),(1290,4612208486565724749856),(1291,4612208486565456117789),(1293,103916131229862),(1294,3039543),(1295,119856431841313),(1296,968391028141899890),(1297,102816753819802),(1298,1040432130981847154),(1299,68727262249020),(1301,100616455315570),(1302,206715904237624),(1305,1134993975368638494),(1306,11812552870),(1308,1693422187086413880),(1309,13208386732862775025702),(1311,8707921672962785812686),(1313,193522435358749),(1314,1245217),(1315,1053962723153674399),(1317,1504264403250921486),(1319,119857371365409),(1320,206715971100697),(1321,1540278906819895321),(1322,1080977172749303840),(1324,986391134678106271),(1325,927827290380279867),(1326,9335137998015013806255),(1327,990890335050899596),(1330,72542264476330953554747414),(1332,128653464518689),(1333,409860003831472150),(1334,120410953302203),(1336,409845160357371918),(1337,1040455773099507878),(1339,8043618185727237677083),(1340,120960977617083),(1341,1585329197416046624),(1342,842269349196808334),(1343,96218677321870),(1344,11585073225236054728730),(1345,14564303000),(1346,788222854663643278),(1349,8670987648019868508330),(1351,1396207697464320022),(1352,5839044630),(1353,129207382008015),(1354,14765744330),(1356,1035946125889749142),(1357,972895730905194646),(1360,3449191),(1361,8375664084311025746090),(1366,101716571013289),(1367,8670987648019868377263),(1368,138553096110173),(1369,118211594494102),(1370,120410617782426),(1373,1612350795918622790),(1375,139100771688618),(1379,413),(1382,11812520078),(1383,1139535512979595432),(1384,1139539913509036205),(1385,990895282853224588),(1386,9298240006267967611082),(1387,119311374598343),(1388,26297162157928485549760526),(1389,8597218666330316988586),(1390,7584055375),(1392,481935743771099215),(1395,100066161795102),(1396,10551893412126692392977),(1397,282280554353321082217820389410),(1401,27506087995559712257204238),(1403,87421443293329),(1404,1040428282691272873),(1405,15503655095),(1406,68725584314442),(1407,127007620407462),(1408,1053963273782280396),(1409,15503646777),(1410,1441220603993653277),(1413,1441278886632980512),(1417,131955220938833),(1418,118761685926047),(1419,23576488605834182997917702),(1422,134702725243050),(1424,1855545174051389472),(1425,3758489632),(1429,1040449725517127830),(1430,120402764980251),(1433,8670956117324985655441),(1435,1139539913509298381),(1438,10551803340134145040398),(1445,103371644007166290231484498),(1446,8634112154473641828406),(1447,26296202859679909463449626),(1449,986372986628210710),(1450,1657386792527921231),(1451,1085494518957400233),(1452,193519348686880),(1453,50581561868320),(1455,1058470170803527855),(1458,753744),(1459,1080950782457413665),(1461,287),(1462,17044175241230),(1463,19260997664),(1466,113811198836895),(1467,1441184320109928477),(1468,1058448728514699406),(1476,932346290217803935),(1477,118761685827735),(1482,14942425704639981224002),(1483,8671005645374336917646),(1484,1085496717980590253),(1485,1040455772025577647),(1486,1135020365459718225),(1487,1053944579802652841),(1488,12765664862997775466522),(1491,1711436585663037499),(1492,15772115115),(1494,65289410557456870878118033),(1497,13892837519),(1499,34456821090472030252384262),(1500,8855274888140710928435),(1502,15503646887),(1504,113810125045910),(1508,8043600154838469697559),(1509,16174686353),(1510,123616354638624696366809105),(1514,1441220604195176480),(1515,1441220604195110944),(1516,96768767614991),(1519,96723363809133163582980128),(1520,8389353552),(1523,11843201539279130247199),(1524,1139513520800653469),(1525,932332544577454225),(1526,9298240006267967594703),(1527,1044962122311327951),(1529,120960977592525),(1530,100616052662429),(1532,127008090284239),(1533,103366643630231),(1537,11806974655902626807840),(1538,70730646931632093518160014),(1539,9335115471769533120691),(1541,9298001285247925452954),(1543,1711436585595797564),(1544,936862535235526801),(1545,68725584298016),(1546,15089945614031377539106),(1547,1612345298024587305),(1549,100616052662414),(1553,70730683825120790760251596),(1555,86441553801713007995387935),(1558,127005942538415),(1560,145657469730896578290034604044681839108122),(1561,129205234262191),(1564,62871780364736984255660168),(1565,13873086550601439871092),(1568,124806650757288),(1569,129207314800791),(1575,68724845707293),(1579,1441182120080048145),(1580,120410617364555),(1581,1040432681274720431),(1582,1085494518957334697),(1583,56630687948822),(1584,1080966727188471920),(1585,9335133469124001595504),(1586,8523364137141049614495),(1587,11437499272096421175318),(1588,1139513522210095258),(1589,102264782405689),(1594,753696),(1598,116010759012502),(1600,1441184869798633497),(1601,1040455770481967273),(1603,8043708259925788049435),(1605,852024),(1606,792375319070627035314632597536),(1608,1825612478804273427332050008104975),(1609,129205167079578),(1610,206715971313737),(1614,517946396431958042),(1615,8634008573885262643345),(1616,1085494515534741673),(1617,37783174879837282938126358),(1618,93702598165047054264844328),(1619,70730683775565250262589585),(1621,824254950418817166),(1623,100065222270992),(1624,8855419025868774957083),(1625,122105197404644304371384354),(1626,3080293),(1627,11141234737),(1628,8043744286519219970071),(1630,8634112156672665083962),(1632,1135007167762841632),(1636,10470162465),(1637,409860003831472142),(1638,25233784887),(1639,8523413693231168676015),(1640,96217938993297),(1641,102266795671609),(1642,113261912113209),(1643,188030649032774),(1644,113260167282721),(1645,131953610063929),(1646,6107168797),(1647,353),(1648,131951596797985),(1649,708177872841491411418101317646),(1650,10604445729),(1651,1080962878159519856),(1652,8855473096552094556231),(1654,1080949682677350433),(1655,1441220604195168288),(1656,8670987648569691291822),(1658,7932928700348474990728),(1659,9298140900131283918875),(1663,47834259308566),(1664,62126433763345),(1665,1135026966689980494),(1666,1080949682140225564),(1668,120408805474463),(1669,12550840477),(1670,7933045805483725889684),(1672,1540287703248683087),(1673,1612398075589746786),(1674,12617998487),(1675,1040432681274695833),(1677,72846340961464289745772680),(1678,8486322015906839584791),(1679,139100771770525),(1680,103371643899063401735405647),(1681,87971601793169),(1682,123323420671525001649209376),(1683,6789108968389319205000),(1686,1080951332146118749),(1687,86871619608606),(1689,91812912316438),(1690,1080950781652107297),(1692,13892722831),(1693,10469253151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4c37780ff0895 0xcf406683cf1342 0x71438e88950c8e 0x2094118883b059a) (w 0xe040c18363073a 0x1b420c841f06de 0x1cc4e387db00f2 0xcc328889b07a2)) (q (w 0xf4424483610212 0x122219ec1090066 0xd8e08483d106c6 0x1b6449b80ff12f9) (w 0x1c7444a8647019a 0x2fcc166836f038a 0x1064118883b0912 0x107c436807900da))) (q (q (w 0xcf403989c70fb6 0x424328889b07a2 0xf3a036c36306c2 0x4941948d350ba6) (w 0x61c15a861f0786 0x22544d183cb11ee 0x20944d68c6104fa 0xf4444d836300da)) (q (w 0x1e420c83610ca2 0x1cc08489c70fb6 0x12a447d406d867a 0x187c38a872d024a) (w 0x24444868927018e 0x22543ed84e311ee 0x1ef45b78b3c819b 0xe1c56a848f0966)))) (q (q (q (w 0x13bc066889b1526 0x26b4630827d1a6a 0x1f6c03c840106c2 0xcf40398109138e) (w 0x23f2066c06d0086 0x1b4021833d1a6a 0x1f6c06688250136 0x21b40398109138e)) (q (w 0x268a036c335083e 0x271c022808d1a66 0xcd4084806d0932 0x1161b0883b0462) (w 0x20ec45d826d19b5 0x328a066c361011a 0x1e7c14780910282 0xd84066807b00fe))) (q (q (w 0x2e402287db1076 0x42403684ab1146 0x2e647d85dc80f7 0xd84022807b018d) (w 0x11418c8824808b 0x2dd4285404580da 0xb3c66d832b0276 0x1b424c82810592)) (q (w 0xcd402d80450212 0xcd449e8a0e808b 0xb24084804500f2 0x2034507405b8212) (w 0x1b60848045066a 0xbfc69382870171 0x540bc817b06c2 0x2e60848c9280f7))))) (q (q (q (q (w 0x3360bf82f31815 0xee42b181df0a85 0x23f457481a70cd2 0x1ef45b38bdf160a) (w 0x334673824f05de 0x221c3f98c631146 0x187c563868f00b6 0x114444d89110e2a)) (q (w 0x2e414088250136 0x107c43684010fb6 0x217447b897b00da 0x2a12066c109008a) (w 0xcd401987810326 0x187c42e88fd15d2 0x3fe3ed809b11ee 0xbdc03d8c810f3d))) (q (q (w 0x33407f8b671a6a 0x209404d845119d2 0xb3c3ed80b90502 0x21b4039840100b6) (w 0x1cec347806d083e 0x11447b897b158e 0x5643cf407b8212 0x33c21f88948173)) (q (w 0x107c43683610096 0xcc02288f70d7e 0x29640f6806d07de 0xcd202dc05b00f6) (w 0x1ec02d80cd8f06 0x304084806d00e6 0x1b618f868280b7 0x217203dc4e31135)))) (q (q (q (w 0xeda067c7db0a12 0x26c022885d0292 0xa07fc7db10da 0x5e619a8141935a) (w 0x33c07f8825014a 0x8ea067c0c1008a 0x107c02281090166 0x24453240ff819e)) (q (w 0x8ee41287db0f3e 0x8ec686807f018d 0x16c41d810901fe 0x33c20f80c106c2) (w 0x228c25981148183 0x2f54167807f02be 0x2b1c347832b0992 0x424060805b1076))) (q (q (w 0x28c136867b19b6 0x252063c1090182 0x26240258141049a 0x31c4128d0902c6) (w 0x30402d80450146 0x16c14f84c88097 0x112a04ac04b0f3e 0x4ec19a87831626)) (q (w 0x11408480af1a12 0x31e56386ef0182 0x21740b081590f01 0x23453240cf8f3e) (w 0x11408480cf0266 0x16c41d80c70096 0x25402dc0c106c2 0x52c2038780812b)))))) (q (q (q (q (q (w 0x16c3de80950276 0x12c3cf80c10212 0xb7426d404b866a 0x12c3de810302aa) (w 0x337c0518a0b0146 0xcd204acd2d00b7 0x25463a40c796ea 0x16e02d80e706fe)) (q (w 0x70204ac1971455 0x33b425e40cf8162 0x270c25f40ff8206 0x1ef42e880db029a) (w 0x426563868f055a 0x4240a0c0e71781 0x12c43d805b0f3e 0x536147814c8297))) (q (q (w 0x2094563868f0f7a 0x50402d879f0296 0xcd410785e08297 0x61c5f58981061a) (w 0xa3c0a682770f7a 0x1bc046805b0f3e 0x24ac33f8ac70d1e 0x52e0a580af104a)) (q (w 0x1e020acc0e71a45 0x16c0ac80b98172 0xfc20acc14b10ba 0xcfc62b8297179a) (w 0x56409d81610f02 0x221c3f98ac70d1e 0x12c43d805b0f3e 0x566014814b10ba)))) (q (q (q (w 0x217402d890f0171 0x2e60ac88250296 0x1e7a0a5cb1311b5 0x2e4057887b0212) (w 0x532084c04b00b6 0x16c3cf8ac70d1e 0x42441280b90f7a 0x2e40d7883a8173)) (q (w 0x228c46481028213 0x536670873d18ea 0x20ec025887b048a 0x5320acc05b0172) (w 0x56438880470496 0x12c43d810910da 0x16e05c883b00b6 0x2e60d288c312f9))) (q (q (w 0x20ec46982310881 0x29412481788213 0x21b40498978829b 0x109447040938f3e) (w 0x8c05486cd081a 0x24dc4bf812508f2 0x25e43a886fb0dde 0x111c21080b301fe)) (q (w 0x1fcc3de81030126 0x1f6c0a4804b10f6 0x24e0a6879f00b6 0x23842e6873d1145) (w 0x12c43d84210166 0x16c3ed81490492 0xd3c1dd40a9829a 0xa7c2ee86cb0bbe))))) (q (q (q (q (w 0x12f432188d5110e 0xe5446086ef099e 0x20ec14b814910da 0x1bbc26788a31a3e) (w 0x21b41ca88c10d1e 0x5343cf80930152 0x1f6c025887b0292 0x524117409380b6)) (q (w 0x16c3ed8093104a 0x133c12a83ba8153 0x235437785dd097a 0x2d3c32188c1069a) (w 0x26c34684d30e9e 0x9541a883ba81ff 0x17742ef84bd099e 0x190c46088d50dde))) (q (q (w 0x40e091874f0882 0x92c12e82b91075 0xd442dd83bb0456 0x17742ef844b0b7e) (w 0x23044c188d50dde 0x108444386410c86 0x12c43d84950152 0x21401a83ea829b)) (q (w 0x14ec34e88cb0d86 0x322a0acc0290922 0x1fcc225815906a2 0x337c1c8887b110e) (w 0x117417e814d024a 0x2443cf8421011a 0x221c025887b0206 0x24c412805b0fb6)))) (q (q (q (w 0x24c63a8cdb0152 0x24e02d87db0292 0x241a054c0290c29 0xa41ab41038052) (w 0x566014831a829b 0x26d20afc0290d65 0xa435241618052 0x5e6014860a82c7)) (q (w 0x1cda117c0290c1d 0xa430d423b8052 0x93e0148258849b 0x2e5212cc0290e4d) (w 0xa4207427d8052 0xa3e014866a8503 0x195a14bc0291195 0xa425242b58052))) (q (q (w 0xc660148bb685bb 0x1b4a18dc0291921 0xa4217433d8052 0xd3e0148c30867f) (w 0x3521abc0291125 0xa40d440d58052 0xd86014895a8353 0x24ea1b1c029162d)) (q (w 0xa4692437f8052 0xe4601485368703 0x1c321cac0290a75 0xf6465840298052) (w 0x22c3ed86090126 0x1b6a1cec04b066a 0x27c21ddc901087a 0x2cc02e43bd823a))))))) (q (q (q (q (q (q (w 0x62c2800080bb 0x33721e1cad10ae5 0x22c074413f827e 0x3a64ee83348117) (w 0x27a21e5c40119fd 0x86465743d181ae 0x1a5c10cc8c70612 0x129c50a43ef9256)) (q (w 0x101e5738b5a87e3 0x227c4118cef1071 0x103e0f286b0881b 0x193459183d704ba) (w 0x52446d89011916 0x20a414887f7085f 0x10f620e8486886b 0x10fe516817902c1))) (q (q (w 0x1f7a228c8cf0669 0x1dc08944558292 0x11f64d1833488d7 0x9d2252c3dd11b5) (w 0x12a614885dd0b46 0xb9c41f863d0f81 0xcd2264c2cf05a6 0xa7430844d3841a)) (q (w 0x1c1c4638b2305d2 0x1b9a27ecac70d1e 0x8bc32c437786ee 0x5e4308418d831a) (w 0x1fcc443883b05a2 0xadc01282b88a13 0x12fc137891c804b 0x23420b817484df)))) (q (q (q (w 0x20ec1188109169e 0x32341ab42b991a6 0x332c347867f0392 0x1c04563892b193a) (w 0x72644d87f3110e 0x21ec0e482d30655 0x20ec4698109012e 0x14249833e8213)) (q (w 0x2ec25e844b06a6 0x19f431b8973017a 0x18a413a8441003e 0xa20e4c0910286) (w 0x12f4225800501be 0x25cc05e81230dae 0x2440a186370c3e 0x124c2d18750800b))) (q (q (w 0x5e40ac823701be 0x1f4315862d0cda 0x2ec1aa80070862 0x1e12a8143017a) (w 0x124c1a8843f0631 0x12f422580df0016 0x230437d81230dae 0x95400386350c72)) (q (w 0x19f452885df04ee 0x2440e480050e8a 0x144419a40058286 0x2e6688334800f) (w 0x122a014c1490f91 0x1f618f80ef07c6 0x11544e8814f1a35 0x540c986070a62))))) (q (q (q (q (w 0x1f7205dcce5122a 0x96c1ea85c90f86 0x240437482d7060e 0xa4527849517c2) (w 0x1d7c20d82bb00fa 0x115414382a310e2 0x14e42c286070386 0x88c0d18015033e)) (q (w 0x10c0f4833119ca 0x2ec4348175122a 0x1c440681f680fb 0x349c21d860700de) (w 0x1f2044c08901a2 0x5ec04481b1037e 0x24540d18ce5002a 0x21c4140407d8276))) (q (q (w 0x1afc4bd87c315ce 0xcc45f088f70dd2 0xfd43af81e90113 0x10940328cab07a6) (w 0x245400a860708aa 0x2ee111813b19ca 0x10c036838900f9 0x88c0d1801507ee)) (q (w 0x1b609d8ce5122a 0x1b40f180bb10d1 0x541fb86e302ea 0x245411181a319ca) (w 0x152c62e406d8276 0xdb40688349155a 0x1f611185330b3a 0x2ab4438854b1119)))) (q (q (q (w 0x2ee0bd85d5050e 0x2ec064808d18bd 0x1f456b89db10d2 0x1154021859d03d2) (w 0x181c0ba80650a66 0x1fc37183f90306 0x68c00a83f700da 0x4ec111891519ca)) (q (w 0x1f6058810a80db 0xcd2058cbb91049 0x15c44f540bb9a36 0x2a044af81a4817b) (w 0x2d6414b839481a3 0x223c30f8973010a 0x582085c4950fee 0xacc1df41438d32))) (q (q (w 0x8bc318414f8bf6 0x18cc37b803b02b3 0x68433441b1810a 0x1c044a682d105a6) (w 0x87448a41bf834a 0xfe01f83348387 0x726133825f0b75 0x60620b818117f1)) (q (w 0x11b210ec1c30669 0x2ac57b425587c6 0x99e0ae877c84bf 0x82c10681b703d5) (w 0x83611083348417 0x107c077872908a9 0x5c37142218346 0x7da140c4b107c6)))))) (q (q (q (q (q (w 0x3434140811504c2 0x339409d807f083e 0x3bc2f189150346 0x4ec4e681a30442) (w 0x7de2e983cc822b 0x261c522825f1991 0x27fc18188ba8443 0xe941d486fc84bf)) (q (w 0x9844fc818284c3 0x1dc67281a30276 0xa06229822106b2 0x7760ee80770d8d) (w 0x45452783d30a19 0xace110832903d2 0x28fc2898a5f0509 0xea41d382b314d2))) (q (q (w 0xa0422e832105fa 0x68c672813b015a 0xd641a28221022a 0x11941fc8608815b) (w 0x303a140c91519ca 0x18843a687f50dd6 0x17042d58733140e 0x11740e084010462)) (q (w 0xa467280a705ae 0x11543af8115149e 0x1dc13042b38442 0xd6415983448577) (w 0xa0611080ad0502 0xf4c140850d14d1 0x8840f48115149e 0x34c13042818652)))) (q (q (q (w 0xfec2aa81c5193a 0x4ec51f84eb0c0e 0x1d7c2868a690052 0x293c0f483d30652) (w 0x33940d18359068a 0xfea130c1150442 0x29a413083a70ade 0xf4c19480ad0a1a)) (q (w 0x88408a8a4f03d2 0x118a056c3590502 0xbf40d1813b0576 0x339405680a719ca) (w 0x29c23042618442 0x88467280ad04c2 0x339436e85d2815b 0x2b60568221122a))) (q (q (w 0x169a130c6f10669 0xb5c4c684c30b7e 0xa0652784550dd6 0xa0430387770a15) (w 0xa40a486a115ce 0xa061108869022a 0x2b4c0c282f90c11 0x15fc00a82250386)) (q (w 0xcd4021805f00c6 0x11940c1802d0276 0x68c056891508ce 0x88467282210502) (w 0x70e1108ce480bf 0x130a140c5c1174d 0x138c3ca85a9055e 0x2434396871314d2))))) (q (q (q (q (w 0x89c0eb42af8b82 0x147c304859d044a 0x245427780ad0bb2 0xa0415785590b82) (w 0x2b1c39d84550e9a 0x293c02f81e910d2 0x75e1108029022a 0x170c113c61902c5)) (q (w 0x8c460b85a90b8a 0xca419686490ebe 0x138c2ae855f1576 0x242455085211166) (w 0x77422d42af89ee 0x22dc18e80a7068a 0x77648a81a30276 0x138c1b982af0a7d))) (q (q (w 0x7742ac8b54855f 0x13bc29082af14d2 0x1c4c5638721149e 0x7a4434890d0e5a) (w 0x17c0e1802903ae 0x88428581150442 0x1fc2358a9883bb 0xbf41f3802d014e)) (q (w 0x75c30381dd08ce 0x88409d81a3122a 0x1e2a0ebc1c300be 0x17c0e181d7014e) (w 0x1764563873a80bf 0x1824112859d0a3e 0xf419a84550b82 0x60c1d5839f037a)))) (q (q (q (w 0x2b4110811507ce 0x2eb201ec05f0dba 0x109c35341bd88ce 0x1c4c23c847b0a7e) (w 0x156447b890d020a 0x29a41c78373075e 0x293c069850313fa 0x27fc3af41c383d2)) (q (w 0xa40e18335135a 0x34c03a88ab059e 0xf401681130236 0x4ec22381bd0306) (w 0x29c0568221022a 0x245403f805f0dba 0x339411081a30442 0x2de419a403d8442))) (q (q (w 0x21c177811080bf 0xac17984b6810f 0x68c672803d0276 0x6dc29740ad922a) (w 0x44c0c2801519ea 0x3b4053807f010e 0x68c672803d0276 0xc52043c0ad122a)) (q (w 0x540c18185047e 0x3b4053807f175a 0x21c01682fd0dc6 0x33940d18915015a) (w 0xcd203fc03d0276 0x6bc03f405380a6 0x11fc231403d807a 0x7942f9407f88c2)))))))) (q (q (q (q (q (q (q (w 0x163c2c8817709ae 0x171c274823b02be 0xf9437c8b64810f 0xa4c14585d9010e) (w 0x322c4d987210e76 0x1eea043c90d158e 0x29a43ce81550fc2 0x2a40e640ad8276)) (q (w 0x4562018a6a8227 0x2d4a08dc8e510b5 0x107c58a415581a6 0x6de111833482bf) (w 0xcd20deca7d0669 0x73c19a41c3843e 0x73e1208334839b 0x66a0ebc93d0669))) (q (q (w 0x297419a41dd85ae 0x32e06584ce8443 0x10aa111c42b0669 0x8ee19a8c031186) (w 0x9020eac1d50669 0x1f22114c22905e6 0x64419a42419806 0x266c254844c8323)) (q (w 0xcd2145c8d50cf2 0xe641a3429398b6 0x25ec1a6800d003e 0x2a4448e88fd18ea) (w 0x1fb443988db11ee 0x82419a400d808e 0x64e0c98334803f 0xe52104c0bd0669)))) (q (q (q (w 0x4c41a6832f0d32 0x23dc63a88db12f6 0xabe66783348263 0x492159cb5f0669) (w 0x187c4ef8ba10e0a 0xa2215dc8f7020a 0xbe663382898602 0x5e40bb82d30971)) (q (w 0x200c09380990152 0x37437d8697126e 0x1dbc1ee86c50896 0x205c3f1881d0d82) (w 0xc06182887a82ef 0x147c2ef88ff1209 0x2b9c1ba87da8607 0x87e10f858c862b))) (q (q (w 0xc8642c88e51129 0x2f52196c3e511b5 0x2b1c34788190512 0x20fa144c90d1306) (w 0xcbe43f8829184e 0x4c2120ccef0481 0x5d4486872d0b3e 0xd16107830a867f)) (q (w 0x3fa1a3c20b13d5 0x207419e40ff8522 0x148404343499042 0x34441988472810f) (w 0x236c1338775143e 0x1afc56386ef1626 0x26b2133c8f712f6 0x204a0edc1db0492))))) (q (q (q (q (w 0x12f20bbc17502ee 0x66440b43538eaa 0x284c3ef41998136 0x65c05e834686ab) (w 0x1ea409f881a868f 0x24fc1da8478827f 0x234019834686b3 0x23dc30f891d024a)) (q (w 0xe2639e8cf686db 0xe3e41984031025 0x20a21cac231037d 0x24741ac84950216) (w 0x42e47b861f024a 0x13ac0e080711141 0x30b45cd865b0686 0x33da0e0c4eb032e))) (q (q (w 0xdb40854359899e 0x25cc48689d306b2 0x42e19a860711ee 0x2db438183b517c1) (w 0x274c070875f0136 0xd6601e8175121a 0x81416b81c513d1 0x24541128359032e)) (q (w 0x20221acc11d01c2 0xd6419a43a59516 0x42c014860708aa 0x2bec40d410b823a) (w 0x1a5c32681a5050e 0x181c43f892b05ae 0x42c52783599062 0x2074331410b823a)))) (q (q (q (w 0x27e046809e874f 0x1fd21d4c049068d 0x19044c188650886 0x68438c43ab8dee) (w 0xefe16b80d0875f 0x65461689c10459 0x27c1d5422d832e 0x76a04fc0e105ae)) (q (w 0x30b430382050382 0x293a0edc225032e 0xcc1d94205823a 0xece1b683348757) (w 0xdb204fc09f0669 0xe2630383350712 0x20b440b8cef10c1 0x334c438883e87bb))) (q (q (w 0x29ac1d58cca87ef 0xf7419f83f70757 0x181c1c4892b0d2e 0x32ca1fdc10b0a06) (w 0x2a425c880305a6 0xd1c19a417982f2 0x27e04f88608837 0xb5c04f8cd50655)) (q (w 0x181c085882d10c2 0x7641d0859c813f 0xbf4107851f0902 0x1e3c18685df08ca) (w 0x1bcc002869711aa 0x20cc26785070df6 0x20fc4098cd30fca 0x10040538b2a800b)))))) (q (q (q (q (q (w 0x2a0c1b7803315e6 0x2fe4611898b079e 0x2343a7410b8682 0xf4c24084131656) (w 0x3845fc83170216 0xfec5fc8341000a 0x161c4809f0c0e 0x1b3c66681ab0c25)) (q (w 0x19fc46a82e9061a 0x1bcc12885c90d2e 0x133c24a80410df6 0x334c3f2883302ea) (w 0x181c1fd883f1026 0x3fc414409f8712 0x38439e80ff911e 0x27c1c481750c0e))) (q (q (w 0xc0a002c3fb000a 0x27e3428bef030e 0xd62085c2d70655 0x4740f44005800a) (w 0x160a4800483b3 0x10c11289ab0435 0x3841b6430387ea 0x2344d64317866a)) (q (w 0x2ce05983468683 0xd6642988e510f5 0xe260028a55062e 0x45214bc2970c21) (w 0x1441287f3110e 0x33541ba43f591ca 0x29541fa885d07f7 0x141ac80050712)))) (q (q (q (w 0xe261f484dc86b3 0x6043c78c6b0351 0x23f4023803302ea 0x187c31b87e51066) (w 0x11e495869711ee 0x23419a8043068d 0xe243b880df008e 0x20c441d83b3158e)) (q (w 0x11e18b8359000a 0x2cc046800d02e9 0x1de419a8043068e 0x21ec1ac8ac70712) (w 0x332a006c047000a 0x20ec66d82b90066 0x341ac8005104a 0x2ce6698374808f))) (q (q (w 0xec4281833f0756 0x11e023800d06b2 0x11c43d83051035 0x360a4800d000a) (w 0x32da023c2630669 0x234c04941818066 0x139c0f085408353 0x2c2c32986190b0e)) (q (w 0x1c4c0b08163049e 0xf9424886970e76 0x1cf414c829d07c2 0x31d44958ac7121a) (w 0x1f9441c837511b6 0x11c18b85031066 0x58600680050352 0x2ef43bc8c9f0669))))) (q (q (q (q (w 0x340238ac70712 0x140b0887b06b2 0x6a6059883a82c3 0x24a127c161000a) (w 0x93c070800d000a 0x349c0b286c684c7 0xe240468829195e 0x2b1c535873d027e)) (q (w 0x27f44028291050e 0x34131824f02c2 0xd3a006c26306ea 0x12441f2816301f6) (w 0x208c63a88db13be 0xa6414e881d0fc6 0x98c1ba80e10522 0x36127800d02c2))) (q (q (w 0x32e43bc8043082d 0xb140a28335011a 0x20c443d881b0522 0x141ac8161001a) (w 0x361f98334800b 0x268a07dc0a51359 0x924142413f832e 0x160a48004828b)) (q (w 0x58648a8ca70669 0x13420b1c0330e5d 0xecc01b8147165a 0x23dc35f882d0ee2) (w 0x23413f81ee806f 0x24ac08e81970752 0x128c26d4147866a 0x103c2ed424f87aa)))) (q (q (q (w 0x1704383830d0612 0x181c616883f050e 0xcd43f285850a06 0x24ac34b882d16b2) (w 0x98e563873b0dde 0x19a405e819f136d 0x1fdc44782d1011a 0xc3418481ef0992)) (q (w 0x30b4407828717aa 0x1342c281970c0e 0x24ac13183350d2e 0x1c1c1cd40bd828e) (w 0x26cc34785ef0be2 0xfda0a3c6411182 0x20a20f7c0bd0c0e 0x3292131c8190e02))) (q (q (w 0xae632e84e5143a 0xae405480dd0d89 0x84410a871b012e 0x223c3c282310522) (w 0xc5e28188290fee 0x27140bb82990335 0x8540a38ae9011a 0x1f8c047876f0422)) (q (w 0x2f42c28539000a 0x51e2e081ef05ae 0xb5c0a382910335 0x7bc3038263062e) (w 0x328a0a3c539017a 0x27cc14883bf0242 0x181c08e81470d82 0x21820a3c0bd03de))))))) (q (q (q (q (q (q (w 0x51c42a88170512 0x181c0f780bd0a72 0x303c5ac81b4828f 0x1a544d988d512e6) (w 0x289a0bbc6910d26 0x2f540d3866903ce 0x17040bb870717ae 0x20743f1882905ae)) (q (w 0x54c28041778a06 0x1ad410189e482a7 0x12bc1f1815301a6 0x61c04681750f82) (w 0x253463386cf025e 0xc3434789930d02 0x2412097c2910462 0xb4433481a10716))) (q (q (w 0xa44026858505a6 0xae20a9c88f0fee 0x3c0d081df0152 0x1a044a68c67056e) (w 0x54c0d2868f1326 0x8c429c850301ba 0x2a644787f70522 0x4944f280390225)) (q (w 0x19f433b861f1306 0x25c33481a1120a 0x34422082d305a2 0x1fdc447812f0152) (w 0x89402685850a72 0x7741488231066a 0x7bc30381770522 0x161405e8147009a)))) (q (q (q (w 0x77443040a9800a 0x7bc30380a919aa 0x12c00240a9817a 0xdd205ec8e50152) (w 0x34642e819704fe 0x2f442e833507f6 0x85c38c40a98152 0xcd205ec2d305a2)) (q (w 0x2a430381138382 0x51e0cc83b6825f 0x1409e8175025e 0x2a4023412f8152) (w 0xec1ab412f825e 0x23f410982170072 0x51c0ba403b86c2 0x13ac002812f0106))) (q (q (w 0x50c008412f8152 0x12f420083510732 0x25cc4ba85df0896 0x16fc2e389a111aa) (w 0x265434786930d2a 0x50e16b850317aa 0x5d40a1811319a9 0x14303813d10c2)) (q (w 0x11c089c82d10aa 0x21741fd80a9025e 0x11e054812f0226 0x26b463e80750931) (w 0x2a619a8c43032e 0x44e1a582511051 0x2a52097c09b0515 0x1402383870976))))) (q (q (q (q (w 0x23f407e831a808f 0x50e14882c4827b 0x11a0a3c22d0669 0x2c0c19540478292) (w 0x5de4b1833482a7 0x31f20cbc1490975 0x34c243819988ae 0x13c41b68b9b0cca)) (q (w 0x11c0028197066a 0xcd41a18b9a8337 0x66e02384f10336 0x140cd831d1601) (w 0xe520cbc197008e 0x66e41487f7111e 0xb7c40e87e30af5 0x17046778bd50e0e))) (q (q (w 0x1d3434784a50336 0x98c4848679158e 0x181c1ee840d07ee 0x65c563868f0b0a) (w 0x13c400641c1808e 0xb741718c1483df 0xb4c16883ae842b 0x2c438081a5120a)) (q (w 0x1fcc443882519b6 0x242433c8ac70d1e 0x13d427b8b54844b 0x140c4728224845b) (w 0xc3411880bc84a3 0x1fa466a88170c9a 0x2b1c347825110aa 0x140c11289090cf2)))) (q (q (q (w 0x2f605e81a4844b 0x7040cb822514a9 0x335c24241978292 0xdb416c832901a6) (w 0xcd447b897b1736 0x2b1c37784bd091e 0x13c40cb83c102ea 0x17aa0e0c005008e)) (q (w 0x240464581e50b8a 0x334c46d8701034a 0x89628187e51026 0x2fe40478291013d) (w 0x170464a81b4811f 0x12f409786071052 0x24242c2850311b6 0x5d4563873b0dde))) (q (q (w 0x70411284f1011e 0x11c2c2892b0d2e 0x10141b8408f832e 0x32d41e7814d0652) (w 0x12f459083d307ca 0x2b1c39d86ef11b6 0x2f5c4fb88f712f6 0x11c4323842506fe)) (q (w 0x2b1c39d8cb50d1e 0xa643b78d3911b6 0x1f8c41283750712 0x6a45638909025e) (w 0x23c46c81750382 0x65c02384f1000a 0xc0c19a408f8292 0x4be0ed8334813f)))))) (q (q (q (q (q (w 0x108c12480fb0905 0x3ee19a8c2d173e 0x65e0478047000a 0x35c16a826f16ed) (w 0x11220dacac70d1e 0x4bc01b41c18966 0xcd201bc005011e 0x1164019813f827e)) (q (w 0xf6c376882d083a 0x11c41680371076 0x2e7201bc005011e 0xa1c32688db05ae) (w 0xcd461681db0c0e 0xd0201bc037011e 0x34c2438b530b6a 0x5d463a836d091e))) (q (q (w 0x1419a83f300ba 0xde0a48037011e 0x1f944168cd3085d 0x1762c280370a06) (w 0x1fdc5ac86b11915 0xb5c168897310c2 0x98c326899103ca 0x181c0edc35b0522)) (q (w 0x50a112c5850a06 0x9341a741438136 0x1c1c14787e3053a 0x26c04c82d717aa) (w 0x32d41db843507ae 0x1a3c39d83dd081a 0x140c63a88db158e 0x2660238175006e)))) (q (q (q (w 0x1402e82250c0e 0x1762c28037011e 0x89602e80370351 0x34c1ba81c103a1) (w 0xa44162808d09fe 0x50c05f41c186b6 0x1411281c102ea 0x50e02e8037011e)) (q (w 0x7061ad830503b5 0x2640e8c305017d 0x140c0a181a90382 0x17401b808f000a) (w 0x55448e40378292 0x2cac04683ba80bb 0x2661ad841d0522 0x1ea43b781650605))) (q (q (w 0x98c5218391066a 0x22c440987e31052 0x17446d8cb50136 0x1bbc39d809902ea) (w 0x11c08e8607158e 0x65c01b8005011e 0x12f433a82768133 0x10f4502848f030e)) (q (w 0x2cac04688ab06ba 0x50e1ad841d0522 0x1ea4212837f13ed 0xcd402184490c8e) (w 0xe2414c848f0ede 0x2b1c1ba88db18ea 0x204c40e87e3104a 0x23c01b81970132))))) (q (q (q (q (w 0x26c02e4099800a 0xdc0a181750132 0x524002808f032e 0xde1d48334800b) (w 0x1760d282e11051 0x23e418896f1059 0xf4204cc49b1391 0x1ed408a414385aa)) (q (w 0x6d452d816f0f66 0xef40478a81193a 0x24ac31088f7020a 0x1b6c0ef868a811f) (w 0x1c040d28795182e 0x334c41b8cbd071e 0x20cc3f2882d1072 0x2b1c347826d1062))) (q (q (w 0x243438989091542 0x23e04780fd000a 0x327401982070669 0x5be0708ccb02ab) (w 0x1441d80010165 0x1a8405f40018c0e 0x1842059c0050c0e 0x321c46982b5045a)) (q (w 0x80c64e4197823a 0x3c0d08197024a 0xb44169818702da 0x6944a6820f058a) (w 0x8c419a87010522 0x1c8434786070166 0x19e447b861f158e 0xfb419b40b39212)))) (q (q (q (w 0xffc24885a50b46 0x8c010852308f6 0x23dc0828ac70e76 0xaec1b189091542) (w 0x29ac4ef83890012 0x29dc41285211996 0x208440e87e31036 0x1842011c005158e)) (q (w 0x41607082b510e6 0x68408281550249 0xb4c0c3816d001e 0x253410782c505a2) (w 0x8c43808291034a 0x2b1c34786a10046 0x242433c88f70c3e 0x181c05983b1000a))) (q (q (w 0x2952000c0010a72 0xf4c599400f8c0e 0x1c841c4858f0ee2 0xe1c2a88559158e) (w 0x20dc290800f19e2 0x181c00084ef1076 0x374284400f800a 0xb4c04b81890872)) (q (w 0x6941628905037e 0x1a844128cdb0162 0x21743f98887112a 0x23dc30f8ac70d1e) (w 0x8e00289090cf2 0x85c04b82d10a79 0xec0d2894d0426 0x1fbc41082310e02))))))))) (q (q (q (q (q (q (q (q (w 0x2b1c34788591102 0xfea01dc9090cf2 0x181c01186a111ca 0x1942011c005001e) (w 0x1df464e804301a6 0x12cc68240b19042 0xf4c0fd8a930086 0x1a8405885210b1e)) (q (w 0x7140a180450712 0xe1c2a885570ab2 0x2b1c390802319e2 0x181c00084ef001e) (w 0x140014001800a 0x204a011c607001f 0x2cc00085e3011e 0x424412408f8046))) (q (q (w 0xca40b140b199b6 0x1a8c084cabb0167 0x2a8408e8821169a 0x23c01180b11212) (w 0xc1430380050002 0x181c00080230162 0x25c1698508811f 0xb141958c1706ee)) (q (w 0x226c66d882509c6 0x2424550885d112a 0x2c6002890d0e26 0xddc10b80130319) (w 0x28ec1ed85951576 0x1c4c4118817169a 0x242455085211166 0x2954058803b060a)))) (q (q (q (w 0x181c000890d0046 0xa4405e4013800a 0x1fbc41082310e02 0x2b1c34788951102) (w 0xcd2011c9090cf2 0x2aec19485351822 0x2b1c1c4876f169a 0x144848aa10046)) (q (w 0x3c0d48045060a 0x23c30380010026 0x334c15e86448003 0x17041c086a11026) (w 0x1f9441f8837105a 0x2b1c39d86ef1066 0x17ba007c0050002 0xad421c40138fba))) (q (q (w 0x62c0d086690c22 0x6944a682d105a6 0x20a444787f70462 0xa743ee403b9132) (w 0x2f5438385ef0fc6 0x1704677824f05ae 0x1a841ee82630076 0x1bbc3478585001e)) (q (w 0x23dc30f8ac70e9a 0x14e400089090cf2 0x1a841fb400f800a 0x8464682968077) (w 0x6944f282d105a6 0x29ac35082631052 0x33dc44787f719c6 0x2b1c347811d10fe))))) (q (q (q (q (w 0x242433c88f70c3e 0x15a2022c92b0c42 0xa7425181e70fda 0x1c1c63a85ef0986) (w 0x170416b881917aa 0x2b1c3a6868f008a 0x25c15a8610811f 0x2794401821105a2)) (q (w 0x20a40cd81a505f2 0x714140888f0fee 0x15442ab82630ab2 0xec04783870d42) (w 0x1d34347853909de 0x18844848679158e 0x161400080051256 0x170448f400f801e))) (q (q (w 0xee41d883f106e 0x23944308bed0089 0x11601d84ef1146 0x336a047c0050d41) (w 0xb5c1958023123e 0xec022808f0b82 0x3e0078001000a 0x24fc2b0839107d5)) (q (w 0x9f41c084fd12ca 0x19c4339866d0d3e 0x9b41fb40458cde 0xfb42d480450466) (w 0x25cc39d82a90e0e 0x2b1c48485850d2e 0xec49585c111ee 0x20e441f8837197a)))) (q (q (q (w 0x102a01dc8330fca 0x10a430c816f0d9a 0x16a416882d3030e 0x305c10786cf0b5a) (w 0x8c414881a5120a 0xaa4350882904c6 0x242434b867f1542 0x1fdc44f892b09c6)) (q (w 0x3c01d8899111e 0x1502022c0050002 0x4a058c1c70ac6 0x1d342518299053a) (w 0x2b1c40c8c750656 0x89a009c7f105ae 0x208440e87e307da 0xa4414c829d05be))) (q (q (w 0x1cec3a684a3093e 0x2b1c63a832b0026 0x11435085c105ae 0x4007803b0b0a) (w 0xc144144013800a 0x226a022c8a30d42 0xfb448540bd86ca 0x79c05e82e1112a)) (q (w 0x31d42f784a3093e 0x2f540d385c10e0e 0x1d3402282d71032 0x4c563868f0e76) (w 0x3c00080050076 0x71c0f385408003 0x4e4778308801f 0x234a01dc49f04b1)))))) (q (q (q (q (q (w 0x20cc67b8607067a 0x1160028001106e 0x25c08281891299 0xb140f282d10562) (w 0x1fb43808291034a 0x19e4563868f01c2 0x1a8453b40979212 0x1140708877012e)) (q (w 0x20cc19e4045800a 0x20fc41b86071076 0x10f204bc001000a 0x1a8441440bd8976) (w 0x2f40ba8b530136 0x4022860701a6 0xd2466d4105800a 0x2404143833500aa))) (q (q (w 0xdc41a6814d085a 0x23404d84870802 0x32d45a9848f0732 0x2f40ba88db097a) (w 0x1cec37780d708e2 0x25c47b897b158e 0x14000804501a6 0x29c27f4045820a)) (q (w 0x1a846698776812f 0x1441b86271076 0x174c4ec8182817b 0xd601a817881af) (w 0x2dac091808d0f15 0x154332820a820b 0x50e143894e80ab 0x199402a823d0509)))) (q (q (q (w 0xcc48e808d066a 0x447b861f024a 0x1a3405f4055808a 0x23dc30f810502ea) (w 0x181c000800500aa 0x32ac0c24105808a 0x35a0a6c33506fa 0x244466879b1442)) (q (w 0x55604688210efa 0x2aec2708b370621 0xcec049838902aa 0x2a84563807f0652) (w 0x187c09280331212 0x55648e808d11ee 0xe8c1cf816515a5 0x7dc3dc879b059e))) (q (q (w 0x1df40da8091034a 0x58e563868f1042 0x58c55d84f30679 0x4b403f81830652) (w 0x23401989091542 0x21ac0498ac70712 0x181c000815509da 0x49448e8105017a)) (q (w 0x1404788f70c3e 0xd244124105808a 0x408281750d1a 0x23dc30f80450c0e) (w 0x2182082c005011e 0x21fc3fb888f022a 0xb400b8182822b 0x4542e9806300ca))))) (q (q (q (q (w 0x1e8c3c28a2102ca 0x83c0ba87c1006a 0x98c19781b50122 0x187c046808f1052) (w 0x247401980090d1e 0x21fc6658ac711ee 0x4082888f0fee 0x13fa00bc0bd008a)) (q (w 0xcf4412402d83ea 0x5d43468d1d103a 0x5c08e8607005a 0x494019808d0002) (w 0x15448e88f70c3e 0xbf2016c045000a 0x250455984ed04aa 0x5d43d1841d0106))) (q (q (w 0x6d404d80910f82 0x234016883f1052 0x40028055123a 0x12f200bc017008a) (w 0x50c195402d86f6 0x1cf4418403585ae 0x1a3c53b8cef008b 0xe3c4184055958e)) (q (w 0xa741d340638fca 0x98c5ea8cef13d2 0x14e401c806305ae 0x2474563868f0e0e) (w 0x23dc30f8055024a 0x18e00b85e3011e 0xe0c1e683d31825 0x2443c78a210306)))) (q (q (q (w 0x1fc19d88311026 0x840ac4065811a 0x33bc4f4829f0fc6 0xf7403282d717aa) (w 0x494019800900c6 0x1a3c30f8055123a 0x111c0478ac711ee 0x15600080170bc6)) (q (w 0xa1c14f892d0f2d 0x1a3c02280e117aa 0x18e00b8001158e 0x5c03180350089) (w 0x37c0c58318806b 0x334c34684d50d9e 0x1441b88311026 0x8d44f440638002))) (q (q (w 0xa7453b881d097e 0xb5c1318bd519de 0x19e4383803500c6 0x23dc484868f0c3e) (w 0x402a8175158e 0x9d201ac0170bc6 0x5a02ac56515d6 0x33bc53b4045808a)) (q (w 0xd8c0d8881a80cb 0x9bc0b880210012 0x247425f89e9024a 0x201405b8065003a) (w 0x111c02282d717aa 0x1a3c20688f70c3e 0xd400b85e3158e 0x1c1c031401d811e))))))) (q (q (q (q (q (q (w 0xd639e881a8043 0x5d401080650d1a 0x1a3c30f8679003a 0x23c56388f71212) (w 0x13dc2f7401d802e 0x4f4260402189f2 0x20b404687e50bc6 0x2ad42768313061e)) (q (w 0x107404184ff087a 0x742388017000a 0x2baa022c0d30002 0x1b6c33c82e90aca) (w 0x5d404d89090656 0x20cc0008017008a 0x204c00288370fca 0x2474022c08f19a6))) (q (q (w 0x249425887aa80c7 0x1e3c17e83850a0e 0x18c04680911282 0x4002808309da) (w 0x334c409801d002e 0x11dc0ba4063811e 0x23c409804500c6 0x9bc0698096808b)) (q (w 0x18e16b832b06b6 0x1004147834d06e1 0x123c09084870206 0x1f8c25e88db16a6) (w 0x1a3c06980dd19de 0x23dc4bd861f0dde 0x5d4563874d0042 0xb5c195880500c6)))) (q (q (q (w 0x5c00e808f008a 0xa6411a401d8002 0x7413784bf13d2 0xcac0d3874d0042) (w 0x11416b8819158e 0x133a000c001002e 0x60a00bc8c10dde 0x49200ec2fd1536)) (q (w 0x52400040218066 0xa3410b830c8003 0x18e194844e808b 0x19643b873d1131) (w 0x19e447e8bd904f1 0x9c525407f9212 0x72013c039024a 0x60c19d82fd1716))) (q (q (w 0x108c27785a0803b 0xe1c24c86510086 0x10e2ac86028073 0x20e42c86af11e1) (w 0x60a047cd030979 0x45c43f40978a66 0x146c19a40b78f46 0x100462c8546817b)) (q (w 0x37648482a90b5a 0x37e5298d210f25 0xcd2070c2010669 0x7f419a410383fe) (w 0x45653f8334820b 0xcd208bc9db0669 0x2ab419a411d95f2 0x4b655783348243))))) (q (q (q (q (w 0xcd209ecb990669 0x30e419a41439712 0x5562be83348293 0xcd20accc650669) (w 0x2a8c19a41639152 0x5e662e833482df 0xcd20c1ccab0669 0x28419a418b9122)) (q (w 0x63656d83348143 0xcd20cbcc330669 0x270419a419b8786 0x6c64b68334834f) (w 0xcd20dacad10669 0x27ec19a41bf9942 0x76e11c83348383 0xcd20f3cd170669))) (q (q (w 0x320c19a41f58c2e 0x7f64a4833483f7 0xcd20ffc9a70669 0x1f3c19a4201928e) (w 0x81e51283348407 0xcd2105c7610669 0x203c19a421184ae 0x85e33283348427)) (q (w 0xcd20d6c1ad0669 0xa6c19a42259422 0x8b639f8334844f 0xcd2119c4330669) (w 0x86c19a421f843e 0x22e04583348437 0xcd211ac2db0669 0x78c19a402f805e)))) (q (q (q (w 0x8a6114833483c7 0xcd211ccb970669 0x25419a423d8822 0x13e0278334812b) (w 0xcd2120c2410669 0x1fc19a406d80da 0x346068833480ff 0x1f7a126c03d02e9)) (q (w 0x21e3e987c3010e 0x1e00387470bb9 0x9b457387770fb5 0x181c127c0010fae) (w 0xb5c043832a84a3 0xb2043c7c90fbe 0x2b9c5ea869512e6 0xe212ac0010f92))) (q (q (w 0x9540d1891501de 0x1f4457380ca8073 0x34e40ce81fe8197 0xe4065891500da) (w 0x43ed87c90fbe 0x135c2db859c8073 0x2404214808907a6 0x83c6668d110a3e)) (q (w 0xc1c39d897b049a 0x1f3456388f70656 0xb5c04387db0072 0x1f5c57382510fbe) (w 0xe6000826d0f92 0x25340c38bb31599 0x24ac380867f041e 0x1ddc41d406d8462)))))) (q (q (q (q (q (w 0x61c65b4087906e 0x24ac33f89051646 0xa4404340cb8522 0x3be09d80c6810f) (w 0x67601c830500b5 0x42128c03901de 0x1cd435485cb0852 0xb4c168864f0c96)) (q (w 0x95616a80188023 0x28c4dd8af704cd 0x93409d815b09b2 0x95e57b86aa82b7) (w 0x672051c0a30266 0x56e01c825102b6 0x288400e419d8c0e 0x9dc0468140803b))) (q (q (w 0x19fc4f08acd030e 0x1c04495832b041e 0xe45d98291033a 0x19142938c8a8283) (w 0x20b456386ef0702 0x1f944198837107e 0x149c33442518522 0x1cec16884a5199a)) (q (w 0x1c04563832b03ca 0x1fdc44788611132 0x944148815b0b0a 0xa44085819d0282) (w 0x42e0ce814104a2 0x28a0a0c7e11991 0x42c051ca450276 0x61c26940398072)))) (q (q (q (w 0x13e427985a88217 0x39e073804e82b7 0x676237815d0ee2 0xc52128c01d0f45) (w 0xe402381a900da 0x32a036c14b04da 0x6a418a806d007e 0x1b601c804704da)) (q (w 0xb440d0816d0e31 0xcac591890505a6 0xaa40ad892b0cfe 0x32e14882311212) (w 0x8bc32582d30049 0x1714250818f0cb2 0x260c33f809d0a56 0x24ac36d8c8b1202))) (q (q (w 0x140c012c231121a 0x9b4573806d049a 0x1f4c3e187c90fb6 0xdaa04ec039008e) (w 0x1b6c26c808d04ae 0x8c4126829111ce 0x1b404e819d0297 0x181c0ee87de80db)) (q (w 0x63e1368ae7013b 0x1f7c51982d7000d 0x63c48a8bcb0c0e 0x11c3e4826d15ce) (w 0x1a22003c06d0072 0x2a4c075882d009e 0x23ac24784951062 0x13e1368cd30082))))) (q (q (q (q (w 0x13c4f083f10f55 0x334c303883f0b82 0x140c065806d04da 0x2912027c0070072) (w 0x13a036ccc90016 0x22f2003c0070146 0x64c0c280e500f2 0x13ac30381b5035a)) (q (w 0xe40238107019e 0x3841d2404f800e 0x39453980730272 0x27f42fb8185046a) (w 0x13ac09e8179019e 0x41c02780cf8c12 0x1e0038039008e 0x19fc2df836904e5))) (q (q (w 0x1f2201cc92b1202 0x67401440478002 0x3ac12a89fe8053 0x9e40468bc101a6) (w 0x24ac33f847d030e 0x13e5d98231000e 0x319c60280ab1009 0x32740698bc1011a)) (q (w 0x13c0fe81c50e5e 0x24ac33f826d1766 0x46c44d404f800e 0x2d64007890a8157) (w 0x1c0442e8c170b8a 0x1bbc25e8505060a 0x24343898aa1158e 0x138c2d485ad0852)))) (q (q (q (w 0x2424154826d0046 0x1c02780ab0462 0x291a007c087049e 0x34c12f40238276) (w 0x4ec09b8135011a 0xfc58984ca809f 0x1afc317804f0066 0xf448482a911ee)) (q (w 0xa406380230462 0x1c127800f0276 0x8e03d8894801f 0x6a2027c0011465) (w 0x140c065407b84da 0x1f6a043c00f00f6 0x1457387c3004a 0x934007850304da))) (q (q (w 0x21c014823102b6 0x142002c9090552 0x3e01f813b0282 0x21c014814b0009) (w 0x234547847c800b 0x146014807a804b 0x1ee1cc842d04b1 0x12f42258ccd1202)) (q (w 0x1c040d281e505a2 0xc143f9889519b6 0x1bbc347805104da 0x1dda043cac70e76) (w 0x28c065c7d715ce 0x21e043826d0002 0x21c070c05b0fb5 0x32c3ed40878002)))))))) (q (q (q (q (q (w 0xc1400080e08197 0x1504270803881cb 0x266465b81c5030e 0xe648687130b12) (w 0x34e401c8011060d 0x25ec28185e30762 0x2404295852911ee 0x292c22480e28023)) (q (w 0xb3c02140e38066 0x38c01c83070b26 0x7a425a8add091e 0x333448085bf0022) (w 0x245457387c30fa6 0x1c84126826d0346 0x23dc35f8ac70e76 0x21c02880a3015a))) (q (q (w 0x400380e5000a 0x4da002c00101c2 0x1822008c00f004a 0x1c0084005800a) (w 0x2ecc23e40118276 0xe63038004804b 0x69463a85e91201 0x2b1c347826d19a6)) (q (w 0xd52021c039107e 0x10c01c826d0002 0x236c03d8c7480a3 0xb443fd8c3b1916) (w 0xa440d282d313c2 0x1a3c13687f71132 0x10c01c8ac70e76 0x2b1c3478cef00a2)))) (q (q (q (w 0xa601480518086 0x2242b184d704b5 0x24042e485c70cd2 0x33344aa81e90356) (w 0x1f0c3e9809f009a 0x245422a886915ce 0x1a3c2c2826d0346 0x93409d8ac70e76)) (q (w 0xa44008404d815a 0x19fc002804d0023 0x14400380391256 0x322a014c0290002) (w 0xb4c16888db0bd6 0x1fdc14881a504c6 0xa4281858504da 0xe40028ac70d1e))) (q (q (w 0x2b1c3478cef0086 0x13841b440298086 0x19a40e380b11246 0x21c42ee85bf0b92) (w 0x16140ae8ccd0356 0x24343898ac70e76 0x1f0c3e987df0f7e 0x9b40238ae70fb2)) (q (w 0x14563868f0002 0x1601480070072 0x24ac014867f0021 0xc3e34005800a) (w 0x542003c001000a 0x4600280070006 0xa600286a10f8d 0x34ba01cc00502a1))))) (q (q (q (q (w 0xdd4021c28703ce 0x400287c70fb6 0x2bc20d40478022 0x11c5d98039009b) (w 0x1b7c0a640518022 0x1ee48a8ce51a72 0x1ec043c00f1835 0x14028875f0276)) (q (w 0x1b7c10e818480f7 0xdbc38e81c5003e 0x33944348d39126a 0x1cba044c03d122a) (w 0x2244d780a3980a 0x13b448a8d390306 0xf403d80ad01de 0x1ee00280510ebe))) (q (q (w 0x34e40a682a103cd 0x4ec043891519ca 0x143af8161010f 0x224007847c8113) (w 0x1d7c03d8bbd010e 0x280a028c00500a2 0x13203dc0050002 0x1a8403d404d9766)) (q (w 0xa60008028810f 0x28ac0e481910179 0x2bc5e0814300ee 0x2a404340b19766) (w 0x1bac50a40a980f6 0x2a402187df05ae 0x181c00087c9009e 0x13403d808700a2)))) (q (q (q (w 0x175a021c08700f6 0x13c57d82d7050e 0x147c02886070fbe 0x1ec02184f102ee) (w 0x2ecc00087c9010e 0x21c5de804308fa 0x2c4083404380f6 0x1f7c26787d0809b)) (q (w 0x2f5434a89730c0e 0x2bec14387c90fbe 0x4026860701f6 0x21c03d80510086) (w 0x2ef4000804d004a 0x1ec02880870086 0x940778028804b 0x10c06380888087))) (q (q (w 0x612012c0250276 0x9401b8209034e 0x1405f4037977a 0x3440014043804a) (w 0x16c4728043004a 0xa8c01b4043808e 0x1d7c01e80a515f6 0x41c0218ce5000a)) (q (w 0x4fc0f780e2806f 0x25dc002875f0f9a 0x12d45b2848f1222 0xdc02180250002) (w 0x1c00080430346 0x4ec5de8576800f 0x10c3af80070022 0x1e00080e1000a))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,16108011703),(2,1523767),(3,1966266),(5,10671562897),(6,131956899332279),(7,10671480865),(9,4612208495361817772064),(11,157788307939360),(12,1277980),(13,138552022368349),(14,7933032308978427805810),(15,11812552846),(16,1288108110657085466),(17,8855491124144945102947),(18,1695930),(19,100955857984381888701390859),(20,15436562590),(22,1585396276149215264),(23,129207314636983),(26,981884782713946144),(28,12483739807),(29,309516747924558108475062059042),(30,1761313),(31,10671497359),(32,63777848885280),(34,1441214006856851488),(37,16107921520),(41,842260001467932702),(42,421969078570239425368011345855012162256918),(44,8117414171977224265882),(45,16107430000),(46,792357794184411916490458497056),(47,129205167005838),(49,103371201253783323810881623),(50,1135033564565127200),(54,10671587361),(61,1523894),(62,127008291610783),(63,6493501639415205978134),(64,64382089098023535004270728),(65,916151799884247203722090364978),(66,10551947481160811274251),(67,1884346),(69,8523238035251233284211),(71,12987642854858214195232),(73,131949046661146),(74,127005875232882),(75,1085495617529675945),(76,579425459663894030720105799722),(78,72843610320855096493342750),(79,623994626214472011642167337105),(80,129205167120538),(81,8634112174271495790734),(85,1080992567254663200),(86,15704342561),(89,1053962173464240143),(91,846827157241300861127171432503),(92,3210003715041821712398),(93,8892375605647496257672),(95,131955221250102),(96,131956093468784),(97,9298140861096138301465),(101,1080990366621220894),(102,87421510402193),(103,1135036314217078898),(106,1012721392360838498943123038222),(107,7933054828629254611086),(110,66194370739048437453832234),(111,846820507706706246277786124343),(115,10671595665),(116,127005875323022),(127,5111617867775427500832477793214490),(128,8523359635189951357043),(129,11879669903),(130,11879669927),(132,886435798332492456024043438095),(133,11409670183),(137,9297978731509888548896),(138,11409891470),(139,132506654916777),(142,127005405561001),(143,563013731203121184),(144,12416532649),(145,1288047087694594070),(146,1288047087694594062),(147,1288047087694561294),(148,1288046537603203086),(149,193521630044177),(150,1058470171877425339),(151,72846303955387251690709106),(152,34760380900121621876555808),(158,132506923581613),(162,100616455241842),(163,596756922297770343022726357107),(164,7674777876552794341512),(167,827016490425869025852934111246),(168,12215115830),(169,127005874421792),(170,8634112174271495790751),(171,86871620321313),(172,1040449723772100767),(173,203417369485362),(175,120411020517535),(177,1139539913039372445),(180,23019094048),(181,1053962723758031002),(183,1022419932166848682),(185,37783175096029308653264927),(186,1753174),(188,132506655146153),(190,76170370127770295754121246),(192,11140472847),(194,12081004712),(197,132503433461929),(198,1049465169229775018),(201,15503532199),(202,8892371075658583056529),(203,15772123323),(204,968389931717550246),(205,1058470169796780186),(209,10604478497),(210,175925887426592),(215,14429937823),(216,113810192195738),(219,16174686377),(222,102815948292238),(223,132506654687401),(224,127558852821161),(225,16174686381),(229,1342104577746755594),(230,12550774955),(231,846779545558401138),(232,1080977172481318944),(233,129205167038621),(234,129205166882958),(235,129205234262170),(236,113254932422687),(237,8892172917275649982630),(241,132506654679182),(244,113260301500449),(245,98967926169768),(248,1080994218401956027),(250,16174710961),(251,954876934013198478),(252,1135037413930401981),(253,127008761004201),(255,132502292406414),(256,126456052400270),(257,129205166882930),(258,119852807495711),(259,127005875200114),(260,127005875413142),(261,9298217461877927280794),(262,11879653521),(264,8523418181985845526698),(265,132506923147430),(266,279804675455404998278110265373),(267,1499303),(268,11806735941478715457568),(269,623994626214472011643241201809),(271,1085493966584332461),(272,1139543212648317115),(273,86446866914381592246091807),(274,69823509827029155035996183),(275,1080990919329890446),(276,8375664074963968802930),(278,5239289681088539263002),(281,127004935708817),(283,1378164162030895155),(284,1058472368820109454),(285,71031291376486988984352799),(286,8892384613398117712041),(288,792352655364279843435109941278),(289,12148170866),(291,102816619053134),(292,12282388594),(293,12550824050),(294,704545),(296,623986767200506808178731532312),(304,132505044074641),(306,103916265455784),(312,8634116675671562698867),(317,1135039059707453552),(321,8597025012095827361942),(325,1896078670880497686),(327,1837537374155546696),(329,127005942538418),(330,4612203994514123972650),(338,134152365236338),(339,12416630936),(340,3449203),(343,1040455773099507895),(345,129207784521915),(366,1837523629790265373),(368,563013182924087356),(374,2515266397298923014271456770277404),(381,203417369329699),(382,119311441690777),(384,1080983763376594976),(386,7583752224),(394,1080963976730509342),(400,1080990368231374880),(402,15167873138),(403,968389382297403545),(405,4026990624),(406,7583899680),(409,1441281085924638752),(412,103366643630194),(418,175933739204640),(420,69519949801193041362862112),(421,563013181514416160),(425,563009333223718944),(431,563013732344225824),(433,2877845206683120386054),(435,1040455773166624969),(448,15054128499942016802848),(452,226506978885649),(454,1053962173465305230),(456,37782621576590413753745425),(457,8523287577596651708530),(462,1080982120619196528),(485,116004315774998),(492,139100771557490),(495,1139531115805499549),(499,139103053611165),(502,206715971493961),(503,819734304602423328),(508,132505379938449),(510,117112015798416),(513,247615513834305568113009352727),(515,6715326462152962998302),(522,1080983771161034781),(528,14430134386),(529,14698569842),(539,1103500118286581875),(546,23624130592),(550,188022327492630),(551,103371201177208933120139334),(552,113813212446865),(554,138549069316129),(564,1139531116342476954),(570,1558296054712647754),(571,391843406298734618),(572,1558296054712582170),(594,5301862417),(597,1139531116342124698),(605,1810464),(606,23623073824),(609,68727262109756),(610,106394770212927811797835808),(611,119857237147681),(614,4612167953620597448730),(615,193522435842080),(617,11409866894),(620,10200817688),(622,27649507360),(623,2213825479221526577166),(630,15705358563),(631,15436898419),(632,15705333875),(637,121510599155912),(643,8389066781),(674,563012081130143773),(675,58830449360938),(678,130305953980587),(693,118209782366374),(694,307042983687456028022492430370),(699,100616455323807),(700,103366643654770),(715,16375799922),(717,1085494518957351078),(729,16443400371),(733,134154512908402),(745,116562259992721),(762,120960977617055),(763,15168397426),(768,995410979054829682),(770,896344759624742151614636867626),(774,4026982432),(782,86871888756769),(783,3514655),(786,55616786528941771532173456),(802,123617277192004462493057056),(810,12617998506),(813,127008761258150),(816,30225285546889652440727562),(819,3350827),(825,3350835),(831,3547447),(838,10551929453568162258970),(843,3547457),(845,1085496716705767594),(848,1884343),(863,3514703),(868,1139532214310420634),(874,1441254696504721440),(878,14430150809),(884,47833453879327),(885,1135026963468754974),(890,517973337956999210),(896,3691380768),(899,175930249486368),(901,1053962723153625202),(903,1139531114798792861),(906,3481963),(919,1053962173465280654),(926,8389353504),(928,120960977658043),(932,12987489698381862674464),(937,193521630052369),(940,102816485294234),(942,129758144512187),(943,12214255649),(945,517970588104056911),(946,6973711533054328791094),(947,1080992568865276009),(948,138554908549309),(963,102815746965618),(970,109412029908202684592807978),(976,16443408573),(979,15168135282),(983,8855256897383848738846),(994,1135022565288525917),(1021,10671595673),(1025,175924612169745),(1026,12215058489),(1027,1666400589322141778),(1032,1135007165749575709),(1054,103366643671154),(1071,9334998371030180708458),(1073,1441182670305615901),(1076,126454441230369),(1099,120410080764018),(1102,134153036587122),(1106,9298176929482153582706),(1109,127008023109787),(1112,963870386419859479),(1116,1135031362992357490),(1120,3383583),(1123,4026925088),(1128,126454307012641),(1130,3449209),(1132,1080990919330291919),(1133,655392),(1136,968390482211307670),(1138,7583948832),(1140,1139531114798727325),(1147,428),(1150,17594266599438),(1152,950328),(1156,420),(1160,424),(1161,3481959),(1162,10604380193),(1166,17594266632214),(1173,432),(1176,842274297670320242),(1179,3547423),(1183,6174670880),(1190,170427993702438),(1193,15089999657227509891106),(1200,120960977428594),(1203,138554908508349),(1204,1139513522008596634),(1209,3514721),(1213,3514711),(1214,10551929453568162258958),(1215,3383643),(1218,10552501410720838311962),(1223,1139531116141191322),(1227,176475307655206),(1229,3449175),(1231,916151800253308249208303517746),(1241,3416445),(1244,12617998509),(1246,102815075917977),(1258,102814941667361),(1259,846779546565034098),(1265,819741997626818590),(1271,8633787858466026315806),(1274,124259243876466),(1282,1044962121573064870),(1287,1053962723422486682),(1291,4612208486565456117789),(1293,103916131229862),(1297,102816753819802),(1305,1134993975368638494),(1306,11812552870),(1308,1693422187086413880),(1309,13208386732862775025702),(1313,193522435358749),(1315,1053962723153674399),(1319,119857371365409),(1334,120410953302203),(1336,409845160357371918),(1337,1040455773099507878),(1340,120960977617083),(1341,1585329197416046624),(1356,1035946125889749142),(1368,138553096110173),(1370,120410617782426),(1373,1612350795918622790),(1375,139100771688618),(1379,413),(1382,11812520078),(1383,1139535512979595432),(1388,26297162157928485549760526),(1392,481935743771099215),(1395,100066161795102),(1405,15503655095),(1406,68725584314442),(1407,127007620407462),(1422,134702725243050),(1429,1040449725517127830),(1445,103371644007166290231484498),(1446,8634112154473641828406),(1449,986372986628210710),(1451,1085494518957400233),(1452,193519348686880),(1463,19260997664),(1492,15772115115),(1497,13892837519),(1502,15503646887),(1504,113810125045910),(1508,8043600154838469697559),(1509,16174686353),(1523,11843201539279130247199),(1524,1139513520800653469),(1529,120960977592525),(1530,100616052662429),(1532,127008090284239),(1533,103366643630231),(1539,9335115471769533120691),(1547,1612345298024587305),(1568,124806650757288),(1575,68724845707293),(1588,1139513522210095258),(1594,753696),(1598,116010759012502),(1605,852024),(1609,129205167079578),(1623,100065222270992),(1632,1135007167762841632),(1636,10470162465),(1642,113261912113209),(1644,113260167282721),(1645,131953610063929),(1650,10604445729),(1664,62126433763345),(1669,12550840477),(1673,1612398075589746786),(1674,12617998487),(1681,87971601793169),(1687,86871619608606),(1692,13892722831),(1693,10469253151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xac03a806b0221 0xa840c281ed0ad6 0x2f2c57d8a35028e 0x1f1c0ca8025042e) (w 0xa400380050002 0x1f1c0148025025e 0x4600380050002 0x1f24012809d025d)) (q (w 0x1400087c71a5e 0x44015c029000e 0x440b2802a8023 0x9425287cc8023) (w 0x4600080110ed6 0xb5400281530f8d 0x443d280290f92 0x51c09740118002))) (q (q (w 0xa448a8007004a 0x1400087c719ca 0x62a000c011007a 0xabc620848d0a9e) (w 0x1f407a820918fa 0x1c0128213015e 0xaaa008cbbd0002 0x15dc0af8029818a)) (q (w 0xabc05a81590412 0x2ef400884f116ae 0x21c00080250072 0x36c1164011800e) (w 0x206c3d482d5092e 0x39c0ff8bbd1026 0x40038005007e 0x2bfc47083428057)))) (q (q (q (w 0x2d5c2a5859d07fa 0x62c08b85310546 0x82463e818503ea 0x941098afb015e) (w 0xde5de8001000e 0x117410480290aed 0xabc05a81590332 0xdc2788b570a3a)) (q (w 0x440158039177a 0x1c0438001004a 0x145fa875e800f 0x2002c13b0002) (w 0x16003800500da 0x1404380950001 0x16156800180f6 0x336c003c8e519a9))) (q (q (w 0x336c01680068023 0x2ea447481a30666 0x456386ef0d1e 0xe1c44b40258c12) (w 0xbc01240298002 0x13bc01440258002 0xa600083870566 0x15b2015c2030001)) (q (w 0xb9c2a3839705c6 0x8c60b86f5034a 0x1fcc44a87bd1136 0x244c563868f104a) (w 0x7c4301402d9222 0x12cc255898f0b66 0x407882f70e1e 0x2042e98148805f))))) (q (q (q (q (w 0xa1c402801500e6 0xfbc0c28487041e 0xafc2ff88c70656 0x40e682cf05e2) (w 0x1e42228a78806f 0xdc00082c90002 0x2b1c377898f0062 0x3e4000802f039a)) (q (w 0xbc0168001004a 0xc60e280250bc6 0x29ec1dc80d505b9 0x2d6410a8a7a806f) (w 0xe642c8701034a 0x12cc255854d180d 0x3c417b83df0e1e 0x1b24244403f8002))) (q (q (w 0x151c06e836f0456 0x138c01c40438002 0xbec02184f3169a 0x1bbc3478a0f0802) (w 0x3e448482a9158e 0x401f8019038a 0xc4055803f005a 0xc60e280250bc6)) (q (w 0xc40d1802f007d 0x34e4085402f804a 0x2084411876f1476 0x1b5466d82910712) (w 0x24444898ac70d1e 0x1b52018c0010346 0x23a40d180310022 0x94563868f005e)))) (q (q (q (w 0xa4451c40118002 0x1cec411889f0ece 0x1fdc01b402f958e 0x2aec27b88290fbe) (w 0x1bd414a86050a8e 0x24dc56386ef09c6 0x244438a89131256 0x151442c4037865a)) (q (w 0x35201bc0371132 0xe046278547076a 0x21743ed88a30046 0xdc41287f3110e) (w 0x24ac49b8ac70dde 0x4600886088047 0x41668079141d 0xe611f8000806f))) (q (q (w 0x201fc2f10001 0x2ea4000404385de 0x1361258000808f 0x2027c0f90001) (w 0x3dc000405181e2 0x1d6161800080db 0x203dc0f30001 0xb1c000407d81da)) (q (w 0x2261658000810f 0x204ec2c90001 0xb3400040a585ee 0x2be00282368153) (w 0x2058c0050395 0x91400040b5839a 0x31615f8000817b 0x2063c2f50001)))))) (q (q (q (q (q (w 0xb0400040d185e6 0x36e4de800081ab 0x206ecb1d0001 0x29e400040e18eca) (w 0x3963c3800081c7 0x2073c6550001 0x227400040eb825a 0x3be0de800081db)) (q (w 0x2078ca230001 0x2fec00040f3914a 0x3de002866081eb 0x207cc9310001) (w 0x31a400040fb82c6 0x42e4dc8000820f 0x2088c16f0001 0x2584000411b9a16))) (q (q (w 0x4be00282ec825b 0x2050c0a10001 0x15e4000413793aa 0x4fe0e780008273) (w 0x20a0c1970001 0x324c000414383ae 0x5260cd8000828f 0x20a5c75d0001)) (q (w 0x275c000414d8442 0x17e02f800082a7 0x20accd150001 0x7c4000415d8666) (w 0x5863a0800082bf 0x20b1c2470001 0x2b3c00041658e1e 0x5de0ed800082df)))) (q (q (q (w 0x20c1cabf0001 0xe4c000405380a6 0x63e4fa80008317 0x20c8c2830001) (w 0x1e9c00041958416 0x6661088000832f 0x20cdc7590001 0xf64000419d97d2)) (q (w 0x16602c80008343 0x20d3c21f0001 0x6bc00041a98672 0x22e04580008357) (w 0x2080c1010001 0x29b400041ad8452 0x6d611c8000835f 0x20dec1d50001))) (q (q (w 0x74c00041c78446 0x72e1ce80008393 0x20e6c83d0001 0x8ec00041cf92d2) (w 0x1600280548003 0x1dba02ac1150309 0x15208ac8251a02 0x1ea2077c19b01de)) (q (w 0x17da0e9c8291486 0xc008802509da 0x4602780a88007 0x2fcc11e8419012d) (w 0x236c24783d301c6 0x69c0218185097a 0x9656386ef008e 0x1bbc01281a503a5))))) (q (q (q (q (w 0x181c1678ac70d1e 0x5d2012c003013a 0x201c41440979696 0x107c04b41d3969a) (w 0x283c20088f712f6 0x960278047004a 0x25e03c84bb01c5 0x9203fc09b00fd)) (q (w 0x4340334025812e 0x652033c2ff021e 0x6cc03383f9095a 0x7d40c280e3146a) (w 0x50c0cd804900f2 0x440278067837a 0xc0d384ef029a 0x4204bc029004a))) (q (q (w 0x460128097009a 0x2ad40c683c50479 0x7d40c28055091a 0xdc0cd80a900f2) (w 0x94001804f034e 0x19c0a340118022 0xa40d1805101f6 0x9600181a7008e)) (q (w 0xa65e586070435 0x7a450783310795 0x144029809b0052 0x940d1891510d2) (w 0x69c008824d0ebe 0x52a001c6a10006 0x4627781430bfa 0x35c2e983a300c1)))) (q (q (q (w 0x29c00a808103ee 0x86414388051a72 0xb3c01681850612 0x178c04e81cf020e) (w 0x2d40e2892b0d2e 0x4643a4802c802b 0x57c1d083ad08a2 0x178c63a848f0c06)) (q (w 0x1ac21b8ac70dde 0x54062803900e2 0x560018011038a 0x25f441287530edd) (w 0x28c18a80331a72 0x2b1c377801502ea 0xc008892b126e 0x245469c80a2802b))) (q (q (w 0xc0088015007a 0x8340958cae802b 0x2b1c377803903d6 0x336c57382cf013a) (w 0x24ac34b830d118e 0x162012c015041e 0x4ec0d180a507ce 0x54081838d004a)) (q (w 0xc200ac0030022 0x4400a8089014a 0xc24003802c8023 0x24ac34b82cf014a) (w 0x1fc18a40078bc6 0x1e454c8175017e 0x1c04e822b01ea 0x4427780eb038a))))))) (q (q (q (q (q (q (w 0xf6c26e40158006 0x83c1868cdb19aa 0x24ac5638697002a 0x1e5452740158022) (w 0x5405681e910d2 0x3ac4888715038a 0x5600184ef0022 0x335414c802701ed)) (q (w 0xc2c18481df19b6 0x68c0ad800713c6 0xb3c052822b033e 0x2240548183030a) (w 0x1afc15480150336 0x23dc4848697126e 0xc00880eb1256 0x694412400789de))) (q (q (w 0x1c304401180ba 0x267c4728082800f 0x4ba00ac9090552 0x156c2af8829008a) (w 0x9ec00a825302e2 0x24ac34b80230022 0x46017809909ee 0x69440d80e118e9)) (q (w 0x564958697059e 0x6840d140238352 0x940018022804b 0x492003c609000e) (w 0x1f1c4108b4d0212 0x2444489892b126e 0x8e02380d3060a 0x714011807d0059)))) (q (q (q (w 0x1c00185e3008e 0x138c689872e8047 0x24dc09280650066 0x9e48889131256) (w 0x1cba016ca3302f9 0x9c016403180c6 0xc011802f04f6 0x8e023800701a6)) (q (w 0x63c0ba809b0691 0x9e02384ed123a 0xb641281cb1309 0x34c2f18315004e) (w 0x8c003892b126e 0x9e01687da8047 0x4a2011c0230c11 0x11c04d86e90166))) (q (q (w 0x8c126875f0196 0x34c001892b126e 0x540734023800e 0x8e0118003002b) (w 0x8a016c04d010d 0x205a011c007026e 0xbe410881b0f2a 0x24fc2df848f0c05)) (q (w 0x1cec2c4858b0bb6 0x217201ec559158e 0x11644a887b0f2a 0x11438082910079) (w 0x440558099005e 0x1c0e2804701aa 0x8c00189110e2a 0x9a008c003002a))))) (q (q (q (q (w 0x8c495893703a2 0x1e00380d30022 0x245419886e900a5 0x1d7c126886903d2) (w 0x1e01180070023 0x5647e809b0229 0x24dc09280330401 0x5c01081b48047)) (q (w 0x8603e87a4802f 0x49c06980330379 0x128c01d40278246 0x26cc46a85ed0bb6) (w 0x1a4434982e905ca 0x1704148815d0026 0x206c3f6887710fe 0x117c1e481bc8027))) (q (q (w 0x11d423c840101a6 0x1e4193403b86de 0x1f40de81470792 0x1e8c17e803b1562) (w 0x25fc013808d0122 0x434781751182 0x11c34d829102ba 0xf62e0835e8077)) (q (w 0x4c01e803b1051 0x13bc2a985570ab2 0x2f22009c0470c0e 0x2304013808d003a) (w 0x574000868f02ea 0x11c34d881b0522 0x23404882508003 0x57434788c1004e)))) (q (q (q (w 0x39406980170522 0x133c07f4017808e 0x5d40e388c10dde 0x34c303869b002e) (w 0x11c009800101ca 0x1bea00bc003000e 0x20a424a84bd0046 0x3940698001002e)) (q (w 0xc00386070026 0x25cc2674001808e 0x1f7c57382410d2a 0x181c00087c70fa2) (w 0x2452000c003000e 0x11c003800104c2 0x4e27780ea8003 0x24ac148869702b9))) (q (q (w 0xd200ec829002f 0x1c303801d002e 0x1f401540178006 0x400980170346) (w 0x181c00340018006 0xfb4147893e802f 0x1704401839112a6 0x21fc3bc8701034a)) (q (w 0x1a5c3f6887310ee 0x76563873b1256 0x1254480825d025d 0x56c4a684bd02da) (w 0x2740c2822b033e 0x19fc07e807d0236 0x24241548ac70dde 0xb3c38081e50522)))))) (q (q (q (q (q (w 0x8e4958697034a 0x8c013cab118e9 0x69c014801d0047 0xc0008017000e) (w 0xd6660881a803b 0x760018017003a 0xb3c09c8ab10979 0x1bbc4958697034a)) (q (w 0x740018017158e 0x24540018017006a 0x400381a70052 0xe0460b8952803b) (w 0x21e443f81a509c6 0x214c3f6887310ee 0x1bbc49586971036 0xee4888913158e))) (q (q (w 0x8e01d81a70045 0x130c0f086670161 0x170401780850702 0x207441188171052) (w 0x24ac49b803b0046 0x244438a8ac70dde 0xe0460b86448047 0x1f5c3ef87cd13de)) (q (w 0x8c3e387c30fa6 0x244c56386ef000e 0x7400180171222 0x2bc4a640018002) (w 0x1c1c4a986730312 0x21dc43f81a50702 0x1a5c42987ed10e6 0x2b1c377892b0cfe)))) (q (q (q (w 0x21842018004800f 0x19fc3fb888f1132 0x6940f2873d1256 0x24ac34b82910e02) (w 0x31d2002c035000e 0x5c00080050dd6 0x74008801d0006 0x31c08540018d42)) (q (w 0x4340ca4003830a 0x1c42fe85f50266 0x51c0a5814300f2 0x2d4a002c06d0292) (w 0x1b40ba8bc1011a 0x12a003c0010356 0x181c00380bf060a 0x12f414586f2800f))) (q (q (w 0x1cc0a88487091e 0x1b40ba8bc1011a 0x37a008c0010356 0x3340e984c50ff6) (w 0x1cc4cd82a90dde 0x283c4848ac70802 0x1b40ba80070022 0x427781ab000a)) (q (w 0x4ec0d88a46800f 0x13bc0368005000e 0x2ecc0da40058002 0x140aa80078026) (w 0x2172008c0010356 0xc1418083210ec6 0x6ac0ba8607017e 0x5e39e889e8027))))) (q (q (q (q (w 0x2bf455887fb016d 0x74c00b837315c2 0x4c047803b0812 0x2b1c377899b02ea) (w 0x6ac00389090552 0x4600080050022 0x131a009c1ab02a9 0x6744688cd90ec6)) (q (w 0x136200bc13b0002 0x5d43af80c301b6 0x5d400b81ab0276 0x6ac00380110026) (w 0xaa002c001000a 0x6002800100f6 0x42768005032d 0x11c0b540018d42))) (q (q (w 0x1e00a87ae800b 0x41a008c1a51035 0x34e400340138486 0xb8441240078066) (w 0x28d200ac8231052 0x247200bc1b90366 0x23dc30f81250012 0x761a28acc8013)) (q (w 0x69400a40238326 0x8c0c28107002b 0x2d44958697000e 0x13c400088d902ea) (w 0x8e04e82cf028e 0x68c0b282e108a9 0x2741678023015a 0xc2011c1470182)))) (q (q (q (w 0x23dc4bd82cf000e 0xae27888d902ea 0x23dc4bd844f02e9 0x51c015809c805f) (w 0xbc194872e8057 0x8c01589151a72 0x51c278800111b2 0x4b421186008047)) (q (w 0x1c34b801c8057 0x10840ba801d9256 0x5bc2fc81930b76 0x65c04e82cf0c12) (w 0xc401286088063 0x144c39740258002 0x9200ec007003a 0x60446340238046))) (q (q (w 0x23dc30f831512fa 0x42012c175017e 0x64113803314e2 0x6140c98025000a) (w 0x2d40008107039e 0x278c495869709e2 0x540a38023059e 0x51c4958697059e)) (q (w 0x73c3044005813a 0x1600280118346 0x16ec16784210049 0x6140c9809d0bf2) (w 0x140118609020e 0x2a40088001016a 0xca4234802e800b 0x13c446c851d0cb6)))))))) (q (q (q (q (q (q (q (w 0x6140c98079008e 0x405a80050072 0x53c66a40118c12 0x147c01983291916) (w 0x64c0e082270a3a 0x1e401c8a0f030a 0x1afc27880b50002 0x14008804711ee)) (q (w 0x8e06481568023 0x4600280110099 0x59c06488b109bd 0x1245958025862a) (w 0x48400b820f041a 0x40528003023a 0x50c16781bd0066 0x1c4035819b00f2))) (q (q (w 0x285a001c0050022 0xc304402f893a 0x3bc16780068007 0x446c81750112) (w 0x1e00184f10022 0xc60c1819b0309 0x5604482cf0029 0x24ac34b80110062)) (q (w 0x83402440038006 0xc0c9811d09a6 0xe0088001000e 0x61469c80d10c39) (w 0xc044819b01de 0x34ec02940078022 0x3bc0c2804901a2 0x4400380890336)))) (q (q (q (w 0x1c401140078006 0x48400b820d00d6 0xc09d8007023a 0x39400880050002) (w 0x13ec0b040038022 0x165fc8367035e 0xf2405c801b080d 0x1e566851d0066)) (q (w 0x460d2829117cd 0x4457385070fbd 0x46c00c8007030e 0x11c2788179030a) (w 0xd2a003c2cf016a 0x6e41487a9094e 0x8e00081050b35 0x61408d80070035))) (q (q (w 0x2d402384f102f2 0x140118175059e 0x4001804709e2 0x8e5588112800f) (w 0x2d40bc81850236 0x1c02384f1059e 0x5e40c28107013a 0xc02384f10002)) (q (w 0x5e40c28039016a 0x13c405a80030002 0x61c0084007808e 0x278c00d84f114e6) (w 0x5e40c28043059e 0x5d405a804709e2 0x45078607083e 0x1e02380070006))))) (q (q (q (q (w 0xb3c00380430045 0x181c0bc8185013a 0x4001804709e2 0x3642664007816a) (w 0x20a440b881b0f52 0x612008c7c71046 0xc27881790072 0x11c00380b50002)) (q (w 0xd60b98204800f 0x68c0bc811b0309 0x11c05a84f1000e 0x101a003c0030002) (w 0x6c0ba80398172 0x144c23181a30f8a 0x6140e48213027a 0xcc03c8071059e))) (q (q (w 0x6f40a381430336 0x400181bf0062 0x1c054403b800e 0x123c01c801a807b) (w 0x1424380d102ea 0xb3c03c81850066 0xdc044819b01de 0x1627881bf0062)) (q (w 0xb3c0c280d10045 0x6fc01880890336 0x4001803d000a 0xd2002c03b000e) (w 0x14c04f81d9006e 0x2b40d1891508aa 0xec002813b049a 0x400381bf0062)))) (q (q (q (w 0x1da42dd40058006 0x1132003c42117f2 0x100431288b102d2 0x2ac40b385bb0b2e) (w 0x9940d6826b04d2 0x5d40cb80b5030a 0x206c24a83528063 0x16ec2008ad91052)) (q (w 0x1674191855912ce 0xcc19483c7047a 0x78c29881b7022e 0x2d402380290062) (w 0x181c0038175059e 0x1bac20340078056 0x134167802b000e 0x400286070352))) (q (q (w 0x11c38580078006 0x10842dd4029800a 0x15c05d402b84d6 0x1b740fc82a70b3a) (w 0x10842dd89670646 0x78c29881b70092 0x4303802b030a 0x1404e80b50006)) (q (w 0x1834008402b808e 0xd60fc859c8063 0x45c1a1831d15fe 0x6140c98531036e) (w 0xa401580310086 0x4303809d059e 0x1c05a80470006 0x8141b98546800f)))))) (q (q (q (q (q (w 0x22e40ec870b09c2 0x24540218053013e 0x1c09d81a3015a 0x714023804d013a) (w 0xe00180050c0e 0x392003c9970349 0x206a001c0050006 0x5d423b881d0262)) (q (w 0x13c446c83b10a06 0x13c0698005862a 0xa60008003008e 0x62015c04f0005) (w 0xc03e8031882a 0xc09b802b0052 0x1f401340298c0e 0x4dc014802b0006))) (q (q (w 0x4ac1b140278006 0x8941bc81250fc6 0x151c30f89730136 0xc5447b8009123a) (w 0x260ba83b110be 0x247400e809b1021 0xbc3ef401d808e 0x2400e8ae70fa2)) (q (w 0x640ba84e10b7e 0xc9403b809301da 0x34c09c804f1156 0xc03a80d5038a) (w 0x1a32004c001004e 0xbac08f401d96de 0x1f7a014c8291036 0xa400e8ae7142e)))) (q (q (q (w 0x6455881750b7e 0x4e402788ab01da 0x35406980090c0e 0x2600080270006) (w 0xc06a81390061 0x7601580270012 0x9c00180d50271 0x441488040805f)) (q (w 0xbc07685bf1562 0x24023800301aa 0xac013801d0c0e 0x2409c81a28013) (w 0x2600180d5004e 0x5c10780690049 0xcc69c811d0242 0xb3c01f8055030a))) (q (q (w 0xc037818300fa 0x6ec50280090002 0xfc0c28193023a 0x2400081410306) (w 0x12402f40178c12 0x50200ec11d041a 0x7401580eb02de 0x18240008009002e)) (q (w 0x5c0158004802f 0x16000800301a6 0x7ec0c2803f01cd 0x240c1800109e2) (w 0xa44431401d802e 0x83c03e80110032 0x34c0928033003e 0x187c01580090006))))) (q (q (q (q (w 0x14495869711ee 0x82008c01d002e 0x1f443e687df099a 0x1400e80110fb2) (w 0xc06980170056 0x39c1678022800b 0x1f40028607009e 0xa002c0030012)) (q (w 0x16ea002c005026e 0x13401680770bf2 0x182400180050012 0x90c06e82a48023) (w 0x2e40144017830a 0x118c4f185bf02ea 0x6416785130b76 0xc94026806f00ee))) (q (q (w 0x7c03e80e70066 0x44303804f146a 0xc00480050002 0x640e180168033) (w 0x140008011037e 0xc09b80030012 0x11c05e81988007 0x4001800d09e2)) (q (w 0xc7c3d08596800b 0x3c40c2818b0686 0xec407c814502a6 0x9242b580b502c6) (w 0x260cc8207177a 0xc00680050492 0x286c0ac40058002 0x2d5c28b81850322)))) (q (q (q (w 0x2ef402380b509e2 0x360008003000a 0x70c14981110b35 0x2ef40068a3502ee) (w 0x360008003000a 0x92457d800901e5 0xc0028607001a 0x34404440038002)) (q (w 0x22c0d08608800b 0x260008003016a 0xb3c0048cc907dd 0x61411981a900b6) (w 0xc00080b50116 0x28d40c380068013 0x54416781f30456 0x6ac08080e7028e))) (q (q (w 0x1e00080030012 0x1c563868f0029 0x240d581010306 0x3322003c0010006) (w 0x1c006c13b1a46 0x240d58101000a 0x2407280030002 0x1e0398bc0800b)) (q (w 0x5fc04580130c11 0x160018001000a 0x12004c07b0005 0x4d2002c00300f6) (w 0x6a007c13b001e 0x22416780d10c1a 0x6ac08080b50306 0xc0008009001e))))))) (q (q (q (w 0x2bfc01a81cc801f 0x45c5d98343063a 0x64c0f18531036e 0x33c0d580b5030a) (w 0xc000800f0c0e 0x1ec0724011800a 0x4600780030022 0xcac402800b0989)) (q (w 0x1c47b8973059e 0x10c121826b0b76 0x6ac0ba817b027e 0xc00786070022) (w 0x4fc021800d000a 0x440bd8003001e 0x9c2002c00300f6 0x2407480a11766))) (q (w 0xc0d58101016a 0x2540008005177a 0x8003000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h31 h32 h44 h48 h55 h59 h60 h61 h67 h73 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4023 u23 23),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1167,Z2064,Z3222⟩,⟨⟨(R u73 Z489 73),Z4141,(R u73 Z489 73),(R u73 Z489 73)⟩,(R (R Z1390 u95 95) u123 123),Z2320,Z3589⟩,⟨Z675,(R u32 Z1617 32),(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨(R u82 Z912 82),Z1880,Z2804,Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4044,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1214,(R u73 Z2106 73),Z3339⟩,⟨⟨(R Z536 u9 9),Z4162,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1423,(R u48 Z2342 48),Z3637⟩,⟨Z735,(R u98 Z1737 98),(R u60 Z2652 60),Z3826⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z2921,Z3937⟩⟩,⟨⟨⟨Z335,Z4079,Z335,Z335⟩,Z1268,(R u98 Z2160 98),Z3462⟩,⟨Z604,Z1481,(R Z2381 u112 112),Z3688⟩,⟨(R u32 Z783 32),Z1789,(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨(R u82 Z1012 82),(R Z1984 u55 55),(R u60 Z2966 60),Z3960⟩⟩,⟨⟨⟨Z402,Z4113,Z402,Z402⟩,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨Z634,Z1510,Z2488,Z3738⟩,⟨Z805,(R u98 Z1836 98),Z2761,Z3884⟩,⟨(R u18 Z1081 18),(R u48 Z2025 48),(R (R u60 (R Z3097 u44 44) 60) u64 64),(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4028 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1179 u95 95) u119 119),Z2076,(R u128 (R (R (R Z3316 u96 96) u112 112) u124 124) 128)⟩,⟨⟨Z498,Z4146,Z498,Z498⟩,(R u32 Z1395 32),(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨Z707,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z926,(R (R Z1900 u69 69) u97 97),Z2872,Z3919⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4049,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,(R u34 Z2125 34),Z3390⟩,⟨Z544,(R (R Z1445 u96 96) u124 124),Z2354,Z3644⟩,⟨(R Z750 u31 31),Z1746,(R u60 Z2664 60),Z3832⟩,⟨(R u18 Z982 18),(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4093,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u73 Z1277 73),Z2185,Z3467⟩,⟨Z612,(R (R Z1496 u95 95) u125 125),(R u63 (R u48 Z2392 48) 63),Z3703⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z1798 u67 67) u97 97),Z2732,Z3866⟩,⟨Z1043,Z1997,(R u60 Z2978 60),Z3965⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),Z4118,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R u82 Z1331 82),(R (R Z2270 u112 112) u124 124),Z3546⟩,⟨Z647,(R u32 Z1515 32),Z2513,Z3747⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1840 98),Z2776,Z3896⟩,⟨(R u18 Z1094 18),(R u48 Z2031 48),Z3196,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4033 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1196 32),Z2091,Z3321⟩,⟨⟨Z518,Z4152,Z518,Z518⟩,(R u60 (R u32 Z1401 32) 60),(R u48 Z2330 48),Z3615⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),Z2630,Z3801⟩,⟨Z948,Z1905,(R (R Z2881 u55 55) u64 64),Z3926⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4055,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1248,(R u34 Z2137 34),Z3424⟩,⟨(R u73 Z551 73),Z1453,Z2364,Z3665⟩,⟨(R Z772 u111 111),Z1763,Z2680,Z3840⟩,⟨(R u82 Z998 82),Z1958,Z2947,Z3950⟩⟩,⟨⟨⟨Z363,Z4103,Z363,Z363⟩,(R u18 Z1290 18),(R Z2196 u59 59),Z3493⟩,⟨Z617,(R u32 Z1501 32),(R u63 Z2399 63),Z3718⟩,⟨(R u32 Z791 32),(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),Z3875⟩,⟨Z1053,(R (R Z2010 u111 111) u119 119),Z3001,Z3971⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z4123,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,Z1349,Z2276,Z3560⟩,⟨Z654,Z1533,(R (R Z2539 u81 81) u97 97),Z3759⟩,⟨(R u18 (R u1 Z838 1) 18),Z1854,Z2782,Z3902⟩,⟨(R u82 Z1109 82),Z2043,(R (R Z3200 u61 61) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4039,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1202 32),(R u73 Z2097 73),Z3328⟩,⟨⟨Z530,Z4157,Z530,Z530⟩,(R u60 (R u32 Z1407 32) 60),Z2335,Z3620⟩,⟨Z722,(R u34 Z1719 34),(R Z2643 u119 119),Z3813⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1916 34),(R u128 Z2900 128),Z3933⟩⟩,⟨⟨⟨Z315,Z4060,Z315,Z315⟩,Z1262,(R u98 Z2152 98),Z3439⟩,⟨Z571,(R (R Z1470 u31 31) u61 61),(R Z2376 u112 112),Z3682⟩,⟨(R (R Z776 u95 95) u111 111),Z1769,Z2700,Z3854⟩,⟨(R u82 Z1008 82),Z1971,(R (R Z2960 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨Z388,Z4108,Z388,Z388⟩,(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),Z3500⟩,⟨Z622,Z1506,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3724⟩,⟨(R u48 Z795 48),(R u98 Z1826 98),Z2753,Z3880⟩,⟨(R (R Z1072 u69 69) u81 81),Z2017,(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),Z3976⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),Z4128,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3575⟩,⟨(R u73 Z663 73),Z1545,(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R u82 Z906 82),Z1872,Z2789,Z3908⟩,⟨(R u82 Z1120 82),Z2056,(R u128 Z3216 128),(R Z4017 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R Z4024 u23 23),(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R Z1176 u95 95),Z2065,(R Z3228 u125 125)⟩,⟨⟨(R u73 Z491 73),Z4142,(R u73 Z491 73),(R u73 Z491 73)⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨Z681,(R u32 Z1618 32),Z2594,Z3784⟩,⟨(R u82 Z914 82),Z1881,Z2805,Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4045,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1215,(R u73 Z2109 73),Z3341⟩,⟨⟨(R u73 Z539 73),Z4164,(R u73 Z539 73),(R u73 Z539 73)⟩,Z1428,(R u48 Z2343 48),Z3639⟩,⟨(R Z747 u31 31),(R u98 Z1739 98),Z2653,Z3829⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),Z2922,Z3939⟩⟩,⟨⟨⟨Z336,Z4081,Z336,Z336⟩,(R u73 Z1271 73),(R u98 Z2163 98),Z3463⟩,⟨Z606,Z1490,(R u63 (R u48 Z2385 48) 63),Z3691⟩,⟨(R u48 Z784 48),(R (R Z1794 u67 67) u97 97),(R (R Z2724 u55 55) u61 61),Z3862⟩,⟨Z1021,Z1985,(R u60 Z2968 60),Z3961⟩⟩,⟨⟨⟨Z403,Z4114,Z403,Z403⟩,(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨Z638,(R u32 Z1512 32),Z2499,Z3739⟩,⟨Z808,(R u98 Z1837 98),Z2762,Z3885⟩,⟨(R u18 Z1083 18),(R u48 Z2026 48),Z3177,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4029 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2086 u9 9),Z3317⟩,⟨⟨(R Z511 u66 66),Z4147,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u60 Z1398 60),(R Z2327 u125 125),Z3602⟩,⟨Z709,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨Z937,(R (R Z1901 u69 69) u97 97),Z2875,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z287,Z4051,Z287,Z287⟩,Z1235,(R u34 Z2126 34),Z3412⟩,⟨Z545,(R (R Z1446 u96 96) u124 124),Z2361,Z3647⟩,⟨Z752,Z1751,(R u60 Z2665 60),Z3833⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4095,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u73 Z1280 73),(R (R Z2191 u44 44) u59 59),Z3488⟩,⟨Z613,(R (R Z1497 u95 95) u125 125),(R u63 Z2394 63),Z3704⟩,⟨Z788,Z1799,Z2733,Z3868⟩,⟨(R Z1044 u23 23),(R (R Z2005 u111 111) u119 119),Z2990,Z3967⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z4119,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R u82 Z1332 82),(R (R Z2272 u112 112) u124 124),Z3547⟩,⟨Z648,(R u32 Z1516 32),Z2525,Z3749⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1841 98),Z2778,Z3897⟩,⟨(R u82 Z1103 82),Z2034,Z3197,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1197 32),Z2093,Z3324⟩,⟨⟨Z519,Z4153,Z519,Z519⟩,(R u60 Z1403 60),(R u48 Z2331 48),Z3616⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),Z2636,Z3803⟩,⟨Z950,(R u34 Z1906 34),(R (R Z2883 u55 55) u64 64),Z3928⟩⟩,⟨⟨⟨Z300,Z4057,Z300,Z300⟩,(R Z1256 u9 9),(R u98 Z2145 98),Z3427⟩,⟨(R u73 Z554 73),Z1455,Z2365,Z3668⟩,⟨(R (R Z773 u95 95) u111 111),Z1764,Z2692,Z3841⟩,⟨(R u82 Z999 82),Z1959,Z2948,Z3951⟩⟩,⟨⟨⟨Z383,Z4104,Z383,Z383⟩,(R u18 Z1293 18),Z2198,Z3495⟩,⟨Z618,(R u32 Z1502 32),(R u63 Z2401 63),Z3719⟩,⟨(R u48 Z792 48),(R u34 Z1812 34),(R (R Z2748 u119 119) u125 125),Z3876⟩,⟨Z1058,Z2011,(R Z3015 u124 124),Z3973⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z4125,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R (R Z1363 u31 31) u59 59),Z2281,Z3561⟩,⟨(R u73 Z656 73),Z1534,(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,Z2783,Z3904⟩,⟨(R u82 Z1113 82),Z2044,(R (R Z3201 u61 61) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4040,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R Z1205 u23 23),(R u73 Z2100 73),Z3333⟩,⟨⟨Z531,Z4158,Z531,Z531⟩,(R u32 Z1411 32),Z2337,Z3632⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3816⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1922 34),(R u128 Z2903 128),Z3934⟩⟩,⟨⟨⟨Z318,Z4061,Z318,Z318⟩,(R u73 Z1264 73),(R u98 Z2154 98),Z3445⟩,⟨(R Z588 u44 44),(R (R Z1471 u31 31) u61 61),(R Z2377 u112 112),Z3683⟩,⟨Z777,Z1777,Z2706,Z3858⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),(R (R Z2961 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨Z397,Z4109,Z397,Z397⟩,(R u18 Z1305 18),(R Z2218 u111 111),Z3503⟩,⟨Z628,Z1507,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3733⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1827 98),Z2755,Z3881⟩,⟨(R (R Z1074 u69 69) u81 81),(R u48 Z2019 48),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z3977⟩⟩,⟨⟨⟨(R u73 Z455 73),Z4129,(R u73 Z455 73),(R u73 Z455 73)⟩,Z1369,(R Z2302 u61 61),Z3577⟩,⟨(R Z668 u69 69),Z1546,(R u98 (R u82 Z2577 82) 98),Z3764⟩,⟨(R u82 Z907 82),Z1874,Z2795,Z3911⟩,⟨(R u82 Z1121 82),(R Z2058 u112 112),(R u128 Z3217 128),(R Z4018 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4026 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1177 u95 95) u119 119),Z2067,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u73 Z492 73),Z4144,(R u73 Z492 73),(R u73 Z492 73)⟩,(R (R Z1393 u95 95) u123 123),(R Z2324 u111 111),Z3594⟩,⟨Z694,(R u32 Z1623 32),Z2597,Z3787⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1886,Z2859,Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4046,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1218,Z2117,Z3382⟩,⟨⟨(R u73 Z541 73),Z4166,(R u73 Z541 73),(R u73 Z541 73)⟩,(R (R Z1442 u96 96) u124 124),(R u48 Z2344 48),Z3641⟩,⟨(R Z748 u31 31),(R u98 Z1742 98),(R u60 Z2655 60),Z3830⟩,⟨(R u18 Z973 18),(R u98 Z1942 98),Z2932,Z3940⟩⟩,⟨⟨⟨Z346,Z4083,Z346,Z346⟩,(R u73 Z1273 73),Z2166,Z3464⟩,⟨Z610,(R Z1494 u95 95),(R u63 (R u48 Z2388 48) 63),Z3692⟩,⟨(R u32 Z785 32),(R (R Z1795 u67 67) u97 97),(R Z2725 u61 61),Z3863⟩,⟨Z1023,Z1988,(R u60 Z2969 60),(R Z3963 u23 23)⟩⟩,⟨⟨⟨Z404,Z4116,Z404,Z404⟩,(R u82 Z1325 82),Z2253,Z3524⟩,⟨(R Z643 u9 9),(R u32 Z1513 32),Z2511,Z3741⟩,⟨Z814,(R u98 Z1838 98),Z2767,Z3886⟩,⟨(R u18 Z1087 18),(R u48 Z2028 48),Z3194,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4030 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2088 u9 9),Z3318⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R u32 Z1399 32),(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z713,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨(R Z938 u23 23),(R (R Z1903 u69 69) u97 97),Z2878,Z3923⟩⟩,⟨⟨⟨Z288,Z4053,Z288,Z288⟩,Z1236,(R u34 Z2134 34),Z3417⟩,⟨Z548,Z1447,Z2362,Z3654⟩,⟨Z755,Z1752,Z2670,Z3835⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),(R (R Z2938 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨Z353,Z4097,Z353,Z353⟩,(R Z1283 u81 81),(R (R Z2193 u44 44) u59 59),Z3489⟩,⟨Z614,(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3706⟩,⟨(R u32 Z789 32),(R u34 Z1800 34),Z2736,Z3873⟩,⟨(R Z1046 u23 23),(R (R Z2008 u111 111) u119 119),Z2997,Z3969⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z4120,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,Z1341,(R (R Z2274 u112 112) u124 124),Z3553⟩,⟨(R u73 Z650 73),Z1525,(R (R Z2537 u81 81) u97 97),Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,Z2779,(R Z3900 u23 23)⟩,⟨(R u82 Z1107 82),Z2040,(R (R Z3198 u61 61) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨Z184,Z4036,Z184,Z184⟩,(R u32 Z1199 32),(R u73 Z2094 73),Z3325⟩,⟨⟨Z522,Z4154,Z522,Z522⟩,(R u60 Z1404 60),(R u48 Z2332 48),Z3618⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3806⟩,⟨Z952,(R u34 Z1910 34),(R (R Z2884 u55 55) u64 64),Z3929⟩⟩,⟨⟨⟨Z302,Z4058,Z302,Z302⟩,(R Z1259 u9 9),(R u98 Z2148 98),Z3432⟩,⟨Z557,Z1464,Z2374,Z3670⟩,⟨(R (R Z774 u95 95) u111 111),Z1765,(R Z2697 u124 124),Z3847⟩,⟨(R u82 Z1000 82),Z1962,Z2958,Z3953⟩⟩,⟨⟨⟨Z385,Z4106,Z385,Z385⟩,(R u18 Z1297 18),Z2205,Z3496⟩,⟨Z620,(R u32 Z1503 32),(R u63 Z2402 63),Z3721⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1815 34),(R (R Z2750 u119 119) u125 125),Z3878⟩,⟨Z1064,(R u48 Z2013 48),(R Z3017 u124 124),Z3974⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z4126,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R (R Z1364 u31 31) u59 59),(R Z2297 u61 61),Z3572⟩,⟨(R u73 Z657 73),Z1535,(R u34 (R u18 Z2557 18) 34),Z3761⟩,⟨(R u18 Z891 18),Z1867,Z2787,Z3906⟩,⟨(R u82 Z1115 82),Z2047,(R u128 Z3214 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4042,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1211,Z2102,Z3335⟩,⟨⟨Z532,Z4159,Z532,Z532⟩,(R u60 (R u32 Z1412 32) 60),Z2339,Z3633⟩,⟨Z724,(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3817⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1932 98),(R Z2908 u119 119),Z3935⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4062,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1265,(R u98 Z2157 98),Z3458⟩,⟨(R Z590 u44 44),(R (R Z1473 u31 31) u61 61),(R Z2378 u112 112),Z3684⟩,⟨(R u32 Z780 32),Z1778,Z2707,Z3859⟩,⟨(R u82 Z1010 82),(R Z1982 u55 55),(R (R Z2964 u123 123) u125 125),Z3957⟩⟩,⟨⟨⟨Z398,Z4110,Z398,Z398⟩,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3505⟩,⟨Z632,Z1508,(R (R u48 Z2459 48) u64 64),Z3735⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1828 98),Z2756,Z3882⟩,⟨Z1076,(R u48 Z2020 48),(R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64),Z3978⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z4130,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R Z1388 u95 95),Z2307,Z3578⟩,⟨Z671,(R Z1548 u96 96),(R u98 (R u82 Z2583 82) 98),Z3765⟩,⟨(R u82 Z909 82),Z1875,Z2800,Z3912⟩,⟨Z1156,(R Z2059 u112 112),(R u128 Z3218 128),(R Z4020 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z4027 u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1178 u119 119),Z2070,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,Z1394,(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨Z703,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2604,Z3789⟩,⟨Z917,Z1892,Z2871,Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4047,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1224,(R u34 Z2122 34),Z3385⟩,⟨(R u73 Z542 73),(R (R Z1443 u96 96) u124 124),(R u48 Z2345 48),Z3642⟩,⟨(R Z749 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 Z2656 60),Z3831⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4091,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1274,Z2170,Z3465⟩,⟨Z611,(R (R Z1495 u95 95) u125 125),(R u63 (R u48 Z2390 48) 63),Z3697⟩,⟨(R u48 Z786 48),(R (R Z1796 u67 67) u97 97),(R (R Z2726 u55 55) u61 61),Z3864⟩,⟨Z1032,Z1991,(R u60 Z2977 60),Z3964⟩⟩,⟨⟨⟨Z405,Z4117,Z405,Z405⟩,(R u82 Z1329 82),Z2258,Z3525⟩,⟨(R u73 Z645 73),(R u32 Z1514 32),Z2512,Z3745⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1839 98),Z2768,Z3895⟩,⟨(R u18 Z1089 18),(R u48 Z2029 48),Z3195,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4031 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R Z2089 u9 9),Z3319⟩,⟨⟨Z517,Z4151,Z517,Z517⟩,(R u32 Z1400 32),Z2329,Z3614⟩,⟨Z717,(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3800⟩,⟨(R Z940 u23 23),(R (R Z1904 u69 69) u97 97),(R (R Z2880 u55 55) u64 64),Z3924⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4054,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1242,(R u34 Z2135 34),Z3422⟩,⟨(R u73 Z550 73),Z1452,Z2363,Z3661⟩,⟨(R Z771 u95 95),Z1754,Z2679,Z3837⟩,⟨(R u82 Z997 82),Z1955,Z2946,Z3949⟩⟩,⟨⟨⟨Z362,Z4101,Z362,Z362⟩,Z1288,(R (R Z2195 u44 44) u59 59),Z3491⟩,⟨Z615,Z1500,(R u63 Z2398 63),Z3716⟩,⟨(R u48 Z790 48),(R u34 Z1802 34),Z2745,Z3874⟩,⟨Z1051,(R (R Z2009 u111 111) u119 119),Z2998,Z3970⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z4121,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,Z1344,(R (R Z2275 u112 112) u124 124),Z3559⟩,⟨(R u73 Z651 73),Z1532,(R (R Z2538 u81 81) u97 97),Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,Z2781,Z3901⟩,⟨(R u82 Z1108 82),Z2041,(R (R Z3199 u61 61) u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨Z185,Z4038,Z185,Z185⟩,(R u32 Z1200 32),Z2096,Z3327⟩,⟨⟨Z529,Z4155,Z529,Z529⟩,(R u32 Z1406 32),(R u48 Z2333 48),Z3619⟩,⟨Z721,(R u34 Z1714 34),(R (R Z2642 u119 119) u123 123),Z3810⟩,⟨Z961,(R u34 Z1911 34),(R u128 Z2899 128),Z3930⟩⟩,⟨⟨⟨Z309,Z4059,Z309,Z309⟩,(R Z1260 u9 9),(R u98 Z2151 98),Z3437⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),Z2375,Z3680⟩,⟨(R (R Z775 u95 95) u111 111),Z1768,(R Z2699 u124 124),Z3848⟩,⟨(R u82 Z1007 82),Z1965,(R (R Z2959 u123 123) u125 125),Z3954⟩⟩,⟨⟨⟨Z386,Z4107,Z386,Z386⟩,(R u18 Z1299 18),Z2211,Z3498⟩,⟨Z621,(R u32 Z1504 32),(R u48 Z2450 48),Z3722⟩,⟨(R u32 Z794 32),(R Z1824 u44 44),(R (R Z2752 u119 119) u125 125),Z3879⟩,⟨(R (R Z1070 u69 69) u81 81),(R u48 Z2016 48),(R u60 Z3086 60),Z3975⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),Z4127,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R (R Z1366 u31 31) u59 59),(R Z2299 u61 61),Z3574⟩,⟨Z660,Z1536,(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R u18 (R Z900 u2 2) 18),Z1868,Z2788,Z3907⟩,⟨(R u82 Z1119 82),Z2053,(R u128 Z3215 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4043,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1212,(R u73 Z2103 73),Z3337⟩,⟨⟨(R Z533 u9 9),Z4161,(R Z533 u9 9),(R Z533 u9 9)⟩,(R u60 (R u32 Z1413 32) 60),(R u48 Z2341 48),Z3635⟩,⟨Z729,(R u98 Z1736 98),Z2647,Z3823⟩,⟨Z970,(R u98 Z1936 98),Z2912,Z3936⟩⟩,⟨⟨⟨Z334,Z4064,Z334,Z334⟩,(R u73 Z1267 73),(R u98 Z2158 98),Z3460⟩,⟨Z598,Z1478,(R Z2379 u112 112),Z3686⟩,⟨(R u48 Z781 48),Z1780,(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R u82 Z1011 82),(R Z1983 u55 55),Z2965,Z3958⟩⟩,⟨⟨⟨Z401,Z4111,Z401,Z401⟩,(R u82 Z1316 82),(R Z2220 u123 123),Z3506⟩,⟨Z633,Z1509,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3737⟩,⟨Z804,(R u98 Z1829 98),Z2757,Z3883⟩,⟨(R u18 Z1077 18),Z2021,(R (R u60 (R (R Z3096 u44 44) u59 59) 60) u64 64),Z3980⟩⟩,⟨⟨⟨(R u73 Z486 73),Z4132,(R u73 Z486 73),(R u73 Z486 73)⟩,(R (R Z1389 u95 95) u123 123),Z2311,Z3579⟩,⟨Z674,(R Z1552 u96 96),(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨(R u82 Z910 82),Z1877,Z2802,Z3913⟩,⟨Z1158,(R Z2063 u112 112),(R u128 Z3219 128),(R Z4022 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
