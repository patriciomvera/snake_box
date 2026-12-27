import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2563741 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63225610002451) (lf 136903761928345) (lf 3440955)) (node (lf 3422773267) (lf 136901614297257) (lf 15638257831) (lf 3424633)) (node (lf 18143888220177) (lf 127008023044231) (lf 62129722695729) (lf 131953610063926)) (node (lf 129205167038635) (lf 16174948497) (lf 14020102025498824900668) (lf 129205167038635))) (node (node (lf 13355835527) (lf 3825639475) (lf 120410617757850) (lf 3408207)) (node (lf 1237015) (lf 102816351084699) (lf 136904835915977) (lf 3506559)) (node (lf 30239724216359) (lf 15638012041) (lf 1666395641519685682) (lf 131956025983066)) (node (lf 11879686285) (lf 1089990970954121427) (lf 8658067569) (lf 11879686285))) (node (node (lf 2885902347) (lf 31339772796967) (lf 139103053717661) (lf 3342691)) (node (lf 48932092846089) (lf 8389107757) (lf 15906726059) (lf 128653061865496)) (node (lf 127005875298439) (lf 5436448843) (lf 13724918087124272185396) (lf 138554706460786)) (node (lf 11879702695) (lf 16443416725) (lf 3383707) (lf 11879702695))) (node (node (lf 95118293049483) (lf 3825655861) (lf 63229100089443) (lf 3285391)) (node (lf 120409073868939) (lf 1441222253529661472) (lf 139104396091565) (lf 1490998)) (node (lf 12416524425) (lf 6375956551) (lf 13872528070710125199416) (lf 12416524425)) (node (lf 7583703057) (lf 66526426882133) (lf 3359023) (lf 7583703057)))) (node (node (node (lf 9799024774) (lf 11289920815357093109778) (lf 12765570287955625001034) (lf 3375425)) (node (lf 10403094675) (lf 833265998702641304) (lf 1044962122311188646) (lf 3187075)) (node (lf 1297054836503805968) (lf 5436416071) (lf 13577380161131920359472) (lf 119859250413626)) (node (lf 129205167022219) (lf 63228026200147) (lf 139104664527037) (lf 129205167022219))) (node (node (lf 22541666230281) (lf 7852204085) (lf 14832853205) (lf 3424599)) (node (lf 47832446984199) (lf 846779546229620890) (lf 132506789159081) (lf 95667175669776)) (node (lf 56628540203047) (lf 7181279307) (lf 134706483585203) (lf 128658296356966)) (node (lf 15906218125) (lf 6241820755) (lf 1056881) (lf 15906218125))) (node (node (lf 13624254603) (lf 1396146674501828630) (lf 778327) (lf 3539303)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 1062978719843958954) (lf 138548666662936)) (node (lf 1384489) (lf 7315529805) (lf 136905641320629) (lf 1384489)) (node (lf 792729753094504590) (lf 12617996333166656897094) (lf 3326241) (lf 792729753094504590))) (node (node (lf 3154255887) (lf 8120639543) (lf 133606435250403) (lf 3457393)) (node (lf 1286173) (lf 1679561) (lf 1135039063399415980) (lf 1884262)) (node (lf 58827026571307) (lf 1504253957957533710) (lf 136905641238713) (lf 58827026571307)) (node (lf 132503030849681) (lf 136903762043093) (lf 3522863) (lf 132503030849681)))) (node (node (node (lf 4764852231) (lf 133603213615283) (lf 12765570287405265141786) (lf 3522881)) (node (lf 14161207443) (lf 33539064422427) (lf 62129454243881) (lf 3416479)) (node (lf 10805780625) (lf 14027399367) (lf 132507057856721) (lf 133053390143546)) (node (lf 3288703019) (lf 120410953392339) (lf 139104597409980) (lf 3288703019))) (node (node (lf 92919001325703) (lf 16443154611) (lf 139103053766869) (lf 3391835)) (node (lf 118207768879239) (lf 4094124077) (lf 1117024664621220008) (lf 128652524994576)) (node (lf 10847144912192706764806) (lf 12175328519691929477130) (lf 134156727763122) (lf 138553901154406)) (node (lf 26941189349391) (lf 14564368595) (lf 3293443) (lf 26941189349391))) (node (node (lf 11476885643) (lf 101717107957911) (lf 14564335777) (lf 3359083)) (node (lf 1269787) (lf 851282596235411612) (lf 68727060930605) (lf 119857237147676)) (node (lf 7046832169) (lf 15906480331) (lf 139104933028021) (lf 7046832169)) (node (lf 3288719401) (lf 119311441748167) (lf 3260709) (lf 3288719401))) (node (node (lf 96216999387271) (lf 8120639541) (lf 1892455) (lf 3391859)) (node (lf 121508719730843) (lf 1630279) (lf 1974507) (lf 2031736)) (node (lf 58827026554891) (lf 7583965257) (lf 136905574121656) (lf 58827026554891)) (node (lf 1080961229026328744) (lf 136903762043081) (lf 3408183) (lf 1080961229026328744)))) (node (node (node (lf 11208302727) (lf 133603213598867) (lf 120960977617098) (lf 3293509)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 13282160193960348811304) (lf 3383707)) (node (lf 1482921) (lf 14564335817) (lf 64329148424243) (lf 128657222615126)) (node (lf 11879686315) (lf 133605361377491) (lf 1139544861982818492) (lf 11879686315))) (node (node (lf 1138699) (lf 12685058197) (lf 14832803997) (lf 3539291)) (node (lf 819738705199775878) (lf 68723570860061) (lf 1630362445917470762) (lf 138548129792016)) (node (lf 127005875314855) (lf 129207314768011) (lf 66528306159669) (lf 138554169589866)) (node (lf 1360113478899417102) (lf 14832836821) (lf 3449251) (lf 1360113478899417102))) (node (node (lf 15944059559947) (lf 101167352135830) (lf 14765654176) (lf 3539307)) (node (lf 102814874558603) (lf 4094042145) (lf 139104127639757) (lf 133051376877596)) (node (lf 11342766217) (lf 15906611405) (lf 1135043461982617780) (lf 11342766217)) (node (lf 62125695688721) (lf 118761685926038) (lf 3326247) (lf 62125695688721))) (node (node (lf 7674638247921714299016) (lf 94300641405253634983526424) (lf 1612345848116068390) (lf 3309941)) (node (lf 8117414157133615939724) (lf 56630687883271) (lf 1925295) (lf 102266795671606)) (node (lf 10994736881380184383498) (lf 132505178579089) (lf 2072701) (lf 10994736881380184383498)) (node (lf 63225878454323) (lf 136903762026649) (lf 3522871) (lf 63225878454323))))) (node (node (node (node (lf 1138823) (lf 63225878437907) (lf 9150562459341049888920) (lf 3506491)) (node (lf 5570256915) (lf 136901614297241) (lf 128108608413863) (lf 3449251)) (node (lf 2214830105) (lf 117661167575174) (lf 13577380161132188991568) (lf 133053121708086)) (node (lf 129204227498123) (lf 1080978823225868432) (lf 14020102025498824769596) (lf 129204227498123))) (node (node (lf 11208417415) (lf 4094074931) (lf 1810525) (lf 3457359)) (node (lf 30238247673875) (lf 103366643826858) (lf 136904835915945) (lf 3539327)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 1666395090623021106) (lf 133055537627226)) (node (lf 15906250925) (lf 981902380739747986) (lf 1056893) (lf 15906250925))) (node (node (lf 5033517067) (lf 31339772796951) (lf 9298154428528259072156) (lf 3359079)) (node (lf 101715631349911) (lf 8389107741) (lf 130307900334251) (lf 131951596797976)) (node (lf 819750800968704134) (lf 6241755211) (lf 13724936103172250435636) (lf 138555109113976)) (node (lf 11745452199) (lf 1761367) (lf 3522833) (lf 11745452199))) (node (node (lf 95118293082253) (lf 66524279136309) (lf 194620672491619) (lf 3375473)) (node (lf 837755303000948874) (lf 1441222253261226016) (lf 132507057627309) (lf 1523770)) (node (lf 15637881001) (lf 5033746447) (lf 13872528070710125068344) (lf 15637881001)) (node (lf 97318524526737) (lf 66526426882121) (lf 3408175) (lf 97318524526737)))) (node (node (node (lf 1105927) (lf 102816619602099) (lf 104575551798932480008470554) (lf 3408193)) (node (lf 12013707411) (lf 1116994424494424216) (lf 1908841) (lf 3219847)) (node (lf 88521223381137) (lf 7047028807) (lf 16175177937) (lf 126456320278586)) (node (lf 837765199746654346) (lf 63227623530515) (lf 139104664395965) (lf 837765199746654346))) (node (node (lf 84122371432583) (lf 12416622771) (lf 14832853197) (lf 3473751)) (node (lf 100615582834835) (lf 102816283967642) (lf 136904835670185) (lf 100065222246416)) (node (lf 56628003266567) (lf 7181393995) (lf 133605898215603) (lf 131956831289446)) (node (lf 8707709976289488486540) (lf 7852433491) (lf 3162371) (lf 8707709976289488486540))) (node (node (lf 10403045515) (lf 1396146674501730326) (lf 14832836817) (lf 3211625)) (node (lf 7969822186296669536392) (lf 139100906021037) (lf 1941613) (lf 1277980)) (node (lf 3288670247) (lf 7315628109) (lf 139104664576213) (lf 3288670247)) (node (lf 1450033) (lf 12617996333166656897046) (lf 3178789) (lf 1450033))) (node (node (lf 3154239499) (lf 66524279136297) (lf 15705358563) (lf 3482023)) (node (lf 103914654638235) (lf 1745097) (lf 1080994218401956012) (lf 1917034)) (node (lf 58827831877675) (lf 1504253957554880526) (lf 136905641107641) (lf 58827831877675)) (node (lf 132503030833297) (lf 14564384969) (lf 3162419) (lf 132503030833297)))) (node (node (node (lf 2617434119) (lf 102816619585683) (lf 121510733439179) (lf 3547567)) (node (lf 12013756563) (lf 1414163272303001642) (lf 66527500754985) (lf 3441021)) (node (lf 88521156264080) (lf 14564270279) (lf 1085497268139327664) (lf 136351925076026)) (node (lf 4094009387) (lf 133605092925651) (lf 139104597278908) (lf 4094009387))) (node (node (lf 110512261111943) (lf 12685090997) (lf 139103053766861) (lf 3440987)) (node (lf 118209782161559) (lf 4094124061) (lf 1925227) (lf 131951059927056)) (node (lf 100617059377319) (lf 129207314784459) (lf 133605831098546) (lf 131957099724906)) (node (lf 26941189316623) (lf 14832804051) (lf 3326211) (lf 26941189316623))) (node (node (lf 13624369291) (lf 101717107859607) (lf 14765719760) (lf 3391851)) (node (lf 50031738724379) (lf 1135011022027194524) (lf 13429788191944845393964) (lf 126454307012636)) (node (lf 7046897705) (lf 13758980237) (lf 1135043461982863540) (lf 7046897705)) (node (lf 62125695688745) (lf 119311441748119) (lf 3309861) (lf 62125695688745))) (node (node (lf 82209907429036952849072140) (lf 3825541145) (lf 57731273252903) (lf 3424627)) (node (lf 121508719763613) (lf 6912811079) (lf 1974503) (lf 2064508)) (node (lf 58827831861259) (lf 7583965201) (lf 136905573990584) (lf 58827831861259)) (node (lf 1466419) (lf 136903762043033) (lf 3424567) (lf 1466419)))) (node (node (node (lf 13355786375) (lf 837769598330101906) (lf 120960977617050) (lf 3342661)) (node (lf 117108525703317) (lf 103916399648939) (lf 13282196222757367775272) (lf 3408255)) (node (lf 1482925) (lf 15638077641) (lf 63228563054643) (lf 136353804124246)) (node (lf 12684992683) (lf 120410953375891) (lf 1056863) (lf 12684992683))) (node (node (lf 1812062219) (lf 16443220149) (lf 16980353229) (lf 3318163)) (node (lf 963853893275631750) (lf 4094074909) (lf 1630362445917274154) (lf 1245208)) (node (lf 127004935774343) (lf 119860459298954) (lf 68727329415221) (lf 133057014022256)) (node (lf 1360113478899384334) (lf 16443449557) (lf 3482023) (lf 1360113478899384334))) (node (node (lf 24740957921293) (lf 101167352037526) (lf 14497218720) (lf 3178861)) (node (lf 120407060603019) (lf 3825606689) (lf 139104127639725) (lf 136349911810076)) (node (lf 15637749927) (lf 14832738445) (lf 2039929) (lf 15637749927)) (node (lf 7583703085) (lf 118761685827734) (lf 3162411) (lf 7583703085))) (node (node (lf 7674638256168252850316) (lf 101717107974297) (lf 1612345298024710182) (lf 3342709)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 1892527) (lf 119858981978166)) (node (lf 102816082665643) (lf 16174948553) (lf 68727329366109) (lf 102816082665643)) (node (lf 63225475784723) (lf 16711885001) (lf 3211577) (lf 63225475784723))))) (node (node (node (node (lf 1204359) (lf 11289668611578937106450) (lf 1794139) (lf 3522875)) (node (lf 5570453523) (lf 136901614280857) (lf 15504007367) (lf 3473785)) (node (lf 2214830097) (lf 126457260597382) (lf 13577380161132188991536) (lf 136351656640566)) (node (lf 102816082649227) (lf 1728595) (lf 14020102025498287898684) (lf 102816082649227))) (node (node (lf 13355901063) (lf 7852171315) (lf 68725718605853) (lf 3490127)) (node (lf 47832447000599) (lf 103366643826842) (lf 136905372803273) (lf 85771570872336)) (node (lf 56628540153895) (lf 1663051) (lf 134706483716307) (lf 136354072559706)) (node (lf 12684992653) (lf 1089988771796639890) (lf 8658034801) (lf 12684992653))) (node (node (lf 10403029131) (lf 30239992635415) (lf 6376087639) (lf 3424615)) (node (lf 119307817394327) (lf 103916399665309) (lf 130307900137643) (lf 133051108442136)) (node (lf 1035923583082487942) (lf 7315497035) (lf 139104933028083) (lf 1035923583082487942)) (node (lf 11745452175) (lf 48934106488855) (lf 3178785) (lf 11745452175))) (node (node (lf 112710479126669) (lf 3825655849) (lf 194621209362531) (lf 3408241)) (node (lf 981870491076804746) (lf 630857) (lf 139104127393965) (lf 1753174)) (node (lf 1400875) (lf 1504253957957566534) (lf 13872528070709319761976) (lf 1400875)) (node (lf 132503030849709) (lf 66526426882073) (lf 3440943) (lf 132503030849709)))) (node (node (node (lf 1543626759) (lf 133602945179827) (lf 12765570287955625000986) (lf 3440961)) (node (lf 10403111059) (lf 1531963) (lf 66528037642343) (lf 3375485)) (node (lf 10805813401) (lf 7047094345) (lf 16175177905) (lf 128655343566906)) (node (lf 1053937981860438154) (lf 63228026216531) (lf 139104127525053) (lf 1053937981860438154))) (node (node (lf 92918464454791) (lf 12685058227) (lf 16980353243) (lf 3490135)) (node (lf 118207768879251) (lf 1548349) (lf 1080992019110232232) (lf 102264245534736)) (node (lf 56628540137479) (lf 6107521035) (lf 134156727894226) (lf 133056342933606)) (node (lf 1433647) (lf 6241853525) (lf 3187075) (lf 1433647))) (node (node (lf 11476787339) (lf 1396146124410372118) (lf 14832836769) (lf 3309929)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 68727060930667) (lf 100066027552796)) (node (lf 3825541159) (lf 14027432139) (lf 139104664576181) (lf 3825541159)) (node (lf 3288719405) (lf 12617996333166656798742) (lf 3195173) (lf 3288719405))) (node (node (lf 3154239495) (lf 66524279136281) (lf 16242229475) (lf 3539313)) (node (lf 121506840682651) (lf 1745101) (lf 1135037413930401964) (lf 1966192)) (node (lf 32438747488267) (lf 1712209) (lf 136904835801273) (lf 32438747488267)) (node (lf 132503030800529) (lf 16711885015) (lf 3277107) (lf 132503030800529)))) (node (node (node (lf 4764917767) (lf 133603213631667) (lf 121510733439131) (lf 3178821)) (node (lf 14161240211) (lf 1414163272303001626) (lf 66528037642313) (lf 3539325)) (node (lf 160532187676712) (lf 15638012103) (lf 1990771) (lf 138550948364346)) (node (lf 7315267629) (lf 133605361361107) (lf 139104060407996) (lf 7315267629))) (node (node (lf 110511187435657) (lf 12416622741) (lf 139103053766813) (lf 3473755)) (node (lf 118209782145171) (lf 8389107771) (lf 59930564976683) (lf 133050571571216)) (node (lf 96218610196615) (lf 120410282221707) (lf 2007157) (lf 133056611369066)) (node (lf 25841409253391) (lf 16443416787) (lf 3350935) (lf 25841409253391))) (node (node (lf 13624500363) (lf 100617327796375) (lf 120960776274080) (lf 3441003)) (node (lf 102814874558611) (lf 4094107697) (lf 13429788193594314162220) (lf 128653330300956)) (node (lf 11879653543) (lf 14832771277) (lf 1117027414004367540) (lf 11879653543)) (node (lf 3288719377) (lf 118761685926086) (lf 3326245) (lf 3288719377))) (node (node (lf 82209907429036952849072136) (lf 8120639529) (lf 1612345848116297798) (lf 3539315)) (node (lf 8117288054694580748428) (lf 6912925767) (lf 1974447) (lf 131953073193006)) (node (lf 10994520702001000833034) (lf 16174948557) (lf 1121530463204868280) (lf 10994520702001000833034)) (node (lf 32439284441139) (lf 16711885013) (lf 3473719) (lf 32439284441139)))) (node (node (node (lf 10134610055) (lf 1089971177462849682) (lf 120960977551514) (lf 3293515)) (node (lf 954862087250813074) (lf 103916399648923) (lf 13282196226605859799080) (lf 3441023)) (node (lf 12081004712) (lf 14027399305) (lf 1666395641519816786) (lf 126458467762266)) (node (lf 15906218155) (lf 133605092909203) (lf 25636634718) (lf 15906218155))) (node (node (lf 2885804043) (lf 16443154581) (lf 14832738461) (lf 3514795)) (node (lf 1253401) (lf 8389107765) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 100617059360903) (lf 128656552321162) (lf 68727597867093) (lf 136355548954736)) (node (lf 1360112928808026126) (lf 14564368533) (lf 3514795) (lf 1360112928808026126))) (node (node (lf 86321394720907) (lf 100617260679318) (lf 120960776274080) (lf 3244397)) (node (lf 120409073885339) (lf 1441222253529727024) (lf 130307900154029) (lf 138548935098396)) (node (lf 12416589993) (lf 15906480269) (lf 66528306077753) (lf 12416589993)) (node (lf 62125695672337) (lf 118211594469526) (lf 3244331) (lf 62125695672337))) (node (node (lf 7674638256168252850312) (lf 136901614297269) (lf 15638257891) (lf 3252619)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 131957100691630) (lf 126456051843126)) (node (lf 96218878664843) (lf 14027399313) (lf 68727329366077) (lf 96218878664843)) (node (lf 32439284424723) (lf 14564270233) (lf 3359035) (lf 32439284424723))))) (node (node (node (node (lf 1204363) (lf 11289920813158069854226) (lf 51133398278171) (lf 3350935)) (node (lf 10134659219) (lf 136901614182553) (lf 15504007335) (lf 3539321)) (node (lf 2214797329) (lf 1646665) (lf 13577380161132188794928) (lf 138550679928886)) (node (lf 129205167055019) (lf 63227757764691) (lf 139104664527069) (lf 129205167055019))) (node (node (lf 13356032135) (lf 4094107701) (lf 68725718556701) (lf 3408215)) (node (lf 47832446984211) (lf 103366643761306) (lf 136905372803241) (lf 1179664)) (node (lf 30239724199943) (lf 6107537483) (lf 134706483716275) (lf 138553095848026)) (node (lf 15906349229) (lf 1089990970819895442) (lf 1056889) (lf 15906349229))) (node (node (lf 11476770955) (lf 1396146674501828646) (lf 778331) (lf 3457383)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 15772442795) (lf 136349643374616)) (node (lf 1035927981128999046) (lf 6241787981) (lf 136905641320661) (lf 1035927981128999046)) (node (lf 11745419407) (lf 47834326425623) (lf 3244321) (lf 11745419407))) (node (node (lf 918828892453707914) (lf 3825655833) (lf 194621209395299) (lf 3441009)) (node (lf 981886983751221386) (lf 178126521466952) (lf 1135039063399416012) (lf 1785946)) (node (lf 32438747504683) (lf 1504253957957566478) (lf 136905641238745) (lf 32438747504683)) (node (lf 97318524493969) (lf 14564384981) (lf 3457327) (lf 97318524493969)))) (node (node (node (lf 2617368583) (lf 102816485367955) (lf 12765570287955624935450) (lf 3473729)) (node (lf 12013723795) (lf 33539064487979) (lf 62129454243913) (lf 3391869)) (node (lf 10805813393) (lf 7047159881) (lf 16175145169) (lf 131953878499386)) (node (lf 1417261) (lf 63228026183699) (lf 139104597410012) (lf 1417261))) (node (node (lf 110510650499207) (lf 12148170901) (lf 14832853149) (lf 3359067)) (node (lf 100615582834823) (lf 4094124085) (lf 1117020816129196200) (lf 119856431841296)) (node (lf 10847144907794660253702) (lf 7181262859) (lf 134156727894194) (lf 136354877866086)) (node (lf 26941189349415) (lf 7852499029) (lf 3285391) (lf 26941189349415))) (node (node (lf 13624270987) (lf 101717107957927) (lf 14832771233) (lf 3342697)) (node (lf 7969822190145161560200) (lf 139100905906333) (lf 68727060930637) (lf 102265050841116)) (node (lf 3825606697) (lf 14832738507) (lf 139104933028053) (lf 3825606697)) (node (lf 62125695688749) (lf 12617996332616565440534) (lf 3227941) (lf 62125695688749))) (node (node (lf 96216999387275) (lf 3825639449) (lf 16242262243) (lf 3359091)) (node (lf 103914386186381) (lf 14228750536) (lf 1135039063399170220) (lf 1982578)) (node (lf 58827831894059) (lf 7583965261) (lf 136905574121688) (lf 58827831894059)) (node (lf 797232803100295312) (lf 14564384921) (lf 3359031) (lf 797232803100295312)))) (node (node (node (lf 10134560903) (lf 133602945163411) (lf 121510733373595) (lf 3227973)) (node (lf 14161436819) (lf 1414163272302936090) (lf 66528037642281) (lf 3359103)) (node (lf 1417385) (lf 13490512009) (lf 64329148555315) (lf 119861129461846)) (node (lf 7315365933) (lf 120410819158163) (lf 1139544861982818492) (lf 7315365933))) (node (node (lf 900812294652502150) (lf 16443187381) (lf 16980353237) (lf 3490139)) (node (lf 118209782145159) (lf 68723570860085) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 100616656707719) (lf 129206375243915) (lf 68727597867123) (lf 136355146301546)) (node (lf 1360113478899417126) (lf 14295916693) (lf 3416479) (lf 1360113478899417126))) (node (node (lf 7453250302387237781643) (lf 101167352135846) (lf 14765719712) (lf 3457387)) (node (lf 120407060603027) (lf 4094107681) (lf 139104396091627) (lf 131951865233436)) (node (lf 12416524455) (lf 15906513101) (lf 1135041812513849524) (lf 12416524455)) (node (lf 7583703087) (lf 972895731106496662) (lf 3162407) (lf 7583703087))) (node (node (lf 6493974569610265067656) (lf 8120639513) (lf 1612345848116297766) (lf 3277173)) (node (lf 8117414157133615939732) (lf 6912794631) (lf 1925351) (lf 136351119769646)) (node (lf 10994736874783114616842) (lf 14027432081) (lf 136904768684216) (lf 10994736874783114616842)) (node (lf 63225610018867) (lf 14564368537) (lf 3506487) (lf 63225610018867)))) (node (node (node (lf 11208351879) (lf 1089973376486105234) (lf 990912328639266970) (lf 3359055)) (node (lf 954862087519248530) (lf 103916399583387) (lf 136905372803303) (lf 3473791)) (node (lf 1368103) (lf 15638143177) (lf 1666395641519816754) (lf 128657491050586)) (node (lf 12685025453) (lf 133605361344659) (lf 8658067577) (lf 12685025453))) (node (node (lf 5033287691) (lf 1499191) (lf 16980353181) (lf 3162467)) (node (lf 48930482233367) (lf 4094009373) (lf 15906726091) (lf 119856968712216)) (node (lf 127005875364007) (lf 1679437) (lf 68727597867061) (lf 138554572243056)) (node (lf 11879702699) (lf 16443482325) (lf 3547567) (lf 11879702699))) (node (node (lf 95117487743115) (lf 1515577) (lf 1859683) (lf 3342701)) (node (lf 120409073868947) (lf 1441222253529727008) (lf 139104396091597) (lf 1425454)) (node (lf 15637815465) (lf 5436432455) (lf 13872528070710125199448) (lf 15637815465)) (node (lf 7583703081) (lf 1777753) (lf 3309867) (lf 7583703081))) (node (node (lf 3422740499) (lf 101717107875993) (lf 128108608643271) (lf 3375481)) (node (lf 1318945) (lf 127007083520135) (lf 1974385) (lf 128655075131446)) (node (lf 102815948431499) (lf 132505178546321) (lf 14020102025498824900700) (lf 102815948431499)) (node (lf 63225878470707) (lf 16711884953) (lf 3391803) (lf 63225878470707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa23a2c39907a9 0xbba354c1e103ae 0x1a6432147478632 0x1d2634c86088c87) (w 0x18423a5c08d0549 0x1d3617186118b7e 0x18343a7c6830d01 0x1a0434186668ea3)) (q (w 0x1d4e0f082e28d03 0x19fc3aac6990bc1 0x1d66246855e8eaf 0x16f43adc6a10b39) (w 0x170434b859c8ebb 0x158a3b0c67f0ebf 0x1a642fe476384ee 0x186431d85d28bfb))) (q (q (w 0x158a3b2c2e7022a 0x16ec32347678ec2 0x9623b5c47b0ed3 0x1d242f0476d82ae) (w 0x1dbe1cc84188bc3 0x198a3b8c34d0e8d 0x142434b87738d32 0x19723bac48d0b3a)) (q (w 0x45426985cf0cfa 0x1dde09481b689a7 0x198a3bcc21504b1 0x854151477b8eaa) (w 0x1dfe0eb82e28efb 0x1e062ce85bf0d45 0x16723c1c2b30dad 0x5bc0dc469d8d3a)))) (q (q (q (w 0x1e1e36f86e30f0b 0x17aa3c4c2190011 0x81c2e585eb8d12 0x9a41234207822a) (w 0x1e3615a82dc8f17 0x14123c7c2370ab1 0xda0e9c1d3092e 0xc641ed47918032)) (q (w 0x1a0428247938622 0x8ac10d47958aca 0x66c0ce85908f2f 0x1e6e2f281ba8f33) (w 0x115c22c83b10ee1 0x15da3cec41d0836 0xffc2bb479f87e6 0x1e8e2a285308f43))) (q (q (w 0x1a323d2c2cd0549 0x19ac31145c18b82 0x1ea62d186f28f4f 0x18923d5c37b08b5) (w 0x16e42f946258c7a 0x1a3c348860a8be7 0x35c06d80088f5b 0x35406c80088f5f)) (q (w 0x18be34c862e8f63 0x17fa2dec5bd0c05 0x16f431b46038d22 0x1ec43d787088b7b) (w 0x1ece2da861a8f5f 0xbba3c0c7810bf1 0x1c5a3dac43b086e 0x179a3dbc4470892))))) (q (q (q (q (w 0x183c0dd87b98b76 0x1ef622486e48f77 0x158a2f7c6990bdd 0x17bc30447bf8ea2) (w 0x1dc420c47c18496 0x18a23e1c42d08b2 0x19ac34f46298d06 0x6ec2f3c59d0bce)) (q (w 0x17a62df85e88f8b 0x1a3a3e3c43305dd 0x1a2c2e647c98d22 0x9622fdc1150bf6) (w 0x16bc2f647cb8506 0x1752104c5d10412 0x15ca2d7c1150b6a 0x14415145b58a8a))) (q (q (w 0x61400445d5854a 0x1f361cd83d88bdb 0x1ed23e7c5450a5d 0x1a4431847d186f6) (w 0x1bcc3e886ec8c63 0x1f562d386f08fa7 0x1ed4177837508a5 0x15cc2bb854f094a)) (q (w 0x1f6632284788faf 0x15ba38dc5a70e35 0x16e43ec47db8a8a 0x1cb41c6871c8fb3) (w 0xad415986dc8fbb 0xb843a486968fbf 0x1d2616186978b3a 0x9e23f0c48d08f1)))) (q (q (q (w 0x118437542798bf6 0x27a3f1c6ef0bf7 0x18f4350422f845e 0x2ac10982588d43) (w 0x1f9e2dd86688fcb 0x19fc328c6990ca1 0xae40b782968fd3 0x1fb60ea82e28fd7)) (q (w 0x166c0ea87bb05c5 0x19ce34186728f77 0x1a6433746018c02 0x10841a7833c8d33) (w 0x16fc33a47ef8836 0x7be0ae81ee8fe3 0x1fce2c187ad05bd 0x17c23fac7ad0b05))) (q (q (w 0xa8a3fbc6710d22 0x1fe6156816503e6 0x160c2e0c5c10cdd 0x1fee33f85648cdf) (w 0x1ff611582330549 0x172c3ffc6890b55 0x5c4400c1150002 0x14dc378480382d2)) (q (w 0x19c63488670900b 0x6f2403c6990cfd 0x9a439b480982de 0x201640286f29017) (w 0x17860dc85e105c1 0x16ae2d685ab0001 0x14822d6c7c90cc9 0x1a442f1480d8a6e)))))) (q (q (q (q (q (w 0x9a4363480f8bfe 0x5bc37b481184ce 0x4a412546f78e26 0x20560ff82989027) (w 0x160a2dfc5bf0c09 0x4a423d46058a6e 0x20662dd85f4902f 0xb8a3fbc7f70a41)) (q (w 0x12343fd481b84d2 0x207624685648ff7 0x183a30fc7730c3d 0x14d42c745bb8b76) (w 0x16ee2dd86688ee7 0x207e29a82ad0b25 0x1f1a410c7570ac9 0xeec2aa47c78862))) (q (q (w 0x209620a82a69047 0x106a413c5350b25 0x19ac32b482981be 0x191e40c86469057) (w 0x16542c7823b0aa9 0x20b60ff82949033 0x17c4417c6910ca5 0x20ce29a85909063)) (q (w 0xa4a41ac4610979 0x1dec0dc48378b7e 0x20e61df85948ef7 0x1d4a41dc48b08e9) (w 0x75435947538b36 0x1ace0d681d70dea 0x161237ac59b1039 0x594155481d899a)))) (q (q (q (w 0xf641898304907b 0xd8423d483f87ba 0x16e43298645097a 0x6f42f185e50b6e) (w 0x10822dbc46102de 0x133428345b98732 0x191634186448bcb 0x1072329c76d0289)) (q (w 0x10ac17746838856 0x210621484188edb 0xbba421c42b0831 0x1fc429148458772) (w 0x9c1ed47f18bf2 0x21261a7841a908f 0xbba425c3e707b5 0xfac177484d8776))) (q (q (w 0xc44177484f87ce 0x214622983db069a 0x158a429c3fb05dd 0x45c1454855900e) (w 0x158c403852090af 0x13dc23648598a6e 0xbba42ec4c910b7 0x8dc2ab485f8766)) (q (w 0x1db211bc56f0aee 0xf942b148618852 0x8ac14448638a6e 0x15cc0b184ac90cb) (w 0x2c408948678ade 0x20ac25d486981ba 0x21b6329825c90d7 0xb9c00087ff0c29))))) (q (q (q (q (w 0x13ec27c846a8c2b 0x21be11d85588fff 0xecc22b48718b16 0xdec177487387b2) (w 0x21de22f852e90eb 0x115a43cc21504b9 0x115a43dc45b06aa 0xaaa43ec4590ee2)) (q (w 0xc6422b487f842a 0xeec2c7488188b2 0xdd428582ef1107 0x2216255856e8a17) (w 0xf62181c3130605 0xccc20e48878732 0xefc29648898866 0x22361ca841b1117))) (q (q (w 0x15ca447c42d0b25 0x452448c56f02c6 0xd6c03c42098412 0x2dc004435b86aa) (w 0x21242104893816a 0x24c14e80e29093 0x225e10a8532912b 0x1a6a44cc5370ecd)) (q (w 0x1674204889b8c62 0xc9c1968614913b 0xcb61f683d8864f 0x106c20c80530679) (w 0x22860d3811c913f 0x228e2d182c305bd 0x229611885290aa9 0x1efe2d387bf05bd)))) (q (q (q (w 0x114c22b810f0705 0x13b2453c2ed05d6 0x133425b44ed86b2 0x1a7e34f859c9153) (w 0xfdc17748ab8cd6 0xfd442948ad87fa 0x21d61ba887490a7 0x18d23aec75d0c6d)) (q (w 0x12f420486570cd6 0x8ec15146578656 0x1a6c2ce466b8462 0x1d863b085648d37) (w 0x14c2457c2150a5d 0x1e0412448b183e6 0xdac45586228f03 0x22c629a88b08c47))) (q (q (w 0x1a6a459c18910fd 0x1a3e34786918d22 0x1a862ce86a10c59 0xb9a45ac68f0afd) (w 0x4dc08e461b8c36 0x1446288856e916f 0x18b2334c8ab0cd1 0x16fc351462d8c7a)) (q (w 0xf52455c59d0532 0x184c2fc48b9860a 0x29413687808bf3 0xf5401283d89177) (w 0x22fe15c8294917b 0x164a016c02d00f1 0x22f445c48c18f6a 0x230e1ef83d49173))))))) (q (q (q (q (q (q (w 0x114a462c3ed10cd 0x8c0a248c787da 0x232e12b82591193 0x95c12c81191191) (w 0xd641ab84529193 0x11d2467c2ef119b 0x24412c48d1891a 0x1524106852e91a7)) (q (w 0x185e30b82e691ab 0xa5c2ffc6910bfd 0x235e11d82a48d23 0x15ba46cc29b0435) (w 0xed42b748db893e 0x237e2a2858e91bb 0x116a470c3ed1171 0xccc42148e381fe))) (q (q (w 0x23960ad84ac9087 0xb9a473c5350b05 0x117c29646198c32 0x14cc118855891d3) (w 0x1ecc2ec48eb8a5a 0xfe42b942e785ce 0x18de31e86368bb3 0xa5231ec0e10841)) (q (w 0x10c42c745ff8bfe 0x1ece1f388b88863 0x152c476c4370b1d 0x167444d840c91df) (w 0x11641dc845a9137 0x23ce3da858e91e3 0x226a47ac08f0011 0x99c17148f781a2)))) (q (q (q (w 0x23ee029833a91f3 0x8ba3c8c1590f21 0xefc438422f8116 0x1d662d2875890e3) (w 0x229a0e9c5a503a5 0x112c28548a78872 0x1d262d187488a17 0x22d8c5b10001)) (q (w 0x172c08a40018b66 0x172e2e681148b67 0x4522e6c5cf0229 0x174c08a45cf8ba2) (w 0x1676351859c822b 0x18fa2e1c6130b85 0x1a242eb45d18d12 0x175e34485da8ba7))) (q (q (w 0x17322e5c68b0b95 0x19f430b45cd8cfa 0x173e33085ce8bb7 0x16c2309c63b0c39) (w 0x18ec30c45b18c76 0x172630385c88c2f 0x2292000c6070001 0x168c3c64607876a)) (q (w 0x18761c888408c33 0x185a285c37b0a15 0x15ba31dc3e307c2 0x18c4310463f8a1e) (w 0x198606988be8c43 0xb7a33ec2d50ac1 0x137c47946898566 0xe8c04b852e8d17))))) (q (q (q (q (w 0x1e360e582e08d47 0x21b2420c0510319 0xb4a452c0050122 0x66c0c648bf8336) (w 0x25447ec2ab054a 0x1d7c30448ff800e 0x240e33485069203 0xf22482c5bb0a0d)) (q (w 0xecc445490785ea 0x14bc1da85329117 0x242e0d384ea9213 0x23b6476890d8b26) (w 0x23a2487c2c10b5d 0x240417148e9870a 0x244e04883a29223 0x190248ac5d50319))) (q (q (w 0x43c22c40018002 0x246621e8377122f 0x1602482c90505c1 0x1d442b2491b8b5a) (w 0x14c248ec2e30ea3 0x5ac3b2491f870a 0x21de0f9887682d7 0x240a490c75d081d)) (q (w 0xab43df4903899a 0xd3420c49238a6a 0x10ac4638399124b 0x24a618083dc924f) (w 0xb7a495c7c90b05 0x240416f492d8c22 0x24c63d3836a925f 0x160c33085190819)))) (q (q (q (w 0x198616685928a33 0x1472499c0a107b5 0x185c32649358a6a 0x24de21287f48c9b) (w 0xf2425b882b0c55 0xe3419582f508c2 0x1d643f488a88c57 0x22e23f4c53708c2)) (q (w 0x23400449398722 0x24f61ec88bd1277 0x1d9626884cf0ec9 0x163a287c50f11b9) (w 0x24362a788dd921a 0x15ca49fc54f0b1d 0x25062c1825f0a6a 0x14624a1c2b50d2d))) (q (q (w 0x142228cc42501a6 0x22924a2c2e30b76 0x7cc15248a5812e 0x19cc319494781a2) (w 0x2276195889c8c67 0x197a4a4c32b0811 0xee4441494b8b5e 0x7b40f5811c9107)) (q (w 0x220e4418818929b 0xe9a4a7c4cd0afd 0x25461ed83d50122 0xb8a19fc33f0c2d) (w 0x153429749538396 0xd1c1a183648a9b 0x255e278889e92ab 0x4724acc3510679)))))) (q (q (q (q (q (w 0x90c102495b82aa 0xd9401f83308487 0x2dc494433186d2 0x257617883da86cb) (w 0xd0e1a58343096d 0xf521a5c5af0c9d 0x222c475495f85f6 0x253e29b894e92c3)) (q (w 0x258e07083390839 0x107e0708339083d 0x6324b2c22f0195 0x23224b3c2ab0596) (w 0xa92464c5590f1e 0xc041ed496981ba 0x25b6116821c92d7 0xbba4b7c2ab054e))) (q (q (w 0x7cc124497185fa 0x25d630482e292e7 0x6244bbc0d9054d 0x25ee056800892f3) (w 0x25f620e80950749 0x18624bfc87508b1 0x23fa4c0c1df04ea 0x77c16e48ff812e)) (q (w 0x14fc29e876504ea 0x25424c1c5850b06 0x25424c2c2eb0622 0x14824c3c2eb05f6) (w 0xbb440c4989870a 0x137c40c498b86ae 0x263e19e841c931b 0x227c1d28007012a)))) (q (q (q (w 0xdcc0f085089323 0x265610a82569327 0x3340678087013d 0x1d9c40f82de810f) (w 0x17342ee8176903f 0x173617e83da82ef 0x87a2eec4df0b1d 0x265e12e825b0456)) (q (w 0xfa61f883e905dd 0xbba4ccc0b712d5 0x8da1fcc40107f2 0xd543a34401877e) (w 0x129411b47478772 0x25f420c499b85d6 0x2676143811c92fb 0x96a4cfc2b505bd))) (q (q (w 0x106a241c3db0906 0xad417040d781ae 0x55c12981429343 0x50e1ed84890046) (w 0x268e2a8827d0ae1 0x269626d82cb0b29 0x269e2a882c70b25 0x13642ca829f0991)) (q (w 0x872444c3331112 0x26a615182a70126 0x8da42dc85b1111 0x5d2444c2eb0636) (w 0x44a0bac5b30bae 0x19cc28e49ab8166 0x84c12e49ad8d3a 0x26c613e8572935f))))) (q (q (q (q (w 0x4724d9c23b0aad 0xa042bb49b58502 0x231a4dcc4a3136f 0x155a4ddc34d069e) (w 0x241a4dec4ad0232 0x1a863508907871a 0xa8a4d8c5491361 0x14ca4dfc2150302)) (q (w 0x7ac28949c1873e 0x164a4e2c4e31387 0xd4420c49c7834e 0x10cc46f49c986b2) (w 0xe644e483e89397 0x273e1aa82ee939b 0x14c24e8c2150549 0x272a4e9c5490422))) (q (q (w 0x1da4e5c3e9139a 0x13842c849cd80c6 0xbbc26f88de93ab 0x1a8e351852c93af) (w 0x16ca4ecc2151195 0x14624edc4670ba2 0x153c43345198572 0x127c0a249dd85d6)) (q (w 0x243417749df894e 0x278618d856e921b 0x24fe3e3893f05dd 0x278e29d81f70a3d) (w 0x279617784d91031 0x106a2cbc6070b2d 0x77c2d747af8f5e 0x49423b49e783b6)))) (q (q (q (w 0x88410341258926 0x185c33c8540840f 0x185e1a788448927 0x19e61ce80b507b1) (w 0x1a8a4f4c5470a59 0x86415549eb88d6 0x217e1a7885e93db 0x14820b9c1730979)) (q (w 0xbb44c649ef8a6a 0x163c1ab890a931b 0xbb4275490b8b26 0x27ce1c683ca93e3) (w 0x1fea3dfc5370f7d 0x16f414b47fb8ebe 0xfb4215897c8b7b 0x1ed44f249f590a6))) (q (q (w 0x27de2c3856e93cb 0x27e62c787470add 0x116c22c83fb0f69 0x153c288893e93f7) (w 0x155a288c37506f6 0x27fe2b889fd8776 0x280629f853d0ec9 0x280e01180910011)) (q (w 0x28162d985d702f1 0xf6a503c185054d 0x9dc3824a0987de 0x28360c382aa9417) (w 0x1c1a507c0510011 0x16ec2f24a118586 0x9c415e82de8b77 0x7340e885b29427)))))))) (q (q (q (q (q (q (q (w 0x10f421c82ee942b 0xabc13782de942f 0x7340e8811484df 0xa9c11682aa9433) (w 0x10ec50886cc9437 0x3741534a11887a 0xeec1d8852c943b 0x28861d883a2943f)) (q (w 0x244a3b6c3b90ed9 0x86415249138762 0x75c246891c9447 0x67c0d18594923b) (w 0x8442a4852e944b 0x23a647488a8944f 0x28a615380930545 0x1faa515c1d90371))) (q (q (w 0x1f1c20d47eb81a6 0xbbc1dc841a945b 0x1006200856e945f 0x26f611b89bd10cd) (w 0x872518c5350ae9 0x191c23d4a338462 0x5bc3bd46478496 0x8b4169477b8bca)) (q (w 0xaaa51bc19f146b 0x1f041714a3984aa 0x10741d989ce8f83 0x8c410d49cf8842) (w 0x20fa51dc5330a5a 0xe642994a3d8736 0x14b41188532947f 0x64c4004a418732)))) (q (q (q (w 0x291613382489487 0x28ba523c18512dd 0x16ec4d04a2f9092 0x99c3e045bb83c2) (w 0x6e440782928f83 0x292617d82ee901f 0x4640ab821f04b1 0x2002525c997028a)) (q (w 0x1472095c12b0246 0x18042904a4d88c2 0x293e0ec86ac8c03 0x1412528c1ff0a41) (w 0x15cc24585351236 0x175c2d9491b8aee 0x294e33885208baf 0x91a52ac5e9036d))) (q (q (w 0x75c47c4a5783fe 0xc7c18a83da91f3 0x296e0d7829294b3 0x15cc44882330511) (w 0x297e2c589b294bb 0x1322522c5f31489 0x2986199841d06b2 0x2572531c1a709dd)) (q (w 0x7544d0495d87be 0x259e4b382a494cb 0xe923b1c3e50ec5 0xadc1494a678766) (w 0x13942ca4a6983ea 0x29b6230871e94d7 0x16602c805b1001 0x22ba02dc4610a3d))))) (q (q (q (q (w 0x23642644a6f8a8a 0x163c2c8834f045a 0xa6c26448d989b2 0x29c62c785910826) (w 0x1072412c58d1049 0x13044128593053a 0x15c43cb8a71097e 0xbbc1f4831f0d46)) (q (w 0x14bc296809711b2 0x164225fca1f0a8a 0x8ac08e84db0596 0x12fc2b988910f2e) (w 0x1514297852d012e 0x130603486a6897f 0x1ef2412c3ed0d45 0xdcc28448d987da))) (q (q (w 0x179e2f381bc94e3 0x1f0247cc5a911f1 0x16a40eb87c18252 0x1b9437486bb014a) (w 0x1a0a539c6ed0dc2 0x3fc5394a758666 0x13e436f876d08b2 0x14b41cc83fb07fe)) (q (w 0x62a539ca1f104a 0x144150821b0236 0x1dc41ab841d0992 0x14b404b844b10a6) (w 0x29cc27c8a1f0a5e 0x13c450f882509ee 0x209647d82a68317 0x110a47dc5a90e7d)))) (q (q (q (w 0x287e229845b01da 0x29ce3cb81a7054e 0x6ac1648443118d 0xbac17484bf14e6) (w 0x13dc43383990636 0x4743cb818109e2 0x25c44885730456 0x62c2b7852f0a5a)) (q (w 0x67c41284c894e7 0xcea412c1810346 0x29cc0d484c90092 0x219c1748399104a) (w 0x1e5c0c084f109ee 0x22442b9822b023a 0x62c297852d012e 0x209620984528093))) (q (q (w 0x29ce37988a30d95 0x69c153841508a5 0x12435188250992 0x13dc43382eb0636) (w 0x8ac08e818109e2 0x15cc448856f0f2e 0x14bc29680970316 0x62e53182a68093)) (q (w 0xad43cbc8370b39 0x177e2d885de904b 0x51e0e484fb028d 0xe9a310c62106cd) (w 0xd9a41bc4150766 0xefc2aa4a638c3e 0x97253bc5950b22 0x1e3a53cc13d015e)))))) (q (q (q (q (q (w 0xa8a3c7c52f1212 0xb2c4d44a7b8466 0x29fe1d983a294fb 0x163a41cc8390aa9) (w 0x13dc23749c7938e 0x8ac53d4a818912 0x5740ab81c894f7 0x154e41c85529507)) (q (w 0x12ba41cc7ff0a5d 0xa402c4a8594b2 0x16632084648053 0x24c431a44658b5e) (w 0x97231ac40905e2 0x8741524931827a 0x13cc2354a878ffa 0x21ec2214a8989e2))) (q (q (w 0x15142c84a8b88ae 0x2a3e23086fc951b 0x247a548c35909d5 0xbac221491f8a6a) (w 0x2a564408a9385d2 0x164a54bc4cd0dd5 0x2e2548c5911522 0x72254cc3d9117a)) (q (w 0x79c09a8a9b80e2 0xddc1be82ee826b 0x2a7e0ce811c953b 0x15c42b9831f11c9) (w 0xbac47285769543 0x2a8e55085570776 0x2a9619c80db0839 0x2872553c48d0a09)))) (q (q (q (w 0x1fc1214a1d859a 0x129428942438442 0x2aae3da85949553 0x5bc556c4f10dd5) (w 0x163c2a787d50bc2 0x13040ea87b510ea 0x41416586e3055a 0x2aac16786cb0d4e)) (q (w 0x1b7a557c4e106f6 0x2abe5578ab189ea 0x2aba559c05301c5 0x13cc2574aaf8702) (w 0xb1c2c844af8a26 0x21043fe4ab58aa2 0x210627a857114f6 0x210455bc4a50f69))) (q (q (w 0x2ad426b89a70aa2 0x161c0ae851289af 0x1f4c1fd88850aee 0x129c27f85790f6a) (w 0x2ae643a84529083 0x1ba44c8862b0dcd 0x1bac37783df09e6 0x2aee26f83e90dca)) (q (w 0x2534166811313f5 0xdd426f85130b2a 0x2104253885307fe 0x2afe2a78ab8957b) (w 0x210455e8ac19122 0x2b0226bc4d7023a 0x15442b74abd9082 0x154411988c09583))))) (q (q (q (q (w 0x15445608573094a 0x2af655e811d1183 0x12942b3868b10a5 0x8cc2b8468b957a) (w 0x214a561c5511583 0x2b0c2c88ac589be 0x210408e4ac38aa2 0x21063458abd1586)) (q (w 0x2aea561cac50b1d 0x236427885130996 0x7fc12b86e09577 0x178c301829303e6) (w 0x165426082ad0372 0x72c286894d02aa 0x13d436f816f1576 0x153c37184f10dd6))) (q (q (w 0x2b0c2a286ef0ad6 0x2af426b811d0a16 0x164a0aac8410d16 0x21040aa85511582) (w 0xcac37341558d16 0x14363f186e889af 0xbba2b5c32b081d 0x14182468b86fe)) (q (w 0x12c2420c3a712a2 0x12c62b68163063e 0xbba2b6c16f0971 0x1dac34f4abb8942) (w 0x34c490476b88c2 0xc6c27a84ac9243 0xbac1768382957b 0x100411b84531583)))) (q (q (q (w 0x2b1e1c285329587 0x10ac1ea831505dd 0x1876229861d082a 0x22e2564c0b50011) (w 0x87a565c3d5062a 0x2b3612d8257011e 0xbb421b84eb0b31 0x2b3e05986e48b33)) (q (w 0x2b4617488ad0f55 0x15da569c3810981 0x1e7256ac3d5062a 0x213c22d479d885e) (w 0x33e04c80ce95af 0x244a56cc3eb0ed9 0xefc52f491387a6 0x20de04a883694bf))) (q (q (w 0x2682218c54b0861 0xde44e249a18b46 0x17962d085e4938b 0x2072302c59f0c09) (w 0x11144f9481d8b42 0x24c605b8930888b 0x241a4c2c3191309 0x167c5094907888e)) (q (w 0x284e1f88ad493e7 0x16ea350c4470d41 0x167c44c45bb8b52 0x195e22386569133) (w 0x27d23f9c5a30fe5 0x168448d49f587ea 0x253e2d2894e9237 0x291a532c5a314c9))))))) (q (q (q (q (q (q (w 0x111c44e4a47800e 0x250e2d18942913b 0x18aa412c5a31049 0x10cc42d44498892) (w 0x216e2d4891c8c57 0x13aa3bdc5a10ef5 0x1564297491d833a 0x4f44cb4ad59212)) (q (w 0xc00280e295b7 0x2b7616187f281c7 0x118423b4adf8e2a 0x2b8e17a847895c3) (w 0x512572c22d04b1 0xf6a10fc21f000a 0x4fc5504ae7860a 0x2ba604a8532827f))) (q (q (w 0x114a575c88b0d45 0xbac17683b30706 0x126e1a5849a95db 0x2bbe394848d0e6d) (w 0xf62578c32b0979 0x2cc12c4af3876a 0x2b3e56786ba95eb 0x165257bc2150f1d)) (q (w 0x4e42354af989c2 0x2bee10a899515aa 0x275241ec0d11079 0x16522a9c4e10aa6) (w 0x10f442749d5885a 0x29d427784c895fb 0x93c1514aff8672 0x82c08e4b018392)))) (q (q (q (w 0x2c161da85569607 0x2c1e39f85370e75 0x392584c5370e09 0x2c2e51482a700a6) (w 0x2a62586c3bf1379 0x12342b04b0f8a52 0x2c4e1cc852c9623 0x107258ac3991179)) (q (w 0xb0c40e4b1781ba 0x2c6e19c863c9633 0x21722d6c5ad0bc9 0x8c12c4b1d864a) (w 0x96258fc215132a 0x8e01181371606 0x22590c0710011 0x2c8e00e808d0096))) (q (q (w 0x2c9630388370b25 0xf641ee83131089 0x21162458a708627 0x1552564c9311591) (w 0x27c65488a7713e2 0x147a20bc4171615 0x7412d450d8a1a 0xc642bb4b27803e)) (q (w 0xffc05d4b298636 0x82c2ab4b2b87da 0x2341554b2d842a 0x2cc605986ba965f) (w 0x962599c3250841 0x1a3c3024b35816a 0x247c2c14b378b3e 0x1d7c31b868d081a))))) (q (q (q (q (w 0x13dc375491f8eb6 0x2cee0ff82489673 0xa924dac27d1369 0x235c4574b3d858e) (w 0xe14300829891af 0xa6620e841901a2 0x472300c17b1451 0x15142b84b3f82ae)) (q (w 0x2d0e230871c9683 0x4a42b68831048d 0x1932418c1ff08c2 0x54424e83450756) (w 0x12f4291851f0616 0x20c40db847708f6 0x1da43dc846102de 0x17c433885f51056))) (q (q (w 0x193609481ff048e 0x1672418c0d30d95 0x4a43974a5594aa 0xc7c3a247058e0a) (w 0xc643a24b45862a 0x11fc5654b478622 0xbbc30b888b0e8a 0x106c42485b9168a)) (q (w 0x168434f46178732 0x6dc01e8a429693 0x14d443b4a438376 0x19142b0878b08ee) (w 0x153243bc74f0be6 0x75c1704b4b8422 0x2d3e0fe824c969b 0x2e2277c35d09dd)))) (q (q (q (w 0x1c001828504fa 0x29461c68a5096a3 0x2d4e2d485a70e79 0x14c2488c2691221) (w 0x131c0c64b55842a 0x46c42b4b578ffe 0x16f62de840e90af 0x1ee0d481a300f5)) (q (w 0x19ea487c2bd121d 0xf40bc4b5993ce 0x2d7645283a296b7 0x79e0f181e70239) (w 0x2d661148b590a81 0x2d6e0db8b5b0375 0x2b5450181890cd5 0x85444b8779132a))) (q (q (w 0x96a3bccaf7115e 0x2b32501c141015e 0x14fc2324b5f8a2a 0x3c09844658a6e) (w 0x4ba098c1b70372 0x98c2d7412f8026 0x354004426384d6 0x14142ae858084d7)) (q (w 0x16cc2e9813096c3 0x2d9641584b896c7 0x15ca5b3c49f0ae1 0x2d945a44b6987fe) (w 0x10e454e4b6b899a 0x22b45b6c45b08ae 0x24241d14b6f9232 0x2a7422d4b718a66)))))) (q (q (q (q (q (w 0x150e1d5854296e7 0x26222e9c5d30b65 0x2a7422e49898a6a 0x115a5bac3ff0a9e) (w 0x3f25bbc97f07ea 0xfdc54e40fd877a 0x164a1dec45708b2 0x7fc2ff4b798a8a)) (q (w 0x2df62d28b1096f7 0x12725bfc1d71285 0x2e0623b847b0616 0x1eaa3cbc16f0f2d) (w 0x214c22d4b8390a6 0x2e1e0ec85e4970b 0x116422d843d10a5 0x16cc2e884629713))) (q (q (w 0x147c2a185229717 0x174433d84630a87 0x12fa231c5b30b5e 0x59c0db45d188d2) (w 0x86e04b821a971b 0x245a5c7c54b0b25 0x10fc2ca49178702 0x2e4e3da84569723)) (q (w 0x81a1bcc3790d15 0x20614b82930102 0x81e55082311545 0x2214bc4610a45) (w 0xc7c2b940ab8156 0x1a2e4d18551095a 0x46c2a8822d1521 0x1536106854c9543)))) (q (q (q (w 0x13524a5c94b09a9 0x75c34b4aa3868a 0x2e5e2a88a90972b 0x2e662d7864f1701) (w 0x8b6116823304ad 0x169c246867d154d 0x2e6e42984568cfb 0x6e21dec1110779)) (q (w 0x20325cec1d500d2 0x75440d4b9f871a 0x25de0c289769037 0xaaa5d0c17b0239) (w 0x1e245fc2a5117e 0x11c07d478d8f1a 0xbd440b4ba3854e 0x24ae29a892a974b))) (q (q (w 0x2e9e294852b0091 0x15da5d4c4ab0aed 0xefc59649ff93fe 0x2eb652f85729757) (w 0x1fb63af86090fd9 0x1af64088a0b0d79 0x15ca408c0a50d75 0x1a8a2a8c551050a)) (q (w 0x224408e4a0b8a8a 0xb1c08e4baf8a8a 0x4a43e24bb18596 0x108c41385208f8b) (w 0x245648a82a2904f 0x17860ea80690bc1 0x1aaa5d9c2cb15f1 0x24ba5dac6b704d2))))) (q (q (q (q (w 0x13144ac4bb784d2 0xf0404f44c580aa 0xb0c39f40898112 0xa144ce49598dae) (w 0xa9c51480e4933b 0x1b845db86f09773 0x17fe0f985fe976f 0x96a57cc2cf15f1)) (q (w 0x6ec171811f04be 0x127e24f85769777 0x2ef6001800501c9 0x2efe08e8b031679) (w 0x2f0636d82c30e85 0x39e001800501cd 0x15ca032c06501e9 0x1bdc39b4bc38a9e))) (q (q (w 0x2f16253879e8def 0x2442249c30d0925 0x2e525e3c5a703ae 0x2cb42b94b958b52) (w 0x2f2e17a88d09793 0x1ba2055c0af0155 0x15ca5e6c2470252 0x2b8a142c2850a92)) (q (w 0x20ec2bb4ae38252 0xb24162811c9077 0x242648486ee979f 0x296e0ff8a5b14ad) (w 0x14ba5e8c12915c1 0x5bc399423b8476 0x259457a4bd38e1e 0x1dec37649658166)))) (q (q (q (w 0x1c3a5eac6e30de6 0x11a43bc4a4f949e 0x1de600e887888d3 0x96c1ee8027107d) (w 0x18603080fa97af 0x2f6638a816f0e71 0x22944cb80271495 0x13941da889e97b7)) (q (w 0x2f762c985950aaa 0x2bce4118af30aa9 0x19a60ec866914e1 0x2b320a2c0270289) (w 0x16a10fc8cb043e 0x1cee39d8733160e 0xfcc05984830f3d 0x22d626688b48907))) (q (q (w 0x2e1a566c81d0e41 0xd5c03d4b878fce 0x1e3a03dc4e909ce 0x13ba274c25d090e) (w 0x8f404441a98352 0x8f62d489928113 0x235a277c08f0e95 0x16a43bf474b8416)) (q (w 0x235e2d28aa68eff 0x2b92476c43711d9 0x46c2a949938466 0x2a9e1d88aec8aa7) (w 0x120a085c10b16dd 0x105c15344838506 0x2b9608c8afa882f 0x260a311c4470c45))))))))) (q (q (q (q (q (q (q (q (w 0x111c2b549838b52 0x23b62a588ec8ad7 0x206a18cc3191111 0x169c488481b8b4e) (w 0x240e2d089029113 0x1cee39e873b0e55 0xe941d982ed131d 0xbd437443a58fde)) (q (w 0x106410b8ab29223 0x100a4c7c5330836 0x253a478c45b11e2 0xcec42e45ad8b5a) (w 0x10e407e84569567 0x11643b8897c81fb 0x115c1fb897e95db 0x111417a871c87ef))) (q (q (w 0xd041734445879a 0x5bc2f284bb0262 0x34c38e4131899a 0x10b422c42e78da6) (w 0x235c340875895f7 0x2dbe10980088d03 0x1d42b080c10abd 0x19b433385c30e9e)) (q (w 0x306246837314e2 0x1ce2499c2f11265 0x2d1c22d4bdf88c2 0x96a5f0c3eb152a) (w 0x2f524adc0b312b6 0x1bac35986a706e6 0x213c4394bd58982 0xbba1bbc377153a)))) (q (q (q (w 0x25844c7487392be 0x1e1c375495f8732 0xe64216898e8f0f 0x1aec06086a692c3) (w 0x30637686f10dd2 0x1aec36581010d4d 0x263e41886e68203 0x1214029889307b9)) (q (w 0x10b44b0841b0832 0x85c59a43dd8732 0x1f3605a87cc890b 0x2b52449c1d7036d) (w 0x854459846b0e96 0x85432988788e97 0x2f8e19c84fc966b 0x62442e8a610315))) (q (q (w 0x62e23680e117c6 0x298612e8097132d 0x26ba5f1c7750dd1 0x2efa329c2130ca6) (w 0x2efa4d7c2a70596 0xa924d7c9af02fe 0x18443bf4bbf96de 0x2f9e1c9853097cb)) (q (w 0xc125f4c4350835 0x85c4e04beb8f26 0xbac1d88ae69383 0xe3414b4ae7874e) (w 0x2b9e573883e852f 0x9625f6c89d0dd5 0x182440f427b84f6 0x281c5df481f8ebe))))) (q (q (q (q (w 0x2f6441a8738940f 0x234a3a0c7310e82 0x22945254835812e 0x1d2e3a58008914b) (w 0x2ba2469c4f51495 0x15ac3754ae98126 0x2fbe2308af097b3 0x2662563c1f3158d)) (q (w 0x2aaa5f8c7bd07da 0x2ae417789bd119a 0x2fce00289969557 0x2aac5f9829d04b9) (w 0x10541c8802705fa 0xfb41ec8b1507b6 0x2fce5f887bd016e 0x18fc46247b78f6e))) (q (q (w 0x20dc1d388c7076a 0x9c17e80e710f2 0x2dc1f683d907b6 0x145f88bf30f6e) (w 0xbbc4dd868281cf 0xf641ed839105fa 0x39c3de80b707da 0x111e22386e681cf)) (q (w 0x2bdc58f40e781ce 0x1f0c07580e28d07 0x15643f789c90b2a 0xf9c1f5884f0eda) (w 0x2c545208b13112e 0x1ef407380030732 0xbf454e83828edb 0x227c1ed84530722)))) (q (q (q (w 0x130406047b7909e 0x166c36f80c18d66 0x223c59285351262 0x3fc071810f01d6) (w 0xd441f78459083a 0x20644e488cd06ae 0x39c21687b705da 0x11ac3b687bd016e)) (q (w 0xf6c1c889708f6f 0x1a023e1c84f117a 0x1bcc26681d7100a 0x1a0637686ef0dd6) (w 0x265c01383db07be 0x1bc405b80050dbe 0x1edc56d86e901ce 0x1db43de80b7000a))) (q (q (w 0xa7459247b788d6 0xd4420e84fd1262 0x1f0c17688191392 0x1ef405b80e7085a) (w 0x25c63db846b0eda 0x166c58388550e75 0x1bc434086de8e77 0x201402d46818dd2)) (q (w 0x215634c86ef0dd6 0x97c39d86f50cfe 0x4f4498825b03e6 0x1bc405b83df0d02) (w 0x1822340c6e901ce 0x32239dc77f10aa 0x273c06e8101045e 0x3fc22a834d153a)))))) (q (q (q (q (q (w 0x8be21582ed05d2 0x1bb4374873b0dbd 0x7240e5894488ab 0x114c20e836d0542) (w 0x1234117845510a2 0x96c0f9825f0dda 0x9c010801b04ba 0xbb4215868107b6)) (q (w 0x25c437886e90f86 0x2dc073859b0f6e 0x86235876d0f7a 0x1b8c29b816f0e69) (w 0x1d3c0db87410ac6 0x182430687550ca2 0xd4428981cb05c6 0x8be1ba859b064a))) (q (q (w 0x1ad435885b70d59 0x38c08784c10f76 0xf7c374822f083a 0x10ac4bf80ff1572) (w 0x2634378827705da 0xbb455c83ef0d76 0x47c01087c30856 0x1db44cb8137150a)) (q (w 0x39c05b800508d6 0x1efa117c6df0f7a 0x1bbc37986cb0586 0x144c1a8841d01ba) (w 0x82c145816302ba 0x26341ba825d04b6 0x1bc435d82770856 0x68406e80fa82c7)))) (q (q (q (w 0x2742898113033e 0x8c10584e3138a 0xbb405b800504b2 0xa2c0c68a7a8343) (w 0x4dc54281a110ae 0x39c001822f02c6 0xf7c1ba846b0eda 0x25fc07f8ab907de)) (q (w 0x2dc3e182ed0856 0x8427a80210f7a 0x13cc258825a8043 0xc041cc846f0912) (w 0x840a083651332 0x1f0a010c7bd016e 0x6ea0b1c3991086 0xf7c35982771042))) (q (q (w 0xf6c24684c10d76 0x1bc436f811f1412 0x2f6c48c86e90dda 0x29d442180e3132e) (w 0x39c002859b0f86 0x1ef405b802102c6 0x63626e885c81c7 0x2dc12c80230542)) (q (w 0x6360c0818c8343 0x132c46683df0f29 0x96c150825f10ba 0x6da117c59b04ba) (w 0xf7c0b285650eae 0x4741ed825f14f6 0x47c09b80270342 0x12340c681d7045e))))) (q (q (q (q (w 0x1ba437686f10dbe 0x38c3e18a750666 0x840b180e70b36 0x8427c87bd016e) (w 0x8427b802109e2 0x13644794021888e 0x2b7c367402785d2 0x39e0c282aa81c7)) (q (w 0x23aa0b1ca1305dd 0x2234427842d0aee 0xe6430b88490836 0x10a40b1895e831b) (w 0x36c20c89610856 0x944004818d00a6 0x27042998897107e 0x1fca0b1c3990042))) (q (q (w 0x3fc071c0e30fbe 0x6365098be104be 0x14d40c684f91191 0x16e406d8b1b0a62) (w 0x10a417786f30846 0x2419c8419085a 0x210c42780210cf2 0x1ef41cc816308d6)) (q (w 0x1b8c3ef8294831b 0x106421685b901a2 0x234432485bf0732 0x149c12885750de2) (w 0xbc422f818d03e6 0x2d142dc80db1636 0x10a417786ed0dd2 0x19e400483390832)))) (q (q (q (w 0x213c1ec87450042 0xe640b1846b1086 0x152c5f3418d8f7a 0x8be2a388c48343) (w 0x85e10b839d0a65 0x259a0c6c18d088d 0x84004428b8426 0xcce05a8a3c8603)) (q (w 0x111c3de80210602 0xbc41c288c28603 0x1d3c4688a4d0abe 0x1a3434986430d32) (w 0xd9624684610b36 0xf4c42789c91105 0x69c5ee4455885a 0xe4440c84eb0236))) (q (q (w 0x262c258c42d113e 0x1156216845508a6 0x47406d82cf00c1 0x268c4db8113013a) (w 0x36c0894061800e 0xc6c4868335083a 0x231c22b8a9d00c2 0x2cc22a88d913ba)) (q (w 0x6343de8301085a 0x1e4403c811288ab 0x844528a610382 0x12c06d842d08b2) (w 0xd5c20e83ef01c2 0xba419a835d119a 0xe4421684b11032 0xc040108455107e))))))) (q (q (q (q (q (q (w 0xf6a0e0c7bd031a 0x70446c88c717d6 0x1ef4010842d08aa 0xd961b2894e8383) (w 0x213c22ac3350831 0x1f8c45444dd87a6 0x133428186630ca2 0xe1452644e38b36)) (q (w 0xc9433184190d32 0x123429b84e30a06 0x1bbc37584cd0b36 0xc6449c89bc89c7) (w 0x114c1b684e30de2 0x149e37986ed0dd2 0x70418087bd09ba 0x201c3ac455f831a))) (q (q (w 0xfb43788537149a 0xe14293857587be 0x1ef4010855f107e 0x1bbc0e086f30dda) (w 0x157e37486eb031a 0x29321b2c53706c9 0x16de2cd857f0b82 0x47402f817d00ad)) (q (w 0x15cc0898b5100de 0x2cc27e85b70a6a 0x116c1c288370826 0xc645658a590956) (w 0x213c21784cd0802 0x10a4180842b05de 0x157c21183650de2 0x1bcc375818d0dde)))) (q (q (q (w 0x1ef437486ed0382 0x17e54e811280af 0x2cc0bec45308ae 0x13e426c88a5109e) (w 0xe4406d805110ba 0x10b44b18419083a 0x15c19c818d0042 0x5f20e0c7bd0602)) (q (w 0x13e445280b309ba 0x106420e839101b6 0x63419c802112c6 0x5f63de830100ae) (w 0x3fc071c27701c5 0x213c217842308b6 0x292c05986bb0856 0x5f427c80070316))) (q (q (w 0x1bbc37885370042 0x15c0e086f3031a 0x302209c7bd0602 0x14dc2098a9d0202) (w 0x1bcc377859b0de2 0x2cc36f842f0852 0x13e4003818b1496 0x6340e0830102fa)) (q (w 0x3063de802100ae 0x60c080c1f100f1 0x2f92026c047009a 0x141410f866d04be) (w 0x217457f84cb0236 0x3fc08981d7009a 0x12ac190861d08b6 0x30420083190916))))) (q (q (q (q (w 0x1b7c0c58a4b0166 0x10bc42782ef09f2 0x7040be842b0852 0x166c02b83390dda) (w 0x1ef40c6846d0042 0x322026c301000e 0x1342234057876e 0x69c411888e809b)) (q (w 0x30621688830236 0x5f6176835112f9 0x15da0c1c3190705 0x38420e418b84a6) (w 0x213c525818d866a 0xccc004845309ba 0x2a240b184f50042 0x7063de8447009a))) (q (q (w 0x234c05980e30d75 0x14dc07f80210666 0x2a240b186ef0de6 0x38e3de8447009a) (w 0x7cc156866f00b5 0x7c62cd82ab054e 0x7b40f7895b0225 0x82c08e84a90a26)) (q (w 0x1a3430282ad054a 0x13b41c28a4d0d32 0x7c402a817f0842 0x1bc429b80e301c2) (w 0x213c177845b1336 0x10ac214842f0de6 0x1bbc0e08423085a 0x13d454486eb02c6)))) (q (q (q (w 0x24374804d09e2 0x843de84470666 0x21d4427893881c7 0xdd41bd87bd088e) (w 0x13a2026c04d01c6 0x37c049848507ba 0x10640298009016a 0x13401083990836)) (q (w 0x2f5437640e38f7a 0x241cd882882c7 0x4e408e41c1831a 0xf4c1cc8a611326) (w 0x163c44789c909ca 0x114c42781c1009a 0x38a0f7c0210f7a 0x1bbc09883990f5e))) (q (q (w 0x7bc37985370a7a 0x159429a8497092a 0x19443a787e70ac6 0x1824306860f0eaa) (w 0x1aec0eb827705c6 0x11641ef83ef01fe 0x8411f859b08a6 0x1bb420287bd08e2)) (q (w 0x1bac27d86df0de2 0x1dfa071c04d09ee 0x253c34a861104ee 0x1d1405986ef0d76) (w 0x113417782fb07b6 0x1bb43de804d01fe 0x10a421584230dd6 0x227a098c42d0de6)))))) (q (q (q (q (q (w 0x4c436f41ef88aa 0x13427d84f708b6 0x38c3de842b109e 0x1d1420040e38de2) (w 0x10a417782fb0942 0xfb4463842d0856 0x111c3de804d01c6 0x4c6279804c81c7)) (q (w 0xce420c40e381c6 0xc6c24441f1913e 0x6ec1c1811f05f6 0x19b437185e9031a) (w 0x13040ec85070ef6 0x13341c88a9d0d4e 0x1b7c375846f03de 0x1f3427d800909ee))) (q (q (w 0xdb4026859b08a2 0x8422387bd01c6 0x94e37981310dda 0x213c54e81c102c5) (w 0x115c27b86df07ce 0x4c4071804d09f6 0x94c01084470f7a 0x2064241806082c7)) (q (w 0x1424283848b0996 0x1a9c0ec836d0b36 0x240f78391153a 0x38c27b84510f9a) (w 0x1b7c09886ed0042 0x1ef4223816309f6 0x26e44d74061809a 0x1b8c0c680e10962)))) (q (q (q (w 0x18433685e90f0a 0x2a7435384c103b2 0x1f3400481ef0722 0x1bb401080e308a2) (w 0x1b7c27b86eb0262 0x1ef4223816309f6 0xd5c4414061809a 0x115c129c3ed109e)) (q (w 0x1ef4071816300c2 0x2442787cc80c3 0x106c20c8053069a 0x1ef407180610732) (w 0x2ce2010c021088e 0x1bc436f81d90b5a 0x2d1c18c84fb0dde 0x1bcc54e82ef0d4e))) (q (q (w 0x108c216842b0852 0x1ef422386ed0042 0x4c4071836d009a 0x1222026c6e10043) (w 0x1b7a030c48b023e 0x1a1c30884fb11f2 0x166c37985370ac6 0x1aec13680ff07be)) (q (w 0x13437887bd07de 0x182447c40e38dda 0x1340b788150bfa 0x402098c6ed01fe) (w 0x122409d801f0032 0x44c0eb87950916 0x4c437181c101ba 0xf4406884fb0dbe))))) (q (q (q (q (w 0xd444e4835d083a 0x38c06088190996 0x1bac23784f30dda 0xf7c22c86ef0b36) (w 0x1aec136884f07ce 0x231c378845307de 0x30627b804d0f7a 0x12f427a88030dbd)) (q (w 0x10640e083250016 0x7fc10083850dc6 0x49402d8a4d03ee 0x19fc32186510d32) (w 0x263437985370ac6 0x9b442783df0b36 0x1bc422983ef0d76 0x118402687bd118e))) (q (q (w 0x38e37486ef0dd6 0x2344271835f0fd1 0xf7c37a867f0c86 0x1ef41f786bb04da) (w 0x1bbc3758461009a 0x132c1b084b68203 0x234408086f31032 0x1bd433f86430ca2)) (q (w 0x1bac23080e30dda 0x9b41f383df0dde 0x1bc422983ef0d76 0x1ba402687bd118e) (w 0x216c36f40e38182 0x38c27886ed09f2 0x1aec13680c10dd2 0x11641ef83ef01fe)))) (q (q (q (w 0x231c378804d08a6 0x216437940c18f7a 0x9b420c8883070a 0x1bc435d877106ae) (w 0xfb41f783e7109e 0x1bbc3de859b07be 0x249444f40e3809a 0x1bac1b685ba8203)) (q (w 0x2a7435388750dda 0x3fc3de81010722 0x206446684b08263 0x19c44f7888e8277) (w 0x1e1440785e3055a 0x1a9c0b784c103b2 0x20b20b1c04d03fe 0x2aac20e82ad01a2))) (q (q (w 0x2cea180c2e9069a 0x1e4c59480a104be 0x17e42df830105de 0x1ba423085230cea) (w 0x4ec0b186df09f6 0x38c22b81310de6 0x1bac02686ef03fe 0x21d43768a9d070a)) (q (w 0x3043de81010722 0x1b7c5c386848263 0x14dc13684fb0ac6 0x15d437886bb0dd2) (w 0x166c1ef83ed07de 0x1bb41c2804d0f7a 0x14843fc858082c7 0x17a434c87c90372)))))))) (q (q (q (q (q (q (q (w 0x179433686630cca 0x13ec36f84c103b2 0xdb42cd86f10a6e 0x1bb42668a9d0d4e) (w 0xa4365430190ea 0x13040ec807500e6 0x170c0fb82010dbe 0x19b43338a4509f6)) (q (w 0x140c06e80a10d76 0x1074005896b0162 0x2b0c1a681c10916 0x149c07f83010306) (w 0x15e4266816308ae 0xdb402686ef0b36 0x21d437683850dd6 0x4041c88a9d0d4e))) (q (q (w 0x4c437180c10f7a 0x1074434896a8017 0x115c3de834d0382 0xc6c0a18b288053) (w 0x13ec01482ef05f6 0x32a014ca9d0f7a 0x47405882870062 0xb3416580890226)) (q (w 0x70455588c5083a 0x2a7443a82e9069a 0x1ef4060825308ae 0x18443a94031934e) (w 0x97c29a8a4d0cea 0xbbc18d8b290ade 0x3fc01486e90062 0x1bcc12984570276)))) (q (q (q (w 0x1bbc09886e30016 0x1bb41c2846f0dd6 0xe4454e86a710ea 0x2e06087bd0202) (w 0x1b7c2f484c11455 0x158c0b281870d0e 0x1bb4353885d0dc6 0xd5c0ff853704da)) (q (w 0x1bc435d8875153a 0xf9c42780e30ee2 0x166c1ef83ed07de 0x30402686ef0f7a) (w 0x7c449d40298016 0x22f41ec80318836 0x1ef41ba88750722 0xf64421803080e7))) (q (q (w 0x2172018c7bd117a 0xd34466829902ca 0x226134804c80eb 0x4a42b0874f0f35) (w 0x1ba426081d9091a 0x22427c84f70dbe 0x1bbc2cd86f10a6e 0x1a9c03986ed009a)) (q (w 0xa40188391153a 0x32e06087bd0016 0x32c18c84f71379 0xa403980310722) (w 0x15e400580c10f7a 0x123429c8b8a8053 0x1484291815103ba 0x1f9c33885070a06))))) (q (q (q (q (w 0x28459d85f50be2 0x279404484cb0f26 0xdb42cd86f11032 0x2a7435387bd0966) (w 0x32e377804d03fe 0x1d6466877300e9 0x97c59d85350fed 0xc6c59480a10ade)) (q (w 0x32c03a82ef0f26 0x1bb402686ef03fe 0xc41c8838500e6 0x30401486f304a6) (w 0x1f0203ac7bd0016 0x1aec36f86e903b2 0x28405884f909ee 0x258c31580090f86))) (q (q (w 0x2a7435380750dc6 0x3fc376839b0722 0x94c22b80730062 0x30400580290de6) (w 0x2e02687bd0b36 0x106c1ec808d1531 0x2c22340298042 0x2405089288017)) (q (w 0x14c40f980930492 0x17e43a785630a6a 0xf7c2cd86590caa 0x1341f786bb04da) (w 0x22a427986ec80e7 0x1064029832500e6 0x1ce00583990836 0x2c54014897b07b1)))) (q (q (q (w 0x23ac22f846b00e6 0x1bc4379889f05da 0x106c20c80530dd6 0xa63de800b0732) (w 0xf7c07f80891245 0x114c22c858f0b2a 0x1bc444f81011392 0xa600583990052)) (q (w 0x1ef2039c8110dc9 0x40446340298052 0x18243bf40758732 0x1ef2060c24b0bde) (w 0xa6005802900ea 0xe64421884f0061 0x111c3de80290016 0x13342db86e88017))) (q (q (w 0x1bb41c285350942 0x266c50985730aee 0x2c21180890de2 0xa612f86f30dde) (w 0x1d3c12580610ac1 0x28434a86930bf2 0xbec37683db129e 0x2c211859b09e6)) (q (w 0x1bcc29b86eb009a 0x13d409486de8063 0xf5405082f10c8e 0x10ac427804d0626) (w 0x144a030c6e90016 0x19fc2b0848b12a6 0x19d434c84cb0c22 0x1841c28a4d0b6e)))))) (q (q (q (q (q (w 0x108c2cd83650dda 0x10ac427845b01fe 0x2c21686f30a6e 0xc437586e908c2) (w 0x213c21482ef085a 0x2cea030c00b0856 0x2a1c37181ff0fe2 0x14d42b980c314ba)) (q (w 0x105405084610b6e 0x133437483850736 0x1bb42508acb14b2 0x184378899b046e) (w 0x1bbc211802108b6 0xa423786f3009a 0x213c21482ef0dd6 0xa6005842d0856))) (q (q (w 0x4a40ff87f70499 0x13e415286df0dc6 0x296411886e90142 0x14d44d985570942) (w 0x15cc2bb8385082a 0x10b404486f11426 0xbbc427804d0dde 0xa400584290856)) (q (w 0x24cc3f0406184be 0x13e436f81290496 0x1a1c33f85f90c86 0x13c4376848d0ac2) (w 0x1342cd84f70dd2 0x184014842b109e 0x2c21686f30a6e 0x4a406040758dde)))) (q (q (q (w 0x1ba405084f90dbe 0x8dc37684a114b2 0x3fc03a86f11336 0x213c216804d08b6) (w 0x2c214842b05de 0x2a62014c0610052 0x23ac0478a130186 0x213c1898021147e)) (q (w 0x10ac177842d17c2 0x2c21783990852 0x1860148a890043 0x19fc12488b10ac1) (w 0x234432486430bf2 0x1342cd8089091a 0x2263ff86de80eb 0x284c12f86470252))) (q (q (w 0x18437680750de2 0xc4c050802108be 0xbec37482f1009a 0x10ac177884f0e8a) (w 0xa41cc800b0852 0x1bbc23780308043 0x204c36f402989ee 0x158434384f90bf2)) (q (w 0x1ba41b2848d0dd6 0x1bc429b82690052 0x166c3c983190142 0x134377844b0846) (w 0x21d4376842d0de6 0x2c214842b05de 0x2d1c17740298042 0x10a421580210052))))) (q (q (q (q (w 0x219a005c7bd0016 0x16d45494021961a 0x111a014c10d0186 0x4a43c5400b8016) (w 0x213c1cc88428063 0xf5a026c3e713ca 0x29243a2406185fa 0x2244432852e80eb)) (q (w 0x8f438040c18ae6 0xc441ea40cb8d56 0x4061a6833c81c7 0x27a098c5290091) (w 0x27e06480cd046a 0x1cfa066c00b0ebd 0x1c7a09dc5a50b3e 0x2c5db4143959a))) (q (q (w 0x70626086de82c7 0x7662cf85a10e79 0xe140eecbed0dcd 0xdcc53185e483e3) (w 0xa1e0058942846b 0x1d7214cc901133d 0x16f217ec56b0016 0xc06005832b1062)) (q (w 0x12ec2b582911039 0x1d7c41586370d1a 0x13342d08b490eb6 0xad40a142918016) (w 0x2c2ff891e8287 0xc8219ac0d30643 0x168c190c2b51062 0xc060b7830086bb)))) (q (q (q (w 0x2ac21b0c42306b9 0xd8437343018602 0x1ce43ef830086c3 0x13c41b087270846) (w 0x168c2f086a68603 0x1bcc375816f056a 0x116c36f80ff021e 0x13c421c887509ea)) (q (w 0x7c445c43018602 0x4a42f3436189e6 0x108c1b043658016 0xf4625389b686c3) (w 0x1bb4375832b0521 0x50a148c3010846 0x76421182910d1e 0xcd20a1c00b0602))) (q (q (w 0xc0437643358572 0x764211832087af 0xc1c3b243218602 0x14fc29e8981142e) (w 0x184421185850b06 0x2c34d87c90b3a 0x7641eb8321056a 0xcc2190c6f10602)) (q (w 0x45438e861305e6 0xdc4268853f09ee 0x260c2c2858305ca 0x18443e486251302) (w 0x108c2ce869b0eb6 0x76400582b50966 0x50c19087250e42 0x13dc14841438602))))))) (q (q (q (q (q (q (w 0x219c15a88e68523 0x2e22172c4231526 0x97c18d899f01fe 0x160c29a85730ade) (w 0x1a6c3e4859d0c22 0xb9450b82b50016 0x2c34d87c90846 0x50e0a183010522)) (q (w 0x50a148c28315e9 0x11fc29641438b46 0x2a5c37642e58ade 0xc8617283d48603) (w 0x1b9a198c3b3077e 0x1d0a0a1c6f30286 0x40c14c413b8276 0x1c9435f86d104ee))) (q (q (w 0x168c1f7842306ba 0x2bf4005814307da 0x252437541438286 0xd765ca86de8533) (w 0x20921ebc32b1151 0x50c37943dd8016 0x1b9c4188bd88287 0x2c34d863107cf)) (q (w 0x10160a1843f0846 0x104e1be811108b5 0x1012223c5a70e49 0x2c14c44058faa) (w 0xb7c13b8ace8533 0x1b2c37882b3176e 0x1844206838507b2 0xf0c34d859d0c62)))) (q (q (q (w 0x1f54211800b1062 0x1c821e1c143087e 0xacc27884f906ba 0x2c0a1843f0da2) (w 0x17321aec4050786 0x20c444d43c3816e 0x116c18883d5070a 0x3fc0a184230f6a)) (q (w 0x50c21f800b06ba 0x11462788b528897 0x1b4454e81050d5d 0x112c21b843f08b6) (w 0x10141ae80ff08a2 0x75c16e435d8286 0x14bc12880c0880b 0x296423589fb0052))) (q (q (w 0x16d43da84a10636 0xd74060c5450ade 0x16a4496444b8286 0x1b2c37686390566) (w 0x1b9c0058831081a 0x129418d89fb01fe 0x15142b784230f6a 0x10fc1c285b504be)) (q (w 0x15bc22584f71596 0xd760a1835d0a8a 0x1ba2225c16f0cad 0x1bc4376845191a2) (w 0x11b61f587b488ab 0xb8a0a1c14306ba 0x2c34b435d8d7a 0x168c2d3874288ff))))) (q (q (q (q (w 0x22bc10a88c88907 0x2a4c2418360890b 0x125e0f888ea86c3 0xd841dc84f308d6) (w 0x24ba1b0c4830846 0x1af449744a98016 0x12ee24184b18016 0x25645088bc71781)) (q (w 0x12ee25d84d18016 0x137635d81030d95 0x2c62271c2c30de5 0x1bcc37586ed0d1e) (w 0x14d447444e58016 0x1a6c45a889d105e 0x1b5436b84e98656 0x2c24184e50dba))) (q (q (w 0x1b8a1b0c3610846 0xecc3d944e58286 0x21e44238b3489db 0x134435e82de8a4f) (w 0x14ac15544d18906 0x1acc0dc81650992 0x34426881110982 0x18c430885e9081a)) (q (w 0x120c211869b0b3a 0xd641a7838501fe 0x23dc43f44d18016 0x108c2688485098e) (w 0x110c27c86df0906 0x113445c800b070a 0x13dc27684e509e2 0x13b45458a9306c2)))) (q (q (q (w 0x13461b08a9309ee 0x21fc4898bbd10d9 0x121446484c70a62 0x13441f784bb042a) (w 0x139427c86df09e2 0xd8427b84ed0886 0xfbc26843619526 0xd86373836109ba)) (q (w 0x4ea242c00b09d1 0x1214376413b83b2 0x7c447041d98dd6 0x2a4c1b0842309e6) (w 0x12162d1872683e3 0x15ba0f8c7a903e1 0x14d43588733108a 0x1f9c20485830656))) (q (q (w 0x182c307862f0f92 0x2c16182e10c12 0xc84495860a8977 0x12ec161838505c2) (w 0x1a9419582348977 0x12ec00586d50dae 0x1bcc2d186b30982 0x1b0c1338700846b)) (q (w 0x12ee1618b4d1146 0x160c1c285350641 0x182c31787c90532 0x1b2c16184bb0c12) (w 0x1df214cc6f30b46 0x12c028835b033e 0x22fc01b80e5023a 0x26c410a86791332)))))) (q (q (q (q (q (w 0x8d408882991372 0x108c27d86df0dc6 0x3fc0f88a930286 0xd841f683310886) (w 0x1b7c3d68b4c806f 0x121427d82c31632 0x1c9c368871f0e42 0x3fc0f88423006e)) (q (w 0x12b40c58146806f 0xb4c0cf81170392 0x12c02883db0546 0x22fc5de80e5060a) (w 0x152427e83ed0dc6 0xe741f688670a52 0x2a4c0a1803711c2 0x8ba01bc1f106c2))) (q (q (w 0x2a2a0c5c3ed0662 0x2a4c0f8818b006e 0x13c401bc36107da 0x1bb43fa8b4c8317) (w 0x39445f41f18586 0x168c0f842358312 0x108c11a86cf0e2a 0x13e436f80ff0286)) (q (w 0x152429485250992 0xd640c588670a6a 0xe7442f84431516 0xdc27b88e109da) (w 0xde549836107da 0xa9c15282111741 0xf6c1c286348287 0x21e20c5c00b07b2)))) (q (q (q (w 0x9aa0f8c141016e 0x8d63be89d100a2 0x120c235888b092d 0xa92135c42309e6) (w 0x4344e88a23161e 0x1eac50f856f01e6 0xfb450b8875094a 0xdc13584e5087a)) (q (w 0x9ae279846b1116 0x8544da813904ad 0xc862d188fa8533 0x9ac19081d90de5) (w 0x13e40ecc6e70846 0xcc627881d884d7 0x1bf4085848d0195 0x198c3048bc706ba))) (q (q (w 0x32e00581d70ebe 0x3fc22d836d17c5 0x4ec37681d70196 0x21da065c6f10016) (w 0x2bf4065413b84d2 0x9ac19884f70dbe 0x1d2a065c03703b2 0x285c33c83c30f62)) (q (w 0xdc065846915fa 0x2f32065c4e503b2 0x2c34e83318be6 0xd7626081b886b7) (w 0xd861d983bf16a9 0xa9426381311531 0x3b408682a71446 0x1032076c3ed01e6))))) (q (q (q (q (w 0x17a431881b9107a 0x14a4005859d0d36 0x13042b783d5070a 0x2a7418d83110d66) (w 0x10e421180ed1712 0xc8436f83ed142e 0x32c272826b09e2 0x22076c03703b2)) (q (w 0x139411a80f11166 0x285c07686790786 0x32c0ec803707da 0x1cac0948700806f) (w 0xde01b86e68197 0xd6a076c00b0d39 0x108c23581dd158e 0x1bc413484f50dbe))) (q (q (w 0x3c637087d509e6 0x21cc1c28b5303b9 0x10dc21d842308da 0x25ca079c03701e2) (w 0xc4c29985f90142 0x108c44e83850b3a 0x11ac13486eb0016 0x2222098cb530de2)) (q (w 0x4c437341d98016 0xdc07980f10876 0x123409d40f18dc2 0x1dfc30686e90252) (w 0x2d4c37686f104d2 0x13dc27884f90dbe 0x1a9a078c6e101e2 0x2a74079c6cb020a)))) (w 0x10dc236813188b6 0x10fc07880ff006e 0x2c44d40f1806e 0x8d626b86ea8277)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,195164521971718),(5,95),(16,623997044361407791259945992392),(17,6899911046515666509959),(19,139104597401805),(20,5050921696969553917388897048010903),(22,62870636635062723996123271),(24,11437526317883374059567),(27,1135040711592984791),(36,9187577560622870315190),(38,76473708734152178757460168),(43,65289853522512868277403784),(44,224308023312483),(45,13651113095330943262770),(47,954878030773452952),(48,7969961829224621981831),(50,66498483964537087903039633),(57,117657945169943),(58,73450766923757856256327884),(61,76171182140358783877128334),(64,6368958884011645846577117779017768),(67,534854176828936409132123234440),(68,1859630),(79,534854175943384603354314457224),(85,100615582834826),(96,626472924476845013411395469527),(101,8855473083357954695207),(102,3383424),(103,65288783476248604570755208),(107,990912328638898323),(113,972895731106586825),(115,842270998598467723),(118,3440768),(120,9150679556780054995126),(121,10470162465),(126,959370085461631116),(128,128656887865482),(133,10537345169),(138,222104838832168),(146,13208413748962376736809),(149,31131758528153741401669642),(151,10847144907794660253719),(152,972894078483267617),(154,788223404620783751),(157,576511335945879578),(159,75264635363083714307678375),(161,8965964399368870363290),(162,1035937327380496551),(163,55012618834602977764950150),(170,139104932995244),(177,1116992771736436768),(181,264944558653512676857186967592),(185,13355924648406880313355),(186,17531343052985563827470346),(187,32038452888361113923944458),(190,8929291605748087439565),(193,76171514204273410609610896),(197,65289927034732198289293326),(198,990912328303599755),(208,1139544310817661106),(212,138554573168781),(224,11678121999),(233,13577348635934796931113),(236,66524144861216),(238,1053962168162811986),(243,98967926202513),(247,1053963273782313099),(248,8966158069546815512711),(259,623997044361407791257462661287),(260,34456525915544702910005266),(267,1094498968694874259),(269,950361788171845811),(271,599232499111769452597506064552),(278,103916131229862),(279,75264598469620857803808968),(282,15705260107),(283,9298280542513307254996),(285,1094498966950027442),(286,202317723664401),(289,1378133375638200343),(297,9335142493367700218065),(305,1842038771873669164),(311,11806492700365566509081),(316,36269877760486248263516184),(317,824258249557745814),(322,1121529912375025817),(323,68723436552224),(325,626468388938756412872705859722),(328,1121514516997619865),(331,111829881547431942942285874),(332,75264598429064819509657769),(370,75264635376620353927921863),(371,8486484144393913065499),(382,576519582350270490),(384,131957099831405),(385,119311374540934),(396,1135044011537080521),(403,3357685765020355543046),(406,136903627784342),(408,15533194368767754649647),(409,8486488680434569994374),(410,73446966471072129072193565),(415,222664862629960),(417,1630361895557636173),(421,198465338834984),(430,1360166255524700202),(432,1094496219781619895),(434,4722830383870988599310),(443,968388829588406417),(444,132505379938449),(466,73148646149317537614151818),(478,14765203601),(481,972895730502393991),(488,1121528812863414441),(491,13356005721448725102683),(494,68723436568618),(499,12766200861177051578427),(500,136903762043084),(507,132505916407961),(508,136903761952921),(512,9298280542513307295960),(514,11806492730052850417711),(521,118760745934993),(523,8154375214670621786268),(527,8670960626972128403595),(536,1139544312226996437),(546,846820508149126330986011484182),(547,136354072633434),(548,34760602292582301121052759),(549,32342381650910976496066607),(552,13208904651218371756102),(554,13208985781440458014790),(561,61479310120983581885907971940762877992),(562,37783396502000237560561704),(566,139103053750487),(575,70372771102752),(577,16913465473),(585,297140974715045566830726447156),(589,36271648864101102147436584),(591,1121528813870317752),(596,70372771168288),(599,74962293209714411527602344),(600,9150404799263593168928),(607,9335174031210683580598),(608,9664061455),(610,15906463915),(617,37480722275684918531293224),(619,14630608971),(622,10470228001),(625,16911933469),(626,1094496220117393594),(630,1035949424760234184),(631,103366643605651),(645,139104395927761),(646,111834567592453638510764082),(647,9187564034979104710865),(648,76473745654661923873661137),(652,63145348290971402350547985950191345693),(659,601708380297284471357550477462),(673,921139219441970303187357696050),(678,1139544311555612853),(680,1139547609419391129),(681,9335169527061702738093),(693,1558304301117038618),(694,13355929156955920621615),(715,76473708738656327737770163),(716,76473561182725833286451372),(718,28992077918),(725,213856219643910),(727,224853617901608),(728,222652312666118),(729,213308745809960),(730,1139547611231617208),(733,37783101309046964621672465),(735,3547451),(740,3350817),(741,216057524879400),(743,220455571390504),(744,9335174031210683621558),(745,162181455118376),(746,103366643826827),(747,164380478373928),(748,1121530461929537689),(749,218258695880776),(750,1139544862318362829),(751,164378196393990),(756,3547439),(757,3186995),(758,842269349062525062),(761,3449143),(764,3547447),(765,128650578813027),(768,846779546028318867),(769,3416379),(771,136355885244595),(776,3547457),(778,3099395317538511470598),(780,1441220604195176496),(781,224306009833544),(783,3023183),(784,1562800753113382926),(785,576510785049116686),(786,3514703),(788,3449175),(790,3514711),(791,3383643),(792,3416411),(793,3039579),(795,3514715),(797,1824024375511933004),(798,986403780672577675),(799,1121530463808848081),(801,3383655),(802,3449191),(806,2434173912501107104681488659439663),(809,69520134534379144305860742),(816,1139544860908806301),(820,4722875446808451342353),(821,134702725243050),(824,3416435),(825,3449203),(830,931042135182645058132356423741),(833,76171477315281164759916679),(836,11806492700365767835677),(837,626472924366146514227314466984),(840,4722789854223926640666),(845,27918336094),(847,28455207006),(848,4722884453457749278807),(849,9003105606939157643476),(852,95667176218673),(857,131951059410991),(862,136351656902713),(891,9150639005139001606187),(898,9150620988537844391975),(909,136353804197974),(931,14832836817),(932,563001633689305117),(934,1950129011154092064),(935,3449209),(936,11843386222601269084216),(940,13872496542763753201752),(941,28723642462),(944,4722911475605470642232),(945,13872528070710125060121),(946,37783101318056363772248104),(947,4722911482202540408888),(948,3481959),(949,38689869460746878073749542),(951,1094495670428688586),(954,38690090848697360352673840),(955,11142297321521979711530),(956,8965959893569615552647),(958,1094478076094898346),(959,1441214006924009504),(960,4722789852024635015190),(961,1080949679992578107),(962,11142315338119512449038),(963,11142887365099632590862),(964,1094477525801844870),(965,1396182408629731366),(966,6490886100053677720783442755944480),(967,9298276039463032791218),(969,118211527385238),(971,38689574254271261716135983),(972,139104596893867),(974,120407261946010),(975,1121523864993988761),(976,136904768422041),(977,1139547611231568050),(978,1139513522008596634),(979,3481935),(980,2064513),(981,132505648308384),(984,102814874558598),(986,16980353224),(988,3481903),(994,38689426680315922522431502),(995,139103053766856),(996,3416445),(997,1121496924475826326),(999,1139547611231699122),(1000,139104395960529),(1001,121510061637744),(1002,2031745),(1003,1139547611097399480),(1004,1896072624640409638),(1005,1139547611231748312),(1006,8929260079443331440723),(1007,138548934582331),(1008,13208413754460270542886),(1009,133056611278947),(1010,842274297670213779),(1011,3481969),(1013,94905289007702009469853725),(1014,4722789852024097996817),(1015,1053962723422060682),(1021,38690090848697360352739384),(1022,102816753819802),(1023,1859759),(1024,1918659564040838266886),(1025,32340684347767820887670790),(1026,138555109056627),(1028,11142315338119445266446),(1029,1117021357562339383),(1030,13651153631026661179442),(1035,13208332681418425950255),(1036,9335169527061367455956),(1037,11806461172968749006865),(1038,14020088508102268911676),(1039,626464155521392693811075285024),(1041,1117027414004408500),(1043,111834973213594453799485490),(1044,990912328639144083),(1045,3481963),(1046,11585073225236054728730),(1047,3416427),(1048,85768014356507),(1049,139104060145781),(1050,116010826260627),(1052,134156727500975),(1053,108208048306936699987705926),(1055,1035946125889290374),(1056,599232500292505206097327055048),(1057,129207314825421),(1060,120410617782426),(1061,118211795796118),(1062,134704738697416),(1063,14564384972),(1065,16711885004),(1067,136351858401432),(1069,36574175471422334782791712),(1070,1090000867967975594),(1072,14832853192),(1073,930969599781064652067789275161),(1075,9187577558973267247304),(1077,1914089222441615402),(1079,1135043461982617789),(1080,136355885326525),(1081,8523368657785053659340),(1082,16174973137),(1084,1094477526070509718),(1085,14497194144),(1086,120960507797664),(1087,1094477526070542490),(1088,14765596832),(1089,9335169527061367455961),(1090,1121530462131003561),(1091,1094495120471548054),(1093,133605831188693),(1095,139104597270716),(1096,136905573990569),(1097,1360149213027319846),(1098,851278746333962378),(1099,1094498968359362743),(1100,4612231017210527285304),(1102,576519582350270546),(1103,1053963273782313164),(1104,130304812941480),(1105,1441220603993653277),(1107,131955892592797),(1108,13356005721448725102666),(1109,4722789853673566847002),(1110,14564294809),(1111,1099011914909311159),(1115,824257699399393415),(1116,1035946675981140168),(1117,38690090763120168722120729),(1118,118761685926023),(1119,9298001285247925452954),(1120,1139547611097399477),(1122,9187577558973267239112),(1123,136903963369680),(1125,8486331036855090659496),(1126,15906570445),(1127,130306625142984),(1128,13208413754460270772294),(1130,1121529913046130869),(1131,13577348635934797389872),(1133,1121530463808970968),(1134,9335151511563212128460),(1135,1139547611231781084),(1137,14497218593),(1138,1080992019110232231),(1141,9298276039463033012434),(1142,9335147007963584700620),(1143,139104530301141),(1144,9150548945242827260056),(1145,139104597409992),(1146,98416425255046),(1148,11806425144171730042905),(1150,8633918497494601515146),(1151,1053958323832209555),(1153,4612194984015461744688),(1154,38689795678261536197312544),(1155,12618090917005437370455),(1156,124259109585010),(1157,9335151511563212128465),(1158,76473745650166570851860680),(1159,224858516987944),(1160,15435751495),(1161,119861331779735),(1162,8633923006042299809964),(1163,132505916383377),(1164,13758603409),(1165,616559428347343398083389521968),(1166,1080994218401956011),(1168,38689094629935189449990173),(1171,1121529912576630989),(1176,968374537145409671),(1178,1666466560019808338),(1179,97021019953570592118505501),(1181,85222285721734),(1182,972895731106144394),(1183,9335174027361318961352),(1184,940909693458729988909940834361),(1186,38689795660247137419395104),(1187,103366642786331),(1189,37480832969660159670714408),(1190,132503232192657),(1191,114852565094406983399596124),(1192,8929206035155875692742),(1194,1504253958830006342),(1195,1085488471173906636),(1198,118207567044679),(1201,1058466873409495179),(1202,534855084556336815274632355976),(1204,986391685037965469),(1206,1089975025887764626),(1207,8929066404872709161106),(1210,1855553418979311648),(1211,846779546028187787),(1212,1058449279075721355),(1214,8929215044004330766538),(1215,132505916833952),(1216,11806479223655571611689),(1217,940931148534689195368192213052),(1218,1089990971021205705),(1219,8929264583050610270409),(1220,1666466566462398514),(1222,9335169527061703000269),(1223,119857236893723),(1224,73148646153823890047664332),(1226,1094477526137757862),(1227,8929061901822569136274),(1229,9298280542513911234761),(1230,136901614207129),(1231,11806492736649853075488),(1232,1441220604195110944),(1234,1139539913106481325),(1236,8929070911221921120426),(1237,7932924198948072251536),(1238,4722888963654916227154),(1239,9334894775043940892811),(1240,1121529912375042229),(1242,136901614297260),(1243,1121523865061089449),(1244,1121523315305275561),(1246,623997044361407791259610415304),(1247,8966176069101918019757),(1249,8892393620597372199057),(1251,139104597278893),(1252,130306826453197),(1253,9335174031209609765079),(1254,53199119357155448965939336),(1256,1094478076094898330),(1257,1121529911972421813),(1258,139104060399804),(1259,76473745663681218024734920),(1260,73450729886136926427529384),(1261,4206335084795594637352),(1262,9335174029561080512725),(1263,9187564044322335940742),(1264,1121530462131069129),(1265,13651153627726985224245),(1266,9335169527061300281544),(1267,224857711607857),(1268,1121529913046376658),(1269,73753441168080973772538068),(1270,1094477525197996179),(1272,626472622208523650349258932396),(1273,1441220608355901472),(1274,1121529362820833482),(1275,9335174027911947329752),(1276,9335174031760506552529),(1277,139104932724896),(1278,1135041812513890484),(1279,9298280542513306992820),(1280,37783396502006285545832488),(1281,1040432681274515591),(1282,32038674276311596202786826),(1283,6936818045462168944774),(1284,118210788794518),(1285,76473745663672971553325268),(1286,1058448728716075162),(1287,94018647244934),(1289,1121514518809747640),(1290,213308745850927),(1291,14832697501),(1292,222104838873135),(1293,102816485294234),(1294,1139531114798727325),(1296,981904030141407378),(1297,1094478076094660755),(1298,139102986313901),(1299,1121529913046163637),(1300,103366643761299),(1302,1139531116342476954),(1303,986407629500252314),(1304,1121523865061097589),(1305,1103514961828012178),(1306,1135011021960085660),(1307,1135011021960126620),(1308,6899906535768877908119),(1309,8966135548799832473746),(1311,1094498968963571890),(1313,6125438744705404038538038238920710),(1315,8929066404873044705419),(1319,8855274904080005603375),(1320,111829918476942290041921591),(1321,1878064824006098994),(1322,4722789847626051567654),(1323,11437499272096421175334),(1324,128107534688406),(1325,6369444173129812637842476311650351),(1326,9187577545776375971992),(1327,134706416558269),(1328,8929174493463661822102),(1330,11806479189566281744401),(1331,1089992620221554834),(1332,11585118260682304167978),(1333,1139531665762648237),(1334,8634058074443668545626),(1335,9335174031210079281335),(1336,13577380161131920097297),(1337,1441290429693100064),(1339,9335169527061367193780),(1340,824256600088977543),(1342,76473487157030168680571050),(1343,995415378779332754),(1344,1089998668676251814),(1345,833262149740863630),(1348,1974499),(1349,9298140916629864972444),(1350,1139547611231781052),(1351,8486321992267675230262),(1352,9335151511563211866284),(1353,1135028616763613340),(1354,1135026966354985116),(1357,6494042137350181625991),(1358,14228791441),(1359,130304208887976),(1360,9335174029561348661427),(1361,13429788193594314154028),(1362,1058466873409249419),(1363,131955691249808),(1364,9187564045973885362352),(1366,1974378),(1367,139104395862189),(1368,1974318),(1369,73148720008353628869181578),(1370,1139547610761617589),(1371,1139547611097538781),(1372,132505916866772),(1373,1121524415823773900),(1374,1049465171041706152),(1375,9335174032310597812440),(1376,131955691233424),(1378,1139547611097571545),(1380,7932924208295196156042),(1381,1049465171511795922),(1384,132504641339545),(1385,132505177284623),(1386,9298276039463032750258),(1387,118211460300960),(1388,121510733488343),(1389,73146875099735434166681735),(1390,4612208486565456117789),(1392,13208386729564038815782),(1393,13208337187767973240879),(1394,623996742166819330510323900585),(1395,73148498570861897797746822),(1396,133605830647955),(1397,9003105606939359002838),(1398,73148129640485127041220768),(1399,9150639029324163661929),(1400,1630361895557619754),(1401,9150688575523980214422),(1402,968375087236792473),(1404,1139543211641249949),(1405,139102919458976),(1408,465521978879489530049099808910),(1409,842273747646120104),(1410,1135041812513841332),(1412,9150404784419448447030),(1413,8043694750228364476572),(1416,113643749955257346237980728),(1419,990912328102273181),(1420,14020088508102268911645),(1421,1058466323049701515),(1422,1090000867967713355),(1423,1094477526137757831),(1424,788210208870621322),(1425,10403111055),(1427,101167351849095),(1428,136903225057464),(1429,1121515614361501830),(1430,9298262511619103187123),(1431,842270998262898835),(1432,118209782145048),(1433,120410617364555),(1434,73450729886136376067539078),(1435,4612231017210527318076),(1436,1892458),(1437,11437499272096421175318),(1438,1139513522210095258),(1439,101716906573991),(1440,1139547611231748280),(1441,8486484121854260568154),(1442,1094502817254269129),(1443,1094495120404390089),(1444,233104854622302),(1445,1139544311555645621),(1446,11806492730052850343968),(1447,11437247068317056942099),(1449,16644964481),(1450,1099011913835569335),(1451,124806113878154),(1452,36272091640024608841080881),(1453,747805852612901954708832616486),(1454,69521278372144197561409710),(1455,6863017558368784269427),(1456,63145794043468081231188187460934246448),(1457,6125540256393235927987932551790632),(1458,1914089222441812010),(1459,1121530463808970936),(1460,136905573728409),(1461,4612194984015730294826),(1462,118757994504337),(1463,842273747645841542),(1464,8966135553199758000274),(1465,118761484189841),(1466,76473745672676868380369041),(1467,136905372696736),(1468,1139547611231649980),(1469,38689869402176441069002778),(1470,13872496542763753201720),(1471,4612194976866287083552),(1472,891425031574052344718489354278),(1473,1121528812058255520),(1474,136903157973152),(1476,136903157612701),(1478,11142099159290017587238),(1479,1139544311153205436),(1480,139104060145821),(1481,139102718066848),(1482,508958438966288416),(1483,76473745650166568704188588),(1484,7261399777570449922909246547361830),(1485,136903963279520),(1486,166029410254865),(1487,111830250545370408986271794),(1489,66497856896835771717288075),(1490,13208332681419566800943),(1491,9187573052623585460403),(1492,1121515067961442473),(1493,9298262516566905512115),(1494,9187568541327712297144),(1495,9335174031209408135340),(1496,139100906021032),(1497,1139543211641364653),(1498,1116992772810154000),(1500,8043627195683057139850),(1501,6491118844266153752427700827717646),(1502,119857237680263),(1503,6936818045460759527558),(1505,1139547609419653304),(1506,9187564034427402395801),(1507,4464621024276342235168),(1508,623997043402050974995499638963),(1509,13208413754460270772311),(1511,103916399558813),(1512,108203104088588605979025455),(1513,8855491099955487432747),(1515,8486470663287348846742),(1516,1558374120105402394),(1519,9298212923639857995875),(1524,1139531116342124698),(1527,13355960682153648021546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563741,get4 s2563741 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563741 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc07883ed0181 0x130c5de82a88183 0xa452e8a8d0172 0x29641ce8ba713f6) (w 0x1ed42b78acb0636 0x13dc2a284e507da 0xdc07880c1097e 0x283a014c037087e)) (q (w 0x11b44e8877d0786 0x85c45788710f6a 0xcac31084088173 0x130437586e70016) (w 0x584191836d153a 0x215c54882c7023a 0x14944ca86df0166 0x121c23e83db070a))) (q (q (w 0x1ed423682fb10e6 0x2e423587ff1512 0xd8401b84230876 0x1df2060c4e50052) (w 0x1422028c9d100a2 0x1154246840b06be 0x1f9c37886e90dce 0x1824307862f0c86)) (q (w 0x2c37681d7169a 0x2d5436f84dd070a 0xab42c580d10166 0x11b43be887f0a4e) (w 0x13dc27c845f098e 0x13c45a984230172 0xa427280c1006e 0x30616589be8173)))) (q (q (q (w 0x2e601b843f0171 0xb1c16582990239 0xe740f8800900a2 0x962078c54516aa) (w 0x3044da85b51226 0x8545aa80f108d6 0x2e4272854514de 0x2102014c0370052)) (q (w 0xde01488b909da 0xf2205ccac904b9 0x2c20740f18016 0x9ae005840c842f) (w 0xf3214cc00b0811 0x2c1e742fb8016 0xc8600583ca8627 0xd9a191c00b0821))) (q (q (w 0x2c1b4435b8016 0xd9e005836a86bf 0x22621b4c00b0e91 0x2c3c0436b8016) (w 0xf2600588ba873b 0x16721e5c00b0ecd 0x2c34d43cd8016 0x1026005875a879f)) (q (w 0x22aa205c00b0d3d 0x2c28c440d8016 0x10460058954881f 0x1daa221c00b1241) (w 0x2c4d644558016 0x11b60058b3688d3 0x2daa242c00b1691 0x2c3cb44978016))))) (q (q (q (q (w 0x131e00589028977 0x2952264c00b16fd 0x2c3e244d18016 0x13a6005869089cb) (w 0x2e5228cc00b178d 0x2c5bd45258016 0x14ae00587fa8a4f 0x111229cc00b0cd1)) (q (w 0x2c3b044458016 0x155e00587ec8a93 0x207a2afc00b0ee9 0x218401b400b8016) (w 0x2ae45628512806f 0x275c3d4457590ea 0x18b417d459b87f6 0x1ce03986e08b3b))) (q (q (w 0x7022cdc59b1571 0x8cc5d741c183d6 0x237c5bc84e10467 0xfd42a385730f52) (w 0x1a8a2cdc6ef0b36 0x151421b842d1512 0xfb455b856e8b5b 0x1ea42d6c5450b5a)) (q (w 0x114a2cdc6ef0b36 0x47c5c045b7975a 0x16f621689848b73 0x12222e0c4fb0dbd) (w 0xc0e25189b90606 0x6140708a390391 0x170e52c84ac8913 0x173600180070175)))) (q (q (q (w 0x20e1d480830c29 0x236a2f0c14d036d 0x54c24d45e38a9e 0x17862f08b628937) (w 0x179630885e91775 0x45413082af05b9 0x49c0b3816d0b62 0x17a40dd81b90242)) (q (w 0xd5c42e41b98c22 0x184434689828bcf 0x168c15a83cd019a 0xb7406686088bdf) (w 0x17d63e483ce8be3 0x10322fec0cd0cc5 0x169c005440d82de 0x444456845c8017))) (q (q (w 0x17fe20b885c88bb 0x1fba302c213165d 0xc0a309c0df0122 0x45c0a343038272) (w 0x4ea0a3ca35146e 0x16a4376413b871a 0x18760aa86f08c2f 0xcea310c4610e6d)) (q (w 0x6ec36f433b869e 0x2ae42878452869f 0x143e27988b9006e 0x1cda315c54f0add) (w 0x214c397462f8b4e 0xfd43ea45a78b4e 0x190e21689908c6b 0x18c444184230531)))))) (q (q (q (q (q (w 0x11241c686270996 0x190c223832b120e 0x1ea442785a70e36 0x2632223c62f07be) (w 0x13cc22344498876 0x18d43d4844909e2 0x112642984478dde 0x159c2ba819f02a9)) (q (w 0x165431a84470bba 0x1ea422484df0876 0x14542cd87d4888f 0x115a223c617088e) (w 0x2942224c43f021e 0x2b2c2b745758c66 0x2e4a313c8db0b4f 0x21041d0462f8f56))) (q (q (w 0x702319c54f0743 0x1384252851309ea 0x1ea4227861d0f6a 0x7063ea855b0c2e) (w 0x45c2f18abd0c55 0xdd42ad861d05de 0x114c56986df06f6 0x1f5422387a90382)) (q (w 0x1f4c22b41c18c2e 0x1ea42bc81c108b6 0x70630b84ff088e 0x1ea22f1c9f70a25) (w 0x144455c461d885a 0x111c3d4861d08a6 0x552288c7d50c2e 0x1ea43ea8617022e)))) (q (q (q (w 0x11841c6844a8c3b 0x29f437486e50dc6 0x15dc06182830316 0x6640f281130dbe) (w 0x13cc211843f03d6 0xdec3d58ab90bc6 0x70422382eb094a 0x46c3ea859b0a2a)) (q (w 0x30e19586170f52 0x111c3da8aaf08a5 0x30e06186170f52 0x2ab20c5cabf0b1d) (w 0x1ea40aa86170186 0x1f52061c6170faa 0x1ea422386171182 0x29f432687088383))) (q (q (w 0x44c12f82830df6 0x25340cc87d70dbe 0x12942f1871f09ea 0x10fc3da844f09e2) (w 0x166c28a855b09fe 0x474279871d0c5e 0x185c3ea861d0382 0x144406187a9088e)) (q (w 0x70408e84e10316 0x1ea430b87d50c3a 0x3344ba40c3888e 0x7061c683128317) (w 0x12a20f2c0c30199 0x30c16f41eb8186 0x111e2fe850885bf 0xd63da8035010d))))) (q (q (q (q (w 0xcd2043c1e10a0d 0x30c1e74335884a 0x1022227c6310897 0x30c1ce45118186) (w 0x17f631683128bc7 0x29aa30bc5f50b01 0x30c234461d8596 0x18d631685108c57)) (q (w 0x772323c1d70315 0xf3c1c68671104e 0x192606186e50dde 0x15ac38c813b0e69) (w 0x194652983ce8c9b 0x12a232ac0c308fd 0x21ac20544a984be 0x19621e80648caf))) (q (q (w 0xfde5688a1707ed 0x185a21ec82b0815 0x139230bc4cd0b42 0x59458e46598186) (w 0x199e04b821c8ccb 0x1ed41fec3fd0825 0x16a43234413877a 0x19a603f82088c8f)) (q (w 0x2dd2104c2230411 0x15442b9854f006a 0x46c5cb40358222 0x1546039839c8447) (w 0x19b629a84cb0cf9 0x2e021fbc10d07ed 0x27f424f466f8482 0xcac32b449f96ce)))) (q (q (q (w 0xde61bc85128caf 0xecc20a80950745 0xece06183cc8747 0x1396061806909c9) (w 0x13c4544823b1229 0xc8a11dc2110236 0x1bac377838d0656 0x17d42c246758dce)) (q (w 0x19f643084568cf3 0xdbe1b8836f0c35 0x13a606982b309d1 0x167617a859d0811) (w 0x19e2340c0c301d9 0xfac0264679856a 0xde1f68036809b 0x72c0c543eb918e))) (q (q (w 0x2a0c02582aa8d0b 0xf7c41d4687830a 0x1184076859d0c8a 0x10f425e468f85ea) (w 0x1a461348712887b 0x1b2a349c0c30315 0x10f2271c47f09c6 0x30c25d46958186)) (q (w 0x1a662d084088d2f 0x150234dc0c309a1 0xad433c8581075e 0x1fba2a0c0cd0d1a) (w 0x1a7600380df11fe 0x1a7e21f810d08b1 0x1a961f68b690175 0x56c12d89fd003a))))))) (q (q (q (q (q (q (w 0x82c128821313fe 0x2b042db415b842a 0x12ac0ad8a07137a 0x944105821513fe) (w 0x13d4037804b003a 0xbac18f8bc8803b 0x82c10a89ff095a 0x13ec27a825102b7)) (q (w 0x12b427d801c895b 0x112c338850c803b 0x1baa286c6ef095b 0x1bbc37286e90d1e) (w 0x1acc1ae45b78186 0x1bb453886a686bb 0x1aae061859c8d1f 0x16da357c1ad09f9))) (q (q (w 0x28410a86b589f6 0x24640878b9a8dbb 0xc0428246f5942e 0x70238dc6ed0de6) (w 0x1ad436f473b85ea 0xc043f3850503ae 0x28437686f30816 0x122c5b780c3016e)) (q (w 0x82c128821513fe 0x1ed430e890c8d6b 0x2a0425184a1023a 0x187621d861c8e83) (w 0x85435a87410b6d 0x2dc12a80a10416 0x965b78251004a 0x161c19d818110b9)))) (q (q (q (w 0x12ac229811d085a 0x15dc4ee82ef1652 0x44a19dc8530ae6 0xd3443e83530f1a) (w 0xb34308885d09ba 0x16541e682ad0536 0xcec176843b09b2 0x1acc347433b8186)) (q (w 0xd4c42e46b58186 0x1e435a41a98352 0xd4c1a685e686a7 0x75c37641a98352) (w 0x1bd426e84e306a7 0x1f9c0d4816506ba 0x30c1e6840b0bd2 0x12ac0af848b0dbe))) (q (q (w 0x13dc19d89ff02b6 0x2bc00b802509f2 0x94410a8b6f164e 0xd4c36f41a98416) (w 0x1bb21a9c02509f2 0x114c1b68353088e 0x12ac0d488530042 0xcec4ff815b0916)) (q (w 0x82c10a802509ee 0x94400b80af164e 0x16da010cb6f0186 0x2841058215093e) (w 0x13c45b78251016e 0x7b408940258042 0x159c08e82cd0a26 0x177430e89fb0b2a))))) (q (q (q (q (w 0x214c28587b509be 0x8401287d707f6 0x9441058b6f015e 0xbcc19f81148043) (w 0xe1409183d507d2 0x16dc18283ab0a76 0x147c291847508ee 0x19c43b484f10fc6)) (q (w 0x30c36f844b0816 0x1ba408e818f09ea 0x1bcc24584a5094e 0x82c0f989ff093e) (w 0x94401080030142 0x12b2012c2150dde 0x1644029853510ba 0xb2c0bf89af09e6))) (q (q (w 0x940aa811709c2 0x8410a81f30dde 0xfa41fc80ba804b 0x16e02d86d480a7) (w 0x1f1c2c583d31109 0x7420e863d135e 0x3840018a07009e 0x297c0c6401d8042)) (q (w 0x57c2bb857100a6 0x74244819f023a 0x84c10a80e1140e 0x94401080030416) (w 0x14e1da83a6803b 0x15dc02984fb1595 0x85400e83ed0ae6 0x8400180bb04a2)))) (q (q (q (w 0x1b7200ec6df0426 0x13e400e80b304a2 0x6242ff401d8dbe 0x56e0bf81aa8247) (w 0x21720afc9fd0d49 0xc040c4841f1616 0xb0c0eb891b0996 0x7437686cb0de6)) (q (w 0x15cc5d58b05004a 0x82c010800302be 0x5fe12882150426 0x5fc1e080d91745) (w 0x57c2b98b2d1756 0x9441058213042a 0x2720bfc0210006 0x11c07d80f9021a))) (q (q (w 0x16da023c0d9054e 0x11bc1ab88c70606 0x8540c48a9f123a 0x9412880030142) (w 0x82c010817f0b2a 0x198c28286ec81b3 0x1acc061848b019a 0xd61ff80350aee)) (q (w 0x2ec1f68a13119d 0xa9c0708053006a 0x153c265804701b2 0x84c10a85930b2a) (w 0x94401080030416 0xd60bf8025003a 0x161c250812309f9 0x1ed41fd85730aee)))))) (q (q (q (q (q (w 0x8540bf8035087e 0x6b412880250042 0x1a942b94035803a 0x3660018a5f008f) (w 0x13f4177833710b9 0x115a07dc9b90956 0x57c01a80d901fe 0x84c10580210006)) (q (w 0x2d320bfc251042a 0x1b2c37986e7126e 0x57c2b985350dda 0x57c45380c30006) (w 0x2cb4156817f0006 0x57c2b98b050836 0x7406c820b0006 0x84c1288021004a))) (q (q (w 0x36601a829d042a 0x15da0afc3f51785 0x11c2c48b2b01f6 0xa7406c89af02be) (w 0x740d680350536 0xc1288213042a 0x207200ec0250042 0x83413d40218bea)) (q (w 0xa0409c8994804b 0x18443bf86ec806b 0x3661b9835e808f 0x47207dc30d0935) (w 0x1e820abc1570ffa 0x10b4072417f8506 0x7b600e825a8353 0x1de2106c0c30be1)))) (q (q (q (w 0x66c277401f803e 0x131c37942518c0a 0x21fc0cd815684f7 0xbce27780088337) (w 0x2441288b57112d 0x2742128c0070c0a 0x85412c825d0336 0x1ffc2438b348337)) (q (w 0x94412e819b15d2 0x62a128c215000a 0x46c53e43038206 0x10b44278ab8866f) (w 0x247419b84ea8677 0x7b60f68256867f 0x75439983790d61 0xa040f6435383ae))) (q (q (w 0x94c5764137826e 0x94e22b8afb0776 0x2bea1aec1d717a5 0x3162168453018a) (w 0x14b21bcc2cd12d1 0x13d411d43ab8a8a 0xeee17688ec8477 0xcca1e0c4331319)) (q (w 0x168c4cf4333800a 0x196087806487eb 0x5f2179c05105e5 0x14329417d86b2) (w 0x107e2cf886287f3 0xa2a223c0070c25 0xbac117428b800e 0x11be17584ec845f))))) (q (q (q (q (w 0x251219fc33f09cd 0x16942af44898b52 0x48e4bc81228937 0x18ca1a9c1cb06a5) (w 0x30c170449f8ace 0x12b62d2852a85c3 0x1a2a26fc5a30cf1 0xfb402644e384fa)) (q (w 0x127e2a2849e809b 0x2a32073c0e101cd 0x2ec4177859306b2 0xd662a284a30942) (w 0xcea251c2690dc1 0xec44ab433b8722 0xdd657d897f06ea 0x1bb437489110fc1))) (q (q (w 0x1bc2273c6e50de2 0x1b7a276c6e7173e 0x17d42c144ef8266 0x14ae48880f08a17) (w 0xa4351455f8c5a 0xb962a382e48b13 0x3de07f80f709b9 0x4722c5c26d0795)) (q (w 0x228446f459f826e 0x128c37845a396f2 0x16a634886f88b4b 0x16de3748b110de1) (w 0x179e37386570dd5 0x69e5bc81a711bd 0x1a9a2ffc26907e9 0x1c52302c6ed03c2)))) (q (q (q (w 0x184e3ef86cf0586 0x1082319c2f501e1 0x2231ec41d14ce 0x13e436f43c38786) (w 0x19e61c283208ca7 0xce41ec893b0835 0x1a2e3b78399117a 0xa4c020819102ed)) (q (w 0x9dc3784177852a 0x97c57a81918d76 0x1a9658f8b348d23 0x1e7235ac2cd09b9) (w 0x246427546cf81ba 0x137421f859509ea 0x45c20986b509f2 0x1b2c2fa8b188dbb))) (q (q (w 0x1bb42fac6eb0846 0x13d427c83bd0216 0x1b7606186dd0de6 0x10e454e8ad70aa1) (w 0x1b8407b806504ce 0xa945df81f30116 0x35406180070d76 0x19600280ff09ba)) (q (w 0x1cc0e3837700f9 0x3b42f9824b0142 0x4cc0ac86e104ce 0x2f3c16281e7023e) (w 0x14ba045c6bb0186 0x7243f1806f0f12 0x14d40b283d7026a 0xf3c30b8657105e)))))))) (q (q (q (q (q (q (q (w 0xc0437486e70dd6 0x13d427d86cf0dda 0x119425c40d58ffe 0x1cc1f2859c81ef) (w 0x195c37341598dca 0x3520e3c6cf0602 0x2f3c0f384f90116 0x1bcc06184dd058a)) (q (w 0x22e07f82ad0d6a 0x3565c4837d0de9 0x92c37680bf0959 0x1f4370838104da) (w 0x3fc08f8019027a 0x5940e3401980e2 0x17cc00c81c909ea 0x354378848301da))) (q (q (w 0x3fc032800900e2 0x25dc37486eb0d76 0x1bc200cc6f30116 0xf7c2244065895a) (w 0x14d437882770796 0x30c21f866101aa 0x13ec35d80ff0032 0x35403286e88033)) (q (w 0x99c1ce80bf09f6 0x1aec0f9820b0dc2 0x79c06181e90dda 0xa8a032c0ff0032) (w 0x22c00c8065037e 0x8200cc4dd09f2 0xef437686eb0846 0x1bcc16184f509f2)))) (q (q (q (w 0x6436580c30826 0x19636e80188043 0x169203ec4230779 0x31c050824907fe) (w 0x3b401585f3019e 0x83c11586e10012 0x30c07f81f30416 0x3742f3408b8132)) (q (w 0x22c15182a502ca 0x13e437980c30602 0x840328bcf12ee 0x1ea045c4f50032) (w 0x6ac30084f51642 0x79c08e817b00c6 0x13e407f89770116 0x1ee0108065179e))) (q (q (w 0xde40b284d70879 0x1ba4118866b0fc6 0x1ffc27d8a911696 0x13e406186eb0236) (w 0x2732045cbcf09ea 0x180400480710056 0x25dc04581e7023a 0x1940108bcf00f6)) (q (w 0x1aea00cc0ff0032 0xe04453402182b2 0x2204426402b953a 0xaa032c43f0892) (w 0xae48c8ad7109e 0x120a03dc60508fd 0x1f24225408b8b36 0x108c3768b190133))))) (q (q (q (q (w 0x285c36587b50de6 0x11b205fcb3909e6 0x285c2fa40c78586 0x1ed437986ed0b42) (w 0x1bcc21180c6819f 0x1ed43788a170d96 0x14d428540c78dde 0x1b2c16180c30846)) (q (w 0x5663da86f3142e 0x1b920d5c28316d1 0x1b9c1ef83ed0d42 0x1bbc05f86e910c2) (w 0x12a42b941c7818e 0x5640d584dd038e 0x1b2c16180c3018e 0x71e3da86f3142e))) (q (q (w 0x75c3bb86650531 0x13e437286df071a 0x1bac29a84cb118a 0xb0c58c85830b0a) (w 0x1bbc34c86370bd2 0x16841e680cd0d1a 0x1b9c21186e90dda 0x1b2c3da86f310c2)) (q (w 0x1b8406380bf142e 0x13c40ee41c7838e 0x108c01b86e5071a 0x2fc37788610dce) (w 0x31e0e380c3018e 0x1b8c57189d90dc1 0x1b7c20583350ed2 0x129c28784f50dca)))) (q (q (q (w 0x218437385770916 0x1ba450b86cb0de6 0x113428a87b50116 0x2b720e3c0c7017e) (w 0x71c2c4825f0a6a 0x3fc278846b1116 0x1ed437988610846 0x31c05f8a170d96)) (q (w 0xbb427889ea838f 0x2fc01b80c710c2 0x142a01bc1c7170a 0x18fa0e3c5350586) (w 0x108c0e380370e8e 0x22c50b86cb0de6 0xde06385150f6a 0x21840148a8915d5))) (q (q (w 0xcd437141c7818e 0xefc2ac823b03bb 0x1b9c0458037038e 0x1b2c3da86f310c2) (w 0xde0638515142e 0x22e06388610051 0x11ec378845f0091 0x12611f81290fc2)) (q (w 0x7745aa836116b9 0x1b9c0d680490dc2 0x1ba450b86cb10c2 0x16842058769017e) (w 0xdc3da86f30dda 0x244432980c702b2 0x33c05f808b0dca 0x8f43764037806e)))))) (q (q (q (q (q (w 0x10dc55d40498d4e 0x2fe512808b8876 0x30c1c6883308d1 0x1c2a067c19f0346) (w 0x4ec06882e7054e 0x67c06784610186 0x10b421f84230332 0x1c3205fc0bf144a)) (q (w 0x33e06880d3054e 0x1b5406780c30275 0x67c21f8199017e 0x10b43738a250846) (w 0x30c20540bf944a 0x56654686ee819f 0x2fe05f819f0346 0xc5405f89510dc9))) (q (q (w 0x68c54684370f6a 0x2fe512842d033e 0x1bec37c80c30885 0x1da406741c78d9a) (w 0xa620f3cae303bb 0x1c743ee870b0aea 0x1c0a0e3c1c703ce 0x1b7c0e3872d03ce)) (q (w 0x2544091821f0dca 0x128418a84f91566 0xc9429a85690f6a 0x122c05f885d0b22) (w 0x108c0cc81170236 0x2a3421d8437087e 0x2894216819f0346 0xcac42e8734817f)))) (q (q (q (w 0x113c10b41c7864a 0x108c0cc80d3038e 0x10fc36c842d0e46 0x67c0d18a8d144a) (w 0x5fc18186c4838f 0x8fc4d441e78e06 0x15dc12f80c303ce 0x72c0e387110236)) (q (w 0x68c54686d90332 0x289405f843f033e 0x15dc12f85f0838f 0x30c15980bf0396) (w 0xe340ff865083cf 0x10fc0f386d10d9a 0x15bc29a8a25085a 0x1b2a0f3c0c3017e))) (q (q (w 0x4ea0f4ca25087e 0x1afa10bc42301a6 0x97c0f482170606 0x30c0f3817f0aee) (w 0x10b40e380bf0396 0x10b437341e7944a 0xa9c37141e9944a 0x1d3431c421781a2)) (q (w 0xe3426e821704d6 0x108c0cc81cb03d2 0x5fc0cf8a25087e 0x2fc2bb825f0186) (w 0x2a340cc833683d3 0x7a4371819f0346 0x66637281c703ce 0x97c22d80ff0d25))))) (q (q (q (q (w 0x25442bb87b50622 0x72c54680bf0332 0x10b421b819f0346 0xcac1ad40bf944a) (w 0xbd423088d08333 0x79e2a28890838f 0x7a638e8bcb0e49 0x70210bca9d08b9)) (q (w 0x70637386ef1222 0x87e06181d70a0d 0x1c8c0f48b430e3d 0x155446e41e98e2e) (w 0x1ea115c2e905d6 0x19d4372407b8186 0x1c943b186be8463 0x1142135c0c30e2e))) (q (q (w 0x9b637686f11222 0x8c2043c373010d 0x14c196844b0c62 0x34451489a5138e) (w 0x674151801d054e 0xf0a029c2cb0b2a 0x384321890d10a6 0x271c30e854f00a6)) (q (w 0xa9c51484e1134a 0x14e1658595033a 0x181c4d2861d113d 0xb2c2ca819d0546) (w 0x9aa118c9c700a6 0x1d3c56084130c92 0x7cc29a80c301da 0x13844d2819d0546)))) (q (q (q (w 0x114c2aa82cb0b2a 0x46c4e380531046 0x9dc02342318462 0x30c1e686f11662) (w 0xf5418284fb0dbe 0x3fc1188af3117a 0x181c411822b08ae 0x26944e3811b00a6)) (q (w 0x16540ce82a309c2 0x48c55940478596 0xb2c30e84db0302 0x56a029c047085a) (w 0x18740228853017e 0x5ec15380e50596 0x46c53b84fd0c02 0x11c216843f0596))) (q (q (w 0x19340f4404580a6 0x112c07686310c8a 0x2c0412a8bd7027e 0x30c27e86ed0392) (w 0x12c06882a30846 0x28a41d38bb9054e 0x161c0d1819d086e 0x10fc2168053008a)) (q (w 0x261a022c2cb008e 0x251c328404b909e 0xb2c072c38d0276 0x11c29a80c30846) (w 0xbf438c40ed8dca 0xa9c068813b0186 0x108c16580ed0f32 0x1bbc02380c300a6))))))) (q (q (q (q (q (q (w 0xbfc3a08a7681db 0xa2c004819d0282 0x45c08d82a7135e 0x11427d80530596) (w 0x19d2091c0470f6a 0x144431b812301a2 0x14c21680ed0e2e 0x12c3da4053808e)) (q (w 0x10b430e804500a6 0x21d45544045808e 0x214c05f84370f6a 0x11c022855309c2) (w 0x6a2022c2cb0c3a 0x9440ce8595087e 0x1143be805113a2 0xf9435d40458596))) (q (q (w 0x104c35b40478de2 0x12e08181050d8e 0x16ca029c5151335 0x9841328a15171a) (w 0x5b40358364817f 0x4160538b4e81db 0x48e1a08349096d 0x4ee0a9814d08ed)) (q (w 0x4fe5bc82330b69 0x18620a0c441171d 0x12ec26886090482 0x53615a816f019a) (w 0x69c5bc8a6f05a1 0x1184385415b8a9a 0x2a3c37f416d8e1a 0x68e0b78776833b)))) (q (q (q (w 0x21820d4c7891419 0x69c09f41e987fa 0x10417b8614827f 0xc241c7838915e2) (w 0x11842b583670246 0x1e9c1958199113a 0x102431b840b1056 0x15241e2824a8457)) (q (w 0x11dc233864104c6 0xf342fc840b0ed2 0x8ce06185388463 0x17404e823901f1) (w 0x13343984007800e 0x3e627686f2813b 0x1baa11cc8050b6d 0x95637486e7052e))) (q (q (w 0x1dfa131c00515b5 0x9ae13b83e50ea2 0x2dc404a80910335 0xf6a145c215112e) (w 0xddc22d4145828a 0x13741f780f301fe 0x19f2168c4dd0166 0x1c436f42f787fa)) (q (w 0xbf6230849680e3 0x14f41e583ad0afd 0x182416e890f0c36 0x141424a80cd0d1a) (w 0x160217fc0cd0cc6 0x231a181c2dd0a02 0xe4c45c430986da 0xc461f6887506f6))))) (q (q (q (q (w 0xf52071c0e31171 0xb961f482ef05ca 0x1502192c61f14e1 0x279c28b83418cf6) (w 0x133453484b907ba 0xf342df84851056 0xd021b0c2b50c2e 0x124c282434193ce)) (q (w 0x12e41ee83610a2e 0x121441587e714d2 0x185c1d783cd0b7e 0x133426f8347056a) (w 0xd84186816a86c3 0x131c2828265068e 0x184424287e70c32 0xad430b83af079a))) (q (q (w 0xaa0b5c4cd09be 0x18c2cc402b821e 0x246454e806501fa 0x2182031c43f08b2) (w 0x1965bb842b1706 0x62a07ec435162d 0x155a0c5c1d104e6 0xd2426942738186)) (q (w 0xd262628594861b 0xd860bd8045066d 0x2e13b83e50015 0x3621b3c0c30a91) (w 0xe2c2914325864a 0x19742d585db03f6 0x140426a894b0cb6 0xfc008819502a2)))) (q (q (q (w 0x2b840de84d10616 0x102c3b483cd0bd2 0x10f41a283cf0ce2 0x14dc30b403f88c2) (w 0xdde57289d883f7 0x114c55c839301c5 0x4fc04587da86f7 0xe265a388608117)) (q (w 0x12c21c5c43f08ad 0x25041fa438f8186 0xe24014439d856a 0x60c2de83828713) (w 0x113c2b5418386aa 0xeb625f86ee86ab 0x2e221e1ca3f0ddd 0x18ba1e2c43910ea))) (q (q (w 0x106a1bac42d06ea 0x14cc37743cd885a 0xe1422f851b079f 0xa45a2886087ab) (w 0xf963d186ee87af 0x12dc44e857b08d1 0x30c195840b1056 0x10261b984888657)) (q (w 0x1a4a205c9ed0ddd 0x10f62d284378c0a 0xfbc17b80290779 0xbde1ff82f68883) (w 0xba41758a93042d 0x160c59c853510ce 0x1f4066868d1632 0x104c17b86f30586)))))) (q (q (q (q (q (w 0x13741ff86cb0dda 0x85e06180ff01e6 0xdc428482db0a91 0x260c24a83e305ef) (w 0x33430486630d1a 0x104c379807d0586 0x1b9436586ed0de2 0x137407980ff0882)) (q (w 0xbda03ec0c3042e 0x30c0668663092a 0x9d43b28b60819b 0x85e06182dd04e2) (w 0x33217bc61b13ce 0xdc1de40cd87c6 0x3fc220cad106e3 0x1f426e844381e6))) (q (q (w 0x1be03786de80fb 0x113637986190dc5 0x1aea202c0c30809 0x1cca083c6a7020e) (w 0x9840bb444f95de 0x1bba0bbc14f03fe 0x84437743998732 0x114629786ee8423)) (q (w 0x1bba22ec52d0ddd 0x1e2437744698a62 0xb8e06182e288db 0x87216ec0c305b9) (w 0x14541d3421d8a2a 0x11de2a286ee874f 0x158a23fc54b0ddd 0x30c2b244838186)))) (q (q (q (w 0x124e06185608913 0x1bba1c9c3930ddd 0xe7c3774395872a 0x125e29486ee873f) (w 0x140a250c0c30a0d 0x30c2bf44a78186 0x12c606185848953 0x160225dc0c30a09)) (q (w 0x30c2c144bf8186 0x85610a86ee89a3 0x1bba269c5470ddd 0x30c28442198432) (w 0x135e28a882289ab 0x1bba11bc515046d 0x23ac37744df912e 0x13e646f86ee89db))) (q (q (w 0xf2227dc8790ddd 0x23bc37743c98186 0xeee1dd86ee89fb 0x2062280c9270ddd) (w 0x14544a845038a2a 0xf2e06183ca8a0b 0x1bba283c88b0ddd 0x30c20744318862)) (q (w 0x14264e586ee881f 0xc62285c51512f9 0x14544c243198a2a 0x145e35186ee8a1f) (w 0x1bba28dc9b10ddd 0x30c350452993b2 0x14be28a89e48a5b 0x27d2298c5151105))))) (q (q (q (q (w 0x30c13745338a2a 0x14e628a899684df 0x1bba29eca6f0ddd 0x14545234541944e) (w 0x100628a84008a8b 0x11522a3c51514bd 0x288c37744558186 0x152e3c786ee8a93)) (q (w 0x1bba2a8c7cf0ddd 0x2b5437745559072 0x154e28a85528aaf 0x1bba2accb1f0ddd) (w 0x1df43774561915e 0x15964ca86ee8ac7 0x29da2b4cae50ddd 0x14544f8456b8a2a))) (q (q (w 0x15ee5a086ee8aeb 0x1bba2bfc9d30ddd 0x30c31145819476 0x161628a885c8b07) (w 0x1bba2c3c8d50ddd 0x16d4377458996f2 0x15362a686ee8b33 0x81a2cdc5d10ddd)) (q (w 0x30c0b142078a2a 0x149e061852682c7 0x1bba2cecb350ddd 0x684377422f845e) (w 0x5f628a817c8343 0x29821e0c5150781 0x145457345a18a2a 0x16f634186ee8b6b)))) (q (q (q (w 0x1bba2e8cae90ddd 0x7c437740298052 0xd96061836483e3 0x1bba028c0510ddd) (w 0x30437741438286 0x179e28a896c8183 0xcd203ac0750ddd 0x2a0219ac6ef0186)) (q (w 0x21fc37745f18a2a 0xe9628a83a48beb 0x1792300c5150c85 0x30c0dc45e58186) (w 0xe8628a83a08373 0x1bba30fca0b0ddd 0x1f6c37743ab8756 0x16b62d686ee8c47))) (q (q (w 0x1a2231cc5151465 0x2744377463f8186 0x190e06186568c83 0x19d211dc23b0ddd) (w 0x145419f46498a2a 0xd601a86ee867f 0x1bba1acc3590ddd 0xbcc377419b8336)) (q (w 0x1936061868e85e7 0x25ba32bc0c30e35 0x1454129465b8a2a 0x143628a850c84a7) (w 0x1942128c2510ddd 0x7c37746518186 0xcde28a8336803f 0x18f232ec9e90ddd))))))))) (q (q (q (q (q (q (q (q (w 0x69c377463d8a2a 0x19965d786ee834f 0x1bba335c68b0ddd 0x30c27445a38b46) (w 0x86061802089d3 0x21a33ac0c31209 0x30c20640878186 0x16de06185b6881b)) (q (w 0x1bba2c5c0c30b15 0x145406341e783ce 0x70628a81c0818f 0x39233ec6a50ddd) (w 0x30c07640e58186 0x1a0e061868481db 0x62a0a0c1410ddd 0x30c135418b8186))) (q (q (w 0x8ae061822a84d7 0x5aa172c2e50ddd 0xc44377416b8186 0x98e28a82628623) (w 0xc0a11cc0c30471 0x4fc37743038186 0x6a60d486ee827f 0xbfa342c8870ddd)) (q (w 0x145433342ff8186 0x536061814c8ccf 0xd020adc15b0ddd 0xa2c37743418186) (w 0x8c606182308517 0xc921b0c51506c1 0x30c01f43258186 0xdde1bb86ee807f)))) (q (q (q (w 0x2d821bdc37b0ddd 0x22c37746898186 0x30e061839c8117 0x60a1c4c3890ddd) (w 0xf5c37741838a2a 0xa1614286ee873b 0x1bba012c0250ddd 0x1aa41a7407d80fa)) (q (w 0x7a60f483bc869f 0x15da1ebc7830e1d 0x2a9c1d344818902 0x15242f682a68a2b) (w 0xd5621283548a93 0x7aa345c5370925 0x9a40f5468f84ce 0x33c2308b648d33))) (q (q (w 0x190c5a184b88d43 0x1c2a351c0cf1056 0x15b2352c70d08aa 0x15b637486eb0bf6) (w 0x3ee25080fb0975 0x1be208cc11909c5 0x12ee386870b17a2 0x1032271c6770a85)) (q (w 0x14d41e5440d83fe 0xec428546a988d2 0xffc03944198832 0x1afe1c2845c8a17) (w 0x7aa362c10f16d9 0x1f2425f46c7856a 0x10bc01444bf8c16 0x1b361f784568c17))))) (q (q (q (q (w 0xb3434f83570b29 0x16042e8841a8d3f 0x1b4613483ca8b03 0xb7c05f806d0b55) (w 0x202407681050096 0x1cdc39787050e26 0x17a4308823f0db6 0x2ae236cc3b30bf2)) (q (w 0x1b9436c86d107be 0x16041cc84f50dbe 0x2be421884f11512 0x2ecc4e38535055a) (w 0x13842168595047e 0x160615681628863 0x144a218c4f30861 0x67c49f84a513f2))) (q (q (w 0x69c23b81590866 0x270a218c4e10862 0xe14516437f86fe 0x7fc293852101a2) (w 0x129427a86df0976 0x191429a823f0916 0x13cc27886810ce6 0x13842ca82ad138e)) (q (w 0x10ce218842d1766 0x153c21988750a25 0x10b42ca89c7033e 0x3fc1ba443389c2) (w 0x1ca2290c5a903d6 0xa4c34b86f70062 0x17e42df852103fe 0x13d427886df0766)))) (q (q (q (w 0x154c16582ad047e 0x1bc2018c4310866 0x13cc018443184d2 0x12e02586da8063) (w 0x154a219c0ff0c5d 0xbbc18f8513033e 0x13843a383b90876 0x46c21984d7138e)) (q (w 0x46c165856a85df 0x144c18f845a8773 0xf7c1e5431f895e 0x10fc025887508b6) (w 0x16542c8853508fe 0x12e17780ff09c2 0x45c27e8875063d 0x12c0cf80ff09c2))) (q (q (w 0x12e11f85a505de 0x3fc5bb87d113f5 0xbbe252837e822f 0x2e42025c1170095) (w 0x1b9208bc2cf09c2 0xdfc014848b15c6 0xc7e52b86e2859f 0x150a1bfc2b30a4d)) (q (w 0x16bc33b864f0cde 0x10ce13082650b9e 0x1b7c57881b10455 0xab42ca842309ea) (w 0x1c24219869303d6 0x63c2bc84ff0e1a 0x19cc322804b09c2 0xc4067882b0d02)))))) (q (q (q (q (q (w 0x4a40e88b988877 0x13fc34984f50dbe 0x10cc3408645031e 0x164429a851f03ee) (w 0x15e427f843b0596 0x191402584e1031e 0x2b2a21dc6810ce6 0xd4c2528567093e)) (q (w 0x3940b286e50d36 0x153c36f8129066e 0x164427a84230a6a 0x5b438f82cb0b2a) (w 0x138411f843b08c2 0x39601884f10ab6 0xee42d482ad03d5 0x1ba219bc4e10aa6))) (q (q (w 0x12c11f833701ca 0xb9c1bf86d281cb 0x13c4536843285cf 0x18fc416826901a6) (w 0x63c2bc84ff0566 0xecc2df86110096 0xb9c34086730c8a 0x34e018811701ca)) (q (w 0x16a19bc4610da9 0x13842c8853509e2 0x9a419b843280b7 0x16c15681eb09e2) (w 0x191433982e701a6 0x13fc07281ff0d02 0x45c025818f0af2 0x1a64378405b8062)))) (q (q (q (w 0x16e279805a81a7 0x34c072c5ad034d 0x1ada069c04b00b6 0x191439782cf04e6) (w 0x1a0c28941178d02 0x1d3c08b84930916 0x14d402580310d02 0x1ed427984f50dbe)) (q (w 0x16542c883bf10ea 0x138406982ad02b2 0x56411f85a500b6 0x138406982ad00b6) (w 0x92409782468063 0x16e21f84dc8097 0x3cc02d83fd006d 0x34e13482de80b7))) (q (q (w 0x207208bc5fd0a21 0xdb425340998132 0x2de05b8262825f 0x69e376860504f5) (w 0x1c3a124c3f50de5 0x69403c42638c8e 0x9ee25185b6834b 0x11dc43342cf8de2)) (q (w 0x1bb42d2864685cf 0xd4e12f8256866f 0x1ba21bfc3a70051 0xebc5ac43b98d56) (w 0x185c04c81eb0caa 0xc841c283e48867 0x14442f1862d03e6 0x181417040a5814a))))) (q (q (q (q (w 0x9f401181ec8877 0x5dc4d040238236 0x281208dc2b507ea 0x17741f441778326) (w 0x13ea13ec477027e 0x8c2cf43f5890e 0x11641fb83828047 0x10fc44084130d3e)) (q (w 0x127e54e88c6890f 0x7aa13ec02904f9 0x5740b08077020e 0x156408e825f04fe) (w 0xb1416487b1003e 0x158c15680eb01de 0x3ae0f18a9a80ef 0x3be1c8846f0835))) (q (q (w 0x57626e802b020d 0x1b1a0b0c0730771 0x7444a541e384ce 0x213a0cac19503ae) (w 0xb161cc866b1086 0x16aa164c1030c7d 0x140a035c06d00d6 0x104430a446f898a)) (q (w 0x160c14c83230076 0xe341f183e1064e 0xc9e1eb81ea8533 0xb8416f814f0101) (w 0x1262040c6110b7e 0x1184399414f8c9e 0x2b605683d885c3 0x29fa03bc0770be9)))) (q (q (q (w 0xf145bb437f86fe 0x1bcc0ea8286878b 0x2ed21ebc6a70dc6 0x104632a82df03c2) (w 0x1bfc38685ff0e6d 0xe6420d44998e72 0x12b44ae87e0895f 0x7760ee8ae089af)) (q (w 0x8542ac82f304b1 0x138602384ac85e7 0x1a4c16082750b65 0x79430489f30caa) (w 0x7060e086e489eb 0x1afa27ec2550dc9 0x144e3ac86330a6a 0xa520b9c32f02e5))) (q (q (w 0xa4a020c2930082 0x17cc2df8b3b05ae 0xa560ff86810766 0x1aea01fc03f0d41) (w 0x2a242ab432f8f3e 0x27c02b83d88a43 0x27e1f788e280af 0x285c22b454f82ba)) (q (w 0x3fc08380f307de 0x2a7218ec54f063a 0x6c00b831d1096 0x8e437640178a9e) (w 0x285c1bf80608037 0x1404d8457085e 0x5741f780b10192 0xfbc02b801701fe))))))) (q (q (q (q (q (q (w 0x1407f815d0162 0x1b3200bc009002e 0x7ba02bc42f01fe 0x17407a8007076e) (w 0x36c5528057020e 0x1e07f842f002e 0x5e26e81e901e5 0xfbc0564007800e)) (q (w 0x35a02bc39b09ba 0x1c1cd8057085e 0xa42878a16800f 0x137202bc84f08ae) (w 0x263c293405d8056 0xb4437086e300c3 0x104c015807d0c26 0x1bc202ec00700ba))) (q (q (w 0x60c18386f30bde 0xe0c211843f0052 0x3fc371887b08ae 0xfdc37683ef000e) (w 0x1e02e810701e6 0x4fa02ec095074d 0x72436f409587e6 0x574003809e8137)) (q (w 0x27e27886ec800f 0x15a056c3030925 0xff406340578d9e 0x116c22b838901e6) (w 0x15c07f815d07de 0x5741f7845b10f6 0x13e2003c00701fe 0x1f64340405789b2)))) (q (q (q (w 0x90414940b18462 0x1ac2d980bf02ce 0x99413082d70372 0x1d2063c5e905b6) (w 0x1d61f482e505d6 0x3e007801108a9 0x1a9a008c17b0dbd 0x7cc1ea40c9810e)) (q (w 0x35e0948ba5049a 0x197207ac2b10bc1 0x14b4373415d872a 0x13d20bdc6e50dd2) (w 0xe341954183942a 0x17ec37386f30dd6 0x46a0dcc6e90dca 0x112c30181e50c12))) (q (q (w 0x72615a84328237 0x5aa0f7c2b502c5 0x174c025416b8682 0x7be0f786f28097) (w 0x12a2040c1cd0101 0x112c3e486f30602 0x423342318a6a 0x6f41ae81ba8003)) (q (w 0x8e613b82c8837b 0x2061d98081050d 0xac415781df0095 0x242c57d404b81a6) (w 0x906216837504a6 0x1e7420c80db0201 0x36e217845908ae 0x20d408f825f09ad))))) (q (q (q (q (w 0x2dc41f85b50b42 0x4ae101812a816f 0x76413485190095 0x182439586fd03fe) (w 0x12e34085f303ca 0xa3c25c8aa30d29 0x16bc32f867b0a86 0x1a0433982af0562)) (q (w 0x5440a581dc84a7 0x11840f5869304a6 0x13540cb830c8297 0x9c413a82d511ae) (w 0x132c0974197891a 0x18e0878062825f 0xf7c2c7812f08a5 0x1f9c5be84890a6a))) (q (q (w 0xb7c306860f0e9e 0x12fc16f412f891a 0x19b42c9428f8996 0x23c2164c2ad0b2a) (w 0xac0878a9d1102 0x2372168c43f0826 0x104c35e42e586a2 0xf7c12f84ac8607)) (q (w 0xc1e1cc868517ae 0x129a162c42d0589 0x334372430d868e 0x14fc05640cd800e) (w 0xb6c26a40ad84e2 0x11641ef836d095a 0x123407f843f0716 0xb8e0ef82e285b7)))) (q (q (q (w 0xb8a04ac0290129 0xfa409f42e384ca 0xf4c12d405780ae 0x168c1d582810266) (w 0xfc40294133827e 0x11dc284862680a7 0x14242d3431d8732 0x1ce2195c39908ee)) (q (w 0xf7439843418236 0xd461c28934868f 0x163a1aec8b910ce 0x14d41c288dd1392) (w 0x1d21c4c51f0a46 0x176203ac3990a02 0x1e14375438d89a6 0x122c17885f0876f))) (q (q (w 0x22041c143d5823e 0xadc34b43e988b2 0xbf401f41f983f2 0xadc17c8802856f) (w 0x1a94248820103ee 0x1c2c09484bb049a 0x19142f9870d0df2 0x1cec38442b78d02)) (q (w 0x45a17cc6350e16 0x41400080a901ae 0x4a417a8ba501da 0x19141d985f90966) (w 0x86c1d540ed8d02 0x2ccc34a41178aa2 0x1a043398523070a 0xfc626086588437)))))) (q (q (q (q (q (w 0x18419a44198d66 0x18636582b90dce 0xae63568a4f09c9 0x2ddc0328a95006d) (w 0x13043c34065878a 0x1b7a19ac6df0d66 0x4f436f4187830e 0x6160c286de827b)) (q (w 0x1b7a0e2c1c50dbd 0x6fc36f41c38386 0x119e0d68528837f 0x1b7a253c5450dbd) (w 0x29e436f4135826a 0x12e62aa86de8953 0x277a25fc9310dbd 0x6b446544d3835a))) (q (q (w 0x135e0d6859c89ab 0x1b7a1fcc1ad07f1 0x6b447e41438286 0x2e605c86de89b3) (w 0x24520a3c1470dbd 0x6b434e44e5835a 0x140634386de89eb 0x1b7a073c0e70dbd)) (q (w 0x6b433e40198032 0x5160d681448a13 0x1b7a0d4c1a90dbd 0x6b41bb436186c2) (w 0xd3e0d6834e86ef 0x1b7a294c5ed0dbd 0x3ac36f452d8a92 0x4ce09986de81d7)))) (q (q (q (w 0xcd205bc0b70dbd 0x1c37241ad835a 0x59c0e781b6866b 0x12341d980b10bd2) (w 0x41406340b18252 0xf7c22486ca818f 0x7ac25684370566 0x1ba427881b78dda)) (q (w 0x1b8c0f7823f0b4a 0x181420441cf847e 0x1b2c23f82d10d4e 0x4bc15682b3111e) (w 0x7be21686ed091a 0x3fc1c5805b08ad 0x280418682f68717 0x77c2f785b7015a))) (q (q (w 0x1f9c3e486090cfe 0x79410683e107c6 0x123425684850896 0x1bb20efc2b50dd2) (w 0x1cc058807d07ee 0xecc2fc824b14ae 0xcd40038129047e 0x1ba42d28653039e)) (q (w 0x1bc4259823f0dc6 0x15cc4c48aca8163 0xcac01441cf8aee 0x2a4521405780ae) (w 0xbde094824d020a 0x19643bb803d02ed 0xbdc23141778e16 0x89c0bb81ff0562))))) (q (q (q (q (w 0x75c29282e30c8e 0x17e42f481e50c12 0xbde34086730766 0xc363748129063d) (w 0x64c0bc807f0bbd 0x91c125803d001a 0x4a432c877714ae 0xabc090846280ff)) (q (w 0x1c2c0ff82b114ae 0x5e60eb840500fe 0x1fe0eb807f0809 0x32e06580c714ad) (w 0x10fc08683ff08ad 0x137218fc6cb0d76 0xffc42981071232 0x73a1f1c38b0657))) (q (q (w 0xbdc12f86e507da 0x15e42ad84b30c8e 0x1bb405886810ce6 0x73e32986e303fe) (w 0x1494171826102ed 0x1824387826303ae 0x5de1d985e903ca 0xae454e825f02bd)) (q (w 0x1c2c38789fb00fe 0x17a40f286090966 0x2c432983b30bf2 0x16aa0afc1cf01fe) (w 0x1964082824d001a 0x59c23185b30252 0x99413080410526 0xcd40eb817905ae)))) (q (q (q (w 0x57c065800d83fe 0x12cc11f81cf066a 0x79430485790ab6 0xecc2df85f90bd2) (w 0x2c432986810ce6 0x3fc32383268197 0x97c21f831b13f6 0x166409f82e70c46)) (q (w 0x32c23b802710a6 0x28c2058c0b10ca6 0xe1423c86510916 0x2841ed83d905e2) (w 0x19141d985f9049a 0x46c37940cb8d02 0x46e37180b10966 0x57e37684c90de5))) (q (q (w 0x12cc08d81770162 0x1b941f980ca8237 0x1cc417b86c90252 0x191c26488f904be) (w 0x7fc0f286090ab6 0xc3409480c68197 0x46c19a86e90dc6 0x194c1d985bf0bf2)) (q (w 0x43e08780d4818f 0x41405480410b55 0x1b8a020c0bf049a 0x7a435d40bf82be) (w 0x1bcc15a81e30876 0x79430480b1020b 0x42c35d411b8dc6 0x18415a81e30876)))))))) (q (q (q (q (q (q (q (w 0x1824371811b0de6 0x1b8a030c0b103ca 0xcd406386e901da 0x13dc278865300c2) (w 0x16fc52d861880c3 0x2c615a86110bf2 0x31e05481270499 0x3b60dd83d506bd)) (q (w 0x1cba085c39f079d 0x1184374404b8096 0x49e03086eb0237 0xe220b3c2e10e55) (w 0x1a04339842d024e 0x49e37181ff00c2 0x5de37982b50875 0x1b8c0f286090209))) (q (q (w 0xea41b74105824e 0x5e61f685a6824f 0x8fc37885a5036d 0x19cc0ff84fc836f) (w 0x6dc02541cf8d02 0x5e40e7404b847e 0x147c1c285350096 0x7fc375811b0a46)) (q (w 0x41437186810ce6 0xab4031404b80c2 0x14d40bc8804836f 0x73c291851f070a) (w 0x7fc34086730236 0x18402581050682 0x91435241058dc6 0x1c2417c82f5052e)))) (q (q (q (w 0x46e030870b0e1a 0x1a0433982550669 0x90408d81ff00c2 0x3fc03086810ce6) (w 0x20a08dc105066a 0x2074194812d091e 0x22a422a84750a4e 0x1bcc4888173056a)) (q (w 0x79434684610a46 0xcd4225882f0c8a 0x1bb4340867303fe 0x46c37186eb0dd2) (w 0x138a041c061020a 0x41640185cf0402 0x4a40d182d514ad 0x18aa08dc1ff0d2e))) (q (q (w 0xf1c4018523044a 0x124405480a71126 0x1c3c15b8129102e 0x1c2c0b684bb0e1a) (w 0x19141d985e9047e 0x20c03086810ce6 0x34134807e8153 0x79430487330e52)) (q (w 0xecc2df85f90bd2 0x20c03086810ce6 0x12c19a80a90af2 0x3408d86e8801b) (w 0x17a402583350152 0x3604183b30bf2 0x205c45483630379 0x1c3438787150252))))) (q (q (q (q (w 0xecc2f4870b02da 0x112c41786810c8a 0x12e006808300c2 0x8fc39980cb0931) (w 0x20c03081e50c12 0xd1a03fc04b001a 0x2a60ff816f0236 0xad409480410669)) (q (w 0x1ce4394807f0162 0x3402581ff0152 0x17a42fc85bf0106 0x362e080610766) (w 0x149447c82b3063d 0x1b8c37681e50c12 0x2fc006823f066e 0xb0407d4041801a))) (q (q (w 0x484400404b899a 0x224c15782b1014e 0x103434b803b052a 0x17a437583b702de) (w 0xecc2fc81ff018e 0x1bb40eb833500c2 0x36020800d0dc6 0x8fc2a88aa1022d)) (q (w 0x22401dc00d00c2 0xb0433180fa8083 0x191c29281e504c2 0xd6a03fc51903ae) (w 0x21c0348373096a 0x10c41244083973a 0x1b2a054c1e50c12 0x10f40b182d10566)))) (q (q (q (w 0x18400683bb0dc6 0x170423540b1847e 0x2c603080b10076 0x2a205fc6c70de5) (w 0x1baa054c6e30162 0x31e37986ed0392 0x1b8c05880a90ab6 0xcda054c061001a)) (q (w 0x1aea058c0a9047e 0x15ec372825f014a 0x11f41ef83ed07fe 0x3401d846b0116) (w 0x1b8c0af80b100c2 0x21ec1c140a58152 0xd5c47940a99652 0x220422c83e90a6a))) (q (q (w 0xf7c21f82d10796 0xe2c03e85a50de2 0x341dd80a501fe 0x104058c23f00c2) (w 0x186c24a83668083 0xebc23283430c76 0x76c30b89e7022a 0xad4056881d08e2)) (q (w 0x1bcc0ef844d1302 0x169437886ed0dd6 0x1f2441786e3047e 0x79433f86090896) (w 0x2b603080a5066a 0x7d422b850b0bc5 0x185c0b584230452 0x1bac15a84cd0962)))))) (q (q (q (q (q (w 0x2b42ad86ed0de6 0x3411f844b0f92 0x29400380ff0dc6 0x23ca020c0610082) (w 0x22c10f83fb0996 0x11dc4fd846b06da 0x3fc00680b10076 0x10405281e50cc6)) (q (w 0x2b4006c6ed00c2 0x1bcc0a686ea8077 0x18400686e303ae 0x7a439040ad8082) (w 0x1b5c08187eb0d86 0x1ccc0a686b301aa 0x16fc01d80ad0e7e 0x3fc020800d0766))) (q (q (w 0x3603086e3014a 0x10b41e0833b113d 0x106558800c8077 0x1a9c365843f122d) (w 0x2b640d863f014b 0x1b9c2748b9d0149 0x17a405680ff06ea 0x5bc0f283b30c12)) (q (w 0x1b8c2d286f10dd6 0x1040068061047e 0x2b61a5849c814b 0x552058c31d04f9) (w 0xc6052800d0062 0x92c15e81d10cd1 0x182416f8693048e 0x2961d985f903ca)))) (q (q (q (w 0xd940fe806b1429 0x1ba40a683dd14d2 0x5bc1d985bf0de6 0xc437586e30082) (w 0x243c0a7403180c2 0x3427980308083 0x181416d8656801b 0xc6376848d01e6)) (q (w 0x3d2030c00d0dc1 0x149432385e9055e 0x12a035c1d70766 0x29fc09f404b844e) (w 0x47c5af40cb9442 0x20615a808081eb 0x1b9408f83330a71 0x194c37581c703ba))) (q (q (w 0x1bb437486f1091a 0x3ee03080cf0ed2 0xa64209820301f1 0x5ec00982f5008e) (w 0x2dc0e086e509ce 0x19c431880fb0dce 0x33c3b487a70896 0x1a9c03085110c5a)) (q (w 0x198c378848d047a 0x1bb437186e903ca 0x7ac21682c88027 0x1b9459882770036) (w 0x1bc432986eb038e 0x79433f86630dda 0x18406787690dd2 0xac36540b78026))))) (q (q (q (q (w 0x2dc0e08b310472 0x8f435380130142 0x123430486630c5a 0x1b8c37681e50a22) (w 0x4e03086e90de2 0x108c21680c30de5 0x11841ae837d118e 0xecc30883ed0dd6)) (q (w 0x1a0433981e50d1a 0x38c1a888dc816f 0xd7417484530632 0x30e340867307da) (w 0x30c07cc42d02ed 0x1b8c05b86eb08c2 0x4c32983b30c22 0x115437540b78dd2))) (q (q (w 0x1684178811f0ca6 0x1841f6832d07b6 0x103c37340c38026 0x3ee37186cb0de6) (w 0x229c28a8acb046d 0x3ee1f680fb0056 0x108c21f83e70dc5 0x27741d380e3118e)) (q (w 0x30c05a80fb0ca6 0x144434685bf0c6e 0xfb403081e50766 0x2d637480b70026) (w 0x24c0f583cd0c25 0x96c2d0825d04be 0x18fc36540938a72 0x1aac1ef857704be)))) (q (q (q (w 0x47c24580930142 0x118417a845508ea 0x33c3b4810f0dd6 0x18432983b30c22) (w 0x46412f80f48127 0x5dc21b891108aa 0x2de1d986110dd6 0x2d437286e30126)) (q (w 0x1ba400980610ca6 0x20c432986488127 0x18dc37286e7021e 0x24c00980b50a22) (w 0x24c32980b68127 0x2d437280610dc6 0x2fa009c6e90026 0xc1c059819103de))) (q (q (w 0x7a402340938de2 0x1b94136845f0a26 0x18b411e86a70126 0x12343f387690cfe) (w 0x1b8c06781e50a22 0x24e00980610de2 0x1b8c063842d02b5 0x2d62ad8061021e)) (q (w 0x13e205bc3ff027d 0x1a9c04380c70996 0x3e406787e70ab6 0xecc30880b50dc6) (w 0x4c04986530112 0x24e09e8256810f 0x21e37680870dd1 0x2d61178029093d))))))) (q (q (q (q (q (w 0xef436582390d75 0x184437180290056 0x644270402b8766 0xff41b840c38de2) (w 0x1b9407cc0c301eb 0x1f9c11e86a70056 0x1bc437680cf091a 0x1baa015c0870026)) (q (w 0x1bcc37186a70b76 0xa405a81330612 0x4c329846b0b0e 0x187a030c061010e) (w 0x31c37140fb8776 0x11ac03080fb0ab6 0x4c043802b0ca6 0x1a9a009c6e90dda))) (q (q (w 0x191c0c884130466 0x1b8c376815f091a 0xae00986f10dd2 0x19341a7847301b1) (w 0x1b2c08784c10d4e 0x1bb40eb85250566 0x1ee43d386e30dd2 0x4c01580cf0fce)) (q (w 0x2ce2015c5c10027 0x1b8c238806b02de 0x1bb4009802b001a 0xae19286a68027) (w 0x4c37480f90669 0x184331804880c3 0x1bc4374848d03ca 0xae260802a8093)))) (q (q (q (w 0x1132030c4f70091 0x13740c882dd036e 0x1ae00981e50c12 0x113418082b50d11) (w 0x75c03584130de6 0x1f9c3e486090b82 0x184067844b03ca 0x1ae02486e30de2)) (q (w 0x33c3dc81ad0b81 0x1bb4024806b00c2 0x2bc09e825a8093 0xef41df8b7280c3) (w 0x35426e83ff0356 0xffc14180a880d7 0x3fc07981071712 0x3400986e10092))) (q (q (w 0x1b8402480ff00d6 0xfdc009c00d0026 0x1ae27980128093 0x4c48b843f017d) (w 0x12602481910dc6 0x9ca043cab10025 0x4c04383f70322 0x1102024c0490d4e)) (q (w 0x75435380a98222 0x1b8c15980130caa 0x1b2c15981eb0322 0x12604386e30092) (w 0x12400983f70885 0x14d45448516817f 0x10bc21c817b0796 0x13740c88047122e))))) (q (q (q (w 0x1bc400980bf020e 0x13cc0248007066a 0x51412d40498026 0x2fe14183f3178a) (w 0x182c21f84a50801 0xfb400988c707d6 0x1a5c110894a818f 0x4ec25e82530652)) (q (w 0x17ec2b6816f0296 0x554278818f0dd6 0x156c00984ff0af2 0x112c41786e90dc6) (w 0x2fa06cc0cf0ed2 0x1a9a05fc6bb1662 0x14c53283eb0702 0x79406c86090de6))) (q (q (w 0xa3a029c6e30026 0x15bc177825f0a6a 0x47415a81130aee 0x1bcc1f580c7073a) (w 0xc441bd851b00ca 0xfb41e880530162 0x4c04380bf017a 0x12400686e10dc6)) (q (w 0x11540b9812a80a7 0x1bac2fd81f90d2e 0xad414381cd09e2 0x1b8c00980d90de6) (w 0x2444043844b105e 0x14c37286e90092 0x163 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4206335084793312657414),(3,1761313),(5,9335043359741346840601),(6,1523767),(7,517972787932028935),(8,102815948431406),(9,1966266),(11,14698119201),(12,102814068359201),(13,113648325319812956455591992),(14,1121499123834839191),(15,842273745229897842),(16,963870386016952423),(17,1121499123834781831),(18,824258247879999602),(19,139104597401805),(20,121510666362994),(21,5313171257165546389551),(22,62870636635062723996123271),(24,111230030895622750420656161),(26,9187518983037898793074),(27,1810632),(29,76473708761182022993109107),(31,307043890308155370335036063782),(32,37783064406563713448386600),(34,139100771770541),(35,136349643120727),(36,2031802),(37,7464236255425580095622086169927728),(38,1139539913039618263),(40,846779546564911218),(41,126458267123744),(43,9335174026812301434994),(44,224308023312483),(45,139103053250593),(46,981901281160552563),(47,954878030773452952),(48,828762947018874926),(49,9335133493863080239249),(50,138555177181344),(53,1892538),(55,79724190720046),(56,79724190687278),(57,117659959230487),(58,1121523315506864242),(59,842273747042017394),(61,131951059501088),(62,10469916705),(63,37783101313562658608635936),(64,37783137986348035470606368),(65,111233499189736339107340305),(67,1523758),(68,1859630),(69,1139547610426310770),(73,828762948696596526),(74,9335174017465445458034),(76,563012083009683516),(77,792727004046802990),(78,9298194903193631940710),(79,1925232),(82,2535583468316906537168282895826976),(84,16174489745),(85,100615582834826),(86,36271907132028932963270696),(88,126456320385056),(90,75264487744113822202470514),(91,1139547609687597170),(92,7932924208294592069678),(96,9335110950026084720754),(97,1116976278055739479),(98,1139531116207874199),(100,202319804113004),(101,76473745551076383328977010),(102,66528037380129),(103,424),(105,1441218405239021600),(106,136899936362641),(107,886458763679773548573985464342),(109,8634062632472947171443),(113,1035946675981140177),(114,1139547611097047154),(115,986391134677852206),(117,6383339152709354840110),(118,6775072593223095598088153597337614),(119,1035948325248606362),(120,1540279456911474758),(121,10470162465),(122,1253521),(123,60150102410084754279964678472482504744),(125,626472924366164551717917212786),(126,1139531115805499549),(128,128656887865482),(130,33798608172834084827045338062267115496124772057094),(131,10201727009),(133,1017933924255555698),(135,16711393425),(140,9335174029561080242357),(145,1630361895557537869),(146,13208413748962376736809),(147,1837530776615936081),(151,626464155263102252928045875232),(152,972894078483267617),(154,765704855117422638),(155,1121499123834757255),(157,1612345298024603689),(158,100616522227758),(159,1139547609688113266),(160,1139527816330846322),(161,6936818037214422122542),(163,5111635216467800313120342752149550),(170,139104932995244),(171,842274846687944858),(172,1139547610761625714),(174,1121520566727778418),(176,8486466144292410425431),(177,136351656149024),(179,8855491124144945102947),(186,17531343052985563827470346),(189,1035947775424880728),(190,1067473522573025395),(191,136904768413849),(193,14315236417675976892448),(194,102815813951534),(195,129205167022126),(197,25841274978329),(198,990912328303599755),(200,16644243513),(202,4575283464424284102703),(203,911161350079068966706804662329),(204,1504261105521393678),(205,842273745968218226),(206,8634112154473641828406),(208,1139528917520367730),(210,62871116281949231200190600),(211,1135039057157251152),(212,71031291678273249297186862),(220,9298212981920887390323),(223,11879669806),(225,11476983854),(226,11476787246),(233,13577348635934796931113),(236,66524144861216),(242,413),(243,1139547609419292786),(244,14698094737),(245,4026990624),(246,1121499123901980838),(248,8523364138790316728434),(253,4612231017211802509372),(259,623997044287575753677247668339),(260,34456636623030742931537938),(262,4026990640),(264,102816485367922),(266,102816619585650),(267,63145794518837056316774199828863746096),(268,102816350888050),(269,66194370739048437453832234),(270,819754100241612915),(271,1657386792527724591),(273,9335174029561348718773),(277,4243233078744349106190),(278,103916131229862),(280,1135041812379811932),(281,62129386676241),(282,15705260107),(283,9298280537014675341427),(285,132503701987442),(286,202317723664401),(289,1378133375638200343),(296,102816619323506),(309,36574175475925384050245657),(311,1441184319908610073),(316,36269877760486248263516184),(317,113648177664763680334446705),(322,1121515066619011186),(323,68723436552224),(325,8338910223695779127410),(328,1121514516997619865),(354,1139539913039601778),(356,931042140053053872351306637373),(359,13873068562593222656113),(360,1139547059394945169),(367,175925887434784),(369,1441214006856851488),(370,76473561182727483963441355),(377,846779546632380530),(381,1540279456911376406),(382,4612203994514123972650),(383,309521583996839002460630941736),(384,131957099831405),(385,1139547057381580857),(393,1540278906820018198),(400,1540279456911474710),(401,1558295504352788506),(405,16711884833),(406,136903627784342),(407,1121523864993988632),(408,15533194368767754649647),(410,704545),(415,72544293987523164351414387),(420,1139531665628430507),(423,11142482000992471924750),(425,100617260679225),(426,563008783400542234),(428,76473745618639723655815282),(432,1139513521672708142),(434,463901001343385614),(436,68722698223645),(437,563016481593032760),(439,224307956056145),(443,5111781309110353287455068073639983),(444,1139531114798792861),(445,8892366592403075424370),(447,995415378645115026),(454,1121513417552896114),(455,1116992773347049504),(457,118211795902578),(458,120410819158130),(460,120410953375858),(464,69521278381151396816289907),(465,121510397894811),(466,70730241085215083955568755),(467,981901281160478835),(469,1139547610090717298),(470,9335174026812032729202),(473,432),(476,126449743486998),(477,1139542662825287794),(480,9335169526510470668403),(481,1017933926738837618),(482,136905372205213),(484,544983387359035417),(485,66528238829624),(486,139102919475354),(491,1135009370342809632),(497,16980582433),(498,1139547609016713330),(501,1121522765482557640),(504,648574974881562671),(506,8523418181985845297266),(507,16174522521),(508,8486344547652093501487),(512,9298280537015010918515),(517,842266599142613106),(520,96723215973965198516518944),(521,16979796113),(523,8154375214670621786268),(524,1080943082318782511),(527,113643639274792352479641625),(537,37783359595007339110301728),(539,131951059468320),(542,1117024661198209056),(546,103371644061172647422779414),(547,1053962721878532243),(549,416),(551,9150666053128802877545),(552,134155586650226),(554,517972787932479526),(558,134155586912370),(563,69520134538887692943245359),(564,134154512908402),(566,842271545871089778),(567,76473708666594335116320883),(571,139104933027954),(576,1121523315305283751),(577,1693419988130136120),(579,1139513520800637081),(580,1693419987324829752),(585,1693419988130267192),(587,134704335839346),(589,544997684231667760),(592,1657386792527724592),(593,12214804537),(595,6899902023371278147630),(596,824256598612434990),(599,990912328974418034),(604,134152364900398),(607,968374537145081902),(608,9664061455),(610,15906463915),(611,563012083009585200),(616,1711436585662906428),(617,9187564044321865908271),(618,8486331036855090610223),(619,69520134534365949092315183),(620,8633918497493259206703),(622,10470228001),(623,1017928977057505394),(626,8633923006042299793455),(630,9298276030116244635762),(631,100616656707630),(634,1053962721878499375),(637,842273746773524594),(638,111834272426527470155358258),(640,6899915547366313254958),(641,9335169523761758765171),(642,8043753311868605218931),(643,124259646742642),(644,69520134538887691735285807),(646,1053968764427460658),(647,981902930294153331),(648,428),(651,9003029041347177382002),(656,9298276038360434098290),(658,62126433886240),(660,842267148361449518),(661,1540357522304196690),(662,6936818029516498550830),(663,9335169523211465982067),(664,9335169523761758806131),(665,1121516718302773363),(670,9335174021861613166706),(672,1121520564580032626),(675,134705007009907),(677,9298276030114432434290),(678,1139534962821079154),(680,1139547610090455154),(681,9335169526508390031475),(684,842274297670066290),(687,1932170689885429842),(688,1099002566443196530),(689,846779546565165170),(690,842274297670320242),(692,623996741834566266351730892914),(693,9335169523759611019379),(698,626472622134709627167352127603),(703,1121511768487010418),(704,136352126910496),(706,1062978718233084019),(708,1139547609687883890),(709,544999332492271641),(715,76473708738656327737770163),(716,1139547609419415666),(717,9335174026812368273522),(722,16644489273),(728,222652312666118),(730,69521278376613707965841523),(731,13873068562588793446456),(732,891425033308082321392344514600),(734,76171477238698530349047922),(736,1892398),(737,8855486620552029077654),(740,3350817),(741,216057524879400),(742,117657945956491),(744,124255217016946),(746,103366643826827),(747,164380478373928),(749,218258695880776),(753,30790016974870),(754,130872972157180921396854798),(755,851280397144834163),(756,3547439),(757,3186995),(761,3449143),(762,842273747041992818),(764,3547447),(765,128650578813027),(768,76473192153257771737383027),(771,136355885244595),(776,3547457),(782,139101979762861),(784,9150638968851158327395),(786,3514703),(788,3449175),(789,63779392733266),(790,3514711),(792,3416411),(794,343),(795,3514715),(796,1103481976277581939),(798,8080637785666051260531),(800,846779546565034098),(801,59380809293866),(802,3449191),(803,62126165450784),(804,12766200861174300074010),(806,1657456613932204080),(808,63779392602162),(809,1925166),(810,4026925088),(811,13577938677313427013680),(812,463901001410535438),(813,6899902032168378056819),(816,1139544860908806301),(818,9335174016363585175666),(819,950359589014364275),(824,3416435),(825,3449203),(826,4169450593402606714912),(828,1540347076943732758),(832,420),(834,986407080079573106),(837,13872514559911175979064),(839,32989040082969),(840,1117010917370249273),(841,3758489632),(842,58830449360938),(848,517973337956999210),(849,8486484121854327742506),(852,7748434218219788238904),(855,131957100691503),(858,1139514622124163105),(862,136351656902713),(866,14496800913),(871,120409073909917),(935,3449209),(940,13872496542763753201752),(948,3481959),(959,1441214006924009504),(965,1396182408629731366),(969,118211527385238),(978,1139513522008596634),(988,3481903),(997,1121496924475826326),(1010,842274297670213779),(1011,3481969),(1015,1053962723422060682),(1025,32340684347767820887670790),(1026,138555109056627),(1029,1117021357562339383),(1030,13651153631026661179442),(1044,990912328639144083),(1045,3481963),(1047,3416427),(1050,116010826260627),(1060,120410617782426),(1063,14564384972),(1065,16711885004),(1069,36574175471422334782791712),(1072,14832853192),(1079,1135043461982617789),(1082,16174973137),(1095,139104597270716),(1096,136905573990569),(1097,1360149213027319846),(1098,851278746333962378),(1103,1053963273782313164),(1105,1441220603993653277),(1108,13356005721448725102666),(1115,824257699399393415),(1118,118761685926023),(1119,9298001285247925452954),(1122,9187577558973267239112),(1123,136903963369680),(1126,15906570445),(1134,9335151511563212128460),(1138,1080992019110232231),(1146,98416425255046),(1148,11806425144171730042905),(1156,124259109585010),(1159,224858516987944),(1160,15435751495),(1182,972895731106144394),(1189,37480832969660159670714408),(1191,114852565094406983399596124),(1201,1058466873409495179),(1202,534855084556336815274632355976),(1230,136901614207129),(1234,1139539913106481325),(1237,7932924198948072251536),(1243,1121523865061089449),(1252,130306826453197),(1258,139104060399804),(1261,4206335084795594637352),(1262,9335174029561080512725),(1264,1121530462131069129),(1265,13651153627726985224245),(1273,1441220608355901472),(1281,1040432681274515591),(1284,118210788794518),(1289,1121514518809747640),(1292,222104838873135),(1293,102816485294234),(1294,1139531114798727325),(1300,103366643761299),(1303,986407629500252314),(1307,1135011021960126620),(1337,1441290429693100064),(1348,1974499),(1349,9298140916629864972444),(1352,9335151511563211866284),(1358,14228791441),(1368,1974318),(1370,1139547610761617589),(1372,132505916866772),(1388,121510733488343),(1392,13208386729564038815782),(1402,968375087236792473),(1409,842273747646120104),(1412,9150404784419448447030),(1421,1058466323049701515),(1425,10403111055),(1427,101167351849095),(1429,1121515614361501830),(1438,1139513522210095258),(1439,101716906573991),(1453,747805852612901954708832616486),(1463,842273747645841542),(1472,891425031574052344718489354278),(1476,136903157612701),(1490,13208332681419566800943),(1492,1121515067961442473),(1496,139100906021032),(1511,103916399558813),(1512,108203104088588605979025455),(1516,1558374120105402394),(1519,9298212923639857995875),(1524,1139531116342124698),(1527,13355960682153648021546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563741 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11ea05fc0e502a9 0x5bc0d7826f13b6 0x20435d81cd03a2 0xf5c37980a9050e) (w 0x1da404380b1017e 0x24440f280cf0c12 0x1b8c37480530dca 0x1ac0248013001a)) (q (w 0x4c1f18064801b 0x3600680ff0092 0x1112009c2710329 0xeaa024c5110c5a) (w 0xa3400640538196 0xd1415d894a80cb 0x1a8406982bf0d2a 0x1b5c3998167024a))) (q (q (w 0x1824380872b0e7a 0x1ae067876903ca 0x10d45f484c50b2d 0x37416680fd06f2) (w 0xbf43a14081801a 0x202c34540878e5e 0x1bfc39b8739089e 0x1bca058c1e50cfe)) (q (w 0x21c39e40bf85fa 0x7ec0698706810f 0x129c33387ee818f 0x32e0068a1b0556) (w 0x3206cc4610e61 0x83c00640e58416 0x40e108800c81f3 0x32088c2c70019)))) (q (q (q (w 0x62400641158302 0x46e0c3800c822f 0x32095c46d0019 0x37c00640e181c2) (w 0x37606e800c81bf 0x32096c2a10019 0xa8c0064133853a 0x52e153800c828b)) (q (w 0x320a6c2a90019 0xb34006414f854a 0x57e155800c82b7 0x320b3c0650409) (w 0x44006416b842a 0x5b60c2800c8023 0x320b7c2190019 0xa6c00641738426))) (q (q (w 0x5e6165800c82ef 0x320c0c29f0019 0x137c00641858fca 0x6262ea800c830f) (w 0x320c7c4fb0019 0x119c006419592c6 0x6ae4d2800c8347 0x320d6c8290019)) (q (w 0x14f400641b78816 0x706514800c837b 0x320e3c5410019 0x19412141c9894e) (w 0x77655a800c839f 0x320efca1d0019 0x2c6c00641e39606 0x7d62b0800c83df))))) (q (q (q (q (w 0x320bac06502e9 0x159400641f98ac6 0x7fe2b4800c83fb 0x32101c06516b5) (w 0x2cf400642058afe 0x83e5e7800c8417 0x32108c4170019 0xfe4006421389ae)) (q (w 0x8662de800c842b 0x320c6c18d0019 0x14400641f183e2 0x50e0a1800c80a3) (w 0x32110c8bf0019 0x17d4006422589b2 0x8a6223800c844f 0x32117c4e50019))) (q (q (w 0x13d400642398c82 0x8ee11d800c8483 0x32121c5010019 0x18740064245867e) (w 0x39e073800c8493 0x32126cbb10019 0x4dc0064035806a 0x7b60f6800c826f)) (q (w 0x3200ec01d0019 0xd64006415782ae 0x66e0cd800c84a7 0x3212ac65b0019) (w 0x64006401f803e 0x116022800c8033 0x3212bc6cf0019 0x142400642638d6a)))) (q (q (q (w 0x9be330800c84db 0x320d4c1a90019 0xd8400642738516 0x306060800c84fb) (w 0x32143c5590019 0x14a4006428b86ee 0xa3e296800c851b 0x32149c3f50019)) (q (w 0x8c006429596de 0xa5e243800c8047 0x3203bc0770019 0x94400640fd81fa) (w 0xa66179800c84a3 0x822006c7a50019 0x194052420980ca 0x3f421a834880cb))) (q (q (w 0x4ac08540a582b6 0x5dc54840fd851a 0x1622085c4770aa2 0x1baa14dc133082a) (w 0xab437686f30866 0x13bc0f6429d8296 0x81c0f6429f8502 0x4f400f809a8543)) (q (w 0x147200fc009033e 0x6760ce87071612 0x1cc2151c6210e5d 0xa96151853717be) (w 0x15d2153c2ad0289 0x1b9a07cc17701f2 0xaa637586e917de 0xaae067882b02ca)))))) (q (q (q (q (q (w 0x31e06380d30e01 0x31c157c2ad0295 0x5dc43784b88563 0xad60ec86e08567) (w 0x51415bc6391521 0x277402e41c18382 0x8c146405d87b2 0x2940ef42b98022)) (q (w 0x2ac4008810a814b 0x6e251801a8217 0x46c146839b0fdd 0xafe32980ca8577) (w 0x140a163c1c90576 0xb2e2168601119a 0x2ac405880d3010d 0xf7c15682cb033a))) (q (q (w 0x18b4339852b029e 0xe1404b83970c12 0x1fbc0f285110d02 0x7240b2811b051a) (w 0x67615f82c70dca 0xafe216846f0839 0x7cc10d880d01b1 0x21c06382ad029e)) (q (w 0x19cc0f286090162 0xe4415f8ab10d02 0x46c3f783a5070a 0x674002825502ca) (w 0xe5420d40878392 0x7bc0d440c78852 0x2b6445e84ed08d6 0x31c1cc84af079a)))) (q (q (q (w 0x3f60b680fc81b3 0x6343038ab111b9 0x178a0c6c42d079a 0x95c08686bd00e6) (w 0x7cc06c81470dc2 0x57c0db8009031a 0xa3c329846b01fa 0x1bc21e418d810e)) (q (w 0x6dc0048ab1031a 0x21c329846b01fa 0x14441ef855e831b 0x107419e834d08a6) (w 0x6763f78385085a 0x40620e810108a5 0x1e20d4c86f08a1 0x19c019843d153a))) (q (q (w 0x404217842b10c2 0x1444316852b07be 0x1fbc1c286e5018e 0x7140df81430006) (w 0x440ce8ab10566 0xc06c86e5018e 0xce0438653031a 0x2ac42c782e50839)) (q (w 0x7a41c74079885a 0x52c1568ab1087a 0x5dc2ba40338066 0x104418182de810f) (w 0x18240a782ad018f 0x1bb407c814383ca 0x44329828d1562 0x340a1806a81f3))))) (q (q (q (q (w 0x179c15b400d8af2 0x3e40028ab1001a 0x3600881650ca6 0x1ae37480bf0dd5) (w 0x1c7439382fd0e3d 0x1a8c5f7809c817f 0x59437680bf0162 0x194c067882b001a)) (q (w 0x2c2006cab10066 0x1824063409d8562 0x52c37682ad03ca 0x794304809d001a) (w 0x2ac400686f10ca6 0x104c0148020801b 0x128c37681eb0592 0x198c37486f1087a))) (q (q (w 0x3401981e50cfe 0x8615a86f0801b 0x190a04ec1770351 0x1bac37986e70602) (w 0x594019800d0163 0x52a006cab10236 0x1bb2006c00d0b02 0x162c151403380d6)) (q (w 0x1b841f7851d0d76 0x2724466838507be 0x165429a824502fa 0x1a04339842d1522) (w 0x440b28ab10066 0xaa408d800d0302 0x59408d80cf1056 0x6e00d86f080d7)))) (q (q (q (w 0x1ac13e85810381 0x79433f801b0ca6 0x9ec376401b9562 0x19fc44785350de2) (w 0x128c539406b83ca 0xecc308806b0de2 0x1ae00680dd0302 0x165424b89c9113d)) (q (w 0x38406e8895111e 0x128c09740bf885a 0xab437486f10dda 0x2fe21680bf028a) (w 0x1bcc36582c303d5 0x1ac05f86f10946 0x3400d865301ba 0x6a40a2406b9562))) (q (q (w 0x117429a82ce817f 0x1b9c11a8323070a 0x11ac00d8ab10dda 0x79433f85110c6e) (w 0x194c00680d100d6 0x3fc06d8130801b 0x20ac154401b800e 0x37400b406b819e)) (q (w 0x56c0318106818f 0xc2031c0ff052e 0x6637486f10032 0x3455881e50cc6) (w 0xa6c1d5400d8ca6 0xfb434240318aa2 0x1b9206dc0a100e6 0x3e61ef83ed0a56))))))) (q (q (q (q (q (q (w 0x3e4080842d0065 0x1fbc065838502ca 0x3432985110c5a 0x2332065cab10392) (w 0x46e12284c50a66 0x60408d89d50065 0x34065865302ca 0x1ec09a80088237)) (q (w 0x7041568111023a 0x194c07080df04fa 0x5d203dc11b0196 0x22a413081db0086) (w 0x17ec17188a306d2 0xcc37686f30d96 0x1ec37486e10dd6 0x112c1d9882f0c22))) (q (q (w 0x2ac406580dd0ca6 0x143c1d080e28087 0x32e466824480f7 0x10c08dc6530555) (w 0x25c19684fc825f 0x9540af81f3011e 0x112c338800d025e 0x2312047c0430ca6)) (q (w 0x143c071807b076a 0xc54282407b87da 0xfac46382eb0802 0x6e404bc3ed00f6) (w 0x474121893c825f 0x7741d3821d1426 0x32c4ee808d07d6 0x9f41f6805d00f6)))) (q (q (q (w 0x1ee32486e480bb 0x112c318800d00ba 0x23c06880430ca6 0x17404b807a80bb) (w 0x112c318808f01a2 0x2ac4021800d0ca6 0x11dc01880788087 0x2782018c0890ca6)) (q (w 0xd340738383092e 0x2ac420d841d0202 0x51c147405d8ca6 0x1fbc001816d009e) (w 0xc6c2b784970842 0x17421788610442 0x5740e38653153a 0xb2001c0310112))) (q (q (w 0x3f40df811d00ce 0xb6044801102da 0xb4c51b802f0349 0x884016814b028e) (w 0x1bc038812a805b 0x472016c221005a 0xa74008899d1752 0x10ac430802d0226)) (q (w 0xc229845b085e 0x71c3298ab10ab6 0x3402180890062 0xe1431a80f88007) (w 0x3400188531092 0x2a740d386ea8007 0x1172016c45306da 0xb421184150462))))) (q (q (q (q (w 0x2240ae86531562 0xc00680430062 0x1b9406d83b88007 0xc1ef83ed07fe) (w 0xdfa001c00d0086 0xeac1dd813f036e 0x2243298ab10216 0xab40b2814a805b)) (q (w 0x1bb437984330162 0x2ac42ad802d0dd6 0x3402186530006 0xffc0b086e4805b) (w 0x4fa017c3df07da 0xc61d583bb06fe 0x1b2c331810f0191 0x1bcc266835503ca))) (q (q (w 0xc437586e70dda 0xbc01680d10ba2 0x2ac432980890006 0x6a001c00d0086) (w 0x3fc22b84290ca6 0x6c1ff84dc8037 0x26200dc0ff04ae 0x1bac37984c705b2)) (q (w 0x116c1b683e30dda 0x2ac407f84570846 0xb600680030ca6 0xf7c1ff80730091) (w 0xcd4006802d0036 0x1f2016c003000e 0x145a017c0ff04ae 0x115c21185070462)))) (q (q (q (w 0xbc00380fb01fe 0x41a017c6530112 0xba018c4dd021e 0xc558802d0656) (w 0x2bd435d4003801a 0xab40f5825f04ee 0x93c103400d829a 0xbe0f1815e805b)) (q (w 0x7cc29182a50ca1 0xafc3f784bf070a 0x19cc077816d0576 0x10e00180d90d02) (w 0x13bc18b820f12c9 0xfbc504825b060a 0x9dc35d80610166 0x52c15681eb04be))) (q (q (w 0x1c07780430de2 0x12a420140438006 0xba40bb80fd0093 0xcf41d885950a62) (w 0x10b420e8101098a 0x1fbc021846b0006 0x7ec358405d82da 0x2f40f482790d72)) (q (w 0x5e12b801680cf 0x8a441a815704b9 0x44001828d052a 0x1be329816d0fde) (w 0x1bc00283a50431 0x11ac001816d00ba 0x1e2002c6530086 0x1b02021c3cd0c0e)))))) (q (q (q (q (q (w 0x78403386c903f6 0x9d413b827103b6 0x5a02ec1eb0caa 0xab4021805d01fe) (w 0x89c378814b02be 0x1bb4329823f000a 0x21c0b540058006 0xd4c0f5401781ca)) (q (w 0x2e403582728087 0x5c105811d09de 0x14329800308d6 0x5e0b6801102ca) (w 0x1760b286530065 0x242404e4067802e 0xc033816b0472 0x5e00b865308d6))) (q (q (w 0xaa2033c13d0011 0x195413881db02ea 0xab4067882b03d6 0x1be329801880d7) (w 0x96c593803911e9 0x97c0e5809b00d6 0x13bc03781eb0caa 0x57c15681e30292)) (q (w 0x1437680450296 0x89c0f286630de2 0xe63298003002e 0x1aec03080b30b69) (w 0x7aa030c25f04ee 0x340b98061055e 0x6e411386f1000e 0x1400b82270072)))) (q (q (q (w 0xca002c0030ca6 0xae408e82510232 0xa7c32981650022 0x170c11b400d8006) (w 0x26a00bc3ed01de 0x18f41d2804f005a 0x78c022819f002e 0x52c0af8173003a)) (q (w 0xba00bc227053e 0x89c00b812f008a 0xc002829f001a 0x2332002cab10ca6) (w 0x12fc17482ed0092 0x37c4ea828d09d6 0x4b400886530006 0x46c008c0050302))) (q (q (w 0x9cc0e180b8802f 0x11ac0018011002e 0x14096816d0ca6 0x2200bc05d0023) (w 0x4400b82190ba2 0x5b4329846b0006 0x22008cab1000a 0xab416f825f0126)) (q (w 0xecc3088011028a 0x1407080df0006 0x3940998574802f 0x13bc0378042803b) (w 0x5141568111023a 0x140f28663003a 0xc02286530022 0x7f412f85b6803b))))) (q (q (q (q (w 0x472016c1e50cfe 0x153429a802d09de 0x11400e816b08a2 0x194c00186ed08d6) (w 0x140638016803b 0xb7c34881b8802f 0x4415383b30c22 0xc329801d002e)) (q (w 0x194c0f286630032 0x66402850c802f 0x74329801703e6 0x5ac48480be802f) (w 0x11ac001801d002e 0x472008c0110ca6 0x5e02281450222 0x34008cab10021))) (q (q (w 0x5e14f8016801b 0xb4c591819f0135 0x384033822d04ba 0x1409780dd01be) (w 0xc008800d002e 0x5e00681450ca6 0x2a2a00ec01f03f1 0xfb414880b50226)) (q (w 0xb4c00e80e704e6 0x154448480770ba2 0x11ac00b81f9038e 0xc00880050ca6) (w 0x3ac21b4017801a 0x34070801b052a 0xa84127825f000a 0x5ac14f81e3008a)))) (q (q (q (w 0x4bc00b80030022 0x5c0b581e3008a 0xc008829f0ca6 0x2f62001c5c11562) (w 0x1bcc37386cb084a 0x22442558a2e800b 0x360d685470ae2 0x80a008c3310d01)) (q (w 0x91a00bc1930bae 0xb7a00dc1f704c2 0x15ac15686550026 0x1a8434a84cb068a) (w 0x4e0f286090af2 0x124c241830f0081 0x9a4304867f01a6 0x5440b480ac803b))) (q (q (w 0x224a00fc65906ca 0x14943bf8265002e 0x99c197401783ae 0x16a016c69304be) (w 0x35c189402f887e 0x6c00b809e8067 0x1a0430487b90be6 0x4a425981e5019e)) (q (w 0xe637080030dd2 0x49428f82011005 0x278c1b2801f0a6e 0x115418586810ce6) (w 0x33c3b48bd10252 0x128c00a824a8083 0x278c2f9801f0082 0x115418586810ce6)))))))) (q (q (q (q (q (q (q (w 0x33c3b48bd10252 0x6c401680208083 0x24441b186e5097a 0x17ec41584ff0082) (w 0x1da45e8848b0de6 0x4a43758455019e 0xd8c32c402d8dd2 0xb437681d71152)) (q (w 0x17ec379812908aa 0x33c41586e90dd6 0x1152016c0030072 0x54c082403f807e) (w 0x3c0d881d90d26 0x1a043228bd10ce6 0x4a400d803f02d2 0x16c2007c3b30bf2))) (q (q (w 0x1e2c1258201002a 0x75c50c801f04d2 0x17a400d800f0376 0xfc0b883b30bf2) (w 0x1a043228bd10616 0x1bac2fd812908aa 0xc01685790dd2 0x1a9a007c6e10072)) (q (w 0x23e404186bb0826 0x79433186090006 0x144431283b30bd2 0x3a00ac6ed0dd6) (w 0x56370801509e6 0x6e19c81170b09 0x5600784f70029 0x1fa00fc4f7001d)))) (q (q (q (w 0x3c23886ed0602 0x54379801f0006 0x3e370800f09e6 0x7b200ac08103bd) (w 0x52a00fc2810272 0x654070801b0b1a 0x12ac472401b822e 0xb614089b703da)) (q (w 0x14bc54e89ab0f25 0x114c22b80e30722 0x5600a804d085a 0x136c0d582110b09) (w 0x53a01cc11502f2 0x37c10a8091001a 0x47400482950502 0x46405280390046))) (q (q (w 0xaa006c01b0006 0x9ac48886bb01ea 0x1bc400a848d0dca 0x75c27b86e9001a) (w 0x36001800f0dda 0xb41ef83ed02f5 0x65c3788119023a 0x79432385250cc6)) (q (w 0xc2bc8045001a 0x1ba4376800f0966 0x13041a7400d89ee 0xc0f6810f023e) (w 0xdb41ef845a802b 0x64424d8759021a 0x97c00a86f1100a 0x191c36585e90cfe))))) (q (q (q (q (w 0x1bcc1b483b303ca 0x1ba437681d7001a 0x36001800f09ee 0x191c29286630095) (w 0x444111401b83ca 0x1bca015c045023a 0x7e00f802b0036 0x75c00686eb0ab6)) (q (w 0x3c23880030dda 0x243c093880c8057 0x1bcc0f9894f098e 0x1a9c00484130312) (w 0xab404181851406 0x19cc12f819104ea 0x17a431286630d1a 0x79434086470a4a))) (q (q (w 0xac37883b30a22 0x3c0eb800d0dd6 0x3435780030dda 0xae279800d8006) (w 0x172c0f6864b0b71 0xb0415e825f0276 0x19142ad86550d26 0x13c400640398d02)) (q (w 0x6c40d9803e8083 0x10e0228154807f 0x1fbc210805502bd 0x1b9c203822a808b) (w 0xe1437580d1008a 0x228c12f84d48093 0x37400486cb026e 0x116120804501c2)))) (q (q (q (w 0x124022810f0009 0x143431581f3070a 0xecc30885110c6e 0x1bcc01c81d50d4e) (w 0xac37485fb0086 0xc00684ff09e2 0x15f40f54005801e 0x6bc0f686a104be)) (q (w 0x172c3258b81023e 0x1a04322855b0a76 0x12601c81d1039a 0xe140d880450551) (w 0x1434315800503e6 0x10c37980390092 0xecc2258611105e 0x13fc27886eb0bf6))) (q (q (w 0x1ba4001800f001a 0x10b444f40058056 0x1ba42fd862b070a 0x1aec00586e48073) (w 0x1a9c209803b085a 0x10400686f103aa 0x223a005c003000a 0x14d40058655055a)) (q (w 0x1401583c10072 0x114a005c00d0082 0x108c1b684cb0a62 0x8d41158199096e) (w 0x1bac002800b0dce 0x20bc28886250bf6 0xac37480410896 0x15740da8ae08017)))))) (q (q (q (q (q (w 0x7cc072850d0026 0x1a4c1568553045e 0x1bcc005803f0caa 0x14378800f001a) (w 0x1a0432285fb0dd6 0xac37480030082 0x59c2f581828017 0x27cc00c862b010a)) (q (w 0x184400585790a6e 0x1bc402083b30bf6 0xc01586e9000a 0x1b12002c00f047e) (w 0xa0c0f6400b87be 0x3e27b8062801b 0x43c00a8283020d 0xbc13740138dda))) (q (q (w 0xdac24186f30a6a 0x3ca00ac1e50cfe 0x3b200cc4dd01ea 0x2e24260864d06da) (w 0x75c07f8019021e 0xecc2f485110c4a 0xc37681e50cc6 0x109c10b402b800a)) (q (w 0x1bcc40282c309a2 0x137407986cb0826 0x198c1d9861103ae 0x1400181e50d1a) (w 0x64420f402f8de2 0x128201cc6f10d76 0x171c2ed836f099e 0x73c190403b8b92)))) (q (q (q (w 0xf841c3836b0ca2 0x18b42e285eb0076 0xee0f286630a22 0x1a41b980ed0479) (w 0xe405e803b0212 0x3a400786f3100a 0xac37880cd005e 0x17a4288862503ae)) (q (w 0x79433f86630766 0x1419a80030dda 0x4c20c86e0801f 0x4e0018019021e) (w 0x1bcc402803b0211 0x8cc017841301d2 0x123406680bd0c9a 0x75c00986f10186))) (q (q (w 0x79433183b30bd2 0x1419a80030dda 0x52007c00f0dd2 0xfdc3788191008e) (w 0x3fc0078019078a 0xca002c005066a 0x2ec109400f85ea 0x30412880570046)) (q (w 0x4e002800309ee 0x81426183a30299 0x93414485910206 0x11dc2cc81e7027e) (w 0x9c4294015875a 0x4c2cd8057002a 0x16da009c00508ee 0x13dc42780270a6a))))) (q (q (q (q (w 0x1c3bf860d0e9e 0x56c08940158006 0xe4c2658a9d0b2a 0x115c1b680e3043e) (w 0x183c3f3801508a6 0x1416280290efe 0x4c35e84f7000e 0x1bc200ac09f0006)) (q (w 0x11c37686e910b6 0x50416840198d7a 0x1403e810704c6 0x8c27880188047) (w 0xc27b80150dca 0x9bc02f40158026 0xf7c29a845708a6 0x1bc424684890926))) (q (q (w 0x1dfc306874f0dd2 0xa40c880230006 0x5ac16281a10dda 0x5400284f109ee) (w 0x64442d40158026 0x1ba437280470de2 0x13dc01180150dda 0x4e001801309e2)) (q (w 0x1b8200ac6470005 0x19200cc6bb04ce 0x9e3498023839a 0x1b8437486f30252) (w 0x13dc0018013000a 0x2c17d40138032 0xbd412585f70c5a 0x35435e86e90252)))) (q (q (q (w 0x1f4370810700e6 0x4c07f8007066a 0x2e002800309ee 0x2caa009c015013d) (w 0x9b4143802d04a2 0x4c12f81910346 0x2c27884f70006 0x30c376400b800a)) (q (w 0x1f408380d50dd2 0x13c400580ff066a 0x92a005c00509ee 0x4409482090146) (w 0x1bb40e684f30dd2 0x191c349868f0bf2 0xc00283b30316 0x4637086bb04ce))) (q (q (w 0x7cc31686790d51 0x1bc402383c90a22 0x1f4083807301aa 0x4407f8007066a) (w 0x1435d86e104ce 0x94c1e9856e8023 0xf9423b846b0526 0x140b581a1037a)) (q (w 0x97c15682988027 0x63c45b8212802b 0x213c1e985210492 0xdfc43a837b118e) (w 0x8ec0c383c31212 0xc12884f31512 0x191a00cc00502d6 0x5ac009802b8d22))))))) (q (q (q (q (q (w 0x1c00280190dda 0xab433a40138006 0x24463805106da 0x1abc03a81f10052) (w 0x1bcc26681d704a2 0x6437686eb0026 0xac0018007000a 0xc00380190dda)) (q (w 0x2c008800502d6 0x66c2e68224800f 0x26002816b0006 0x1abc0eb8471003d) (w 0x156c37580030dda 0x18b41ef80f08027 0x14441c284151572 0x24440c3890904e6))) (q (q (w 0xc400984f31512 0x44004800502d6 0x2600386e50016 0x11ac19080a10525) (w 0x18b423481f5070a 0x11c1e585110a6a 0x1b9400486f10322 0x2c008816b000e)) (q (w 0x8c15a4007800a 0x2637080050006 0x562005c00f0005 0x79c332824d09b6) (w 0xffc0038005050a 0x1a9c0ea8021000e 0x3e00180070826 0x1bb425280371571)))) (q (q (q (w 0xffc00b838d0aee 0x1ee412f85a504c2 0x79406780270c12 0x1ba4094800f0de6) (w 0x1400186e109ee 0x1a4a007c4b3000e 0x460eb8655002a 0xc00784f10dda)) (q (w 0x29c000400f800a 0xc0058ba500da 0x224c32c803d000a 0xc094833503ae) (w 0x18a432287b9013e 0x12cc34080cf0be6 0x13dc374800f0dc2 0x2e05580068003))) (q (q (w 0x63c12c8025167d 0x1dc08b81150016 0x4003800502d6 0x6002800f00fa) (w 0x15440b7809500a5 0x3da005c007000a 0x734417801d0afa 0x191c0908129035e)) (q (w 0xad40b1844b03ca 0x1b8400186f30012 0x437586f10b4a 0x243c02c81228013) (w 0x9fc0ff400f85fe 0x4e0038005006a 0x1c00283ff0115 0x1c00280b6802b))))) (q (q (q (q (w 0x5c216800a802f 0x754010801508d6 0x1c00184130d4e 0x6c376400b8002) (w 0x7542ad847109e6 0xc00380f50d4e 0x541f886e8802b 0x2407a86a703aa)) (q (w 0x2c37086eb0de6 0x2600080070006 0x12340e9800f0419 0x195c5c486f10b4a) (w 0x131c417866306da 0xc040eb844b03ca 0xa5c37586f30dda 0x2407f807d07ee))) (q (q (w 0x400380050006 0x134c24086ae8013 0xa0c006817f015e 0x1c00183ff0f96) (w 0x8e2005c00502d6 0xa006c0dd041e 0x2c2007c0050022 0x1dc0098165001a)) (q (w 0x3c07f807d052e 0x1400384f30dda 0x1792006c0010012 0x8ec29081d5018a) (w 0x6435384c104e6 0x3c37680a910ea 0xecc0b58909000e 0xa2a007c003000a)))) (q (w 0x3fc03e82970a96 0x2c006846b001e 0xc000800902d6 0x7000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h79 h95 h96 h97 h103 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2563741 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1251,Z2269,Z3593⟩,⟨(R u1 Z423 1),Z1429,(R u119 Z2627 119),Z3860⟩,⟨Z788,Z1792,Z2872,Z4046⟩,⟨Z1058,(R u112 Z2057 112),(R Z3199 u61 61),Z1058⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3682⟩,⟨Z512,Z1490,Z2681,Z3885⟩,⟨Z922,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),Z4129⟩,⟨(R u82 Z1114 82),(R Z2111 u97 97),(R u63 Z3266 63),(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1343,Z2374,Z3774⟩,⟨Z585,(R u32 Z1515 32),(R u119 Z2730 119),Z3935⟩,⟨Z963,(R u34 Z1906 34),(R Z2989 u50 50),Z4166⟩,⟨(R u119 Z1162 119),(R u98 Z2163 98),Z3341,(R u119 Z1162 119)⟩⟩,⟨⟨Z281,(R u32 Z1395 32),Z2499,Z3823⟩,⟨Z664,(R u32 (R Z1630 u31 31) 32),Z2794,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u82 Z1010 82),(R u39 Z1969 39),(R Z3093 u59 59),(R u82 Z1010 82)⟩,⟨(R u32 Z1202 32),Z2226,Z3536,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1260 u17 17),(R Z2297 u61 61),Z3614⟩,⟨(R u65 Z437 65),(R Z1441 u96 96),(R Z2644 u123 123),Z3866⟩,⟨(R (R Z799 u15 15) u48 48),(R u34 Z1800 34),(R Z2884 u55 55),Z4055⟩,⟨Z1069,Z2070,Z3221,Z1069⟩⟩,⟨⟨Z158,(R u18 Z1303 18),(R u112 Z2356 112),Z3719⟩,⟨Z532,(R Z1498 u125 125),Z2692,Z3900⟩,⟨Z935,(R u39 Z1855 39),Z2948,Z4153⟩,⟨(R u82 Z1121 82),(R u34 Z2122 34),(R u63 (R u32 Z3273 32) 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1364 u31 31) u59 59),(R u63 (R u39 Z2399 39) 63),Z3792⟩,⟨Z613,Z1534,(R Z2751 u125 125),Z3939⟩,⟨Z970,(R u34 Z1917 34),Z2995,Z970⟩,⟨(R Z1176 u95 95),(R Z2191 u59 59),Z3475,(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 Z310 39),(R u32 Z1401 32),Z2525,Z3829⟩,⟨Z671,(R u98 Z1735 98),(R Z2801 u114 114),(R (R Z3975 u15 15) u79 79)⟩,⟨Z1027,(R (R u39 Z1983 39) u55 55),Z3112,Z1027⟩,⟨Z1218,Z2252,Z3543,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1268,(R Z2302 u61 61),Z3619⟩,⟨(R u65 Z447 65),Z1455,Z2654,Z3875⟩,⟨(R u112 Z821 112),(R u98 Z1826 98),Z2897,Z4062⟩,⟨(R u18 Z1077 18),Z2091,(R (R Z3225 u125 125) u128 128),(R u18 Z1077 18)⟩⟩,⟨⟨Z175,(R u82 Z1323 82),Z2361,Z3735⟩,⟨Z547,(R u32 Z1502 32),(R Z2699 u114 114),Z3913⟩,⟨(R Z941 u17 17),(R Z1877 u33 33),(R (R Z2961 u123 123) u125 125),Z4157⟩,⟨Z1132,(R u98 Z2145 98),Z3325,Z1132⟩⟩,⟨⟨(R u65 Z237 65),Z1370,(R u112 Z2479 112),Z3801⟩,⟨Z618,(R Z1547 u96 96),Z2768,Z3951⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z3004,(R u18 Z983 18)⟩,⟨(R u32 Z1187 32),Z2198,Z3493,(R u32 Z1187 32)⟩⟩,⟨⟨Z332,(R u32 Z1407 32),Z2594,Z3835⟩,⟨Z707,Z1746,(R u127 (R u119 Z2834 119) 127),(R (R Z3979 u15 15) u79 79)⟩,⟨Z1039,(R u39 Z2017 39),(R (R Z3119 u123 123) u128 128),Z1039⟩,⟨(R Z1230 u96 96),Z2257,Z3574,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1280,(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),(R Z2670 u50 50),Z3881⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2922,Z4119⟩,⟨(R u82 Z1103 82),Z2102,(R Z3229 u128 128),(R u82 Z1103 82)⟩⟩,⟨⟨Z194,(R u82 Z1331 82),(R u112 Z2368 112),Z3741⟩,⟨(R Z559 u79 79),Z1510,(R (R Z2722 u55 55) u61 61),Z3917⟩,⟨Z952,Z1898,Z2969,Z4161⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2154 98),Z3333,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z249,(R (R Z1390 u95 95) u123 123),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3809⟩,⟨Z652,(R u32 Z1620 32),Z2787,Z3958⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R Z3017 u114 114),(R u82 Z999 82)⟩,⟨Z1192,(R (R Z2219 u111 111) u123 123),Z3506,Z1192⟩⟩,⟨⟨Z402,Z1418,(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨Z721,Z1766,(R u127 (R u119 Z2847 119) 127),Z4034⟩,⟨(R Z1048 u17 17),Z2053,Z3177,(R Z1048 u17 17)⟩,⟨Z1242,Z2265,Z3579,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1254,Z2273,Z3595⟩,⟨(R u1 Z424 1),Z1430,Z2630,Z3861⟩,⟨(R u32 Z789 32),(R (R Z1794 u97 97) u103 103),(R Z2880 u55 55),Z4047⟩,⟨Z1059,(R Z2060 u103 103),(R Z3200 u61 61),Z1059⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1293 18),Z2329,Z3684⟩,⟨Z515,(R (R Z1495 u95 95) u125 125),Z2682,Z3886⟩,⟨Z924,Z1850,(R (R Z2938 u59 59) u61 61),Z4130⟩,⟨(R u82 Z1115 82),(R Z2112 u97 97),(R u63 (R u32 Z3268 32) 63),(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1344,Z2380,Z3784⟩,⟨Z597,(R u32 Z1516 32),Z2733,Z3936⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),(R Z2991 u50 50),Z4167⟩,⟨(R u119 Z1168 119),Z2170,Z3399,(R u119 Z1168 119)⟩⟩,⟨⟨Z287,Z1398,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3826⟩,⟨(R Z665 u79 79),(R u32 (R Z1631 u31 31) 32),Z2795,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u82 Z1011 82),(R u39 Z1971 39),(R Z3094 u59 59),(R u82 Z1011 82)⟩,⟨Z1211,Z2231,Z3538,Z1211⟩⟩⟩,⟨⟨⟨Z88,Z1262,Z2298,Z3615⟩,⟨(R u65 Z440 65),(R Z1446 u96 96),Z2647,Z3868⟩,⟨Z814,(R u34 Z1802 34),(R u119 Z2888 119),Z4059⟩,⟨(R Z1070 u81 81),Z2074,Z3222,(R Z1070 u81 81)⟩⟩,⟨⟨Z172,(R u82 Z1316 82),(R u112 Z2357 112),Z3721⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),Z2693,Z3901⟩,⟨Z936,(R u39 Z1866 39),Z2958,Z4154⟩,⟨Z1126,(R u34 Z2125 34),Z3317,Z1126⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1366 u31 31) u59 59),(R u112 Z2472 112),Z3794⟩,⟨Z615,Z1535,Z2753,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z2997,(R u18 Z971 18)⟩,⟨Z1182,(R Z2193 u59 59),Z3488,Z1182⟩⟩,⟨⟨(R u39 Z316 39),Z1403,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3830⟩,⟨Z700,(R u98 Z1736 98),(R Z2802 u114 114),(R (R Z3976 u15 15) u79 79)⟩,⟨Z1032,(R (R u39 Z1984 39) u55 55),Z3113,Z1032⟩,⟨Z1224,(R u112 Z2254 112),Z3553,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1273,Z2307,Z3620⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),Z2656,Z3876⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1827 98),(R Z2911 u128 128),Z4063⟩,⟨(R u18 Z1081 18),Z2093,(R (R Z3226 u125 125) u128 128),(R u18 Z1081 18)⟩⟩,⟨⟨Z177,(R u82 Z1325 82),Z2363,Z3737⟩,⟨Z548,(R u32 Z1503 32),Z2700,Z3914⟩,⟨Z948,Z1886,(R (R Z2964 u123 123) u125 125),Z4158⟩,⟨Z1135,(R u98 Z2148 98),Z3327,Z1135⟩⟩,⟨⟨(R u65 Z238 65),Z1375,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3803⟩,⟨Z628,(R Z1552 u96 96),(R Z2778 u50 50),Z3955⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R Z3013 u114 114),(R u18 Z985 18)⟩,⟨Z1189,Z2200,Z3495,Z1189⟩⟩,⟨⟨Z377,(R u32 Z1411 32),Z2604,Z3837⟩,⟨Z713,(R u39 Z1752 39),(R u127 (R u119 Z2837 119) 127),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1043,(R u39 Z2021 39),(R (R Z3120 u123 123) u128 128),Z1043⟩,⟨Z1235,Z2259,Z3575,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1282 u81 81),(R (R Z2325 u111 111) u125 125),Z3641⟩,⟨Z498,Z1478,(R Z2671 u50 50),Z3882⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2932,Z4122⟩,⟨(R u82 Z1107 82),Z2103,(R u63 Z3235 63),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1332 82),(R u112 Z2369 112),Z3756⟩,⟨(R Z560 u79 79),(R u32 Z1512 32),(R (R Z2724 u55 55) u61 61),(R (R Z3919 u15 15) u79 79)⟩,⟨Z953,(R (R Z1900 u97 97) u103 103),Z2972,Z4162⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2157 98),Z3335,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z261,(R (R Z1392 u95 95) u123 123),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3810⟩,⟨Z653,(R u32 Z1623 32),Z2788,Z3959⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z3071,(R u82 Z1000 82)⟩,⟨(R u32 Z1197 32),(R (R Z2221 u111 111) u123 123),Z3517,(R u32 Z1197 32)⟩⟩,⟨⟨Z403,Z1423,(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨Z722,Z1780,(R u127 (R u119 Z2850 119) 127),Z4040⟩,⟨Z1051,(R u112 Z2054 112),Z3194,Z1051⟩,⟨Z1245,(R u112 Z2266 112),Z3582,Z1245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1256 u17 17),Z2276,Z3596⟩,⟨(R u1 Z426 1),Z1436,(R u119 Z2632 119),Z3862⟩,⟨(R u32 Z791 32),(R (R Z1795 u97 97) u103 103),(R Z2881 u55 55),Z4048⟩,⟨Z1063,Z2064,(R Z3201 u61 61),Z1063⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1297 18),Z2339,Z3686⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),Z2690,Z3896⟩,⟨Z926,Z1852,Z2946,Z4131⟩,⟨(R u82 Z1119 82),(R Z2114 u97 97),(R u63 Z3269 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1355,(R u63 Z2394 63),Z3787⟩,⟨Z598,Z1532,Z2736,Z3937⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),Z2992,(R Z966 u81 81)⟩,⟨(R u119 Z1171 119),Z2179,Z3469,(R u119 Z1171 119)⟩⟩,⟨⟨Z288,(R u32 Z1399 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3827⟩,⟨(R Z666 u79 79),(R u34 Z1719 34),Z2799,(R (R Z3970 u15 15) u79 79)⟩,⟨Z1023,(R (R u39 Z1979 39) u55 55),(R Z3096 u59 59),Z1023⟩,⟨Z1212,Z2233,Z3539,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1265,(R Z2299 u61 61),Z3616⟩,⟨(R u65 Z443 65),Z1447,Z2652,Z3873⟩,⟨(R u112 Z816 112),(R u34 Z1811 34),(R u119 Z2889 119),Z4060⟩,⟨(R Z1072 u81 81),Z2076,Z3223,(R Z1072 u81 81)⟩⟩,⟨⟨Z173,(R u82 Z1319 82),(R u112 Z2358 112),Z3722⟩,⟨Z542,Z1500,(R Z2696 u114 114),Z3902⟩,⟨Z937,(R u39 Z1867 39),(R (R Z2959 u123 123) u125 125),Z4155⟩,⟨Z1129,(R u34 Z2128 34),Z3318,Z1129⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1367 u31 31) u59 59),(R u112 Z2474 112),Z3799⟩,⟨Z616,Z1536,Z2755,Z3944⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),Z2998,(R u18 Z972 18)⟩,⟨(R u32 Z1184 32),(R Z2195 u59 59),Z3489,(R u32 Z1184 32)⟩⟩,⟨⟨(R u39 Z319 39),Z1404,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3832⟩,⟨Z701,(R u98 Z1739 98),(R Z2804 u114 114),(R (R Z3977 u15 15) u79 79)⟩,⟨Z1037,Z2011,Z3117,Z1037⟩,⟨Z1227,(R u112 Z2255 112),Z3559,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1274,Z2309,Z3632⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),Z2664,Z3879⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1828 98),Z2912,Z4064⟩,⟨(R u18 Z1089 18),Z2096,(R (R Z3227 u125 125) u128 128),(R u18 Z1089 18)⟩⟩,⟨⟨Z185,(R u82 Z1328 82),Z2365,Z3738⟩,⟨Z554,(R u32 Z1504 32),Z2710,Z3915⟩,⟨Z949,Z1887,Z2965,Z4159⟩,⟨Z1141,(R u98 Z2151 98),Z3328,Z1141⟩⟩,⟨⟨(R u65 Z239 65),Z1381,(R u112 (R Z2483 u111 111) 112),Z3805⟩,⟨Z650,(R u32 Z1617 32),(R Z2779 u50 50),Z3956⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R Z3015 u114 114),(R u82 Z997 82)⟩,⟨(R u32 Z1190 32),(R (R Z2217 u111 111) u123 123),Z3496,(R u32 Z1190 32)⟩⟩,⟨⟨Z378,(R u32 Z1412 32),(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨Z719,(R u39 Z1763 39),(R u127 (R u119 Z2841 119) 127),Z4030⟩,⟨(R Z1044 u17 17),(R u112 Z2051 112),(R Z3121 u123 123),(R Z1044 u17 17)⟩,⟨Z1236,(R u112 Z2261 112),Z3577,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1285 u81 81),(R (R Z2326 u111 111) u125 125),Z3668⟩,⟨(R Z509 u66 66),Z1479,(R Z2673 u50 50),Z3883⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1838 98),(R (R Z2933 u59 59) u61 61),Z4127⟩,⟨(R u82 Z1109 82),Z2106,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1334 82),(R u112 Z2370 112),Z3763⟩,⟨Z565,(R u32 Z1513 32),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨Z960,(R (R Z1901 u97 97) u103 103),Z2977,Z4163⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2158 98),Z3337,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z275,(R (R Z1393 u95 95) u123 123),(R (R u112 Z2487 112) u128 128),Z3813⟩,⟨Z654,(R u32 (R Z1628 u31 31) 32),Z2789,Z3960⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),Z3086,(R u82 Z1007 82)⟩,⟨Z1198,(R (R Z2222 u111 111) u123 123),Z3521,Z1198⟩⟩,⟨⟨Z404,Z1424,(R u119 Z2621 119),Z3854⟩,⟨Z723,Z1781,(R u119 (R Z2855 u103 103) 119),Z4044⟩,⟨Z1052,(R u112 Z2055 112),Z3195,Z1052⟩,⟨Z1247,(R u112 Z2267 112),Z3589,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1259 u17 17),Z2283,Z3613⟩,⟨(R u65 Z434 65),Z1440,(R u119 Z2633 119),Z3864⟩,⟨(R u32 Z794 32),Z1799,(R Z2883 u55 55),Z4049⟩,⟨Z1064,Z2067,Z3220,Z1064⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1299 18),Z2348,Z3718⟩,⟨Z528,(R (R Z1497 u95 95) u125 125),Z2691,(R (R Z3897 u15 15) u79 79)⟩,⟨Z934,(R u39 Z1854 39),Z2947,Z4132⟩,⟨(R u82 Z1120 82),(R Z2115 u97 97),(R u63 (R u32 Z3271 32) 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1363 u31 31) u59 59),(R u63 (R u39 Z2396 39) 63),Z3789⟩,⟨Z612,Z1533,(R u119 Z2739 119),Z3938⟩,⟨(R Z967 u81 81),(R u34 Z1916 34),Z2994,(R Z967 u81 81)⟩,⟨(R u119 Z1174 119),Z2185,Z3471,(R u119 Z1174 119)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1400 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3828⟩,⟨(R Z670 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2800 u114 114),(R (R Z3971 u15 15) u79 79)⟩,⟨Z1025,(R (R u39 Z1982 39) u55 55),Z3111,Z1025⟩,⟨Z1214,(R u112 Z2250 112),Z3540,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1267,(R Z2300 u61 61),Z3617⟩,⟨(R u65 Z446 65),Z1452,Z2653,Z3874⟩,⟨(R u112 Z818 112),(R u34 Z1813 34),(R u119 Z2891 119),Z4061⟩,⟨Z1076,Z2083,(R (R Z3224 u125 125) u128 128),Z1076⟩⟩,⟨⟨Z174,(R u82 Z1322 82),(R u112 Z2359 112),Z3733⟩,⟨Z546,(R u32 Z1501 32),(R Z2697 u114 114),Z3908⟩,⟨(R Z940 u17 17),(R u39 Z1868 39),(R (R Z2960 u123 123) u125 125),Z4156⟩,⟨Z1130,(R u34 Z2134 34),Z3324,Z1130⟩⟩,⟨⟨(R u65 Z233 65),Z1369,(R u112 Z2476 112),Z3800⟩,⟨Z617,Z1546,Z2767,Z3945⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z3003,(R u18 Z981 18)⟩,⟨Z1186,(R Z2196 u59 59),Z3491,Z1186⟩⟩,⟨⟨Z329,(R u32 Z1406 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3833⟩,⟨Z705,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2805 u114 114),(R (R Z3978 u15 15) u79 79)⟩,⟨Z1038,(R u39 Z2014 39),(R (R Z3118 u123 123) u128 128),Z1038⟩,⟨(R Z1229 u96 96),(R u112 Z2256 112),Z3572,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1277,Z2311,Z3635⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),Z2665,Z3880⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2921,Z4114⟩,⟨(R u18 Z1094 18),Z2097,(R Z3228 u125 125),(R u18 Z1094 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1329 82),(R u112 Z2367 112),Z3739⟩,⟨Z558,Z1507,(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨Z951,Z1888,Z2966,Z4160⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2152 98),Z3331,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z244,(R (R Z1389 u95 95) u123 123),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3806⟩,⟨Z651,(R u32 Z1618 32),Z2781,Z3957⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R Z3016 u114 114),(R u82 Z998 82)⟩,⟨(R u32 Z1191 32),(R Z2218 u111 111),Z3498,(R u32 Z1191 32)⟩⟩,⟨⟨Z400,(R u32 Z1413 32),(R (R Z2616 u55 55) u59 59),Z3847⟩,⟨Z720,(R u39 Z1765 39),(R u127 (R u119 Z2843 119) 127),Z4032⟩,⟨(R Z1046 u17 17),(R u112 Z2052 112),(R (R Z3122 u123 123) u128 128),(R Z1046 u17 17)⟩,⟨Z1239,(R u112 Z2262 112),Z3578,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1286 u81 81),(R Z2327 u125 125),Z3680⟩,⟨(R Z510 u66 66),Z1481,Z2678,Z3884⟩,⟨Z917,(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),Z4128⟩,⟨(R u82 Z1113 82),Z2109,(R u63 Z3265 63),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1341,(R u112 Z2371 112),Z3765⟩,⟨Z572,(R u32 Z1514 32),(R u119 Z2729 119),Z3930⟩,⟨Z961,Z1905,Z2978,Z4164⟩,⟨(R u119 Z1159 119),(R u98 Z2160 98),Z3339,(R u119 Z1159 119)⟩⟩,⟨⟨Z276,Z1394,Z2488,Z3817⟩,⟨Z663,(R u32 (R Z1629 u31 31) 32),Z2793,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u82 Z1009 82),(R u39 Z1959 39),(R Z3092 u59 59),(R u82 Z1009 82)⟩,⟨(R u32 Z1200 32),Z2223,Z3524,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z420 1),Z1428,Z2623,Z3858⟩,⟨Z777,Z1782,Z2859,Z4045⟩,⟨Z1057,Z2056,(R Z3198 u61 61),Z1057⟩,⟨Z1248,(R u112 Z2268 112),Z3591,Z1248⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
