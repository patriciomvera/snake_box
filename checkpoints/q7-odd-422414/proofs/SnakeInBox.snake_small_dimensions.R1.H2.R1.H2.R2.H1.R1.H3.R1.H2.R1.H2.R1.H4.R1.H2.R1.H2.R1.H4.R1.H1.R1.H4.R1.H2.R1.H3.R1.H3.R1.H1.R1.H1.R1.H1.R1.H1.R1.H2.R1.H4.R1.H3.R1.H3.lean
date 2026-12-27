import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2561523 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 63225610018867) (lf 972895731106496662) (lf 3342663)) (node (lf 1237015) (lf 1531963) (lf 5973352481) (lf 3416479)) (node (lf 2214846481) (lf 127008023109831) (lf 13429720636300764741676) (lf 12214255651)) (node (lf 58827831894059) (lf 114363102478478) (lf 3449251) (lf 15435874405))) (node (node (lf 110511187435657) (lf 1482805) (lf 119311441764505) (lf 3473751)) (node (lf 119307280490633) (lf 1548349) (lf 860261) (lf 113259361976336)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 63228563054643) (lf 15369355310)) (node (lf 7315234859) (lf 114912791199944) (lf 3522847) (lf 7315234859))) (node (node (lf 43433863536651) (lf 16443187381) (lf 120960977617098) (lf 3359079)) (node (lf 50029859659787) (lf 4094042145) (lf 127558852821158) (lf 117657945423896)) (node (lf 100617059377319) (lf 119860593524939) (lf 7852433461) (lf 117660227125306)) (node (lf 1360113478899417126) (lf 119861130461395) (lf 3457327) (lf 1360113478899417126))) (node (node (lf 7674638247921714299016) (lf 1515577) (lf 14832853149) (lf 3506545)) (node (lf 6936696433977169445004) (lf 1876173) (lf 59930564976683) (lf 128653330300956)) (node (lf 7046897705) (lf 14832771277) (lf 2007229) (lf 13825253454)) (node (lf 3288719401) (lf 16443449557) (lf 3309885) (lf 3288719401)))) (node (node (node (lf 1630345) (lf 63225878470707) (lf 5973401685) (lf 3293515)) (node (lf 30238650327059) (lf 32439015923739) (lf 1585318751787155488) (lf 3441023)) (node (lf 2214830097) (lf 1646665) (lf 1067481769849749676) (lf 14630469667)) (node (lf 90068884478223274941366282) (lf 5436465229) (lf 3383707) (lf 16241279077))) (node (node (lf 2885902347) (lf 4094107701) (lf 119311374549144) (lf 3490139)) (node (lf 7969822190145161576596) (lf 4094074909) (lf 1908965) (lf 15369109520)) (node (lf 1482925) (lf 58829174317131) (lf 1666395090623021106) (lf 102266795671606)) (node (lf 7315365933) (lf 63227757764691) (lf 3260709) (lf 7315365933))) (node (node (lf 11745239183) (lf 31339772698647) (lf 120410617757850) (lf 3391851)) (node (lf 85232590957988797898440714) (lf 175925887369248) (lf 860263) (lf 128653061865496)) (node (lf 127005875314855) (lf 5436448843) (lf 1103514964915290292) (lf 126456320278586)) (node (lf 97318524510375) (lf 5973385299) (lf 3277107) (lf 97318524510375))) (node (node (lf 1812111379) (lf 466999) (lf 778331) (lf 3277173)) (node (lf 18144022454295) (lf 56630151028807) (lf 1630362445917274154) (lf 12214255646)) (node (lf 12416589993) (lf 1695823) (lf 134156258083004) (lf 133054732320846)) (node (lf 3288719377) (lf 1761367) (lf 3473729) (lf 3288719377)))) (node (node (node (lf 1368215) (lf 92487031301390908245950482) (lf 5973401673) (lf 3457359)) (node (lf 10256777044238889312274) (lf 1414162721943142426) (lf 106994141352965631956762658) (lf 83572547584016)) (node (lf 270353) (lf 7047094345) (lf 7047094321) (lf 16241279011)) (node (lf 129205167038635) (lf 663631) (lf 3211543) (lf 133056611369066))) (node (node (lf 112161730035853) (lf 7852236853) (lf 51133398278171) (lf 3440993)) (node (lf 1269787) (lf 12685107381) (lf 57731273482311) (lf 85772107743256)) (node (lf 1368103) (lf 58829979607051) (lf 133605898215603) (lf 119858981978166)) (node (lf 15906218155) (lf 63227757748243) (lf 3211559) (lf 15906218155))) (node (node (lf 1187857) (lf 1396146124410372118) (lf 6241869853) (lf 3244397)) (node (lf 14631256219) (lf 680003) (lf 860233) (lf 100066027552796)) (node (lf 15503581351) (lf 6241787981) (lf 7047159865) (lf 14362001475)) (node (lf 96768768688294) (lf 7852466261) (lf 3424567) (lf 96768768688294))) (node (node (lf 3422773267) (lf 466985) (lf 6376087639) (lf 3375481)) (node (lf 10551960966121102950414) (lf 12027736546106405347394) (lf 129207851638955) (lf 14362001438)) (node (lf 15637881001) (lf 12322848423588720623630) (lf 3195139) (lf 126458199326806)) (node (lf 97318524526737) (lf 12617996333166656798742) (lf 3178821) (lf 97318524526737)))) (node (node (node (lf 10268844169) (lf 133603213631667) (lf 5973385241) (lf 3293523)) (node (lf 14429905047) (lf 103366643826858) (lf 133056343867619) (lf 95667175669776)) (node (lf 319523) (lf 15638012103) (lf 202317119488048) (lf 113261375242286)) (node (lf 128655344107691) (lf 663625) (lf 3359007) (lf 128655344107691))) (node (node (lf 43432789811215) (lf 12148170901) (lf 12765570287955624935450) (lf 3539297)) (node (lf 50031738724379) (lf 12685058205) (lf 1612345848116068390) (lf 100065759117336)) (node (lf 56628540203047) (lf 120410416455883) (lf 133605831098546) (lf 128655075131446)) (node (lf 8707709976289488486540) (lf 120410953392339) (lf 3244331) (lf 8707709976289488486540))) (node (node (lf 114910844559501) (lf 101167352135830) (lf 14832853205) (lf 3375473)) (node (lf 121506840682651) (lf 1679561) (lf 128108541542568) (lf 119857237147676)) (node (lf 3825606697) (lf 14027432139) (lf 206715166064696) (lf 15704342595)) (node (lf 96218677297294) (lf 14832804051) (lf 3359035) (lf 96218677297294))) (node (node (lf 99516339658901) (lf 101717040857256) (lf 6376054815) (lf 3506553)) (node (lf 2214846493) (lf 13893181639) (lf 129207784521898) (lf 15435874334)) (node (lf 32438747504683) (lf 113813078204559) (lf 3318163) (lf 15369715802)) (node (lf 97318457376912) (lf 119311441649815) (lf 3342661) (lf 97318457376912))))) (node (node (node (node (lf 1171593) (lf 32439150206995) (lf 118761685827734) (lf 3162443)) (node (lf 17044108140563) (lf 33539064487979) (lf 1585318752055656528) (lf 3359103)) (node (lf 270367) (lf 14430101703) (lf 15906726093) (lf 12482723875)) (node (lf 58827026554891) (lf 114363102445710) (lf 3482023) (lf 15436914790))) (node (node (lf 1812062219) (lf 3825639475) (lf 119311441666201) (lf 3490135)) (node (lf 119309428007061) (lf 4094124085) (lf 893029) (lf 117657408552976)) (node (lf 1417385) (lf 8560262142083443769480) (lf 1666395641519816786) (lf 126455514972206)) (node (lf 4094042157) (lf 114912656949392) (lf 3178789) (lf 4094042157))) (node (node (lf 43433863667727) (lf 9002857885867424759956) (lf 990912328639266970) (lf 3424615)) (node (lf 50031738740763) (lf 3825606689) (lf 127558852591782) (lf 119856968712216)) (node (lf 11745435815) (lf 128656686547147) (lf 13724904574675183108148) (lf 119859250413626)) (node (lf 1360113478899417102) (lf 133055269994707) (lf 3506479) (lf 1360113478899417102))) (node (node (lf 7674638256168252850316) (lf 3825655861) (lf 14832803997) (lf 3539313)) (node (lf 8117414157133615939732) (lf 1876181) (lf 58830516477995) (lf 133051376877596)) (node (lf 11879653543) (lf 15906513101) (lf 1941725) (lf 15369617486)) (node (lf 3288719401) (lf 14564368533) (lf 3350935) (lf 3288719401)))) (node (node (node (lf 1237135) (lf 63225610002451) (lf 5973401673) (lf 3342667)) (node (lf 47830836371475) (lf 1414163272303001642) (lf 1859683) (lf 3473791)) (node (lf 270365) (lf 5436416071) (lf 7315726417) (lf 1876003)) (node (lf 90068884532266470469812234) (lf 5436465229) (lf 3211535) (lf 16242221170))) (node (node (lf 5033385995) (lf 3825639445) (lf 119311240331416) (lf 3244381)) (node (lf 7969822186296669536392) (lf 4094009373) (lf 1941733) (lf 126453501706256)) (node (lf 1876141) (lf 58829979639883) (lf 134706483716307) (lf 12214362166)) (node (lf 11879686315) (lf 63228026200147) (lf 3309861) (lf 11879686315))) (node (node (lf 13892722831) (lf 1396146674501828646) (lf 1810525) (lf 3441003)) (node (lf 120409073885339) (lf 175925618933792) (lf 7047274569) (lf 133051108442136)) (node (lf 15503532199) (lf 6241755211) (lf 7852597337) (lf 128655343566906)) (node (lf 97318524510351) (lf 6241820755) (lf 3391797) (lf 97318524510351))) (node (node (lf 1812127763) (lf 3825655849) (lf 778327) (lf 3309941)) (node (lf 17044242358287) (lf 56630687899719) (lf 1630361895557480490) (lf 12482723870)) (node (lf 11879653513) (lf 44535523106831) (lf 3129438) (lf 119861129461846)) (node (lf 401453) (lf 48934106587159) (lf 3506497) (lf 401453)))) (node (node (node (lf 1630359) (lf 102816619602099) (lf 5973401625) (lf 3490127)) (node (lf 12282175639) (lf 103916399648939) (lf 106994141370980030466244642) (lf 85771570872336)) (node (lf 88521223381137) (lf 7047159881) (lf 202317388120144) (lf 100067235512366)) (node (lf 129205167055019) (lf 5436465169) (lf 3490073) (lf 129205167055019))) (node (node (lf 1171471) (lf 93091568025198314593337364) (lf 51133398212635) (lf 3473761)) (node (lf 17044376608787) (lf 103916399599773) (lf 57731273482279) (lf 10200793112)) (node (lf 30239724216359) (lf 99739700883462732043010058) (lf 134156727894226) (lf 12214640694)) (node (lf 12685025453) (lf 63228026183699) (lf 3309863) (lf 12685025453))) (node (node (lf 82209907429036952849055752) (lf 100617327796375) (lf 6241820701) (lf 3309933)) (node (lf 1286173) (lf 811075) (lf 860201) (lf 102265050841116)) (node (lf 15503646887) (lf 7315529805) (lf 206715971502168) (lf 14630469699)) (node (lf 792729753094504590) (lf 5973385237) (lf 3473719) (lf 792729753094504590))) (node (node (lf 5570256915) (lf 466969) (lf 6376087631) (lf 3424633)) (node (lf 10551960965571011592206) (lf 12027736550504451858498) (lf 129758144512202) (lf 14630469662)) (node (lf 15637749897) (lf 12322848423588720590862) (lf 3227907) (lf 128657222615126)) (node (lf 97318524493969) (lf 12617996332616565440534) (lf 3195205) (lf 97318524493969)))) (node (node (node (lf 11342651529) (lf 102266796671155) (lf 729161) (lf 3359063)) (node (lf 31338296188951) (lf 103366643826842) (lf 133056612303075) (lf 100065222246416)) (node (lf 352291) (lf 14564335817) (lf 1990771) (lf 117659421818926)) (node (lf 1417261) (lf 663569) (lf 3440927) (lf 1417261))) (node (node (lf 43433863553039) (lf 16443154611) (lf 12765570287405265141786) (lf 3162467)) (node (lf 32437673615379) (lf 12684992669) (lf 1612345298024710182) (lf 102264782405656)) (node (lf 10846928735012546469922) (lf 129206509478091) (lf 2007157) (lf 133053121708086)) (node (lf 1433647) (lf 133605092925651) (lf 3309867) (lf 1433647))) (node (node (lf 114910844690577) (lf 828762948696850582) (lf 121510733455517) (lf 3441009)) (node (lf 103914386186389) (lf 1745097) (lf 128108407095464) (lf 10469810204)) (node (lf 3288670217) (lf 14832738507) (lf 1693417238545760312) (lf 16241279043)) (node (lf 1450033) (lf 16443416787) (lf 3391803) (lf 1450033))) (node (node (lf 117108525703317) (lf 101717040857240) (lf 6375989279) (lf 3539321)) (node (lf 2214846489) (lf 127008023060679) (lf 1941613) (lf 15704342558)) (node (lf 58827026571307) (lf 114363102478534) (lf 3326211) (lf 126458467762266)) (node (lf 97318323159184) (lf 118211661586583) (lf 3162439) (lf 97318323159184))))) (node (node (node (node (lf 1237129) (lf 63225878454323) (lf 118211594469526) (lf 3195211)) (node (lf 30238650343447) (lf 33539064487963) (lf 1585318752055656480) (lf 3383707)) (node (lf 2214830105) (lf 15503843527) (lf 15906726061) (lf 13825064995)) (node (lf 58827831861259) (lf 113813011087502) (lf 3514795) (lf 15704342629))) (node (node (lf 2885804043) (lf 4094074931) (lf 119311374647496) (lf 3359067)) (node (lf 6789122479188201341064) (lf 4094124077) (lf 958565) (lf 119856431841296)) (node (lf 1482921) (lf 1663051) (lf 1666395641519816754) (lf 128654538260526)) (node (lf 3288702989) (lf 1728595) (lf 3195173) (lf 3288702989))) (node (node (lf 9961593097067841052682) (lf 1499191) (lf 120960977617050) (lf 3457383)) (node (lf 50031738707987) (lf 175925887434800) (lf 127008761233574) (lf 15369175064)) (node (lf 127005338443943) (lf 128657491853515) (lf 16443662549) (lf 12483076154)) (node (lf 1360113478899384334) (lf 133055538430163) (lf 3522863) (lf 1360113478899384334))) (node (node (lf 7674638256168252850312) (lf 3825655849) (lf 14832738461) (lf 3391859)) (node (lf 8117414157133615939724) (lf 125358554317000) (lf 1630362445917470794) (lf 286750)) (node (lf 12416524455) (lf 14027432077) (lf 1941693) (lf 126457662455886)) (node (lf 3288719377) (lf 16443482325) (lf 3375425) (lf 3288719377)))) (node (node (node (lf 1368207) (lf 63225878437907) (lf 729175) (lf 3359055)) (node (lf 47832446984211) (lf 1414163272303001626) (lf 63229100089443) (lf 3506559)) (node (lf 2214797329) (lf 5973286983) (lf 7315726385) (lf 15435874339)) (node (lf 102816082665643) (lf 5436465225) (lf 3244303) (lf 128658296356966))) (node (node (lf 95118293082253) (lf 7852204085) (lf 1794139) (lf 3318163)) (node (lf 7969822190145161576584) (lf 11658617006051033448476) (lf 2007269) (lf 128652524994576)) (node (lf 1876149) (lf 50033081278475) (lf 134706483716275) (lf 113261912113206)) (node (lf 12684992683) (lf 63228026216531) (lf 3326245) (lf 12684992683))) (node (node (lf 113811198713999) (lf 1396146674501828630) (lf 6241869909) (lf 3457387)) (node (lf 12483526811) (lf 581699) (lf 7047274569) (lf 10469228572)) (node (lf 12282355879) (lf 7315497035) (lf 7852597305) (lf 133053390143546)) (node (lf 97318524477583) (lf 7852433491) (lf 3359031) (lf 97318524477583))) (node (node (lf 3422740499) (lf 3825655833) (lf 778319) (lf 3342709)) (node (lf 10551960966121102983190) (lf 56630687948871) (lf 130307900334283) (lf 548894)) (node (lf 15637815465) (lf 43435743043599) (lf 3162371) (lf 14362124374)) (node (lf 401449) (lf 12617996333166656897094) (lf 3522881) (lf 401449)))) (node (node (node (lf 1630375) (lf 133602945179827) (lf 729173) (lf 3539279)) (node (lf 14429659287) (lf 103916399583387) (lf 133606435250403) (lf 9663922192)) (node (lf 10805805208) (lf 14027399367) (lf 202317388120112) (lf 102266258800686)) (node (lf 102266259734699) (lf 5436465169) (lf 3244315) (lf 102266259734699))) (node (node (lf 17043571204107) (lf 12416622771) (lf 12765570287955625001034) (lf 3490145)) (node (lf 32437673631771) (lf 12685107373) (lf 1612345848116297798) (lf 10200834072)) (node (lf 56628003282983) (lf 99740291179273090748661770) (lf 134156727894194) (lf 15369420854)) (node (lf 11879686285) (lf 102157552558725185994768402) (lf 3326247) (lf 11879686285))) (node (node (lf 114910844559503) (lf 828762948696850582) (lf 6241755165) (lf 3342701)) (node (lf 85837127663781805736280084) (lf 630857) (lf 128108608430249) (lf 10469531676)) (node (lf 3288670247) (lf 5436448781) (lf 206715971502136) (lf 1876035)) (node (lf 96768768688270) (lf 7852499029) (lf 3506487) (lf 96768768688270))) (node (node (lf 5570453523) (lf 101717107974297) (lf 6376087583) (lf 3449251)) (node (lf 1318945) (lf 118211393167559) (lf 129758144512170) (lf 827422)) (node (lf 8560118009301034123400) (lf 12322848423038629232654) (lf 3260675) (lf 133055269191766)) (node (lf 97318457409704) (lf 119311441748167) (lf 3227973) (lf 97318457409704)))) (node (node (node (lf 13490135177) (lf 133053122248883) (lf 5973286937) (lf 3408215)) (node (lf 84628054252200188107210772) (lf 103366643761306) (lf 1876069) (lf 102264245534736)) (node (lf 417827) (lf 15638077641) (lf 64329148555315) (lf 119858445107246)) (node (lf 3288703019) (lf 114912858316945) (lf 3473695) (lf 3288703019))) (node (node (lf 25840603750411) (lf 12685090997) (lf 121510733373595) (lf 3309923)) (node (lf 50029859659795) (lf 4094107697) (lf 127008828350631) (lf 10201096216)) (node (lf 10847144907794660253730) (lf 129207314784459) (lf 7852679253) (lf 12482797626)) (node (lf 26941189316623) (lf 133605361361107) (lf 3359023) (lf 26941189316623))) (node (node (lf 6493974569610265067656) (lf 101167352037526) (lf 14832853197) (lf 3457393)) (node (lf 121506572230797) (lf 1876169) (lf 1925227) (lf 15369207836)) (node (lf 7046832169) (lf 15906480331) (lf 2007277) (lf 117661569302606)) (node (lf 3288719405) (lf 14295916693) (lf 3522875) (lf 3288719405))) (node (node (lf 116560313385109) (lf 101717040758936) (lf 6241853521) (lf 3187075)) (node (lf 2214846489) (lf 14430052551) (lf 7315742797) (lf 16241279006)) (node (lf 58827831877675) (lf 936862535504150670) (lf 3350935) (lf 128657491050586)) (node (lf 1466419) (lf 118761685926086) (lf 3211591) (lf 1466419))))) (node (node (node (node (lf 1368201) (lf 32439284424723) (lf 1777753) (lf 3244363)) (node (lf 47830836387863) (lf 33539064422427) (lf 1585318752055590944) (lf 3408255)) (node (lf 2214830105) (lf 15503909063) (lf 130307900154029) (lf 14362001443)) (node (lf 90067113590792198824411146) (lf 1712209) (lf 3547567) (lf 15705350250))) (node (node (lf 5033287691) (lf 7852171315) (lf 119311374647448) (lf 3391835)) (node (lf 7969714099905612644488) (lf 4094124061) (lf 1876195) (lf 9664503824)) (node (lf 1876137) (lf 50033081294923) (lf 1666395641519685682) (lf 133052584837166)) (node (lf 7315267629) (lf 50033618231379) (lf 3227941) (lf 7315267629))) (node (node (lf 9961593105863934074890) (lf 31339772796951) (lf 120960977551514) (lf 3359083)) (node (lf 50031738707979) (lf 175925887434784) (lf 1908841) (lf 126454038577176)) (node (lf 12282306727) (lf 1679437) (lf 16443662517) (lf 15369453626)) (node (lf 1360112928808026126) (lf 1744981) (lf 3162419) (lf 1360112928808026126))) (node (node (lf 7674638256168252833928) (lf 3825655833) (lf 995415378645057692) (lf 3424627)) (node (lf 8117414157133615890572) (lf 1630279) (lf 1630362445917470762) (lf 11677319198)) (node (lf 15637749927) (lf 15906611405) (lf 1810621) (lf 128656685744206)) (node (lf 401455) (lf 16443416725) (lf 3440961) (lf 401455)))) (node (node (node (lf 1630351) (lf 92484965266054652776169490) (lf 5973401625) (lf 3440975)) (node (lf 47832447049751) (lf 1414163272302936090) (lf 106993846205060452603936802) (lf 3539327)) (node (lf 270361) (lf 5973352521) (lf 7315529777) (lf 15704342563)) (node (lf 129204361732267) (lf 5436465225) (lf 3490065) (lf 133056342933606))) (node (node (lf 112710479126669) (lf 4094074901) (lf 51133398278219) (lf 3375457)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 1892455) (lf 133050571571216)) (node (lf 125356406571176) (lf 58829174300683) (lf 134706483585203) (lf 117659958689846)) (node (lf 11611234445) (lf 50033618214931) (lf 3162407) (lf 11611234445))) (node (node (lf 13892968591) (lf 1396146674501730326) (lf 6241869901) (lf 3178861)) (node (lf 14631010459) (lf 614467) (lf 7047274537) (lf 95667980976156)) (node (lf 127005875364007) (lf 5167996941) (lf 7852466233) (lf 13825065027)) (node (lf 792729753094504590) (lf 6241853525) (lf 3408183) (lf 792729753094504590))) (node (node (lf 5570224147) (lf 466997) (lf 778271) (lf 3252619)) (node (lf 10551960966121102983182) (lf 12027664488512367419458) (lf 130307900137643) (lf 13825064990)) (node (lf 12416524425) (lf 12322848423588720623686) (lf 3187075) (lf 15369683030)) (node (lf 401425) (lf 12617996333166656897046) (lf 3547567) (lf 401425)))) (node (node (node (lf 891803995751956616) (lf 133603213615283) (lf 5973385241) (lf 3162451)) (node (lf 118209782161559) (lf 102816351084699) (lf 128658297356515) (lf 9663963152)) (node (lf 10805805200) (lf 14564270279) (lf 202317387923504) (lf 11677491246)) (node (lf 128654538801323) (lf 663629) (lf 3490077) (lf 128654538801323))) (node (node (lf 25840603766799) (lf 12685058227) (lf 12765570287955625000986) (lf 3514795)) (node (lf 50029859676187) (lf 12685107357) (lf 1612345848116297766) (lf 95667712540696)) (node (lf 56628540153895) (lf 99740291233316286277107722) (lf 134156727763122) (lf 126456051843126)) (node (lf 12684992653) (lf 102158438002440724053245970) (lf 3195179) (lf 12684992653))) (node (node (lf 97316510998665) (lf 101167352135846) (lf 12839352759550854397980) (lf 3285391)) (node (lf 85837127663781805736280076) (lf 11953940565911115726914) (lf 128108541542600) (lf 113260167282716)) (node (lf 3825541159) (lf 7315628109) (lf 206715971371064) (lf 15435874371)) (node (lf 96768768655502) (lf 14564368595) (lf 3522871) (lf 96768768655502))) (node (node (lf 46732801122323) (lf 101717107875993) (lf 6376054863) (lf 3473785)) (node (lf 2214846493) (lf 127007486189767) (lf 129758144315562) (lf 1875998)) (node (lf 1400875) (lf 114912858300615) (lf 3293443) (lf 14630559834)) (node (lf 97318457409680) (lf 119311441748119) (lf 3293509) (lf 97318457409680)))) (node (node (node (lf 92919001391241) (lf 133053390684339) (lf 729113) (lf 3424599)) (node (lf 84628054252200188107210760) (lf 102816283967642) (lf 827491) (lf 9664225296)) (node (lf 811043) (lf 15638143177) (lf 64329148424243) (lf 11677769774)) (node (lf 4094009387) (lf 114912858284177) (lf 3490079) (lf 4094009387))) (node (node (lf 43432789794827) (lf 12416622741) (lf 120410684874907) (lf 3342691)) (node (lf 32437673615371) (lf 4094107681) (lf 127558852821190) (lf 113259898847256)) (node (lf 10847144912192706764834) (lf 129207314800843) (lf 7852679221) (lf 113262180548666)) (node (lf 25841409253391) (lf 133605361377491) (lf 3440943) (lf 25841409253391))) (node (node (lf 7674566190327676371080) (lf 100617260679318) (lf 121510733389981) (lf 3482023)) (node (lf 121506572181645) (lf 1745101) (lf 59930565173323) (lf 126454307012636)) (node (lf 3825541129) (lf 13758980237) (lf 2007261) (lf 119860592590926)) (node (lf 3288719405) (lf 14832836821) (lf 3277117) (lf 3288719405))) (node (node (lf 116560313417877) (lf 101716906541208) (lf 6241853473) (lf 3219847)) (node (lf 2214846481) (lf 15503794375) (lf 7315742765) (lf 11677319203)) (node (lf 32438747488267) (lf 936862535504150670) (lf 3416479) (lf 133055537627226)) (node (lf 32439284441139) (lf 118761685926038) (lf 3293511) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14023c9c3bf07f9 0x79c34c47958946 0x69c280479783de 0xdba3ccc5130a32) (w 0x1e761c8879b88da 0x1e6628984a30f31 0x1e7e08c811f096d 0xcec3d0c31b05c9)) (q (w 0xe023d1c3850706 0x100a3d2c385062a 0xb9417a87a7812a 0x1a1432047a98676) (w 0x1eb634285988f57 0x1ebe32186750b7d 0x17923d8c41f0d8d 0x30c07647b38d0a))) (q (q (w 0x1ede1ce83808f6b 0xb2c2f6c5870bd9 0xb2c2c285ea8f73 0x2c414d47bb8b3e) (w 0x1efe33a86728f7b 0xb2c2aa87c18bce 0x1a44081826903de 0x132420f86b30d72)) (q (w 0x19cc33a865a8f87 0x1f0a3e3c5190f8b 0x13141c187b1073e 0xb9400880990016) (w 0x14ac279833b0f52 0x101c18183fd0806 0x15142ae853b095a 0x1f260f782ca8f87)))) (q (q (q (w 0x14ac1fe831b0855 0x15142ae84f306f6 0x1f3624a84be8f97 0xe0c3e7c00b0805) (w 0x1f4e18e831f0fa3 0xb923eac0950809 0xcec3d487d78846 0x12b43ea852b09e6)) (q (w 0x16f23d4c5450aba 0x70c33887d58d0a 0x1b1c35b84c90aa6 0x156c26487228fb3) (w 0x16042de86730386 0xb2c2f285e70b12 0x1e5c3ec810f04e6 0x1f6e3d686708fb3))) (q (q (w 0xcc027804b0fb1 0x1f6629d84ad0f46 0x1f7633986750c61 0x1f862ab87df8912) (w 0x1f8e081846f0911 0x1a5426481ef0a31 0x18c432d87e30df2 0x1324139855a8fcb)) (q (w 0x154a2adc6f90d66 0x30c3a447e78992 0x2c414d87e70ef6 0x18bc2c4859901da) (w 0x156c081846f0fc6 0xe7c3f285810ce6 0x2040028323070e 0x14ec29787d90806))))) (q (q (q (q (w 0x12fc19f87c30ac2 0x151419d82e50fa6 0x5dc3d487cb095a 0x1e8a3e9c55d09ea) (w 0x1f4c1fe84050016 0x18ba3e9c545095a 0x1f8c07887d98f5a 0x1340f386e68fd3)) (q (w 0x196c3f287e30a32 0x1f9c33985810c62 0x1a342b547eb8992 0x167c3f7c5850fdb) (w 0x11bc3f9c0f10fe3 0x15aa3fbc1030feb 0x19c43fcc5890d06 0x1bcc2ad84690ff7))) (q (q (w 0x1a14338455b8fee 0x204019855a8fef 0x14ac1fe84050f46 0x1f2c19f87d3092a) (w 0x151429d84ad0f52 0x1efc3f3455b8f86 0x1a1431747a38fca 0x1f0e3ec87e28f53)) (q (w 0x15ac31786850d05 0x19c23e9c4890f97 0x1f9c25a87e58f56 0x1a142ec47fd8992) (w 0x1ffe1cd86aa8bb3 0x16aa400c39b0d29 0x200e09085f70c5a 0x1fec2ab480585ae)))) (q (q (q (w 0x19162c18644900f 0x156a3e1c7c301d9 0x64c38d455b8606 0x2026397821b0272) (w 0xe0a405c7fb0fcd 0x12fc18e880d801a 0xf02407c2f7098a 0x156c279833f0a8a)) (q (w 0x1fdc2e648118aba 0x9a412585550fef 0x20260fe872f1012 0x176c14880c30de1) (w 0x1d042b586870afe 0x1dc426488090432 0x204429c81fd101e 0x5dc3b582e508d2))) (q (q (w 0x13cc27a833f0676 0x151c2a2853b095a 0x9622bfc55d0ab6 0x107c13086c10126) (w 0x1fec26487e70aaa 0x204619f84409013 0x204e13487fb0aa9 0x11a440988090e5d)) (q (w 0x1dc426488110ed6 0x15fc24a852b0a5a 0x156e2af853b0ab6 0x1bec1c3841f0fc5) (w 0xfec04b837b0d92 0xe1c20387ea8aff 0xe141bd84030fd7 0x97c09884b905ce)))))) (q (q (q (q (q (w 0x3c2404c4c9095e 0x1b2437d8033021e 0x2041fd8097070a 0x16662cc86411012) (w 0x15fc2aa826104b1 0x16642c4862f0ce2 0xc7426d457f8992 0x131425f837b0292)) (q (w 0x12b42bf878d0602 0x59c26d457f8a76 0x12fc1bd831d0b33 0x1ce2404c301098a) (w 0x14ec29c857f1026 0x1dcc404878d0992 0x15fe2ad8469095a 0xff41c287eb06f5))) (q (q (w 0x1b2404b87388fd7 0x101c20f826907fe 0x204e26487e70aaa 0x113437d81030909) (w 0x1e641cc82d7082a 0x18ec2b785f10c9e 0x18c432d84b50926 0x19cc2c485810c82)) (q (w 0xb941a388130ce2 0x14bc3f582e705ea 0x146c29d84690afe 0x1e143ac870f0a8a) (w 0x1dcc404878d0992 0x11022bfc55b095a 0x15fc3be865b877e 0x15fe2ad87730abe)))) (q (q (q (w 0xc6c3ccc00b0705 0xb9417a83fd080a 0xd643d047eb8672 0x2c40ac3831013) (w 0x204a40bc3fd080a 0x205c180878d0ff6 0x12b43f5877d08d2 0x156c3b985450a76)) (q (w 0x1e8c3c647eb8afe 0x1ab426284070736 0x2c025800d0806 0x19623d1c3590706) (w 0x146434188138d0a 0xd1240cc4c90ad6 0x1fac1df83030f46 0x156c3b9853b0afe))) (q (q (w 0x1bec08887e88aff 0x11a4172839d0d5a 0x1df401983870636 0x205c220838506f6) (w 0xff420284070102 0x15fc24b852b0602 0x157c256855b0ee6 0x714392455b8a8a)) (q (w 0x1ce42618131029e 0x154c3c68269098e 0x16f433987e70aae 0x18bc31885890b02) (w 0x15fe08881ef0912 0xe742dec39f05c9 0xe1c2bf86ad0f47 0x12b41c2837b0066))))) (q (q (q (q (w 0x66c09047e98a76 0x15e40a485ab025e 0xb5c39c85f704ba 0x984134826f09a2) (w 0xe9c040878d02c2 0xfc43f385570aa6 0x160430d867307da 0x122431786310b12)) (q (w 0xd1c1ce86ad0222 0x12b41c3831505ca 0x1e143ac870f0a76 0x15e6173846b081a) (w 0xe023f5c7cb0fc5 0x1df43f48579001e 0x151c2a2855f0882 0x15e62ad846b081a))) (q (q (w 0x19c43f383050f19 0x11ac20687f90a76 0xbe417248178ab6 0x207608186fa9037) (w 0x12c356839b0afd 0x54c39c457f8066 0x155c3c682690986 0x18c42c086730fce)) (q (w 0xc7435681110912 0xe1c1ac82e5073e 0x14ec256857f0706 0x15142bc88170aff) (w 0x15e62ad846b081a 0x19e22bfc57f0fd1 0x1e3431187e70b0a 0x15fc173830507da)))) (q (q (q (w 0xe94235840d0a76 0x15e62ad85450af2 0x1cdc08882690fc1 0x103423587fd0d56) (w 0x14b41c3839d04be 0xcec27983810916 0x54009800f05ca 0x12b4173830505f2)) (q (w 0x14b62ae85450a76 0x16f22aec5870b41 0x12c1c283830676 0x168633786508aff) (w 0x16f609085010b4e 0xb5c28085a10be9 0x163e31b858e8a03 0x7022d0c19303b1))) (q (q (w 0x1f1c3f346738272 0x19e626481ef0736 0x19e23f0c3870fa5 0x1f4a33cc40d0a76) (w 0x103423586790ffe 0x1514296857f0222 0x1f5432c4679895a 0x1ffe10c82988fd3)) (q (w 0x1aac235840d1015 0x14b42bf853b0cf2 0x12b42a285790ab6 0x59c40784da8aff) (w 0x15fc24a84bf098a 0x156c2bc84ad0a5a 0x156e0f382ca8a5b 0x15e62b585870d1d))))))) (q (q (q (q (q (q (w 0x15fe2e0865f0b39 0xe0a2cec2e70709 0xa9c36c467985ce 0x64c375480f858e) (w 0x1a242b548178dce 0x207e32185810d13 0xe12410c0c301dd 0x5c412b4815902a)) (q (w 0x1bca411c1490986 0x70a412c46908de 0x1b9c37588278302 0x1d0420687d29053) (w 0x20b62a885189057 0x18bc32c82cb0912 0x544261482f8bca 0x168c33e85c69063))) (q (q (w 0x92a108c1210422 0x134c28a45c784d2 0xc6c20141e383c6 0x204c3204833862a) (w 0x3ba41ac5130c83 0xa843de48378afe 0x17662ec85e48f7b 0x130241cc3d71011)) (q (w 0xadc14d483b829e 0x20fe13b80a4907b 0x17ac420c6370c69 0x184632f86108bd7) (w 0x170c309c6370c25 0x16062c085d08b87 0x18922e8c7d9090d 0x1a042ed46258d0a)))) (q (q (q (w 0x2116180837a9087 0x111a2bcc5790bad 0x1f5a423c45d0672 0x160c2e047d78842) (w 0x212e34285cc9093 0x128c272484d8bca 0x16142ea484f893e 0x187a2eac59f049e)) (q (w 0x1a1430d461f8cea 0x214e2c0859a90a3 0x15ac2e0865f0d15 0x161c2e245c1838a) (w 0x2156134872e8b8b 0xb9242bc14f04bd 0x1034397485988ba 0x2176428862e90b7))) (q (q (w 0x4ba2c2c5850b3d 0x17c416b459f8ede 0x4842be85ac90bf 0xb5c11588028afb) (w 0x16b625685348457 0x11ac3a04803894e 0x218e0c981d090c3 0x173a432c19309ed)) (q (w 0x125427a48679086 0x18bc342860c90d3 0x189e340862690d7 0xbd41c1461d8c3a) (w 0x21be33a860e90db 0x21c638c847b0dcd 0x1dea439c14f03b1 0x1ecc3414875875a))))) (q (q (q (q (w 0x12e23d9c56b0592 0x1eec07848778992 0x11ac23786f090f3 0x21f623786f890f7) (w 0x1bf443fc48d0df5 0x1bda441c46f1103 0x12b4299488588de 0x15fc0784887894e)) (q (w 0x18dc346457f838a 0x22262c1865c8d1b 0xe8a445c40d0e35 0x1562446c2db05be) (w 0xe0a3e2c5130f8a 0x49413d488f860a 0x19d4333427b84fa 0xe141ac834484fb))) (q (q (w 0x204c32346678706 0x224618183828c8f 0x1114224835b0685 0x225618180169127) (w 0x225e39881390ef5 0x226633286810b9d 0x156244dc1710645 0x8f414d489d8ce2)) (q (w 0x19f42b6489f846a 0x48400085a31143 0x22960bd81831147 0x155a453c4c70aa9) (w 0x107c2ab48a98a7a 0x199634086649157 0x2456c181038d 0x9322b6c56f0ada)))) (q (q (q (w 0x19c40fe85890b9a 0x162600983828adf 0x1fde12787f70ab1 0x1c4a457c1ab0331) (w 0x82414848b184d2 0x161e2c385dc9167 0x12622eec26d1155 0xcfc1c24499894e)) (q (w 0x22d613482ca9157 0x146244ec4c91139 0x156245bc39b03d2 0x204c30648b98992) (w 0x160c2f4460d8a32 0x11b423786ee8b07 0x204e412833f0bd3 0x197245dc17703b1))) (q (q (w 0x11bc35945838b06 0x22fe23786e8917b 0x2162460c2090a51 0x230e220885988b2) (w 0x2162462c46f0dcd 0x1bea463c44105ea 0x197c32648c988de 0x6b40d981d48c9b)) (q (w 0x23360b181d49197 0x1922467c2090519 0xf6c1e146498d02 0x234e2c3828a91a3) (w 0x22dc3f4c7e90385 0x19f430b48b783d2 0x180a46ac5f10c2f 0xcfc22446038cfa)))))) (q (q (q (q (q (w 0x2366428865891af 0x112246dc2f50805 0x19d432148dd877e 0x237e18083848ceb) (w 0x44470c0150809 0x23961ef82e491c7 0x239e1b0883307fe 0xffa474c0150805)) (q (w 0xd6c22248eb862e 0x23be09481fa91db 0x101241cc8390805 0x48c13f48f18606) (w 0x7e409181f691e7 0x7e6433824c83ef 0x190628c86410971 0x145a433c64d09d1))) (q (q (w 0x8240fc47e98fd2 0x22842f841f99166 0x228a2f8c2d70002 0x14d2103c1ff040e) (w 0x86412f48a18916 0x23d610c829e9167 0x122224bc4a7092d 0x18dc33048f78736)) (q (w 0x23e61df83fe8cc3 0x14ca47dc7d70f4d 0x23f61de844507ca 0x101247fc33f06f5) (w 0xdc34d48eb91d6 0x23b422449018e26 0x11e404380ec91db 0x241610c85389207)))) (q (q (q (w 0x121225ec4bd0931 0x189c34349078f96 0x242e2b584351213 0xc9e193832d0be1) (w 0xcb618e83150985 0x1522486c3430881 0x14a2487c23b0a5e 0x17c2144c4eb0512)) (q (w 0x15aa1d3c3af074e 0x2dc21c43af8d16 0x1fbc314468b8656 0x244605a80ec8fdf) (w 0x132420f87df0ab1 0x244e18084048fbf 0x15aa466c8cd03b1 0x178c30546878d0e))) (q (q (w 0x245600083350af6 0x13ca48bc2190e29 0x246e19d89198a06 0x18d248ec7fb0ab1) (w 0xce43db46358cc2 0x247e10c85348cc3 0x932490c1030dcd 0x21ac1b745798af2)) (q (w 0xa6c38a49238912 0x249e3f880ec924b 0x932494c2a10539 0xe44289492b90a6) (w 0x24be07e86e6925b 0x1222498c38d0911 0x1a0c342862f0722 0x1a0434349338ad6))))) (q (q (q (q (w 0x24de07e86b6926b 0xfc42b5868d0c45 0x1fc63f887b48d1b 0x97249cc2b70d9d) (w 0x241a49dc14704ee 0x18d4289493d8206 0x17e62fc82d6927f 0x26c07a80a90d6d)) (q (w 0x2a62a285328137 0x207c25a4941892a 0x25c35b481f8992 0x12d43f285589287) (w 0x17324a2c7230992 0x20d425a45cd8f52 0x13241c887c48f53 0x13241c887a88f8b))) (q (q (w 0x188e31b8622906b 0x20d2346c08f0d19 0xbb42a285330916 0x207c391494789f6) (w 0xa442c3868e903f 0x13b405449498ad6 0x175e2f785d69297 0x17be1fe801307fd)) (q (w 0xdea4a6c10f120d 0x120a4a7c381001e 0x254e1c389518f96 0xc0c4aac00b0709) (w 0x264202495791e2 0x20d413682e70e26 0x108438c86b70f8a 0x1f162f78957080e)))) (q (q (q (w 0x12c1c282e70f51 0x13244a783870746 0x1ea44a387188f53 0x122c3e2871b05be) (w 0x13ec39185450a66 0x18d424147a99296 0xa5c0ca47c58a26 0x1ea64a087a8906b)) (q (w 0x145a4a0c9210909 0x4412c49478722 0xb924acc2571297 0x1c843d4895b8a06) (w 0x257649084868f53 0xbb428988d907d9 0x20404d48d98722 0x15641f7848904c2))) (q (q (w 0x197c33b86210c66 0xe1c04dc5130cba 0x222c46c8719129e 0xeec1ee83d70e36) (w 0x1c84264850305ca 0x1c8c3d483a509f6 0x8b42a1450388d2 0xb9c24987fd128a)) (q (w 0x18b41c1863d0cd6 0xb5c34c85f70096 0xe1c1cc839b072e 0x1c8c38f86ff0e2e) (w 0x132446c87190136 0x13ec26e851b1116 0xf741e38469074a 0xb941dd871b07ae)))))))) (q (q (q (q (q (q (q (w 0x1c8c3d4872106ba 0x23c076409b8a06 0x23644a787188a07 0xd741b1888b0992) (w 0xef438d82e508d6 0x1c8404d871d077e 0x1c8c3d483a509f6 0x19de26484b48137)) (q (w 0xfba3fec16904b9 0x1b9a46cc6310c3e 0x2516445893d927a 0x13024afc01304bd) (w 0x20d422349618292 0xd741b3850709f2 0x20d624a83bd05ca 0x25022fac5f505ad))) (q (q (w 0x1c844ad49418c5e 0x12fc00a84c092c7 0x259e18284be92cb 0x12544b3496989b6) (w 0x25ae18284c492cf 0x259e4b4896702ce 0x259a4b4c4c712c9 0x18841f64967892a)) (q (w 0x131432e82e70cbe 0x131c26d81670a26 0x259c38c839112ca 0x258c1dd871b1116) (w 0x1ea41d284fb0e42 0x1976234809b092a 0x166625f85990989 0x14d429d89690aa5)))) (q (q (q (w 0x1a143388495106a 0x222c23583ed0c36 0x197438e83bf0e36 0x166417387a9074a) (w 0x26e390809b092a 0xa3c235c9350bb5 0x186e49b86e68bb7 0x100232ec0c30521)) (q (w 0x6402f440185ce 0x1ea619d894e8cbf 0x10aa41ac0c30871 0x24d61fe8405012e) (w 0x11022fbc5f705ad 0x1fac3734937867a 0x258e0d385008fd7 0x1c524b3c7cb090d))) (q (q (w 0x1c5606180b71272 0x18a246ac8d505ad 0x18bc4ae46298c6e 0x1a0e2b586830d0a) (w 0xa32342c80b0e45 0xd04279446b88d6 0x22c413989429273 0x1e7443786429287)) (q (w 0x15ac48484368c87 0x2426176836e90df 0xff24b4c4c70aa5 0xe4077496d8602) (w 0x152625685488073 0x1362284c4ab0a11 0x12a426b44d98952 0x136e25484da89af))))) (q (q (q (q (w 0x622487c4ad121d 0x12942a141898236 0xbce16682f28a87 0xcd219bc2cf066d) (w 0xb3c1994335859e 0x62e08d818a8667 0x4ea107c11d041d 0xb441da413b8232)) (q (w 0xede16883b6876b 0x4fa0c3c11b030d 0x46409e413f8232 0xbc616682f0827b) (w 0x1242177c2cd05dd 0x47c2474491823e 0x124e08f8492891f 0x24ea3dac4750f69))) (q (q (w 0x474108493b8126 0x245616789148423 0xc9a452c11b1149 0x11b44914327859e) (w 0xe9e16883a69247 0x23e1c46f0f85 0x15ec00045778aee 0x15c62b880008af7)) (q (w 0x22b9c5730001 0x168c09040018aea 0x168e2d281208aeb 0x4822d2c5a70241) (w 0x16ac09045a78b52 0x8ce2e582328243 0x15aa16bc5f305ad 0x1a04119456b8d1e)))) (q (q (q (w 0x164e31b85928467 0x18ea2cbc6370b2d 0x19f42fd45a98cfa 0x16be33e85ae8b57) (w 0x18122dbc67f0b6d 0x19fc2b845cb8cfe 0x168e33f85a28ae3 0x15ca16bc67f05ad)) (q (w 0x19bc2d245738cde 0x17ce33785f48b4b 0x169a000c6570001 0x18b42ff45a78cae) (w 0x17ee31686088beb 0x15da2ffc62d0c31 0x18b42fb45778c5a 0x16d62f185b48bef))) (q (q (w 0x12422bdc5e30af5 0xb4c247449185a6 0x124e1698492891f 0x123a248c49f0921) (w 0x127c249448f893e 0x126e253849a8927 0x140a2f1c3db121d 0x11e4346450388f2)) (q (w 0x1826430882a8c0b 0x86a30cc2e706f5 0xcac484462d82a6 0x18ee15382c68c6f) (w 0x93232bc7f90bc9 0xf6c29c466f8bae 0x3bc373467d8a6a 0x1a0605e86e68cff)))))) (q (q (q (q (q (w 0x136a346c6570595 0x5742be468f82e2 0xb2c3e085589057 0x21860fe88a08f83) (w 0x228605883a50889 0xdba484c3070809 0x17b4163490f85ce 0x25c649386e692df)) (q (w 0x1b9a32bc657058d 0x243c1fe497381da 0x17ba487c3a5085e 0x10fc4a749758772) (w 0x15ec30082f092ef 0x25e61d283fe8c03 0x160e16585830a31 0x242a4bdc00f0809))) (q (q (w 0x1c84097490b8656 0xede46a83b692fb 0x1e7246ac32b0869 0xe444a8497f85e6) (w 0x118c23282e492a3 0x260e1c8895c9303 0x144a4c2c7ed1082 0x13944bf879d0962)) (q (w 0x1fe432486130cb2 0x1c9419586870fda 0x103420d84fb0136 0xdbc2fe82f28137) (w 0x261e20d847d05ae 0x1b9a4c4c10f058d 0x894163498b8fc6 0x48429f826f0a4e)))) (q (q (q (w 0x17dc41781eb03da 0x222c20d847f121e 0x113c226898b080e 0x184c3fc83911306) (w 0x15ac2f687ed1082 0x1c5c37f868904fa 0x554090490f8e3e 0x262e1e283fc9307)) (q (w 0x1c923d3c3070f4d 0x261c17d832b0f9a 0x144c26384c90e46 0x1fb41d786131112) (w 0x17f423e840d0136 0x1c5c38f841b05ae 0x26e27d844d089e 0x10c6218806f12e1))) (q (q (w 0x1c944b8c49509e5 0x1c8c4c383250656 0x113422787170e3e 0x10c41db498d881a) (w 0x15ea218c7170e3e 0x10c421d80230d02 0x69c3ca832b06e2 0x263426485130a32)) (q (w 0xebc31386131112 0x103437f86870fda 0x19442fc847d08fe 0x1c5c38f841b0be6) (w 0x1c9c04d844d089e 0x26e4c2890f1116 0x10c62ac822d0a85 0x26c340c3910fd5))))) (q (q (q (q (w 0x15141dd85328137 0x10c621885528fd7 0x14d2487c0970805 0x52412e498d8a8e) (w 0xb1c4be82611286 0x263e15082bb0572 0xdba4c8c52b1269 0xd0a4c9c3510696)) (q (w 0x18ac22b499586ba 0x222c34044578be6 0x148c03a83b48c57 0x9c19b40758a4a) (w 0x17a19bc37306de 0x25430d499786be 0x242604c89088c37 0x17f430382f3066d))) (q (q (w 0x105420d82d70be6 0xb9c47d433788fa 0xcdc1a389931333 0x1c5c38f872109ba) (w 0xcde20f86b707d2 0x100a4b9c08112e5 0x2c44b9899b860e 0x1c7c4c38325088e)) (q (w 0x101c1f4844b0e2e 0x15ac2ae847f082a 0x261e39187ed0c26 0x16dc0908205030d) (w 0x17d4012819d0a4e 0xe942a584d30bfa 0x145c1b8897f09d2 0xd5c1a5890d0a26)))) (q (q (q (w 0xcdc3928987068e 0xfa41b486ff0e3e 0x1a2413e847d0836 0x1fb430986870c92) (w 0x18ac34083af1112 0x81604d871d0896 0x144c28c835712c5 0x1c7c26e83378992)) (q (w 0xd2c27245b78e2e 0x13fc4c1490d86ae 0x152c25b85130a32 0x217c30b80750a7e) (w 0x1c94246890d0bee 0x192444482050b6e 0x1a1c1d7867504fa 0x1bfc38b871f0d12))) (q (q (w 0x106c04d862b07d2 0x816340847d082a 0x1c9a30bc3bf0bdd 0x1a042038617040a) (w 0x26e04d871d0c56 0x2612102c2fb07f9 0x8ec2a4409b8136 0x1a0617f84c48c57)) (q (w 0x2364242498382a6 0x2616065829a91b3 0x12544b8835b1271 0xa7411b821c930f) (w 0xbec4c5499d853e 0x2044bc499f85b6 0xd0e1a184469343 0xb924d1c21904ad))))))) (q (q (q (q (q (q (w 0x6224d2c45f08b6 0x259a0c4c5a50b72 0xbf420145b98722 0x26a61068526934f) (w 0x97c12e8235043d 0x26b620384889357 0x13cc27c85070329 0x26be04c899a8a0f)) (q (w 0x1e861ef83610f41 0x24624d8c3c30881 0x87414c4919867a 0x1a2413e85229367) (w 0x26de26384be936b 0x25f200fc01f0159 0xa6215cc2b90576 0xb924bec2190322))) (q (q (w 0x86414d436186c2 0x26ee016805c9373 0x18624dec3c10a65 0x18941f68435064a) (w 0x3a4373461990a2 0x188c31483ef086e 0x189618084be81d3 0x241a4dfc3d71021)) (q (w 0x3a61d687ed01d2 0x26c233fc0330cfd 0xcec17249b18672 0x270e0d881949383) (w 0xcd23e8c3030fa1 0x26c24e2c85f0c06 0x186c20149b185be 0x186e38d84b505ce)))) (q (q (q (w 0x2aa4aec38712b9 0x19fa4e3c0130012 0x269422349c98162 0xbc617883ec9397) (w 0x15a24dfc3df137d 0x25435b49cd8bc6 0x273e203841f0806 0x248424284070fa1)) (q (w 0x1fb4420809b0e32 0x25763f6884112ba 0x274619f89c9088d 0x25024e9c33f129d) (w 0x26c38c83ad0c32 0x20444bb84468c33 0xbdc42c8941867e 0x186438e833f06f6))) (q (q (w 0x26c38c87270e42 0x19fc2ce437b8e36 0x111c1d280b107da 0xdea2cec33f1022) (w 0x158c4a0437b92a6 0x1f1230cc33f09e6 0x13ec30c83870992 0x3a438e833f09e6)) (q (w 0x222c1bd87230932 0x26c38c895d0e36 0xc0440640e98e4e 0x18661bb844086f7) (w 0x1f4433fc31f0b31 0x1f1618086250e42 0x18943e2831d0b31 0x12123e2c7210602))))) (q (q (q (q (w 0x1f144a247dd8fba 0x3a424d809b0e32 0xb5c2fe82ee8f8b 0xe641cb853d128b) (w 0x1c5c38f881f0d0a 0xe5c16b49538136 0x674273495d8bfa 0x55c09084ff0a2a)) (q (w 0x14fc2ac84b70bee 0x13241cc83970a7a 0x1bfc38b871f0d0a 0x1fe43388659091a) (w 0x1a1c32486890cea 0x254c24146858e46 0xbba4a9c7f90c5e 0x132430d848712ba))) (q (q (w 0x26c38b871f103e 0x19d43fc862f0e46 0x105420d84070d12 0x120a30dc3e912a6) (w 0x18bc30d888b0d0a 0x1f14391848d0ff2 0x3a639380e90e4a 0x15f230dc2db08cd)) (q (w 0x12da3e2c1eb03da 0x3c2267c4cf026e 0xc941c04953811e 0xd6c472495d8096) (w 0xc7418f87d091cb 0x1c8424a87cd0b32 0x245c29b49778602 0x1b9c2a2892f0f6a)))) (q (q (q (w 0x20404b89350d6e 0xc044b689130636 0xb6c1828598922f 0x1eda497c4950e42) (w 0x2541ff47b78676 0xe944ae843493ab 0xe1c1cd869913aa 0x1adc3f686290d06)) (q (w 0x1c64203888b083e 0x222c30b871d0136 0x3a6074893d080e 0x1a0e4b6852b0c49) (w 0x21123dcc7b90c71 0xb7c212493d868a 0x23c3da495d85b2 0x83e2e4820e93ab))) (q (q (w 0x19aa2e4c1fd0a51 0x30c49249d78bee 0x122238ac0b10e2a 0xc141c249258c6a) (w 0x1574428859c93b3 0xe1c24486390c5e 0x1c64074844b1282 0x614275459d8136)) (q (w 0x54c18284c293b7 0x277e1cf879693bb 0x22424f0c3d70789 0xe1c34c88918096) (w 0x1fe4317848911ee 0x278e04d87190e36 0xcda4f2c301139d 0x1fe432c847d0836)))))) (q (q (q (q (q (w 0x1c7c26e89e50e46 0x3a438e844d0e2e 0x16624f2c09b0e32 0x101c3908301133e) (w 0x1c8c246881e93cf 0x27a4186894493d3 0x113422787170e3e 0x126c4f3809b01d2)) (q (w 0x1c6c4f189e50e4a 0x1c74393809b0e32 0x19fe33f84be93c7 0x279642f85ab05e1) (w 0x1b9c03580c10af5 0x12c1bf83250876 0xe6434c82e70bf2 0x23dc1f783ed070e))) (q (q (w 0x18bc31186290912 0x1c5c38f87f90fda 0x113c04d87190dfe 0x278c1d680e9089a) (w 0x27921bfc71d0e4e 0x18bc31184890732 0x1c5c38f87f90fda 0x222c1bf49e58136)) (q (w 0x266a1bfc9e307d2 0x1eb4005862f135a 0xcfc1c3838513a2 0xc04074844b1282) (w 0x25ca4d6c09b0e32 0x274622289130162 0xce442389c90709 0x1c844e883b905ca)))) (q (q (q (w 0x4420149d18602 0x18bc244840713c7 0xe1c18e89d10f5a 0x126c31284c506f6) (w 0x3a42258301135a 0xdee04d871906fe 0x1c6c1bf888b0b39 0xe1c44749ad86f6)) (q (w 0x18bc2c284891392 0xe9422287f90fda 0x1c641bf80e90896 0x14f44b449c98136) (w 0xd4417389e5097e 0x19c4311848907da 0x27243fc87ed0c5e 0xdec38d84af01d2))) (q (q (w 0x222c39389ad0936 0x13ec49f437b86f6 0xcfc1c384f30912 0x1a143e9493f9282) (w 0x1c64264893f0e4a 0xdfc074844b0136 0x1c9c1bd87230932 0x24fe1b182e48d0b)) (q (w 0x2c4419855d12e5 0x16dc22382e50cc6 0x1c844a0833f1232 0x16de04d87190896) (w 0x123440f82e7139d 0x106c4ba85b70e4a 0x1c8c1bf87271116 0x11f4203837b0932))))) (q (q (q (q (w 0xdee0748685079e 0x15a41b1835d1089 0x24d429888230572 0x1c8416c82df0b32) (w 0x277c28b42b98602 0x15a41dd84fb05ca 0x1574444898f122e 0x122431c86330bda)) (q (w 0x1c8415c893d070e 0x1c7422886cf0896 0x1c641bd897701d2 0x26442cc42b98136) (w 0xc6c18e868286ff 0x15141bf82d9127a 0x25dc18087210572 0xae604d871906f6))) (q (q (w 0x12242ac85110595 0x1fe442087bf0bca 0x22c41bfc7ed0d12 0x7f438a42b98572) (w 0x1b9c38989270af2 0x1adc0408943012e 0xae4203841f0806 0x1c7404d87190602)) (q (w 0x14b449789bc8573 0x13922dbc4dd092a 0x19ac24884310a16 0xe6442f85f70b52) (w 0x21043df86490912 0x1fb43448687085e 0x222c2db872513ca 0x1c7c25782b90e36)))) (q (q (q (w 0x146c04d87190e2e 0x1c74226844f06f6 0x1fec21842b981d2 0x12241cc85f70cd6) (w 0x8c42aa45b78f96 0x15f413782c70cd7 0x179441781eb03da 0x17e434487f90f7e)) (q (w 0x1134227847d0836 0x1c8c26485b70992 0x1c74227844d0572 0x3a437f87170e3e) (w 0x1f0a15cc37b0a36 0x2c3738383070e 0x2c418089130102 0x3b43ed85dc8b6f))) (q (q (w 0x20404c86e70e26 0x10ac29d82f5080a 0x16dc24b87eb0a66 0xce405887d70d6e) (w 0x101c22084451022 0x112c3908617077e 0x1c6415c837b01d2 0x12c34c45b78136)) (q (w 0xc141c187cb11ee 0x222c3f0809b0e32 0x18d428c46838b6e 0x1a161cd88f70c6b) (w 0xe0a34cc6990f2e 0xb9435bc39f05f2 0x1c841de804b0cc2 0xb9402586b68cc3))))))))) (q (q (q (q (q (q (q (q (w 0x110429983390a8a 0x125c26486990cc2 0x3a422587210b3a 0x26c38c82b906f6) (w 0x16dc38d86830e46 0xfba04dc5b71116 0xeb41f640e9875a 0x26e490809a8573)) (q (w 0x1e4a1bdc7f91139 0x5dc273459d85ea 0xc7c0b684da8b6f 0x1a0e05c84368cc3) (w 0x100a2ccc4950b31 0xadc36846998606 0xf4c11546b788a2 0x3540ac81a506aa))) (q (q (w 0x40c37440d581ae 0x56615387b281af 0x6a413882290241 0x100c1eb8814834b) (w 0x241a115c8f10606 0x2fc2bd4355883e 0x7842ba43d38176 0x3042bb46ff83ba)) (q (w 0x7840904713817a 0x8dc14f41dd83ba 0x9c42be41e1853a 0x1c56065829c846f) (w 0x1c661f083d70a65 0xa7238ec04903ad 0x125438c471f8326 0x1c8642e87e28e33)))) (q (q (q (w 0x12f2391c0271229 0x22bc0ec44bd8a36 0x514260472583ae 0x10ec30e83ec8fb7) (w 0x13d41ae83408c3b 0xb6c21447e189f2 0x275c2184427884e 0x10c639a812e8853)) (q (w 0x1f023fdc04d03ad 0x12e23e0c1e70992 0x74225cc5590fca 0x11d40774145828a) (w 0xbdc17247e5816e 0x21760ec88c4903f 0x2c0fc81770302 0x2c447188f10102))) (q (q (w 0x1f5c45e826d087e 0x21ec41285e90672 0x7e640988c9110a 0x15a43e0829510b9) (w 0x17a4442881507c2 0x1efc45c485d880e 0x217427d84e50c96 0x238c18188f10016)) (q (w 0x1bac06586cd020e 0xc94203848d03f2 0x204c464843f087a 0xce43eb88bd04da) (w 0x221443d88250bd2 0x204337410788de 0x14ec2ee88f10cf6 0x1bf429c853303fa))))) (q (q (q (q (w 0x204c2578497020e 0x1f5c45e826d087e 0x21ec41285e90672 0x14da083c46f110a) (w 0x131c1f085590ade 0x131426188150936 0xc0404088e30016 0x9b408386f91226)) (q (w 0xce421f87d7117a 0x17a443d88851026 0x41e203846f104a 0xd8c27b8177116d) (w 0x2314172849b098e 0x20cc26284c30d2a 0x12c02783bf0772 0xcc4ab800b001a))) (q (q (w 0x22144228301070a 0x11bc41285e910f6 0x13cc419893e83f3 0x9843e0456f91fe) (w 0x1b3445f810904ba 0x20a40e280cb0272 0x13c34a88c503d2 0xe14019800d0096)) (q (w 0x2324201840710fa 0x7e41df84990ade 0x11bc18188f10772 0x221443d85e9104a) (w 0x196426485188213 0x42443e87d503d2 0x111c34a88c503f2 0xe1c3d0804b009e)))) (q (q (q (w 0xc0c201894f070a 0x20942f4887b110a 0x101447386188213 0xb941dc88c28bbb) (w 0x1866442887b104a 0x11140838099117d 0x18641bb83fd0f42 0xb941dc85e90bba)) (q (w 0xe7c412887b110a 0xdf21cec5e9073a 0xe0a2eec3030096 0x216422246198096) (w 0xb941ef84448c97 0x22fc04c887a8cdf 0xe74448887a8fab 0x41c3ea439d8bd2))) (q (q (w 0xc0c43d83fd080a 0x2c0844107888a 0x17a4181887a8213 0x23fc3d083fc8fab) (w 0x15ba408c8c71022 0xee424c87d512aa 0x22144098811077e 0x15be41285e910f6)) (q (w 0xe123eac23b0439 0x181a084c5e90212 0xc0c08445a58b4a 0x1462084c87b0bd2) (w 0x76c26484eb0c8e 0x440ec81d702ee 0x13c1c183871066 0x15bc1df88831192)))))) (q (q (q (q (q (w 0xb9417a8325095e 0x42419c88850772 0x15be43d88250bd2 0x2314139841f0f81) (w 0x23ec45e810d0ade 0x42419c82e505ea 0x17a443d88850772 0x15be412839d0d2a)) (q (w 0x17a443d81070881 0xb9c3204107904a 0x25c12e84050262 0x9cc13488bd117e) (w 0x198c2f687c904c2 0x132408881ef0a32 0xe7434a887b0736 0x2c40a439d8ade))) (q (q (w 0x244c4b6810708b2 0xe7437c8301110a 0x41e412887b0bd2 0x2214409849b0cfd) (w 0x17a41ce86f90602 0x7e4412887b077e 0x7e6083839d0df2 0x126c17280110d01)) (q (w 0x100c08488130672 0x41c1df83b903f2 0x1be41808825110a 0x11bc43d85e9073a) (w 0x4262b3829a820f 0xd820fcc9e10805 0xd86224844707b2 0x48c0cc4315862a)))) (q (q (q (w 0x14cc11d821a873b 0x20e41c144598a72 0x15be1df85388acf 0xefc299823b0a71) (w 0x17a60cf88a28477 0xefc11d821b0a71 0x23b418b866e8477 0x972303c40507fe)) (q (w 0xf5c2014641829e 0x13ca323c30311e2 0x1312331c4f91386 0xc541c0466f8602) (w 0xbec1724315870a 0x204609a88a28f93 0x2512409c1e90d39 0x19942934825859a))) (q (q (w 0x20ce2e281c09053 0x1e0a41cc2090495 0x211625384a90c4a 0xc0446f85671225) (w 0xf5c1fa88148acf 0x21ee18084c290bb 0x21f6006800f0989 0x1312441c2251009)) (q (w 0xf641e148858026 0x227614b825e9117 0x22be27a835d09f1 0xee01d80430d29) (w 0xec37780370d41 0x21c6438809a8077 0x1462458c2ed06e5 0x10c3f94395872a))))) (q (q (q (q (w 0x1bbc05a86d68fe7 0xe441b848b78e7e 0x22f6469856a9173 0x61e0c385770b75) (w 0x74245fc78b025d 0x634462c1d5001a 0x232637b812e918f 0x234e0a6809304bd)) (q (w 0x131246fc305002d 0x125426048e7892a 0x245e11e829891db 0x24860b4816503a1) (w 0x13d2497c2b51365 0x24f60c789358a0a 0x232e0c688cb0539 0x1ac248bc235122d))) (q (q (w 0x107c361493f883e 0x4341cd87de9283 0x250e31f84908fbf 0x97a1b7c32b06dd) (w 0x123439b4945829a 0x1f860c987e092af 0x1c724b4c15103ad 0x63446489738286)) (q (w 0x25d402481d492eb 0x2c00881d692eb 0x263e08387f892ef 0x14524c8c391090d) (w 0x26ce0f389ad8992 0x15d238ac2b70e29 0xcac37949c38b56 0x273e19584389393)))) (q (q (q (w 0x136a4e8c0cb0889 0x139a4ebc171063e 0xc5c3e649df8302 0x5c412e49e5863e) (w 0x26f42a3821b09b6 0x4c00a834105be 0xc1417f830712ca 0xef405449e7892a)) (q (w 0xcf41dec2e50153 0x125437b82ff13ce 0xcf447e82e493cf 0x248a47ec4950dee) (w 0x1a54088839b081a 0xd041ac835f00c2 0x1bc44b2816d11fa 0xbfc43e80091192))) (q (q (w 0x85c14b8191060e 0x1bbc173849513ce 0xf0247ec325060a 0xc1c17f82e5067a) (w 0x1bdc47e85390cfa 0xbfc1de48fd892a 0x125437b88fd115e 0x125447e88af0682)) (q (w 0x12543f543bd860a 0xef44b886f712b6 0xe3c1c58428915f 0x214444486710a26) (w 0x1acc20983ed0c42 0x5c41d283dd0156 0x1c642a284db0a66 0x24009895b078e))))))) (q (q (q (q (q (q (w 0x22bc3788965098e 0x1bb437b86f308e6 0xb9c24a851b0dea 0x25c427d83050dde) (w 0x2a44ad4009877a 0x12541de89710dee 0x2632004c2ff0012 0x5440ca40a9842a)) (q (w 0xbfe2a38535042e 0xe2e3df82690aa9 0x1254262812905fd 0x18b426242ff8012) (w 0x7041c585be877b 0x184374869503d2 0xc74190887d02a6 0xef429a853b09b6))) (q (q (w 0x6bc0c781910dce 0x5dc17f88c90356 0x13140b38131098e 0xbfe00487cd092a) (w 0x15f420c866d0a85 0x78c2ac855503be 0x212c44486710a2a 0x1acc136824b0ba6)) (q (w 0x1bd437280110156 0x77e37484c50262 0x8e40ef81510dcd 0x14d40fe8215046a) (w 0x232419082210a8e 0x1bdc28284db0cfe 0x13140b384c70a36 0x13d427d80090f9a)))) (q (q (q (w 0xe02004c49505fe 0x99c34641df867e 0xc7426d41e3821e 0xbfe20f86c084cf) (w 0xbfa1c5c41f0d65 0x87c12b42ff881a 0x106600486fc877b 0x16fe0b6816703ad)) (q (w 0x174e16c83450f49 0x188608181110d29 0x1cb2316c3910e59 0x11d441a46e78086) (w 0x3a623880e88f9b 0x1a2a41ac0991289 0x11cc31b468b88e6 0xe623d80388c6f))) (q (q (w 0x254a410c4751041 0x11bc3f6447988f2 0xede16883b690a3 0x61a457c2cf1389) (w 0x11c430e41878236 0x204608c88108c3b 0x22e215cc4710571 0x11b44c8447188da)) (q (w 0x23f623689509173 0x1422485c4731215 0x163402341b18362 0x2c4bd458d8ae6) (w 0x25460a689aa928b 0x20124a9c44b0889 0x123425b49718352 0xcc09881d692f7))))) (q (q (q (q (w 0x271625589389323 0xe0417383250c39 0x130434084da8c3b 0x27a60ca84f493cf) (w 0x1e3a4f5c04f0b11 0x13243c649ed8992 0x27c619584ea93df 0x15624f9c1931189)) (q (w 0x25c12c47dd8fba 0x27de1d6852293eb 0x4ba4fcc4a7025d 0x169c2ef49fb8426) (w 0x27f6067829c8bbf 0x27624ffc4c90aa9 0xefc29949d9809e 0x280e06584469403))) (q (q (w 0x2562502c04903b1 0x4c12e4a0793f6 0x8644a589a29413 0x51c4fd82589297) (w 0x1f142fc4a0b8022 0x34005825c941b 0x284627d8514941f 0x1122509c0970d65)) (q (w 0x53c12b4a15864a 0x254e1d28952942f 0x96412e814913f5 0x2600486fa9433) (w 0x8241264a1b8dfa 0x245c49089f8943b 0x5c40098a189243 0x287e0a484c1098a)))) (q (q (q (w 0x4ba510c2b10535 0x1d8c09746c58d8a 0x1d9409c872c9447 0x1ebe3d784b6944b) (w 0x1dea513c0b50db1 0x30c5134a29891a 0x1ca40c08738944f 0x41c1aa86ca9457)) (q (w 0x2e406186cc86ab 0x28be3c1812e945b 0x21401b81390afd 0x1aec34e87490dd6) (w 0x28ce19284e89463 0x181a51ac8330ad5 0xc7c3c94607877e 0x239430b43198632))) (q (q (w 0xefc22288dd0632 0x28de047824e8633 0x7140e080250bd1 0x12dc29d88609473) (w 0x160433a85550b8e 0x76c50848618f7e 0x263610b898c9423 0x5a49ac1911269)) (q (w 0x79c1644a3b85ce 0x282e505825c947b 0x12940ab822d0241 0x1ce409c878c845b) (w 0x7d251fc1c5104e 0x5ac0fa4a4182d2 0x1be20b5c06300be 0x1a32521c6c701f6)))))) (q (q (q (q (q (w 0x86429b468d84d2 0x23ce09488f2948b 0x1bc2523c14303ad 0x1dca524c6a3006e) (w 0x122c27d84df09e6 0x40c3784a4b864a 0x26261398988949b 0x15ac2f68a4d0591)) (q (w 0x124a528c107149f 0x17cc22684350756 0x193c328876b0b52 0x1d742798795067e) (w 0xe4427d8a4b0352 0x146428a8399072e 0xebc3f688890c52 0x1dcc245876d0ea2))) (q (q (w 0xe5c4b843ab820e 0x294221ac5190a2a 0x17922f9c4c90756 0x24ec503464f931e) (w 0x1dbc27a81910ca3 0x15ac526896e92e3 0xcdc243496f820e 0x105420d85f9072e)) (q (w 0xe641cb85f8940f 0x281c3f387d30a7a 0x1a2444488410f7e 0x124c08383af0fda) (w 0x9bc16187c50c7e 0x1c1c3b6875112de 0x8c42be44938be6 0x1efc2ac8555140e)))) (q (q (q (w 0x1fb434488891082 0xb0415e8107075e 0x1c1c3b687510926 0x17cc0f681eb0992) (w 0x105420d85f68927 0xe040bb8a328be7 0x241a4b7c04d03aa 0x10d420a87e707aa)) (q (w 0x293c165822904e2 0x1c1c3b68751149a 0x1a243df856b0bda 0x222426485190732) (w 0x12042ac4a07875e 0x41c50344818596 0x28ce3e2866c940f 0x292e20a82310a86))) (q (q (w 0x293e16385590aaa 0x144c3e984fd0be5 0x1d722f9c3af1112 0xe1c287839112de) (w 0x293c13781210be6 0x7b438d86a3149a 0x76c0f381ef03d6 0x19342f687bf140e)) (q (w 0x1d441d7856b0d12 0x124c24687070eda 0xb2a249c1070992 0x252c42a4a53949a) (w 0x29341634a5584c2 0x2966012818a94af 0x25be3ae838712dd 0x29660e08a590389))))) (q (q (q (q (w 0x171a498c41b1261 0x24c12e4a5b8266 0x146c1de4a5d82a6 0x29860a8896a94bf) (w 0xe764f3839d03a1 0x53c4f38123143d 0x298e4bb8640943f 0x25be45c896f090d)) (q (w 0x298a532c13f0381 0x53c4f3816d02e2 0x1dc42458a679076 0x193c1654a698926) (w 0x2934534885514d7 0x29be09e85c694db 0x7fc16385e51096 0x29b40f687c50546))) (q (q (w 0x1db4247863f0b6a 0x29340dd84930e0e 0x7fe53488550e5e 0x4c43e288391285) (w 0x76c163839d0546 0x1fe434685810bca 0x21540ff84dd0d12 0x1db45268a690e5e)) (q (w 0x124c3b8848b0e0e 0x29420ffc741020e 0xe760ff871b03ce 0xa8c2be84d30755) (w 0x123c31f839d054a 0x1d0424987070eda 0xe760ff871b03ce 0x14641c883050eb9)))) (q (q (q (w 0x4c426284c1098e 0x15ac32c85c50382 0x79c1ce81810ff2 0x122c3a081ff0e36) (w 0x7fe08384930ee2 0xf1c48d898305c9 0xe4442a85f70eba 0x20bc52983970732)) (q (w 0x1db43a8898f0bca 0x41c3b8848b0ede 0x123c31e8773149a 0x27cc38d439d8926) (w 0x1dcc1ce81db03ce 0x14f42a9439d83fe 0x13021d5c435082a 0x1dd41d584c702a6))) (q (q (w 0x295442a826f04e2 0x20bc52982c90732 0x263c2f286590ce2 0x122c383876d0ea2) (w 0x293408384930ee2 0x16bc09e443583fe 0x250e2ba85c70b6b 0x293c2aa82310a3a)) (q (w 0x14760f681e703d6 0xd2c20a88830b8d 0x25bc27487d30262 0x134428685110982) (w 0x175c326851d098e 0x1db43a8856b075e 0xe7452681070e0e 0x18bc39781ed03d6)))))))) (q (q (q (q (q (q (q (w 0x295c46281770ce2 0x287c42a898f0bca 0x1dbc24584930ee2 0x7fc0ed81ef0d46) (w 0x7fe21a81e70e36 0x156c15282a3046d 0x279a11bc1e70592 0x17da1cec4c10b7e)) (q (w 0x11043b54435882a 0x299c50387708927 0x16fe083868c8a3b 0x147628e872f149a) (w 0x1dac20a844d120d 0x198c11b833f0bf2 0x1c1c3b687510e82 0x141432848838e36))) (q (q (w 0x1d74360888312e2 0xe641c8826104e6 0x293441782cb072e 0x220e2f281070ede) (w 0x220c42a8a4d0ab5 0x147438d898f0bca 0x16bc53248838ee6 0xf543f349718aea)) (q (w 0x10542d7890714ca 0x15ac2fc85750b8a 0xb240c08237054a 0x8de2ad827104de) (w 0xe9421783250925 0x241c29184e50896 0x1534285864d0cca 0xeac1d786870aa2)))) (q (q (q (w 0x8dc3a08a550eea 0x7fc383876d0ea2 0x9c413782c9020e 0xe641cb8a4d0ab6) (w 0x17940838a4d105e 0x294a217c6710cb2 0x263c2f2842f04d2 0x10be28e871b1106)) (q (w 0x13443984f10701 0x124e1c3839b0d46 0x1d7228ec04d03bd 0x252a249c3910926) (w 0x223a291c2cb04c2 0x13439248738096 0x1a8c1c8875d029e 0x148c42a48838736))) (q (q (w 0xf2c48345238596 0x15342a885f7136a 0xa9413883ab0242 0xb2c1cb83990452) (w 0x1d44526882f0592 0x17940ff87070eda 0x16f21d5c6710cb2 0x9c452682c9054a)) (q (w 0x14541cb848104de 0x12543b884c90a32 0x1c1c3b683ab0eea 0x19c432c85e5085e) (w 0xeae3b98107131e 0x9cc24c8a5d0d81 0x294c291826110aa 0x10bc1d58741149a))))) (q (q (q (q (w 0x1c6a1d5c98f0bca 0xe6442a82371106 0x20bc165868d072e 0x1db43a88741149a) (w 0x263c33885e50e0e 0xeac21784dd092e 0x29545294237820e 0x126c4c785e5046e)) (q (w 0x8de21783ab09ba 0xeae264813b096d 0xba409887fb0eb9 0x13240ff8677096e) (w 0xa8c2da8574885f 0x17b42eb82c71072 0x14b43ae44818ad6 0x17e40fe89930a6a))) (q (q (w 0xb9c09884150b8e 0x12fc26087d312ce 0x131c28884d10f8a 0x1efc1638a4f0546) (w 0x1a242f685d70c22 0x1dd43a8856b075e 0x299c39788550902 0x41c38d8a4d095e)) (q (w 0x8dc0f581e703da 0x1402291c76d0e0e 0x1f4c20a850186ae 0x1d741c8892d1172) (w 0x10bc09881d7009a 0x18bc32c8645096e 0x1db43a887f9075e 0x1a8c0f581db03fe)))) (q (q (q (w 0x1c6c526810703de 0x1dc4264823703ce 0x11c2291c5230b6b 0x106c3ae85f90696) (w 0x259c019804d082a 0x124c3e281d70fa6 0xb1c39782a3029e 0x1c1c3b687510902)) (q (w 0x1a8c0f681eb03b6 0x79c38d8a4d03de 0x15ac2f684af046e 0x12543ba83af0c22) (w 0x98453188548903 0x1c6c0ed84810927 0xbba240c23703ce 0x12042da46c18722))) (q (q (w 0x12063b981070a46 0x76c24089f30e81 0x1dcc11b81e70e36 0x148e43e81d68903) (w 0x16cc2fa86c10be5 0x191433b842f0756 0x1d4408383af149a 0x7b40ed81ff0eda)) (q (w 0x91424081ef0d46 0x1c6c53387710992 0x17ca1d5c23703ce 0x1f1409085f9072e) (w 0x11444b345b58a7a 0x76c0a885228be7 0x148e11b81e70e36 0x293c2aa853f0b69)))))) (q (q (q (q (q (w 0x17b432287bf085e 0x1d442b583af0d12 0x7ac0ed87070eda 0x12040f786a303da) (w 0x1dc426483ab10aa 0x1c6c52681070a46 0x10d21d5c23703ce 0x4844b787d3121a)) (q (w 0xa8c286851109a2 0x1db43a882c7149e 0x7ac0ed81ff0e0e 0x146c0f786a303da) (w 0x293426e83ab0936 0x17b411b81e70e36 0x1efc1d7864d0ad6 0x41c3f688410d12))) (q (q (w 0x1c6c0ed84930902 0xeac24b823703ce 0x2312217c48109ba 0x1db4527850d0b6e) (w 0x146c0ed81ff0e0e 0x293426e83ab0936 0x17b411b81e70e36 0x1efc1d7864d0ad6)) (q (w 0x7fe08384810d12 0x98442a814f1345 0x125c217874103fe 0x79c38d83ab0936) (w 0x7fe24084dd046e 0x1c9211bc64d09cd 0x5340eb43ab809e 0x10ba21ac04f085f)))) (q (q (q (w 0x2fc2b6442f941e 0x11bc08186568903 0xe560f783948927 0x148e29c867d0781) (w 0x1f4a29cc03303ad 0x74a2dac10705fe 0x2ec24041d382ee 0x16de1db84368903)) (q (w 0x28322fac53b114d 0xcc0e9467d872e 0x1b0622886828d47 0x120a383c0890ad9) (w 0x60445e471b8836 0xed62ff83b48e5f 0x484247853f0a49 0xf42bb47fb8c7a))) (q (q (w 0x220e246852890ab 0x2582453c2710b79 0x125405448bd82e2 0x15641e885428153) (w 0x79c3d943d18aaa 0xdf6192837c92c3 0x1234343864909d5 0x77642a81dc92df)) (q (w 0x3224c1c2690da1 0x75a064c5730b2a 0xb441f94573809e 0x75c04d4595859a) (w 0x76c0198131037a 0x25a60278968940f 0x24ae047892b0a05 0x8942efc5df0559))))) (q (q (q (q (w 0x29361318574943f 0x762502c1931409 0xe443504a4f809e 0x7c40ea4a518736) (w 0x1ba252ac18d14a7 0x9cc35c46e78dce 0x10c0784a5784d2 0x7cc0a081d694cb)) (q (w 0x18a41f5843694d3 0x256c4e084f287d7 0x24561a5891492b7 0x1a6a2e0c1390b81) (w 0xaac2be49c18736 0x1fb41f5892694db 0x65c14c43eb920e 0x29ce134869a94e3))) (q (q (w 0x265253ac2690cad 0x79c4a344ef89de 0xe4431a88b8928f 0x22e42f5855a8c6b) (w 0x29de3bb8456932b 0x115622a84530bf1 0x15f253cc2a9058d 0x29ee16385f90552)) (q (w 0xfaa53aca750dd1 0x5241de43eb8186 0x12942508552877b 0x4c4130825c94fb) (w 0xa1e14381c294ff 0x29fe0e28a7f0595 0x2a063b5808f0e61 0x40c165884d146d)))) (q (q (q (w 0x189c1a48438909b 0x2a0e227868712ce 0x24c025815311bd 0x79c41948df8032) (w 0x2a1606187289067 0x7a543c0790149 0x1644048401f84ee 0x46c08c81c68123)) (q (w 0x9d410a89f4838f 0x1a360f3868c8b23 0x2a2637f85af027d 0x2a2e08581110d25) (w 0x1c6a546c153092d 0x10342ac471b871a 0xabc464455984d2 0x9a43964a8f8566))) (q (q (w 0x10c613484309523 0x1b5a0acc10b02b1 0x1d4c4024a938216 0x15da402c7770e12) (w 0x24b2062c0c5018e 0x17c2063c2e7136e 0x60432e49b78752 0x1a2e228868a8cbb)) (q (w 0xcc606083310875 0x1b4a54ac1ab025d 0x1d22345c74b0d16 0x17443f24a9793fe) (w 0x10c37545d188a2 0x3e448847e58e7e 0x5dc27d87e89533 0x40c08786b28fd3))))))) (q (q (q (q (q (q (w 0x2a7620f86be9537 0x130a54fc779025d 0x107c35d4aa185ce 0x121c1c88a9c9547) (w 0x4343594aa5890a 0x3f4348410d8202 0x198a086c10d0d2a 0xf542144663867e)) (q (w 0x2a9e00588b28d23 0x22da470c8e104b9 0x2aa607880ed0086 0x10aa555c67f0805) (w 0x21145554aad85be 0x99c1c14aab8602 0x2ac600889e6955f 0xef2555c4af1555))) (q (q (w 0x12a425f43bd824a 0x2ad618084029567 0x19c41cb83990d21 0x1fe43e989071016) (w 0x2dc3a146918992 0x1ed436c4ab78da6 0x5b426047b59222 0x20dc0e149118292)) (q (w 0xc662548318906f 0x22c2116c1190459 0x11cc1b7447788ee 0x1b0623486c086df) (w 0xcc2237c46f1531 0x11b4498433188ea 0x1406251850088eb 0x81a458c75314ed)))) (q (q (q (w 0x11ec3f94207823a 0x11a623485d088f7 0x1c6a214ca7d0851 0x11cc4e7446d88da) (w 0x3e607c846888e7 0xf0c1ec82df0685 0x3c0fc43439126 0x132434241f9928a)) (q (w 0x17460d5819688d3 0x218a2cac5950ea1 0x53c4f346858282 0x1d0620687408e37) (w 0x2ac2000c001041d 0x18943378aab02ce 0x81610282e482cf 0x167a107c40712f1))) (q (q (w 0x11a434a4625881a 0x1fce08088f688d3 0x1f02431c18d025d 0x79c0e0493184e6) (w 0x273e08786ba92f3 0xb9253bc4fb0ad1 0x1bba54cc2f5108e 0x112c46c4aab8722)) (q (w 0x23662248447074a 0xf42492c9250a31 0x40c3664a339466 0x40c3774ab18216) (w 0x2aee23084449573 0x15b255ec1030df1 0x88c5064abf80da 0x2a0c23583990792))))) (q (q (q (q (w 0x17cc36082c7120e 0xa9c22881590172 0x1fb431487f90bca 0x88e03783b68173) (w 0x10da1e4c2a50af9 0x1fb43148907041e 0x14a2107c9270102 0x220a2f9c11d023e)) (q (w 0x242c37d4883875a 0x9d412c4a0d8dde 0x2b0e24689f09583 0x26da562c1030ded) (w 0xcfc18a49b78762 0x25ae0a9896a862b 0xeaa563c2191045 0x5a443143ab829a))) (q (q (w 0x87a564c1d703b2 0x494091825b1432 0x87e25484db13ae 0x286632383c511e1) (w 0x19fa565c3dd014d 0x79c28a467f9566 0xef645e83bc9567 0xd6e1ad836709e5)) (q (w 0x1cfa3e4c7c90f25 0x1fa1cac69d072a 0x1fe05380ad047e 0x1f3a53ac10714e9) (w 0x283437947cf801e 0x41c0618436941b 0x2b3e1d2890a959b 0x842107c0c3041d)))) (q (q (q (w 0x40c3794ad180da 0x2b5608387ee95a7 0x2b5e37980f70db1 0x241a56cc0fb0d61) (w 0x129c4e24adb820e 0x8164438204938b 0x2b345064add874a 0x2b86083896695bf)) (q (w 0x2b6232fc7cf0cbd 0x235437d4ad981ee 0x2b8e1c8875e91ab 0x41c48586830dc1) (w 0x1b8608386870c4e 0x1bec1ff80810f69 0x28b43708473074a 0x1fb42c286870c4e))) (q (q (w 0xbf447d46e1820e 0x25364a686be8f6b 0x1b063af86c10dad 0x2e2370cab10dc1) (w 0x1d3c38286d71572 0x2e637081070ec2 0x2ac405c85b90ebd 0x116205cc1070896)) (q (w 0x1b861d283ff012e 0x81404b849708b1 0x2a9456f83a507fe 0x1a1c3f686271082) (w 0x2352516c1070502 0x28b246ac107159a 0x28b623184650896 0x8141d287ef11a9)))))) (q (q (q (q (q (w 0x41c23184650896 0x2b7c3708a9a840b 0x41c14086870c4e 0x28b455c8205092e) (w 0x16e205cc0b90896 0x112c05c875f15a6 0x175407640b9820e 0x158c4c34205820e)) (q (w 0xd9c3f584668bab 0x186a1b3c987092a 0x41c107461b85b2 0x83e08389671556) (w 0x1d7c083844b0b71 0x269a107c44b041e 0x258c28c46e18132 0x23f42648415125a))) (q (q (w 0x1b5436f846d0722 0x18a434186c10db6 0x1fe43f6862f0cb2 0x119c1a38ad7020e) (w 0x17542f783a507b2 0x2e410784dd0896 0x1b0656289808d07 0x19da36ac1e70589)) (q (w 0x24e433a848b1332 0x2a6c55e85630d12 0x1b042ea82dd08ca 0x41c05c820f0d06) (w 0x83e09880168173 0x1d8c4438acf0f0d 0x241c47e8a928d07 0x2e4203844b020e)))) (q (q (q (w 0x101c47e894c8d83 0x23f43b147ef820e 0x112c20387ef0fae 0x2e636084650172) (w 0x1eca360ca570595 0x41c32b47b3820e 0x1acc08286cc8caf 0x23a4459410595b2)) (q (w 0x218e10b88628fdf 0x1baa443c9771335 0x218c14d48d58206 0x54438e4863853a) (w 0x10061d2840091d3 0x65a4a6c415076d 0x2644594963805a 0xc1c418499982a6))) (q (q (w 0xc1c0a884c4934f 0x2a4e0f38634945b 0x17ba566c1db1189 0x2182567c3d907be) (w 0x122c3d7486184d2 0xf641f28a448f5f 0x12141c4894c87b3 0x1cc3758103090e)) (q (w 0x18bc314846d08e6 0xfa448587f90fda 0x1cfc3a587450896 0x2e43a1851b020e) (w 0x106c2f68a7a87cb 0x18e40f581ed082a 0x132445c86350fba 0x1cfc381844b068e))))) (q (q (q (w 0x1b4c085873d0e8a 0x41c05c83670e92 0x11b4567846688db 0x2e4394826907ca) (w 0x1fe611885de88db 0x17b43df82c7152e 0x18e431881eb03da 0x40c26488b90c6a)) (q (w 0x1d1439f87030dd6 0x1d24069872904d2 0xf9423685d50896 0x1a0c3bc446d8172) (w 0x1a0e08386888c63 0x105431380890b6d 0x1a1c4938a83061e 0x2dc0838967120e))) (w 0x1d843af86d70dde 0xb6f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616602537183590800834570),(4,133606165790750),(15,65288746528717261354746001),(28,10551893412126692425745),(29,113259361722383),(58,916177787583101432530488442964),(63,65289816399338940839149704),(72,14462634693044667080722),(77,11677712430),(84,1094503917570941109),(92,8966113035201688485947),(98,14942272563558670942235),(99,13577844094016214917191),(100,222849156487367541195838472202),(106,212523165492200682788326650029407069528578917757329434),(107,12214255649),(116,12618090910408166268950),(124,409871548636438542),(130,10470228001),(131,95),(132,121508585685146),(134,10201727009),(144,14905419600110310195234),(157,1324087980348211239),(158,1324114368627277863),(159,1324114369164148775),(162,1040428282691272873),(172,51681006321693),(179,127008761372879),(181,62870562861605474578579596),(195,19949416053143706691321866),(196,2150183021712667094620374800023562),(197,10994736881380184383498),(210,14905460158896376586274),(216,130307833036971),(227,166029410197518),(233,792729752825872427),(238,2028404384168196360188290884845583),(239,1058466322915647630),(240,102816485294234),(241,51680737886233),(251,11879694480),(252,1089990971020722319),(255,1753174),(258,16926990787607296603275286),(259,247607957310063223078939590666),(263,891795199122014247),(264,282280554095039643588122443794),(271,599233407466489758337000063126),(273,282280555275775397087943393303),(277,1026938926433222798),(278,1819518574713471015),(281,126034796609696959604080660),(283,1914089222441812010),(285,8966135553749580988598),(307,15638077608),(317,12416630936),(318,3449203),(323,91276150149420264703877134),(324,7505387856700126030729720984199195),(348,12618090910408166268998),(363,14499591248083033849922),(375,1468220762757857351),(376,6937391252185562137352696987500616),(377,1468229559387750471),(383,14362542169),(394,8670996655768945770638),(396,1094502817254269082),(403,247615514018881117783834509330),(406,127007620407462),(408,12765628834200420605963),(409,12175256455500821782538),(410,12175328513094859710474),(411,7464189208565672839403260449718338),(417,8929278094399113904282),(426,1089954680358535200),(429,129207784677581),(432,8412701700842472407194),(435,601709892007988350497647607964),(439,12322906976431257542726),(445,56631157784632),(446,936862535235256395),(447,51682952544288),(453,10201276446),(458,13577731482037714223162),(462,1040455770481934478),(467,247615514129579597174357114890),(469,1053956124741918895),(471,3473502),(474,14942268070955837972498),(475,282280555275775397087943393298),(478,8929264587446643253417),(484,123616354679162591376637986),(488,13873626945170107203636),(489,15089733922307694649371),(492,1094496219781619895),(498,73450877613230597279957178),(501,28413151371728746969301023),(512,972895727079022663),(524,129208119345182),(531,14564376728),(532,930965367765784113939005112386),(535,101167352119471),(536,819754099772031033),(538,113811735838895),(554,15052993575241854238749),(555,247616118703174372530829410332),(556,1094498968359354550),(564,43525129958792581162991646),(565,423371354281492506),(566,73450397984372232077918390),(567,1288061931101593622),(568,183623744045070),(569,12765628834750780792858),(570,193519348686880),(571,12322888959833724805134),(572,10551929453568162258958),(573,355810211233259542),(576,14351864159359312584731),(583,194620672491619),(584,194621209362531),(585,4026990623),(587,15705358563),(588,16242229475),(589,16242262243),(604,3837386686476415598630),(606,124807925784691),(615,1612345298024587305),(619,15638249672),(620,15638249640),(621,15638003880),(631,130305953980587),(640,32947139713123221101887532),(641,10551929453568162258970),(643,8670987640872774353070),(644,130307833036972),(654,8670956117324985655441),(657,1094498968896454834),(662,134706483552362),(668,96768768655375),(673,1675403390463148084),(676,134706416484532),(684,206715166056503),(685,175925618925600),(686,3547423),(691,8523422700980246069390),(693,3539038),(694,1751936541212688394),(695,1094498968963571890),(696,1769950939722170378),(697,113811266068646),(698,14315123789751604543522),(699,1823994135250616330),(700,423369154989801494),(701,1842008533760098314),(702,15089887040847405711394),(703,232747236229651964539936358414),(704,3449143),(705,468418345470132256),(706,3514655),(707,3547451),(708,114363102060686),(710,193138595101796551330933891082),(711,3514641),(712,1094492919233421465),(713,3514649),(714,1540348726613663766),(715,3514653),(716,8966176092744169619654),(718,8966104026902922125513),(719,963869287847886934),(720,1058448728514674830),(721,14499591230488700059682),(722,12212194965348715659298),(723,14794739135668052885538),(724,3187043),(725,3187015),(726,133606032556210),(727,3186983),(730,117657945374752),(731,4422075372044562966091552763863072),(732,51683221168160),(734,269902968788123804504984715298),(735,3691380768),(736,3800452647788931833870),(737,2744623),(738,3547439),(739,170427993702438),(740,1666430276136091730),(741,3219787),(742,2892087),(744,128654740144299),(745,1053962173465305230),(746,8966176092743700005070),(747,3547447),(748,2629947),(749,423371354281426970),(750,968388282987135121),(751,247606446115881701997610811420),(753,16443400371),(756,2028404386888390116774549011972106),(757,2892097),(758,3547457),(759,14497276114),(760,247613398103517356855681761290),(761,203417369329699),(762,206724629602360),(763,14942313105852063088706),(764,15052993570294320398402),(765,3318091),(767,3318099),(768,252563344724350999822212415498),(769,3187019),(770,396364600662482975),(771,8966144560948835467414),(772,963872580207853600),(774,184175177629744),(776,3481935),(777,3514703),(779,133605361385687),(780,114363102445713),(781,121510666248348),(782,4219253764885110406635521900691482),(783,3449175),(784,1179681),(785,3514711),(786,963869287847886937),(788,3514715),(789,134706416484531),(790,113261912137782),(792,8966171588044359581788),(794,468424944083402784),(795,100949254004974105169363023),(797,1441184320109936669),(800,1040432681274695830),(801,197367639392326),(802,3481959),(803,118211795869846),(804,3416427),(805,1026941125658214554),(806,3481963),(807,321),(808,8412557571909225906329),(811,4026990624),(813,1094495670428688586),(814,94904624852840169098043423),(815,65289927295978364233457804),(816,15638143153),(817,8670987648569691291822),(818,3416435),(819,1053962173465280654),(821,1693410638590050357),(823,1040455773166624934),(825,11142297321521979711530),(826,3449191),(827,196819494387782),(828,114363101986887),(830,247613398287984797593985490978),(831,127008761389254),(832,127008761258150),(833,420),(834,8670811988390934077609),(835,3407966),(837,856725236208822013031818412063),(838,51680737878048),(839,15638003897),(840,34458186338707761336434720),(844,118761685901462),(849,792729752825061391),(859,6973711533054328791094),(864,1441251946517626912),(866,810742502202212376),(874,175925887434799),(880,118761685852343),(883,927841582420713487),(895,14315123789751940145186),(899,117570471175457090184601610),(905,14942272563556993196059),(906,120409073991837),(908,1094503917571219669),(909,1040455771018879144),(910,96768768655505),(911,1058449279075868826),(912,188572150399007),(913,32039412254177977467813903),(914,1053944579131490446),(919,3948026603128125538351),(928,117660227149882),(969,1094495120471548102),(970,1639370194860736556),(971,11678122033),(972,114363102445719),(973,1504246261309063238),(974,183623744045126),(975,196819561537571),(976,125359158403281),(977,1026937277300465809),(978,113813011112078),(979,127008090284185),(980,129206576603341),(981,3383655),(982,3383583),(983,1364715488643178534),(984,126454038577241),(985,4026925088),(986,1026938926232314009),(987,1058459725644046478),(988,194067560792096),(989,157783677075488),(990,102816283074587),(991,3449209),(992,463919143889264672),(993,3246987262537337356310),(994,1842027226665984034),(995,207264921813040),(996,601708682971479263127449272524),(997,2891870),(998,12765561280205473407007),(999,14497276047),(1000,118761685909711),(1001,51682952740896),(1002,134706416238771),(1003,1026940026482163865),(1004,2892063),(1005,1044962122311000233),(1006,3837346156280000479264),(1007,463922442423967761),(1008,8670987648019868377263),(1009,193519952723999),(1010,927843781712404495),(1011,206715971493976),(1012,8744526850458294542350),(1013,133605831139541),(1014,3506270),(1015,8966090515552404955286),(1016,3468397745861227175958),(1017,1585318751786754065),(1018,17594266599438),(1019,3837319114888812216342),(1020,289708194589033360018655952924),(1021,67133518563449852033142546417290903586),(1022,824256049930616982),(1023,1094478076094898346),(1024,9664339998),(1025,16309330098),(1026,539769061058762446553242501160),(1027,63777983365176),(1028,1026940026280878283),(1029,63778587394136),(1030,114363102445735),(1031,96722109052197495193927712),(1032,2089335797133173826439968242941962),(1033,837748699420827695),(1034,8412692695292820635790),(1035,1058439924568932382),(1036,56631157719088),(1037,1026937277166223559),(1038,15704342561),(1039,8523422699330979070151),(1040,10551947470165694996494),(1041,1040440377856114857),(1042,30226318708691662164000839),(1043,11142315338119512449038),(1044,1878064824006098994),(1045,123616539322239865447612450),(1046,1657373596508954672),(1047,1855534728892252192),(1048,127558852591791),(1049,238047421874214),(1050,118209782366383),(1051,232747236229669978938445873166),(1052,11437499272096421175334),(1053,1044962122311065775),(1054,102816283861146),(1055,55314591967526261657600136),(1056,3514721),(1057,3416379),(1058,125908511481958),(1059,120410416455834),(1060,3481903),(1061,3383607),(1062,3209985700644386029599),(1063,199018786103370),(1064,3506207),(1065,2547999),(1066,122406174417886809864421391),(1067,1040432131183337622),(1068,125359158419656),(1069,117659958714422),(1070,8412692696942356586638),(1071,14315123807345938333762),(1072,15533252941954410799142),(1073,73450656103665879947215002),(1074,1062978718233223343),(1075,1914089222441615402),(1076,1094504467595583658),(1077,2892111),(1078,968388282987126926),(1079,423388948615282714),(1080,13825851438),(1081,127007553347729),(1082,8486484121853924925523),(1083,196819494158374),(1084,28411823012470417455759374),(1085,1044962121573064870),(1086,15503999119),(1087,1053905541636317214),(1088,1089999759597133854),(1089,111829881547431942942285874),(1090,127008760971415),(1091,1040450275608232111),(1092,3481969),(1093,133055739773139),(1094,14295900304),(1095,127007553347726),(1096,118211460325521),(1097,1053962723422486682),(1098,7933032288087505485960),(1099,8486484158686758821927),(1100,3039543),(1101,65289669010057027776749704),(1102,6899906536318566621334),(1103,102816753819802),(1104,120960976576539),(1105,247607957051759260403119570954),(1106,264949393987766175309473579026),(1107,269902968788123807254300688418),(1108,1693416687716180024),(1109,1058466322848465038),(1110,11142315338119445266446),(1111,262473514573395310948597170186),(1112,65889888668765151050661916),(1113,1094477526070509718),(1114,175925551824928),(1115,927843788289327131),(1116,193520221151264),(1117,96218408665131),(1118,1040455771153162409),(1119,1089970077414260850),(1120,13651108582383788974135),(1121,1026941125658230984),(1122,11812593834),(1123,102816149790893),(1124,98967590600734),(1125,842269349196808334),(1126,96218677321870),(1127,11585073225236054728730),(1128,134706416500947),(1129,100617260753049),(1130,12482723873),(1131,1058466323049865370),(1132,542278793642907660631004151830),(1133,972895730905194646),(1134,1094495120404332698),(1135,1040445325658235025),(1136,968389380955103382),(1137,14430126247),(1138,1026942225639629000),(1139,1094503917571063974),(1140,127005405601937),(1141,118211594494102),(1142,1094503917638443174),(1143,99517681959056),(1144,118211594543254),(1145,12416557208),(1146,1094477526070542490),(1147,1585318751786762257),(1148,1094495120471548054),(1149,1026938926232289433),(1150,6174736463),(1151,1058466322915647686),(1152,6715398548333900587023),(1153,10551929440923711389721),(1154,1094498968359362743),(1156,127008023134391),(1158,1630361895557636173),(1159,972895730301067417),(1160,1040455771018895529),(1161,1040449725517127830),(1162,32039965665507388009103370),(1163,102816753819818),(1164,129207784661197),(1165,129207784562893),(1166,57180913598520),(1167,1099011914909311159),(1168,8375664084311025746090),(1169,3246987288378746650656),(1170,3837346154080440287264),(1171,423355959239458838),(1172,102815746965565),(1173,26296202859679909463449626),(1174,202317388120143),(1175,8929066404873380405418),(1176,463919143285162009),(1177,51682952732704),(1178,129207784399021),(1179,1058466873409683661),(1180,8707921672962785788108),(1181,12282306713),(1182,129207784300717),(1183,85772108242972),(1184,119856968712281),(1185,51509653890049695051188111275354030114),(1186,14430126223),(1187,202317387915311),(1188,423370803921633306),(1189,133603213639863),(1191,13960339658),(1192,1089973376687399062),(1193,120406858768467),(1194,113813011087511),(1195,8486321992267675230262),(1196,12349530290),(1197,8670996659617572446408),(1198,14564376781),(1199,109413689344166),(1200,51681073422368),(1201,8633859946850014077069),(1202,15571149026),(1204,127007485984943),(1205,127008761307319),(1206,1040450275608510671),(1207,4243233078744483184682),(1208,411078048925814595148352666896638757109794),(1209,96768768680081),(1210,6899893028269067477022),(1211,11812593815),(1212,166029410254886),(1213,13208386729564038815782),(1214,8966176069101918019757),(1215,100957333674372041009610824),(1216,125359158263965),(1217,100066027577372),(1218,986391685037965469),(1219,73450951463264434129682638),(1220,21475328025),(1221,8929206035155875692742),(1222,133605830910133),(1223,413),(1224,96768767614991),(1225,12322848430735546228806),(1226,414374600185864224),(1227,62871706699349633019265160),(1228,1094501717473976503),(1229,127008090284182),(1230,1089973926376063130),(1231,8929264583050610270409),(1232,118761684885527),(1233,1094477526137757862),(1234,1026942225773822109),(1235,127558852731055),(1236,13651113095329265180691),(1237,1089973376687325334),(1238,202317388111920),(1239,127008090284215),(1240,8929215044004330725581),(1241,202317388111919),(1242,522480785271013458),(1243,2332724718724998253256492586385418),(1244,1094478076094898330),(1245,53199119357155448965939336),(1246,9003105606939157643476),(1247,1058466323519676623),(1248,100065222467638),(1249,12064621012759039246370),(1250,1058471821144867020),(1251,972886933268275348),(1252,981843547941068830),(1253,8412701696994047139994),(1254,1062970472500002995),(1255,102264782405665),(1256,990912328639144093),(1257,129207314809039),(1258,86441553801713007995387935),(1259,15638143161),(1260,127007486197935),(1261,13355924648406880313355),(1262,127558852665527),(1263,13355929156955920621615),(1264,133055538471123),(1265,118761685827751),(1266,1094503917571219657),(1267,127008760987814),(1268,8707921672960638042284),(1269,114363102257303),(1270,133056342933609),(1271,128658296356969),(1272,13355924648408021327914),(1273,129205167063215),(1274,968375087236792473),(1275,13651113095330339184727),(1276,124806650757288),(1277,8412557571359201657000),(1278,981888085410529436),(1279,206715971493944),(1280,1099011914909573335),(1281,990912328102273181),(1282,1058448728514674833),(1283,51680335159311),(1284,109413756493990),(1285,8412557571909225906326),(1286,8634058124470709272606),(1287,12349530255),(1288,202326045761640),(1289,968374535332282392),(1290,120410617364555),(1291,1040432681274720431),(1292,1089990971021189270),(1293,127001244287006),(1294,11437499272096421175318),(1295,247606446115877198397983440924),(1296,102816485359770),(1297,927840490828922958),(1298,8486430115490425069607),(1299,981870484633411611),(1300,8486484121854260568154),(1301,8633913996085943459883),(1302,127008761372847),(1303,1035926881885814886),(1304,38219077783379907297194162266996858912),(1305,930965367765838141739759968290),(1306,423364756406353958),(1307,11437373169657520111647),(1308,411077715929231053555777641852316439298066),(1309,747680011046158407),(1310,175925887361056),(1311,747786514375139103323181146126),(1312,101716705263788),(1313,126454038577185),(1315,96768768680078),(1316,963849490866233359),(1317,35365286531785604236451874),(1318,117269494108169190139822114),(1319,113811198918822),(1320,13825605713),(1321,788225053955334286),(1322,842269349196734606),(1323,12215058489),(1324,747805852612901954708832616486),(1325,1396146124410445865),(1326,127005942538393),(1327,6863017558368784269427),(1328,127008761307311),(1329,1040432681274704047),(1330,86441664446142054620454934),(1331,127008761110703),(1332,824254950418817166),(1333,3758489632),(1334,123616354679158742280585245),(1335,93702598165046504173453352),(1336,8633923006042299809964),(1337,100065222270992),(1338,100059584921630),(1339,134155184078957),(1340,1441182670641168413),(1342,25233760344),(1343,792372905794208177751364730894),(1344,8043744286519219970071),(1345,423388397919535130),(1346,6863008500583537827867),(1347,55617266144289887205113992),(1348,2069053383902744706180982057000994),(1349,10470162465),(1350,128658095661223),(1351,851283145185796126),(1352,113261912113209),(1353,468424944083394592),(1354,1026919682966642856),(1355,13872987473606244515896),(1356,68916852360328629752225946),(1357,1245217),(1358,113259898937422),(1359,981883686357368922),(1360,127558852329543),(1361,102264782659642),(1362,12987435652983955357728),(1363,1094477526070509711),(1364,5801279234161369737517631954739222),(1365,13825089566),(1366,119310770569368),(1367,1049452525919731854),(1368,1277985),(1369,202317388120111),(1370,1040450275608486038),(1371,8043618171433854951451),(1372,13825064993),(1373,120410617389210),(1374,15435874337),(1375,14351864154961266008074),(1376,824258249557745814),(1377,109412029908202684592807978),(1378,1876001),(1379,8966158060200966676649),(1380,68915671633582329186009230),(1381,65289853522512868277403784),(1382,11745443889),(1384,282280554095039643588122443799),(1385,14630469665),(1386,347),(1387,119857237147681),(1389,6174736416),(1390,73450766910246507417010259),(1392,6174670880),(1393,119860592590929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561523,get4 s2561523 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561523 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac4313c1070b71 0x112c1f48ab10b6e 0x42c2dc45b78a36 0x112c2db872d0da2) (w 0x21842f345b7820e 0x13243968a250ab6 0x26522f3ca910eca 0x1324549468984d2)) (q (w 0x2b3416548618e6e 0x1f2e3e58aa4920f 0x1a22485c1070896 0x179e2f388610896) (w 0x2a6c506842315b9 0x7ea344c44b0206 0x6ac06c80dd00be 0x1f3c443886303b2))) (q (q (w 0xcb418f84d50642 0x1a3226ac151134e 0x135404d868d820e 0xadc22586311302) (w 0x13560838563130e 0x112c26a85b90e59 0x135608385b708da 0x18c44c087b51215)) (q (w 0x16e622585b708ca 0xd0443285e70135 0x119422584d50b72 0x41c2b185b708da) (w 0x18c4344898088db 0x118c232844b130e 0x13562db846d0ac6 0x14cc1d281031419)))) (q (q (q (w 0x2a6a2dcc44b092e 0x16e44e289810f6a 0x11942af846d09aa 0xd04432446d8b6e) (w 0x1f2a1a0c4650ac6 0x41c43744d5820e 0x16de4e486fa8ac7 0xd6e3f5835b08cd)) (q (w 0x157c48f8999092d 0x1c721f2c46d07ca 0x12dc1ca809b0262 0x1eac44481db03ce) (w 0x132431786330c6a 0x122c08587491172 0x112c369835b06ce 0x41c05c873f07ca))) (q (q (w 0x9cc26487dc86b7 0x1ed420386bb139e 0x26042ea87490dc2 0x11b4225835b08ca) (w 0x41c05c874707ca 0x10ac04c87ee8173 0xd9e15a897c86b7 0x16444fa8277025d)) (q (w 0x186c23382e106b6 0xf941b383d90432 0x1be21adc46d0172 0xec0f3883708d2) (w 0x34203805d0c42 0x22cc3f78a41000e 0x2644a5817710e2 0x1ffc05880d901ba))))) (q (q (q (q (w 0xadc1a089991372 0xf9405c836706b6 0x3b2003c10708da 0x41c07840b9820e) (w 0x3b608383ec81b3 0x1212078c1070911 0x41c0774341820e 0x3ce08380f281df)) (q (w 0x10da1adc1070871 0x41c2434395820e 0xf96083848287b3 0xfca1f6c10707e1) (w 0x41c1f743f1820e 0xfce083843a87df 0xdc2215c107105d 0x41c1b94371820e))) (q (q (w 0xdd6083837486e7 0x21e221bc1070afd 0x41c47b4439820e 0x119608385788877) (w 0x15aa233c107100d 0x41c3434469820e 0x120e08387ec88db 0x25221d7c107075d)) (q (w 0x41c4934485820e 0x12260838992890f 0xbc204dc1070135 0x41c3e942f1820e) (w 0x15e608389b48ad7 0x78a2bfc1070fbd 0x41c40541e3820e 0x16e60838a308b23)))) (q (q (q (w 0x1cba235c10708d5 0x41c4b745d5820e 0x186e0838a348bcf 0x17021f5c10707d5) (w 0x41c50345c1820e 0x18d60838a828c63 0x5622edc1070bb5 0x41c4b04159820e)) (q (w 0x1a2608386908d0f 0x24721bdc10706f5 0x41c5544691820e 0x165608385948da7) (w 0x24ca370c1071249 0x41c1bf471d820e 0x1cbe083881886ff 0x29923d5c1070fe1))) (q (q (w 0x41c46c47cb820e 0x41e08387f28fa7 0x94e129800b03b1 0xfb23eec1d50135) (w 0x16e439447df8c46 0x1fb600a8a088b73 0x7e23f7c1d70135 0x10742fc41f98016)) (q (w 0x298c04d4417882e 0xb1c13081db083b 0x145a3f8c2c9147a 0x18bc32c83d906ae) (w 0x26434c47f3872e 0xe2422783d88d33 0x202e4c080e6900f 0x1ce1e580730be1)))))) (q (q (q (q (q (w 0x17a22f8c1570381 0x70c035802902ae 0x171406c80ef038a 0xf622f4c2290aba) (w 0x6043ca481990d6 0x17c62f88970905f 0x17b416585e90591 0x27403480b88bd3)) (q (w 0x171453f40698106 0xa8c16240838bda 0x5fc2bb812104c6 0x7140e1813302f2) (w 0x18ba0bfc5ed0b8a 0xf961f28263931e 0xf9241bc1030df9 0x16407343e5881a))) (q (q (w 0x21862ae846880b3 0x193c162486581e6 0x21ae4c786588c9f 0x15a2437c275117d) (w 0x604242462b8c56 0x21e61508a7690e3 0x23fa45fc2a10f65 0x168246cc31b062e)) (q (w 0x53412e48f7829a 0x13160a784c491ff 0xae22b1c3ad0ac5 0xeb41f9490b8c46) (w 0x18542ae80ee923b 0x24960ec809a8c2b 0x149a30ac61506e1 0xdc07749279342)))) (q (q (q (w 0x1d242e087289267 0xeb41ca4949947e 0x25360588486872b 0xf624b0c27d0d05) (w 0x1c1c05c49678896 0x14624b7c0f7007a 0x79c2c1486b90d6 0x261e0c9890692fb)) (q (w 0x120a175c2eb0969 0x222441649938c46 0x14a2416c3af14d6 0x63c529499592c2) (w 0x240e07d89029333 0x2686098848b0981 0x121a1f8c99307e1 0x79c53549b5811e))) (q (q (w 0x20a6414846c938b 0x272608d811f09d5 0xeba4e7c6410135 0x98432b4a078c22) (w 0x261e4c3809a9413 0x20fa433c867075d 0xa7200dc01b0126 0x4a40fa483f92c6)) (q (w 0x19341d74a0d824a 0xe0c19c881e9463 0xf6240fc7a30702 0xe440784a358736) (w 0x29160a88a4e947f 0x219a529c019002d 0x218407748678656 0x299619583f294c7))))) (q (q (q (q (w 0x1cc43968739075a 0x29ee06c86e894ef 0x228a1a4c3490665 0x3bc147802502fa) (w 0x11b442184830b0a 0x102420585f882fb 0x10265038636851f 0x120a31bc2a70f65)) (q (w 0x15c40547df8fbe 0x8bc45140578042 0x1a404e815b0346 0x3b2034c09f0596) (w 0xc5c472409d874e 0x111204fc3810706 0x3dc31d415b819a 0x1a603482c6845f))) (q (q (w 0x1bca18bca3109d5 0x18ee15c83ed1502 0x202e3a18ad7101d 0x1f12407c2090909) (w 0x60430d48a38546 0x2082472c74d0f22 0xa8c2ba482190c2 0x28c60758707051a)) (q (w 0x121c23284811499 0x11a42c382071462 0x265e1ac8996840f 0x28fa3d2c33f0f49) (w 0xf6c2b44a319546 0xadc23089d10c56 0x2936209893087b7 0xdd202cc05b00b1)))) (q (q (q (w 0xdc21b405b8086 0x9d41098258886f 0x76c0f387ee94ff 0x12b425585689507) (w 0x2a9619583169527 0x187c56d895307dd 0x6bc0cb49538d06 0x64c27a4aa980c2)) (q (w 0x2b0610a8ac089eb 0x4ba566c1f10135 0x121a567c165113e 0xd641c14ad78902) (w 0x544064359870a 0x2b660268382901b 0x22ca56ec3a501d9 0x136a56fc0150026))) (q (q (w 0x2b9641184c3065a 0x14d421f85611371 0x8641a28497120a 0xa7c15b80ce920b) (w 0x22ac29184f10ffe 0xd641c28ae5120a 0x4404c800b0706 0x33a572cadf0432)) (q (w 0xa7c48b89f90566 0x51c4a584f10ffe 0x86412f800d1156 0x14b429a42b395be) (w 0xe1448284dd0566 0x97c006815306b2 0xace56f821915ca 0x29c2482c00d154d))))))) (q (q (q (q (q (q (w 0x151c2b088f31592 0x1a422a3c2190a6a 0x125c26184c70826 0x1d743b182610a8e) (w 0x29343b244138d7e 0x227c0d68a231046 0x240c05888f51372 0x26c2ad85e50f5a)) (q (w 0x1bbc07d84130b42 0x24c04c86bf0eba 0x98456f82191166 0x25e207dc9051296) (w 0x9040bb891f0f5e 0xd9c5114413922e 0x252c3b284c90826 0x53404d81470262))) (q (q (w 0x104e15980fb02a6 0x15540bb88330cf5 0x14ec2b087ff0992 0x1d9420984970a6a) (w 0x4c40a681530136 0x252c13082b301f6 0x27e42d640fb8432 0x86447a81ad159e)) (q (w 0x97c4dc823d02ca 0x26c20d6c21904b2 0xa54462441388ba 0x1424094892e8a8f) (w 0xce41c241298362 0xd022d6c04f0606 0x103407847af881a 0xb6c1dc864a9047)))) (q (q (q (w 0x15a41ae85089067 0x1114223818d0bc6 0x4521aec29d0536 0x18e03180610032) (w 0x261208ac55b0135 0xb643da4509856e 0x20ce17188328f6b 0x94a0c4c11b0311)) (q (w 0xb440394253852e 0x18ee1f4863a80e7 0x20ba479c2d1136d 0x64c0ea41a18342) (w 0x1ed616e87b4905f 0x3ba10fc31f043d 0x13c523431f92de 0x240e002817491eb))) (q (q (w 0x247e15a82b113f1 0x25a40b6804f155d 0x1ba2418c3051062 0x76c29c492f84d2) (w 0x25a63d188908a73 0x5124b7c2730d75 0x1cfa3edc7db02da 0x2616377875f0186)) (q (w 0x23124d8c0c314c9 0x58c3fe418f831e 0x3d40728ab08ffb 0x26e60f7882c936f) (w 0x1c724fcc2690e51 0x15fa3d8c7650f62 0x1ba4359869504da 0x7bc34a457f8df2))))) (q (q (q (q (w 0x1a140b489a2948f 0x2a7449841418282 0x29aa342c7650d7e 0x2a940044a4d84e6) (w 0x38a004c6ef0de6 0xbb40764a7181a2 0x111c4458448954b 0x1cdc04786f89117)) (q (w 0x1e5e3cb87b2954f 0x27d4557c2730d65 0xc3c06a49f584c2 0x103430b81fe81ab) (w 0x7cc464430f880e 0x4944ba8acf83e2 0x220453086f892eb 0x219c32486ef09ce))) (q (q (w 0x2b9637d849b08da 0x101c049892f08cd 0x90c05780a50a76 0x177c44084ce8487) (w 0x2b944f384ff0df2 0x1bec37a86e50936 0x125c41880089103 0xb14440898d0916)) (q (w 0xebc4c786450bca 0x90c13082750dd2 0xa0414c81770392 0x2637981db0442) (w 0x24bc052808108c9 0x84c11a81c98dd2 0x34c065800903fa 0x722004ca8f00f2)))) (q (q (q (w 0x288444f81fd0426 0x2812004c0790012 0x205c48b80a50022 0x15c00482810376) (w 0x2603c8a8f0dee 0x132413084070d21 0x25dc37c80a5014e 0x2403c801911d2)) (q (w 0x12400c89ba8013 0x2456788c900af 0x3d454d89751562 0x7264c980e88013) (w 0x886264860d08ed 0xdd2121c8b50e71 0xdc2162c3af0c22 0x123433b43758656))) (q (q (w 0x8fc053447785da 0x289c55b423f815a 0x205e15386d68c1b 0x1cc2440c1810bb5) (w 0x27cc04d48b5950a 0x25d60f38516922f 0x1df43b584770ef5 0x6d402f81f68ed7)) (q (w 0x281641284b4836b 0x17e2358c2730d61 0x55c25b4a27861a 0x22f44f34a8582c2) (w 0xeec21083fe917b 0x27944f18680951f 0x1d2217dc49505f6 0x1ce255bc74b091a)))))) (q (q (q (q (q (w 0x10342b5495792ae 0x26fc46c82e495cb 0x2b9e1df8944937f 0x1fa627987e909f1) (w 0xb92574ca4f0135 0x2b9238cc71913ca 0x30c1f949e5870e 0x23da576c3ad15d7)) (q (w 0x2a2c53548f7809e 0x984564889f0196 0x952577c1d703b6 0x222c1c282970026) (w 0x293c027836901f6 0x290c5264af1829a 0x14644f785e70d8e 0x282c04989eb070e))) (q (q (w 0x6340bb898f0cb2 0x13c0eb81db149e 0x3ec47b849b12d6 0x1b2a4f7c14d06d2) (w 0x20dc53582730ca2 0x2bbc578832513de 0x75c0ed8a4f031a 0xda407d804f029a)) (q (w 0x29ac1308af08ca3 0x1bdc2f380ff064a 0x1aa43c587830f0e 0x75c0ed8a4f02ee) (w 0x126c4b5804f029a 0x19441b480fb11ee 0x6a42d283328ca3 0x1b7a1a6c4a3069a)))) (q (q (q (w 0x127c24685f10556 0x4640ab834d09ce 0x17140e1861b004e 0x8a41d7864d08d2) (w 0x1aac1a780528b4b 0x2a140af83490666 0xec42bd88a50c16 0x7f42928529094a)) (q (w 0x5dc27181830532 0xebc32285a50236 0x29ac114846d0cca 0x14e16787b30542) (w 0x1abc0afc0370bd1 0x1e2438881838dfa 0x2a2c23482cf00a6 0x60e3ad818280a7))) (q (q (w 0x229414c83b10b91 0x12342f38a8502ee 0x11b433283af0c8a 0xccc0af86f88667) (w 0xa84535822908d2 0xebc32689c90f66 0xd2449986ec8693 0x1a7c19986aa8693)) (q (w 0x7fc23481830692 0x1ecc1508a6b0452 0x213c1d7864d1392 0x32c0ff8a8b00a6) (w 0xebc326842d0162 0x17c4199818280a7 0x66c52484a305a6 0x65c0e184e9062e))))) (q (q (q (q (w 0x8a4150829d02ee 0x26c1228a6b0f66 0x19344e484690b8a 0x222c1928621075e) (w 0x16142c7824500a6 0x26c24d896b0906 0x79c1b480fb0ca2 0x57a029c6510136)) (q (w 0x1bec07f815f83ca 0x1d643c2870f0d5a 0x194404d846900a6 0xaa44088a5880a7) (w 0x79c15585bb0d56 0x1a4c2bb83050f2e 0x22ac353869f0d2e 0x22c0198037007a))) (q (q (w 0x16142e281ff01de 0xa042418469090e 0x2a2c05884dd0136 0x60e19f888b0196) (w 0xcb4455868f141d 0x253c0a9830513ba 0x1e941d14197867e 0x1a540f287e90066)) (q (w 0x65c24c89190306 0x14c19f894f070e 0xda407d86510136 0x4c44e84f880a7) (w 0x22ac4458499002a 0xda407d833f032e 0x2b2408a41838096 0x97c12e821304c2)))) (q (q (q (w 0x280c00a80131562 0x216423485ed070a 0x5bc109827e832f 0x5c12f825d0032) (w 0x70e54d8ae482df 0x26c2b484fb12e9 0x5bc097814d056a 0x70c049893b14fe)) (q (w 0x19641c3804b03fe 0x53408a416f931e 0x64055801704c2 0x2ac42b582ff0126) (w 0x23441f083e713a2 0x17b41c3804b02de 0x1e8c1b480fb08d2 0x65a055c39f10b2))) (q (q (w 0xe7c02580ab06ee 0x40c312856a8157 0x4b4093812b0dee 0x2aa2055c3870156) (w 0x24a4343416f8ba2 0x1fb20b7c09b02de 0x12c055838304c2 0x293c08a419780a6)) (q (w 0x76c0318031035e 0x65c0258ab114d6 0x11a42f684130156 0xf6a08ac36901f6) (w 0x45428487150362 0xda407d84130306 0x14e02980ab101a 0xa740dc80dd0c55)))))))) (q (q (q (q (q (q (q (w 0x136c48f82db13fa 0x13c412f817113f6 0x223c4a7800b141e 0x126c4ee84a902a6) (w 0x2ae1b480fb12d6 0xe8c0b88a0f06b1 0xc140a9832d04ce 0x13b405540dd93ba)) (q (w 0x23dc0fb80dd129e 0xda407d896b0936 0x5c426c40ab80a6 0x27dc3b640dd8156) (w 0x129424f87770f12 0x60e20680ec822b 0x1fb41c1831d09ad 0x37605580dd141e))) (q (q (w 0x24d41d182dd13f5 0x3ec055849912b2 0xd641a2838306d2 0x283c3f6838500a6) (w 0x51c4818a0a8157 0x7dc0558123024e 0xd641a288f701ba 0x283c3f6838500a6)) (q (w 0x199c109895e8157 0x13c0a688f71592 0x79c3108a6a81bb 0x63409381fa8247) (w 0x53452780dd03ae 0x48c04d40dd809e 0x14c055826101ba 0x37641187708157)))) (q (q (q (w 0xdfc1cc85f70349 0x1af422686871366 0xd4449886c30d6a 0x263c32c856b15b6) (w 0x14c2368665022a 0xdfa091c2ff1536 0xbfc09186c704e6 0x48e159809b1536)) (q (w 0x5c4ae83e31035 0x49c0b1801b003e 0x24c03281b503ea 0x7d20cbc04b0032) (w 0x69609180930ffa 0xa840d281ab13f9 0x3d402981db0f66 0x48c05581970226))) (q (q (w 0xc43db816e834b 0xa720b7c04b0032 0x1840b781b7035e 0x3d408980cf034a) (w 0x12c00c8053032e 0x1cba030c1230156 0x120c42080dd03ce 0x79c3978abc819f)) (q (w 0x1841c380cf01bb 0x2a6c2da40618136 0x2ac03088df070e 0x2ac0258061111e) (w 0x84c13986c480c3 0x2a6c535826104ae 0x29a40eb81db14aa 0x2ac0258061029a))))) (q (q (q (q (w 0x27ec13a8254819f 0x189415c4123952a 0x4b43b7878b0ef2 0x22cc00b82e70246) (w 0x188c06780930032 0x29a40eb8a550906 0x14c030814d149e 0x11a2030c0ab0096)) (q (w 0x9842c140ab82be 0x48e0058588819f 0x23ec3d189970bb9 0x2b1400c804b0606) (w 0x57e049864701ea 0x1620b7c275150d 0x1e8c03d80a707be 0x26ec01681b300be))) (q (q (w 0x65e17c842480b3 0x6c00f801700f6 0x5bc02c812f028e 0x640af8ab1158a) (w 0x24c07a86210096 0xbe400e83228037 0x7e0f386e0803b 0x2a6a02cc09911e1)) (q (w 0x864291401b8036 0x57e024809a828f 0x26a0d2c3830dad 0x79c3ee41ab92ee) (w 0x7bc53541af83b6 0x49609288ee836b 0x6de0ed8ab10f65 0x79c0dcc82d0ad5)))) (q (q (q (w 0x7d62f781fe8387 0xe720fdc0111109 0x972109c87d02a2 0x279a12ac153117a) (w 0x69212bc4c102e2 0x136a0d2c3870722 0x260a0b9c32102e6 0xdea133c26104ba)) (q (w 0x10340fa427f881a 0x76c2c141f5880e 0x99c4be86cf03ae 0x1b5c04a84c90722) (w 0x266c00a83030dbe 0x7fc04a84030f9e 0x2ac4203840d127e 0x156c2f58a3e84cf))) (q (q (w 0xb76133837e8567 0x2542190c09311fd 0xc844c143238126 0xc8616e82610d62) (w 0x1fb413381a50ad5 0x1b3c4e2898304c2 0x283c4c141a58642 0x2ac40d282dd04c2)) (q (w 0x47c4f8870e834b 0xadc3ff42678236 0x6d607f81b485bb 0x47e08d811f09cd) (w 0x1c9a107c2e7041d 0x1b2c139810f138a 0xc862308a02821f 0x15ac226838d0bf1)))))) (q (q (q (q (q (w 0x2104403841715b6 0x20fc072432d8906 0x2ba199c1130196 0x84203805f01be) (w 0x116c4d28adb0f46 0x44c18a83330896 0x2cc2b640218196 0x2ce1328575063e)) (q (w 0x70a029c89100a5 0x1cec02980df870e 0x8437182ab0166 0x120c2c2810f0f16) (w 0x1a1c11482a104c2 0x1da401e8033138a 0x1d6c23485e90086 0x1e24388883703ce))) (q (q (w 0x20dc06f40218e4e 0x2afc43840538e4e 0x55c2ba8481090e 0x14c0ef879111ca) (w 0x8a4010874d054a 0xf401989c50d0e 0x11a42f480430ed2 0x1c4441b81e70eb6)) (q (w 0x2b42010c7270f12 0x239432e81570492 0x1eac39387890f22 0x25d2029c8370e9a) (w 0x194c42f87950732 0x113403788550ada 0xe0419287cd07e6 0x1eac061805309ba)))) (q (q (q (w 0x120c314874d054a 0x11b442183af1112 0x1a1c114898f0fe6 0x1da401e8033138a) (w 0x1d6c23485e90086 0x1e24388883703ce 0x55c52c40538e4e 0xfca059c5bb0242)) (q (w 0x15dc06fc48700de 0xe0419280b30e26 0x2124241862909ba 0x28643ba40b3875e) (w 0x2f424380810116 0xd6a0efc77f106e 0x2dc0e0851509c2 0xab40ab816108a2))) (q (q (w 0x18a405987910242 0xebc42488890906 0xcc4e286870452 0x17a40218769007a) (w 0x20dc0f3875b08d2 0x178439387890e22 0x72029c0530502 0x11341728adb080e)) (q (w 0x5ac2fc802f078e 0x14540898399098e 0xaac0d486e312ea 0x1e2c3c4875b0336) (w 0xebc4448687021e 0x1c9c0f3898f0fe6 0x15ec3bf8053106e 0x840ef8855007a))))) (q (q (q (q (w 0x17a401980430ed2 0x20dc0f3875b08d2 0x7638887270f12 0x15ac1e3831310bd) (w 0x741c387a310d6 0x1da401081df0ada 0x1fcc2f48043007a 0x1c440f3898f08d2)) (q (w 0x1c9c3c587890eb6 0x2f406f401d906e 0xdc2010c4830c52 0x1114192844b1032) (w 0x259c22040538892 0x18543d683250c5e 0x14e02980b101de 0x1e243ad87110155))) (q (q (w 0x1c9c00e86af106e 0x26e42b5401d8dfa 0x107c1bf40b38736 0x43e206871c81bf) (w 0x23a20abc8310039 0x1c74357882d03b6 0x55c3b483910166 0x16fa0abc01d106e)) (q (w 0x1c4426482691466 0x5ae4c786710f12 0x1e2438882bd1465 0x7061a985bc8337) (w 0xb2c28a851904e2 0x1c4415282a30336 0x284427a41df8f12 0x13240ef874d13e6)))) (q (q (q (w 0x196433884dd003a 0x1e3c41b898f0bca 0x7620efc1570932 0x743fa80330022) (w 0x22e43b442ad8102 0x74570838713d6 0xc4e4c7862f106e 0x112c16482a106b9)) (q (w 0x121c2f280b10626 0x20dc37e8081131e 0xc7e00e897703b6 0x12441c682e906dd) (w 0x15b431e831710be 0x1c4c22684330ed2 0x1dfc33380bd089e 0x1e443c4875b0e22))) (q (q (w 0x8c18f84830c26 0x2c24387f50626 0xab40bb80810026 0x1682009c8370dfa) (w 0x4c156c0110016 0x24c3654013803a 0xba613482730e76 0xc4e04080d90df9)) (q (w 0x29aa18fc9ed0a31 0x5ac0cd821104e2 0x1bf405c806d13da 0xa9415187bf0b0a) (w 0x176c34184850906 0x21ba0b5c78f0f12 0x8d442b433384ee 0xfc010857a868b))))))) (q (q (q (q (q (q (w 0xebc308832b06ea 0xebc308836f144e 0xc0443b878e8693 0x1da434186750eea) (w 0x2b841e7844f0692 0x1d6c3c488370ad6 0x199c20682e70e22 0x1da421681d70262)) (q (w 0x113c37e87910692 0x20dc2b58ae1079e 0x74388875b0f12 0x1e441a48769009a) (w 0x743c4875b0e22 0x2b8437e844f079e 0x5aa1a4c8370ad6 0x5dc3a680c302ae))) (q (q (w 0x20dc02681d5105e 0x77c2ed416b803a 0x5dc0c9874d0186 0x10cc23841df803a) (w 0x77c0ea803301de 0x1bf41a4816b0ed2 0x16141d78611003a 0x5ae41b8ae10906)) (q (w 0x5ac35788370165 0x2434258892c8167 0x1bf20b5c4fd0912 0xc4c20141d595ae) (w 0x137c25a82e706da 0x7543a641df906e 0xb9c20180810026 0x24b442f81df0f3a)))) (q (q (q (w 0x1c443c789ed02d6 0x1a0c33a87890eb6 0x1934308898f0cb2 0x101c2418585075e) (w 0x1dd420d8ae1079e 0x221c41b856b081a 0x1dd43c88407003a 0x5ae41b856b081a)) (q (w 0x115c090826f14f1 0x7ac0f684fd0bee 0x59c18f89ed0a26 0x106c3ba816b0ed2) (w 0x1e243ad8711081a 0xf3c4c786590bca 0x2cc41b856b15c2 0x1e3a059c7910936))) (q (q (w 0x1e243ad833702ae 0x106c26e898f0cb2 0x20dc2b58ae1079e 0x5412e40b38166) (w 0x1cec13080970806 0x76c20385bf14d6 0x1b2c20687750166 0x2ce41b856b083e)) (q (w 0x742df88ff0e75 0x4c41b8a6b04c2 0x1cec19186ca82af 0x740ab85bf04e6) (w 0x1dd20abc83714d6 0x20dc1aa840d012e 0x1b2a0b5c0b308fa 0x984463833301be))))) (q (q (q (q (w 0x20dc00e84030fda 0x37e009815703b6 0x20dc0eac40d06fd 0xc4e203837e83bf) (w 0x9840ef877501be 0x20dc00e801311fe 0x25440b5837e8027 0x23fa06fc837003a)) (q (w 0x4c06f826105d2 0x14440cd4013803a 0x9a416385110cd6 0x1efc41b80130e76) (w 0x2cc4c785e50d06 0x58c261401382ae 0x281c1b7401d82da 0x37e0d989208167))) (q (q (w 0x121c32b828508c9 0x5ae150856882af 0xa620cdc54d0cad 0x53c0e88a1701be) (w 0x77e0e8809a81bf 0x217a174c8e70025 0x4a18fc44d089e 0x228441443338ade)) (q (w 0x2a7a1a4c209101e 0x16e21a7ca2313e2 0x61c18b43559026 0x291c535435b8656) (w 0x2ba1bbc92f06bb 0x2be0b984db02e2 0xe3c28c82c30d21 0x10444c7865909a2)))) (q (q (q (w 0xb0e0218a6282e3 0x1d2207fc0ff0d55 0x21a4009438f8cee 0xe7e1df8012873b) (w 0x4a10ac2150025 0x14d40094217842e 0xec629980128747 0x4a1dfc5370025)) (q (w 0x146c2a443db892a 0xf8e28d849a87bf 0x4a1f3c5310025 0x146c10e44118a56) (w 0xf1628d83c4843b 0x4a209c5450025 0xeec00944178a5a 0xf0e28d83c28777))) (q (q (w 0x4a212c52f0025 0x237400942198432 0x112628d84988883 0x262a22dc8b30025) (w 0x1fac00944958a36 0x126e28d899e8933 0x4a258c7930025 0x166400944d7937a)) (q (w 0x137e2ce801289b3 0x26aa11dc23b0025 0x185c00944e18a36 0x14ae500801289c7) (w 0x4a296c94b0025 0x268c009452f8ffe 0x116622c80128a63 0x4a299c8f90025)))))) (q (q (q (q (q (w 0x181c00943198632 0x14de4c680128a6b 0x4a054c0a90025 0x146c0fc45238a46) (w 0x151628d8a1883f3 0xef210fc51b043d 0x1c00943bd8a36 0x152632d8012800f)) (q (w 0x4a2b7c8630025 0x1f24009436786ce 0xd0e28d83428b13 0x1f522c7c51b0c55) (w 0x23b400945998a36 0x4a628d81288b3b 0x4a07dc0fb0025 0x146c4ce41ad835a))) (q (q (w 0x16e628d89e08b4b 0x4a2dec9050025 0x2b7c00945c99006 0x176e56380128ba3) (w 0x4a187c30f0025 0xb7400941418282 0xbee17d801285bb 0x4522eec7190025)) (q (w 0x146c4a841158a36 0xc8e28d83228bc3 0x4a28dca8f0025 0x2b9c0094147828e) (w 0x4e56080128bd7 0x158648f85610745 0x29aa303c39f1125 0x123411b460b94ae)))) (q (q (q (w 0x8de3b28767075e 0x19344338a2909cd 0x4c430d4615875e 0x18ae264897a8c2f) (w 0x2b6a31ec3990cf9 0x1c7439f46478896 0x194e10488708ca3 0x1cb434d83010c31)) (q (w 0xc061c3871d0736 0x1eca16cc2d91559 0x9bc31e857d0556 0xe6422a837f04e2) (w 0x1cac380873301e2 0x98c3688453080e 0x2b6a131c6d10216 0x98c20386d10216))) (q (q (w 0xaae24386e884c7 0x38c03e82390535 0xadc1eb82630196 0x3f4323826313a2) (w 0x39203ec4070d72 0x117c4e5835f056e 0x32c39a87d70846 0xf0a03ec07d04c6)) (q (w 0x2b6c22589d107ae 0x40c1afc263080e 0x9c48e407d80fa 0x15b406080ef07af) (w 0x15ac56d830b063e 0x18a42c281c90116 0x18ec08184538906 0x1ccc0ff84830c46))))) (q (q (q (q (w 0x1ba4203872b0e02 0x28402f46198e62 0x1a6c01780e70096 0x1adc51f81070e5a) (w 0x15ac56d83870896 0x1f5c24188410206 0x98c20387350c32 0xdfa050c7310dd2)) (q (w 0x1ae407e840714ae 0x1f6374807d0142 0xbc4245816703fd 0x17f42fc83cb0af2) (w 0xb2415285a30afa 0x28fc28887370e5a 0x1cac38087330b22 0x263c31785e50e52))) (q (q (w 0x2b6c1a884830c46 0x9c41378311080e 0xf2416440a18a9a 0x14f41cc863d0bf2) (w 0x9bc13880a10aa6 0x1cac380873306fe 0x263c33885e50e52 0x3f62038adb06a2)) (q (w 0x17e4152882b14d5 0x14f429f819b0a9a 0x40c07e87e2820f 0x1ba4203898f0c5e) (w 0xdc2e0407d80fa 0x28dc41c86ea81fb 0x1cc441086e88337 0xe4449143cb8e52)))) (q (q (q (w 0x101447882e70e5a 0x1524192839f01ae 0xaaa30cc4e3080e 0x2c430c808101ae) (w 0x2164155c39f088a 0x35c26a46198e6a 0xaac30c84230896 0x14d40408a7a89ab)) (q (w 0xd0431c855d087a 0x112c20380d70e6a 0x1ba221ec0330556 0x10f422080b101de) (w 0x15743d0809f0066 0x35c39a83410c72 0x1354155844b080e 0xf542bc409f89c6))) (q (q (w 0xc4417542ab8752 0x255c155845705d7 0x34c39587330e6e 0x15ac56d835104c6) (w 0x1a0c33a840701ae 0x11061d682f0887b 0xd7c1ea80a10aa5 0x1cac399873108ae)) (q (w 0xd4434187bf01a6 0x98c2b5837f0732 0x28620380d715b6 0x28418f85ab0881) (w 0x2b6c395873303fe 0x15ac1cc86830c3e 0x15ac180840701ae 0x28606b84af080e))))))))) (q (q (q (q (q (q (q (q (w 0x1fe2180c4530c75 0x5740d18311020e 0x1b044c4869108ce 0x7fc3eb86b914ae) (w 0x187c2f286e90602 0x1a0c4c7856b089e 0x1ccc203873115b6 0x1cd406b872b0e02)) (q (w 0x115a083c26301a6 0x295c45486910622 0x98c069872b0e66 0x15ac1a886830f7e) (w 0x1f5c06b840715b6 0xc06083842d0e6a 0x1cb405089bf0879 0x1f4089869b0726))) (q (q (w 0x1cd418081ff084e 0x15ac083842d04c6 0x177a050c40701ae 0x7c0d481610452) (w 0xe444a3855b147a 0x18cc44486390bda 0x44c03e4107947e 0x270405082d904c6)) (q (w 0x1f606b84070ad6 0xa6c07182390439 0x35c38e872c8143 0x20e040808282c3) (w 0x15a2131c269058d 0x13d404d42d98896 0xc460988aa08603 0xd7e096821b0b91)))) (q (q (q (w 0x13021c9cac50f65 0x79c25484a70c2e 0x4840628778884f 0x1b7409a856908c2) (w 0x186c15082a3054a 0x28bc2ea815910e2 0x27a43c38181084e 0x12ac24e84ad094e)) (q (w 0x7f43a387550e16 0x49c04d81e70b92 0x1c92062c12b025a 0x101c34c87cf1272) (w 0x26412e826106f6 0xb8425684d7029a 0x20ec51784ab05c6 0x4ac1af84a70952))) (q (q (w 0x1a22170c12d024e 0xb842958625158a 0xd7c062883b145e 0x12b409384a7025a) (w 0x1d54254849d0256 0x9fc1308a5e818b 0x4b441d8a2f029a 0x12a40958127094e)) (q (w 0x9a40ea42e1818a 0x2b14170873503ab 0xb8e04c85e085c3 0x16fc1afc63d15c1) (w 0xa8415185690896 0x12b41bf8657082a 0x1d5438584ab093a 0x914093812d0862))))) (q (q (q (q (w 0xb8c39a44278256 0x1d1c3b78ac5084e 0x158a170c2e1018a 0x28bc3bc8883050a) (w 0x15a4260844b08c2 0x1b74150827d0262 0x5641c986830c36 0x12ac25484ad094e)) (q (w 0x4ac096812703ce 0x1512213c09b0302 0xd3c39a843d8132 0x11b430d86490272) (w 0x4b409381e7091a 0x1dbc04d81810256 0x25e42e1836e869f 0x1d8c09882e70722))) (q (q (w 0x1e0c42284c1097e 0x12a42538779069e 0x109c3b7809b0302 0xa842308568869f) (w 0xd3c0ac83930dba 0x26c4f481e70f0e 0x12ac25684a705c2 0x31606287470256)) (q (w 0x101c3b183870fa1 0x210456d88b907b2 0x4b409388c910a2 0x10c2170cac50256) (w 0x195c0ed8261085e 0x112c54982a10592 0x4b40938ac505c2 0xd3e4c785e50256)))) (q (q (q (w 0x1a1c15082d905c1 0x12b4562834f0136 0x1843b142e18956 0x42c0ea871d0e6a) (w 0x15a415b86dd0c4a 0x167c06284ab095a 0x49c096812b05c2 0x4b431240c58896)) (q (w 0x2b6c170812b024e 0x3f2062cac5018a 0x264c1f740fd83d2 0x49e04086f1081a) (w 0x10da01bc0370fe9 0xfdc34c412b83ca 0x187c17f83ee825b 0xe9404081ff0d06))) (q (q (w 0x2712096c093025a 0xe941f841e584c2 0xb862b9809a83d3 0x204206872107dd) (w 0x7fc0918387024e 0xeec4b44127874a 0x4aa1a7c0c5024e 0x1bcc35288970202)) (q (w 0xe4e20b83a28257 0x4aa20bc095024d 0x15fc08683550f56 0x5d449a812e8257) (w 0x4ac29b81f704f6 0x247c14c4355818a 0xf9c0fb827b02ea 0x26c1aa812b09e2)))))) (q (q (q (q (q (w 0xba4002834f0102 0xb9418e83850022 0xeec1fd800b06b2 0xfdc09684170fa2) (w 0x293a002c0c5024e 0x86c1c9412b89e2 0x4ac2b984dd024a 0x2c1c28011069e)) (q (w 0x14156812707f6 0x22343e84005825a 0xfdc1fd8005092a 0x25042b5412b824e) (w 0x1eac50e86e882eb 0x2041568aa314ae 0x86e52b89c483ef 0x11a42eb81f70136))) (q (q (w 0x22441c381750ad6 0x49c002812d082e 0x105c54d40058256 0x2c4554005800a) (w 0x1609383fb000a 0x4ae09383fb12a9 0x19d407e862b0d59 0xda07ec1390d06)) (q (w 0x1fd201bc6ab0202 0x25407e810d1202 0xde040809b006e 0x8c11380710001) (w 0x121c2bc85290512 0x35c39c89570fea 0x1a0c13e87010e56 0x13aa000c46d0c92)))) (q (q (q (w 0x115451a40719176 0x1d6435680c90af6 0x474105820900e2 0x18bc2bc8529094a) (w 0x1924341827d131e 0x76c0f1407188da 0x3f636480c98ae6 0x3f424680c90d8d)) (q (w 0x1fd4243802300e2 0x19bc0408095021a 0x2c01b800107c6 0xc9421683a50102) (w 0xee419c82e50612 0xf8c09580110cde 0x49c1cf812d000a 0x1e8c3cc4001818a))) (q (q (w 0x49c1dc83fb0002 0x16943754001818a 0x14a4275820902ee 0x11b443f827d0c92) (w 0x1ba437d86f90d06 0x10fc008866f0002 0xe7c1f1812b064a 0x14093812d074a)) (q (w 0xfec00586668003 0x600281270002 0x199a002c26902ad 0x24bc4e240118066) (w 0xfe42108814806f 0xf140034071818a 0xb92003c2df08be 0x31440440c9818a))))) (q (q (q (q (w 0x40606287d681fb 0x23ea093c0c510b1 0x31440a412b818a 0x4be062812e825b) (w 0x26920bac0c50f41 0x31426c41e3818a 0x82e062822a83ef 0x159a113c0c51301)) (q (w 0x3141b0422b818a 0xa2606288c284f7 0x2172156c0c50c95 0x3144fd42df818a) (w 0xc2606289ca85cb 0x15ba18ec0c51531 0x3142c44339818a 0xd560628a94869f))) (q (q (w 0x256a1acc0c50f45 0x31440f4361818a 0xc560628314870b 0x29aa062c0c50bb9) (w 0x23c2ca43938492 0x455a43bb8ea2 0x16c37643f792da 0xb3c16684830c26)) (q (w 0xb4416988c087f3 0x16e503805a87f7 0x105e16882cf15d5 0x16a1fdc96107f5) (w 0x16e3a782cf059a 0x109e16882cd07e1 0x10be3768ad5082d 0x1cf220bc4170dd9)))) (q (q (q (w 0x40c37643fb87f6 0x118455844318d1a 0x10c62188716886f 0x1bb2174c14b05d1) (w 0xb340c143bb8776 0x236426f445f85a2 0x12561cf833f0512 0x4b602783030259)) (q (w 0x19da24ec04f0415 0xb4c16686830cea 0x1f6c09744a78eae 0xf6c0c98537126a) (w 0x1e74522874e8953 0x12b60c98a448957 0x1d6418b81771489 0x129c16982cf095a))) (q (q (w 0x1d3a1fdc3fb0862 0xb3c16683fb0f3a 0xeea1fdc4830c26 0x188c20b87530476) (w 0x1cf41ed84830c52 0x10c425383fb0952 0x5dc25543bb848a 0x184c1dd8759062e)) (q (w 0xb3c16684a70906 0x117a1ddc43105a6 0xfee3a886830c3e 0x19d433b89090ead) (w 0xb3c166879d0c1e 0xe7c1dd872b05a6 0x1643a7441787f6 0x1cac1fd839f082e))))))) (q (q (q (q (q (q (w 0x10bc39e43fb8776 0xeec04c872a882f 0x10c41f887508863 0x10c604082d1059a) (w 0x1cac218815308b5 0x190c33b445f8776 0xb3c166845f0eae 0xeec39580fb05a6)) (q (w 0xb361fd8753082e 0xb3416882d31329 0x96a168c1fd059f 0xcc45584bd03ca) (w 0x1cac3768103059a 0xa143f841e58776 0x7f42f681e501de 0x214416784690b0a))) (q (q (w 0xeec39586ed0206 0x7962178753094e 0x204000894d11ad 0x1d4c376810303ca) (w 0x10bc3a98663085e 0x1bb402d873d0376 0x54c10f89dc83cb 0xfe43a78061135e)) (q (w 0x129c16683bb0e56 0x1caa0a9c43103ca 0xf8c25383bb12d6 0x1bb402d82cd02a6) (w 0xb2c29c80d880b7 0x215a06cc5ed0aba 0x129c02d871705a2 0x1d4202dc3bb0e56)))) (q (q (q (w 0x16c04084270132 0x32202dc3bb0e56 0x3ba0a9c2f70676 0x15a20f2c03f0182) (w 0x14a210fc3e108c6 0x3ba12dc4b50802 0xe241ec42cd8f76 0xb460668446859f)) (q (w 0xfba169c4990191 0x36404d42f780e6 0x4443dc8a3481b3 0x16c160835e8677) (w 0x7b42ef84510583 0x17d41d1435f83d6 0xc1c17d81f68777 0x19fc1f3840483ef))) (q (q (w 0x271217dc99b060e 0x1ccc2f443d99522 0x10c0e281190726 0xebc424846908f6) (w 0x27140f3892f00b6 0x1042b643e187b2 0x20411543f980b6 0x8c05e860087f7)) (q (w 0x1fd424383f10816 0xfc602d83ad0392 0x154a200c08f0391 0x102e26684b5061a) (w 0xe8e0fe853b0745 0x3c220bc3470191 0x1c1c18f40f1881e 0x2b6c2c2838d03ca))))) (q (q (q (q (w 0x103e02d84830ad6 0x11f418f830d0165 0x214c05c442780b6 0xdac2b5442f849a) (w 0x13c40e8436b8fbe 0x53c1bc872483a3 0x77430d4379898a 0x16c1d78849115a)) (q (w 0x10c602d857683bb 0xcda228c05b0af5 0x16c22b433780b6 0x117e02d85f688af) (w 0x17e2231c05b10bd 0x16c16b44a780b6 0x12a602d856c85af 0xf4a255c05b0ae1))) (q (q (w 0x16c0c343d380b6 0x10a602d8428830f 0x28e2256c05b1021 0x16c42a44bd80b6) (w 0x133602d87068983 0x1402240c05b0901 0x16c22a44d580b6 0x135e02d868888ab)) (q (w 0x5fa26cc05b0bd1 0x16c0be417f80b6 0x81e02d820682fb 0xa3a034c05b00d1) (w 0x16c2c6428f80b6 0x13c602d863c89d7 0x2aa06ac05b01a9 0x16c19640ab80b6)))) (q (q (q (w 0xd6e02d835a865b 0x114a18fc05b063d 0x4b404d405b80b6 0x114e3de8656825b) (w 0x3bc143c2870591 0x11a42c285ed0b8a 0x7bc53942c98906 0x11a42f687b3058e)) (q (w 0x14061cf844489eb 0x11a229ac019132d 0xd44039453989b2 0x147c12640738616) (w 0x1fd22a2c2690aae 0x264105436b86d6 0xcbe19789da8aa7 0x150403b82030465))) (q (q (w 0xb5c2d182a304de 0x1de09d85b10956 0x4ee14580290519 0x80e2358247090d) (w 0x39a119c4a90ae9 0xa2a123c02d0576 0x16042c38a1d057e 0xa2e104868308d2)) (q (w 0x2aba146c2ed0589 0x21421742bf812e 0xd14320426d84da 0x9b6104826c858b) (w 0xd1646785d904c5 0x3522a0c4cd063d 0x2b8424987b30b2e 0x2dc06ac85115b6)))))) (q (q (q (q (q (w 0x159e01384ea816f 0x18c4124845301dd 0x92624185850726 0xe241b8834b15c1) (w 0xc7a1a5c4830c26 0x10cc3cd830d0952 0x24205ec1e5017a 0x105423140918956)) (q (w 0x16140f284cd081e 0xb0c04d430d8906 0x25400c823e8713 0xe4e03d80c8847f) (w 0x8d61208235077d 0x482120c8310135 0x2b2c1ff44338982 0x1c41fb407f80fe))) (q (q (w 0xd9402e40718456 0x14d4080405d80ca 0x3d42a48a9b0c42 0x2a6a032c5eb09c6) (w 0x138c03281e30846 0x112428340659562 0x1384261843f1292 0x3c0068033128a)) (q (w 0x11a42e280950136 0x76c02480cb00ca 0x404017806700be 0x2a6c00c80f51562) (w 0xbc03386610c42 0x6407a8ab10202 0x11c2032c6211536 0x120c3098309064a)))) (q (q (q (w 0xcc0258ab900ca 0x108c080802f00be 0x188400c8ab101ea 0x6cc09740659536) (w 0x39603380e502d2 0x32409782fd1135 0x17a016c02f005a 0x2b403d802d0f9e)) (q (w 0x64032823f014e 0x2a6c5588621012a 0x3d432f406581ea 0xb20f1ca9b0c42) (w 0x8fc05680a700f6 0x2a6c04a86210032 0x1fa016c0f503c6 0x41454580950032))) (q (q (w 0x2af2016c0f5005a 0x26c0ed80330b82 0x39203fc6210092 0x35c2de825d01a2) (w 0x25433084c300fe 0x1940fc800f001a 0x12c4a28007141a 0x6402f804900ce)) (q (w 0x2ac4080802f01ea 0x3654d802d0c42 0xb631080191535 0x75c0ec816906a9) (w 0x109412f8278805f 0x29040d9856907be 0xd8c02e802f02d2 0x100c0648007002a))))) (q (q (q (q (w 0xd643da85ef0f9e 0x8fc05680a700f6 0x2ac4016800d01ea 0x1e54d80950c42) (w 0x130c024c0dd0135 0x4bc0b4816512e6 0x275c12380e7047a 0x2ac41c380f50146)) (q (w 0x1884080836502ea 0x17e54d8007001a 0x120c309837515a5 0x65401984f7103a) (w 0x188407a897300ba 0x58c00b40659572 0x9ec097806500aa 0xe1c06d82b70576))) (q (q (w 0x1e4310836306b2 0x2a6c55880f5014a 0x19fc2c88abc80ab 0x15a429d83df0822) (w 0x17c052807900aa 0x2ac401680f507ea 0xc6c0ba8407012a 0x1084080836301fa)) (q (w 0x15654d8007001a 0x14ec3f384c90f8d 0xd8c20383870ad2 0x251402e81db02ea) (w 0x2af407a8101005a 0x25402a8405060e 0x343108a9b000e 0x4bc0f9804880bf)))) (q (q (q (w 0x2a6c07a80a500f2 0x4ba024c6211562 0xaec024823d02d2 0x101402e830700be) (w 0xe1c07a8055128a 0x188404a8ab1005a 0x3454d80070202 0x3620383f6800f)) (q (w 0x26a016c8eb0191 0x41fe4049839e 0x176026809a80ab 0x119a02fc57d094d) (w 0xabc070406584c2 0x79c29c406780f2 0x100c16f840480f3 0x1fe04a88f080f7))) (q (q (w 0x1eac051c8070619 0x121a052c98f0c5e 0x184c22780bd061a 0x120c20d8ae10b0a) (w 0x1c3c3b3871d0722 0x1352053c81d0f0a 0x135428940d182f2 0x106c4c786590a96)) (q (w 0x123a06dc47d082a 0x177c03a88390966 0x117c31f8455089e 0x1d6090857d0bfe) (w 0x1d410089270499 0x1c3c06d855502ba 0x19944c786710f0a 0x101c23485d708da)))))))) (q (q (q (q (q (q (q (w 0x10343b984150836 0x14442aa40db8346 0x38429f82c081c3 0x90c32b80db15c2) (w 0x9143c2870f082a 0x36e4c786710bca 0xa6014802b062d 0x26a070c18d0135)) (q (w 0xa942f840e59196 0x3f6109809a81cf 0xfba082c9070135 0x1efc2c0861f0a8a) (w 0x214402d890a82bb 0x8c1a882f680b7 0x1fd456d86230616 0x15ac24187df090e))) (q (q (w 0x58e0e487090eee 0x15ac3b0870500e5 0x1fd4011836b15b6 0x120c31183ef090e) (w 0x1ce241862307da 0xc2c22085ab063d 0x2b6c2b586230572 0xac14641698906)) (q (w 0x2a94479803f01de 0x187c3088489071a 0xebc56d856b0aba 0x5d617684690d06) (w 0x18d448e872301dd 0x5e624186290b0a 0x12ac01f80bf10c9 0x944135813d0b62)))) (q (q (q (w 0x11a42eb8209143a 0x6361de871a817f 0x1d043a2870302e9 0x23c3d541758e7e) (w 0x73e497837e832b 0x5d60ff81750dd5 0x18d4147808b08a1 0xcc20ebc16907e2)) (q (w 0x30c24181d70c52 0x1dec43a878d0e92 0x1c743b241d98e1a 0x7660ec86f883c7) (w 0x16a109c40d03fd 0x18aa11ec77d0e1e 0x117c13f8591045a 0x8f424682ab05d6))) (q (q (w 0x15ac1a886830cea 0x5a43bd422d95b6 0x8fe1cc856a82d3 0x22d40eb83d71041) (w 0x17cc24186290e52 0x90e1d6846d0cca 0x17cc121808f07e1 0xeb42368665022a)) (q (w 0x216c0b0424383fe 0x9ae2818a76848f 0x135a13dc02f0c81 0x1ccc26b428d881a) (w 0x7c40c7428f8e6e 0x7c61c88408831f 0x9ee0a782c504f5 0x121c07780810066))))) (q (q (q (q (w 0xc32157c4830b0a 0x201c3a2872908ea 0x12a215dc4831082 0x118c19582c58042) (w 0x16140f287330e72 0x25c27041e58906 0x23c0fb81fe85bf 0xbde01983fa85d7)) (q (w 0x22c48e85f31229 0x8ac0ff83ad0ac6 0x19940408033007a 0x11b43d588210c52) (w 0x16a17ec0c30906 0x81a184c1ff0e82 0x20e41528155030a 0x20841a285bf101e))) (q (q (w 0x26143b3872d1522 0x175c3b087050e7e 0x340ff430d88d2 0x1eac17b8820801b) (w 0xb7e16f8a9c85ef 0xaba18dc61d0705 0x1614309809b017a 0x1c7424181c315c2)) (q (w 0x1c0c39f83558722 0xaba1b1c7430e8a 0x30c1c483658186 0xdd6040885686d7) (w 0x13821c4c09904f5 0x821c6c14f0132 0x180c1d6c181066a 0x75c2ba85f10122)))) (q (q (q (w 0x9bc13882a50b8a 0x11a431a803d04e6 0x1e44e286870f56 0x1c141b2809b03ce) (w 0x914257836b0ec2 0x9bc07343658186 0xb0c157809a81cf 0x25c0a784e0877b)) (q (w 0x2b944a0809b03fe 0x1d7c1c8871d0386 0xd7a04bc36306ca 0xaec32b84650402) (w 0x1ca44fc84150b7e 0x1d1438186510e7e 0x29420d840e8403 0xf141ee8a70814b))) (q (q (w 0xc9a1b1c11307fe 0x24b4250854b1352 0x2cc3ce85f309aa 0x100c1ff82e7074a) (w 0x199404081ff03d6 0x105441686130cb2 0x2b8457284070836 0x120c4c7846d0f56)) (q (w 0x1502059c3910e3a 0x7bc166833b006a 0x126c11383630d42 0x7fc203841b0102) (w 0x10bc35f82a1102e 0x9b41a281d506fe 0x1c143968a910412 0x80406180b30ec2)))))) (q (q (q (q (q (w 0xa841b14035812e 0x7fc352844b0102 0x250423286571016 0x17b40f78ae1080e) (w 0x1c74104826903aa 0x1cc423485bf0722 0x25c01a875f0e86 0x7bc1cd842a806b)) (q (w 0x25bc5518068812f 0xcc0ff80710d76 0xda425787f507e2 0x16142c987030e8a) (w 0x1a623485ed0906 0x1e404d804d04f5 0x304034808101d6 0x25c34e87030e8a))) (q (q (w 0x75c0ff4069931e 0x204019803d0456 0xabc24380ef0136 0x12bc241858500d2) (w 0x1a6381874506d2 0x2ce20383f70e81 0x1a601a80690e85 0x21c40c0811d0be1)) (q (w 0xbf413782a5022a 0x156c51e822b03ce 0x199401980810136 0x1eac15785ed0b8a) (w 0x12bc234846d1042 0x476061824506d2 0x101c20683f703fd 0xd20f7c37f03af)))) (q (q (q (w 0x58a08ec069023a 0x2040ff8a6b0a9e 0x9ec1c48a830a4a 0xabc026848b050a) (w 0x54a0b1c14f031a 0x20143be8153878e 0xe640c083830702 0x9c42f887f3070e)) (q (w 0x27140f381c30066 0xa8c0b1809b00f2 0x19943f886a5054a 0x11b42f685c5012e) (w 0xd42578469131e 0x1ddc3848069048a 0x27e41bf4069823a 0xfdc20382f7023b))) (q (q (w 0xd41b484af0486 0x2cc08e416380d2 0x9a4006837e8403 0xd40b1873103aa) (w 0x1c2006c10300d2 0x1eaa01ac8210066 0x228c2534069814a 0x58e1ed8a66814b)) (q (w 0xdac3a2870306a9 0x17ec1d684c08487 0x9c4152812112e2 0x1a1c0f3803d04de) (w 0x18d404d85c5138a 0x261441082af08d2 0x90c3b087050e7e 0x7fa121c245095e))))) (q (q (q (q (w 0x1c745728407135e 0x90e1218ae30ebe 0x119420a822506bd 0x1c7415d85bf0cae) (w 0x27e439487030e8a 0x7944d880a684db 0x7dc1ff8267074a 0xf3c23a8ae503fe)) (q (w 0x1c7431a88b9080e 0x1eac04080c30722 0x120c314898f0c5e 0x90c136846d0c92) (w 0xcc427540a7801a 0x2241db86290ece 0x18d424181b505d6 0x1c143b088210f56))) (q (q (w 0xdfc20d84150e7e 0x1cb41ec8a9103aa 0x3412180a7130a 0x22c41738488814f) (w 0x7fc04082a70806 0x184c203841b082a 0x75457081570cae 0x9a43a184830e3a)) (q (w 0x1d7c3988ae303cb 0xb12053c243014e 0xe64226831f115e 0x70c56d803d072e) (w 0x2cc0b1809b00f2 0x13741b487450e06 0xe9c08d82908487 0xe6453e831b0422)))) (q (q (q (w 0x18d4411840d070e 0x19c431784690b0e 0x22c1388267931e 0xcc01e81f703fe) (w 0x20843d58229054a 0x58c04d89c50d0e 0x90e12282430186 0x142c248819f09cd)) (q (w 0x10a43f885a90afa 0x19c43248463094e 0xe5c1cc844d0bda 0x263c236826f04e2) (w 0xdfc2b58adb08d2 0x1d1438180b30e96 0x22c13340b3895e 0x20411581ff04cf))) (q (q (w 0x9bc13882a50066 0x79c164803d0f56 0xabc04d89c50d0e 0x3412180b30186) (w 0x10ca059c0a7048a 0x84610888710e1e 0x90e25084a30a29 0xe0c1c081531009)) (q (w 0xcc1c383970732 0x70c1378271054a 0x271434381e70592 0x17c20a9c1630136) (w 0x27140f3826d8302 0xa9415183ab0136 0x11a42f685c50fe2 0x3425781530efa))))))) (q (q (q (w 0x1ddc38480a7048a 0x29a059c0b30e86 0x29a0a9c0b30402 0x9ee00683db14c2) (w 0xeea148c85b06fd 0x166c0fe859d0f7e 0x8144ea892b0262 0x30c1ed829105d6)) (q (w 0xcc133420583fe 0xb2401e87ab054a 0x9ec04d868703ce 0x814134826f04e2) (w 0x54c061816703fe 0x2cc053800d07b6 0xdfc01a8a56801b 0x5f201ac3f7080e))) (q (w 0xe6404584a70792 0x2b943d58635089a 0x1ccc380873907d6 0x30c134826f04e2) (w 0x2fb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14161666199),(2,265742616732360726),(3,1761313),(4,842269347316768798),(6,71032915280008497282154527),(8,1053962173465280527),(9,824258247879999602),(13,13893034017),(14,127006882013353),(15,468422745127247904),(16,409868250168680467),(20,58830448975883),(22,968390482211733654),(23,833264898855452814),(26,571993285550421725001210396703),(27,100058712506398),(28,10551893412126692425745),(29,113259361722383),(36,792727004046802990),(41,66196436616743308373516302),(42,972895730905170071),(43,53199193202680189032800401),(44,118211594543287),(45,284756435538831614969550995487),(46,113809185431598),(47,247613398103517349159771635746),(48,117661637238967),(49,7674638253969229594764),(50,12416090200),(51,56523960509000859153277068),(52,247615513834323594056525152287),(56,1040449725315358862),(57,7600454922966447415318),(58,1247025065784764921687463596482370022770754152382856347098208820068386),(59,4649841499469529739936993154085152445725687818),(60,3689560502618242146318),(61,968387732626915470),(62,119309226369078),(63,118211594543257),(65,130872971697813208642543630),(72,25993897523210070901538826),(75,27649114129),(77,1425454),(78,56826525286097205461726660409856114698),(79,986406528108871734),(80,544750443698991235197847158899),(81,58488060280825629666265367622831038487),(82,247613398103517354108580667426),(83,8523377660034759786527),(84,1058472918307479666),(85,3689560502618242146321),(87,8597155625830064529556),(89,8523377649039442182175),(91,247615816508504847537469120541),(92,1288047087694594070),(94,3724613747799608054975243769990684050920300571),(95,19109721440800098035653900710237618194),(98,1058472920589369458),(99,13577844094016214917191),(100,14228750536),(103,833223111037288480),(104,269902968529905427266192924715),(106,247615815364689620277586534426),(107,12214255649),(108,130872344544542949781004310),(109,70726403676023252444438560),(110,126449206288417),(111,69823841746828046554751146),(112,102815948431406),(114,842268248410013742),(115,411078048925831928424854919466811922923554),(116,12618090910408166268950),(118,1540279456911474758),(119,1288047087694594062),(120,1585314902959194137),(121,1288046537603203086),(124,409871548636438542),(125,102816619053134),(126,15503999022),(127,1035907085977788447),(128,119311441690777),(130,1441245343005392928),(131,247614607139954375086970241052),(132,121508585685146),(134,10201727009),(135,5839118368),(138,1666451723256750181),(142,837769592155095072),(143,199018853261347),(144,14905419600110310195234),(145,13960339607),(146,12148154512),(147,14832853192),(148,8744810645413869043827),(149,118211191816345),(150,977399330868158510),(151,12081004712),(157,1414163272303001611),(158,1324114368627277863),(159,1324114369164148775),(160,8670811988390866919538),(162,1040428282691272873),(163,8338910223695779127410),(169,8523377649031053574175),(171,2176968032515577339926),(172,3959816221),(173,990912328639135900),(174,15532676472404940611606),(175,9731956782),(176,113261912195126),(177,1058472918307430514),(179,127008761372879),(180,4665493985457393523427696423059488),(181,134156258082877),(183,55315034689386229911437448),(184,47834058006561),(185,1908873),(186,64685132245673788704243744),(188,19109802600157536914418208596644020242),(190,579410947868049701302377381919),(191,8782530964222715566986650928168974),(193,188022327492678),(195,2140029502325308669962),(196,262473513392659557448776220682),(197,10994736881380184383498),(198,8523413677836462317683),(199,129204361732241),(202,3357699267022003896351),(203,977398781112344775),(205,93698613726890970654892070),(208,13429720619805338624043),(210,1277980),(213,11812397102),(214,842273745968218226),(215,11409670193),(216,130307833036971),(218,3758350353),(219,11879546940),(220,5369102368),(224,269902968788146322503121567778),(225,5369094176),(227,166029410197518),(228,517963990832963606),(231,100061463969822),(232,8670992143371145175206),(233,792729752825872427),(234,5838921760),(235,15503843417),(236,38884584370715705588882303590247022624),(238,17780452830676257372643791779796344850),(239,96768433111086),(240,102816485294234),(241,1035941170838700064),(242,539798075499812144784951476255),(244,116004315774998),(247,127007485001760),(248,481941791085092943),(250,1720409),(251,129208120172658),(252,119861197004915),(253,15503999127),(255,1753174),(256,8523328109443474210848),(257,18136064266755552825303066),(259,16616546745664767841152858179516882954),(261,118211392749710),(263,675618018558533671),(264,21375732724563522344471135922107445222000298180623),(265,1753177),(266,100617462112370),(267,102816485367922),(268,102816619585650),(269,100065759060000),(270,100067639189619),(271,1062968823366779037),(272,3800421136337515970574),(273,282280555275775397087943393303),(275,14832697501),(277,1040449725315334286),(278,38884340726759727911826496282855473183),(279,1441184320109928477),(281,30225064149929771279728650),(282,115461137539186),(283,70730646877534465519370282),(285,8338914727845095194738),(286,4746623623872147779076075104239647),(287,5906178080),(288,15503843374),(289,24696889392),(291,117661570089014),(292,56523849355593576647745559),(297,6899906540717217112215),(298,127008761110678),(299,127008761127078),(301,61484056442545548688442607980019204146),(305,175925887426592),(309,470998320466051795553780915749505871372314),(310,3367558182780851589346452151154772564425146402),(318,3449203),(319,6912925752),(323,792372901218956279758641651726),(324,120410617757896),(325,4243016879570600337430),(326,513466989080666144),(327,8486321991716643979296),(328,963870379573952544),(341,517967839459205205),(342,120410617741466),(343,8523220016995036815386),(345,396360201676382240),(348,12618090910408166268998),(349,3772978823959487820298184087035927),(351,968374535332503582),(352,30226540069611199218982946),(353,355810211233259546),(356,2176931999320511864846),(359,1585317651671523360),(360,990912328102264988),(361,1017931726977564786),(363,1769969634775760968),(364,134156257820765),(366,842273747042017394),(367,532376483435436717028066140238),(368,113811265994798),(369,968376186748395635),(370,842273747646120104),(372,1058472919314014322),(375,1468220762757857351),(376,846849518089030855946956030024),(377,1468229559387750471),(381,1040449723436286066),(383,14362542169),(384,1062978719843835950),(388,4340896203636378704781759142428703),(390,38884340952089903297910337349481660447),(391,14697775193),(392,127558851551271),(393,14563082272),(394,1058466322848104590),(395,58830449360938),(396,1049459124130234482),(398,8080642294766793973914),(399,1747451637243011144),(400,120410080764061),(401,837770147750158451),(406,15052993574142812094489),(407,13355924648407215857675),(408,12765628834200420605963),(409,1017933926738837618),(410,12175328513094859710474),(411,911155909248739360278718316616),(412,6936818041063652671602),(416,193520221224992),(417,8634062632476034154611),(420,66499000275189672045895722),(421,43435876941838),(422,2211005499581924213504224828604426),(423,69823546729544850863652978),(428,116562259992721),(429,2170460491344405912926766057537546),(430,79168595558430),(431,247615514018800043643350949922),(432,1058470171474780360),(435,1058448729051603058),(439,12322906976431257542726),(440,1504246261309063182),(441,1504246261309030414),(442,1040432131183337495),(443,100065222066206),(444,579425762190501391540126408879),(445,6912933944),(446,936862535235256395),(447,5906038816),(450,8523382166934332252302),(453,10201276446),(454,8523364138240561242227),(455,13208904686951492796474),(457,918844285683703957),(458,12765664863547799822362),(462,1062978720179241074),(463,120410953375858),(465,124252666609715),(469,1053956124741918895),(471,424),(472,134155586912370),(474,14942268070955837972498),(478,8523219964218478682138),(479,134154512908402),(481,117661972979827),(485,8043618185727237685262),(488,13873626945170107203636),(489,1842004685469507611),(492,927841584031326240),(493,129208120270962),(496,113261911859232),(497,15705333875),(498,6174728272),(499,124808731189362),(505,1558295504352788506),(507,127008090284239),(508,14351922699557398528015),(512,4243161012903638130719),(517,13873563895874768879689),(521,16443416690),(523,14228717645),(524,129208119345182),(526,1040432681274703918),(530,134704335839346),(531,117269752556261899925921871),(533,226504764424224),(536,222653386473482),(538,113811735838895),(539,14832853025),(540,2066251526631850164238),(541,193519952330769),(542,981902930159788147),(544,6937391256114866212516770131591240),(548,15436898419),(552,224852409729034),(554,1837523629790265373),(555,30226576990133590396829724),(556,1017928976990388338),(557,842273746773524594),(559,1824012830304206920),(561,1747451636638908488),(562,30790016974870),(563,7785349176),(564,432),(565,32989308665882),(566,416),(567,1288061931101593622),(568,183623744045070),(569,12765628834750780792858),(570,193519348686880),(571,13208386729563971575887),(572,10551929453568162258958),(573,355810211233259542),(576,1751932692922097691),(577,428),(578,32438948806682),(579,17594266632214),(580,1504253408134668358),(583,194620672491619),(584,194621209362531),(585,4026990623),(586,1058466323385409650),(587,15705358563),(588,124259244089458),(590,118211392954518),(595,1837523629186318408),(596,213857293451274),(597,216056316706826),(598,255045873156951779398740230154),(600,986407080079966322),(604,3837386686476415598630),(606,50180385232885341968731617219062284306),(608,14942074387581001416719),(610,1040455772025577647),(614,14351814606019314769930),(615,1612345298024587305),(618,4021867640762111950892),(619,513466989080674336),(620,1072086298937728802744458010638),(621,15638003880),(623,8080646800015688802418),(625,120411020517490),(629,23575750736072334194630666),(631,130305953980587),(632,3689727161644320432162),(634,100065222295584),(640,990912328974418034),(641,10551929453568162258970),(644,120409074057373),(653,968391028141899890),(654,8670956117324985655441),(657,1017933376915914866),(661,1099002568590942322),(662,102816686727282),(663,846779546565165170),(664,842274297670320242),(665,986407080079573106),(667,124257364779122),(673,1675403390463148084),(675,851283145722814619),(681,118211393020046),(684,206715166056503),(685,175925618925600),(686,3547423),(688,851283145856974962),(691,23576820701280601104318479),(693,5906235424),(698,14315123789751604543522),(702,15089887040847405711394),(704,3449143),(705,468418345470132256),(706,3514655),(707,3547451),(711,8707854111269780349043),(716,134702389682291),(718,1058473471284396146),(720,1058448728514674830),(721,14499591230488700059682),(722,842273197286178931),(723,14794739135668052885538),(724,3187043),(725,3187015),(726,986406529787338927),(727,3186983),(730,117657945374752),(731,1053962164874338334),(732,119861331779699),(734,102816619290738),(735,3691380768),(736,463901001410535438),(738,3547439),(739,170427993702438),(741,3219787),(742,2892087),(744,109413957820530),(745,1053962173465305230),(746,481918149437308975),(747,3547447),(749,8523287577596651708530),(751,247606446115881701997610811420),(753,16443400371),(755,517972787932512298),(758,3547457),(761,203417369329699),(770,396364600662482975),(771,8634062633025789968498),(772,963872580207853600),(773,100065759068192),(774,981886983817388059),(776,3481935),(777,3514703),(778,69521277926230652866912298),(781,26391433527334),(783,3449175),(784,1179681),(785,3514711),(787,6174662688),(788,3514715),(789,1612351895698726950),(790,113261912137782),(794,50032946708506),(795,32438814507037),(797,103371201177185291808202822),(802,3481959),(804,3416427),(806,3481963),(807,4026990640),(808,927843783725760544),(809,4243233054552609906714),(811,4026990624),(816,15638143153),(817,8670987648569691291822),(818,3416435),(819,1053962173465280654),(825,11142297321521979711530),(826,3449191),(827,196819494387782),(828,114363101986887),(832,127008761258150),(833,420),(834,8486430098997750652960),(835,4026916896),(837,856725236208822013031818412063),(838,3691372576),(840,6980042808),(844,118761685901495),(849,792729752825061391),(859,6973711533054328791094),(873,708163969013839053447290413078),(874,175925887434799),(883,927841582420713487),(895,14315123789751940145186),(906,120409073991837),(909,1040455771018879144),(910,5906227232),(911,1058449279075868826),(914,1053944579131490446),(919,6912868400),(928,117660227149882),(949,886435798775263908915116195919),(974,183623744045126),(975,196819561537571),(978,1058466322848489614),(979,127008090284185),(980,129206576603341),(981,409860003831472150),(983,193520221216800),(984,1035941174194257952),(985,4026925088),(986,14430052505),(987,1058459725644046478),(992,463919143889264672),(993,3246987262537337356310),(994,1842027226665984034),(997,10551893420373096783894),(998,12765561280205473407007),(999,14497276047),(1001,66196141802109452939427862),(1004,2892063),(1008,8670987648019868377263),(1010,927843781712404495),(1011,206715971493976),(1015,96768164479022),(1017,226504563097632),(1018,17594266599438),(1019,3837319114888812216342),(1021,67133518563449852033142546417290903586),(1024,9664339998),(1031,517946396431958042),(1035,927827290380279867),(1038,15704342561),(1040,409860003831472142),(1041,193519885615136),(1042,30226318708691662164000839),(1043,11142315338119512449038),(1046,48933636538400),(1049,120410953392282),(1050,118209782366383),(1052,11437499272096421175334),(1054,102816283861146),(1056,3514721),(1057,3416379),(1059,120410416455834),(1060,3481903),(1061,3383607),(1062,3209985700644386029599),(1069,117659958714422),(1072,287),(1077,6979977264),(1078,968388282987126926),(1080,481917599077490714),(1081,127007553347729),(1084,134155183431741),(1085,1044962121573064870),(1086,15503999119),(1087,1053905541636317214),(1088,481918149437284378),(1092,3481969),(1097,1053962723422486682),(1098,7933032288087505485960),(1100,3039543),(1103,102816753819802),(1107,269902968788123807254300688418),(1108,1693416687716180024),(1109,1058466322848465038),(1114,8043618185727237677083),(1115,927843788289327131),(1116,193520221151264),(1119,12683968544),(1122,11812593834),(1126,96218677321870),(1127,11585073225236054728730),(1129,100617260753049),(1130,12482723873),(1132,1058466323519627465),(1133,972895730905194646),(1136,968389380955103382),(1137,14430126247),(1140,127005405601937),(1141,118211594494102),(1145,284756435391235138336973930506),(1146,113811266068649),(1150,6174736463),(1151,101167352111254),(1156,127008023134391),(1158,1630361895557636173),(1159,972895730301067417),(1160,1040455771018895529),(1161,1040449725517127830),(1163,129205167063086),(1164,129207784661197),(1165,129207784562893),(1166,12765664862997775466522),(1167,124807254859944),(1168,8375664084311025746090),(1170,93469629595694),(1174,202317388120143),(1175,12214280222),(1178,129207784399021),(1179,1058466873409683661),(1181,12282306713),(1182,129207784300717),(1184,119856968712281),(1185,51509653890049695051188111275354030114),(1187,202317387915311),(1191,13960339658),(1193,8080367507011749019670),(1195,8634112154473641828406),(1198,14564376781),(1201,8633859946850014077069),(1202,15571149026),(1205,127008761307319),(1208,411078048925814595148352666896638757109794),(1209,96768768680081),(1212,166029410254886),(1215,100957333674372041009610824),(1217,100066027577372),(1218,981897980947316763),(1219,11806974655894640771104),(1223,413),(1224,96768767614991),(1228,1058442131310518414),(1229,127008090284182),(1232,127558851780647),(1235,127558852731055),(1236,13651113095329265180691),(1238,202317388111920),(1240,104576031409769848825667615),(1241,202317388111919),(1242,391843406298734618),(1243,990895282450432033),(1249,12064621012759039246370),(1250,3758481440),(1251,972886933268275348),(1254,1062970472500002995),(1255,1040432681274490926),(1257,129207314809039),(1260,127007486197935),(1263,13355929156955920621615),(1265,118761685827751),(1266,14026465312),(1272,13355924648408021327914),(1274,968374537144442910),(1276,102266795671609),(1279,206715971493944),(1282,59485062437019639940397353020015870024),(1284,12415631392),(1287,12349530255),(1289,968374535332282392),(1290,120410617364555),(1293,127001244287006),(1294,11437499272096421175318),(1295,247606446115877198397983440924),(1296,102816485359770),(1298,8486430115490425069607),(1301,8633913996085943459883),(1302,127008761372847),(1304,12987345580990401036320),(1309,747680011046158407),(1310,175925887361056),(1311,193519952715808),(1313,126454038577185),(1317,35365286531785604236451874),(1320,13825605713),(1321,7305658334849832984718),(1323,12215058489),(1325,1396146124410445865),(1326,127005942538393),(1330,12765628834200420999194),(1331,127008761110703),(1332,824254950418817166),(1333,3758489632),(1334,123616354679158742280585245),(1335,93702598165046504173453352),(1337,100065222270992),(1338,100059584921630),(1342,25233760344),(1344,8043744286519219970071),(1345,11141234737),(1346,1612345298024603689),(1348,2069053383902744706180982057000994),(1350,128658095661223),(1352,113261912113209),(1355,13872987473606244515896),(1357,1245217),(1363,1035927976699158551),(1365,13825089566),(1367,10201014302),(1368,1277985),(1369,202317388120111),(1371,8634112156672665083962),(1372,13825064993),(1373,120410617389210),(1374,15435874337),(1377,109412029908202684592807978),(1382,97318390079534),(1383,810745251450986526),(1384,282280554095039643588122443799),(1385,14630469665),(1388,936862535235526801),(1389,6174736416),(1390,1540347076943732806),(1392,6174670880),(1393,119860592590929),(1394,5839126560),(1396,113810863341614),(1398,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561523 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fc0be81950521 0x3405980a7006a 0x7540ff400d82a6 0x1a94026822a806b) (w 0x6d404d80811502 0x1cc4134868d02ae 0x29c059800d0e86 0x29e0a78724801b)) (q (w 0x2ba006c1030019 0xf6c2ce86810726 0x14141ce40af818a 0x5244bc812f02ee) (w 0x2a605780a90262 0x29ba057c4310b75 0x2ce2d987fb1132 0x70c3a0838d0135))) (q (q (w 0x52639f83910e3a 0x934059806f0769 0x152c03a82250a4e 0x7ac0f684d5125a) (w 0x105432c85d70cca 0x2b942df86570836 0x263c234846d15c2 0x1c0c3a2868d023a)) (q (w 0x5244fc87290722 0x1374006842d095e 0x74422340758e7e 0x2c40ed818d029e) (w 0xef4416809b0896 0xe4438e81c315c2 0x1c042d140b3801a 0xbcc0c485fd0692)))) (q (q (q (w 0x115c1a58489007e 0x152c32b822f0546 0x135449684a10aa2 0x196430981eb03da) (w 0x1054416844b0bca 0x263c2418ae50836 0xe4438e81c315c2 0x137421684af0166)) (q (w 0x1afa059c075001a 0x54e13981498646 0x5f620682df03fd 0x53c0be815306fd) (w 0x1bc29e89a882a7 0x120425484a7090e 0xa9433285750afa 0x9c41cb8399007a))) (q (q (w 0x1e4343846d04de 0x266a037c9c50386 0x5f64258a1d0102 0x199429483a503e9) (w 0x16bc2478a6f0b9e 0x7b415185750b52 0x1794165826303d6 0xdfc0ff840702fa)) (q (w 0x1cb4548820903aa 0x1c14037809b02a6 0x137425780b30ec2 0xe440e1407580ea) (w 0xa8c0f689428167 0x12641a74153854a 0x62608781fe82fb 0xf6c48c80c502fa))))) (q (q (q (q (w 0x1e20bec075001a 0x44c05441958086 0x205c2e289190d7e 0x29ac3d9846904e6) (w 0x79c1ed81c314a2 0x1cfc00681630136 0xd2054c07502fa 0x5f4054872d0476)) (q (w 0xd6006807507b6 0x26a03ac08f02b9 0x274c1c389d90386 0xd60068035067e) (w 0x2fa002c08f0009 0x40c01a40a98176 0x2ee313873e806b 0x1b5c45b881701a9))) (q (q (w 0x18bc45c87610e0a 0x2fe22580bb131e 0x17cc36b80a90da1 0xe9423784870da6) (w 0x161420183fd0102 0x2a6341827d0906 0x10dc0068461017d 0x2cc39f40bf801a)) (q (w 0x10c0f382c881ab 0x1d84382806e82bb 0x3540aec15d00df 0xd41f1818d0136) (w 0x115415487c482c7 0x1d04516809a82fb 0x6361f1865101aa 0xb9c3ce832505a1)))) (q (q (q (w 0x120c30984af0152 0x1222054c71d080e 0x24b2063c357018e 0x115a0dac4a10946) (w 0xf3c21680a901a6 0x6d438e862f1172 0x7fc063898f0cb2 0x11d445c871d081a)) (q (w 0x196431783e3001a 0xd42418613131e 0xb2c10481528153 0x2a4439683d90926) (w 0x179405487610e0a 0x12bc3418581131e 0x31e0a982628153 0xd40b180a90319))) (q (q (w 0x4fa054c103017e 0x1ecc26084bd0b66 0x2b7422140bf8592 0xabc1bc82e70162) (w 0x4fe2418623098a 0x9bc05f8a8903b9 0x2a20a9c18104e2 0x58e01a83e312d6)) (q (w 0x115c17383a901d9 0xe1c1cc8a7d0706 0x2b943d7840d0fe6 0x188c4c786710c5e) (w 0x13c40ac818d8906 0x29f42168385078e 0x2b944c78671081a 0x13403c809a83a3)))))) (q (q (q (q (q (w 0x9bc34d81d10066 0x1d43808291012e 0x19c4341840d14fa 0x7fc0b18201131e) (w 0xd41f1800d02ce 0x244a03ac1030152 0x8ba054c39f0132 0x179405a82a70406)) (q (w 0x29c04d4163931e 0x14c01987e5014f 0xe44304873f073e 0x3403a80350e7e) (w 0x59e1cf890880a7 0x11144a983e706e9 0x2b6c157844b0162 0x59c0ff840d03a3))) (q (q (w 0x39c4e241f594ce 0x17140c081e70d0e 0x11a43b087050ece 0x26c0b381ff021e) (w 0xd400684af03ea 0x40c0298075048a 0x34187811c80a7 0x14ca087c05300ea)) (q (w 0x9a40ab80810626 0x141234167813e 0x34087816703fe 0x16081805300ea) (w 0x14e24380b112a5 0xe1c21d88730d39 0x10344c7862f15ca 0x4fa087c0a903fe)))) (q (q (q (w 0x4fe56d844b03a2 0x79c138826f017d 0x11a42e2870f06fe 0x17140a9837e817f) (w 0x4644bc415388d2 0x2fc0c0815302cf 0x29f4087813f0136 0x14c33885c50116)) (q (w 0x7fc206898f08d2 0x3401a84af0152 0x6c03a8005048a 0xe1c09140a9800a) (w 0xfdc20380b10f86 0x1734127410f8102 0x21ec22581310682 0x20408783190a02))) (q (q (w 0xe7c20382691226 0x1a6a087c3f7013e 0x15ac04b838710e6 0x43c0ff840d131e) (w 0x3403a80050152 0x23c20680528247 0x43c0ff812300a7 0x3403a80a9000a)) (q (w 0xf4c24340058206 0x1c0c3f28078801b 0x120437f40758e8a 0x2a60778287038e) (w 0x43e3a1868b0e7d 0x1a2091c615046d 0x205c08d86d90db6 0x43c467880f02c6))))) (q (q (q (q (w 0x161c24186290c1a 0x67450f410f88d2 0x98c56184cf08ca 0x1d2455b82bb0b7e) (w 0x1c0c39f874b13f2 0x179412287430e8a 0x19243418675131e 0x43c069800508da)) (q (w 0x4fe186875e821f 0x15f422f8455059d 0x26a0a9c2a90242 0x69c26a416383a6) (w 0x11d41c8844d105a 0x1cfc05d8a3f125a 0x69e4c786590c5e 0x74638187450611))) (q (q (w 0xd7a0e9c04b0aa5 0x98c54b84150a7e 0x1ca44fc811d0b7e 0x69c0e881d303eb) (w 0x179433880970d3a 0x1d243a184c9131e 0x137400287450e06 0x74e0598984834f)) (q (w 0x1be0e982c300dd 0x2b8c38e870500b5 0x7fc08a8ae5081a 0xcda0e9c68304fa) (w 0x22e423a84150722 0x1cdc396873302c2 0x1bc04d81d305c6 0x144c786590c5e)))) (q (q (q (w 0x12040da85748403 0x1a8c4074203930a 0x4640aa820301de 0x76c15182a50262) (w 0x26c2df82630b8e 0x804122820907c2 0x16144c786590bca 0x80634185810906)) (q (w 0x115a0bcc08b02f1 0x1e7c2788aed02b2 0x1324137853d064a 0xdfc3f3894f0732) (w 0x1ebc1c3835102d2 0x7fc08a8ae5081a 0x263c338862f087a 0x9f433a84830c52))) (q (q (w 0x28120acc3690d06 0x1134290851f0816 0x943e683f3090a 0x18a44c78671004e) (w 0x5a634186750906 0x842c585cb0669 0x229a023c4eb008e 0x27144d982a3054a)) (q (w 0x5e40b480470d0e 0x20843d58635012e 0x1c0439888b50992 0x263c32c87370e66) (w 0x1ddc2ba4047800a 0x58a0b4c0c30902 0x3bc4078033037a 0x4c408c815502d2))))))) (q (q (q (q (q (q (w 0x171c0ed82a3054a 0x11c10485bf04c6 0x16144c785e502b2 0x1434185810906) (w 0x69c26e820106d2 0x105420d8336808f 0x2ec38e81598cb2 0x1cfc1c88745131e)) (q (w 0x58e002874909ba 0x144c34e83870a39 0x13ec4c78659012e 0x58c331833f09e6) (w 0x11c22487490992 0x21c0a44163800a 0x7fc0c4840d00e6 0x31c2df407385c6))) (q (q (w 0x1e0438687370412 0x1a0c2c0898f0bca 0x11d420a8336810f 0x6d41c8871d1172) (w 0xb0427883368293 0xdfc15184150836 0x1cb454885bf04c6 0x13243cf81490ec2)) (q (w 0x57404d8073010e 0x196431785e509ba 0x58c3418675131e 0x27940ff4073800a) (w 0x112433182e313a6 0x134058831482f3 0x13639b86ab101e 0x144c0c4c38713a5)))) (q (q (q (w 0x25c0bc804d0992 0x13cc27c84fb02ee 0x19640398663067e 0x11c2248163131e) (w 0x1bc06a4047800a 0x1360e982e30136 0x1be023810f0e51 0x129c03b84cd0019)) (q (w 0x7b4197890d08c6 0x1054246811903d6 0x22e4043862b105a 0x8040da83910e3a) (w 0xf8409f847500de 0x263c32c862f009a 0x11b432486830cea 0x1d0a006c005008e))) (q (q (w 0x13fc116404d83a2 0x8f4246804d13be 0x7fc08a81d90426 0x9f41d5843d0136) (w 0x11c23686490d06 0x1360068369000a 0x1d1438181f50e85 0x1be4c786710bca)) (q (w 0x19dc008c2e70021 0x1cdc4ab83cb00e7 0x3402686830cea 0x13aa087c005008e) (w 0x5a440780ef030a 0xa8c08c808901b6 0x9340f581ed06fe 0x9a434682630b8e))))) (q (q (q (q (w 0x25c08782090b7e 0x341b4804d00de 0x120c2c2898f0bca 0x1402386830b02) (w 0x136171809a801b 0x1be3a480d502ea 0x1f9c069853d08ad 0xd441cc81e314fa)) (q (w 0x1ebc572840d019a 0x26c17181ff0686 0x19c4317806f02ba 0x10b40028047131e) (w 0x54c22b406f801a 0x98c267841503d6 0x194423a890d0b7e 0x2adc39f80bb0e52))) (q (q (w 0x1d14381874b0e92 0x19d44c7862f0bca 0x7b403b40bb8d06 0x21ac197890d03d6) (w 0x18ac23a83911172 0x1ce4396873312ae 0x1e7c324898f0c5e 0x1de34186750992)) (q (w 0x101c06d848d04b5 0x3361bf81ff0102 0x82413481d5049a 0x2ec04384c900ee) (w 0x19d42c0806f07c2 0x11b4324868304fa 0x342168005008e 0x6fc1a6831680df)))) (q (q (q (w 0x1a1c1378271007a 0x271403c89b30c56 0x1c0c3a58749156e 0x19d44c786590e8a) (w 0x9b203bc0050d06 0x21e3c687810e1a 0x12a40d0820d0909 0x15f42ba86550902)) (q (w 0x13244d9879f0946 0x1fcc138803d010e 0x271415182a50592 0x26c03b868703ce) (w 0x263c32c82450756 0x11a42e286830cea 0x1de1b4842d000a 0x8c405dc9c305dd))) (q (q (w 0x75454b841b03d6 0xe3c26785bf04c6 0x2adc39489f9023a 0x17943a287030e92) (w 0x1a0c33a898f0ce2 0x16fc34680c681ab 0x1e0438687370412 0x1a0c2c0898f0bca)) (q (w 0x106c4868824818f 0x15ac5728ae1078e 0x36e1b4838706b2 0xc5c151803d0699) (w 0x1a1c03c89b3026a 0x36c56c809b1456 0x255c315867705ce 0x196439c87330d36)))))) (q (q (q (q (q (w 0x25c1b4846d0c92 0x31c264879f131e 0x36e00286830cea 0x9a40ea80cd02ad) (w 0x31c26480db0412 0x1bc1b4807701aa 0x11c341827d0cea 0x36006842d000a)) (q (w 0x26a023c4ad03b9 0x6a40e0406f8756 0x9c415e89ad0a32 0x22e203bc4c904de) (w 0xd7a05ec391017a 0x16fc1318a970462 0x1cfc34c872913f2 0x101c3a08415017a))) (q (q (w 0x1d24381874509ae 0x19c431785e50e86 0x120c3098585131e 0x171a05ec005001a) (w 0xa8c1428169026e 0x1c242df82630346 0x16044c785e50186 0x1ed420b40c78d06)) (q (w 0x7fc04984630a36 0x103420a841b1282 0x1ddc384848109ae 0x30c3bd80c7116a) (w 0x2f60068005017a 0x112c18e88b90e7d 0x1d0428084b11066 0x18bc3a284d7080e)))) (q (q (q (w 0x340028749131e 0x101c26f86d68187 0xab42258adb1172 0x18bc1cf85011576) (w 0x23fc14740c7931e 0x98413780a90136 0xc2c22b83d508ce 0x23c22283a501da)) (q (w 0x112c1a8808101d6 0x2b943d78a7d12a6 0x10b406381ff081a 0x19c431785e5016a) (w 0x120c3118585131e 0x2c406184690b8a 0x2a6002800d017a 0xdba05ac62d1045))) (q (q (w 0x5240a680191476 0x1a743a483911462 0x1cfc03a80390136 0x184c4c786590c5e) (w 0x3bc01984870102 0xe63a184830b0a 0xe426b84070d31 0x7fa01cc7490e8a)) (q (w 0x1d1401c8075851a 0x292c54b40398e92 0x27e42df865706f6 0x263c33880390e52) (w 0x1c0c3a280a9001a 0x32201cc0050e92 0xf4205ec35910da 0xba061c57d0cda))))) (q (q (q (q (w 0x53441a825d042a 0x1b402340c78132 0x21c401e82a3054a 0x1c1407781811102) (w 0x16143b287670ec2 0x11e24184870586 0x1cc439c8a650e59 0x1d843828076819b)) (q (w 0xb0c51e855b0eca 0x3564c786590bca 0x36e47f814d005d 0x53406d821504bd) (w 0x137406a80db8136 0x3bc01984870102 0x36a075c4830b0a 0x3bc01980eb008e))) (q (q (w 0x120c24385850102 0x2a401c800d000a 0x1cdc034877a808f 0x18bc0a481b50e1a) (w 0x292034c98f0cb2 0x195c53584150836 0x1d8438284d70c6a 0x1a43b2875f1522)) (q (w 0x26c41c881e480d3 0x81a052c4830c52 0x1d8438281ed0662 0x98c0d180a50ebe) (w 0x11641d280cd0b7e 0x3bc314898f0bca 0x137424b84830b0a 0x34002804700d2)))) (q (q (q (w 0x11aa023c0a90072 0xec40fe84ed02d6 0x3241d28413077e 0xe0c17382f901da) (w 0x112c1c387a9129e 0x7fc20687af1046 0x188c4c7862f0aa6 0x20410540698906)) (q (w 0x16140778033090e 0x135c05f40a58906 0x10340fe8a7d10e2 0x2940ff85230116) (w 0x1a424b83ab0136 0x263c3388487048a 0x120c2c280ef0066 0x140068039008e))) (q (q (w 0x9c456840698152 0x84425189b2814b 0xa8c1528271010e 0x21e34389c503ce) (w 0x1edc363851b0179 0x20439b86ab010a 0x122c48d82d2810b 0xbd404b80850cee)) (q (w 0x19d44c7807b05ce 0x161407780330d06 0x1ee24380810906 0x1272042c49d0135) (w 0x29424240bd8102 0x271439982a3054a 0x26c34686871456 0xe4006807b017a)))))))) (q (q (q (q (q (q (q (w 0x140348487008e 0x103414740398152 0x1ee0ff8503008f 0x1614054800d0072) (w 0xe600280690906 0xcc04087e501b5 0x1d41cf805880d3 0x121c2c280ef00d2)) (q (w 0x143a287490906 0x1a600680390152 0x137406380d50135 0x120c2c280ef0066) (w 0x14ec03288e0814b 0x101c05284970a56 0x121c040839f0a66 0x135a032c39f00b2))) (q (q (w 0x19c418781e314fa 0xe940c140a5931e 0x1e94455828905ce 0xcc2418623067e) (w 0x21c04d40bd83fe 0x22c05280bd0756 0x1714077806503fe 0x11a424386590b0a)) (q (w 0x1a4122898f0906 0xe4054800d000a 0x13b410f802c80cb 0xa24150815b067a) (w 0x23ac1318497024e 0xe7c04f823b0a66 0x2a9c399828c805b 0xe401681ff0a06)))) (q (q (q (w 0x2044c785e5001a 0x19424384830b0a 0x138a006c0a9000a 0x624411402d880e) (w 0x19621a809a8073 0x322034c04f0aa5 0x1f4a043c10111b6 0x2b82052c0b90162)) (q (w 0x2a64c7871d02b2 0x2e616a8351066d 0x7fa006c1030019 0x136205ec00702e2) (w 0xb2a05fc5c5038e 0x4ba063c26503da 0x1c7206ac99914d2 0x1f64052402d805a))) (q (q (w 0x29619f8039081a 0x2072062c95d0189 0x2e457040db904e 0x216c14740b9872e) (w 0x43e20d823e81d7 0x16043fa899104a1 0x196405c41158d06 0xac23840b9931e)) (q (w 0x21a015c03f01de 0x32417a810100aa 0x114255858a807f 0x1565558ae4808b) (w 0x21e21385ab12fd 0x120c30986f30b6e 0x1bd405440c98dea 0x47626e8a1b0df2))))) (q (q (q (q (w 0x1be2093c30f0e39 0x15405481ff0f4e 0x1bbc38e84070dea 0x15aa054c4dd1556) (w 0x285418b41359556 0x1a0c13e8529074a 0x2874040825a826f 0x11a42eb887f0412)) (q (w 0x4fe341827d0cea 0x26a0a9c1930135 0x13c04d414d829a 0x5460a8809a809f) (w 0x26a0a1c1430135 0x73404d414f829e 0x5660e5809a82af 0x26a0adc1f30135))) (q (q (w 0x51404d415d919a 0x58e462809a828b 0x26a0b4c7e10135 0x168404d416b91a6) (w 0x5d641a809a82e3 0x26a0bcc9210135 0xce404d41838e36 0x626474809a830b)) (q (w 0x26a0c9c1bb12c5 0x1c7c04d41a3934e 0x6ee49e809a834f 0x26a0dec2530135) (w 0x16b404d41c18a8e 0x72e47a809a838f 0x26a004c0090135 0x25cc04d405780ae)))) (q (q (q (w 0x746567809a839b 0x26a0a0c1410135 0x37c04d41d38646 0xbe017809a81bf) (w 0x26a08ac1150135 0x63c04d40d581aa 0x1a6034809a831f 0x48204dc00703fd)) (q (w 0x2e422f81eb0462 0xb2c063855504c6 0x19c404d84150836 0x263c13f837b0bca) (w 0x24bc26486f50dca 0x137400686f9048a 0xe601c81fe8173 0x7b40f582a30185))) (q (q (w 0x263c2df86570ce2 0xf3417840c384d2 0x168c33485fd0a86 0x31e15282a30b4e) (w 0x92a0eac1311249 0x127c29241d98746 0x1b405741dd894a 0x9408d819f0316)) (q (w 0x19cc41c824b049e 0x79c36a81390b82 0x2be181812a80db 0x7fc095c40d039d) (w 0xfdc20381ce8317 0x2e401a818a83cb 0xd412281e5048a 0x2a41c5418b8172)))))) (q (q (q (q (q (w 0x2e401a8245039e 0x4644a140a98316 0x20e415282a302aa 0x11a42eb865714d6) (w 0x824341827d03ba 0x168c152813a8233 0x66c09e85b10956 0x175c04684d30a7e)) (q (w 0x119434884671086 0x1034104846d08d2 0x2a404d84af0277 0x1b943758245125e) (w 0x2a605c80350dea 0x6fc2188023101d 0x20e452d817f0242 0x175c04682a50546))) (q (q (w 0x11a4232809b0c9e 0x1bd44e281e70412 0x91449786eb0dca 0x2a605480b9006a) (w 0x11a423385d703b1 0xf6c0b989648243 0x5560b2812e827b 0x2e401a80a90831)) (q (w 0x2a600686ea806b 0x7fc20384c9027d 0x1bac497812b039e 0xd4122800d0df2) (w 0x4fe497827e8173 0x2e404d8abd001a 0x5243c640b9848a 0x263c32c862f0ece)))) (q (q (q (w 0x143c45f856882cb 0x9423983710896 0xecc29d835b0052 0x18a430985290a4a) (w 0x2b0c341827d0906 0xcac27284ff09f6 0x1c12014c46d0c92 0x5fe08d87091586)) (q (w 0x62e05c80050dd5 0x4641228005125d 0x46605c818b095e 0x1449786e50275) (w 0x26c05c84af048a 0x46446a820903ba 0xda08cc68304fa 0x91405c8119000a))) (q (q (w 0x2e608d8166800b 0x2aec07183dd0785 0x4cc11940e388c2 0x25e415182a5011a) (w 0x194c2ea80230516 0x171440e80db0302 0x824341827d03ba 0x79c04d803508d2)) (q (w 0x11a42e280b90316 0x139a002c0050232 0x5ec27f89791342 0x132406140238bbe) (w 0x2a437c86e50dea 0x1be2061c00d000a 0x91406dc09b027e 0x322061c0c3001a))))) (q (q (q (q (w 0x29ac37782c1024e 0x43c0eb84150546 0x29d449786e50dea 0xd409586fb039e) (w 0x30c257800d0152 0x482064c005048a 0x5dc09884e70916 0x192428681af1506)) (q (w 0x31c327411988da 0x12bc1b4805d0232 0x134c26884830c46 0x21e428b40c788ce) (w 0x112c0af81190c9e 0x31c55c8aab11fa 0x156420684670a76 0x188449786e50dea))) (q (q (w 0x19c432c809b048a 0x30c054881d131e 0x3401a80c9000a 0xf5428583e4818f) (w 0x19a4248854313be 0xa942ba85a70b52 0x1b5426984670546 0x1b9437a8559081a)) (q (w 0x179404d8245125e 0x11b4324898f0ce2 0x12bc00680a9018e 0x32440e80050186) (w 0x1dc3d94005806a 0x7fc32c81db04fe 0x1bd4026898f00ca 0x1437486f90dca)))) (q (q (q (w 0x1ba201ac4dd001a 0xd4006800500de 0x1bd40348074806b 0x3400286e90df2) (w 0x24c4e74035806a 0x1ba40f78261155e 0xd601a800d000a 0xd4002801b01ad)) (q (w 0x263c32c8076806b 0x1cdc032c687138a 0x1c0439980d700df 0x1d626e8035000a) (w 0x1b9437a80650df1 0x6c26e8035001a 0x14374406580ea 0xf1c0cb4075801a))) (q (q (w 0x44c2538017015a 0x43c00c8093112a 0x209c27e80331002 0x2acc366857d0262) (w 0x9c430d86590b8a 0xa8c1528261155e 0x11a4264872f0c6e 0x1a1c4e28181131e)) (q (w 0x1bd437d86f903ce 0xd400686eb0dca 0x1d400d807500ca 0x21ac1a981a080cb) (w 0x123c292854d1566 0x15f4141863f0caa 0x19642e2827d12e2 0x1a0c15182a504e2))))))) (q (q (q (q (q (q (w 0x1a1c4e2898f08d2 0xd426e841903ce 0x1b943758065095e 0x2a600680050dea) (w 0x1a1c4e285c501cd 0x2002061c1e708d2 0x31e0e1838710e6 0x1bd437284af0185)) (q (w 0xd405486fb0302 0x34375800500ca 0x3400286e90036 0x15402681fe806b) (w 0xd4002800d0dd2 0x1bbc1c8811c809b 0x1560268035001a 0x1960e2831106e5))) (q (q (w 0x34054c0b30ddd 0x13202ac03500aa 0x3437783910386 0xdbc379404d806a) (w 0x284c487853305ce 0x184c203841f0716 0x30e1c884830e3a 0x13403a8ae503fe)) (q (w 0x1bbc1c880550df6 0x7a026c00d006a 0x664024401f8992 0x7440a6805701aa) (w 0x24c00c816f02be 0x37407a800501ae 0x2a6c55886211556 0x1260068035009a)))) (q (q (q (w 0x2a6c00281d301ad 0x34202ac419009a 0x4c4245861b0556 0x3b417384c3097e) (w 0x131c032804111e6 0x79c4a3886b06ae 0x2124308862300aa 0x120c05e83e50cb2)) (q (w 0x137420c898f075e 0x1bbc37a86e50dd6 0x26c20680351556 0x57c0534041809a) (w 0x156026800501ae 0x25c413782a30c9d 0x60443584ff09a6 0x212402a81e7128e))) (q (q (w 0x10440e83af1112 0x1bac02680051556 0x3437786f50dca 0x188402484af006a) (w 0x361408005809a 0x2a4449685510e39 0x263c2f28659130e 0x1c5419f8ab1000a)) (q (w 0x112418084f909f6 0xe201ac00502a6 0x5245484039892a 0x1c5455889870072) (w 0x18bc2f2815309ba 0xe6002898f0cb2 0xa840e080cb036d 0x140a98299053e))))) (q (q (q (q (w 0x1cdc13489868083 0x54c38a80391562 0x144c785e5006a 0x145c0ad8a50806b) (w 0x263c020865905ca 0x77c19f800503b6 0x53427c81bb09f6 0xd40a984490602)) (q (w 0x8642b04039800a 0xd401c852f0282 0x15a201ac00502a6 0x2aec42385e30252) (w 0x32c15b850908c2 0x42014039800a 0x112c56d840707fa 0x195c150829b0b1e))) (q (q (w 0x20cc18e803f14ae 0x72a000c005108e 0xac43d9812f03b6 0x10600280e10542) (w 0x16642b4844b0f5d 0x104002829b03fe 0x18bc42381290002 0x182a000c005131e)) (q (w 0x71c05781ab03b6 0x179a020c04f0416 0x1ce404580970ace 0x3bc24387010e6e) (w 0x1040ff812b0a06 0xda44c780010162 0xd4234855d02ee 0x11d40be88b88003)))) (q (q (q (w 0x1063b285bf04c6 0x118455d84ef1399 0x32c15b83210a12 0x4242234049800a) (w 0xc5c09b832503fa 0x1234020404d800a 0x17cc026849f12ae 0x18bc2f28893074a)) (q (w 0x136341827d131e 0x1cb43778249090d 0x1f3c5414055800a 0x1c741c8840710d6) (w 0x1324315813100aa 0x7fa02bc3af0c8a 0x18ac02b805508ee 0x10202ac3af0c8a))) (q (q (w 0x15439b870d0f02 0x179402680b1052e 0x6940bb898f0c5e 0x40b280050092) (w 0xe40244001806a 0x601a80011562 0x1a6c315805d03a9 0x9a404b87370e72)) (q (w 0x19144c785e5020a 0x1f1201ccab1075e 0x9bc21584550e02 0xe444c7810f04d2) (w 0x10654888b9036a 0x2ac401c81a5020a 0x18bc2f280010e2a 0x1401a898f0cb2)))))) (q (q (q (q (q (w 0x13610b80048003 0x1202ac1910009 0x32c002405782a6 0x22e14b800480eb) (w 0x12053c2990009 0xa6c00240af853a 0x32e15b80048193 0x12068c29f0009)) (q (w 0x38400240d58432 0x39e149800481c3 0x12076c2b50009 0x116c0024105852a) (w 0x44e35b80048213 0x1208cc00d030d 0x5c4002411b82d2 0x3960728004823b))) (q (q (w 0x12090c7150009 0xb940024127913e 0x4ce29780048253 0x1209bc5310009) (w 0x14dc002413b9442 0x54e0bc8004827f 0x120b3c00d0bbd 0x69c0024169830a)) (q (w 0x5c6180800482df 0x120bcc9170009 0x6f40024181930e 0x3ee07d8004830b) (w 0x120c3c5090009 0x24d4002418b923e 0x65e0d680048323 0x120ccc5a50009)))) (q (q (q (w 0x1744002419b8b7a 0x2600480048343 0x120d3c5db0009 0x51c00241418282) (w 0x1860308004828f 0x1206fc0df0009 0xd9c00241ad83c2 0x6de2968004835f)) (q (w 0x41a050c0a10009 0xb740024107801a 0x6f641e80048377 0xa2002c0670009) (w 0x340114029801a 0x8e0ae812e801b 0x4640ce819f0f65 0x6b4072802280cf))) (q (q (w 0x11e4058803301cb 0x9408c415d8a06 0x6c421285688233 0x61c23088471576) (w 0x14020cec0750196 0x3aa0cfc52b0abe 0x3ae0cf81ff00a6 0x2c4045833300f5)) (q (w 0x11a42ae849701d6 0xaa40be82c080f7 0x1b3408785bf082a 0x1b9437a81cf14ea) (w 0x40ce807b0dd2 0x22c303407b806a 0x14c09540eb8666 0x7320bec1ff048e))))) (q (q (q (q (w 0x3ac0be419f82b6 0xd424b800100f6 0x126409684e280f7 0x4ac0ae8046825b) (w 0x4b40ff84690aba 0x1ec0008035092e 0x1d9454889fe808f 0x14ec4c78671005a)) (q (w 0xd40be84970a56 0x482016c0470002 0x40168ab1033a 0x23c0f44001806a) (w 0x1d400482ed1126 0x2ac43108abd1572 0xb401a80d70136 0x1a403040018002))) (q (q (w 0x9dc24687b0805b 0x9740fe81290a52 0x224c0ba8099074a 0x9f40a680e10686) (w 0xbfc09a40478d06 0x97c0408093090e 0x11c058808b02ea 0x16d2023c14d02ca)) (q (w 0x3ac034c39102d6 0x125c02380fb01aa 0x11e0008035005a 0xa8404c8a0904b9) (w 0xd7203dc0af0686 0x1574019815f01de 0x2492075c92508d2 0x2c40758261141e)))) (q (q (q (w 0x1a203dc14d00f6 0x1ec07d80d50666 0x424b8047005a 0x61c5584047806a) (w 0x11dc0168ab880d3 0x191440e806901aa 0x11c55e809b075e 0x452000c0350002)) (q (w 0x15940b84035811e 0x199a023c44902de 0x13c1708069802a 0x3ae000804700f7) (w 0x8e431d8407138d 0x324181821d03fe 0xb2c3d982610542 0x120c31185ed0c16))) (q (q (w 0x199c17381db08d2 0x402380eb02b2 0x32c11380a0822b 0x174c08a80f51562) (w 0x402380eb02b2 0x2bc06580388143 0x260a01cc0470142 0xa8406582c70082)) (q (w 0x196431784690bda 0xd40954041931e 0x238a01ac1ff048e 0x11e00a89e30b72) (w 0x7f401a81f90fde 0x401c80410192 0x2a441c8842a806b 0x17b401a81db0596))))))))) (q (q (q (q (q (q (q (w 0xd601c8469131e 0x2ae455e8ac315a5 0x19340bb8035103a 0x112401c811b075e) (w 0x2ac402040358002 0xe401a80af0196 0x1b4408980b6806b 0x29d438087330e62)) (q (w 0x17b415080cb04c6 0x1814147403988d2 0xb9c18181ff081a 0x13c0cf866706ee) (w 0x10602b803902d2 0x1884065819f02d1 0x402040a19562 0x4ba020c0350142))) (q (q (w 0x2bc57480ed0286 0x362020c041035a 0x1a9435386a10146 0xddc53986970d36) (w 0x263c3178469033e 0xe40b480970286 0xd4000898f021e 0x7c456940358082)) (q (w 0x26c40e8ab9157a 0x15c0208001006a 0x32c5588038806b 0xd601a80af0002) (w 0x1ea020c1b50ec1 0x1ee02b85bf03b6 0x1cdc4ab807301dd 0x1914234855d0dd2)))) (q (q (q (w 0x15c058807b075e 0xa3a039c0350002 0x2140ff840d011e 0x21203dc4870102) (w 0x4ac1c581ff012a 0xd4058807b039e 0x44079407380e6 0x103402b808f0c0a)) (q (w 0x1cc04d80d701b6 0x2c400084690aba 0x55c0344011806a 0x6e2034c16315d2) (w 0x13c00a8383070e 0x440bc81db15d2 0x56008800100d2 0x36a011c04d0045))) (q (q (w 0x35c04d8ad30802 0x29a027c09b081a 0x32c02e818f0046 0x1a2011cab10c42) (w 0x5402780230002 0x1cb2008c0010022 0x5639b87311586 0x1554570853b05b1)) (q (w 0x263c338850d0a1e 0x8e2df826909f6 0x4140b28123002a 0x193401a817700ae) (w 0x560088001075e 0x7fc01980471249 0x11a42ae826b01de 0x1ba2023c4830c52))))) (q (q (q (q (w 0x76c023804f8b7e 0x46c00a80b102c6 0x401a80110892 0x9a40a48736802b) (w 0x17b426e81811522 0x263c32c862f08d2 0xca423140478022 0x9c20a84cd09d6)) (q (w 0x22408f84e906fe 0xebc326802304d2 0x9e4c78097021e 0x22401381eb0231) (w 0x18d411140278b7e 0x1cc4066828d082a 0x3bc013873702c2 0x18a4234855d090e))) (q (q (w 0x263c32c80410906 0x13242894027821e 0x1ba437c8aab0046 0x19640b28039004e) (w 0x11c00a8011131e 0x5600080350162 0x103417686050011 0x26c55e8ab90c42)) (q (w 0x26008801501ae 0x4224802d0235 0x62c08d40118012 0x3ec0a0813306d2) (w 0x2400080570022 0x5601680088023 0x5d420381fd04b5 0x1c7424684c90132)))) (q (q (q (w 0x19143af877b0ed6 0x8e341827d075e 0x26420185b90809 0xb6206805a804f) (w 0x8403340358eba 0xd41958ac30056 0x5fc33b82e7004e 0x184c234855d091a)) (q (w 0xebc32686450906 0x864c786590082 0xcac45c840d010d 0x43c010876503c6) (w 0x10424186130c5e 0x86011898f0cb2 0xa437881fd02e9 0x1be4377887f08ee))) (q (q (w 0x19140b280230042 0x11dc55c4021875e 0x8404d881d157a 0x2400083af0c8a) (w 0x51a00ac0150022 0x125c00a80d502ea 0x600480010022 0x4ba004c0751561)) (q (w 0x4a2008c0e1033e 0x200ac15b159a 0x3f400040218482 0x6f4558402387c6) (w 0xa8400884f4804f 0x622014c13b0192 0x9c014402b83b6 0x15c011402781a2)))))) (q (q (q (q (q (w 0xc1c00e81aa8047 0x2b940ff402985f6 0x44014862114a2 0x8c02681690482) (w 0x46013800101ce 0x6cc0b140298332 0x7201ac011015e 0x4bc0728145001e)) (q (w 0xa4013804d006a 0x13a008c0110002 0x5a013c3770056 0x161404080ef0066) (w 0x5cc0138483090e 0x2c40a881a3060e 0x4aa00bc0010022 0x5c0ff8247136a))) (q (q (w 0x5e01080110162 0x2ae44f8848b0a45 0x1934003881d15a6 0x22c0bb8021075e) (w 0x8c00b80110012 0x1984056401180ae 0x49400e84c304f2 0x2c0078003021a)) (q (w 0x58c0a8892502be 0x44000801701ea 0x95c488841c8007 0x283a005c14f0306) (w 0x77c05781b302a6 0x2c1f1811d00ae 0x460008003029e 0x294426184c70b05)))) (q (q (q (w 0x97400782610c42 0x545748011030a 0x4740ef80df03b6 0x2c0a783e300ae) (w 0xba005c0010006 0x53c09b81270336 0xf040048a6a801f 0x130c11a84db05b6)) (q (w 0x6840178a83034e 0x9840ba800f0336 0x53c00580d5026e 0x1a1c000c0010006) (w 0xe15080cb1562 0x2714121826900dd 0x263c32c81e70172 0x426e83af1092))) (q (q (w 0xc10e80c88013 0x1be4497806c8007 0x179442485810206 0x44c783af0d06) (w 0x32c071400b81ae 0x460bb81ac801f 0xc5a00ac68d0001 0x6fc173838706fa)) (q (w 0x191431586770e5e 0x79c3738033075e 0x1ba44ab873900f2 0x1a3438087330e6e) (w 0x186a00bc0010012 0x46008801d8272 0x2e00b84dd0015 0x69400281930331))))) (q (q (q (q (w 0x1be407f80f71486 0xc00b80f50016 0x4406b40058002 0x140008003002e) (w 0x1e2001c00103ce 0x1600087330e02 0x29b422a400b8dd2 0x1ebc1cc802d031a)) (q (w 0x1ccc38082710386 0x2714343822903ce 0x464c7862f0002 0x2010caab1045) (w 0x1b9c002402388f6 0x1600a86e90002 0x42005c0150015 0xfdc0ff800b0066))) (q (q (w 0x5403e86e9000a 0x297435f400b802e 0x482008c26104e6 0x2cc00840178092) (w 0x9e0058001138a 0x11ea008c0111389 0xa602184690106 0x1dc3b2402b83ce)) (q (w 0x196401480b90486 0x271434381e70b8a 0x13740008469131e 0x242014c0270016) (w 0x1ac0608451065a 0x9c39786f8805b 0xa4555800103ce 0xa605f8638804f)))) (q (q (q (w 0x12d2008c02b0021 0x13240498019041e 0xcc01d848d0c56 0x65403c87650d0a) (w 0x196433a80410172 0x11a44c786830b8a 0x4005801102ca 0x4600080a9004e)) (q (w 0x10f41dc88d906c1 0x112403080590d32 0x1e4019820a8033 0x1a642038a7d0132) (w 0x2e44c7867100c2 0x4400084690b8a 0x31c00840278016 0x64015c001004e))) (q (q (w 0x2ea00cc00b0022 0x12ec4bc84cb02f6 0xafc12e402f896e 0x1b941f4802f0262) (w 0x18454282610dea 0xda44e286870452 0x19d423485c510fe 0x1bec01586f90d06)) (q (w 0x4400080270032 0x1d4007400b8016 0x2c00380f51562 0x46081800a801f) (w 0xfe41b6806b1239 0x131c18f82b900ca 0x184c31186290b8a 0x72443580bd07ca))))))) (q (q (q (q (q (q (w 0x3c379848308d2 0x1b94005809b081a 0x1bbc00081e70dea 0xb5a00cc0111556) (w 0x6a42fe8517072e 0x3c56981670882 0x22a426984d10462 0x24bc2ac86d50aae)) (q (w 0x42c37a86e501ae 0x17b4241862303ce 0x263c338865908d2 0x26c20683690002) (w 0x6400d80110016 0x372007c00b095e 0x4008800b1556 0x2340744019801e))) (q (q (w 0x1bcc1ca804508fe 0x740588075004a 0x1b9406b80030b82 0x188c0f381111562) (w 0x26c00084830c52 0x4400786f90016 0x6400d801906d2 0x7ec12a40038016)) (q (w 0xaca005c00307b6 0x2c40cb400f8716 0x43e580ef0102 0x4021800301f6) (w 0x2184008c00301f6 0x401183d88033 0x1200dc0030832 0x27d4007401d9536)))) (q (q (q (w 0x4400180fb01aa 0x2a6c00084830b0a 0x2aac078400f803a 0x1acc420800f0de2) (w 0x2a6c24185850022 0xc14174400f803a 0xf6c09f8191025e 0x86c00040118006)) (q (w 0xc007836901f6 0xc0fb400f9536 0x10e40218a24803b 0xc2714023909a) (w 0x79c1348022804f 0x8e0ff8001011e 0x292015c0030929 0xbe01581ff011e))) (q (q (w 0x24bc37c840d0f81 0x2b40318116806b 0x1a0412b816d0742 0x7ec43e814b0b3a) (w 0x246409f8031025e 0x7409e80c50322 0x5c007800307b6 0x40422e8936802f)) (q (w 0x3c001839f004e 0x79c3168220804f 0xc639687370dce 0x7fc01880230069) (w 0x5e0008017004e 0x1cdc42d8387003d 0x4401a802f129e 0x5c19f802b03fe))))) (q (q (q (q (w 0x9d409740178002 0xc0d781b71276 0x6a00bc017001e 0x440018419011e) (w 0x41a00dc01d03fe 0x1b9c42d862d01f2 0x1c04399872d0e62 0x106400b80010036)) (q (w 0x2400e80110006 0x132406781b68013 0x6437c8aab03ce 0x2407d83690016) (w 0x40c004c0010006 0x19cc01280448017 0x23417685c5038a 0x15643fb84b90cf6))) (q (q (w 0x79c20681390992 0x1b9420c86f9125e 0x14400180010016 0x2404d80d70c42) (w 0x46049800e8017 0x42412c801302a9 0x3540dd80550022 0x2ac4005800f0006)) (q (w 0x14c0ff40098012 0x1b9c01480b48017 0x29ca009c1e70e66 0xa44055838710e6) (w 0x27c0ff80130386 0x1ccc38080010006 0x12c0384013802a 0x19e404e4017801e)))) (q (q (q (w 0x1e430f8033007a 0x5c0ff885b0d06 0xe6c1cc83970d36 0x1cc40e183870c5a) (w 0x5438087330026 0x1fc00240138002 0x2c0078003073e 0x2e42d84d6800b)) (q (w 0x14399809f0e6e 0x1fd2002c0130006 0x1b9c39680ef005a 0x17a00bc7330e02) (w 0xa3c4d9841509fe 0xd1c138826f021e 0x126400b803f138a 0x125c007800307d2))) (q (q (w 0x1cc439c87330e02 0x44c786590e6e 0x1cdc24185850016 0x2400180150e66) (w 0x401b80050026 0x3ea005c019000b 0x1bc2009c0030186 0x263c31780130042)) (q (w 0x1bec00180fb06d2 0x1600480050016 0x11844db81930241 0x188400480010196) (w 0x2e0028ab100ea 0x32009c1030009 0x207436a84d30462 0x1bd43728ab101a6)))))) (q (q (w 0x263c2f2846d0c92 0x131c23383af1092 0x24000892f0d22 0x1404d8013081a) (w 0x6002801301b6 0x440cd81a114a5 0x3c0058523151a 0x35431080070012)) (w 0x180050002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h60 h61 h67 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561523 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1239,(R Z2220 u123 123),Z3651⟩,⟨Z512,Z1447,(R u48 Z2453 48),Z3875⟩,⟨(R u48 Z786 48),Z1789,(R Z2778 u62 62),Z3983⟩,⟨Z1038,(R (R Z2008 u111 111) u119 119),Z3333,Z4141⟩⟩,⟨⟨Z185,Z1288,Z2253,Z3721⟩,⟨Z606,Z1500,(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),Z2932,Z4027⟩,⟨(R u18 Z1083 18),(R (R Z2058 u112 112) u120 120),Z3467,(R u18 Z1083 18)⟩⟩,⟨⟨Z316,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3784⟩,⟨Z633,(R u32 Z1620 32),(R (R Z2642 u119 119) u123 123),Z3929⟩,⟨Z948,(R (R Z1900 u69 69) u97 97),(R u60 Z2981 60),Z4054⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2112 u73 73) u97 97),Z3540,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z402,Z1394,(R u126 Z2365 126),Z3831⟩,⟨Z718,(R u98 Z1740 98),Z2710,Z3956⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),(R u128 (R u126 Z3216 126) 128),Z4106⟩,⟨(R u32 Z1187 32),(R u98 Z2157 98),Z3603,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1248,(R u48 Z2224 48),Z3668⟩,⟨Z524,Z1464,(R (R u48 Z2460 48) u64 64),Z3883⟩,⟨(R u48 Z792 48),Z1799,(R Z2802 u120 120),Z3997⟩,⟨Z1046,(R u48 Z2013 48),Z3341,Z4147⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),(R (R Z2274 u112 112) u124 124),Z3739⟩,⟨Z614,(R u32 Z1512 32),(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨(R u82 Z910 82),Z1855,(R (R Z2938 u59 59) u61 61),Z4034⟩,⟨(R u18 Z1094 18),Z2067,Z3493,(R u18 Z1094 18)⟩⟩,⟨⟨(R u67 Z332 67),Z1349,(R (R Z2328 u111 111) u125 125),Z3803⟩,⟨Z643,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u60 (R u56 Z2652 56) 60),Z3935⟩,⟨Z952,(R u34 Z1906 34),(R Z3015 u124 124),Z4059⟩,⟨Z1156,(R u34 Z2119 34),Z3559,Z1156⟩⟩,⟨⟨(R u1 Z411 1),(R u60 (R u32 Z1401 32) 60),(R u63 (R u48 Z2385 48) 63),Z3847⟩,⟨Z725,Z1752,(R (R Z2724 u55 55) u61 61),(R Z3964 u79 79)⟩,⟨(R u82 Z1007 82),Z1958,(R u126 (R Z3228 u125 125) 126),Z4111⟩,⟨(R u56 Z1192 56),Z2170,Z3617,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1259,(R u60 Z2231 60),Z3684⟩,⟨(R Z536 u3 3),(R (R Z1473 u31 31) u61 61),Z2512,Z3895⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1811 34),(R u56 Z2878 56),Z4011⟩,⟨Z1058,(R u56 (R u48 Z2019 48) 56),Z3424,Z4159⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1306 18),Z2283,Z3760⟩,⟨Z618,(R u126 Z1533 126),Z2597,Z3918⟩,⟨Z917,Z1872,Z2958,Z4040⟩,⟨(R u82 Z1109 82),Z2080,Z3500,(R u82 Z1109 82)⟩⟩,⟨⟨Z353,(R (R Z1367 u31 31) u59 59),(R u48 Z2333 48),Z3813⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u34 (R u1 Z1668 1) 34),(R u60 (R u56 Z2664 56) 60),Z3944⟩,⟨(R u67 Z962 67),(R u34 Z1916 34),(R u60 Z3091 60),Z4081⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3575,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z423 1),(R u60 (R u32 Z1412 32) 60),(R u63 Z2394 63),Z3858⟩,⟨(R Z749 u31 31),(R Z1769 u3 3),Z2745,(R Z3970 u79 79)⟩,⟨(R u82 Z1011 82),(R Z1982 u55 55),Z3319,Z4118⟩,⟨Z1211,(R Z2195 u59 59),Z3632,Z1211⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1274,(R u60 Z2239 60),Z3704⟩,⟨(R u67 Z558 67),(R (R Z1495 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4022⟩,⟨(R (R Z1074 u69 69) u81 81),(R u56 (R u48 Z2028 48) 56),Z3460,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z309,(R u82 Z1322 82),(R Z2300 u61 61),Z3764⟩,⟨Z628,(R u126 Z1545 126),(R (R Z2619 u55 55) u59 59),Z3923⟩,⟨Z935,Z1880,(R (R Z2964 u123 123) u125 125),Z4045⟩,⟨Z1126,Z2091,Z3521,Z1126⟩⟩,⟨⟨Z395,(R (R Z1390 u95 95) u123 123),(R u126 Z2361 126),Z3826⟩,⟨Z701,(R u98 Z1735 98),(R (R Z2695 u120 120) u124 124),Z3951⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4093⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3589,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z497,(R (R Z1442 u96 96) u124 124),(R u63 Z2401 63),Z3863⟩,⟨(R u48 Z781 48),(R u67 Z1779 67),(R (R Z2752 u119 119) u125 125),(R Z3975 u79 79)⟩,⟨Z1025,Z1997,Z3326,Z4126⟩,⟨(R (R Z1233 u96 96) u120 120),Z2205,Z3641,(R (R Z1233 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1241,(R (R Z2221 u111 111) u123 123),Z3661⟩,⟨Z513,Z1452,(R (R u48 Z2456 48) u64 64),Z3880⟩,⟨(R u48 (R u32 Z787 32) 48),(R u67 Z1790 67),(R u126 Z2787 126),Z3985⟩,⟨Z1039,(R (R Z2009 u111 111) u119 119),Z3335,Z4142⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1290 18),Z2258,Z3722⟩,⟨Z607,(R u32 Z1501 32),(R u34 (R u18 Z2560 18) 34),Z3907⟩,⟨(R u82 Z906 82),Z1850,(R (R Z2933 u59 59) u61 61),Z4028⟩,⟨(R u18 Z1087 18),(R (R Z2063 u112 112) u120 120),Z3488,(R u18 Z1087 18)⟩⟩,⟨⟨Z320,Z1337,(R Z2324 u111 111),Z3787⟩,⟨Z634,(R u32 Z1623 32),(R (R Z2645 u119 119) u123 123),Z3930⟩,⟨(R u67 Z949 67),(R (R Z1901 u69 69) u97 97),(R Z2990 u62 62),Z4055⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2114 u73 73) u97 97),Z3542,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z403,(R u32 Z1395 32),(R u126 Z2374 126),Z3832⟩,⟨Z720,(R u98 Z1742 98),Z2719,Z3958⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),(R u128 (R u126 Z3217 126) 128),Z4107⟩,⟨(R u56 Z1189 56),(R u98 Z2158 98),Z3613,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1251,(R u48 Z2228 48),Z3670⟩,⟨Z525,(R (R Z1469 u31 31) u61 61),Z2488,Z3884⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1800 34),(R u56 Z2871 56),Z4002⟩,⟨Z1048,(R u56 Z2014 56),Z3384,Z4148⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1302 18),(R (R Z2275 u112 112) u124 124),Z3745⟩,⟨Z615,(R u32 Z1514 32),(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨(R u82 Z912 82),Z1866,Z2946,Z4036⟩,⟨(R u82 Z1103 82),Z2070,Z3495,(R u82 Z1103 82)⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z1363 u31 31) u59 59),Z2329,Z3805⟩,⟨Z654,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u56 Z2653 56),Z3937⟩,⟨(R u67 Z953 67),(R u34 Z1910 34),(R u60 Z3085 60),Z4060⟩,⟨Z1158,(R u34 Z2122 34),Z3564,Z1158⟩⟩,⟨⟨(R u1 Z417 1),(R u60 Z1403 60),(R u63 (R u48 Z2388 48) 63),Z3848⟩,⟨Z735,Z1754,(R (R Z2726 u55 55) u61 61),(R Z3965 u79 79)⟩,⟨(R u82 Z1008 82),Z1965,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4114⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2174,Z3618,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1262,(R u60 Z2233 60),Z3686⟩,⟨(R u67 Z546 67),Z1478,Z2513,Z3896⟩,⟨Z814,(R u34 Z1813 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4017⟩,⟨Z1064,(R u48 Z2020 48),Z3437,Z1064⟩⟩,⟨⟨Z300,Z1311,Z2285,Z3761⟩,⟨Z619,Z1534,Z2598,(R Z3919 u79 79)⟩,⟨Z922,Z1874,(R (R Z2959 u123 123) u125 125),Z4042⟩,⟨(R u82 Z1113 82),Z2083,Z3505,(R u82 Z1113 82)⟩⟩,⟨⟨Z379,Z1381,(R u48 Z2342 48),Z3816⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R u60 (R u56 Z2665 56) 60),Z3945⟩,⟨(R u67 Z963 67),(R u34 Z1917 34),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4083⟩,⟨(R Z1178 u119 119),(R u34 Z2132 34),Z3577,(R Z1178 u119 119)⟩⟩,⟨⟨(R u1 Z424 1),(R u60 (R u32 Z1413 32) 60),(R u63 Z2396 63),Z3860⟩,⟨(R Z750 u31 31),(R Z1770 u3 3),(R (R Z2747 u119 119) u125 125),(R Z3971 u79 79)⟩,⟨(R u82 Z1012 82),(R Z1983 u55 55),Z3321,Z4119⟩,⟨Z1214,(R Z2196 u59 59),Z3633,Z1214⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z1282 u73 73) u81 81),(R u60 (R u48 Z2240 48) 60),Z3716⟩,⟨Z571,(R (R Z1496 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3901⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),Z2912,Z4023⟩,⟨Z1076,(R u56 (R u48 Z2031 48) 56),Z3463,Z1076⟩⟩,⟨⟨Z310,(R u82 Z1323 82),(R Z2302 u61 61),Z3765⟩,⟨Z630,(R u126 Z1546 126),(R (R Z2620 u55 55) u59 59),Z3924⟩,⟨(R Z938 u3 3),Z1881,Z2965,Z4047⟩,⟨Z1129,Z2093,Z3524,Z1129⟩⟩,⟨⟨Z399,(R Z1391 u123 123),Z2362,Z3828⟩,⟨Z703,(R u98 Z1736 98),(R (R Z2699 u120 120) u124 124),Z3953⟩,⟨(R u18 Z982 18),(R u98 Z1936 98),(R (R u60 Z3097 60) u64 64),Z4097⟩,⟨Z1182,(R u98 Z2151 98),Z3591,Z1182⟩⟩,⟨⟨Z498,(R (R Z1443 u96 96) u124 124),(R u63 Z2402 63),Z3864⟩,⟨(R u32 Z783 32),Z1780,Z2753,(R Z3976 u79 79)⟩,⟨Z1027,(R (R Z2005 u111 111) u119 119),Z3327,Z4127⟩,⟨(R (R Z1234 u96 96) u120 120),Z2211,Z3642,(R (R Z1234 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1242,(R (R Z2222 u111 111) u123 123),Z3663⟩,⟨Z518,Z1453,(R (R u48 Z2458 48) u64 64),Z3881⟩,⟨(R u32 Z789 32),(R u67 Z1791 67),(R u126 Z2788 126),Z3993⟩,⟨Z1043,(R (R Z2010 u111 111) u119 119),Z3337,Z4143⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1293 18),(R (R Z2270 u112 112) u124 124),Z3733⟩,⟨Z612,(R u32 Z1502 32),(R u34 (R u18 Z2561 18) 34),Z3908⟩,⟨(R u82 Z907 82),Z1852,(R (R Z2934 u59 59) u61 61),Z4029⟩,⟨(R u18 Z1088 18),Z2064,Z3489,(R u18 Z1088 18)⟩⟩,⟨⟨(R Z322 u3 3),Z1341,(R (R Z2325 u111 111) u125 125),Z3789⟩,⟨Z637,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3933⟩,⟨Z950,(R (R Z1903 u69 69) u97 97),(R u126 Z2997 126),Z4057⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2115 u73 73) u97 97),Z3543,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z404,(R u32 Z1399 32),(R u126 Z2375 126),Z3835⟩,⟨Z721,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2721 u55 55) u61 61),(R Z3961 u79 79)⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),(R u128 (R u126 Z3218 126) 128),Z4108⟩,⟨(R u32 Z1190 32),(R u98 Z2160 98),Z3614,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1254,(R u60 (R u48 Z2229 48) 60),Z3680⟩,⟨Z528,(R (R Z1470 u31 31) u61 61),Z2499,Z3885⟩,⟨(R u48 Z795 48),(R u34 Z1801 34),(R u56 Z2872 56),Z4005⟩,⟨Z1051,(R u48 Z2016 48),Z3385,Z4153⟩⟩,⟨⟨Z287,(R u18 Z1303 18),Z2276,Z3756⟩,⟨Z616,(R Z1525 u62 62),(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨(R u82 Z914 82),Z1867,Z2947,Z4038⟩,⟨(R u82 Z1107 82),Z2076,Z3496,(R u82 Z1107 82)⟩⟩,⟨⟨Z336,(R (R Z1364 u31 31) u59 59),(R u48 Z2330 48),Z3806⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u34 (R u1 Z1663 1) 34),(R u60 Z2655 60),(R Z3940 u79 79)⟩,⟨(R u67 Z960 67),(R u34 Z1911 34),(R u60 Z3086 60),Z4062⟩,⟨Z1161,(R u34 Z2125 34),Z3572,Z1161⟩⟩,⟨⟨(R u1 Z420 1),(R u60 Z1404 60),(R u63 (R u48 Z2390 48) 63),Z3849⟩,⟨(R Z747 u31 31),Z1763,Z2732,(R Z3967 u79 79)⟩,⟨(R u82 Z1009 82),Z1971,Z3317,Z4116⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2191 u59 59),Z3619,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1265,(R u60 (R u48 Z2235 48) 60),Z3688⟩,⟨(R u67 Z547 67),Z1481,Z2525,(R Z3897 u79 79)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1826 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4018⟩,⟨(R (R Z1070 u69 69) u81 81),(R u56 Z2021 56),Z3445,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z302,(R u82 Z1316 82),(R Z2297 u61 61),Z3762⟩,⟨Z621,(R u126 Z1535 126),(R (R Z2615 u55 55) u59 59),Z3920⟩,⟨Z924,Z1875,(R (R Z2960 u123 123) u125 125),Z4043⟩,⟨(R u82 Z1114 82),Z2086,Z3506,(R u82 Z1114 82)⟩⟩,⟨⟨Z389,(R Z1388 u95 95),(R u48 Z2344 48),Z3817⟩,⟨Z694,(R u34 Z1719 34),Z2683,Z3947⟩,⟨(R u18 Z971 18),(R u34 Z1918 34),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4088⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3578,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z426 1),Z1423,(R u63 Z2398 63),Z3861⟩,⟨Z777,Z1777,(R (R Z2748 u119 119) u125 125),(R Z3973 u79 79)⟩,⟨Z1021,(R Z1984 u55 55),Z3323,Z4121⟩,⟨(R (R Z1230 u96 96) u120 120),Z2198,Z3635,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R Z1285 u73 73) u81 81),(R u48 Z2241 48),Z3718⟩,⟨Z588,(R (R Z1497 u95 95) u125 125),Z2541,Z3902⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),Z2921,Z4024⟩,⟨(R u18 Z1077 18),Z2041,Z3464,(R u18 Z1077 18)⟩⟩,⟨⟨Z314,(R u82 Z1325 82),Z2311,Z3773⟩,⟨Z631,(R u32 Z1617 32),Z2636,Z3926⟩,⟨(R Z940 u3 3),Z1886,(R u60 Z2968 60),Z4051⟩,⟨Z1135,Z2096,Z3536,Z1135⟩⟩,⟨⟨Z400,(R (R Z1392 u95 95) u123 123),(R u126 Z2363 126),Z3829⟩,⟨Z706,(R u98 Z1737 98),Z2700,Z3954⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),(R u128 (R u126 Z3214 126) 128),Z4103⟩,⟨(R u32 Z1184 32),(R u98 Z2152 98),Z3596,(R u32 Z1184 32)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1445 u96 96) u124 124),(R u48 Z2446 48),Z3866⟩,⟨(R u48 Z784 48),(R u67 Z1781 67),(R u56 Z2756 56),(R Z3978 u79 79)⟩,⟨Z1032,(R Z2006 u111 111),Z3328,Z4128⟩,⟨Z1235,(R (R Z2217 u111 111) u123 123),Z3644,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1247,Z2223,Z3665⟩,⟨Z519,Z1455,(R (R u48 Z2459 48) u64 64),Z3882⟩,⟨(R u48 Z790 48),(R u67 Z1792 67),Z2789,Z3995⟩,⟨Z1044,Z2011,Z3339,Z4144⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1297 18),(R (R Z2272 u112 112) u124 124),Z3735⟩,⟨Z613,(R u32 Z1503 32),(R u98 (R u82 Z2577 82) 98),Z3910⟩,⟨(R u82 Z909 82),Z1854,(R (R Z2935 u59 59) u61 61),Z4031⟩,⟨(R u18 Z1089 18),Z2065,Z3491,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z323 u3 3),Z1344,(R (R Z2326 u111 111) u125 125),Z3801⟩,⟨Z638,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2647,Z3934⟩,⟨(R u67 Z951 67),Z1905,(R u126 Z2998 126),Z4058⟩,⟨(R (R Z1155 u31 31) u55 55),Z2117,Z3553,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z405,(R u32 Z1400 32),(R Z2377 u112 112),Z3837⟩,⟨Z723,Z1746,(R (R Z2722 u55 55) u61 61),(R Z3963 u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R u128 (R u126 Z3219 126) 128),Z4109⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u98 Z2163 98),Z3616,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1256,(R u48 Z2230 48),Z3683⟩,⟨Z531,(R (R Z1471 u31 31) u61 61),Z2511,Z3886⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1810 34),(R u56 Z2875 56),Z4007⟩,⟨Z1053,(R u56 Z2017 56),Z3397,Z4155⟩⟩,⟨⟨Z288,(R u18 Z1305 18),Z2281,Z3758⟩,⟨Z617,Z1532,Z2594,Z3915⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1868,Z2948,Z4039⟩,⟨(R u82 Z1108 82),Z2077,Z3498,(R u82 Z1108 82)⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1366 u31 31) u59 59),(R u48 Z2331 48),Z3810⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u34 (R u1 Z1666 1) 34),(R u60 Z2656 60),Z3943⟩,⟨Z961,(R u34 Z1912 34),(R u60 Z3087 60),Z4079⟩,⟨(R Z1176 u95 95),(R u34 Z2128 34),Z3574,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z421 1),(R u60 (R u32 Z1407 32) 60),(R u63 (R u48 Z2392 48) 63),Z3854⟩,⟨(R Z748 u31 31),(R Z1768 u3 3),Z2736,(R Z3969 u79 79)⟩,⟨(R u82 Z1010 82),(R Z1979 u55 55),Z3318,Z4117⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2193 u59 59),Z3620,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1268,(R u48 Z2236 48),Z3697⟩,⟨Z548,Z1490,(R (R Z2537 u81 81) u97 97),Z3898⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1827 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4020⟩,⟨(R (R Z1072 u69 69) u81 81),(R u56 (R u48 Z2025 48) 56),Z3456,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z308,(R u82 Z1319 82),(R Z2299 u61 61),Z3763⟩,⟨Z622,(R u126 Z1536 126),(R (R Z2616 u55 55) u59 59),Z3922⟩,⟨Z926,Z1877,(R (R Z2961 u123 123) u125 125),Z4044⟩,⟨(R u82 Z1119 82),Z2088,Z3519,(R u82 Z1119 82)⟩⟩,⟨⟨Z391,(R (R Z1389 u95 95) u123 123),(R Z2354 u62 62),Z3823⟩,⟨Z695,(R u34 (R Z1729 u2 2) 34),(R (R Z2694 u120 120) u124 124),Z3949⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4091⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3579,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z469,Z1428,(R u63 Z2399 63),Z3862⟩,⟨(R u32 Z780 32),Z1778,(R (R Z2750 u119 119) u125 125),(R Z3974 u79 79)⟩,⟨Z1023,Z1985,Z3325,Z4125⟩,⟨(R (R Z1232 u96 96) u120 120),Z2200,Z3639,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1286 u73 73) u81 81),(R u60 (R u48 Z2242 48) 60),Z3719⟩,⟨Z590,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2922,Z4026⟩,⟨(R u18 Z1081 18),Z2044,Z3465,(R u18 Z1081 18)⟩⟩,⟨⟨Z315,(R u82 Z1328 82),Z2320,Z3774⟩,⟨Z632,(R u32 Z1618 32),(R (R Z2641 u119 119) u123 123),Z3928⟩,⟨(R Z941 u3 3),Z1892,(R u60 Z2969 60),Z4053⟩,⟨Z1141,Z2102,Z3539,Z1141⟩⟩,⟨⟨Z401,(R (R Z1393 u95 95) u123 123),Z2364,Z3830⟩,⟨Z715,(R u98 Z1739 98),Z2706,Z3955⟩,⟨(R u18 Z984 18),(R u98 Z1938 98),(R u128 (R u126 Z3215 126) 128),Z4104⟩,⟨(R u56 Z1186 56),(R u98 Z2154 98),Z3602,(R u56 Z1186 56)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1446 u96 96) u124 124),(R u48 Z2448 48),Z3868⟩,⟨(R u32 Z785 32),(R u67 Z1782 67),(R u56 Z2757 56),Z3981⟩,⟨Z1037,(R Z2007 u119 119),Z3331,Z4130⟩,⟨Z1236,(R (R Z2219 u111 111) u123 123),Z3649,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
