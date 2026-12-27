import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2500257 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (lf 56628540203047) (lf 14832771277) (lf 139104127639757)) (node (node (lf 1140973579) (lf 12215148598) (lf 1140973579) (lf 1140973579)) (lf 11879702699) (lf 117661972979858) (lf 70926621122665)) (node (node (lf 3691192343) (lf 15435874371) (lf 3691192343) (lf 3691192343)) (lf 1499305) (lf 123709622493337) (lf 3424537)) (node (lf 121506840682637) (lf 1876169) (lf 106993846205060452603936802) (lf 3293521))) (node (node (node (lf 4765048839) (lf 95667175669776) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 14027448519) (lf 1925295)) (node (node (lf 783705509597364358) (lf 15704809578) (lf 783705509597364358) (lf 783705509597364358)) (lf 16174686377) (lf 16443449557) (lf 70926889492541)) (node (node (lf 963870386017198226) (lf 15369683030) (lf 963870386017198226) (lf 963870386017198226)) (lf 1414163272303001642) (lf 190221686226970) (lf 3162411)) (node (lf 1318945) (lf 118211393167559) (lf 1612345848116297766) (lf 3440993))) (node (node (node (lf 110510650499207) (lf 100065759117336) (lf 110510650499207) (lf 110510650499207)) (lf 129205167038635) (lf 53331750363153) (lf 13577380161132188794928)) (node (node (lf 1812111379) (lf 128654538260526) (lf 1812111379) (lf 1812111379)) (lf 102816485367955) (lf 118761685926038) (lf 3129472)) (node (node (lf 7969714099905612644488) (lf 15705350250) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860077) (lf 68725987057693) (lf 3473719)) (node (lf 15100813469) (lf 14027399367) (lf 108807751488355205353373736) (lf 3391851))) (node (node (node (lf 13624254603) (lf 100066027552796) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 132506252353681) (lf 2007157)) (node (node (lf 14161436819) (lf 12482797626) (lf 14161436819) (lf 14161436819)) (lf 1482901) (lf 66526963769417) (lf 3416479)) (node (node (lf 85772310036618) (lf 138555109113976) (lf 85772310036618) (lf 85772310036618)) (lf 16980091053) (lf 70925010313297) (lf 3260741)) (node (lf 10773348927599370633250) (lf 5302214667) (lf 1630362445917274154) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 14832738445) (lf 132507057627309)) (node (node (lf 43433863553039) (lf 13825064995) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688749) (lf 5973385299) (lf 1693423836756607080)) (node (node (lf 47832447000599) (lf 16912449603) (lf 47832447000599) (lf 47832447000599)) (lf 1482905) (lf 136904298930329) (lf 3408159)) (node (lf 8117414157133615939724) (lf 125358554317000) (lf 827491) (lf 3490135))) (node (node (node (lf 10134610055) (lf 117657408552976) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 62127843434573) (lf 1080992568866095278)) (node (node (lf 44531361882121) (lf 16644333688) (lf 44531361882121) (lf 44531361882121)) (lf 1466419) (lf 1761367) (lf 14020102025498824900668)) (node (node (lf 48930482233367) (lf 136353804124246) (lf 48930482233367) (lf 48930482233367)) (lf 103916399648939) (lf 6510321741) (lf 3326251)) (node (lf 2214797329) (lf 127008023044231) (lf 15503777959) (lf 3162467))) (node (node (node (lf 900812294652502150) (lf 117657945423896) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633859947400709554314) (lf 123709085573325) (lf 16175145169)) (node (node (lf 5570224147) (lf 102266795671606) (lf 5570224147) (lf 5570224147)) (lf 837768498751226002) (lf 1777753) (lf 8658034801)) (node (node (lf 3959660571) (lf 16644874360) (lf 3959660571) (lf 3959660571)) (lf 11658900734476825231388) (lf 123709890928797) (lf 3391803)) (node (lf 15100813457) (lf 14564335817) (lf 136905372803273) (lf 3178861))) (node (node (node (lf 13624369291) (lf 117658213859356) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 8855446076609906966672) (lf 8389566549)) (node (node (lf 46731190542357) (lf 12483076154) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 103972048137830297584173128) (lf 3547567)) (node (lf 33537051025421) (lf 9298010295745849426076) (lf 12987084341976316379168) (lf 3211591)) (node (lf 1417385) (lf 129206509478091) (lf 1941613) (lf 3277173)))) (node (node (node (node (lf 89070240874630) (lf 3506559) (lf 89070240874630) (lf 89070240874630)) (lf 8486322021408760414342) (lf 44535523139655) (lf 9298226494919463764140)) (node (node (lf 5301723143) (lf 15033172003) (lf 5301723143) (lf 5301723143)) (lf 11216124826914660876304) (lf 6241853525) (lf 136905641238745)) (node (node (lf 5838659591) (lf 15369617486) (lf 5838659591) (lf 5838659591)) (lf 2039977) (lf 9150593986187843141784) (lf 3522847)) (node (lf 2214780943) (lf 56630687899719) (lf 1876195) (lf 3359067))) (node (node (node (lf 13355901063) (lf 128652524994576) (lf 13355901063) (lf 13355901063)) (lf 58827831894059) (lf 44535523123217) (lf 62129722695729)) (node (node (lf 114910844559501) (lf 102266258800686) (lf 114910844559501) (lf 114910844559501)) (lf 3557187603) (lf 1540279456911474710) (lf 139104664527037)) (node (node (lf 10330573015638421454856) (lf 126458870415456) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103366643826842) (lf 6241820701) (lf 3457327)) (node (lf 53328528777241) (lf 5436416071) (lf 62129454243913) (lf 3424615))) (node (node (node (lf 5033287691) (lf 126454038577176) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 132506252353743) (lf 1085497268139327664)) (node (node (lf 82814444134824463330082835) (lf 123157516910646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187605) (lf 53332287348809) (lf 3162371)) (node (node (lf 221203) (lf 131956831289446) (lf 221203) (lf 221203)) (lf 16980091067) (lf 139103053717661) (lf 3522875)) (node (lf 352291) (lf 14564270217) (lf 8855486620552901755048) (lf 3285391))) (node (node (node (lf 86321394720907) (lf 126454307012636) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349415) (lf 5839167571) (lf 112434676557187076642734132)) (node (node (lf 99516339658901) (lf 131953878499386) (lf 99516339658901) (lf 99516339658901)) (lf 170427993604118) (lf 119311441764505) (lf 3391755)) (node (lf 85837127537679366701088780) (lf 12617908384) (lf 123709890896033) (lf 3408207)) (node (lf 1876141) (lf 5436448843) (lf 68726792478797) (lf 3375481)))) (node (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 1504246261309063238) (lf 1974479)) (node (node (lf 113809185431691) (lf 1876131) (lf 113809185431691) (lf 113809185431691)) (lf 16174686383) (lf 14832804051) (lf 136905574121688)) (node (node (lf 118209782161559) (lf 136353267253326) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 6241738779) (lf 3326245)) (node (lf 157232310468630) (lf 56630687883271) (lf 1892455) (lf 3490139))) (node (node (node (lf 40133852274697) (lf 85772107743256) (lf 40133852274697) (lf 40133852274697)) (lf 90068884478223274941366282) (lf 62128917192781) (lf 70926083956785)) (node (node (lf 7674638247921714299016) (lf 123156980039726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959840787) (lf 119311441649815) (lf 139104597409980)) (node (node (lf 10268893321) (lf 138553498501216) (lf 10268893321) (lf 10268893321)) (lf 1548349) (lf 68725987057749) (lf 3277107)) (node (lf 10805813401) (lf 5973352521) (lf 66528037642313) (lf 3211625))) (node (node (node (lf 80396297311661228071944203) (lf 138548666662936) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 7315365933) (lf 132505178579089) (lf 203417436569682)) (node (node (lf 12013723795) (lf 128655075131446) (lf 12013723795) (lf 12013723795)) (lf 12685058227) (lf 66526426882073) (lf 3260675)) (node (node (lf 3959644179) (lf 136355146301546) (lf 3959644179) (lf 3959644179)) (lf 139100906021021) (lf 1135028616360984732) (lf 3547567)) (node (lf 1400995) (lf 5302231115) (lf 59930564976683) (lf 3457393))) (node (node (node (lf 112711552966797) (lf 138548935098396) (lf 112711552966797) (lf 112711552966797)) (lf 1360113478899417126) (lf 712787) (lf 1117027413064843444)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 12282290327) (lf 136903762043081) (lf 3424531)) (node (lf 121506840682651) (lf 811075) (lf 123709823778976) (lf 3539279)) (node (lf 30239724216359) (lf 7315529805) (lf 110016382146554406048989228) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3441021) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003266567) (lf 15906513101) (lf 139104127639725)) (node (node (lf 43431850270727) (lf 12482723875) (lf 43431850270727) (lf 43431850270727)) (lf 792729753094504590) (lf 14228807826) (lf 66528306077785)) (node (node (lf 5838675991) (lf 15704342595) (lf 5838675991) (lf 5838675991)) (lf 1499289) (lf 136903762026649) (lf 3490073)) (node (lf 6936696433977169445004) (lf 1745101) (lf 126459139874978) (lf 3408215))) (node (node (node (lf 9597689991) (lf 100065222246416) (lf 9597689991) (lf 9597689991)) (lf 1384585) (lf 936862535504150670) (lf 1892559)) (node (node (lf 927820697673220230) (lf 16107044899) (lf 927820697673220230) (lf 927820697673220230)) (lf 132503030800529) (lf 14564368533) (lf 70926889361469)) (node (node (lf 963870386017198214) (lf 126458199326806) (lf 963870386017198214) (lf 963870386017198214)) (lf 1414163272303001626) (lf 190221015138330) (lf 3195179)) (node (lf 2214830105) (lf 127008023060679) (lf 1612345848116068390) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 102264782405656) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649227) (lf 62128917192721) (lf 13577380161131920359472)) (node (node (lf 5570207763) (lf 131953073193006) (lf 5570207763) (lf 5570207763)) (lf 102816619585683) (lf 972895731106496662) (lf 8658067577)) (node (node (lf 1269787) (lf 16107044965) (lf 1269787) (lf 1269787)) (lf 68723570860061) (lf 68725718556701) (lf 3506487)) (node (lf 10805780625) (lf 14564270279) (lf 136905372803303) (lf 3457387))) (node (node (node (lf 10403045515) (lf 102265050841116) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 8855446076609906966728) (lf 8389599349)) (node (node (lf 1220629) (lf 113262180548666) (lf 1220629) (lf 1220629)) (lf 2007221) (lf 53332287234073) (lf 3449251)) (node (lf 102264984453258) (lf 16980091037) (lf 53332287299617) (lf 3293509)) (node (lf 1384611) (lf 58829174300683) (lf 1630361895557480490) (lf 3424627)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (lf 88859811120682653817520134) (lf 15906480269) (lf 139104127393965)) (node (node (lf 3154239499) (lf 13825761358) (lf 3154239499) (lf 3154239499)) (lf 26941189333009) (lf 6241820755) (lf 1693423836756607064)) (node (node (lf 3691175955) (lf 117661569302606) (lf 3691175955) (lf 3691175955)) (lf 2039989) (lf 136903761928345) (lf 3440927)) (node (lf 8117414157133615890572) (lf 1630279) (lf 860261) (lf 3539287))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (lf 32438747504683) (lf 44535523155985) (lf 1974385)) (node (node (lf 44533509398537) (lf 16912449571) (lf 44533509398537) (lf 44533509398537)) (lf 32439284441139) (lf 48934106587207) (lf 14020102025498824769596)) (node (node (lf 48929945346057) (lf 138552827412566) (lf 48929945346057) (lf 48929945346057)) (lf 103916399583387) (lf 8389402717) (lf 3359023)) (node (lf 6509830169) (lf 963883583378350214) (lf 1044962122311188646) (lf 3309923))) (node (node (node (lf 1138699) (lf 123155503644696) (lf 1138699) (lf 1138699)) (lf 8633913990596238000266) (lf 114912858316945) (lf 16174948529)) (node (node (lf 3422773267) (lf 12214362166) (lf 3422773267) (lf 3422773267)) (lf 837769598262853778) (lf 53332287348821) (lf 8658034785)) (node (node (lf 237595) (lf 16912449637) (lf 237595) (lf 237595)) (lf 12685107381) (lf 139103322218701) (lf 3440955)) (node (lf 1008894837687255184) (lf 15638077641) (lf 136905372803241) (lf 3244397))) (node (node (node (lf 13624500363) (lf 123155772080156) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 8855446076609906933904) (lf 8389566517)) (node (node (lf 10182981059645553156114) (lf 15369453626) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 30239992635415) (lf 103972048106303450790821912) (lf 3383707)) (node (lf 51129237069837) (lf 1548465) (lf 12987084341976047943712) (lf 3342663)) (node (lf 1482921) (lf 113263389532298) (lf 68727060930667) (lf 3309941)))) (node (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 44535523139599) (lf 9298240007367613317292)) (node (node (lf 5301985295) (lf 15033720928) (lf 5301985295) (lf 5301985295)) (lf 11879702701) (lf 7852499029) (lf 16712114409)) (node (node (lf 5838921751) (lf 126457662455886) (lf 5838921751) (lf 5838921751)) (lf 2039961) (lf 9150593986187708924056) (lf 3178789)) (node (lf 1812127759) (lf 56630687948871) (lf 1908965) (lf 3391835))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (lf 58827026554891) (lf 62128917192783) (lf 70926084186193)) (node (node (lf 114910844690577) (lf 11677491246) (lf 114910844690577) (lf 114910844690577)) (lf 32439284424723) (lf 1540279456911376406) (lf 139104664395965)) (node (node (lf 10330573015638421438472) (lf 128657893703776) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 103366643761306) (lf 8389369933) (lf 3506479)) (node (lf 53328528777233) (lf 5973286983) (lf 62129454243881) (lf 3457383))) (node (node (node (lf 2885902347) (lf 128653061865496) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 123709085573265) (lf 7852548179)) (node (node (lf 10403094675) (lf 12214640694) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 66526963769431) (lf 3187075)) (node (node (lf 3959644171) (lf 136354877866086) (lf 3959644171) (lf 3959644171)) (lf 103916399665309) (lf 139103053652125) (lf 3178813)) (node (lf 417827) (lf 15638012041) (lf 9150634525732254580904) (lf 3375473))) (node (node (node (lf 95118293049483) (lf 128653330300956) (lf 95118293049483) (lf 95118293049483)) (lf 26941189349391) (lf 5839167571) (lf 139104933028053)) (node (node (lf 117108525703317) (lf 136351925076026) (lf 117108525703317) (lf 117108525703317)) (lf 1396146124410372118) (lf 123709622509769) (lf 3244303)) (node (lf 85837127663781805736280084) (lf 581699) (lf 123709622460577) (lf 3440975)) (node (lf 1876149) (lf 6241755211) (lf 68726792478765) (lf 3424633)))) (node (node (node (node (lf 4764852231) (lf 85771570872336) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 1504246261309063182) (lf 1974447)) (node (node (lf 96216999387271) (lf 15435874339) (lf 96216999387271) (lf 96216999387271)) (lf 11879686289) (lf 16443416787) (lf 2072701)) (node (node (lf 118209782145171) (lf 138552290541646) (lf 118209782145171) (lf 118209782145171)) (lf 33539064487963) (lf 5570650139) (lf 3162407)) (node (lf 157232310468622) (lf 98530627489893313900199942) (lf 57731273482311) (lf 3539291))) (node (node (node (lf 9740205152083120300038) (lf 10200834072) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 90068884532266470469812234) (lf 53331750395921) (lf 13577380161132188991568)) (node (node (lf 7674638256168252850316) (lf 11677769774) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 92484965266054652776169490) (lf 118211661586583) (lf 139104597278908)) (node (node (lf 14563877015) (lf 15435874405) (lf 14563877015) (lf 14563877015)) (lf 33539064504349) (lf 53332555767837) (lf 3359031)) (node (lf 123705863938201) (lf 7047094345) (lf 66528037642281) (lf 3228009))) (node (node (node (lf 9597722763) (lf 10469269532) (lf 9597722763) (lf 9597722763)) (lf 11879686315) (lf 132506252353737) (lf 203417436569650)) (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (lf 12148170901) (lf 66526963769429) (lf 3293443)) (node (node (lf 3959644171) (lf 138554169589866) (lf 3959644171) (lf 3959644171)) (lf 12685058205) (lf 1843297) (lf 3178821)) (node (lf 1466531) (lf 58829174317131) (lf 58830516477995) (lf 3482023))) (node (node (node (lf 918828891648401546) (lf 11677319203) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417102) (lf 5839151123) (lf 1135041811574325428)) (node (node (lf 1677910035) (lf 15033172035) (lf 1677910035) (lf 1677910035)) (lf 100617260679318) (lf 119311441666201) (lf 3178773)) (node (lf 86322065875085) (lf 11953940565911115726914) (lf 123709555343520) (lf 3178833)) (node (lf 56628003282983) (lf 7315628109) (lf 110016824868412175078228012) (lf 3219847))))) (node (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 14027432077) (lf 139104396091597)) (node (node (lf 3154255887) (lf 12483584058) (lf 3154255887) (lf 3154255887)) (lf 1450033) (lf 14363025554) (lf 70926621024345)) (node (node (lf 30238247673863) (lf 16107044931) (lf 30238247673863) (lf 30238247673863)) (lf 2039991) (lf 136904298930377) (lf 3391773)) (node (lf 8117288054694580748428) (lf 1876173) (lf 128658163130530) (lf 3424599))) (node (node (node (lf 11208302727) (lf 102264245534736) (lf 11208302727) (lf 11208302727)) (lf 1908905) (lf 1712209) (lf 1892527)) (node (node (lf 927837190347636870) (lf 16107462768) (lf 927837190347636870) (lf 927837190347636870)) (lf 16174686353) (lf 16443482325) (lf 68727329366109)) (node (node (lf 963870385950048390) (lf 128657222615126) (lf 963870385950048390) (lf 963870385950048390)) (lf 1414163272302936090) (lf 1810525) (lf 3244331)) (node (lf 2214830097) (lf 127008023109831) (lf 1612345298024710182) (lf 3514795))) (node (node (node (lf 756688309946753158) (lf 10201096216) (lf 756688309946753158) (lf 756688309946753158)) (lf 129205167055019) (lf 101553901350691461298487368) (lf 16175177961)) (node (node (lf 1812127763) (lf 136351119769646) (lf 1812127763) (lf 1812127763)) (lf 837769598330101922) (lf 118761685827734) (lf 8658067569)) (node (node (lf 1946378259) (lf 16108003440) (lf 1946378259) (lf 1946378259)) (lf 68723570810909) (lf 68725718491165) (lf 3522871)) (node (lf 123705863905425) (lf 15638012103) (lf 136904835915977) (lf 3506539))) (node (node (node (lf 11476787339) (lf 10469531676) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 8265082710607389065360) (lf 8121131093)) (node (node (lf 15944596496403) (lf 117660227125306) (lf 15944596496403) (lf 15944596496403)) (lf 16443220149) (lf 66526963769369) (lf 3482023)) (node (lf 1286173) (lf 139100905971869) (lf 12987084341976316444752) (lf 3342661)) (node (lf 1417379) (lf 7181262859) (lf 15906726059) (lf 3506547)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 8707854109071898132620) (lf 9298240007368016167116)) (node (node (lf 5301723147) (lf 14362001443) (lf 5301723147) (lf 5301723147)) (lf 62125695688745) (lf 7852433491) (lf 1693419988130267224)) (node (node (lf 5838659603) (lf 123159127523406) (lf 5838659603) (lf 5838659603)) (lf 16711590041) (lf 9150593986187843240088) (lf 3473695)) (node (lf 2214813719) (lf 47834058006599) (lf 893029) (lf 3211609))) (node (node (node (lf 13355835527) (lf 15369109520) (lf 13355835527) (lf 13355835527)) (lf 58827026571307) (lf 53331750412361) (lf 70926084186217)) (node (node (lf 82209907429036952849072140) (lf 16912769148) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3691421747) (lf 48934106488855) (lf 14020102025498287898684)) (node (node (lf 84628054144109948558278664) (lf 15033213024) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 846779546229620890) (lf 6510321693) (lf 3408175)) (node (lf 6509830161) (lf 1035941177416278150) (lf 1908841) (lf 3342691))) (node (node (node (lf 1812062219) (lf 10201374744) (lf 1812062219) (lf 1812062219)) (lf 8633913991695749628042) (lf 123709085573321) (lf 132507057856721)) (node (node (lf 5570256915) (lf 113261912113206) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 66526426882133) (lf 8657969249)) (node (node (lf 3959660571) (lf 16913309820) (lf 3959660571) (lf 3959660571)) (lf 12685107373) (lf 123709890863261) (lf 3473723)) (node (lf 1335331) (lf 14027399305) (lf 132506789159081) (lf 3309933))) (node (node (node (lf 15944059559947) (lf 10469810204) (lf 15944059559947) (lf 15944059559947)) (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 68727597867093)) (node (node (lf 86321931657363) (lf 126456320278586) (lf 86321931657363) (lf 86321931657363)) (lf 170427993702438) (lf 123709622509781) (lf 3211529)) (node (lf 51131384569883) (lf 1548449) (lf 123709890961617) (lf 3162443)) (node (lf 1876137) (lf 128656552321162) (lf 62129722712141) (lf 3342709)))) (node (node (node (node (lf 4764803079) (lf 3277185) (lf 4764803079) (lf 4764803079)) (lf 3288670247) (lf 44535523106831) (lf 1974507)) (node (node (lf 81605370723237347941498886) (lf 1876003) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11879702697) (lf 6241820693) (lf 16712114393)) (node (node (lf 118207768879251) (lf 128656685744206) (lf 118207768879251) (lf 118207768879251)) (lf 16711491737) (lf 6241804363) (lf 3227941)) (node (lf 1288047087359016974) (lf 47834057990151) (lf 1941733) (lf 3440987))) (node (node (node (lf 13745036271623) (lf 136349106503696) (lf 13745036271623) (lf 13745036271623)) (lf 58827831861259) (lf 53331750412305) (lf 70926084186161)) (node (node (lf 6493974569610265067656) (lf 113261375242286) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959873587) (lf 1540278906820018198) (lf 139104127525053)) (node (node (lf 10268893333) (lf 131956428636256) (lf 10268893333) (lf 10268893333)) (lf 846779546229620890) (lf 6241755165) (lf 3522863)) (node (lf 53328528744465) (lf 7047028807) (lf 66527500755017) (lf 3506535))) (node (node (node (lf 5033385995) (lf 131951596797976) (lf 5033385995) (lf 5033385995)) (lf 7315234859) (lf 132506252353741) (lf 7852417075)) (node (node (lf 12013707411) (lf 15369420854) (lf 12013707411) (lf 12013707411)) (lf 7852236853) (lf 53332287348761) (lf 3195139)) (node (node (lf 221195) (lf 138553901154406) (lf 221195) (lf 221195)) (lf 139100906021045) (lf 1135030266232471756) (lf 3309885)) (node (lf 811043) (lf 8560262142083443769480) (lf 9150666052578913616040) (lf 3408241))) (node (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 26941189316623) (lf 696403) (lf 139104933028021)) (node (node (lf 954862087250813074) (lf 138550948364346) (lf 954862087250813074) (lf 954862087250813074)) (lf 12282388647) (lf 136904298930391) (lf 3522833)) (node (lf 85837127663781805736280076) (lf 614467) (lf 123709823844560) (lf 3457359)) (node (lf 1026919682631073954) (lf 7315497035) (lf 68727060930637) (lf 3449251)))) (node (node (node (node (lf 2617434119) (lf 9663963152) (lf 2617434119) (lf 2617434119)) (lf 1384615) (lf 1504246261309030414) (lf 1925351)) (node (node (lf 113809185431687) (lf 15436374118) (lf 113809185431687) (lf 113809185431687)) (lf 16174686381) (lf 14295916693) (lf 70926889558125)) (node (node (lf 118209782145159) (lf 123159664394326) (lf 118209782145159) (lf 118209782145159)) (lf 33539064422427) (lf 190221686292554) (lf 3211559)) (node (lf 157232310435854) (lf 98531217785703672605851654) (lf 57731273482279) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 10939990040) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 62127843418129) (lf 13577380161132188991536)) (node (node (lf 7674638256168252850312) (lf 15369355310) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 102816619602099) (lf 118761685926086) (lf 139104060407996)) (node (node (lf 119307280490633) (lf 15436914790) (lf 119307280490633) (lf 119307280490633)) (lf 68723570860085) (lf 68725987057741) (lf 3408183)) (node (lf 10805813393) (lf 5436416009) (lf 108807456308923179341512744) (lf 3309929))) (node (node (node (lf 10403029131) (lf 10940022812) (lf 10403029131) (lf 10403029131)) (lf 12684992683) (lf 123709085524113) (lf 203417436438578)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 16443154611) (lf 53332287332377) (lf 3326211)) (node (node (lf 102814874558611) (lf 136355548954736) (lf 102814874558611) (lf 102814874558611)) (lf 16980091061) (lf 53332555800657) (lf 3195205)) (node (lf 1859747) (lf 7181279307) (lf 1630362445917470794) (lf 3506545))) (node (node (node (lf 918828892453707914) (lf 11678277678) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899384334) (lf 679955) (lf 9298276040562678857908)) (node (node (lf 47830433718291) (lf 827459) (lf 47830433718291) (lf 47830433718291)) (lf 1499317) (lf 136903762043033) (lf 3227925)) (node (lf 121506572230805) (lf 1679561) (lf 1013430876934635680) (lf 3211601)) (node (lf 56628540153895) (lf 14027432139) (lf 110016824881924623227781164) (lf 3375485))))) (node (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 15906611405) (lf 139104396091565)) (node (node (lf 5301739535) (lf 1335363) (lf 5301739535) (lf 5301739535)) (lf 26941189365777) (lf 1744981) (lf 13872528070710125199448)) (node (node (lf 47830433718279) (lf 16643981379) (lf 47830433718279) (lf 47830433718279)) (lf 16711606441) (lf 123709622395033) (lf 3359007)) (node (lf 8117414157133615939732) (lf 1876181) (lf 1876069) (lf 3473751))) (node (node (node (lf 13355786375) (lf 113259361976336) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 53331750412365) (lf 1695919)) (node (node (lf 1187857) (lf 16643981347) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 14832803989) (lf 14020102025498824900700)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 1414162721943142426) (lf 6510321749) (lf 3309867)) (node (lf 6509830173) (lf 118211393151111) (lf 15638257863) (lf 3539297))) (node (node (node (lf 900812294115631238) (lf 113259898847256) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167022219) (lf 101553901283135817486237712) (lf 16175177937)) (node (node (lf 3422740499) (lf 138550143057966) (lf 3422740499) (lf 3422740499)) (lf 819754100241744018) (lf 118211594469526) (lf 8658067553)) (node (node (lf 1946378251) (lf 16643981413) (lf 1946378251) (lf 1946378251)) (lf 68723570745373) (lf 139103322218709) (lf 3359035)) (node (lf 15100813465) (lf 13490512009) (lf 136904835915945) (lf 3539307))) (node (node (node (lf 11476885643) (lf 113260167282716) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 8855378520966094717072) (lf 8121131061)) (node (node (lf 29139004497941) (lf 123157785346106) (lf 29139004497941) (lf 29139004497941)) (lf 16443154581) (lf 66526426767385) (lf 3514795)) (node (lf 51129237069845) (lf 139100905906333) (lf 12987084341976316444704) (lf 3162439)) (node (lf 1482915) (lf 99740291179273090748661770) (lf 1062978719843958954) (lf 3178869)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1695823) (lf 8855504637150434525356)) (node (node (lf 3154239495) (lf 14362632278) (lf 3154239495) (lf 3154239495)) (lf 62125695688721) (lf 5704933397) (lf 1693423836756508760)) (node (node (lf 3691175943) (lf 13825253454) (lf 3691175943) (lf 3691175943)) (lf 1384601) (lf 9150562459341049888920) (lf 3490079)) (node (lf 2214813711) (lf 56630151028807) (lf 958565) (lf 3277145))) (node (node (node (lf 11208417415) (lf 126453501706256) (lf 11208417415) (lf 11208417415)) (lf 32438747488267) (lf 62127843434569) (lf 62129722695761)) (node (node (lf 82209907429036952849072136) (lf 100067235512366) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3959857203) (lf 1540279456911474758) (lf 139104664527069)) (node (node (lf 10330573015638421454868) (lf 15369764960) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103366643826858) (lf 8389369941) (lf 3440943)) (node (lf 18143888220177) (lf 1646665) (lf 66528037642343) (lf 3408231))) (node (node (node (lf 2885804043) (lf 15369175064) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 114912858284177) (lf 132507057660081)) (node (node (lf 5570453523) (lf 117659958689846) (lf 5570453523) (lf 5570453523)) (lf 4094074931) (lf 48934106603545) (lf 14167680481138641338464)) (node (node (lf 3959644179) (lf 128658296356966) (lf 3959644179) (lf 3959644179)) (lf 12685107357) (lf 139103322218653) (lf 3506491)) (node (lf 319523) (lf 15638143177) (lf 136904835670185) (lf 3342701))) (node (node (node (lf 24740957921293) (lf 15369207836) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 1728595) (lf 68727597867061)) (node (node (lf 99516339626131) (lf 128655343566906) (lf 99516339626131) (lf 99516339626131)) (lf 170427993702422) (lf 136903762043093) (lf 3227913)) (node (lf 85835946946058649289785356) (lf 1450145) (lf 123709890961569) (lf 3359055)) (node (lf 1482925) (lf 1679437) (lf 62129722712109) (lf 3252619)))) (node (node (node (node (lf 1543626759) (lf 3309953) (lf 1543626759) (lf 1543626759)) (lf 7046766631) (lf 43435743043599) (lf 1974503)) (node (node (lf 96216999387275) (lf 1335397) (lf 96216999387275) (lf 96216999387275)) (lf 11879702673) (lf 14564368595) (lf 16712016089)) (node (node (lf 118207768879239) (lf 131955220676686) (lf 118207768879239) (lf 118207768879239)) (lf 1116992775226982552) (lf 6241804315) (lf 3309861)) (node (lf 1288047087359016974) (lf 56630151012359) (lf 2007269) (lf 3473755))) (node (node (node (lf 22541666230281) (lf 138548129792016) (lf 22541666230281) (lf 22541666230281)) (lf 90067113590792198824411146) (lf 62127843434513) (lf 62129454063665)) (node (node (lf 7674566190327676371080) (lf 117659421818926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405331) (lf 119311441748119) (lf 139104597410012)) (node (node (lf 10805780631) (lf 136354475212896) (lf 10805780631) (lf 10805780631)) (lf 102816283967642) (lf 8389369885) (lf 3244337)) (node (lf 88521223381137) (lf 4899528713) (lf 66527500754985) (lf 3178857))) (node (node (node (lf 5033517067) (lf 136349643374616) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 123709085556881) (lf 6644457523)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 1482931) (lf 66526426882121) (lf 3227907)) (node (node (lf 483355) (lf 131957099724906) (lf 483355) (lf 483355)) (lf 139100906021037) (lf 1008927826794610844) (lf 3350935)) (node (lf 1368227) (lf 1663051) (lf 1925227) (lf 3441009))) (node (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (lf 25841409253391) (lf 5704933395) (lf 1135043461982748852)) (node (node (lf 954862087519248530) (lf 13825065027) (lf 954862087519248530) (lf 954862087519248530)) (lf 12282388631) (lf 123709622509721) (lf 3391763)) (node (lf 88521223397517) (lf 680003) (lf 123709823844512) (lf 3490127)) (node (lf 1368103) (lf 6241787981) (lf 68727060930605) (lf 3539321)))) (node (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 1450153) (lf 1504245711217672206) (lf 1925327)) (node (node (lf 113811198713999) (lf 15704342563) (lf 113811198713999) (lf 113811198713999)) (lf 11879653521) (lf 14832836821) (lf 70926889492573)) (node (node (lf 819738705199775878) (lf 14362124374) (lf 819738705199775878) (lf 819738705199775878)) (lf 32439015923739) (lf 190221686292506) (lf 3309863)) (node (lf 157231907782670) (lf 98531217821732469624815622) (lf 1612345848116297798) (lf 3375457))) (node (node (node (lf 92918464454791) (lf 95667712540696) (lf 92918464454791) (lf 92918464454791)) (lf 102815948431499) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 7674638256168252833928) (lf 126455514972206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 100617462112403) (lf 972895731106496662) (lf 1139544861982818492)) (node (node (lf 14563877013) (lf 15704342629) (lf 14563877013) (lf 14563877013)) (lf 33539064438813) (lf 53332555702301) (lf 3424567)) (node (lf 123705863938193) (lf 7047159881) (lf 108807751456828358694338600) (lf 3342697))) (node (node (node (lf 11476770955) (lf 95667980976156) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 132505178546321) (lf 203416228479026)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 1548469) (lf 66526426865689) (lf 3350935)) (node (node (lf 102814874558603) (lf 138554572243056) (lf 102814874558603) (lf 102814874558603)) (lf 12684992669) (lf 53332555800609) (lf 3227973)) (node (lf 434217) (lf 7181295691) (lf 1630362445917470762) (lf 3539313))) (node (node (node (lf 1171471) (lf 12214255651) (lf 1171471) (lf 1171471)) (lf 1360112928808026126) (lf 14363033811) (lf 2039929)) (node (node (lf 1677910023) (lf 1876035) (lf 1677910023) (lf 1677910023)) (lf 16711606453) (lf 136904298930389) (lf 3375385)) (node (lf 121506572230797) (lf 1745097) (lf 7181492323) (lf 3244369)) (node (lf 30239724199943) (lf 14832738507) (lf 139104396091627) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258e415828f1171 0x167a4b2c4330831 0x16824b3c37306f2 0xe224b4c1cf03aa) (w 0x21413d496b8792 0x1c1e404870692db 0x24da4b7c7f50e5d 0x21424b8c9310b5e)) (q (w 0x25d62d7897389ca 0x257449a84e510a9 0x25e60ab819892ef 0x25ce4a989731261) (w 0x1fca4bdc1430661 0x1fd43eb497d8fea 0x1ba43fb47d78fe6 0xe223fbc7110d16))) (q (q (w 0x2024395497f89f6 0x1e863fa87a08e57 0x1a2c4c0c56b0fe6 0x26162d786869307) (w 0x1e7a4c3c15711d9 0x262e0ce89898e0e 0x263637588070d81 0x1e7a4c7c8090fe1)) (q (w 0x202440349919012 0x1b044cac79f1327 0x1d1a4ccc56b132f 0x110c41747479012) (w 0x1b943d9499b92a2 0x1fc24cfc5a5133b 0x268636089939326 0x1f4a4c7c98f0e75)))) (q (q (q (w 0x269640389a39012 0xe224d3c6c10c86 0x1c42225c44b089e 0x1fbc3e5444f8dd2) (w 0x17ee1bd85fb0ebe 0x1f4a4d4c20104f1 0x14b443a472b8e56 0x26b640886c09357)) (q (w 0x26be36086e91025 0x1f6c38647118e22 0x7dc17d49b18e62 0x26d60ab819a9367) (w 0x18f24dbc23104f5 0x13124dcc28d0b76 0x18f24ddc3c10792 0x17ac2d7868f0fae))) (q (q (w 0x16a426247d78d86 0x26f64d8819a8b53 0x1ae24bdc33912f5 0x1bf24dfc25d04c2) (w 0xc240fa46fd8fde 0x270e228857a9383 0xcc24e2c4790969 0x223c00849c786b2)) (q (w 0x1bae37587fc9393 0x1dd24e5c7a50f45 0x273e40789cd8fb6 0x15ea4e8c3131291) (w 0x1e943bb49d388b6 0x1cfa4eac7330eef 0x26242b446e38dc6 0x1e46404879093af))))) (q (q (q (q (w 0x1d224ecc6e70e9d 0x277638489db9002 0x1ff24ecc9d90f31 0x22b400847918f22) (w 0x2786449801093bf 0x1d92442c8850021 0x278e38c837b0dbe 0x152c2a3844d0711)) (q (w 0x1b024f2c5770af6 0x11242bc480d901a 0x141c28083890a96 0x26bc3a249e793ca) (w 0x152c2a38388935f 0x1af4133837093d3 0xc3c4e049eb86c2 0x13c6278897e9383))) (q (q (w 0xe224bfc6e50e61 0x226400849ed8892 0x1b9c3a148998712 0x27c638782f113df) (w 0x27ce2ca85970d6d 0x1c2c4fac7f50f09 0x1c2a4fcc4b313ef 0x1ba43ef49fb8dc6)) (q (w 0x220400849fd8c86 0x27fe3ed880e9103 0x9f4500c6c10e62 0x281637487349407) (w 0xdc2503c9f50ee5 0x282e1b08a098526 0x2372506c2b505e5 0x283e46888cf09a6)))) (q (q (q (w 0x1c3a508c8010ffd 0x279c46f46e78dce 0x2702509c8d5119a 0xd341a8894d115a) (w 0x285e14981f4942b 0x28664a688ad118e 0x286650c8295118d 0x223e490888f03e9)) (q (w 0xcba50dc75b06f5 0x1ae250ec1d903b6 0x270450fc5950b2e 0x22b40fa49c1943a) (w 0xc3c4e088ad929a 0xd841b84a1d8612 0x78436f87189443 0x1b843f0865c8dbf))) (q (q (w 0x1c6614a8a168dc3 0xcca50bc3510661 0x276c39e4a2386a2 0x289e1798323144b) (w 0x1dba514c2b50645 0x20243b746eb8dd6 0x1e4a516c79f1457 0x1e0e3c18a2f9002)) (q (w 0x27ec0ca4a318a3e 0x28ce23c851e832b 0x28d648d845112bd 0x114422d891113d1) (w 0x28e64e6870c946f 0x1b0c49b4a3b883a 0x1b3449b4a3d8d8e 0x1b2c46e4a3f8d92)))))) (q (q (q (q (q (w 0x1c645104a4191a2 0x24bc49c88b903ea 0x25bc39f47199126 0x224e14e83708e7f) (w 0x1b1442a496f86c2 0x1c340ce4a2190b2 0x672398c7310dca 0x16bc2d14a4393f2)) (q (w 0x291e43e8010948b 0x34c253817d01ed 0x222e445801082fb 0x21aa524c57f1265) (w 0x1b2c4a94a4b8296 0x1cc413e4a4d9262 0x83e0eb820e949f 0x2946476814910e1))) (q (q (w 0x1c3c408c7a51021 0x294e388819c8e1f 0x28fc49a86cb12b9 0xd2c15e832e947f) (w 0x1f6637287d894ab 0x295e45b84d31189 0x296643585371271 0x296e1bf838308d9)) (q (w 0x29761a182310649 0x297e0f481ef062d 0x1f8a530c33111cd 0x19405a47e38fea) (w 0x198c355405f80be 0x298e400873c80cb 0xaa41974a658fc2 0xda2534c22914cf)))) (q (q (q (w 0x1fc4347436985be 0xb5c16f833094d7 0x29be10f888e94db 0x9fa538c73f05d9) (w 0x1fe4368473f8e7e 0x784001871314e7 0x29de116823314eb 0x1f8253cc6650d15)) (q (w 0x299417747e19002 0x29f6118827e94f7 0x1b4636986d10005 0x1972369ca110fa9) (w 0xad419047d58cc6 0xbc44c7868e94ff 0x2a06400872c931f 0xad417747498e92))) (q (q (w 0x23cc11888c49507 0x2a1e1c584be950b 0x1692374c6e90ea1 0x16442c147518402) (w 0x1d1c3fe458383ba 0x2a2e2a086a69513 0x1dba372c6e50e81 0xad4473476f9346)) (q (w 0x2a3622186429347 0x197a547ca2505d9 0x128433c4a91856a 0x4040ca82ee9527) (w 0x13c408a84be832b 0x2a5e042882a952b 0x1f0a54cca250641 0xb7433c4a9b8fb6))))) (q (q (q (q (w 0x1b9637287b2953b 0x1af435b82e50cf1 0x2a8611885e0953f 0x1cf4551c8010f81) (w 0x17a433086b8954b 0x193e327860e954f 0x9ea554c6e90641 0x2a043e0472b8e56)) (q (w 0x2a0625286bc8f83 0x1db2538c20114e1 0x198c48d476d8ff2 0x2ab622885749557) (w 0x1aea557c3d1017d 0x17ac3564ab186a2 0xe8427683889567 0xeb255ac4c70982))) (q (q (w 0x131c2608ab78786 0x13cc1d084c49573 0x2af600384829577 0xcc26284c7092e) (w 0x2b062f58640957f 0x131a3d8c7f50f61 0xe22561c02f0066 0x35c2604ac5893e)) (q (w 0x2b262508388958f 0xe22565c06907d9 0xe22566c4ed09e6 0x298c3c94acf8a0a) (w 0x2b4615482fa94c7 0x2b4e2f3861d0b05 0x19ea56ac4990711 0x1a2a56bc69905c6)))) (q (q (q (w 0x2b6e3318ad989b2 0x120a372c6e505e1 0x8942e84add8932 0x11344f64adf8d32) (w 0x1cd64fe873493db 0xbec4fec21d041d 0x20f641e801095c3 0xa9c571c2df06e1)) (q (w 0x1d6a572c1eb03de 0x1d6e1bd800314e6 0x3a40728039006a 0x29ce0d7812f0262) (w 0x2b9e15582b314e9 0x19f635982e50cf9 0x1ce039835f0305 0x2ba626084990aed))) (q (q (w 0x120a0f1c1e30021 0x87c18b4aeb81be 0x116c1c44aed86e2 0x1a642cb8ad695df) (w 0x2bce24b848295e3 0xb42638af5898a 0x15ec200857695ef 0xdf41c1850f15f3)) (q (w 0x128430786b695f7 0xd341994afd8712 0x278e4f181e095ff 0x2c062bc83c90aed) (w 0xe24581c4a10d6d 0x21a2582c4550c8e 0x110c2b54b07829a 0x2c2e3d287dc9613))))))) (q (q (q (q (q (q (w 0x208a586c2250d31 0x231a587c8af010a 0x26242b34b118d76 0x40c0cc49898332) (w 0x2c5640087089627 0x15e258bc9dd0335 0x1a2a58cc1c908ae 0x198c4c9c6c11326)) (q (w 0x2c764cb85669637 0x147458fca2f1015 0x1b1c2958b218d82 0x147c53182ee9647) (w 0x1d6a531c479056a 0xc92592c3d907c2 0x13d42604b2793ba 0x2cae4fd819c9653))) (q (q (w 0x6fc2334b2d85de 0xe0c1bf85750aee 0x18462038610965f 0x2cc62f1831f0cbd) (w 0x122599c5eb0bb9 0x88c59ac027078e 0x2c5658a8792966f 0x11c623d84710eb5)) (q (w 0x2ce628385010711 0x2bba567c4ff159d 0x52c290445588aa 0x1f6c3cb4aef87be) (w 0xf7c2f1851d0f86 0xb74172832e8f87 0x2cf60a481989677 0x16bc27289810d1d)))) (q (q (q (w 0x20640d288389303 0x2ec0118048967f 0xe942634023817e 0x2d0e29585209683) (w 0x1c3e360870f0335 0x1e943f24b458126 0x11a5a3c7990cb2 0x2c2c3d14b498446)) (q (w 0x16c421f863a8f47 0x15ac51684189617 0xbbc4f787889697 0x2d3619888b093df) (w 0x6644fdc9fb05dd 0x1e143d08566969f 0x12c44fb819c8f0b 0x2d46219863a8f43))) (q (q (w 0x44c4fcc9f90331 0x2d56216856a96a7 0x1e225abc1ab107d 0x12cc408c6c11022) (w 0x2d6e40586c096b3 0x217a5aec5411639 0x14b44638b5f86b2 0x14ac5888b618a56)) (q (w 0x2d8e2958b1c9623 0x202a588c5251621 0x1b043ffc7ff1002 0xdea5b2c6a71017) (w 0x27fc3d947658eca 0x16bc2cf87b38d82 0x264439d49ff9186 0x2d9e0e389e68e77))))) (q (q (q (q (w 0x2b7a5b4c64d0d31 0x15925b5c4ff0c32 0x1e224c8c8071322 0x1ffc35647898f4a) (w 0x44c5ac4b6d8d82 0x2dc6212841896df 0xc9c5b9c6e91025 0x1d643a24b758d82)) (q (w 0x1b0417788130e8b 0x12f401884c096ef 0x1b043ff86a88063 0x2de61a183228fff) (w 0x1fce3f987f50f29 0x12f25bdc74505e5 0x2b7a5bec031075a 0x13d42ba4b7f89ea))) (q (q (w 0x2e0e4d089849703 0x6625c2c15716e9 0x100c2ba4b878226 0x126c56f4b89880e) (w 0x1b025c5c389159e 0x6841b849a5934a 0x2e3e2d7859e971b 0xdea5c8c9f50961)) (q (w 0x1b4c353475f8ebe 0x170c34c4b938c76 0x2e5e24d8698972b 0x21f4008811516ad) (w 0x2e660ab832690fb 0x6ac5cdc313107d 0x20243cf8569173b 0x201e29586c1100e)))) (q (q (q (w 0x1482404c1bf1041 0x20242be4b9f82ae 0xdea404c425086e 0x95c2fd47638ec6) (w 0x169410b85c08bf7 0x13d45be42178b3e 0x26464c886c09743 0x55c0a58b5f1161)) (q (w 0x1e663d2879896bf 0xbba5b9cb730d81 0x2e0c4614ba38226 0x27fe4ff88be974b) (w 0xc8a5d2cba5117d 0x2e3c4614b7396e6 0x1adc4634ba7917e 0x2eae292852b1753))) (q (q (w 0x265636089950ad1 0x10943214bad8a56 0x2c7c28f4baf850a 0x127c2bd4b1f8d82) (w 0xd3c1984bb18af2 0x2ed61c984189767 0x1b025dbc3a50979 0x72441049cf939e)) (q (w 0x2004384819b010e 0x217c0a5851f0f26 0x21c0cd47938342 0x10725ddc14b1773) (w 0x13143ba8bbd8716 0x294c40780f90fb6 0x66a3bac0870d82 0xb223edc0871476)))))) (q (q (q (q (q (w 0x75c10642c983b6 0x19e62cb8678841b 0x161233dc5970cf5 0x76c16341dd83ba) (w 0x92e0ec824a858f 0x842124c1d90491 0x76c165421183ae 0x16162cb86768597)) (q (w 0x932162c1db0589 0x1654307424d83b2 0x17462c985d08c1f 0x184a2eac5930ba9) (w 0x165430646138b2a 0x174e2c985d28c1b 0x2a7233bc5971525 0x129433e4a938b2e))) (q (q (w 0x8e60e882388cfb 0x16f24c2c6c91309 0xdcc1cf45bd8b16 0xf9e1ba83e6873f) (w 0x16fa11dc1d10475 0x162c2e045bf8b16 0x19c62c786708b83 0x81a15dc1d30575)) (q (w 0x16342fe4207839e 0x17e62c685f88bfb 0x82a11bc1d1046d 0x73c104420b839e) (w 0xe761b9839c8413 0x16021cdc3730735 0x1654327458183aa 0x26e636489b88c9f)))) (q (q (q (w 0x2c2250aca151439 0x15245974a1d8d9a 0x29de0e88a76953b 0x2c12584c3751649) (w 0xddc2384b058ada 0x2606365898088e3 0xa592c1a912f1 0x1b7400146db8db6)) (q (w 0x1b5636a80028dbb 0xa36bc6d70005 0x1bc402c40038db2 0x1b6637b80d080b3) (w 0x782068c6f901a1 0x1c540f046f18e26 0x78638b81e08def 0xdea37cc75d06f5))) (q (q (w 0x204c360437b8ec2 0x1b0640786c08e27 0x1b3a38ac8150d9d 0x200438246cf902e) (w 0x16640080588e0b 0x1c0236cc8010db1 0x1fd406847018fea 0x1c0e3d2870281a3)) (q (w 0x1ea237ac7590de9 0x1fe43b347178ff2 0x1c6e3fc871a8eb3 0x1c8a390c7f90e41) (w 0x1fec36a47238ff6 0x1be63fd86f88dab 0x1eea377c7ef0ddd 0x1fbc36b475d8fde))))) (q (q (q (q (w 0x1bde3f786f68daf 0xa3afc7ef0ebd 0x1f441bd40038fa2 0x1d863ce878086f7) (w 0x1d8a36dc79d0db5 0x1d5c39447638f3a 0x1b763ab86dc8e53 0x420ebc1d70021)) (q (w 0x73400841e783ce 0x7660ec8010839b 0x420edc1db0021 0x221c00841e583ca) (w 0x1d9e44b80108eaf 0x423c0c89d0021 0x2174008479d914a 0x1ea645480108f4b))) (q (q (w 0x423ddc8a10021 0x240fa4011903e 0x3600681f48013 0x1602007c00f03e9) (w 0x7720fac58906f2 0x126c54941dd8b22 0x19f62cb867c8b03 0x2702327c4030c9d)) (q (w 0x116c58247d186a2 0x1fd63638b628fdf 0x1d8a3fcc6c71759 0x15d23fdc4d7099a) (w 0x1324347480187fe 0x12d40c9841e901f 0x28bc4fa89cd0a46 0x204e5ad880d0d82)))) (q (q (q (w 0x1dc240ac3df1769 0x205445a4817945e 0x2de240fc42508a2 0x1fc4344485d829a) (w 0x70442f4887931a 0x240ed48978a6e 0x16dc4f1489d801a 0x19c12448a18b6a)) (q (w 0x1c06d8ae0914b 0xcc403381609153 0xcc412e82489383 0x25ec28f4a93866e) (w 0x2694320497b8d56 0x2cbe58a819a960b 0x2e1a5b1ca07083d 0x28e40cd4b798296))) (q (q (w 0x52c5dac41f175b 0x704410885f010e 0x22d25dfc1a10392 0x2a6c3604bc1976e) (w 0x2f0e46088c31666 0x225e3fe88970d4d 0x1aec5e2c26b0c1d 0x44408686dc978f)) (q (w 0x1e442904bc9833a 0xd0c29b814d0d5a 0x2f361af83709797 0x217a5e7c53715dd) (w 0x36c2404bd19012 0x2f4e0df85788903 0xc925eac54d08ae 0x245234b17962e)))))))) (q (q (q (q (q (q (q (w 0x106a523c00d001e 0x2f5e0438bad975a 0x10dc5d64bd996be 0x52c5894bdb810e) (w 0x70441f885f17bb 0x2db25efc1a1038e 0x2db646088c30bd6 0x230a5f0c1a917b5)) (q (w 0x13645c84be38bd6 0xd4435e4b918e16 0x2f9e2f58b0497cb 0x131a5f4c7111625) (w 0x16bc4434beb8752 0x2fb633188bf1186 0x2fbe4d686e70331 0xe242a38bed118d))) (q (q (w 0x202c3554bed917a 0x2fce19c837097e3 0x6943ed4bf5850a 0x19643f1877297ef) (w 0x1854460857f103e 0x22fc5be88b708f2 0xe5c20e477388a2 0x11f458440838106)) (q (w 0x2fee28f852117f3 0x1dca5fec38b0831 0x231c3318499093e 0xe244628bed0a8e) (w 0x207c4604773917a 0x22fc5be88b70c2a 0x1fcc4c2481f88a2 0x1fce23c84d90a3e)))) (q (q (q (w 0x2e9c3538a110f5d 0x187c460857f0bd6 0x22dc5be84bd0716 0x71c41f814b0fe6) (w 0x217c24c849f0a4a 0x151c46386630a92 0x230c45f88bd0712 0x22f41c4849f0af6)) (q (w 0x1fce0808bee8f5f 0x12c25d3c7910a3d 0x1364081851f0f06 0x18645be4bed88f2) (w 0x20fc0a58bed116e 0x217c2bd8499038e 0x23143d785250a92 0x1dcc45e8389093e))) (q (q (w 0x1a9c3c8851c8ee7 0x230445a85eb07be 0x10623d7c61d0c46 0x17ac1ef86a70dd6) (w 0x1bac30e88c08dd7 0x2edc25e88b50716 0x1bae3d78479116e 0x2ffe21288c70a4a)) (q (w 0x230a600c14b163d 0x231c331877317fe 0x127c2a38499118a 0x22da5ffc8bd0712) (w 0x208423c84371782 0x15ec0e487af0dd6 0x231429288c70cc6 0x126424f8bff1186))))) (q (q (q (q (w 0x1dcc45e83890a8e 0x1ebe23c8c008dd7 0x185c3754bc1916e 0x127c56f46eb8ee6) (w 0x1bac45e8389094a 0x14743cc87dc8ee7 0x22d42f583df0c76 0x149430e86231182)) (q (w 0x2ffe4638479084a 0x169e45b85a70979 0x2fa25ffc5ad17fe 0x71c5f4c83f0296) (w 0x15ec2d3885f0342 0x127c3b9869917fe 0x152425284990a8e 0x230c37588bd0712))) (q (q (w 0x14743cc87b48b4f 0x1dce1ef83930b3e 0x1ebc45b86191741 0x152442f84990a4a) (w 0x129424f85a7172a 0x169e37588bd0712 0x22f41858311148d 0x2c4c58a851e8dd7)) (q (w 0x6840e3883f0296 0x5345d386aa8f6b 0x17ac5b24ba78686 0x2d6c5178bce97ff) (w 0x300e0a68b1e9803 0x1aac42e86550a3d 0x119c0e28be8980b 0x11e458f4be98342)))) (q (q (q (w 0x65e4fb8196980f 0x15dc2ba81c908cd 0xad45a74c098b4e 0x303607c8bee9817) (w 0x15da607c3590d75 0x1b9c5ef4c118b4e 0x3e42624c13935a 0x52c0cc8421182b)) (q (w 0x15d40d081c110be 0x169c60988b71812 0x302660889ad0dce 0x11e45ef81031721) (w 0x148a5c8c1c7107e 0x12c2609c41b009a 0x40c4d68c178f12 0x306e41f84c91833))) (q (q (w 0x13b445b84790a02 0x302445e8389183b 0x307e08184b09813 0x30861ca838d1611) (w 0x1e82611c7630f79 0x309626c81030352 0x3042613c7e10cb1 0x304645e8389183a)) (q (w 0x21c60ec14b0e1d 0x1d8c3e64c2990be 0x30ae12c85f98bf2 0x30a2616c61716f9) (w 0x22fa614c1a10382 0x30a44104c2f8c2e 0x2ab445a857508c2 0x2a6c3c34c318b4e)))))) (q (q (q (q (q (w 0xe4c2bf84af0bba 0x22da3c3c47907be 0x304461884ed1722 0x231445e83891812) (w 0x30262f587fe9723 0x2ee2618c0871849 0x6a45894c338e22 0x30de0a48bb8986b)) (q (w 0x278a5d3c537174d 0xdc261cc5f70bea 0x18ea61dc29d069a 0x17ac31d4c3d934a) (w 0x15d430a8466987f 0x1dc423c8c269883 0x126c5d0881f116e 0x22fc34c857f0cc2))) (q (q (w 0x15d423386170c92 0x207e45e838909fe 0x22da5cbc649172d 0x2e2c42f8ba117d2) (w 0x310430a861d037e 0x13fc2d385751822 0x2e2e5c888bd0712 0x1aec30182df148d)) (q (w 0x22f43398b0d0d6e 0x309e0818a5297d3 0x6fc3cc8bcf10bd 0x2e442d3881f135a) (w 0x2f1240fc8b51822 0x19cc35b86bb16d2 0x169c2ba881f118e 0x22f41c48b9109fe)))) (q (q (q (w 0xe7240fcb8b1182 0x225a5b4c6dd0ed6 0x188c5b58661131a 0x304430f88c10bd6) (w 0x169c40f8aad1186 0x22f41c48b9109fe 0x2dae5e386b6912f 0x225c4638b8b8ce6)) (q (w 0x169c40f8aad0c3e 0x22f41c48b9109fe 0x207e23784c08b4f 0x225e29b814d1809) (w 0x147a5c8c2b516ed 0x2ea25e2c14b0a6e 0x169a5d4c6610cc6 0x3844544bc795f2))) (q (q (w 0x2082602c4831153 0x7242278bbb9776 0x304642f81a10e26 0x310645a85a70a9a) (w 0x20fa608c1c11821 0x6fc0dd88211862 0x217c29b87929863 0xb9617286788f27)) (q (w 0x2f1e5e38c111169 0x1e52608c2a90661 0x2d1c28e4c438fc6 0x31161428370968f) (w 0x62c0c480d301e9 0x23142648b1a988f 0x2c861ef8b209893 0xb9635b82e50d79))))) (q (q (q (q (w 0x169c2a584030af1 0x152c1c188bd153e 0x2f1c62488c70b4e 0x177412a85fc978f) (w 0x22f45234c498bc6 0x14945b086bc948f 0x2ea65d4899296c3 0x148c02980c50db9)) (q (w 0x1b72625c3df0bc2 0x197c0638b091826 0x2ea42f48c4b03ea 0x149c3b187650f56) (w 0xe341ca85250a52 0x12bc25885650726 0x28bc55187771396 0x2d6c4d689f50fc6))) (q (q (w 0x22ec4618433101a 0x11e445a887b1166 0x1d92626c8b71827 0xe341ca85291896) (w 0x2a8c25784b10a3a 0x20345ad89f5145e 0xe24460848707be 0x22f42f486050bfe)) (q (w 0x312e43d88b31176 0x11e462585251751 0x312e45c88b5118a 0x12bc28e84110ac9) (w 0x26b44fa8a2f1396 0x312c627c80d16b6 0x22e445b8479189a 0xe7a625c8c5116a)))) (q (q (q (w 0x106c4b28c4d8036 0x9441924c518866 0x1aec0f088b10672 0x22ec33086671622) (w 0x1962588c52510f6 0x7d45888c538a2a 0x1eac62883df0a32 0x16e437c87630ed2)) (q (w 0x18ec32085af0b76 0x149c29488b31176 0x1f8c38986e90866 0x1f4c4d68777101a) (w 0x17a45d44b11931a 0x149425488c51622 0x17742bf8c2e98ab 0x231262bc3df0bd2))) (q (q (w 0x23025d4c5251752 0x2ea462cc5ff18ae 0x31544618b5b1546 0x2ea662588b51172) (w 0x264a625c4331321 0x1d7c3e58c490ca6 0x2a8c1ef8b2108ea 0x18544604c4996b6)) (q (w 0x159421684271892 0x22cc45d89ad1396 0x231462588c318ab 0x231c45a88b91752) (w 0xf7c2bf85dc9753 0x316e2f485ff1182 0x1af2627c479189d 0x217c2928c5d86c6))))))) (q (q (q (q (q (q (w 0x3132630c52d18bf 0x177420d84190afe 0x230c2ff88c107be 0x1ddc63085e91622) (w 0x23145ad89ad1546 0x14a42ae86f90ed2 0x134c27088b31176 0x1daa631c8c509b6)) (q (w 0x319e00d8c658dba 0x106c628847d00a6 0x2c842f0852112ca 0x2d6c5518a2f07be) (w 0x31a621989ad0eee 0x314423e804d18cd 0x147429089650836 0x7c0cf4c518866))) (q (q (w 0x146c5848091083a 0x1eac0fa865908fa 0x31a462883d90ec6 0x22ec31d86830b5e) (w 0x134c270887b1166 0x1f8c389844f09b6 0x1ddc5ad8a2f101a 0x10cc4c687d3135a)) (q (w 0x15442a9838898cf 0x217c1b186bd0aa3 0x319c2f488bd034e 0x26b44e584330ad2) (w 0x23042378b2098d3 0x230c30b861516fa 0x22d463188b518d2 0x15a2631c8c514ae)))) (q (q (q (w 0x272c290841b031e 0x2d6c4d68a2f0eee 0x318c5d44c6987be 0x1f3a5d4c8c71172) (w 0x13244c847cf8dbe 0x264645c88c30866 0x22e42648c131621 0x2c4645a88c3118a)) (q (w 0x17a45d584a105c9 0x264429288b91622 0x315a4c8c8c7116a 0x17fc4608b5b1546) (w 0x304e3158c549623 0x2d32581c49f1605 0x22e25a6c143029a 0x22d426488c51826))) (q (q (w 0xb92609cba91322 0x14945888c559606 0x22d45d489911826 0x2cc42914991918e) (w 0x2cc61ef8b9e9623 0x106c20c87691899 0x2ea6270855d0df2 0x159421684271891)) (q (w 0x31263318b649827 0x7d2626c5bb0d11 0xb3c32d86890b5e 0x1d8c3d58c4d03c2) (w 0x1a9c35585f70bea 0x25f450884e109b6 0x20345ad8c4b0fc6 0x17ac3534c578cc6))))) (q (q (q (q (w 0x14ac3318c5718c7 0x264262bcb5b1422 0x231462b855b081e 0x264645d88b310f6) (w 0x139442f81b9107d 0x6842b4856b0a5a 0x31b623784bc98d7 0xc2433c4c6f8716)) (q (w 0xb942ab83630d72 0xdfc1be88c70ab6 0x17a446284e5107e 0x22ec459887b18ae) (w 0x23146258c671322 0xa141b1837098cf 0x1f6417285e90c82 0x31ac4c8837f0d82))) (q (q (w 0x149421989ad1396 0x231c633852d10be 0x22cc43d88c518ae 0x36c24149919176) (w 0x230a62bc4c5097a 0x31ae4608c678c2a 0x55420f80910db9 0x21ec45984bd0716)) (q (w 0x1e641ef85210eee 0x2c8423e846f135a 0x31ac63484270eca 0x132452b84e109b6) (w 0x23144c888b31176 0x230458d8c1298d3 0x26b44e58c690c2a 0x230c46288b31176)))) (q (q (q (w 0xa941b84c139322 0x217c635c36318d3 0x6840da81b11042 0x23041ef8ba898e3) (w 0x22cc45d85ff18b6 0x14ac46385270a52 0x31844634ba989a6 0x1ddc5518ba90a56)) (q (w 0x304c46289ad16b6 0x231a5d4c9911186 0x126c5be4c5998b2 0x2a7c35b837f1606) (w 0x103c45e8c590c2e 0xe4c6174c59918e 0x316445b8479095e 0x26b45ad87891546))) (q (q (w 0x230c609852b0a4a 0x291a4c8cba91322 0xfcc20c4ba98612 0x5c36e4c1387ee) (w 0x30be20e841900a2 0x7d262cc365148d 0xd6c0064c5b8f56 0x21f408b8b5698c3)) (q (w 0x2d5e08e8bea90fb 0x17ea5f5c0f90331 0x17ee31d864307f6 0x167c639c38b0989) (w 0xfec1f985dc98eb 0x1d763ae87ca87e7 0xb1a63bc66318c5 0xcdc1998c7985b2)))))) (q (q (q (q (q (w 0x91c0af833298f7 0x103c0e08bc698fb 0x15e263fc9911172 0x2c0463f4c8188aa) (w 0x22e445b84791862 0x2e9c42f88c51322 0x22dc23c88c70cc6 0xc6c3554c7f918a)) (q (w 0x28bc508865d0a3e 0x14944068b5b0fc6 0x198c45b847918fe 0x31fe45888c5118e) (w 0x22e44628c310f25 0x1e4e45b84791322 0x2f1a618c393095d 0x264445c840f0f26))) (q (q (w 0x14944bd4c83918e 0x197415487931602 0x264445c8c8308f2 0x20343f18c7f116e) (w 0x198c5ad8a11145e 0x22923c9c8c5118e 0xcca4bdc33104b6 0x18ea63fc34d0482)) (q (w 0x15da641c4290bea 0x315a642cc8109da 0x315a643c37f0782 0x15ea1d1c37f0746) (w 0x3e440f4c89990e 0x20846148bc6903f 0x22e42d3840f1632 0x31045e34c299322)))) (q (q (q (w 0x264445c840f1852 0x7245dd885e9853 0x2c040d08bbb8382 0x26b437389911172) (w 0x7046444c419852 0xdfc2798c410ab2 0x22e43c98c2906fa 0x2c045e347939322)) (q (w 0x22dc2798c88978f 0x27a42a7885f0f5e 0x103c45e8bc70a4a 0x1e4e4c888b90f26) (w 0x1ebe406897d101d 0x22e44d686e71775 0x1e4e3c981a11322 0x11d423e80ff1611))) (q (q (w 0x52c28f85210332 0x21ec45d81c5107e 0x28e420d480f8342 0x16fe61185be9323) (w 0x2eee17d82d70591 0x272c2b481b11735 0x2f1e2198793135a 0x30a627c84ef0711)) (q (w 0x140e28585030711 0x25aa285c4a515ad 0x2b5a4b5c49f0802 0x291a620c37f0b92) (w 0x16b434c8675062a 0x1354268883f0bf6 0x22ec2b4856b0922 0x6722fdc69b1166))))) (q (q (q (q (w 0x16fa644c0af0256 0x2e743c945bf8436 0x19ac157865a973b 0x22ec39486df046e) (w 0x19a4353472990f6 0x16cc39487650a72 0x177c31d864104a2 0x17ac1f183db1616)) (q (w 0x22ec4618bc30866 0x1ff43e9857f1166 0x2a8c40687e3131a 0x832394c8c116b6) (w 0x16ac017821d05f2 0x2e742b5402f898a 0x1c7a5cec4330992 0x1af2103c2070db6))) (q (q (w 0x1aea645c60306ae 0xb1a646c67506aa 0x323e197833301ba 0x2b5a648c5e50d62) (w 0x8da649c37f0796 0x1962390c6f10e42 0x201a64ac80d0fc6 0x231c30a88c30866)) (q (w 0x2592403c7931172 0x11bc28d84bd0716 0x32660a18bee992f 0x326e30183670d79) (w 0x316635d8b0d18b1 0x316433a8311148d 0x1494296885f1936 0x316640387931172)))) (q (q (q (w 0x30bc64ec43318cd 0x132c06283d90eca 0x147c28e84b509a2 0x22ec23c8393189e) (w 0x1e243bb887b1166 0x1baa627c9ad0f32 0x1bac3c94c9f8c06 0x328e1e28c569943)) (q (w 0x96c2f34ca58ba2 0xe2c4b2837107ae 0x2f1c42f836718ae 0x26b43bb86731942) (w 0x1e7c2b48c9f0342 0x160c30a88c30866 0x263462c8c4f116e 0x22e4403861d117e))) (q (q (w 0xdfc65248078f26 0x201c34c8b0d15be 0x316462788b70c2a 0x22f445c861d117e) (w 0xe0c2d348078f26 0x31c6174bc786fe 0x1eb43b1838d096a 0xf841034c2f8f56)) (q (w 0x31c10a801d05d6 0xe4c25a85a30832 0x196432e8c2f03ea 0x2024321863b0d4a) (w 0x1494297853710be 0x11e443d88b31176 0x2f7c2bd42079906 0x64c20e46a5884a))))))))) (q (q (q (q (q (q (q (q (w 0x22fc1c984b50d4a 0x1f8c103851f0c3a 0x1ddc3c487990f62 0x26b440687d30dce) (w 0x2b5c46185ad131a 0x1e4c2eb88bd0c2a 0x11e44638807178e 0x2e8455e83ac840f)) (q (w 0x1a961e28bc70b86 0x17462e881eb0cf5 0xf14352861d16fe 0x81c45b8ad718ae) (w 0x2f1c3c9840f117a 0x4244574207900e 0xc3417f86a5907e 0x169c2e78a4685ff))) (q (q (w 0x179a2e7c6010c06 0x291c28e89bf07ae 0x1a4c35b8b0d0a4a 0x173e23c82ff0b9e) (w 0xc1e18383150d49 0x179c0a683d70a45 0x322c12e885f1162 0xc5630186bd1936)) (q (w 0x1acc28f8b4d10bd 0x291c18a85250a9e 0x198432e82a9060e 0x173c23c82ff0d32) (w 0x1e243cc87e3096a 0x160c1c989ad101a 0x201c23c861d117e 0x1af217fc2070f26)))) (q (q (q (w 0x27a43008af906da 0x1dd2183c8bd0b4e 0x217c4078821086e 0x15ec292854f0342) (w 0xc1c1d78c871702 0x22dc4d686e70f32 0x1854461879305fe 0x2e4a103c807040e)) (q (w 0x2f0c21985eb0ca6 0x14ac59083df1186 0x17c43ad42ff9182 0x17741cb838f00a6) (w 0x22fc2bf859f0bc6 0x2a8c5a182ff0b86 0x11d423e87990f62 0x2c844d6880d16b6))) (q (q (w 0x1e4c43d88b31176 0x16b429588c107be 0x17ac61688c285ff 0x1a641bf86610d4e) (w 0x11e43fe88b715ae 0x22f4590898d08de 0x14ac4608793081e 0x81c45c88c705fe)) (q (w 0xd941b38a46860f 0x1494296885f0d7a 0x11e41d98c50862b 0x17a418a8b211896) (w 0x230c21989650c76 0x22cc2cc85c30b8e 0x22e41ef879310f6 0x26343e985ad060e))))) (q (q (q (q (w 0x23044d687990eee 0x11f436e45a7840e 0x1d944588b11046a 0x22ec294852716c2) (w 0x17a42f1887b1166 0x55c11b45cf8bba 0x11f402986db0e4e 0x9542e78b210a42)) (q (w 0x178c2ee8397071e 0x169c45f857f0b3e 0x1e643d887e31546 0x22cc4d6880d16b6) (w 0x81c46083df10f6 0x169e2d683071172 0x1a962908c970a39 0x190431d83b50b7d))) (q (q (w 0x185c461843312ca 0x19fc45988bb0bd2 0x10945fe45bf8b32 0xc5410e85aa8eeb) (w 0x185c46189650716 0xc5629385290b7e 0x196c15a8305115d 0x2d8445886990cc2)) (q (w 0x22fc2bf85dd0bd2 0x1ddc3f18aa3062a 0x26b44068b5b0fa6 0x23041ef81dd131a) (w 0x1e4c18388b9040e 0x185c46143078b4e 0x1e6423c88b70d4a 0xf7c4d68b210eee)))) (q (q (q (w 0xc1c45c82071182 0xc7c19b88b0862b 0x1a64330865b0552 0x14842f181430452) (w 0x2d6c3cc87e31546 0x22fc2bf89ad101a 0x1e4c2d38307062a 0xc1e10388c107be)) (q (w 0xc56292853717a1 0xc5459086530d4d 0x2f0c3e987fd0c76 0x17ac18383df131a) (w 0x170c10388c11186 0x1e4c45e8ad70b5a 0xc564638307178e 0xe2c1c98c57116d))) (q (q (w 0x167c2d68af08b4f 0x15fc40687b10b4e 0x81c4608315117e 0xc561838bc70f26) (w 0x27a42dfcbdf0aed 0x170e18388bd062a 0x22dc5c0877518ad 0x26b437387770b86)) (q (w 0x81c46083df0f26 0x22f418a89e9178e 0x170e3c985c5060e 0x11e459085250b7d) (w 0x230418389ad0dce 0x2dc45c045bf840e 0xe8c01789e90716 0x26b43bb85bf116e)))))) (q (q (q (q (q (w 0x23041ef81dd117a 0xc1c2e18315040e 0x1d742fe402f8f26 0xfe43178255042e) (w 0x167c2ee85e30776 0x1ddc3d88aa30832 0x169c4d6880d16b6 0x1a6c01788bf0afe)) (q (w 0xf7c1838bc7062a 0x19fc45d82071182 0x11d45fc402f8f26 0x14b464d885e840f) (w 0x2e7446143078a4a 0x26343cf802f0c2e 0x312c63343159172 0x22e401784c90a56))) (q (q (w 0x312c63888c28777 0x20fc5d585bf8ace 0x22f461484fd0c02 0x26343cf88b90992) (w 0xbc1dd88c70d22 0x11e461845c38f26 0xe3c2e785be8b8b 0x15fc463859f072e)) (q (w 0x170c46082ff07be 0x26343cf88b90b5a 0x20343f187b10f32 0x13f441f8b5b1546) (w 0x26b43c485c5116e 0x1e4c2648315117e 0x6c462f42ff805e 0x180464e856b0aca)))) (q (q (q (w 0x1e7c45c83bb118e 0x20fc45e8c29131a 0x1e242e288b709fa 0x132418a88bf135a) (w 0x19421ddc02f0f26 0x6d42128821054a 0x14ac39487f50aca 0x20fc4c6879f1172)) (q (w 0x1e242e288b709fa 0xbc3c984c9135a 0x15fc2ee85e905fe 0xc5445f8b5b1546) (w 0xbfe1dd88c107be 0x26343cf85bf1171 0x171445b84fd107e 0xc5445f89ad0f12))) (q (q (w 0xbfc463802f0992 0xe3c2e745bf8f26 0x170e2bf83df072e 0x169421680190b9d) (w 0x16fc2e18419083e 0xf7c2bf82ff118e 0x1f8c55183bb1182 0x2d6c3bb87990f62)) (q (w 0xc5445f89ad101a 0x142460d42ff9172 0xbfc27a88b708f2 0x1712017c02f0f26) (w 0x11e460c42ff9022 0x13d428488b7107e 0xeee0808198862b 0x1ae22dfc433187d))))) (q (q (q (q (w 0xdbc32845c38c0e 0x1a461a188968ca7 0x1a96258818d0a3d 0x2c72394c7890f32) (w 0x13f441f875d8356 0x2c723bac4c91172 0x1ca623c89ad0e52 0x132445c8775116e)) (q (w 0x1e4e10a89e28eeb 0xfc412986690cd6 0x1a9c31e8b0b0c76 0x17ac5e185a10bbe) (w 0x22fc4618b6d0afe 0x187c31186191182 0x1f4c3fe87b11546 0x22ec4c6880d16b6))) (q (q (w 0xbc45a887b1166 0x55c28f48078b5a 0x1baa407c46f1013 0x201c4634811853a) (w 0x18645f188c0900f 0x26343fe86a70c3e 0x1984463802f116a 0x2b7a403c8070d32)) (q (w 0x2e6a44bc37f0ce6 0x814457475d8eba 0x17741f283050dba 0x13ac0d585690c5e) (w 0x1d9437c878d0eba 0x198432c847508fa 0xe2456f85b107de 0xe2c1d0859f0b4a)))) (q (q (q (w 0x230c2bf889718ae 0x188c30c88c1117e 0x1ec43f18aa30c3e 0x26344068b5b0f3e) (w 0x21ec45988bb117a 0x12a433f802f116a 0x1d7645c8775100e 0xf9e50d876d07cd)) (q (w 0x1b442d683990b3d 0x197c33080cb0d32 0x19c23b6c57f0cb2 0x201e32c865f05a6) (w 0x22fc1ee876d1435 0x15430f86231182 0x1ec43f1851d0a3e 0x203426884cb0f32))) (q (q (w 0x22cc45d8729135a 0x11e401788b510f6 0x259630186b88edb 0x22e43ae876d116d) (w 0x2e2c1c4475d8eea 0x12c15b86dc8edb 0x21f43b5865f115e 0x13141cd846f0232)) (q (w 0xe2c1d98021097a 0x21ec459859f0b42 0x3641984119916e 0x19ac156865a8eeb) (w 0x2af60ab819e90fb 0x1ca645b8a570e51 0x2c46017861f1169 0x2d0e1c4860105c9))))))) (q (q (q (q (q (q (w 0x315a5a6c6630d11 0x22d21d0c37f0742 0xe6a5b0c02f0c46 0x168437c80210ed2) (w 0x16bc21f84390cca 0x22ec46189ff174a 0x1ec445f802f1166 0x22d42b28619101a)) (q (w 0x26343cf857f005e 0x2dc625488c5117e 0x126424d8b5f0d75 0x315c26284bd17d6) (w 0x31dc1c58119118e 0xbc46189ff0b5e 0x1b9c4c687fd0afe 0x20343f187b1135a))) (q (q (w 0x20fc26484a9117e 0x2fac260411989ca 0x2dc430c811896bf 0x466462802f116a) (w 0x230c5b8c5af0d1d 0x2e2e45f898d0fe2 0x46646081190e51 0x462394c6f90ed1)) (q (w 0x1d7445c8b1116c2 0xd841ae8a468233 0x2e4e1bf85568ebb 0x2e6e2db81fd0b41) (w 0x8325cec1130339 0xffc562402b8056 0xdc414d8a14974b 0x1ce415d4bab86a2)))) (q (q (q (w 0xa7c14d8ba88577 0x20840d5883f171a 0xaa432f4739835a 0x2f463b187ea9753) (w 0x1e8e31d87a30ad5 0x22e408c852b118d 0x1684010859e97c7 0x14542ee85cf0c5e)) (q (w 0x1a6c2bf8b8b100e 0x2a8c4d68799117e 0x20343d88b5b0fc2 0x230c21f87630fd6) (w 0x14a429388b31176 0x23022e7c1191172 0x1e7c2b585cf0c3e 0x22d445c8be3131a))) (q (q (w 0x22d45b08619005e 0x145c5af45cf805e 0x1a64330865908de 0x27fc2cf88c50b5a) (w 0x1b9c2bf84c90232 0x1ec45ad87e1135a 0x201a4ffc8bf101a 0x842d085af18da)) (q (w 0x1d8c3ac87eb0736 0x27fc1c583b31436 0x1a6c45988bb1186 0x464293852917c6) (w 0x132401788b71172 0x1ec45ad87e10afe 0x188c30c88bf101a 0x22d42e78b111182))))) (q (q (q (q (w 0x181417249ff805e 0x1f4c2fd4b118706 0x1864461898d0f3e 0xbc45a85d7060e) (w 0xc1e08c88b917c6 0x15fc5ad87e1100d 0x2d8445f83071182 0x295c26887630fd6)) (q (w 0x173c264855d09a6 0x149c4ff84a908f2 0x22e445988bb0a52 0xc1e5f1869b0232) (w 0x1b422e7cbd1100d 0xe0c30745fb8102 0x2d7e23c84b093ff 0x14b442f83630e71))) (q (q (w 0x22e41838be30232 0xc1e23c84ae8233 0x1ce608184790f41 0x14743d0c7830969) (w 0x2e2e4ec832496c3 0xe4433480fd0eb5 0xc1c32c84b1003e 0x142445b883f08f2)) (q (w 0x22cc45d84c909ea 0xec43c9439190f6 0x18f416a82530cd2 0x1a9c31d859f0b42) (w 0x2bc429285ad16da 0xf742ef83910aea 0x2a8c50887d907ca 0x2f0c3c487b10fc6)))) (q (q (q (w 0x26b44068b5b0d82 0x21ec45988bb0afe 0x22f408c8bc713da 0x23042f58623117e) (w 0x22d430c88c30c3e 0x2f0a1c8c8c7005e 0x15fc3318c7718a6 0x20343f186191186)) (q (w 0xe444628b5b1422 0x187c4608623117e 0xe46463802f116a 0xc5626483150231) (w 0x2dc21eec9e91685 0x188c40688bf12fa 0x22d44618315118a 0x22d430c84c9005e))) (q (q (w 0xe845e04315805e 0x153c42f89e90a4a 0x2f1c4f683150aea 0x46401788b5117a) (w 0x181c375402f8722 0xc5634986b88233 0xe462e586450eba 0x191635b896b0d31)) (q (w 0x1e4e36586951189 0xe2423c8c87116d 0x1af42928401168e 0x15fc3c983110eba) (w 0x194432286610ce6 0xf7c1c888110232 0x185c30a88bf1182 0x1b1c46288c3118e)))))) (q (q (q (q (q (w 0x22f445c86cb0d9a 0x11e43da4119916a 0xe3c5178bfa8723 0x2ee43ed8709072e) (w 0x70442f85370296 0x191643d88bb0342 0x217c410814b17c1 0x71c0e081c9107e)) (q (w 0x1e4e28289e88ebb 0x22fa3dac57b0af2 0x21c39c4b438b4e 0x2dc60808b2c96db) (w 0x19cc2a3864d0d6d 0x1f125e0c8bd08aa 0x2f0434c47c58eee 0x2f0645e84550ce6))) (q (q (w 0x15fc34e869f168d 0x13d445b84790f0e 0xf7c36188c50992 0x1e1e5978bce8d3b) (w 0x217c0438bc38296 0x6840e481c11042 0x22fc460869d0af6 0x1b1446186170c2a)) (q (w 0x2db4410469d805e 0x22dc41f81a10392 0x22f43da84f50a12 0x2db6264869d118e) (w 0xe4c45b8b111599 0x230c45e8579177e 0x2efe01788c50d92 0x11e43b98681168d)))) (q (q (q (w 0x13cc45b83df0afe 0xf7c5df852513d2 0x185c30a88bf1182 0x2db446286c91186) (w 0x46434e88c7117a 0x1f6a340c8b5005e 0x10dc0a588bf0b4e 0x72446088210c3a)) (q (w 0x15ec0d0875d07be 0x15d42a7885f0a8e 0x46434e88c70d02 0x19423b9c8b5005e) (w 0x172434c86af1022 0x22f44f487731186 0x1a7446386810aea 0x1dce45a802f0232))) (q (q (w 0x20460a58b2f15dd 0x20844608b6d810e 0x1b2446181c90c2a 0x153c42f8773118a) (w 0x15ec2ba81a10a4a 0x22d434e88c70d02 0x15da340c02f0232 0x208434c84a50c8a)) (q (w 0x192445f848709fe 0x231430b845508c2 0x22f436286c31186 0xc92322c425005e) (w 0x1e2c114869d8dd2 0x22fc2c185c50bce 0xf7c5f047738c3a 0x217c0a687731182))))) (q (q (q (q (w 0xce41a883631162 0x22dc41f86bd1042 0x142420183fd08ae 0x1b244628acf09ea) (w 0x13244b587ef1186 0x1914463802f117a 0x18745f48b4287fb 0x20840a587db1182)) (q (w 0x1d740e4885f07be 0x10942bb81a10382 0x231c1fe8bc11186 0x46434088b50c8a) (w 0xf5c5b0475d805e 0x22fc2c185a70bce 0xbc22d3c4790c3a 0x7dc3cd87738e8a))) (q (q (w 0x18a41ef85ab0a3a 0x4242d388c103ba 0x11e41b888af04b6 0x1acc18286eb107e) (w 0x1a6418988b70d5e 0x15c41e083cb190e 0x1d74292854713d2 0x191446388bd1782)) (q (w 0xbc08c868107fa 0x6845ec45a7916a 0x208435e83df0aee 0x118432388c10a8e) (w 0x1b24461861508aa 0x231c1fe85a7118a 0x46434084250c8a 0x46601788bd116a)))) (q (q (q (w 0x230a1fec10914c5 0xbc36685a78c32 0x1b142d346458232 0x1a060178119118e) (w 0xe460e0839110bd 0x2f7c38589f5183d 0x22dc41f857908f2 0x13d428489e90892)) (q (w 0x46445e8505159e 0x132434086451172 0x46436485a68d67 0x169e01786b3118a) (w 0x27941d08391116d 0x27a429281190b4e 0x191445c88bd0d02 0x191445c85a70aea))) (q (q (w 0x1ace15a8a268723 0x1b24462861f0ed9 0x113422885711186 0x169c4f283910892) (w 0x46432288b90d02 0x2b3a017c02f117a 0xb8c35d41198892 0x169e13386b88723)) (q (w 0x62a322c2e30d71 0x19b461c4681827e 0x53428f466d8cde 0x237c1ac88608cdf) (w 0x1312375c52b0a5a 0x2ef4262475d89ee 0x1fbe1a186ac8edb 0x22c62dc85bb1871)))))))) (q (q (q (q (q (q (q (w 0x1b72531c66311b9 0x1b6a5a1c14f02a6 0xe225b0c15102aa 0xcda5dec54d0a92) (w 0x22025dfc33305b2 0x2f0646a800f001a 0x2f025e3c5470d79 0x11e45184bc18012)) (q (w 0x40c5214a31860e 0x120624b84809487 0x2d8e1c98b630b89 0x14425e8ca2d0835) (w 0x2f02286c50d06fe 0x114c2bc451191aa 0x2f3614d8bcc9783 0x21825ecc78916bd))) (q (q (w 0x5740c34bdf8346 0x2ec1108b3497c3 0xd6c2884221816e 0x3bc5f04b3586be) (w 0x624069818a81df 0x89c1e9802281a7 0x2644404227817e 0x1a0c353409d813a)) (q (w 0x2f8e01684c497c3 0x2fa61a6834b0a21 0x2fae19980dd065d 0x14425fcc14d14b9) (w 0x66a5fdc309061e 0x2a245594bfd8296 0x1a6252ec34314ba 0xad432d450b8a16)))) (q (q (q (w 0x2b5c2e88ade9833 0x2b5e16e82c68ba3 0x198432c8a6505e1 0x1cd413e4a658d32) (w 0x2b04118872a8e6b 0x306e06c81da8e57 0xbb260fc24318f5 0x1d241924c2d856a)) (q (w 0x239c1188932985f 0x2a3e5478322987f 0xa9a3a4c7490641 0x1f042f04c4f843e) (w 0x27f45dd4c5184f6 0x314e4c2893693fb 0x316610181fb14e9 0x209262fc2b511b1))) (q (q (w 0xad432e4c67851e 0xdcc394839a98db 0x1cf415a86e08e53 0x320e502827898e3) (w 0x29d264bc6231279 0x131264dc3790b12 0xc8264ec3cf078a 0x7d2138c2ed04e2)) (q (w 0xb455b4c9f8402 0x9fa55bc4c70982 0x132463947498e92 0x328628984c098e7) (w 0x24c2652c0e70265 0xcf41904ca78402 0x15244f64ca98556 0x29ca656c57b1957))))) (q (q (q (q (w 0x1df42224caf8e06 0x182c35e4cb18df2 0x32d608c87b49967 0x82a568c1f715a1) (w 0x29d265bc6d50e3a 0x196a65cc06d00de 0x2144134cbb8afe 0xe4c20e4cbd8126)) (q (w 0x330621b8642997f 0x1e8e36684330f45 0x2342661c09314a5 0x2f442b54ca7994e) (w 0x12c25e8c6cd0866 0x5244334cc58226 0x52443a4cc791c6 0x15042b34cc991e2))) (q (q (w 0x33360a588749997 0x106a667c1131659 0xe4c20f4cd18866 0x2d42669c91712a2) (w 0x2aa43894b518d9a 0x8dc36d87269553 0xa54149800899ab 0x34004888499af)) (q (w 0x18941084cd991d6 0x205c20d42118506 0x33660078cd8902f 0xcb266dc2c70661) (w 0x90c0ec4cdd858e 0x33863b7841a99bf 0x338e35c84a50cf1 0x11e45d34ce58d7a)))) (q (q (q (w 0x339e16f832e974f 0xd5c3018ce31915 0x338e1ab8c8e9917 0x183a540ca810cf1) (w 0x1ae412484070c36 0x772674c9bf0d76 0x339a675c5ab0c3a 0x8741414ce785ae)) (q (w 0x2a042c24ced843e 0x10d422189168b0b 0x14ac29688789503 0x21dc272883899df) (w 0x327664e85d299e3 0x2602679c0e10591 0x218a0dac1b50886 0x2ae24c0c8e70a5a))) (q (q (w 0xf7c20c4cf58c4a 0x33e61ef841a99ef 0x15342bc84050315 0x33f6676821099f7) (w 0x33fe18583110011 0xdf41c184831941 0x336e5368cda9943 0x1aea680c663106d)) (q (w 0xf0c33b8513093e 0x2be42ac4d03898e 0xe4c4664d058aee 0xcb406c8cdc9a0f) (w 0x1e163c28b5e9a13 0x1f2685c57f11ad 0x2d605a80bd080a 0xf661f083d908e1)))))) (q (q (q (q (q (w 0x914686c4070c1d 0xb8c67386bb0d72 0x3446264857a9a1f 0x344e1be837f0ab1) (w 0x2c0252cccef14b1 0x343435d4d159a26 0x13242bb4d0d8d72 0xd2c6874d178a4a)) (q (w 0x1304018811e9a1f 0x115c22e83889a33 0x10044f485569a37 0x15ea68ec4a50aa2) (w 0xdf42354d1f884a 0x10cc2b4446988d2 0x34862d7863c88d7 0x347635c8d1d0d79))) (q (q (w 0x348e32886170ba5 0x15d2692c7e30cbd 0x27a435d4d2788aa 0x34ae2ff86b89a53) (w 0xe22696c3df0a41 0x1c1d6445f88be 0x30f2697c48318ae 0x175261ec6c50bd6)) (q (w 0x1a5c1128d31879e 0x34d611885de9a67 0x278a69bc9d504f9 0x258201bc039006e) (w 0x28f651e89390d96 0x267e2bf899f0d81 0x210a52bca571171 0x210269cc8f309b2)))) (q (q (q (w 0x19ba69dc8dd09b2 0x13644254d3d88f2 0x135449b4d3f89a6 0x21226a0cd3f10ae) (w 0x33ca6a1c91d09ca 0xe0c2334cf385ba 0x11e42914d4586fe 0x35046a189289a8f)) (q (w 0x35261ef895a9a83 0x352e49984d510a5 0x274a6a6c49b0905 0xeea6a7c37d1672) (w 0x3c3dd43bb8346 0xc2c4a08cff001a 0xf1c0234cff8622 0xa8414e85109aa3))) (q (q (w 0x236c21988cc9aa7 0x355e030807c9aab 0x35662bc84ed13d9 0xa9a6adcacd0af5) (w 0x23326aec4551a36 0x22c36e4d5f8126 0x99c3274d618eca 0x120625b84808c9f)) (q (w 0x18426b1c0df15b9 0xc0c5fd46118b2a 0x34fe69f8d4297f7 0x3ba560c6c51581) (w 0x3c44e40ef86a6 0x1963618064913b 0x321a559c6c51565 0xe046204c878792))))) (q (q (q (q (w 0x2f760d18bdc9883 0x11aa64dc1d51935 0x7bc645446b8d9a 0x225e1c388969917) (w 0xf9a2dfc6cd0b7d 0x1b1452e43e786ea 0x33560e88cd494bb 0x2e0a687c1ef1a1d)) (q (w 0x1b0c58d4b838d92 0x312e3668c4a9a87 0x30e2626c6c91899 0x162c4584c398b1a) (w 0x19b62c6866c9163 0x228262cc1cf18b1 0x1b2453548a18b16 0x48400381229acb))) (q (q (w 0x48e3668b0a8243 0x33d227cc4f90741 0x1b2463b4b0b8c4e 0x307e0058c1e98ef) (w 0x183a395c6c50e55 0x1bcc04a4cf584c2 0x69c43c40958dae 0x23ac66c46f39272)) (q (w 0x359e2bf85a099b3 0x35a648d8435106d 0x35ae18082fd148d 0x35b648d839312a9) (w 0x35be4aa85af12c1 0xe0c24c84670ae9 0x14dc5594d7186fe 0x20ac21b890c9ae7)))) (q (q (q (w 0x35de1a180649aeb 0x35e64a785af12b1 0x335c006800f0f01 0xbf466bc2950526) (w 0x3c3d44d7b927a 0x35f64a48009001a 0x87c14982fd060a 0x36065af891c9aff)) (q (w 0x24aa6c1c3df0a45 0xf7c2f14d858cc6 0x362624d84c09b0f 0x26426c5c00702c1) (w 0x2294198499187be 0x36361a581ef14aa 0x19626c7c6070d79 0x16142e14d9188f2))) (q (q (w 0x153456645c38c0e 0x36562d78cc09b27 0x2fb60a5853717d9 0x365e4a486631299) (w 0x3c3d4866313bd 0x277e6cb8009001a 0x366614182f5065d 0x75a6cdc2bd1139)) (q (w 0x126c33d41d7801e 0x3676331895e8cf7 0x14826cfc53710ed 0xadc64d4da187ae) (w 0x174625285d09b47 0x32e26d2c5af0d11 0x5d40b980e501ce 0x51c0a286dc82e7))))))) (q (q (q (q (q (q (w 0x369e07f86dc828b 0x36a63b2866b0dbd 0x2b026d5c4430ad1 0xcb2369cab30da6) (w 0x1aea6d6c34f02ba 0x2b126d7c5811ac6 0x2b1626084c70786 0x323a6d8c4d916bd)) (q (w 0x27fc33c4db399ce 0xb8c4ffcd0d19ca 0x99c6724db59a1a 0x202c0324db793fe) (w 0x135c3434db98d86 0x135e3618c391162 0x263e26c8109131d 0x30e64d68777083d))) (q (q (w 0x213c006800f1079 0x1eea6ddc84f0012 0x2504007800d0012 0x36fe38889b49b7b) (w 0x7626e0c23d17d5 0x222a6e1c00f0012 0x2444007800d0012 0x244c10088cc9b8b)) (q (w 0x372650289b69b8f 0x1ada6e5c3df1219 0x11526e6c6990ada 0x19446e685970ce6) (w 0x373e4f485769b9b 0x37342c985c90d2e 0x34a26e6c36b06da 0x37462c986930b92)))) (q (q (q (w 0x192e1b7864b0af5 0x192c1b885710ca1 0x374435c86950d7a 0x1abc693464b9b9a) (w 0x181456786990ce6 0x15f26e6c64b0b2a 0x193469489e906da 0x2b3c6e686930b92)) (q (w 0x172632585950c0a 0x80469a8aa505d9 0x193630d8a468c97 0x291e188830b0c0e) (w 0x192e15a857f0c95 0x3364552c351065d 0x291c30b87810c96 0x3c0048dbd03b2))) (q (q (w 0x181c288800d113a 0xc2c2ca85e90bfe 0x308a523c311060a 0x86c2e083f5091a) (w 0x178c32f865b076a 0x192c13c85a10b4a 0x26744bf857f0462 0x1cf43f087411536)) (q (w 0x192e10082b505da 0x308e325861519fd 0x1e045528d2999b2 0x76c0ec87670eae) (w 0xc14288867f0c56 0x308a0edc30b0622 0xc14288867f0c56 0x1ae23abc30b0622))))) (q (q (q (q (w 0x1d5c4758c2386a2 0x165c2c388ff127a 0xc4418581db0012 0x308c69441db948e) (w 0x165c2c388ff127a 0x18ac0ed800d0eaf 0xc142888a470cfe 0x3a0edc30b0622)) (q (w 0x19fc31581db0eae 0xc441858511148e 0xc2c3268617060a 0x186c01741db8622) (w 0x21245b888ce8c9b 0x210426a87388eaf 0x37366678d2991a2 0x32f464382a90eae))) (q (q (w 0x6f40bc84650662 0x172418983050aae 0x30ec0d086730c9a 0x1a4c32884010c32) (w 0x76c14e83610d72 0xad44774757948e 0x1f84532865d0afe 0x299610082f10e7a)) (q (w 0x29944768c711505 0x31c669488ce94cb 0x23a44768c5905e1 0xadc15683770dc6) (w 0x2cb4532870b056a 0x4044244a65833a 0x31c45328d298226 0x315c136824d0096)))) (q (q (q (w 0x72c65e83c10302 0x1004137824f08ca 0x6f42ab41818342 0x186420083710302) (w 0x19cc30a86510c2e 0x1ae433086930d2a 0xa742e48313060a 0x193452381db06c2)) (q (w 0x8c446c41818eae 0x60435e424d9192 0x60652381db06c2 0x27820edc6cb1329) (w 0x1196006800f0012 0x62c0c3805d00f5 0x1726365899880f7 0x218a3abc9af1859))) (q (q (w 0x29960ab8a478296 0x2392595cb2b05e1 0x233a638c8430206 0x374669488410206) (w 0x374e100810110a1 0x375646c8cf91199 0x375e0d481ab1055 0x376613d89b11369)) (q (w 0x11926edc00d0021 0x243c04465925e 0x377649e800d001e 0x293a6efc2011859) (w 0x23b408080850402 0x106a6f0c843104a 0x37624eac27b13aa 0x320c3894dd9810a)))))) (q (q (q (q (q (w 0x37266e487129907 0x1b9c04281ad1369 0x24c4c54de3935a 0x1fdc1dd4de588d6) (w 0x379e36286c08fef 0xbc26f4c093083d 0x5241dd4deb8226 0x45408b81d89bdb)) (q (w 0x37c6049890c9bdf 0x2a0a6f9cb151789 0x22c36d4df58e8a 0x37e63c48d809bef) (w 0x30b2636c47918d9 0x1fc43a286890b3a 0x1a626fdc98d0e26 0x253a6fec5970b26))) (q (q (w 0x107420d839307be 0x21a42a68b389bff 0xdc2700c4f71242 0x3642604e03852e) (w 0x381e250850e9c0b 0x2f9a704c29b06e1 0x1482705c6c5086e 0x37446054b8b9716)) (q (w 0xad44674c0b919e 0x383e042819a9c1b 0x8c46ec4e1182ae 0x384e33186a89bb3) (w 0x1d9270ac6631705 0x2d5229cc53d0a72 0x36143544b5589c2 0x384e2f58e129c2f)))) (q (q (q (w 0x9e413d80190415 0x386e16083309c33 0x159200ec01d0411 0x5744e4420997c2) (w 0x1bc438d8e189393 0x2f866c28c188e37 0x177a60cc52d03b5 0x14ac2b44e199536)) (q (w 0x387e6c28b829c3b 0xd3c559854110d1 0x54c3684e218672 0x17ac70c8de69c47) (w 0x1a7634e87129c4b 0x2dca713c4530af5 0x152468d4e2982ae 0x2ce4715c57b0aee))) (q (q (w 0x7dc1794e2d97aa 0x17642904e2f81f2 0xa641b84e318d5a 0x38d61af888e9c67) (w 0xdc41af830f111d 0x38d271bc1b90612 0x7041b88ae30622 0x38ee1898dd09c73)) (q (w 0x1d3c49486e712f2 0x55c71483230d86 0xa54149888e8e9f 0x302c71ece370612) (w 0x55c3a7834310d2 0xa0a3a7c8cf056a 0x1d3c4724e3f83ee 0x38d61ad8e348e9f))))) (q (q (q (q (w 0x6ac4348e3d1091 0x27740cf4e41834e 0xc244244e43864a 0x20a44478e458352) (w 0x391e14a82970526 0x24a40a486c316e5 0x239471b831310d2 0x2dda724c3710672)) (q (w 0x21a471c89290d86 0x39244248dd10346 0x390448e8e47056a 0x2394467874f0342) (w 0x39263ec8de68e9f 0x387636284431c39 0x110c725c5411329 0x15ea726c6c5123a))) (q (q (w 0x43c3684e4f9a36 0x394e2248b389ca3 0x2bba72ac2650305 0x2a9c31e4e57962a) (w 0xc6c5bb4aa78d12 0x3966296866e8637 0x249a246c48d0ce1 0x5245b946718c36)) (q (w 0xad44724e5b856a 0x55c6054e5d919e 0x1d0c37389789cbf 0x13fc2bb4e619506) (w 0x35044c94e639902 0x56e0ad8b749ccb 0x2c4733c4a30315 0x39a62bb85791a36)))) (q (q (q (w 0x15dc2bc85011a35 0x39b615a8b729cd7 0x350458e4e6f919e 0x287439d8a829ce3) (w 0x233c71e8dd11a82 0xa5c4148299124e 0x21a239dc91d1c8e 0x391c494873b1832)) (q (w 0xa5c414891d0886 0xe4239dc299124e 0xa4c14a888f06ba 0x39ce1848c0a9833) (w 0x1cec60c854f160e 0xa4c14a888f1c8e 0x1cee3a7892b11ca 0x39044728e3d1cbd))) (q (q (w 0x1b2c7374c19923a 0x306443481491252 0x391e19c88e5123a 0x14fc0cd85fb1435) (w 0x136c373810b021e 0x26b45f781db09c2 0x70c41484430b92 0x223448f88f9062e)) (w 0x24a448e86cb119e 0x5fb8292 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,10847144907794660253719),(17,515043509127709532471063355532),(21,819750800968704143),(23,1425454),(24,118761685926023),(27,16617053857904990317674203731435069449),(44,126033247002113479417102347),(47,6494024117452704669832),(50,1711436585998450748),(57,6383294111765882896523),(61,544755279439118145865691332752),(65,12322888955985366491143),(74,1582191371073917348503010435743750),(78,7637771781922016583734),(90,435806883542358030672054009992),(104,127242468005662085500534803),(105,8117414157133615882380),(119,8117409665079062012051),(140,9187505493132019638479),(144,117659959230615),(145,13577312604388663763017),(162,15089733908563463725062),(173,576493191252230155),(185,25942769225118331704186684376394212782683042488326),(190,121508115734677),(192,16980582641),(202,2029367045683350282254),(203,1544752266119135246),(218,4464621029226962952209),(230,80273610948643),(235,68915413320611904489603206),(236,94018043199622),(237,544988887400448032),(238,1917155),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,194620672491619),(259,30226208005707572233650182),(260,63145469524914422804438884659992690768),(261,10847144912192706764806),(262,819750800968704134),(263,1035923583082487942),(264,55012618834602977764950150),(267,7302553858654636807934968194465862),(272,62871485144761566481203340),(275,70427603630808318149271692),(283,10994520702001000833034),(284,10994736874783114616842),(285,10994736881380184383498),(292,1053937981860438154),(293,1053944578930204810),(294,8633913996085943459883),(312,777520038636113977860776402991),(349,14757656497436332810258),(354,102266796671155),(355,100067639189650),(356,102266662445202),(357,102266796662930),(370,1139547061006074068),(383,576517383058546767),(387,188022394642502),(394,1139547610761994428),(397,4722641234886199042070),(436,1135011022429847708),(445,14794739153262386675778),(456,139102986404021),(461,12027664488512367419398),(462,12027736546106405347334),(463,12027736550504451858438),(464,118761685901513),(465,127008090284233),(477,1288059731944095769),(492,247614305056168015007240699910),(494,76473708734157127096631496),(499,262473514573395310948597170186),(505,1630361895557636173),(510,3394592755169422950425),(549,1026937277300465809),(551,3547423),(554,1085492869623087313),(559,8892357580805304320145),(562,1008905284121591904),(564,1080987069898670224),(565,12987016787981905813536),(568,247614305056154502556540813318),(576,14564352151),(582,13724936103172250427444),(619,4192710258614144095408718211193115768867061794),(632,1026940026482163865),(636,136903627759817),(641,1121521666105114777),(645,9298280537015480721624),(646,1117015867454570648),(648,819754099772031030),(668,123315045737123898500644930),(680,1139536064882999453),(704,136355885244595),(705,1884387),(706,1117027413601517748),(723,1139544858761240749),(724,1040450275608158358),(734,13282160193960348811304),(735,111225787599529900205940815),(736,13282196226605859799080),(737,9335169526508390088877),(738,1540287703315832911),(740,544988887132012576),(743,61479310120979048118855463603131711554),(744,5111783788315346990716298077077704),(745,1117020816129196200),(746,1117024664621220008),(764,2271899778577775247328590166507564),(765,2765597333179099161917251421171912117642854429),(766,13429788193594314162220),(774,1135039063399416012),(775,1080994218401956012),(776,1135037413930541228),(777,1135039063399170220),(802,139104060145845),(805,2434166483349566530422012729810991),(806,1974318),(807,130307833077937),(809,1085497268139327649),(822,2535600817311215543840439949131810),(823,1558296054108479517),(824,117659489140822),(827,136355885293748),(828,136355885252788),(829,138554908500148),(830,136355885326525),(832,66498926812497295967461516),(840,114860719424489438734409757),(846,576493741612023834),(850,104584701383991391014240289),(857,2213875031462281166870),(864,3473536),(871,14905550244087023403104),(872,14351864145614343323654),(873,37783101309053563100954672),(874,14499438098204019736582),(875,14647012050793696149510),(876,126033542186047456325828627),(877,14942159955973048975366),(878,15089733908562725388294),(879,15089887040847405711394),(880,229255959691314),(881,3449143),(882,197366028484630),(883,3514655),(884,3547451),(885,6973711533054597242934),(887,3252489),(888,14315123789751604543522),(889,1135030261869674529),(890,3547409),(891,14647165183078376472610),(892,14499591248083033849922),(894,3252501),(896,3449113),(897,3514649),(898,3416349),(899,3383583),(903,70370891874318),(904,2351232),(905,3539072),(906,14757976291497346990176),(907,3187043),(908,67706487482978475872878638),(909,411078048925814595148352666896638757109794),(912,2028384577127457100133599765872650),(913,3219755),(916,247614002861602096447494873094),(917,309519165923712734181814820878),(920,166578159271950),(922,316946806048744545341571121166),(924,396364598112100366),(925,74961296860340154648617046),(927,1400645325454360590),(930,3547447),(931,3383611),(932,18136064235225958058344462),(935,7896044233145682206806),(936,13208332681418425950255),(939,70372704051238),(940,3187015),(941,2028448957264014187361744988487686),(942,1013428126947156118),(943,14647165200672710262850),(944,3318097),(945,14942313105852063088706),(946,15052993570294320398402),(947,80273610948709),(950,100953275899617767240359950),(951,3023183),(953,238047958712342),(954,846779544618852499),(955,3514703),(960,1035908187906162790),(961,2842967),(962,38689205310397983312052246),(963,37782879821990900248297486),(964,3514711),(968,3121499),(969,9335174022963675242713),(972,3514715),(974,1080944184179867760),(976,1562796904956870678),(977,34156139369260888915304480),(978,702641815480746012),(980,1116972981198831736),(983,119305602539624),(984,3449191),(985,2941056),(986,9335174022963675136160),(989,1053922586415644778),(992,2973999),(993,3948044635120364806186),(994,2974031),(999,13466573562360965169186),(1000,139100771680409),(1002,1666400589724663858),(1003,37783396483988588098945072),(1004,3481969),(1005,2951834874649145196561),(1008,3416435),(1009,3449203),(1015,114852675792881974466011165),(1017,576490991020883993),(1018,68725987016736),(1019,316949224343141665013051375641),(1020,68725986951200),(1021,122408203798455938494070850),(1023,576529479565672508),(1024,1013428677374484683),(1027,112443752373287389384835154),(1028,190221686292539),(1029,3121280),(1030,3440768),(1031,190229672329275),(1032,3948017606372419149838),(1033,4722758341122505392198),(1034,12322906983028797079631),(1035,1562793056464879630),(1039,118761684885527),(1054,684627416971264024),(1070,1414199006430904349),(1086,1666400588180938805),(1088,819735405792378934),(1090,837749804301860922),(1091,70376865300584),(1093,927821796849270862),(1095,963869287847886934),(1097,132503769030816),(1099,9335174029561080512725),(1100,7822338331537795268742),(1102,1026919683100868776),(1104,2454431560583041301546289728946210),(1106,1053937981860438171),(1108,1035943925054292115),(1110,1135006073687965820),(1112,2535600816102142132265419658395682),(1201,8264925050529462878257),(1202,1139544861915447469),(1203,196819561537603),(1204,196819561537571),(1205,125359158403281),(1206,1360113478899417105),(1207,139104395567264),(1208,9150621011627119288416),(1209,9150621011629736509529),(1210,69518842983037269615321177),(1211,9150666047626010296409),(1212,157234122457110),(1213,70729097265498520244568235),(1214,3449209),(1215,3481903),(1216,1008908581582118970),(1217,38690090862204860297248800),(1218,13872496542763753201752),(1219,126456320278555),(1220,38689205310397979621015574),(1221,194065949966350),(1222,3383424),(1223,38690090808156164995727385),(1224,1292591922296774670),(1225,70376865300568),(1226,576514084792041504),(1227,2891904),(1228,576514084523606048),(1229,8855473062466563088465),(1230,3481959),(1231,576519583088295974),(1232,3088512),(1233,1008908577555275827),(1234,3022976),(1235,576522881690370096),(1236,11142297321521979711530),(1237,1080949679992873053),(1238,3506304),(1239,2547840),(1240,2482463),(1241,100617260548135),(1242,157234122457102),(1243,11142315338119512449038),(1244,13577348635934796931113),(1245,118211527385238),(1246,166578159304718),(1247,139104596893867),(1248,6936818042713121456274),(1249,1085491219751624864),(1250,188022327394326),(1251,1139513522008596634),(1252,64684431138816591129526358),(1253,3514721),(1254,3481935),(1255,2744448),(1256,15369183352),(1257,1085491219751575712),(1258,24181431311148993462222862),(1259,10589007612394074669088),(1260,2842939),(1261,3416379),(1262,2580767),(1263,9298276004824792498293),(1264,1008886590141939808),(1265,2028448957264014187371642338213922),(1266,9335079445721628926112),(1267,9335079445721024561305),(1268,1139536065151606984),(1269,139102986281120),(1270,1026944424327389391),(1271,188569935560726),(1272,157783609884694),(1273,16980418780),(1274,3449175),(1275,2810143),(1276,3247018808625516986390),(1277,157783609982998),(1278,69520097640890996886749318),(1279,76473708756678421285077164),(1280,2482304),(1281,576487143736918030),(1282,3547439),(1283,2810191),(1284,103365838479520),(1285,139099966382240),(1286,1396148323769171990),(1287,9150593984536427307062),(1288,3416445),(1289,68008792688825782694953014),(1290,102815881175164),(1291,139100771729562),(1292,1135006074023149614),(1293,14315123807345938333762),(1294,12987016787981636993041),(1295,16980418748),(1296,1135039057694302232),(1297,139100771664026),(1298,2580791),(1299,18136064257745605194104854),(1300,1414163272303042586),(1301,3383631),(1302,2892111),(1303,3416411),(1304,414379550068752410),(1305,190221686333466),(1306,9298172437973059895374),(1307,9335137992517120303182),(1308,2744607),(1309,1292577078822617102),(1310,138555109933185),(1311,136355549806721),(1312,1117015865105063990),(1313,3247018808625516978190),(1314,13208413754460270542886),(1315,102265050841115),(1316,1053965465020031072),(1317,123155772080155),(1318,1117019166458519654),(1319,1771099121151471960078),(1320,1035930179346415643),(1321,70370891841550),(1322,102816619602090),(1323,9150593984535890436142),(1324,138553498763357),(1325,1080987070167130256),(1326,309519165923766777377276010522),(1327,136351657074840),(1328,8264988119618695200826),(1329,1116992771535577142),(1330,12483526683),(1331,103366643761203),(1332,103366642786347),(1333,1855553423341846616),(1334,12550840474),(1335,963869288183464022),(1336,1364647315633487919),(1337,381132868086438622483239765877504878977034),(1338,2028404384168011861222355525255174),(1339,2170465435547780508135207559380998),(1340,1693423836756377685),(1341,203963098349590),(1342,11142315338119445266446),(1343,1414163272303042602),(1344,1080977166776803345),(1345,170428262178838),(1346,9150422825756194070571),(1347,972895731106103367),(1348,3121467),(1349,114852675792886373586575389),(1350,111225898279992692725645329),(1351,2213875031463086571546),(1352,1666385743700254775),(1353,8633918497494601515146),(1354,68916704763853643288092819),(1355,1008885487811026959),(1356,1400652473420890154),(1357,3481963),(1358,8855450584058294812829),(1359,9335169523762295701716),(1360,13355929156954310008879),(1361,3416427),(1362,139100771729578),(1363,7627097211313436762210782671601712),(1364,576493741612089386),(1365,1135020363916157006),(1366,1085491220020134095),(1367,65591900464948588764602508),(1368,139104597278907),(1369,14020088508102268911676),(1370,68917073721256414755258518),(1371,8486470663288824971407),(1372,8486470663288824971398),(1373,1013428127551529110),(1374,157234122375182),(1375,118208708395143),(1376,13577366650333239574576),(1377,118211594215559),(1378,8412710711340798935190),(1379,972895731106144403),(1380,1103507267595632840),(1381,128656552321179),(1382,1026944424662982860),(1383,1121521666642092236),(1384,100615380688935),(1385,129758144315562),(1386,1026942225236984008),(1387,134702389682322),(1388,13872528070710125060121),(1389,13872528072909483859993),(1390,14832787602),(1391,75264635363109006095352008),(1392,8486326530506415587462),(1393,12148146336),(1394,1080963428049485968),(1395,16616688732438838669006218255830958086),(1396,8302007728900605739158),(1397,14228807835),(1398,9150431837357522288792),(1399,1558304301116940317),(1400,1135044010866049236),(1401,14564352146),(1402,968389931650171026),(1403,968356393055805575),(1404,123709555318944),(1405,9150598488137598763160),(1406,5132043911673302753455253155807404),(1407,102815948423322),(1408,123709823721632),(1409,139104060383445),(1410,576522881958805552),(1411,963856087936098331),(1412,247613398214211335395356065798),(1413,968389380350853254),(1414,136905573990569),(1415,819750799357165583),(1416,1139547061341618381),(1417,1288077324331466777),(1418,2842911),(1419,2213875024315052933134),(1420,123709823754385),(1421,70377133776984),(1422,576514084792107040),(1423,70374918864922),(1424,576519582350196815),(1425,68725986967626),(1426,1288061930698883089),(1427,1292566082363932698),(1428,1121520016703504534),(1429,247718872373968910),(1430,247725469443735566),(1431,190767415115790),(1432,1558304301116940347),(1433,13356005721448725102666),(1434,851280396406726710),(1435,13355909257),(1436,1026944424662892697),(1437,134702725243050),(1438,1288061931168702486),(1439,702645114417455128),(1440,1040449725517127830),(1441,15089733922307694616582),(1442,576504186167099418),(1443,522471439019425866),(1444,109960827576454),(1445,316941969755170293510409076768),(1446,1693423837025083496),(1447,247725469443768342),(1448,13577312604388730871887),(1449,3247018808627060539418),(1450,106390195037559123547332640),(1451,1040449725516931207),(1452,576509136654090262),(1453,3408000),(1454,4722929486155286315037),(1455,188022394642454),(1456,1823994135250690054),(1457,3800425643785434251278),(1458,576529479565672540),(1459,1139536065151492249),(1460,2068998919981883390543564107759622),(1461,9335151511563212128460),(1462,3948017606372419149841),(1463,576509136654090295),(1464,247725469443760142),(1465,576493741612089370),(1466,576493191252230170),(1467,70372435574806),(1468,1288077325875019805),(1469,1950088878576943126),(1470,8486475169637500305608),(1471,616567892894588977933727752392),(1472,1121520017039089872),(1473,544999334170386520),(1474,70372704010282),(1475,1288077325875019802),(1476,130307229155533),(1477,3394534208924291514394),(1478,12617908257),(1479,13208413754460270772294),(1480,70372704051222),(1481,1008927826257715356),(1482,1121530463808970968),(1483,9187564034979104710865),(1484,172627285393450),(1485,13208413748962376736809),(1486,1288077325875019790),(1487,190221686227003),(1488,75264118786712700272099528),(1489,170430141227058),(1490,1026942225639629000),(1491,4722929496600579891229),(1492,203421664428114),(1493,9334894762398550466684),(1494,2951834876848168452110),(1495,13577744987887720341608),(1496,123709354016928),(1497,102816283861146),(1498,2914918868503589240846),(1499,1040450275608510671),(1500,1288072926284955665),(1501,837770147146154130),(1502,1026944424931295389),(1503,102816485294234),(1504,1013430876330262673),(1505,4612167947020373565454),(1506,190223900885021),(1507,1139540463198052540),(1508,1012721393541574235948188811274),(1509,4722929492201660964893),(1510,95118494507153),(1511,1558314197728223261),(1512,34155733468823776722681870),(1513,1013430876397346961),(1514,123708816728209),(1515,2951834876848168452113),(1516,235851150450710),(1517,4169319985712998858769),(1518,157236001480729),(1519,819740897712545817),(1520,916151799293568578047799943223),(1521,972895727079514247),(1522,139104060407995),(1523,4722929494952654798896),(1524,851283146125410358),(1525,103366643761299),(1526,563016479713501209),(1527,70370891874326),(1528,576529479565541436),(1529,11812470845),(1530,10737918001),(1531,2951834874648943869969),(1532,11585118287070851620893),(1533,11543978038),(1534,157232310493198),(1535,4722929496602325114972),(1536,576529478961455133),(1537,576511335341711389),(1538,1035944476689227950),(1539,70374918905882),(1540,4722929496602325114940),(1541,64684246648819917443563546),(1542,83021718093850),(1543,1139544860908806301),(1544,103366643630131),(1545,1504253408134668358),(1546,118761685827607),(1547,1932092624492707862),(1548,67707741942652379466014806),(1549,98416425255046),(1550,70370891898894),(1551,842273197621723275),(1552,247614305093061503154592694290),(1553,139104597409979),(1554,4464503924086947323918),(1555,576508583206920206),(1556,1121521666105204940),(1557,2271899778577775247328590166507581),(1558,170428262178854),(1559,1364623676401860634),(1560,12618036865563303231567),(1561,576504185160417297),(1562,1288077323928805393),(1563,10551893426970166534161),(1564,576504187979350030),(1565,132503701921952),(1566,563012083009781840),(1567,8634085135073625366571),(1568,1135044011470029001),(1569,3039579),(1570,12617777201),(1571,544757697290793403921059741836),(1572,576529479901216860),(1573,508960090381549647),(1574,1693419988130340905),(1575,1080961229026328720),(1576,32644945066119525420056590),(1577,931005871208085898440947269720),(1578,1139547061006074073),(1579,118761685942470),(1580,2089335797133173826439968242941962),(1581,222108463186019),(1582,139104060407965),(1583,1053942375476846643),(1584,8412566572510404124811),(1585,114852675792886373922201692),(1586,12064467880474358923270),(1587,6862837375892594237487),(1588,132503768924305),(1589,1139543207614587025),(1590,1666395639640449079),(1591,118761684885575),(1592,963872585039691799),(1593,118207567044679),(1594,108206830817305543899406434),(1595,14020088512500718198876),(1596,103916064104594),(1597,842273197286178962),(1598,1058449279075721355),(1599,129205167038618),(1600,8892357587952868163744),(1601,576487143736950822),(1602,8892357587952868188320),(1603,14430118089),(1604,5801442612927300169786127634538510),(1605,1139547060938694829),(1606,1139547609687875765),(1607,846779546498138282),(1608,76473598062703729834377396),(1609,9298280534815652061385),(1610,70376529608786),(1611,15369625702),(1612,85220741349398),(1613,29922832695026112912244742),(1614,9150634525731381903510),(1615,13060772240176380764199),(1616,74961665925838660739186834),(1617,1049457474863268041),(1618,84628054238689389493559304),(1619,8486511180284925698087),(1620,11585118260682304167978),(1621,8412728729037776216221),(1622,68917073748281311054004381),(1623,583941158771317946707411031906838733004810),(1624,2271877492634163252127011237855298),(1625,1139531665762648237),(1626,76473745596118427319787680),(1627,2068969203979630533421375311396870),(1628,16616688715103144019930474951534026758),(1629,1666395640982986802),(1630,113259361722383),(1631,12322888959833724805134),(1632,111225898279992691517685777),(1633,576504186167099414),(1634,1540279456911474743),(1635,927843788289327131),(1636,1080966175620202523),(1637,106390195055573522660458525),(1638,131951865233435),(1639,391843407506702350),(1640,12322934001327489499150),(1641,827016490278240978391219650574),(1642,163425616307353245215308726278),(1643,8486529193589360418918),(1644,837768498281513018),(1645,846779546497925266),(1646,56826413423925238221193362),(1647,842269349062525062),(1648,1661872248267030542),(1649,9334894774494990540970),(1650,1139547061005811892),(1651,12550840490),(1652,9335151508261589835914),(1653,127558852591782),(1654,96218677321870),(1655,138548934877277),(1656,9150287705671201398812),(1657,134704335896755),(1658,1080994218401956011),(1659,1504261104783188038),(1660,1504261104783187982),(1661,8301958174457740894356),(1662,6715407572583371096198),(1663,136904902541418),(1664,1134986279055695888),(1665,42041865958942399853458304970249142422),(1666,9298172441827256565916),(1667,7600878270131204579382),(1668,56826413423925238221193367),(1669,1035927977034801206),(1670,9335151511563211866284),(1671,1139542659670909103),(1672,123709018079321),(1673,138553297805468),(1674,1135030814645682332),(1675,123705796304985),(1676,7969961829223346929810),(1677,1026944424327389329),(1678,9335115476167445512380),(1679,123709554950225),(1680,111225898316026438285582384),(1681,74962293209714411527602344),(1682,231453774987314),(1683,8892357587952868196564),(1684,117657945169943),(1685,1139544862318485692),(1686,1558304301116940314),(1687,69521204589671502350762184),(1688,1117024664621359272),(1689,16108036313),(1690,13355929156955920621615),(1691,1508732266602610702),(1692,9150422813659485626426),(1693,9150404799260976144438),(1694,1558296054444023837),(1695,1008923974476701785),(1696,1117015867252736089),(1697,8389599320),(1698,1080981022584717456),(1699,190221350682650),(1700,1135035757279961163),(1701,8634085116382599127127),(1702,16443400338),(1703,8892357587951592669337),(1704,896308694488260742),(1705,1085467577835462710),(1706,8855364996965891448886),(1707,918845935957803149),(1708,68917073743778261719703712),(1709,8412728725739174199456),(1710,564568667813847565138505597096),(1711,927841582420713487),(1712,16617053857906804222925970537476907014),(1713,14832787611),(1714,1855549574514278488),(1715,1612347497450889254),(1716,9298086833846011830353),(1717,100616992292910),(1718,9298194954321929101383),(1719,9298276032309361516649),(1720,72543851184605551442641040),(1721,14020088508102268649501),(1722,8265069165717538734161),(1723,14020088512499308519453),(1724,9150639029324163661929),(1725,1035928531488858214),(1726,1116991675178483832),(1727,100617193644152),(1728,12618581870388051640342),(1729,1558304300445851674),(1730,1135024761962668118),(1731,1630361895557521450),(1732,1103500670391722134),(1733,85772309971079),(1734,8633918500243850543278),(1735,1139543211641372845),(1736,203417436569687),(1737,8412728729038313152669),(1738,911162559004888579685101207569),(1739,138555109974133),(1740,56826413428426639160983694),(1741,8412557571359201657000),(1742,1135039055613829232),(1743,1116978477884440669),(1744,190229135458330),(1745,245128752427216087019908317190),(1746,13872528070710125273191),(1747,123615100178949695544115210),(1748,20771560723676335863078944001633878050),(1749,106390195001530327400448017),(1750,842270998262947987),(1751,9335169510015715664027),(1752,1540297598852866070),(1753,103366643859626),(1754,9335169525961721348268),(1755,76473708756678421285077169),(1756,68727597662268),(1757,810742502202212376),(1758,1053941280395296874),(1759,70372703862798),(1760,846779546028318867),(1761,8412526040113959207050),(1762,927840490828922958),(1763,8486430115490425069607),(1764,4722848400468588486670),(1765,1008919573410086987),(1766,67706561197857039532163086),(1767,9335079445721628868768),(1768,117659959230487),(1769,8486186851289478258711),(1770,100953939941889616323723278),(1771,123154966257689),(1772,3947868970543292350481),(1773,564555065922452710034360025104),(1774,1035926881885814886),(1775,1396172513293557807),(1776,4665414768478992427858285438558240),(1777,576514082577178641),(1778,34155733486838173420224534),(1779,28455182449),(1780,1504245711217672239),(1781,170430141227046),(1782,1288061932712206361),(1783,968367938397724810),(1784,1008919572671488015),(1785,157788307865629),(1786,238048227287062),(1787,122406174417886808991981574),(1788,15828315339213513621526),(1789,38690090862208159570157623),(1790,16711983320),(1791,100953940049923780578500622),(1792,8302030247994227081244),(1793,103365838373009),(1794,972895731106341011),(1795,9150688561780017922200),(1796,103365704155281),(1797,4612194984014454849553),(1798,963870381587259443),(1799,1288055334098911249),(1800,1288061932175360017),(1801,114852675792889122701271100),(1802,563016481458937944),(1803,7707939635849688871640516262543420),(1804,1914089222441812010),(1805,846779546430816403),(1806,12987070839973862440977),(1807,76170222387182869926314070),(1808,7707845544853093525944491200749654),(1809,117570471193471488425607174),(1810,563012083009732650),(1811,1013428677307007121),(1812,70372771192882),(1813,8412728726285708402833),(1814,8412728695499181465745),(1815,1396207703839662130),(1816,7708172342585058639872488351555610),(1817,132503769047200),(1818,963874235381686358),(1819,963867087817875542),(1820,9187491976283071684694),(1821,136903560445975),(1822,963866538062061654),(1823,792729753094307879),(1824,963866534034980897),(1825,2213875024314650247182),(1826,963869831831232529),(1827,614085967227504781727806906454),(1828,24764194929),(1829,4722929486154749444125),(1830,554661819743394718282082918417),(1831,8412728726289198088337),(1832,117570471175457089647689738),(1833,8412728726838752960665),(1834,56826044448500371395133588),(1835,1292591923102081053),(1836,1558298802887548957),(1837,576493741612130333),(1838,963872587053187123),(1840,32439284269078),(1841,9187564041576979857568),(1842,74961665921305922442829940),(1843,66498926925102680015872140),(1844,564568668108900894724743995537),(1845,8412728728484731625617),(1846,576493741612130330),(1848,614085967227338116650052059168),(1849,64684246779424306637307930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500257,get4 s2500257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c4248d410fed 0x198430d89270bf6 0x24a436588cf0d76 0x306443481491ce6) (w 0x1d3c495891d1c82 0x1cec723837111ca 0x23940a48c0a8fef 0x21241b188690346)) (q (w 0xd741b0888f061e 0x369260cc74f1256 0x6846054e5f8d92 0x21a40a481c71cdf) (w 0x1cec60c83710382 0x25e23fbc8e50fee 0x159c3d38e73889e 0x1b2c2928dd11a82))) (q (q (w 0x249a73ac929123a 0xc3c434861b0bf6 0xdc473a8e3d0612 0x1cec4728e411c8e) (w 0x302a2fdc91d0fee 0xc3c605c8490346 0x21a41ae8361111e 0x17ec2a788e5160e)) (q (w 0x39063fb874f1256 0x39041b881c71815 0x17ec2a78869160e 0x24ac472873b0fee) (w 0xc2c44745fb8e9e 0x1fde14a82930e77 0x233c1898dd11721 0x249c48e86cd11ca)))) (q (q (q (w 0x1d3c49585fb0302 0x2e4629689948e9f 0x30641b883131cdd 0x1d3c71c88690292) (w 0x17ee47285fb0fee 0x6723a7c361111d 0xed42e047f7821e 0x1942605c5a10b4a)) (q (w 0x2a641764c19844e 0x38e60fc82ec9533 0x39060a782b316e9 0x391e13f819305e5) (w 0x391c0ff81f91935 0x2dd419081530682 0x1d145028ca91c82 0x30b20a9c7130dd2))) (q (q (w 0x7d43d686df03f2 0x175c714833d1bf6 0x1c4c3a2888d123e 0x54e15a81530456) (w 0x388a64dc2311249 0x7fc0fc86f1029e 0xc846548e470682 0x1ba43a28a0516ea)) (q (w 0x9dc616414f8e26 0x37ee0858e509953 0x8bc0ff81f915cd 0x187c4854e238456) (w 0x1b0c0a74e418126 0x24ac446891f11f2 0x37445414e51856a 0x1d2c3718e6f8626))))) (q (q (q (q (w 0xad40ab8327119e 0x233c7288929119e 0x54c3f18be08e97 0x361449586c3101a) (w 0x2f8671d819e82a7 0x1c2c3718e6f119d 0x24a4720815717c2 0x8c449288cf02a6)) (q (w 0x17ec47288b70e96 0x1d2e1188aa882a7 0x19b2554cb7b0e25 0x3e4178466d851a) (w 0x27b4567857a96f7 0x2b3a5f0c5490a9a 0x39462bc857b0a9a 0x39be378871703e9))) (q (q (w 0x377a583cb0711c9 0x197a6efc7130e8a 0x7d4246c65b091a 0x1bc436f87170fda) (w 0x1b6c117815a8e2f 0x2d6c3f0865f0192 0x5660ac86da82b7 0x1d3a3f6c20105d9)) (q (w 0x199c32d474f86ba 0x39d63d581e103ea 0x8ac61681ff02b2 0x1d2c1908e39045e) (w 0x1f843a282b51452 0x377c5ad871313b6 0x2394446891f11f2 0x1b2c2fd88b7119e)))) (q (q (q (w 0x38a20acc91d1252 0x233c47282b50d9a 0x54c0ac8181124e 0x23c6fb4159923a) (w 0x24a436587568e97 0x249c36687569bbf 0x23941008ddf0302 0x54c2fd88b7119e)) (q (w 0x377c48e4757923a 0x2e126efc8e5119e 0x1b7a5c2c2b50d96 0x7d432e87ad0cce) (w 0x1f8473a815b0192 0x39d436d819f16b6 0x8bc115831d04ee 0x7e415a8b850462))) (q (q (w 0x1b9c3f08ddf03fe 0x24a436589ad16b6 0x2394446891f11f2 0x24742fd88b7119e) (w 0xbb20adc75702b2 0x2e1636687130e8a 0x233c5ba8e3b0635 0x324541431b9c1a)) (q (w 0x19740fa87ad0dba 0x8ac38b82d50cb6 0x7e418d8231045e 0x1d147068b8503fe) (w 0x23e45ad87130fc2 0x233c472888d123e 0x1d5c33f81590d36 0x249c36685fb116e)))))) (q (q (q (q (q (w 0x24740a9815b0302 0x56e36d8e7482b3 0x2f4a18dcdfb0de1 0x7245e0471788c2) (w 0x1eb614e89268eaf 0x39d25c2c711033d 0x38e417686db0402 0x42c118822f0456)) (q (w 0x2dd43f08745021e 0x2f065ad871316ee 0x71c187874f06e1 0x8ac166831a97a7) (w 0xa7413d888f045e 0x24c5e982850542 0xbbc6e88b671216 0x8c430a89248637))) (q (q (w 0xc6a5e9c9db064e 0x2f4c396873d1c72 0x55c5e086c9124e 0x2234490891f11f2) (w 0x397445b8929119e 0x5640a985fb11ca 0x56630b892282a7 0x67c1938e411935)) (q (w 0x1d0c39e86e713b6 0x55c1898dd11506 0x15da18dc8cf056a 0xc6c0a94bc18d2a) (w 0x54e2fd88b711ca 0x13aa18dc2310e35 0x117a275c6f90f1a 0x3e44bc445988b2)))) (q (q (q (w 0x17ee2bf8e2488bf 0x1ae238dc0851051 0x197a3c6c2e305be 0x149458e4bd38afe) (w 0x377e73987129937 0x269a3e7c7cf0bf9 0x2a8c2f149a78b5e 0x38362bf8df796b6)) (q (w 0x26d2605c7bf1815 0xf7c5504e298126 0x38ee56785769543 0x39aa720c45d13d1) (w 0x11547284e5d838a 0x30bc4db4e6b8a92 0x38244474c2f8462 0x54c17e83011c6a))) (q (q (w 0x39de33188789ce7 0x258273cc52b12c1 0x32641984e7b8fea 0x39f629585669933) (w 0x15aa73fc4790cb9 0x1541f3498b9316 0x6744d8827e9d03 0x265c52c85669363)) (q (w 0x3a160428a4e9d07 0x2e1a743c38b0845 0x2d7a744c11313f6 0xe4c3a84e8b8992) (w 0x3a3e0438a529d1b 0x294a748c4791789 0x10cc4194e93810a 0x262274aca81104e))))) (q (q (q (q (w 0x1b8438449898296 0x246274bcbfd08f2 0x1b1449a4e999986 0x2fc62958bf09d37) (w 0x370a74ec0930339 0x1f8473f4dc3801a 0x165435c4e7f96b6 0x3a860a287649d3f)) (q (w 0x582751c9f516bd 0x20ca752c00f001a 0x8045014ea7810a 0xfc40478d609407) (w 0x14845fe847d0912 0x28bc1dc844f0a3e 0x2d6c4ca8713163a 0x26226b0c14b0a5a))) (q (q (w 0x145c25849898a5a 0x26b458e8bef0f12 0x2c1248bea9d53 0x3ab621989989d57) (w 0x2c32757ce951331 0x2cec1634eb18992 0x3ad607c8cc29d67 0x257a75bc1ef058d)) (q (w 0x14ac41b4eb98a56 0x3af603181609d77 0x3afe44e8dc3066d 0x14fe29f853b0ec9) (w 0x32fa760c14917dd 0x2fba69bc2011a6e 0x2dd2761ccc3198e 0xd9c6c74ec58462)))) (q (q (q (w 0x3b1e118869c9b1f 0x3b262c7858b0d0d 0x106a765c7111c51 0x5443ad4ecd884a) (w 0x1aac1fc8c2a9d9f 0xfc42904c2b8d4e 0x14a45ad8995145e 0x27260af89c89da3)) (q (w 0x362a769c425016d 0x3c6ed4d8b800a 0x1c0b14ddb8012 0x1fd446f4163800a) (w 0x3b5e0ab88c89dab 0x9fa542ca8512b1 0x73c13f4a019402 0xdd45da4ed983a2))) (q (q (w 0x5744f04edb86e6 0x22c43214edd82be 0x1cfe39f82f29dbf 0x3b8629082070a3d) (w 0x3b8e24f84a70281 0x3b9648a85eb122d 0x34004800f0f49 0x24007879c9dcf)) (q (w 0x24144f14ee9801a 0x192775c8a31286 0x256a3a3c7470ffa 0xad41384eed8a56) (w 0x3bbe3318c9484e3 0xcc2778c2011bd5 0xaa41794ef381be 0x8c45cc4ef5865e))))))) (q (q (q (q (q (q (w 0x1a9623c86a49733 0x3bde0aa83e50a45 0x370a77cc2b51731 0x69c4314efb84b6) (w 0x3bfe1008d669dfb 0x170a577c52515dd 0x15fc6c34f0186c2 0x237c5e788609e07)) (q (w 0x66a782c8cd11b2 0x6044ac4f078292 0x2f6a784c95b12ae 0x209a5edc3df0296) (w 0x36944ac4f0b9c22 0x23ca786c94f12ae 0x3c3e47688f11b4a 0x275e29689d717f9))) (q (q (w 0x3c460d381ad1035 0x3c4e1b0835d1af9 0x3c560f7835d1a19 0x21da78bc1c306e1) (w 0x23cc4ac896117f2 0x1b34363895e97f3 0x23c411889569e33 0x7ac0f782a69e37)) (q (w 0x3c7e04988e29e3b 0x1d22790c093198d 0x319c47847498462 0x2f6e0d28bda98cf) (w 0x2cf24ebc43313ad 0x2ff44314f23834e 0x5246194f25936a 0x3ca62a0846a9e4f)))) (q (q (q (w 0x21aa795ce4d1051 0x52440d4f2d834a 0x3cbe664828f104a 0x2a0a798c1490d39) (w 0xd0c7364f338226 0x299c5bb4f358d8a 0x3cde0428c1c94cf 0x382279cc8691052)) (q (w 0xaa45524f3b869a 0x3cfe0d387f49e7b 0x3d064238e291085 0x3aa626a81031d51) (w 0x35f27a1ce931051 0xa6c14f8f4585fa 0xa6c6dd4f4786e2 0x3d260d681ab1032))) (q (q (w 0x20e27a5c98910ed 0x3ba27a6c1ab034e 0xe4c4a84ee9928a 0x211c27289189e9f) (w 0x275e04989d69ea3 0x9f42dd81cf196d 0x38a265bc28f0c86 0x13944794f53889e)) (q (w 0x3d447a08e291eab 0x20d427288189e83 0x159c2b48f51086a 0x113c37a8c889eaf) (w 0x3d666e18aa49913 0x3d7650f8f5b9b36 0x25827afc82d1bb5 0x3a0a7b0c85909ca))))) (q (q (q (q (w 0x3d544214f638ab6 0x3d9665e8a529eab 0x246a7b3c54110ed 0x6727b4c8670a82) (w 0x40c6d84f6b810a 0x159c2958d689edb 0x150443a4d698ad6 0x287475c4f6f92be)) (q (w 0x3d8275cc5671d76 0x24aa7abcf570a56 0x3ba27b8c85909aa 0x25827b9c29b054a) (w 0x3d5c6b44f679ece 0x3d5e0818f6a9ad3 0x66c58980851031 0x3dde70788289eeb))) (q (q (w 0x21527bcc9971d71 0x2ff2794c8391e52 0x3dee43c891b0126 0x21644958bdd10f1) (w 0x3d4421989769efb 0x3dfe2ad85670ad2 0x29647384f81932e 0x6b40d588189ce3)) (q (w 0x3e16772891a9f07 0x22b47c3cd431af9 0x245c0da89129f13 0x6d64238919104e) (w 0x1ab648d8ee50d59 0x24ac4948d850d55 0x85610a820a9f17 0x3e360cd8b151a59)))) (q (q (q (w 0x60c0c484a701e9 0x2d943178686894f 0x31a27c7c80d12fa 0x6ac7544f91837a) (w 0x3c060f78f009f27 0x366c19782fd1b85 0xd4450f81811e02 0x67479081989f2b)) (q (w 0x110c147872a9e43 0x6f47394f97810a 0x37962958de49ce7 0x39561af836f1ca9) (w 0x20d27ccc15711e9 0x13944bb89591f2e 0x2f327cdcf551ec2 0x55c4124bcd837a))) (q (q (w 0x3e760ce8199010a 0x3e727cfc3830a25 0x3e8e0d58fa18e22 0x156c7c48bcd1d05) (w 0x3a0c6ef8f549d07 0x6ac09382fd1f46 0x3182741c30501f2 0x156c7cd4c6186be)) (q (w 0x10cc7b74f9b824e 0x3c2e78588e29edf 0x24a47d1cd411a85 0x186455c4fa59256) (w 0xbec00380e10c2e 0x13947c44fa79776 0x2bd45614fa99afa 0x185c55f820e9587)))))) (q (q (q (q (q (w 0x156c1378fa51f4e 0x49c7c98e83060a 0x2144da88f0957f 0x159c2b58ebb0886) (w 0x3d8c5e68711132e 0x3ea47d284c10992 0x2eec17d82bf01c2 0x3e4c74183050ab6)) (q (w 0xafe55f81270356 0x35044938e1f1245 0x350c4af4af59252 0x15ac2198f689c3f) (w 0x387c7b34f638ace 0x2f427b1c5671ec6 0x2b0c57a4bd18126 0x187410780070066))) (q (q (w 0xc142ad826f057e 0x2afc0938f931d06 0xafc7cd8eae857f 0x2b0e0d58305157e) (w 0x3dfc7b184e51ecd 0xbf47d48bcd132e 0x2afc09381ab060a 0x2572561c6231586)) (q (w 0x258441a89591f2e 0x110c6804e8391e6 0x3a0c70f89991326 0xafc0d583051f36) (w 0x15046b74e83957e 0x25f44c9868f1cee 0x8c44ad4eaf901a 0x3abc70f4f9791ea)))) (q (q (q (w 0x2562757c5671ece 0x33c40a48f6714ba 0x3d547b084e512ee 0x3ea45e689971d5e) (w 0xafc5618e8305fa 0x49c2ad8305157e 0x330c48b42bf8356 0x2a142fd895c957f)) (q (w 0x2b0e4b0895312b2 0x22a45dd803313f9 0xafa4fec4c1098a 0x265c6b442bf8602) (w 0x330c55589929777 0xc140d580f91d32 0x3d9c5e688349d07 0x24644cc8b1d086a))) (q (q (w 0x32f45e68f689ecf 0xccc0a1819b0126 0x1094373865104c2 0x3d9c2e48b1d135a) (w 0x3ea464e829d069a 0x156c74182fd1f4a 0xc147c981ab024e 0xafe30c82bf0c2e)) (q (w 0x242c04984331315 0xaf46c6498b924e 0x327669985aa857b 0x2eec5e689971ec5) (w 0x6ac18282fd1f52 0x37124cbc2bf024e 0x18325ddcee91d5a 0x387c4ae4d339942))))) (q (q (q (q (w 0x265e31189969b1b 0xbf47d48bcd1d5d 0x3ae418289ad1396 0xafc4cb89ad1396) (w 0x1d6a15fc3010356 0x107c20e83f100aa 0x3fc0cd84c50716 0x3a6404980f901f6)) (q (w 0x137426481ab1ea2 0x49c2ad8d4109c6 0x13944a388a7120e 0x1b9c3bb8619132f) (w 0x3a0e15f8305135a 0x3dfa6f2cde51ec1 0x1074515879f0a56 0x379407c84c50716))) (q (q (w 0x25747a880930866 0x156c1828f611a82 0x139426481ab024e 0x13126f2ce83057e) (w 0x188c6f24e99874a 0x190421c87289bcb 0x177c13b82730b4a 0x2562757c57f0bd6)) (q (w 0x23c7578eb98c3e 0x25744a380f914a6 0x2d6c551898d0fa6 0x3abe207880d0f62) (w 0xaa432f857f1d71 0x131423783a715c2 0x1f844cb8eaf0982 0x26b45ad86e70eee)))) (q (q (q (w 0xc147b08d4112e6 0x156c1378e831bca 0x137426481ab024e 0x3e4c15f84e509c6) (w 0x22740048ae0857f 0x3400481d6932f 0x29ae4c68a6a83af 0x1bf401d81df01d5)) (q (w 0x304223877f0dde 0x4bc1de849502ce 0x294c042808f0262 0x18ac07c8cc317de) (w 0x3064d6870307ee 0x60478089f3132d 0x149406082fd0602 0x9bc30b8b1d1332))) (q (q (w 0x3e52060c1ab057e 0x55c60641678602 0x85c6378806877b 0x1be41bd87b90fd2) (w 0x1ec42f185df07ea 0x2d6c4068aa30fc2 0x2a1430b89730afe 0x1324315869b04de)) (q (w 0x251c483855b1a82 0x59c0c0861512b2 0x30426e84e309ca 0x2f42060c2bf024e) (w 0x55c78f449587be 0x9ea377c19d0332 0x281438f827f042a 0x15ac1f187a70db6)))))))) (q (q (q (q (q (q (q (w 0x8c4049843317a2 0x249448580fb01fe 0x23e4493898b11ca 0x343210ac1ab111a) (w 0x262443845a78b4e 0x1c7e1b089648dfb 0x24644ae89d710ed 0x131c1e185128f4f)) (q (w 0x16bc53544c78982 0x12e625c8c9c8a27 0x3e40d587110ddd 0x3ab448546ef8c46) (w 0x126435f47b9924e 0x120c0f7835d0c1e 0x38467982c91942 0x3ba424a8dbc8593))) (q (q (w 0x326c35d44959b8a 0xb2417d85a90cee 0xb261b0861d0ab6 0xd841648d030981) (w 0xbf41828301092a 0x49c2ad82e9042a 0x16640608f930356 0x188c37782bf0c3a)) (q (w 0x24c4c88f40842b 0x3d444ac84331ea2 0x49c2ad830512ee 0x188c272861d0356) (w 0x1c7a10ac0c1042a 0xb261b086030b0a 0x29ac04985af1225 0x2f343d38f251356)))) (q (q (q (w 0x266458e86e71d2a 0xc141808bbb135a 0x1ddc3b6449585fa 0x330c21989ad01f2) (w 0x25dc6a08f510126 0x125418284c90ab6 0x85406081ab024e 0x80c29d8728892b)) (q (w 0x39cc2d0859f10d2 0x10e469a88290c5e 0x10fc55187b10886 0x20344cc8b1d0afe) (w 0x249c472892516b6 0x2d0a29dc91f1246 0x3e45f78a53011e 0x1fac403846f0982))) (q (q (w 0x178c1fa87630eca 0x15fc55187e11a6a 0x251c542895916b6 0x3d544b98907114e) (w 0x19e22d4c61f1a82 0x1aec377c6771b12 0x1e9e0de81868edb 0x3d2c4d585130df9)) (q (w 0xd8c3d346fd963a 0x3e840a180e30dfa 0x26b43818bef025e 0x38e0d58b1d0a4a) (w 0x21ba37ec5250d75 0x3b2444a88ff1ac2 0xd8c1b08f13132e 0x38c07c86ef0dfa))))) (q (q (q (q (w 0x14ec4c68b1d0fe2 0x103c13781ab0c3e 0x38e182830105fa 0x137427184e50b51) (w 0x125418280e30992 0x49c2ad826f042a 0xafc34d8f930356 0x2b1435d40e38182)) (q (w 0x36bc3dc82158dde 0x9841978a2305ee 0xc144ff8ce50c16 0x187415e8351143e) (w 0x36bc260449584de 0x9841978a2305ee 0xc144ff8ce51a82 0xaf424a84c90a77))) (q (q (w 0xd442ad826f0c3a 0xbf41808f5a892b 0x287c13786291916 0x49c24a830506a2) (w 0x38c0608f930356 0x144c4944495857e 0x36bc10a8923124e 0x9841978a2305ee)) (q (w 0xc144ff8ce50c16 0xd4450f861f057a 0x14ea2d4c26f0c46 0x16a4264861f057a) (w 0x3040718351092a 0x156c1378f93057e 0x3e3c2b240c1824e 0x376a071c9ad1396)))) (q (q (q (w 0xafe0d6882d0612 0x3dda24ac267054d 0x214387453b960e 0x1bf61188f308b53) (w 0x2062387cedf0c81 0x1e9e06088431bc6 0x3c1a107c033041d 0x17ac69047b9810a)) (q (w 0x1fa641b88311066 0x25964ab8d9d1975 0x25444aa8e13129d 0x36ec5e687a69313) (w 0x304181830105fa 0x262e1a18db88f4f 0x211441d884d1ac1 0x3043d388391e9a))) (q (q (w 0xc1442b47a78606 0x10724c8c3030182 0xe2c1d28847086a 0x13243bb80f9098a) (w 0x350c73289ad14a6 0x156c40c80850cc6 0x30442c89910cfe 0x2f346b088389357)) (q (w 0x211441d884d1356 0x30417e83011b76 0x19642bf88529357 0x13040a1846f18fe) (w 0x1b9c52980f90336 0x275e5ad87e1135a 0x2154562c619108d 0x1a244eb89750126)))))) (q (q (q (q (q (w 0x263473284c90fe2 0x26ac42886631a86 0x264433f87a70ab6 0xbf41808dbb10b2) (w 0x198c44349758182 0xc045e68dba9323 0x3d340d6881905fa 0x9ea4bac0c112ea)) (q (w 0x21bc77349ab937a 0x275e4cd8ac0937b 0x2c124bac30312e9 0x21542f4828f0886) (w 0xc141a8816719ca 0xc0c4ba87a705fa 0x3d346b041678182 0x59c40c8bcd1072))) (q (q (w 0x36ec426883b108a 0x30417e83030602 0x215426a89268183 0x1e9e6a5892482cf) (w 0x25d641c84d510d1 0x23cc4b0869110ed 0x224e1af889295c3 0x2c1641a80891231)) (q (w 0x3dca565c3ff1595 0x24f466b4b43853e 0x30360c08f0097a3 0x2a2a164c1ef0591) (w 0x1b246904a8b8d8e 0x324e1c08c9298df 0x35c22e1c1ef0b85 0x7443904c9b892e)))) (q (q (q (w 0x17e62c685f88e43 0x38b264ec1d31c45 0x16343e74ca1836e 0x260e36589828f9f) (w 0x2fc2573c1d315cd 0x6a46444bf18d8e 0x82636582089913 0x5ca387c6c30e1d)) (q (w 0xe046a74173835e 0x2d563658b5499af 0x2f9a649c3c91925 0x10043284be78d8a) (w 0x25944a84cf3880e 0xc1c47c496592ba 0x367456c4d0386e6 0x2b6642a895d124e))) (q (q (w 0x3d62690c2611b85 0x96c1244d4b913a 0xdb474f89969a9f 0xbf4377c6ef0602) (w 0x17ac4994d61981a 0x24346e58b629ae3 0x190c3b78cbe96c7 0x30458d89388edf)) (q (w 0x2c6c1818d409637 0x243258dc0c1126e 0x309a6c4c0930c32 0x206c41c8c27810a) (w 0x31dc0b686a89bb7 0x52c6ed4de38bd6 0x3796389844f1eea 0x3794711cd431255))))) (q (q (q (q (w 0x215c61389289c5b 0x38b67168c27906a 0x136441c8f371031 0x10f47508f769d07) (w 0x3d0c644844f01fe 0x139c042828f0e26 0x21a4414892709be 0x2124446891f11f2)) (q (w 0x38b66138e2d1d06 0x71c6f2cde51e71 0x68458d81c10392 0x212c0dc8a4a9637) (w 0x684529819b0206 0x3602741c9ad0dce 0x70c6a0884b0206 0x1e2474180851056))) (q (q (w 0x3606060891d135a 0x3a0e51183011a41 0x3a7e1a88ce5143e 0x5246388e931049) (w 0x1b9c29d8f751bb6 0x50c741453b935a 0x287c4d686e71eea 0xbf467282fd06a2)) (q (w 0x2c6c0d08f3906a2 0x36040e381c90382 0x7040e481c70a76 0x14ee18281a11b02) (w 0x31ba58dc1031679 0x11924d2c5eb134a 0xc0461d8d8185fa 0x15ec5d8850e9bb7)))) (q (q (q (w 0x3a4e68b8d429d07 0xdc419c8ea19b72 0x187c1f54eaf850a 0x34e44724eb995a6) (w 0x34e45d388389dbf 0x36e25d3c66309b2 0x38d44348ee78a6e 0x3c0619c892b1252)) (q (w 0x300a798c53710c5 0x3ce66cf88f308f2 0x35f444784d91325 0x25827a0cdbb13be) (w 0x3a0a79cc8771e72 0x3d0e2bd8651079e 0x212c0818df91359 0x36b26fcc91d1a82))) (q (q (w 0x350c6b742c38586 0x6a46134dad94d6 0x2162613c83510ae 0x36146808d43186a) (w 0xb0c25381431326 0x15e45d884c90ab2 0x1b9c17e8afb0af6 0x6a44184c35935a)) (q (w 0x3df45f38f4b90a6 0x345471684670c3e 0x3dd27a8c42515f6 0x272441e80110352) (w 0x15da7aac15f0286 0x8ea733c5491cce 0x15c2ec871d0e46 0x9ec13e85210416))))))) (q (q (q (q (q (q (w 0x27b45808cbd0a4a 0x3d540098e670712 0x3d4416184a70286 0x190c32085bb0b5e) (w 0x96c6138c35084a 0xa9c0f8824f04ca 0x2bec18c82e904de 0xdc414282fd0602)) (q (w 0x25fc5ad8a2f0fa6 0x2b644d686e70d82 0x3046fc898d0fe2 0x3db444740138a76) (w 0x4c14d8dbb1afa 0xc041b8880d13ea 0x206a009c53b05fa 0x14dc41c820b8352))) (q (q (w 0x3df46138e2d1b72 0x26f2391c9ad0dce 0xc046dd888f17ba 0x1b9c1a6834f0696) (w 0x36e2009c9ad0026 0x2bee49b893914b2 0x21461ac1a517f9 0x4a716c83710f2)) (q (w 0x109438740138606 0xcf42bd88451076 0x132469c84d9099a 0x2c9219ecd431d42) (w 0x20dc42c88f50206 0x6a4708433d867a 0x212441488e51c23 0x3d0414d8c27067a)))) (q (q (q (w 0xc0417e828515b2 0x37e4009853b06e2 0x26343f887d30182 0x3d0219ec9ad0dce) (w 0xd6c1af8f518602 0x1c8e19e83390e46 0xed442d8b0910cd 0x2dcc29180c7003e)) (q (w 0x11e45af83070a6e 0x15dc287848702ae 0x3b2434385251e62 0x2e9c6dc866308a6) (w 0x1fc468a8f7d1d06 0x28bc40689f5131a 0xce44d686e716b6 0xd6c7b68dba8a1f))) (q (q (w 0x20344fa850f174f 0x2f347508f7c8a1f 0xce44d686e70a1e 0xd6c1af8d7c8a1f) (w 0xc04780850f1e72 0x4c29d833d0e46 0x4e18180c11bf2 0x21d219ec1a310f1)) (q (w 0x1364447450f8346 0x35f2391cf891b76 0x2cf26fcc34d0696 0xd6c6be4e838346) (w 0x15ea750c877179a 0x3e8c49c4f019672 0x1c8c6be4f55926e 0xdc414e872385fa))))) (q (q (q (q (w 0x68c1054f598602 0x2cfe6f2820b967e 0xc0459f8ba71c69 0x309c00982a504c6) (w 0x3d6440689f5054a 0x2cfa5d3c53b0026 0x224c1358f4308c2 0x3d645d38ae31ea2)) (q (w 0x4c29d80c11eaa 0x2cfe2808c808027 0xc0c0094ba78aee 0x366c5524013860a) (w 0x33946db86031a42 0x16bc18d4c27943e 0x24cc333897f0b76 0xb2473286c114d6))) (q (q (w 0x239c2328d41049e 0x24dc448892d126a 0x1aec2a789bc8637 0x264c373866117ba) (w 0x223c6dd84d9135a 0x19dc35d4de59afa 0x19e42d34f438aee 0x37941648f558a8e)) (q (w 0xc0c142831b1e86 0xdc461382e90182 0x4c29d82fd0602 0x15c0e8875a8637) (w 0x3f4083869d0a6a 0x534681866f0a46 0x27d426c84791b62 0x19945ad8a2f101a)))) (q (q (q (w 0x29ac4c9858b0b72 0x36ec66c89bd09b2 0xd8c789874f1dd2 0xc6c19c835106c2) (w 0x4c17e83010606 0x3d746018cd881fb 0x14942a789bd08f2 0x25bc06084651e86)) (q (w 0x36f2083c2fd0602 0x185466c89bd0dfa 0x41c19c835106c6 0x3f44b78301111e) (w 0xc1429d801305fa 0x3f62f58c6e8027 0x20644288d95108d 0xc6e21b8cbe820f))) (q (q (w 0x29aa29dc4370e55 0x8a37ecd3f12e2 0x214a011c57b155e 0x2152395c92509b2) (w 0xa540174107820e 0x2abe312802e8e9f 0x24744998b631261 0x65e0a5819696c7)) (q (w 0x24da601cdad1c3d 0x6847bc4c279cf6 0x38544984c6f9a82 0x239a681c939126a) (w 0x24e2472c8e509a6 0x6f47384d959a86 0x35040d08d9518de 0xc0c6a08c270606)))))) (q (q (q (q (q (w 0xc15d4c278342 0x248c26c88508007 0x136433188588577 0xaec2d786891b0a) (w 0x26343f88ad91b5a 0x31be61381c715b3 0x294c11e807f1b31 0x215c081836f0e46)) (q (w 0x4c0178c6f1252 0x309c0e383010342 0x1f5e26c87d68e47 0x26264aa83431311) (w 0x249c42a8cc91625 0x21dc0818ec09627 0x2b64494885711e6 0x71c0e081a10e46))) (q (q (w 0x35dc42c4723984e 0x2fb442f4ad99072 0x22dc41f88c5118e 0x7040e387230c4a) (w 0x2eea391c013184e 0x24a25ddc4650c4e 0x26146ee4bed9e72 0x1364354880312fa)) (q (w 0x22b47748dbb0bd6 0xd346de888f13be 0x2e3a401c3390696 0x20e459e857f095a) (w 0xdb439144ad89b2 0x3e22391c0130c9a 0x3504149829505fa 0xd341808f88984f)))) (q (q (q (w 0x35046138ae306e2 0x4c391802f0606 0xa5417e8f40984f 0x3cb44154c6f8526) (w 0x3d347384d859e22 0x2bd479c8d411a06 0x31ba57ac3030c4a 0xc0c7a84d038606)) (q (w 0x2b8c1b8835f1b2b 0xbc6138af51a06 0x223a57ac7230026 0x28646dd8ee90fae) (w 0xbf46bf8d7b1b7a 0xa4c14a82850c42 0x309e009802e8faf 0xc0c01786250fad))) (q (q (w 0x188440147d78026 0xc046b58d7d0c4a 0x2b8c1b8834d0606 0x1f5e39180130fae) (w 0xc0c0098c6f005d 0x34e426c8ad89007 0x15dc292880b1f16 0x2fb419c8c030992)) (q (w 0x1f5c57a8d9506be 0x200c181837115c6 0x4c01786250e46 0x21c2391c0130c9a) (w 0x26645ae899b037a 0x214458d88708faf 0x21da401c92311da 0x24a442b88f31636))))) (q (q (q (q (w 0x25543eb893095eb 0x3cac43447d78342 0x24e4269892a9637 0x28261af8a0897db) (w 0x24dc49c89a51265 0x2e0a637c9351262 0x190c33184251a22 0x143c42a4d038b5e)) (q (w 0x340c19e88588a1f 0xb3c4504d038a1e 0x228c482896512a2 0x3c343538be70be2) (w 0x93c3318db90d12 0x2df471382a71c5a 0x345468284870932 0x15ec2bb84250a4a))) (q (q (w 0x1ff43f086e70992 0x2d6c4d68c030fe2 0x31bc391836f131a 0x344618082850182) (w 0x3d1c41a81af1e6d 0xdac688885710ee 0x26944604d1186de 0x230c46288c7117e)) (q (w 0x25145ff8940917f 0x321c1c48d97129a 0x15ec2bb85250a92 0x3d467d49a595f2) (w 0x252412d83890586 0x13b42798c031f12 0xbf418089a50992 0x3046888c6f069e)))) (q (q (q (w 0x1c8c142836f117e 0x24e47098932917f 0x25c44434d11926a 0x24d4443c9390cc6) (w 0x2146f1819a9a73 0x1a0c4a7882f10e2 0x1ff43f88b4d0b5e 0x1a0e4d686e7131a)) (q (w 0x35ae2d080210e51 0x330421e8d7b971e 0x15fc27384df0c86 0x255442c8d6f106e) (w 0x1f4c341894b12b6 0x10f640687b1131a 0x21464a881f14a5 0x255c4a888330afe))) (q (q (w 0x34046d246839b3a 0x1a0c21e828f105e 0x263460187f10992 0x12a469c81c10392) (w 0x20d269cc1a10182 0x7040e488771e6e 0x68469c89371b2b 0x302269cc0c10e46)) (q (w 0x3ba44568dbd13be 0xdc419c834d0602 0xbc45f8d3915c6 0x30260d1886a917f) (w 0x24da69ccc9b0905 0x300a443c935110e 0x26343e981070252 0x37960d48834820f))))))))) (q (q (q (q (q (q (q (q (w 0x66c0cf810710ae 0x32f41538c7f0286 0x41e4d686e7050a 0x8a42f3800d07d5) (w 0x16bc13d8613127a 0x1324344809315f2 0xa6c60189df1b8a 0x25fc0838f471686)) (q (w 0x160c4c686c10fe2 0x221c142830105fa 0x22fc30f836f06d6 0x16bc49e41078182) (w 0x35f44ef89970d12 0x50c07c8c7f1dd2 0x1fc4373819b033a 0x72465e898d135a))) (q (q (w 0x160e06088870342 0x179e6dc85250aed 0x3e2445686138992 0xdc419c834d1bf2) (w 0xc0408388870b06 0x22fc30f80c105fa 0xa3c4174107805e 0x34cc136458392a2)) (q (w 0x2bfc197817705ee 0x8f41b881cb0586 0x36f407e8ee882ef 0xa4c14a828517a2) (w 0x1a242d78ddc81fb 0x211a136cee913be 0x13940de809f1e52 0x1e7c391888702ee)))) (q (q (q (w 0x68411e8d991806 0xc04136834d06e2 0x1f4c17e80fd0fe2 0x28a04fc107131a) (w 0xcbc03182f717c6 0x8f41a6862715fe 0xdc46cc809f0392 0x13243e9872301fa)) (q (w 0x9b411e834d1806 0x26343f882fd0602 0xe2c60a409f820e 0x15fc2cf819d02ef) (w 0x25546b781a100fe 0xdc46cc895f12b6 0xd3411e809f0526 0x1c8c60184c904da))) (q (q (w 0x1fc4389844f020e 0xbf440687b1131a 0x3fc36b409f8602 0x1c940cd819d018a) (w 0x68402b823700fe 0xdc459985df1b32 0x15fc2f5824f047a 0x25646bf8d7d1bf2)) (q (w 0x25844ae895310ae 0xc0404f88a7120e 0x2d6c2278aa305fa 0x41c13783190e26) (w 0x27e18181070c42 0x28647748e4901f9 0x3f6149829504de 0x21c2083c9730fad))))) (q (q (q (q (w 0x1a0a11bc8ed1312 0xa6c11b8d03087a 0x1ff4264826d134a 0x263460187d30fe2) (w 0x3f401780c118de 0xbf404f87230952 0xdbc14283010606 0x3f46bf8ac281fb)) (q (w 0x7ec4f140fd813e 0x7044d241fb8bda 0x131407c8e82887b 0x2e3c21e838b1cee) (w 0x23d47b0857f110e 0x1a244c8895b10b2 0x113c18187230b5e 0x1ec44c687f10e26))) (q (q (w 0x27c60184c9101a 0x25cc21e82368d07 0x8de264898d0ffa 0x21d42f8854516c9) (w 0x137c157843d1142 0x259447889770d12 0x257c6ce895710aa 0x8dc34188a3120a)) (q (w 0x1f84264826d049e 0x26345ad8c030fe2 0xc0c17e809f0e46 0x124c6d442378602) (w 0xd0c3f786a907e6 0x70470e8936887b 0x2f341b888350342 0x16c421e887706be)))) (q (q (q (w 0x251c48388a70b66 0x1e7c127857f0bd6 0x379c54d898d0ffa 0x124e3138918887b) (w 0x10f461e859f0822 0x15fc4ce8a9b0bba 0x2b0c6be8de70bd6 0x25744a988f312b2)) (q (w 0xc0407e823712c2 0x3aea07ec09f05fa 0x33c443542378886 0x13942218818887b) (w 0x41e0e081068be3 0x20ca341c34315f5 0x21d236bccc91772 0x1c9643a83431dce))) (q (q (w 0x1f5e33189a11e1d 0x16bc5288e0f105d 0x221c0e486630d12 0x1c4c22781a10182) (w 0xba3f7c98d0fe2 0x3f43f788bf8c42 0x1c9447847ef813e 0x18ea392c09f0fde)) (q (w 0x25a434486430cda 0x21c2336c5af12ce 0x2b64273866d1316 0x15ec2bb84250a4a) (w 0x132418180c1110e 0x26343fe87f11806 0x1f5c6f3899d0fb2 0x3f445f809f0e4a)))))) (q (q (q (q (q (w 0x1fbe2928db88cdb 0x25dc43a85770686 0x1f5c60184c90cda 0x19b6392809f0606) (w 0x5245dc861f1235 0x1c960d081c9106e 0x3a0c0cd80fb0e95 0xa3419e81e10292)) (q (w 0x252c48488ab005e 0x190c31088f510f2 0x199c392857b084a 0x3d8422786891272) (w 0x1c4c3e987f10992 0x2164127898d1b5a 0x35bc47a8879115a 0x3f404f866d12be))) (q (q (w 0x3f6180830305fa 0x19b60d081c90dad 0x26342d787f11699 0x36ea083c1b9020e) (w 0xbc6d684e51412 0x321c1c446d78182 0x15dc136854903e2 0x13243f88af90af6)) (q (w 0x1b5c6d6898d110e 0xbf439180fd020e 0x264a083c3010606 0x1b5e18181c112ee) (w 0x2142bd84251911 0x300c38989350992 0xdc401782850182 0x2f3441986d71412)))) (q (q (q (w 0xc04774885506be 0x41c6ce82fd0606 0x2ebc1b8410781fa 0xd7c44381c10af6) (w 0x1a3c13684c91ec2 0x1fc417e83030602 0x257c6b7898d0fa6 0x2b8207ec0fd020e)) (q (w 0x26343fe87130dd2 0x27c5ad8107945e 0x387441a426d81fa 0x6840e081bd126e) (w 0x20d4708802e8d1f 0x35f442b8bcd1412 0x1a3c17e83030602 0x2634227879f04da))) (q (q (w 0x27c479895d0e26 0x1b7a04fc0fd12c2 0x1d944dc8d11068a 0x137c2a287d30ffa) (w 0x93c5ff898d09ce 0x11942f586631a86 0x24b447d88911096 0x206a07ec93310d6)) (q (w 0x9b64188d011bc6 0xa3c13d82290665 0x1ff40cd814304da 0x1c4c4c68a05089e) (w 0x3f40e48545997a 0xbf431181a10182 0x1a3e1b683010606 0x3ec07f8147196d))))) (q (q (q (q (w 0x30cc21b8a050fa6 0x20dc389898d14a6 0x246c42c81c90126 0x1a3c49c890910f2) (w 0xba4181802f0182 0x187431181a10b32 0x33345dc468f813e 0x7244198713089e)) (q (w 0x245c46180c1126a 0x27c31181a10d1e 0x3442347c09f0c4a 0x21ac47383431016) (w 0x1a0c47346d79272 0x214a341c93910d6 0x382c6a180af0256 0x3cbc663826d086e))) (q (q (w 0x113c37a87fd0336 0x2be65e8713131a 0x3d92095c28f0a75 0x3c9c41b40af815e) (w 0x2bc47a88791236 0x72430e80af8c46 0xbc06083030d06 0x189434781a1013e)) (q (w 0x16a4419426d813e 0x30449a81c91992 0x9b431281a1005e 0x1512136c09f0d1e) (w 0x184c7c4453b86d6 0x14ec1b88339069a 0x119a07ec20b01fa 0x3e457c857b1376)))) (q (q (q (w 0x24d46c68abf0992 0x246c5ed88368a77 0x14ec07e895b10f2 0xc0418182fd0416) (w 0x1874311802f0182 0x3f6391809f04da 0x15dc2928bff1159 0x277c6de84650992)) (q (w 0x3f479d8f891dd2 0x27c30e802f0182 0x3f618082fd04da 0x188c10580af0a75) (w 0x5240498c2e815f 0x36f46e28cd90686 0x1516142829b137a 0x115c68d8acd15d1))) (q (q (w 0xbe425c85e68b53 0x9a40f880230b52 0x15141b8833906d2 0xbc180830305fa) (w 0x1a7217cc1dd0c46 0x22b40a4829b17e6 0xbe447a88791f2e 0x9b404f86d7015e)) (q (w 0x1c8c180830305fa 0x2be07e802f0182 0x2ba07ec1a31d95 0x27c312809f0c3a) (w 0x20ac4b18e0a815f 0x9b6499890d126a 0x6f401780c11272 0x382c41542f98382))))))) (q (q (q (q (q (q (w 0x12e6499890d126a 0x222c3dd8e0b0f39 0x399c2418b570022 0x6a461944b98972) (w 0x12e448d8859106e 0xb0c253814302be 0xc0c153826504b6 0xdc4142830105fa)) (q (w 0x187417c802f0182 0x13244d242c3869e 0xb0c5e68f8908ca 0xbf4180802f0182) (w 0x1c8c30e862305f2 0x56a161c0af013e 0x8bc115831f0b76 0x26dc13d819b0d12))) (q (q (w 0x1fc43f080ff01f6 0x2d6c5298a05089e 0x56e3318713131a 0x212c4158963010a) (w 0x24b447d8891126a 0x6f40dc88e71272 0x27c2cc81a10382 0xb0c01780c1015e)) (q (w 0x209470588e285f3 0x56c429431f91de 0x372444f8903127e 0x56c6e48f4a82b7) (w 0x56e7578cbd063e 0x215441981a90a75 0x3040ad826c863f 0xa3c6e4415b805e)))) (q (q (q (w 0x56c4ad88f5106e 0x16643118cbd063e 0xc0c01787230182 0x187404f82c305f2) (w 0x4a40cf415b813e 0x1c4c049844f1c52 0x188c4c981571b8a 0xc0c66c89df1b76)) (q (w 0xc040ad8bcd05fa 0xb0c01780af013e 0x4a61428dd8815f 0x2be0578625013d) (w 0x2b40b581690da5 0x1f7c22786f51772 0x20d414784371582 0x7040e48877197a))) (q (q (w 0x2bfa056c9190342 0x113c12d8bb90286 0x37e43ef81a906e2 0xc0456088571afa) (w 0xa3c21b82fd0606 0x18744ac80ad106a 0x56e48c88c512ba 0x56c7a383011bf1)) (q (w 0x18744ac8623015a 0x1c22056c8c512ba 0x524042819b020e 0x7040e48877106a) (w 0x24dc05688f30342 0x27c4b088c50182 0x16a42bc4107815e 0x2974721852501f2))))) (q (q (q (q (w 0x3d1c19c8ea10292 0x2464049812b106a 0x25244ac8a850c46 0x23cc18088c512ba) (w 0x41c30e8961015a 0x27c46280c1126e 0x27c31280af0e46 0x231c0608938813f)) (q (w 0x11bc608865c815b 0x198c6a184c90982 0x294c0cd80f90286 0xdb430c8cbd015f) (w 0x1f844d686e70342 0x27c391802f16b6 0xbc4d686e71c5a 0x1b9c3f080ae820f))) (q (q (w 0x20ac4d68b5b010a 0xd3c056802f0182 0x68439181070382 0x243475a84c0815f) (w 0x11bc6a186190992 0x198c2bf87e10cb2 0x304498893316b6 0x2bc0e480ad005e)) (q (w 0x27c39186150342 0x274c2378b7c815f 0x13242bf8c951386 0x3e246de89df1bba) (w 0x19340608ddb05fa 0x185405783011876 0x2282057c09f0e46 0x350c344884b09be)))) (q (q (q (w 0x178c1fa82af0606 0x8c469a85f30cb6 0x224449986630afe 0x239c056893111f6) (w 0x2a8c4c687f10182 0x2b60178b5b0fc2 0x27f2083c6191e41 0x350c264810701f2)) (q (w 0x56e01789ad0dce 0x5a60d080ad0382 0x23d443c87b9106d 0x2b40e081c902d2) (w 0x68401789ad0dce 0x2bc391809f0c2a 0x68c6c4819a815b 0x36020b4c8e70292))) (q (q (w 0x212c0b4886b1126 0x3044d683030dce 0x56a0b4c09f0602 0x1fbc2bc415b8416) (w 0x56c63484610672 0x1c8c0b4809f0606 0x56e057802f015a 0x66c04986191235)) (q (w 0x21e442c8149067a 0x26b4373815b11ea 0x2bc0178303013e 0x2df42a48c0482b7) (w 0x13244e189d30aee 0xbf401781691f12 0x56c4498723015e 0x2b604f80ad0602)))))) (q (q (q (q (q (w 0x30449b81a11b29 0xc0461d8f44815f 0x2b844498f4482b7 0x1c4c3fe87990dd2) (w 0xc040ad898d135a 0x27c05688c5015e 0x21e2056c09f0c2e 0x35da057c8f51e0e)) (q (w 0x186448c415b8a6e 0x27c30d80ac82d3 0xbdc6d78214813f 0x7a43058d21154a) (w 0xaf474f89ff19ca 0x3d72056c351143e 0x2b416482fd0602 0x5ae04f8351184e))) (q (q (w 0xc042e182fd1eb9 0x5ae04f816b06a2 0xd446db828114a9 0x222c2d787a2842b) (w 0x1e743c087a913c2 0x28ac6ff892884db 0x15ac330879f1306 0x5e40da8e950d76)) (q (w 0x9b404d81cb16c6 0x1fc6e081a11a82 0x7040b0409b80c6 0x366403186270136) (w 0x3a7c2f48d211b82 0xc0c1808ce51eba 0xd4450f836f05fa 0x2ada04dc16b013e)))) (q (q (q (w 0x2a946cc82f71b5e 0xc046728e9f1a42 0x287c313821505fa 0x36da0b0c62106a2) (w 0x58404d837105fa 0x27c0b5862106a2 0x2a5a04dc16b0c36 0x119449989b70536)) (q (w 0x3d0a0b0c28511ce 0x1c4c50281611eaa 0xdbc17e830106d6 0x26c01780c1013e) (w 0x168433381fa82d7 0x1a2426f84e71a6a 0x93c4b885130afe 0x23ec448884b1266))) (q (q (w 0x24d44988937125a 0x2d6c55188e708ca 0x6d640687b112fa 0x16342f684170e51) (w 0x137c273819b01fe 0x3a0c69a8b8f0bc6 0x8c42bf85130292 0x37746be8dbb137a)) (q (w 0x1b9c66c8ee91b7a 0x1ec45ad8aa3135a 0x10842ba41fb901a 0x19e424d8547097a) (w 0xe844f442158cee 0x85435d856f04db 0x7040fd81f10c52 0xbf41818301036a))))) (q (q (q (q (w 0x4c25480c1013e 0xdb40d0809b005e 0x26f40d181fa836b 0xd8418183011b76) (w 0x6d41b882fd06c6 0x4c254809f02d6 0x3b0a0b5c09b005e 0x1bbc23280f90382)) (q (w 0x3040d082fd0602 0x4c0b5861f0592 0x6d604f809b005e 0x16bc3e987f1154d) (w 0x3ba46ee8d7d131a 0xdc417e82850602 0x27c0b582c9036a 0x371407e89bc836b))) (q (q (w 0xc0466c80fd9b76 0x6d41b1835d0606 0x27c0b582c90c3e 0x26f20b5c09b005e) (w 0x82c14d8dbb0346 0x35f42698464836b 0x144c40141fb911e 0x20ba10acb1315ea)) (q (w 0x272c37e8513143a 0x3baa140cd41135a 0x29e433389990876 0x24d441985b50b6e) (w 0x3994535828112a2 0xa066a0880d12fa 0x257449b8a1d1069 0x93c10a81bd0502)))) (q (q (q (w 0x1b9c0d08d411776 0xe6a140c9ad1396 0x3fc07d808118ca 0x26d42738b8f1866) (w 0x21242bf8b07167a 0x25a425688691052 0x16bc76f872b12ce 0x2c4c57a8803042a)) (q (w 0xc0414081c10392 0x1b9c3d882fd0606 0x5ac04d89ad101a 0x8560b586210342) (w 0x257449384d31269 0x65e0cb8db08503 0x35f2161c8e511e5 0xc047748ddd0a26))) (q (q (w 0xc0c6dd42f99416 0x377428984d9063f 0xc04774888f1afa 0x27c10a82fd1416) (w 0x144c498421582d6 0x15fc3328d7a8843 0x37746de85af130a 0x226c48089e2894f)) (q (w 0x144c2dd86670cca 0x129c1278a6b1326 0x26641fb8433087e 0x25f47648421163a) (w 0x21da210c80d0f62 0x287441a81bd0a5a 0x272c0d08937163a 0xbf421044a7935a)))))))) (q (q (q (q (q (q (w 0x68425383010952 0x199c4504421842a 0x93c535899314f2 0x129c17e8ee8894f) (w 0x2c744cc87f107ee 0x25744a88935131a 0xc0421088a3120a 0x10860d0816b0c42)) (q (w 0x5ac21082fd05f1 0xc0c42142f9813e 0x15fc07c8c748843 0x132421e8853167a) (w 0x3e47478728887b 0x840ed84c507e6 0x16842f888190716 0x10f42bf81bd0b3e))) (q (q (w 0x16bc1818853109a 0x13940d084c90952 0x26b437384e109b6 0x20343d88b5b1546) (w 0x266c5c8887083b7 0x76c4b981c30372 0x68417c84e50842 0x26c0b582150c42)) (q (w 0xe2c22f84c483b7 0x203437387b10b3e 0x24cc4b8857f135a 0x13240ed88e71262) (w 0x85431081a105f2 0x16920edc09b02d6 0x11bc1c5865f15a2 0x117c210c4c1098a)))) (q (q (q (w 0x203437387e10f62 0x23cc2bf89ad16b6 0x26c0ed895312b2 0x13240b582150c42) (w 0x25da0edc1a105f2 0x139418f443d8606 0x282c18087191afa 0xbe421e81db05fa)) (q (w 0x27c0b5826f0d36 0x30cc313891283b7 0x144c17cca51105e 0x76c0e481c10342) (w 0x124a18fc09b02d6 0x21dc41a81491866 0x5ac04d831f11e6 0x76c0e481c10342))) (q (q (w 0x10f65ed88e2863f 0x218c249c8250c4e 0x76c0e481c111de 0x129e04d816b0c42) (w 0x120c52280e11365 0x13042628c9b0716 0x1ec4313897901f2 0x129c4d6880d0dce)) (q (w 0x13240ed81c90342 0x129e0b58215063e 0x1f843d880f90841 0x5245ad880d17de) (w 0x256447988770afe 0x188404d82f9094e 0x7040d0816b042a 0xc7c26481db0392))))) (q (q (q (q (w 0x46c2a3848285f3 0x132426284bd0aee 0x15fc5c78a6b0716 0x20343d885af1b7a) (w 0x282c1808ddd1afa 0x85431082f905fa 0x8560ed809f02d6 0x19b417cc627122d)) (q (w 0x282c774431f8382 0x1b9c180831f05fa 0x5ac0ed8215135a 0x35820b5c09b013e) (w 0x26b437381a108be 0x5ac04f801311ce 0x76e04d802f0182 0xc0417e896f08c9))) (q (q (w 0x3040b5809f03b6 0x41c01741db805e 0x3e437381c10342 0xbc0098d61135a) (w 0x76c04d816b013e 0x76e30c8dc4820f 0x37742bf85e307be 0x2a8c30a8dbd0462)) (q (w 0xbf44b78cd916b6 0x27c01781070602 0x5ac30d816b0136 0xe2c1ed8b4a8137) (w 0x19942d586df0eca 0x16b42dd85b90cce 0x10cc3d1898305ea 0x295c45c88b5154a)))) (q (q (q (w 0x21ec45988c31182 0x93c13088c51176 0x33944ff80130bd2 0xaf41a881dd015a) (w 0x26c04f86230c3a 0x3b2c48641078342 0x30447381a10c46 0x41e04d8107005e)) (q (w 0xbf41a88db706e1 0xdc4502816082d7 0xc0423283610e26 0x5ac01780c105fa) (w 0x27c04d861d020e 0x40c0438196820f 0x22d442f883f1042 0x2b400988b7118a))) (q (q (w 0x27c04d861d0c46 0x7240e381c10342 0x10f44124013820e 0x2b647888ef10c6) (w 0x28140cd8f2f04f5 0x8c44d687130dce 0x20c20b0c02f197a 0x85648a88731e4e)) (q (w 0x187431180ad02c2 0x7240e081a10136 0x2b2009c013020e 0xdc47a1829b0a9e) (w 0x582056ccd906c2 0xd8c7a141618416 0xd8470442f58a9e 0x82c0b08214863f)))))) (q (q (q (q (w 0xbd418180fd063e 0x41c1808623015a 0x4c0b5802f05fa 0x4e04f809b0c3a) (w 0x15e41b8864f0d79 0x4a04fc54f06c6 0x26c30b809b0c4a 0x26e0d68a1c8027)) (q (w 0x1fa2056c23d1b85 0x253a07ec5af151a 0x41e07e895513ae 0x3a1a0b0c10310a9) (w 0x1446a34215884a 0x1086064852285eb 0x10f63b282f50db9 0x117e0e981d50cbd))) (q (q (w 0x267a253c47917a5 0x70404f44ad8716 0x12e65558cba813f 0x37f2272c00715ed) (w 0x324c23344e789ea 0x2b342018c548a77 0x25241c4454589ea 0x2b7a2f3c4f509e6)) (q (w 0x22409545d18ba2 0x17b615682ec8257 0xda2f8c4d9108d 0xde097813101ce) (w 0x2dfa305c38b18ad 0x37f424c84a5176e 0xf0425e461389ea 0xdc452f83688cdb)))) (q (q (q (w 0x1a3e4a283888d07 0x1b4e5418a251451 0x1b5e36486c312bd 0x1b7e36186c512b9) (w 0x1bbe46a8101109d 0x202237ac087106d 0x212a37ec979162a 0x119238ccf831bae)) (q (w 0x2fd45594723857e 0xf7c0ab8b8a8e4b 0x5341a18b8a8e53 0xc74559472b87be) (w 0x1e643fe85e11a5a 0x379c4d6898d1536 0x2b0218ec5eb0d8a 0x8c439447258e4a))) (q (q (w 0xdf41bf85548e53 0x1e8e1008a008aab 0x11923dccae308c9 0x1f5e18888930616) (w 0x2b7a18ec3df0639 0x1e4469647df9bfa 0x102411347919566 0x70472842278802)) (w 0x1b5e36b89608fd3 0x3f7cd711269 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,16644497536),(14,10847144907794660253719),(17,557135888315051691075982991500),(21,819750800968704143),(23,1425454),(24,118761685926023),(27,25577393810344079191474193376373097957513098346513),(44,126033247002113479417102347),(47,6494024117452704669832),(50,1711436585998450748),(57,6383294111765882896523),(61,544755279439118145865691332752),(65,12322888955985366491143),(74,1582191371073917348503010435743750),(77,1585329197751664657),(78,7637771781922016583734),(79,139103926231197),(86,8412557569709665771688),(87,86447494099214436525146126),(90,435806883542358030672054009992),(96,100613904670767),(104,127242468005662085500534803),(105,8117414157133615882380),(113,316950433453554853059289120856),(119,8117409665079062012051),(126,500937519657846347408922769385158903341104),(131,500937519657846373401418218439640974368816),(140,9187505493132019638479),(144,117659959230615),(145,13577312604388663763017),(148,6530629319692057313297),(149,37783101309046414865981457),(162,15089733908563463725062),(167,21270183481367067735327128900281384994),(169,117660227911766),(172,132505513279574),(173,1711436585998180381),(176,1080947480969535511),(177,12483518599),(179,8855401009271242760281),(180,136355616063566),(181,76473708756678421217992864),(185,3166841946425577600608726120151796729356886022),(187,118761684787223),(190,121508115734677),(192,16980582641),(202,2029367045683350282254),(203,36573215920942490669203470),(218,6641625096038930120737),(230,80273610948643),(235,1026919682631073959),(236,94018043199622),(237,1085466477786890318),(238,1917155),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,194620672491619),(253,74961665921321318558793817),(259,30226208005707572233650182),(260,7708187196958688130282974519984208),(261,85772108693537),(262,819750800968704134),(263,1035937327380496551),(264,55012618834602977764950150),(266,932356183070220359),(267,7302553858654636807934968194465862),(272,62871485144761566481203340),(275,70428083376767420421308561),(283,9297807593624872656977),(284,10994736874783114616842),(285,10994736881380184383498),(292,1053937981860438154),(293,1053944578930204810),(294,8633913996085943459883),(310,76472970819354333546209487),(312,94912114091322507063074863),(320,9150666047630171045977),(349,8486466127797655748697),(350,1053945129424298158),(351,6346436650215787995169),(353,9150593984536695742522),(354,102266796671155),(355,100067639189650),(356,139104865837229),(357,102266796662930),(370,1139547061006074068),(378,1558293301570953227),(380,131953140301902),(383,576517383058546767),(387,188022394642502),(394,1139547610761994428),(397,100949475365900790123339790),(398,4612194984015327518779),(399,139099832058001),(414,1134992876326101017),(436,1135011022429847708),(445,14794739153262386675778),(456,139102986404021),(461,12027664488512367419398),(462,12027736546106405347334),(463,12027736550504451858438),(464,118761685901513),(465,127008090284233),(477,1288059731944095769),(478,83021718315040),(492,247614305056168015007240699910),(494,76473708734157127096631496),(499,262473514573395310948597170186),(505,1630361895557636173),(510,3394592755169422950425),(528,1558286154745438227),(542,3858165046749624543627380540409872119138213894),(549,1026937277300465809),(551,3547423),(554,1085492869623087313),(556,1085492868750647441),(559,24830951459),(562,1008905284121591904),(564,1080987069898670224),(565,12987016787981905813536),(568,247614305056154502556540813318),(576,14564352151),(582,112443752373287389384572978),(585,56221507621086530896347165),(586,8855504605810728960144),(595,1666390692912095282),(598,896286701772398630),(604,916151798998420677817390448690),(611,74961665925842512922214550),(619,4192710258614144095408718211193115768867061794),(626,118207567487111),(627,136904567431383),(629,2434136767347830231678982132613144),(632,1026940026482163865),(636,136903627759817),(641,1121521666105114777),(645,9298280537015480721624),(646,1117015867454570648),(647,1080949682677350433),(648,819754099772031030),(649,576527280341049432),(668,123315045737123898500644930),(669,76171514195249168723312784),(671,123314123386407213708361757),(674,76472970819353783857504465),(680,1139536064882999453),(682,138553499295945),(704,136355885244595),(705,8855473062466562695215),(706,1117027413601517748),(723,9335151511563211866289),(724,68917073721255861844885649),(734,13282160193960348811304),(735,111225787599529900205940815),(736,13282196226605859799080),(737,1139547061341356205),(738,1540287703315832911),(740,544988887132012576),(743,61479310120979048118855463603131711554),(744,623997044287575777869322453192),(745,1117020816129196200),(746,1117024664621220008),(755,8302012232500166361208),(758,170427993727014),(760,7600743172038122463310),(764,277331515939597768003812868140),(765,563012083009773610),(766,13429788193594314162220),(773,118761685942343),(774,1135039063399416012),(775,1080994218401956012),(776,1135037413930541228),(777,616566683415326501548989210824),(802,139104060145845),(805,2434166483349566530422012729810991),(806,1974318),(807,130307833077937),(809,1085497268139327649),(822,972895731106586825),(823,1558296054108479517),(824,117659489140822),(827,136355885293748),(828,136355885252788),(829,138554908500148),(830,136355885326525),(832,66498926812497295967461516),(833,623996740063656312877886963864),(839,1080980472493310064),(840,114860719424489438734409757),(846,576493741612023834),(850,12766687180663011598369),(854,7707939643711617773674649356976188),(857,2213875031462281166870),(864,3473536),(871,14905550244087023403104),(872,14351864145614343323654),(873,270248416926449686),(874,14499438098204019736582),(875,1135043461646393468),(876,126033542186047456325828627),(877,14942159955973048975366),(878,15089733908562725388294),(879,136355549028477),(880,229255959691314),(881,3449143),(882,197366028484630),(883,3514655),(884,3547451),(885,6973711533054597242934),(887,125906296438807),(888,14315123789751604543522),(889,1135030261869674529),(890,1134986279256711183),(891,14647165183078376472610),(892,14499591248083033849922),(894,414376249654509590),(896,3449113),(897,3514649),(898,3416349),(899,3383583),(903,61147023406922231373257586619848196130),(904,2351232),(905,3539072),(906,14757976291497346990176),(907,1085491220019650705),(908,123155504037921),(909,963849490866233359),(911,139104597401773),(912,247605539200129040543652315146),(913,67706487500997274375421985),(914,940945656935814670477473579088),(916,3948017606374298443823),(917,37782879880563535940763677),(920,166578159271950),(922,316946806048744545341571121166),(924,396364598112100366),(925,1121513966503526486),(927,16624574905800796888285198),(930,3547447),(931,1418702610219368508),(932,32340979549720044529565710),(933,14942159963120948363279),(935,11879653422),(936,13208332681418425950255),(939,123709823770769),(940,3187015),(941,2028448957264014187361744988487686),(942,1013428126947156118),(943,14647165200672710262850),(944,3318097),(945,14942313105852063088706),(946,15052993570294320398402),(947,80273610948709),(950,76473708666595983377203350),(951,2596428235152164041324071425015822),(953,238047958712342),(954,846779544618852499),(955,3514703),(960,1035908187906162790),(961,2842967),(962,38689205310397983312052246),(963,37782879821990900248297486),(964,3514711),(966,16980476085),(968,37783101309053563033845786),(969,9335174022963675242713),(972,3514715),(974,1080944184179867760),(976,1562796904956870678),(977,4722830383870988599310),(978,702641815480746012),(979,8634085150470546735193),(980,1116972981198831736),(982,963867638647095382),(983,119305602539624),(984,3449191),(985,2941056),(986,9335174022963675136160),(988,8264934073125571919968),(989,1053922586415644778),(992,2973999),(993,3948044635120364806186),(994,2974031),(999,307042983687456028022492430370),(1000,139100771680409),(1002,1666400589724663858),(1003,9187564039373594009696),(1004,3481969),(1005,2951834874649145196561),(1007,9187577558973267247304),(1008,3416435),(1009,3449203),(1012,1121521666642018461),(1014,1396172513025081391),(1015,8855491120847081283680),(1017,576490991020883993),(1018,68725987016736),(1019,1288059732145324039),(1020,68725986951200),(1021,122408203798455938494070850),(1023,576529479565672508),(1024,1013428677374484683),(1027,112443752373287389384835154),(1028,190221686292539),(1030,3440768),(1031,190229672329275),(1032,3948017606372419149838),(1033,4722758341122505392198),(1034,12322906983028797079631),(1035,1562793056464879630),(1039,118761684885527),(1054,684627416971264024),(1070,1414199006430904349),(1086,1666400588180938805),(1088,819735405792378934),(1090,837749804301860922),(1095,963869287847886934),(1097,132502762291357),(1099,9335174029561080512725),(1100,7822338331537795268742),(1102,1026919683100868776),(1104,2454431560583041301546289728946210),(1106,1053937981860438171),(1108,1035943925054292115),(1110,1135006073687965820),(1112,2535600816102142132265419658395682),(1119,1925166),(1201,8264925050529462878257),(1202,916151800548483178192161341490),(1205,125359158403281),(1206,1360113478899417105),(1207,139104395567264),(1208,9150621011627119288416),(1209,9150621011629736509529),(1210,7895909108658951888924),(1212,157234122457110),(1213,70729097265498520244568235),(1214,3449209),(1215,3481903),(1216,1008908581582118970),(1218,13872496542763753201752),(1219,126456320278555),(1221,563016480049291293),(1222,3383424),(1223,38690090808156164995727385),(1225,70376865300568),(1226,576514084792041504),(1228,576514084523606048),(1229,8855473062466563088465),(1230,3481959),(1231,576519583088295974),(1232,3088512),(1233,1008908577555275827),(1235,4722911480553876881456),(1236,11142297321521979711530),(1237,1771099123350495248398),(1238,3506304),(1239,2547840),(1240,1734183115005916004366),(1243,11142315338119512449038),(1245,118211527385238),(1246,810742502202245148),(1247,139104596893867),(1248,6936818042713121456274),(1249,1085491219751624864),(1250,188022327394326),(1251,1139513522008596634),(1252,7896048723000072126550),(1253,3514721),(1254,3481935),(1255,2744448),(1256,15369183352),(1257,1085491219751575712),(1258,24181431311148993462222862),(1260,2842939),(1261,3416379),(1262,2580767),(1263,9298276004824792498293),(1264,1008886590141939808),(1266,9335079445721628926112),(1267,9335079445721024561305),(1268,1139536065151606984),(1269,139102986281120),(1270,1026944424327389391),(1271,188569935560726),(1272,157783609884694),(1273,16980418780),(1274,3449175),(1275,2810143),(1276,3247018808625516986390),(1277,157783609982998),(1279,76473708756678421285077164),(1281,4722830383871055749134),(1282,3547439),(1283,2810191),(1284,96218878574749),(1285,139099966382240),(1286,1396148323769171990),(1287,9150593984536427307062),(1288,3416445),(1289,68008792688825782694953014),(1290,102815881175164),(1291,139100771729562),(1293,14315123807345938333762),(1295,16980418748),(1296,1135039057694302232),(1297,139100771664026),(1299,18136064257745605194104854),(1300,1414163272303042586),(1301,3383631),(1302,2892111),(1303,3416411),(1304,414379550068752410),(1305,190221686333466),(1306,9298172437973059895374),(1307,9335137992517120303182),(1308,2744607),(1309,1292577078822617102),(1310,138555109933185),(1311,136355549806721),(1312,1117015865105063990),(1313,3247018808625516978190),(1314,13208413754460270542886),(1315,102265050841115),(1316,1053965465020031072),(1317,123155772080155),(1318,1117019166458519654),(1319,1771099121151471960078),(1320,1035930179346415643),(1321,70370891841550),(1324,138553498763357),(1325,1080987070167130256),(1327,136351657074840),(1328,8264988119618695200826),(1329,1116992771535577142),(1330,12483526683),(1331,6936818038312188436502),(1332,103366642786347),(1333,70376865202264),(1334,12550840474),(1335,963869288183464022),(1336,1364647315633487919),(1337,381132868086438622483239765877504878977034),(1338,2028404384168011861222355525255174),(1339,2170465435547780508135207559380998),(1341,203963098349590),(1342,11142315338119445266446),(1343,1414163272303042602),(1344,1080977166776803345),(1345,170428262178838),(1346,9150639005139001606187),(1347,972895731106103367),(1348,3121467),(1349,14020088509751603503133),(1351,2213875031463086571546),(1352,1666385743700254775),(1353,8633918497494601515146),(1354,68916704763853643288092819),(1356,2213875031463086604326),(1357,3481963),(1358,8855450584058294812829),(1359,9335169523762295701716),(1360,13355929156954645553199),(1361,3416427),(1362,139100771729578),(1364,576490992228941846),(1365,1135020363916157006),(1366,1085491220020134095),(1367,1892398),(1368,139104597278907),(1369,14020088508102268911676),(1370,68917073721256414755258518),(1372,8486470663288824971398),(1373,1013428127551529110),(1374,157234122375182),(1376,13577366650333239574576),(1378,132501352333336),(1379,972895731106144403),(1380,1103507267595632840),(1381,128657693171867),(1382,1026944424662982860),(1383,1121521666642092236),(1385,129758144315562),(1386,1026942225236984008),(1387,134702389682322),(1389,13872528072909483859993),(1390,14832787602),(1393,12148146336),(1394,1080963428049485968),(1395,2028404386284037923462673126735878),(1397,14228807835),(1398,9150431837357522288792),(1399,1558366974286356509),(1400,1135044010866049236),(1401,14564352146),(1404,123709555318944),(1405,9298276029012973977660),(1406,5132043911673302753455253155807404),(1407,102815948423322),(1408,123709823721632),(1409,139104060383445),(1410,9150512881256066572303),(1412,247613398214211335395356065798),(1413,968389380350853254),(1414,136905573990569),(1415,819750799357165583),(1416,1139547061341618381),(1418,2842911),(1419,2213875024315052933134),(1420,123709823754385),(1421,554661820887232483886436630560),(1422,576514084792107040),(1423,70374918864922),(1424,576519582350196815),(1425,68725986967626),(1426,1288061930698883089),(1427,1292566082363932698),(1428,1121520016703504534),(1429,247718872373968910),(1430,247725469443735566),(1431,190767415115790),(1432,1558304301116940347),(1433,13356005721448725102666),(1434,851280396406726710),(1435,13355909257),(1436,1026944424662892697),(1437,134702725243050),(1439,72846193360509896332935321),(1440,1040449725517127830),(1441,98967925956720),(1442,576504186167099418),(1443,522471439019425866),(1444,109960827576454),(1447,247725469443768342),(1448,13577312604388730871887),(1449,3247018808627060539418),(1450,12987052816778052313120),(1452,576509136654090262),(1453,3408000),(1454,4722929486155286315037),(1455,188022394642454),(1456,1823994135250690054),(1458,576529479565672540),(1459,1139536065151492249),(1460,2068998919981883390543564107759622),(1461,9335151511563212128460),(1462,3948017606372419149841),(1463,576509136654090295),(1464,247725469443760142),(1465,576493741612089370),(1466,576493191252230170),(1467,70372435574806),(1468,1288077325875019805),(1469,170434436194342),(1470,8486475169637500305608),(1471,616567892894588977933727752392),(1472,1121520017039089872),(1473,544999334170386520),(1474,70370489188366),(1475,1288077325875019802),(1476,130307229155533),(1477,3394534208924291514394),(1478,12617908257),(1479,13208413754460270772294),(1481,1008927826257715356),(1482,1121530463808970968),(1483,9187564034979104710865),(1484,1414189110826254383),(1485,13208413748962376736809),(1486,1288077325875019790),(1487,190221686227003),(1488,75264118786712700272099528),(1489,170430141227058),(1490,1026942225639629000),(1491,8892357587952867737753),(1492,203421664428114),(1493,9334894762398550466684),(1494,2951834876848168452110),(1496,123709354016928),(1497,102816283861146),(1498,2914918868503589240846),(1499,1040450275608510671),(1500,1288072926284955665),(1502,1026944424931295389),(1503,102816485294234),(1504,1121531012490952864),(1505,4612167947020373565454),(1506,190223900885021),(1507,1139540463198052540),(1508,1012721393541574235948188811274),(1509,4722929492201660964893),(1510,11611119761),(1511,1558314197728223261),(1514,123708816728209),(1515,2951834876848168452113),(1516,235851150450710),(1517,508965587066789905),(1518,157236001480729),(1519,819740897712545817),(1520,75264044999739703767072925),(1522,139104060407995),(1523,563012083009585200),(1524,851283146125410358),(1525,103366643761299),(1526,9298167937122211668057),(1527,70370891874326),(1528,68727262158908),(1529,11812470845),(1530,10737918001),(1531,2951834874648943869969),(1532,777502516148493539412450148399),(1533,11543978038),(1534,157232310493198),(1535,4722929496602325114972),(1536,576529478961455133),(1539,70374918905882),(1540,1008892084880678937),(1541,1010267275345448851108805279782),(1542,16980517037),(1543,1139544860908806301),(1545,1504253408134668358),(1547,1932092624492707862),(1548,596758433233548811791408177292),(1549,98416425255046),(1550,70370891898894),(1551,842273197621723275),(1552,247614305093061503154592694290),(1553,139104597409979),(1554,4464503924086947323918),(1556,1121521666105204940),(1557,4237315833064222388369022851401518292576829506),(1558,170428262178854),(1560,12618036865563303231567),(1561,576504185160417297),(1562,157232109068302),(1563,10551893426970166534161),(1564,576504187979350030),(1565,132503701921952),(1566,563012083009781840),(1567,8634085135073625366571),(1568,1135044011470029001),(1569,3039579),(1570,12617777201),(1571,544757697290793403921059741836),(1572,576529479901216860),(1573,508960090381549647),(1574,1693419988130340905),(1575,1080961229026328720),(1576,32644945066119525420056590),(1577,931005871208085898440947269720),(1579,118761685942470),(1580,2089335797133173826439968242941962),(1581,222108463186019),(1582,139104060407965),(1583,1053942375476846643),(1584,1026924630164873355),(1585,114852675792886373922201692),(1587,8855274904080005603375),(1588,132503768924305),(1589,1139543207614587025),(1590,1666395639640449079),(1592,963872585039691799),(1593,118207567044679),(1595,14020088512500718198876),(1596,103916064104594),(1597,842273197286178962),(1598,1058449279075721355),(1599,129205167038618),(1600,8892357587952868163744),(1601,576487143736950822),(1602,8892357587952868188320),(1603,14430118089),(1605,1139547060938694829),(1606,1139547609687875765),(1607,846779546498138282),(1608,76473598062703729834377396),(1609,138555176919241),(1610,70376529608786),(1611,15369625702),(1612,6936818042710234759190),(1614,247607957310063223079140941863),(1615,13060772240176380764199),(1616,1026944420635943057),(1617,1049457474863268041),(1618,84628054238689389493559304),(1619,8486511180284925698087),(1620,11437247068317661093903),(1621,8412728729037776216221),(1622,68917073748281311054004381),(1623,583941158771317946707411031906838733004810),(1624,2271877492634163252127011237855298),(1625,1139531665762648237),(1626,76473745596118427319787680),(1628,16616688715103144019930474951534026758),(1630,113259361722383),(1631,12322888959833724805134),(1632,111225898279992691517685777),(1633,576504186167099414),(1634,1540279456911474743),(1635,927843788289327131),(1636,1080966175620202523),(1637,106390195055573522660458525),(1638,131951865233435),(1639,391843407506702350),(1640,12322934001327489499150),(1641,827016490278240978391219650574),(1642,163425616307353245215308726278),(1643,1085491218744606873),(1644,837768498281513018),(1645,846779546497925266),(1646,56826413423925238221193362),(1647,842269349062525062),(1648,1661872248267030542),(1649,9334894774494990540970),(1650,1139547061005811892),(1651,12550840490),(1652,9335151508261589835914),(1653,127558852591782),(1654,96218677321870),(1655,138548934877277),(1657,1085495068377850032),(1658,1080994218401956011),(1659,1504261104783188038),(1660,1504261104783187982),(1661,8301958174457740894356),(1662,6715407572583371096198),(1663,136904902541418),(1664,1134986279055695888),(1666,9298172441827256565916),(1667,7600878270131204579382),(1668,56826413423925238221193367),(1669,1035927977034801206),(1670,9335151511563211866284),(1671,1139542659670909103),(1673,138553297805468),(1674,1135030814645682332),(1675,123705796304985),(1676,7969961829223346929810),(1677,1026944424327389329),(1678,9335115476167445512380),(1679,123709554950225),(1680,1067478468093370536),(1681,74962293209714411527602344),(1682,231453774987314),(1683,8892357587952868196564),(1684,117657945169943),(1685,1139544862318485692),(1686,1558304301116940314),(1687,69521204589671502350762184),(1688,1117024664621359272),(1691,255041945181199821217651351566),(1692,8855450581309045489808),(1693,9150404799260976144438),(1694,1558296054444023837),(1695,1008923974476701785),(1696,1117015867252736089),(1697,8389599320),(1698,1080981022584717456),(1699,190221350682650),(1700,1135035757279961163),(1701,9335079424828491792552),(1702,16443400338),(1703,1053939631262097546),(1704,896308694488260742),(1705,1085467577835462710),(1706,8855364996965891448886),(1707,918845935957803149),(1708,68917073743778261719703712),(1709,8412728725739174199456),(1710,564568667813847565138505597096),(1711,927841582420713487),(1713,14832787611),(1714,1855549574514278488),(1715,1612347497450889254),(1716,7140032177226189380179675566579744),(1717,487301631484064890391735115939970007236679),(1718,9298194954321929101383),(1719,9298276032309361516649),(1721,14020088508102268649501),(1722,8265069165717538734161),(1724,9150639029324163661929),(1726,1116991675178483832),(1729,1558304300445851674),(1730,123155772473377),(1731,1630361895557521450),(1733,10470252679),(1735,1139543211641249949),(1736,203417436569687),(1737,8412728729038313152669),(1739,138555109974133),(1741,8412557571359201657000),(1742,1135039055613829232),(1743,1116978477884440669),(1744,190229135458330),(1745,245128752427216087019908317190),(1746,13872528070710125273191),(1747,123615100178949695544115210),(1749,106390195001530327400448017),(1751,9335169510015715664027),(1752,1540297598852866070),(1753,103366643859626),(1754,9335169525961721348268),(1756,68727597662268),(1757,810742502202212376),(1758,1053941280395296874),(1759,70372703862798),(1761,1026919682631098536),(1762,927840490828922958),(1763,8486430115490425069607),(1765,1008919573410086987),(1766,67706561197857039532163086),(1767,9335079445721628868768),(1768,117659959230487),(1769,8486186851289478258711),(1770,100953939941889616323723278),(1771,123154966257689),(1772,3947868970543292350481),(1774,1035926881885814886),(1775,70372703862806),(1776,4665414768478992427858285438558240),(1778,1116971880478416921),(1780,1504245711217672239),(1781,170430141227046),(1782,1288061932712206361),(1783,968367938397724810),(1784,1008919572671488015),(1785,157788307865629),(1786,238048227287062),(1787,576519582752784426),(1788,1116996623987441784),(1789,14351864157160289263626),(1790,16711983320),(1791,100953940049923780578500622),(1792,8302030247994227081244),(1793,103365838373009),(1794,972895731106341011),(1795,9150688561780017922200),(1796,103365704155281),(1797,4612194984014454849553),(1798,576519583088328746),(1799,1288055334098911249),(1800,1288061932175302673),(1803,7707939635849688871640516262543420),(1804,1914089222441812010),(1805,846779546430816403),(1806,12987070839973862440977),(1808,7707845544853093525944491200749654),(1809,1135024761962430550),(1810,563012083009732650),(1811,1013428677307007121),(1813,8412728726285708402833),(1814,10552672603039532548143),(1815,1396207703839662130),(1816,7708172342585058639872488351555610),(1817,132503769047200),(1818,963874235381686358),(1819,963867087817875542),(1820,1396146124410445865),(1821,9187505493132220924064),(1822,963866538062061654),(1823,792729753094307879),(1824,9335079445721964486801),(1825,2213875024314650247182),(1826,963869831831232529),(1827,767614100285683728870908674075),(1829,4722929486154749444125),(1830,554661819743394718282082918417),(1831,8412728726289198088337),(1832,9187505493131415257245),(1833,8412728726838752960665),(1834,797232252337733780),(1835,1292591923102081053),(1836,1558298802887548957),(1837,576493741612130333),(1838,1026944424863801489),(1839,1693419988130340967),(1840,32439284269078),(1841,9187564041576979857568),(1844,564568668108900894724743995537),(1845,75264524628598619060306077),(1846,576493741612130330),(1847,262474119626695491017844785186),(1849,963872585375948886),(1850,67133518578305132504567109716080394274),(1852,1135043453593067613),(1854,12987084357369814777888),(1855,70376529518642),(1856,262473514573395310948597170203),(1857,1288061930967343126),(1858,1771099121151471960081),(1860,391843407506702362),(1861,188031051685910),(1862,108202661326189092844003375),(1863,576504185160384529),(1864,190223900925981),(1865,1013397885478183005),(1866,1080977169931051089),(1867,4280036465758135623694),(1868,1040450275608486038),(1869,1080987064529297504),(1870,1288072927291637782),(1873,231453103939606),(1874,8412526040113757782171),(1875,1080943082922696719),(1876,576514084456103961),(1877,8633923006042031358099),(1878,4722875442959758254112),(1880,136905573605465),(1881,9039746869315570581650),(1883,100067572031634),(1884,1062978718367301770),(1885,1134986277444886544),(1886,85772310036623),(1887,8412557569709464420506),(1890,4722848400468722704410),(1891,4722848401019082498074),(1894,1504317179809054734),(1895,2028448957264014187361745592467462),(1896,576514083785015322),(1897,5903611203607747166289),(1898,9297978721614015414304),(1899,102266795638811),(1900,166029410197518),(1901,355821206349496334),(1902,8264983604474263158880),(1903,9150548933144977547322),(1904,856684733725530249477381898246),(1905,8154420235271450837128),(1906,8855491110951476633678),(1907,68727597400093),(1908,1080962878159519856),(1909,594245071879327059109264850984),(1910,1135035756072149085),(1911,576529479901134930),(1912,1396172515172605999),(1913,950362888019001491),(1914,93698687838172068329078806),(1915,190222692925451),(1916,1414189110826295343),(1917,1026919682966642856),(1918,837755299107913761),(1919,13208350699117684908079),(1920,8412728721890614706329),(1921,1630361895893065770),(1922,104581381609634147943546934),(1923,1288061931168702478),(1924,1053910490579599466),(1925,86445796998753055089745952),(1930,1139544862251368629),(1931,103365905424529),(1932,138554572284001),(1933,8855491099955487432747),(1934,1080963428250927248),(1935,927843781712404495),(1937,1288082823701569558),(1938,1288131758478589966),(1944,837755300987248698),(1945,170430141259831),(1946,4612194957624565014554),(1949,102815948341393),(1950,139100771663923),(1951,68725987016733),(1954,1116993324445925496),(1956,6641625096038661234721),(1958,85772108308513),(1959,8855473044873370263623),(1961,1950102073320529952),(1963,10551929449170115698705),(1967,810742502202146832),(1968,9298275989428407902297),(1972,9298086840441269624910),(1973,1288055334098878481),(1975,76171181775491893016797263),(1976,9298122867041077305433),(1981,86447494189286429072678944),(1984,614090802635468669987398058016),(1986,9298240005716868702286),(1987,9150395803062139592792),(1990,3948017606372419125262),(1992,132503768899729),(1993,70375254450201),(1995,9298212957725321977899),(1996,138550948364315),(1998,10552375358860546015254),(1999,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ea401cb3112ad 0x27c40cc480b88ba 0x3b408a814090bf 0x221e1be8b9290f7) (w 0x245a445c9dd064d 0x255a45ac9190d92 0x246245cc9590d92 0x194245dc90d0d96)) (q (w 0x35f2460cd23044a 0x24ca463c4650d96 0xbc1188a850d96 0x72440548e58632) (w 0x254c36489509017 0x1b2421b883492cf 0x684701871892d3 0x260e0de8e0292ef))) (q (q (w 0x3dea4c4c4f313d1 0x246c43c895b1cae 0x1b5e36f86d69323 0x265e43381a3108d) (w 0x23744d2c14b0775 0x219a4d9c85710ee 0x2f1443949b5978a 0x26e628e89b507be)) (q (w 0x1e1e4ab8ccd0f0d 0x208a4ebc0930f45 0x34624f1c82f0402 0x11bc54349fd9c0a) (w 0x2434363891a9403 0x245477285de9433 0x1fbc49c4a1d9236 0x28960808e9c8fdf)))) (q (q (q (w 0x2df252ac8db10aa 0x236a24fc499093e 0x236a52bc9510402 0x24e24ebc95113ae) (w 0x209252ecf191d36 0x27c474e4a79810e 0x2a360498f8c93e3 0x8044f8c10113e1)) (q (w 0x343254bc94f10a6 0x2a92553c35114be 0x14724e0c3511382 0x34ba40bc3df102e) (w 0x246255bcb7d093e 0x2a2442e4aab9556 0x364c1d14a8982b6 0x1d1c1914abf977a))) (q (q (w 0x2b0e0a5885e8e8f 0x194a4fcc10313f1 0x27bc25846538b2a 0x2b466f088c893df) (w 0x2e2a56cc2010e7d 0x27dc25a4adf829a 0x87c308865093ef 0xe4c25a4ae183d2)) (q (w 0x242c66788cc95d3 0x1dce3b9878a95eb 0x238c477881110c5 0x371c4e6841a9023) (w 0x2bde0ce89b10e1a 0x26d2583c44f0339 0x26d6485891b08f2 0x106c1ef8dff1249))))) (q (q (q (q (w 0x21a45e789249627 0x26464c889b908f2 0x1bf623c81030df9 0x25e60cc8979148d) (w 0x35b41c98bc510e1 0x186423c84a9136a 0x1c2c51789f5096a 0x11e430b89790e12)) (q (w 0x26e60d081c10302 0x12a44dc83051ba1 0xc140a949b9838e 0x2ada598c9b9148f) (w 0x2e0259ecd270c32 0x1a6459e84990c92 0x3104185867b172a 0x2cc427a84c11bfa))) (q (q (w 0x8043594b318302 0x2e0432486988d67 0x121424184990936 0x1206598848101b6) (w 0x12f462086170759 0x26e452381810062 0x192427a8a468c93 0x120630c84811372)) (q (w 0x371c1ef8a9711b1 0x349a324c9b115ee 0x2e8455b8b81172e 0x37f44dcc6170c32) (w 0x291e27a81811882 0x6743848a2f1321 0x2a5e7528ebe9323 0x194a398c73104f5)))) (q (q (q (w 0x194e2c98dfd0ae6 0x371a324cdd10c91 0x15d429289b11322 0x192421286510d2e) (w 0x90430b8619197a 0x6841148dc31a42 0xdb43298c8f1ba2 0xbc188830b06de)) (q (w 0xc140c081c90382 0x186c0e38481148e 0x3ba436288ac8903 0x194e188830b0c93) (w 0x26461a8830b191d 0x2644185823d111d 0xc6a523c92b0622 0xe4c4e24af7810e))) (q (q (w 0xc2c50f80ac9663 0x2b61a883111322 0x139259ec0870339 0x5dc20e44e58052) (w 0x2d2e038818482ef 0x137626e84e30ec9 0x2d361ef823113a9 0x184e226861313d9)) (q (w 0x15a25abc0930839 0x1b725b1c4270a52 0x2143984b9181f6 0x122c066875a9727) (w 0x1c4548ab8819b 0x2c6058818a9153 0x8a5cac6b50ca1 0x327413e4b9784d2)))))) (q (q (q (q (q (w 0x2ebe283880a9743 0x2eee2a783651cd1 0x25b25e8c6cd1d51 0x3384560496d851e) (w 0x32fc50385c497a7 0x108c30f8aca8b8b 0x27dc0cf4acb8ae2 0x2f8e3bb8cf893ef)) (q (w 0x1e5258acb150775 0x10dc5fb4c039d46 0x98c13480be97ef 0x30462bf8958980b) (w 0x2cf21f5c3ff07d5 0x398251dc0871476 0x1b8c5414c158202 0x11e44fb4c278e16))) (q (q (w 0x31b4621866e93ef 0x310e3cc8d2c985f 0x36c262ac3df0bb9 0x9541924c65940e) (w 0x152c5884c6f84b2 0x27be15a89ee98eb 0x15da644c479102d 0x106a64dc54f037e)) (q (w 0x27d44e684b107b2 0x1c2c3868395071a 0xf66043819d1476 0x50251dc60b0fb5) (w 0x149469640f781ee 0x32de4e98dce993b 0x15d265dcd2f08fd 0x1c3429289cd1d9a)))) (q (q (q (w 0x333e1ef819b1f1a 0x246a678cdc71bd5 0xc4c4234d038d8a 0x34663c484b49a23) (w 0x3cea659c3571965 0xc140b54d218392 0x1b863708b5a82d7 0x14bc2918ef71d9d)) (q (w 0xe541c68a2f0a66 0xf7c4098b5b1642 0x163c2c48c94871b 0x7440ea85e29a5f) (w 0x34bc1b9838c9a67 0x2a8c69984791026 0x67a1c6c3df16b6 0x105c25a4d2f8126))) (q (q (w 0x33aa699c523033e 0x30344954d358716 0x358636486c3124e 0x260a6b8c1a91091) (w 0xf7c5e94d77869e 0x35ee0d1884897a7 0x54c73988690606 0x21a41878d7a9aff)) (q (w 0x2eec2648e229af7 0x21a449489211c56 0xc244248ae30346 0x24725ddc1a10616) (w 0xc244248bbb0356 0xdc41a78d7a9777 0x3cec5dd888f053e 0x24725ddc1a11afe))))) (q (q (q (q (w 0x35ee5dd8829035a 0x4c0a9834f0d01 0x320420289270d92 0x2ce470089290af2) (w 0x68449085090a02 0x299a202c1651af6 0x5f40b1814101f2 0x33740a9417d8342)) (q (w 0xf3436b88cf02fa 0xa7412d83030626 0x223c71a8bbd0a9e 0x1014187857b0aee) (w 0x68449083091c6e 0x36ca0bec0071af6 0x69443444059df6 0x2eec414817d14cf))) (q (q (w 0x223c36487ac82fb 0x35c23d6c9290026 0x5f65dd882902fa 0x20a40d4830f1091) (w 0x38d45334d719776 0x35c65dd88291ae2 0xc1418082fd0f59 0x1eb60d08d7106e2)) (q (w 0x1b24494830b0809 0x101610f81531242 0xcb472a80d519b9 0x3bec0d288691392) (w 0x2eec4148921111e 0x87c3d6815302fa 0x20a472281a106e2 0xd3c533417d9776)))) (q (q (q (w 0x20a43d6815302fa 0x2ef45d3417d9776 0x14ac49547ad99ae 0x299e1848cdc9393) (w 0x223a5d3c07f1da5 0xf2407b4bbb94da 0xd3c19940f786fe 0xd2c1a6888e8793)) (q (w 0x17ac36287fe9ae3 0x382c69088288fff 0x2122690c6231216 0x3cec43481c3134a) (w 0x24742218829179a 0x2fba690cbe71a42 0x37445294d7b8296 0x360607082c69aff))) (q (q (w 0x362672e8baf13d1 0x363650a81c31e75 0x223c5f7814314d9 0xdc479d829f080a) (w 0x36346e8835102fa 0x35ea202c1530d36 0x6f448e88690d9a 0x36346e884050392)) (q (w 0x101634d817d02a6 0x5f439882291b65 0xa3c38d815306a2 0x339238dc8b71052) (w 0x28546bdcdb304c2 0x1c6c6e883130612 0x54c1a8869b080a 0x1c6e12d8db2880b))))))) (q (q (q (q (q (q (w 0x38dc0e381c31635 0xc3c6d98efb06e2 0x24ac490817d0612 0x1c3a58dc153080a) (w 0x2bb414282cd1a3e 0x25b441481c906e2 0x350c2648d3f09be 0x212447c888d0cfe)) (q (w 0x1f643898a051636 0x24ac36288b70d82 0x9d46bf470f880a 0x2c6c49586c502fa) (w 0x249213ac405116e 0xc2c6e182411a42 0x8a438789290622 0x1c4c22782751b66))) (q (q (w 0x248446782011246 0x101449586c5116e 0x26bc178427582a6 0x233c58d82751ba2) (w 0x9d6202892b0d8a 0xc444348ee71251 0x9d419c834f1ae2 0x9d6202892b02a6)) (q (w 0x148a202c4330ad5 0x1c3e1ef8d870cae 0x212663b83131251 0x282c687831313fd) (w 0x2122446c1c706a2 0x18ac446892b0a6e 0x70c7014849924a 0x5f47268e211052)))) (q (q (q (w 0x291c494488d923a 0x54c13a86c50d92 0x282c6878a6e91f3 0x17a461149af86e2) (w 0x29be3108274948f 0x70c414852d1b55 0x2474446892b135e 0x374471e88691092)) (q (w 0x26345f7879f0ffa 0x9d4315817d11f2 0x50c537892502a6 0x27fc1888dc29093) (w 0x223611e8d0d05ba 0xccc11e83111775 0x31dc28a87d4935f 0x17ac2f089af1252))) (q (q (w 0x2a6c3f1888d1256 0x2634360880d0ffa 0xccc154822911f2 0x18ac49088490662) (w 0x29bc492815304ea 0x9d41888d7084eb 0x1ff470b484982a6 0x17ac4248929131a)) (q (w 0xce41a8892b0d8a 0x54c537892504ea 0x7bc33a8d0c84eb 0xd5459d86b88ceb) (w 0x21263c68ce486ab 0x1b0454d83df0bc1 0x19c613a8670911b 0x35023d6c1bb0f59))))) (q (q (q (q (w 0x27240c08c0d0fa2 0x118448e89951332 0x9d4493817d02a6 0x280c0ac48f9884a) (w 0xa1415288290112 0x22dc13a8927119e 0x1ecc77f41598ce2 0x17a462a47b3924a)) (q (w 0x24942bf86191216 0x1b0454d86171246 0x26be13a89270c2a 0x242c4d781590ca1) (w 0x248c3d985ad0c32 0x185446788b70c2e 0x5663388275124e 0x23e4414808919f1))) (q (q (w 0x26b43bb8159084a 0x185430c89251216 0x19c445b8275124e 0x30ec188873a82b3) (w 0x1b1c494891d0902 0x17fc452473b8d86 0x1ece3c68ce714da 0x1cec4958c0d0ce2)) (q (w 0x56413a892702a6 0x2c0338cda9053 0x339464785ff0492 0x60460683511052) (w 0x19c40ac873b1256 0x54e13a892702a6 0x66c0ce810f0289 0xcc4452832e82b3)))) (q (q (q (w 0x236423c8d8284eb 0x27c51f45ff919a 0x1d1479946718dae 0x30dc430473b8f36) (w 0x6840e481c11046 0x1224028875a8f37 0x3b443378b9f0192 0x1b9c0cd80170f32)) (q (w 0xee40a48bef135a 0x1d92244c995163a 0x2052414c4cb09a2 0x10a43b24815939e) (w 0x87c77d442f885e 0x60446f48a586e2 0x233e3638e4a916f 0x15c44f4856f07a9))) (q (q (w 0x23e61c98b5887ab 0x10ee21d84411435 0x257426c8ccd13f1 0xbe617c88c29217) (w 0x7244198085010e 0x10242848220923b 0xf0c4f483890dae 0xc7c6ab4221928a)) (q (w 0xf4436b8671016e 0x108c1ff8ba5159e 0x230c04288330442 0x1fc4a286270c3e) (w 0x24745d8857b0af2 0x88c1348ee88443 0x380c05e8ae30176 0x24c41988c3052e)))))) (q (q (q (q (q (w 0x1fc1108917010e 0x148205dc425123a 0x28c4110c4111806 0x132429284f3124e) (w 0x153c72886d68787 0xf0a1e8c579128a 0x21521e1c50702c2 0x1b5c284850f13f2)) (q (w 0x13244a283c313d2 0x14240b082208ce3 0xf0c33889e90dae 0x33342648525128a) (w 0x13d44c486d682c3 0xf942384221928a 0x148428f839907e2 0x187c517895112ae))) (q (q (w 0x245c52187090c46 0x228c1e181a317ba 0x132429280bb1286 0x21541d78221124e) (w 0x27a41e888750a0e 0x10942bd89450af2 0x10941e888750296 0x11ec1cc86d08787)) (q (w 0x25444ab877b07ca 0x187c22285210a3e 0x245c1d88a2f0c46 0x2f740b08a430e12) (w 0x142442a8ccd0346 0xf0c2ac86d707de 0xf4443a8221124e 0x15ec5d885250992)))) (q (q (q (w 0x109445189050af2 0x14820b0c9350176 0x3ba2110c525199a 0x21521ccc3610622) (w 0x15fc4a843c38626 0x65e081819687a3 0x1be43be8b090889 0x228c48283b909be)) (q (w 0x71c42a895d1286 0x19c61f8893502c2 0x245c30f83e512ad 0x66c384805907c2) (w 0x20cc43a814700da 0x2ec0d081c10392 0x782491c93502c2 0x2ac1458287194a))) (q (q (w 0xf7c4ab49af9356 0x189c31089c9922e 0x228c38089af1186 0x71c42a88751286) (w 0x66c38581c91066 0x1b6c0d081c1199a 0x4ba4d7c8a3120a 0x1c1c37f80e501f6)) (q (w 0x3fc53949f98336 0x228c48289f9135e 0x71c42a88751286 0x1bfc1f881c91066) (w 0x704666819b0e0e 0x80c2d146ff8342 0x18844a888c3040e 0xf7c20888b90c3a))))) (q (q (q (q (w 0x14943be84450a3e 0x1a1426f85750df2 0x267437f84c90772 0x66c384870d145e) (w 0x228c48283f1199a 0x21544ae84251286 0x2ec0d081c1038e 0x1a16491893502c2)) (q (w 0x1c0407f80350261 0x22e237fc19b0e16 0x10ac2f089170c3e 0x10c417c442b87f2) (w 0x3a40f08a1b050e 0x2414055813301ce 0x5ba055c9431146 0x17f412c80e900de))) (q (q (w 0x255c21885e11436 0x24143138621122e 0xa2c055406f9286 0x10ac03788c31356) (w 0x1bfc36d86d10f9a 0x8842ba84c913f2 0x1c145178aa30e02 0x24140cd87090e16)) (q (w 0x1b7c43a84251146 0x72441981c710aa 0x1a1405d81a10382 0x5840e08ccd1246) (w 0x2cec33b406f926a 0x334c56689268157 0x251430e861f0c02 0x230c31283d081cf)))) (q (q (q (w 0x39c4ab8f1b0bba 0x1aec35e85e90156 0x1c344e687091546 0xdb4055c2290336) (w 0x28bc21282210aea 0x704666819b0e12 0xacc47840e78342 0xaa41028671154a)) (q (w 0x4040ca885f14e6 0x21d44a188a3120a 0x33340cd870b0e02 0x1bc07383f10452) (w 0x72441981c710aa 0x58436b81a10382 0x200a099c9350176 0x14943be84450592))) (q (q (w 0xee426f85750df2 0xc045398ee90992 0x250c451890505fa 0x39c1f88a2f084a) (w 0x66c384870b0e02 0x257405d81a1199a 0x70443a81c710aa 0x58449a81c91066)) (q (w 0x23c44a8813311b6 0x1b5c0378229154a 0x1af42b784c4832b 0x83e3108603041e) (w 0x16943138411122d 0x255c78d85db1186 0xc040fb8ee9041e 0x40c17d892705fa)))))))) (q (q (q (q (q (q (q (w 0x8a4552819501f2 0x1ec403780e706da 0x684666819b0e16 0x71c42a86d70176) (w 0x236c0b089350382 0x245a0cac9510266 0x1db2107c62707be 0x83c3148abb13d2)) (q (w 0x29ca107c94512ae 0x83c493810309b2 0xc0477482c905ee 0x4cc46d819505fa) (w 0x250c451890512a2 0x1bc073836d07e2 0x33340cd870b0e02 0x257436b80bb0342))) (q (q (w 0x70443a81c710aa 0x58449a81c91066 0x187431189c88267 0x2ec36b80e70266) (w 0x39e037893502c2 0x8d446186211171 0x2ac1a888f1045e 0x39c02b82210aea)) (q (w 0x66c3848a2f00de 0x2ec21286d7199a 0x24d40b081c10342 0x3a4245817080af) (w 0xfbc1d8876300df 0x2b3c08184b11486 0x2e042ba89270992 0x241434d82210d9e)))) (q (q (q (w 0x215421289451286 0x1b402b867f038e 0x28bc38281c91066 0x66c38589f50e12) (w 0x6840e08875028e 0x2ae49a81610176 0x5c41a380e9006d 0x250c451890502ea)) (q (w 0x2b3c08183ef0a6e 0x2e042ba89270992 0x1c243828425128a 0x66c385870100da) (w 0x149429040e7828e 0x2ac4af80e70267 0x28bc02b81c710aa 0x20cc0d0819b0e12))) (q (q (w 0x21d40a380bb0392 0x2ae49a81610382 0x290a073c1331701 0x15d2099c3b90762) (w 0x10944a283ef159e 0x12c4054806e828f 0x1d8c07484cf025a 0x249c0818133028e)) (q (w 0x241436782211702 0x72441984251286 0x71c42a81c110ea 0x28bc38280570cfe) (w 0x1c2c4fa87010e12 0x58405d81a10336 0x133c0964147926a 0x150c29041758206))))) (q (q (q (q (w 0x1c2451781c110ea 0x65605d81a10336 0x1094073c0e7124d 0x15c0cd8709145e) (w 0x24d405d81610342 0x4b42558bc4841f 0x1a8c0b7412d8206 0x39409680a902e2)) (q (w 0x2ed410783950da2 0x1be450d877d088a 0x20cc4a188a3120a 0x21540e088750392) (w 0x28bc38280ab038e 0x66c38587010e12 0x51c0ca80bb0342 0x39a054c93502c2))) (q (q (w 0x1c2451784250266 0xfdc29040ab8336 0x1c2451780ab0152 0x21540d080bb0336) (w 0x15c49a8161038e 0xd407481748153 0x1dec3bf86d10ebe 0x70466680a8806b)) (q (w 0x3332054c93502c2 0x2ae49a81610382 0x1a6c23a837b0e29 0x250c4828d130a3e) (w 0x2a41f8867f0382 0x2ac0cd8709145e 0xebc0b080bb0342 0x141421285750a4a)))) (q (q (q (w 0x27da073c93500ae 0x13d455b412d8206 0x4b449341479702 0x103c208814702df) (w 0x15c0e38855084a 0x58405d80ab0152 0x2f120bac0e7126a 0x1d8401a86cf08f6)) (q (w 0x174201ac133088a 0x2e0427a819593d2 0x24140ba8035124e 0x10944a289431146) (w 0x70443a81c91066 0x15c33f81c710aa 0x1c2451780a907e2 0x2ac0cd870b0e02))) (q (q (w 0x24d40b080bb0342 0x188c48b403581ce 0xd20bac43101cf 0x13a4539420f81ce) (w 0x11d407f837b0f1e 0x2e04292851f1dc2 0x83c208816f0952 0x228c482803502ea)) (q (w 0x72441984251286 0x71c42a81c110ea 0x2a41f880570cfe 0x1c2c3808709145e) (w 0x2ec0d080ab0336 0x65201ac93502c2 0x5c40748cb1075e 0x24145c084f50a4a)))))) (q (q (q (q (q (w 0x71c42a89451286 0x1c2438283f100ae 0x2ec0d080ab0336 0x20cc0e0887500da) (w 0x5840e48425006a 0x12c2074c0a9126a 0x4cc658806f099e 0x241407489270206)) (q (w 0xfc40e388551286 0x27d438487050152 0x684055819b0e16 0x21d401a806d0176) (w 0x5840e488330382 0xd405483e1126a 0x1b41f080e680db 0x2f5a01ac0a9006a))) (q (q (w 0x255c48b8e9507be 0xc14009406d9066 0x33b4031833680df 0x4743ce40a98486) (w 0xc2454b40ab8236 0x9ac35a86108177 0x28f46068a3e81cf 0x47615a8b7481d3)) (q (w 0x2172099cdf31349 0x5be15a8ded13ba 0xea0b8c6c51359 0x1774481403b8432) (w 0xe6a0bac37506f2 0x3b342bc41958766 0x3384320420f939a 0x35e06b87748433)))) (q (q (q (w 0x118a110c1011bbd 0x2144d54243953a 0x153c0dd85788517 0x346c627837085f3) (w 0x33921a3c5470ae2 0x37475e435586aa 0xf4616b88a486f7 0x10ae280850707b9)) (q (w 0x2fa058c0b30161 0x334448d40b38386 0x6ac42844459272 0x292449844639262) (w 0x12ae26a88188917 0x133e43a891d1d2d 0x38ea274c0851d2d 0x150e5de8bd5037e))) (q (q (w 0x15be05c825f0491 0x225a2b8ccb513c9 0x32ca308c9ed0232 0x59c49a46718a96) (w 0x17be2f7872082cf 0x1a1674e8a391bd1 0x1a8e74a8d751269 0x1b7e3ee89cb1c39)) (q (w 0x2eb237cc3011e89 0x6841de46ff87be 0x1f8c0838964877b 0x41e360880d0fb2) (w 0x20ac4b187191d09 0x239436588e68e0f 0x60450c4715950a 0x37f472747619176))))) (q (q (q (q (w 0x21d404987868edb 0x10723bac91712be 0x27b4728477b886e 0xed431d477d919a) (w 0x258c527463b8762 0x29645594787926a 0x20e47ab88688f1f 0x1b246be479d9036)) (q (w 0xbf418f87cd9dd2 0x28fc36b81c90602 0x200e03783050fbb 0x25b242ecd03122d) (w 0x259a461c02f150a 0x2ac311804b18b2 0x177a025c9051286 0x195c01b85e307ea))) (q (q (w 0x249c26c8c2508e6 0xbec07c82b90096 0x9fc16782a903ee 0x1c044bf8325064e) (w 0x1c2c38689db1546 0x21d46648f070e12 0x23c445188b90382 0x3c6c4ae89051286)) (q (w 0x21540d480850c3e 0x251436b8a3f16ce 0xdc0948370806f 0xd845b388550352) (w 0x23c47748833049e 0x187c45c8a3f128a 0xde36b82fd005e 0x1ccc42b86e71c21)))) (q (q (q (w 0x252441a88c316ce 0xbc01b86c911e6 0x189c36b861f147e 0xc04401806f116a) (w 0x1b0c4564037860a 0xbf4055cd7d0097 0xbee30c80368253 0x6746388f070f39)) (q (w 0x200e51e801288e7 0xc044b782fd118d 0x52414548c38302 0x37140c085c28517) (w 0xc9417e83390602 0x331c01b89150462 0x684783870913b6 0x32f447181c110ce))) (q (q (w 0x185417d802f0392 0xbf46e248e5806e 0xdc472830112de 0x1b0c48c48e585f6) (w 0xc14491c013123b 0x239617d88e51236 0x239448687610181 0x186c01b802f05f6)) (q (w 0xc1451f4037806e 0x189c45a406f80de 0x2122060c3050026 0x242c42a42fb84c2) (w 0x4b2424c6c91ac2 0x20d442b8929010a 0x684565838b1092 0x24a2096c1430382))))))) (q (q (q (q (q (q (w 0x13a641a887709d2 0x13a436484cf1ac1 0xdec0968ab10cc2 0xaa40e081a10dae) (w 0x288c17b8daf156a 0x287c01782fb154a 0x1f34338830306a2 0x1b5c3ee82fd0602)) (q (w 0x1f34645816b0026 0x4c36b82fd0602 0x1bc01b8013116a 0x37e201bc3050182) (w 0x1ce2025c34b0096 0x2164495808509b2 0x76a037c961106e 0xc0417e8037181a))) (q (q (w 0x1864491891a8183 0xde18280370182 0x183c060c1ef19c5 0x3adc124412d99ea) (w 0x76e27685e682d7 0x36aa17bc6c71995 0x1b1c73e42fb8d9a 0x1016366840486f7)) (q (w 0x2b6a267c5370e55 0xd4402544e98d86 0x142e6fe850a8097 0x127a2f3ca1f1a39) (w 0x894570449f86fe 0x19c60f787b28c1f 0x1c6a07bc3cd01ed 0x142421543cd84c6)))) (q (q (q (w 0x4b6096860c8857 0x2ffa306c85d0d59 0x1b1c5ae46ad8d8a 0x1cae36489a68e37) (w 0x90a066c3770199 0x23543be424386fe 0x1e76105879c8efb 0x35ea2e8cdfd0ba1)) (q (w 0x1b2c07e435786ae 0x41e365810681fb 0x144a329c6530dad 0x1b0c62445138d92) (w 0x65e0d181968f67 0x22a2424c6cd1d59 0x6ac5e8411b8236 0x90e1c182429153))) (q (q (w 0xd5a2a2c56d0a89 0x19fc083435783de 0xc3c1848008820f 0x242e1c584b491cb) (w 0x2ba2491c5af131d 0x6e445249638226 0x1f0413f49a78612 0x7042bb49af8bc2)) (q (w 0x6847a987789393 0x15840ab8f8c93bb 0x24c1ef81a10836 0x231430a895913ba) (w 0x230c49b88f30c36 0x158601b80131006 0xa4637b87370521 0xaf237bc3510b85))))) (q (q (q (q (w 0xc0437b8d7d0c2a 0xaf6401861b0ac2 0xaf615e8a3f0025 0x1b2c17e80e908c9) (w 0x3a618082bd0026 0x15a15ec5cd0ca1 0x1b24419456192d2 0x2f3c4ac45cd906a)) (q (w 0x1ba37bc96110ee 0x1be51786f70d86 0x19340498bfd0f39 0x7040e381a1006e) (w 0x4c36b80e90392 0x1c24037864c8def 0x71c0d080370dee 0x1b5c07481c90382))) (q (q (w 0x2db44ac406f8026 0x258443b88351b3e 0x18263048d228def 0x7c40f48acd09e6) (w 0x21c667857300de 0x21e441b895b0296 0x68401b86f70d86 0xa7407481c90382)) (q (w 0x24aa037c0130dae 0x258442c8879032e 0x367c37e88f28ae7 0x15cc36188571252) (w 0x1b5c30a806e8ae7 0x14c43b1406f8026 0xc0409445358a6a 0x1be03780130253)))) (q (q (q (w 0x1bde41b86c31069 0x228c26c810307b1 0x1b242e688551286 0x71c0d080370c2a) (w 0x15821ecc0e90392 0x7242ad80370c2a 0xf661ec86fd81d2 0x255a39bcacd199d)) (q (w 0x15e66680570dfe 0xaa415c89c111e1 0x2c2407d80e50db2 0xe3c1038ee10a62) (w 0x18844b380830236 0x1c3430e8a2f139a 0x2eb43ed89270e12 0x250c45183d91772))) (q (q (w 0x1734666885510ea 0x71c0d08037081e 0x1bc07481c90382 0x20e30a86fd0d92) (w 0x223c4de81971b75 0x33640ab8736832f 0x68401b82fd1b7a 0x287c0748c75181a)) (q (w 0x2702103c06f06da 0xdb450f82071b36 0xdc207861b0236 0x1bc60680e90382) (w 0xbf40cb411b8c2e 0x71c60683010236 0x20c03780e90382 0xdc364808300ae)))))) (q (q (q (q (q (w 0x3a40e081a10ab6 0x22e416486f880af 0x1bc01b895d17b6 0x70443b81c9106a) (w 0x14d2041c05701d2 0xf7c7c68bd70862 0x18544ac411b8296 0x20c31586cf0236)) (q (w 0x241c4a38877106a 0x6842ad803700ae 0x1a6c07481c90382 0x173202bc01300de) (w 0x21c41080130c36 0xdc0e480570126 0x19342e6405781d2 0x1bc30d87dc80df))) (q (q (w 0xdc0498087005e 0x20e0438f5e80df 0x36f2037c06f0025 0x149466c86150e52) (w 0xdc00985790096 0x2b8c07484610602 0x19341528c690672 0x9ac60c411b80ae)) (q (w 0xc0c08d819784d2 0x3a423082a518d2 0x3454460411b80ae 0xdc4135896f1126) (w 0x34f447a4207853a 0x2fe40328d6110f2 0x1dc43748a2f1422 0x2adc589802f0ef2)))) (q (q (q (w 0x103c30a861b0c2e 0x1b0c47a43d98a4a 0x15b41ec443191e6 0xce4449806f006e) (w 0x116c212829d06e2 0x30ec00980e9040e 0x15ca103c05712de 0x4c1038c850416)) (q (w 0xc0c0f8811b00de 0x15c4498c3b12de 0x4c094820781d2 0xd4450f8d4a8253) (w 0x15e45178c9c87b3 0x2d344db84250e5a 0x1d34292820e8a63 0xdc419c832515be))) (q (q (w 0xf7c1188531050a 0x336430a814d1b7a 0x4a417e89bd07b2 0x1934180806f01d2) (w 0x4a601b8057040e 0xce41b180ab0d39 0x36ec0d48dd8841f 0x83c1b88303050a)) (q (w 0x46c7af864d0462 0x15c180812905fa 0x18546de8157040e 0x81c18082fd19b2) (w 0xf6405580128237 0xc0410382fd0236 0x46c3e680128237 0x339436b80128253))))) (q (q (q (q (w 0x46c1a6837104ce 0x4a2103c05705fa 0x4a617e82070602 0x81e43b86c910e9) (w 0x83e47886c911e5 0xa145a682c91171 0xd845058371005e 0xbf410783010f9a)) (q (w 0x4c3ee86d70ac2 0x15c037811b0252 0x4e01b80e90ab6 0xde43c86c510e9) (w 0x1d22009c3050025 0x14ac7b840578126 0x1be254856b0ad2 0x3a67a68c091095))) (q (q (w 0x2dda08dcb2f0a3d 0x2822094c84b0202 0x55c47142fd8372 0x4a609488d08603) (w 0x239a181c157162d 0xc16468884b0442 0x217a298c1011361 0x52c43045358202)) (q (w 0x23443f9884a8ac3 0x24cc3f7888c8ae7 0x111234eca5d121a 0x111648d895f1a92) (w 0x24ca244c52d0911 0x35d2367c90d151a 0x106a36cc41b19a2 0x1bf62ee86f98f8a)))) (q (q (q (w 0x23344718221108d 0x1bfe278887a8443 0x245a394c52b1235 0x2cf441547378126) (w 0x10cc7c247c59bae 0x245a3eec6430c7a 0x44c46b47f39e9e 0x208600981529007)) (q (w 0x200a43dc43311e1 0x12c42578cc51a0e 0x15ac2168538895f 0x198c3ff48038ace) (w 0x231626c88f89187 0x150e728845d0a85 0x90e68d84610485 0x153c64d8b011591))) (q (q (w 0x2b342298242924f 0x28a2121cbd51ab6 0xad4544492b93b2 0x13d44e18ab692d3) (w 0x1dbe2d7876e936f 0x279c41681a510dd 0x39b447549d98416 0xf6428886c90672)) (q (w 0x213c00989d11c06 0x21bc4a281a30296 0x153c0f981ed03e2 0x2fc04b807c93bb) (w 0x36ec68d8223017a 0xa5c505835d1b12 0x152c2a3854f1c06 0x21da05ec9dd0346))))))))) (q (q (q (q (q (q (q (q (w 0x26f41888207118a 0x380c505810306ba 0x356c0be8d891072 0x2f443388711a36) (w 0x189c2a585470a9e 0x6944de40bd93ba 0xc3c05fc3091ebe 0x153c05e820b1416)) (q (w 0x2fe05f820a817b 0x27a42a58c871ab5 0x34dc413410383e2 0x21da462c823105e) (w 0x21d443882070ede 0x694433476f834a 0x32f400988c50ede 0x40c0be8d1f188a))) (q (q (w 0x7c41b08b390626 0x2764017830f017e 0x2f42a5854f0416 0x2241478d36817b) (w 0x40e5e086be817f 0x21844118bdb11b1 0x2142e646bf91b6 0x98c13386bc8edf)) (q (w 0x98c1338314918b 0x233423c8c2e862b 0x37524ecc8e310ce 0x208c21b80890c3a) (w 0x1e544e687e318da 0xbc23c866f0f2e 0x236c1fe885493bb 0x31b21fec14d13ba)))) (q (q (q (w 0x218408482b514f6 0x22418d49dd9072 0x31b446b88db1046 0x1e5c3ca89cd0fc6) (w 0x27641fe84790cde 0x1a6433089dd0ae2 0xc4c1b78319005e 0x23142a7852503e2)) (q (w 0xa6c0c08013062a 0x30443143158526 0x52c042811a87fb 0x20940178843035e) (w 0x149414d82930626 0x153c1fe8479079a 0xc54009825b118a 0xdbc2bd411b9042))) (q (q (w 0x46c62b89e90782 0x46e462854703e2 0x98c13381ef19c9 0x20c6e242638236) (w 0x153c43789e884cf 0xff62928c06862b 0x231618f896f0b99 0x276641881a510e5)) (q (w 0xd841b8811b15d9 0x208a4eec01303de 0x44c37388cd1772 0x33aa4f3cbef135a) (w 0x24423849f783ee 0x68c42f49f9811a 0x28c60fa8c949453 0x28e6009836315d9))))) (q (q (q (q (w 0x28e2242c0db0909 0x2b341d14a498382 0x29ce0e38cd694df 0x3ac1ce87590df5) (w 0x4c424782d10072 0x1c2c0678701025e 0xe626c819d184a 0x4c2075c627005d)) (q (w 0xe438580150e02 0x13640808b71033a 0xb4624080368073 0x167a1cecc2712f1) (w 0x1e0c337448f9ad6 0x3002337c47916be 0x3d7a37dc82b0d8e 0x20cc61d83110616))) (q (q (w 0x1a6c60086f70d8a 0x52c58a8bce8e03 0x1bec38081c71032 0x20ca37dc0131046) (w 0x8c43c8802f0c36 0x20942678343029a 0x177237dc5370df6 0x23b2380c3f107f2)) (q (w 0x23623acc8ef0afe 0x1efc2e047839a16 0x176c3d88e8c8b83 0x273c20f87a3101a) (w 0x1c9c11d45db8726 0x5545b081570477 0x1e8c5018b8504a2 0x14c1cb875a8f23)))) (q (q (q (w 0xec423e84751b0e 0x15fc696841f0e02 0x27341ef8cf91642 0x26b43cc86c11536) (w 0x11e439d8808883f 0x7160e28e268e77 0x178470685eb12a9 0x266462989308eb7)) (q (w 0x15ba3dfc98d0fe2 0x364448f456f9a9e 0x15da48fc58f0b12 0x3c2208ccbe10232) (w 0x1eca53dc6cb0d8e 0x26343cf85650c5e 0x21ac34d8cee9513 0x22c41678e74951b))) (q (q (w 0x1b243448da50b76 0x17d43b185f70cc6 0x20346dc87b30fc6 0x1b24432885b10da) (w 0x1fc42ddc6630d5a 0x1b2426d84e1131a 0x38c546886b10ee 0x198c364886b151a)) (q (w 0x1b2434540e390ee 0x17de36489a10cc6 0x16e4344468b90ee 0x71c68247638d92) (w 0x16ec24384df1072 0x13244c687f10ec6 0x198c34d86c90d16 0x350a243c0e310ee)))))) (q (q (q (q (q (w 0x71c74944df8992 0x16ee43b80e3090e 0x219c1d2c3a519d5 0x4041788b3d03ee) (w 0x1b9c0d081c91036 0x21c43898745135a 0x1fc434485ad1b4a 0x15dc33186c9131a)) (q (w 0x149441c84d910d2 0x16ec6a184c9090e 0x2182071c0e310ee 0x15da071c0e30026) (w 0x2702243c5791ca6 0x27ba2ddc3511de6 0x13d42bd468b88f2 0x19b63368b7c8ec7))) (q (q (w 0x3a37dc6fb1035 0x28c240dc35b06be 0x1b6c58487ab0cd2 0x3362432c3e107be) (w 0x361c44f48699412 0x24da436c1d103aa 0x21de468884b131e 0x177a121c1bf0485)) (q (w 0x26c24d0c1d103aa 0x27ec1dd49ef810a 0x269c19649fb8202 0x2c64567432d869e) (w 0xc2c4524a318aee 0x2a5e1a78f90951b 0xa2a4fbc38b13ed 0x3c1c386897f1742)))) (q (q (q (w 0x149c2168764956b 0x2d8c26e8b1d1332 0x2fba55dc9ad1396 0x26b43cc81510842) (w 0x2b2621988ce8843 0x302565c1c7090d 0x34ca56dc23d0026 0x137223dc47b021a)) (q (w 0x188c2334ae19722 0x71c7804ae99ab6 0x2c5e0d48b3c962b 0x1d7c15884770cbd) (w 0x1f3c3e487cb0da2 0x95c10d86310bfa 0x320c1da80510036 0x1c4c5028d6704fe))) (q (q (w 0x2d6c3f086c1133a 0xac62bf8df707ea 0x27a431d85e9153d 0x267442c848f171e) (w 0x1b0433186650fa6 0x1b242d78b83131a 0x13cc26484a9109a 0x13b44278acd07de)) (q (w 0x186442a84f510ae 0x214c42388510afe 0x211c30f88470c46 0x13d426f885687eb) (w 0x11dc1ee885888ef 0x13cc42784f509da 0x2241ef821887bb 0x17a440c828f086e))))) (q (q (q (q (w 0x21644f48be51632 0x20fc429884f0bee 0x185c42b88550d92 0x2b341fa83dd0c4a) (w 0x132427a84f3109e 0x10dc1478b4c8433 0x20fc044861710aa 0xf7442983f50c4a)) (q (w 0x2c6440c82191086 0x13cc42789e9159a 0x20fc0448bc288ef 0x70431288191072) (w 0xfd44278acd1632 0x11dc42c83dd10a6 0x17de4278c850342 0x14945de898b1071))) (q (q (w 0x215c279884f0bee 0x216410c884309ea 0x4ac55745f788ee 0x2f2c41c82431032) (w 0x1b0c2fb88550bd6 0x210c1ef847710b2 0x13d442b884f0432 0x4ae1fa83dd10a6)) (q (w 0x16bc10cc6c90f5d 0x214427a885710aa 0x27a458843dd8256 0xf7427a8acd09e6) (w 0x1b0c4c943dd909e 0xf74264885710b2 0xf7442c866309ea 0x13121eec4f510ae)))) (q (q (q (w 0x80417880f9095a 0x1c4c3a2861b107e 0x1b0c1ee80131082 0x2164428885310ae) (w 0x116c4dc43f58c2a 0xfd41ee884f1702 0x11dc6208ab688ef 0x185c30c83f507ba)) (q (w 0x11de4e78cf687eb 0x20fc1ef81a10d09 0xe2c65b80f90c36 0x18544298c57108e) (w 0xf7469389e90742 0x2282256c3f5109e 0x1c0412a82d30cca 0x167c2ee865f10ae))) (q (q (w 0x2a6c3f1869919ee 0x1e5433089cd133a 0x14745a387c30f2e 0xf7c25684c108de) (w 0x211c30a88530afe 0x315c1d0838b078a 0x149442888451076 0x213c1ee8d2713d2)) (q (w 0xd6435e43c587ea 0x55c2f488391086 0xf7c66786fd0296 0x68430a88530afe) (w 0x2144212884f196e 0x15d42308819010e 0xf142a38aad108e 0xf1630b83dd07ea))))))) (q (q (q (q (q (q (w 0x21421faca0310a1 0x190c42985af0c3a 0x1cd2256c6c917ce 0x16bc0438437051e) (w 0x2144423883f0402 0x210430e861f0c42 0xf1442a86c90026 0x27c61a88388bef)) (q (w 0x1b245f3871110b2 0xa3c042885310ae 0xfd22fec3c510aa 0x17f421b88470c46) (w 0x21043648085051e 0x17dc1e288550026 0x2f6c41c43f590ae 0x10dc61e8859013e))) (q (q (w 0x189c42888470b5e 0x21541fa802f0c4a 0x215c2fb8853078a 0x36e45fa84ac87eb) (w 0x109442c898d0fa6 0x15dc2bd852513d2 0xf7442781c91016 0x12b61e288550d92)) (q (w 0x215c25683f51031 0x277467383d887eb 0x12b61a88a8d0622 0x32345c48c910259) (w 0x17de0098be51562 0x315c423838b17ed 0x72440c814b0742 0x20e42fb89e90a8e)))) (q (q (q (w 0xf7442784ad0382 0x12b61fa83c510aa 0x17446198623108d 0xfd41ee8d130296) (w 0xf1442a88590d8a 0x20640e088390342 0x36ea2fbc4ad0392 0x184c29d830b1e76)) (q (w 0x17dc2bd8af90622 0xfd41e283dd109e 0x5dc59e43f5895a 0xa3c0754177810e) (w 0x211c30f885317ce 0x26b4227877702ee 0x215442c86c50e26 0x10940d084ad078a))) (q (q (w 0x15dc0e488190aea 0x28ea1fac3dd07ea 0x20e440c8d450292 0x15dc4e481a10392) (w 0x10941e2884707ba 0x119a256c3f51086 0x396a2fbc401190e 0x20e442c86c50686)) (q (w 0x17dc405824313d2 0x21041ee884f095a 0x21541fa88430026 0x203c25e44ad878a) (w 0x1f6c384838b145e 0x10dc04381491e0e 0x6840e488391032 0x15d42bd87e90a4a))))) (q (q (q (q (w 0xf744278847095a 0xfd442183c510aa 0x1b141a18b72895b 0x17f413688588bfb) (w 0x21041e28855056a 0x5242ba84ad0026 0x213c3f4883907ba 0x2162136c3f51086)) (q (w 0x210442a86111e6a 0x272441c81490026 0xf14256826d0c26 0xfd442183dd109e) (w 0x3a6407c839c8bfb 0x15dc4e481a10bfa 0x213c256826d0c26 0x4c42083c507ba))) (q (q (w 0x2ba2136c3f51086 0x11242298e99077a 0x210c1ee884f089a 0xf1442a86c907ea) (w 0x21621dec26d10ae 0x20e42bb89e912d2 0xdfc6a28a9d0392 0x21041e283dd109e)) (q (w 0x215c1fa88430026 0x38bc67544ad84da 0x17f61e083cb1376 0x119c57c81a102ed) (w 0x12b468d88190bfa 0x26b422787450eee 0xf7442782b50e26 0x215c36483f51086)))) (q (q (q (w 0x1094009884104da 0xf1442a83bd108e 0x21644b48838877b 0x213c22689e5177a) (w 0xfd442180131082 0xf742bb826d10ae 0xef46438ab6895b 0x12b625683dd0aee)) (q (w 0xbc5dc8627108d 0x20e440c828f0292 0x12b40d081c10392 0x1c4c3e9844f0c86) (w 0xef442885af131a 0x1b241fa8843084a 0x9b442b83c510aa 0x113c70780ea877b))) (q (q (w 0x9b442b86c90e26 0x5240e488190342 0x210c2bd81c11072 0x21541ee83bd07ea) (w 0x30cc42344ad878a 0x20e440c8149095a 0x15ec0d081c10392 0x9b442b86c9077a)) (q (w 0xf1442a83f51086 0x4c6e8426d87ba 0x1ae42f48aa0877b 0x2e2c3cb83391536) (w 0xf7611883df1a5a 0x12b629385291435 0xad40a7c231029d 0x215c0c088548a53)))))) (q (q (q (q (q (w 0x3d222fec6cb0d9a 0x6841b882e3053e 0x136c45882088c23 0x350c34485630abe) (w 0x1ff43f8879f0cc6 0x2162104c6c7131a 0x2d5a318c6c70bfa 0x1ddc26480f9150e)) (q (w 0x26b46258b8508de 0x18c40498433163e 0x8bc57382ec8c77 0x280c3d1828d04a2) (w 0x43c5a088511ba6 0x21344228b8501f2 0x2832321c7130e8a 0x64431188510402))) (q (q (w 0x2c7c3a2846f0c86 0x18c400988410e26 0x36ea321c1571096 0x1a161888bcd0616) (w 0x212c31d8643108d 0x1045d3463b82ae 0x5fc13d883d0c82 0x8a40ae85e90aa2)) (q (w 0x29b43c68ab118fa 0x343442a8ce7050a 0x1a1451c8611107e 0x25dc79d8c6906e2) (w 0x213c0d08f4d0e32 0x2332020c84b0c62 0x36d20aec823010e 0x2b46d982450c36)))) (q (q (q (w 0x3020bfc3510026 0x5fe009817f047a 0x2c1c57a87790839 0xf0405c86a3197a) (w 0x33ac1c58b370756 0x374400380a50c52 0x2e60bf8013005e 0xbc3668ca70e0d)) (q (w 0x236c52b873e8757 0xeae01783ab1d4e 0x1242b7807f1b99 0xeac0de844b110e) (w 0x68411481531cfe 0x2342024c0131ba2 0x1221d5c8db0d9a 0xaa41a88a1f0c46))) (q (q (w 0x303405c817f142e 0x1984120825f047e 0x129450f88a50342 0xc4c4df869317ca) (w 0xaa40f7826119ca 0x336c003820d142e 0x4c1a880c104b6 0x212a024c1e902fe)) (q (w 0x27dc4f840b98c62 0x1b3426a891716a6 0x1494367423f8bfa 0xeaa12fc02f0286) (w 0x97c5f78013047e 0x54c3148dd1005e 0x684120817f181a 0x1a4c5f28a1f114a))))) (q (q (q (q (w 0x9846728313137e 0x1240a1835103de 0x295a11fc0130182 0x217c1c581f719d6) (w 0x17f436684d516a6 0x188c653425f8026 0x2fbc1d5825f10be 0xbc00981531ba2)) (q (w 0x30340248143047e 0x287c45281a102fe 0x339418989bf0d26 0x4c06081ef04c2) (w 0x1e8428f404986a2 0x362c02283d50716 0x242a11fc5250286 0x1143f283d50f12))) (q (q (w 0x336c15480070cba 0x374423c823f142e 0xc4c02481c10392 0x19845f28ce50d26) (w 0x3044df8261114a 0xd4450f801302a6 0xdc2022c1e903de 0x1261a88013079a)) (q (w 0x8fe41a81ad126d 0x97e185831107b1 0x3c7457643cd808a 0x2cb21eac01306e2) (w 0x20ba225c73114d2 0x20d42e689e31246 0x129675380851032 0x1b8c6f5444b8896)))) (q (q (q (w 0x6742c1870b0402 0x112e00984a50896 0x1a1c31e8661148d 0x1c2c386897d0fb2) (w 0x6742d786c9051e 0x237441188db11ae 0x37442258d3b161e 0x54c1ea81a1005e)) (q (w 0x4c1e6817f06a2 0x112e30c88cc87ab 0x210446b8a430726 0xf340a98d3b161e) (w 0x4c0bf81a107aa 0x8a43718ef4894b 0x8040ce89b10e16 0x135430c8cbc89ab))) (q (q (w 0xaa430a82748adf 0x20bc428808516e2 0x1141a884a50ade 0x5fc01781a107aa) (w 0x2bb2252c0131ba2 0x4c1ea84a50ce2 0xf561e6817f06a2 0x1e3467385e51a19)) (q (w 0x7246348aed05c6 0x1141a8801307aa 0x50c1fe43d5879a 0xb8c5368a3f1562) (w 0x4c0a98aed0ce2 0xf341ea817f06a2 0x24d42d7887687fb 0x28fc49b8ca71262)))))))) (q (q (q (q (q (q (w 0x236c4548840894b 0x129451f82a916ee 0x5fc0178dd107aa 0x32640098153079a) (w 0xff40d083511ba2 0x4c1e683d5147e 0x215408488da894b 0x1bb401d89a88adf)) (q (w 0x21451186d50452 0x217c26a8143009a 0x12c406183b7002a 0x1e2409781310966) (w 0x1d043a1897f0e06 0x23ec468884b05e2 0xd4465389311122 0x35041fe802f0342))) (q (q (w 0x4c0a983d5079a 0x129200ac3bd02fe 0x14fc2b3403b8c32 0x217c3a181451396) (w 0x23c43385b505e2 0x243c26a81bd131e 0x244c48c88f71112 0xec6e388271176)) (q (w 0xff401781a106a2 0x54c1ea83cd1a82 0x541de817f0026 0x30e04284d48077) (w 0x254c04280391485 0x29c0e581650186 0xbc0d083510076 0xf541e68d4107fa)))) (q (q (q (w 0xef40bf801302a6 0xbc5268cc28073 0x1e2c2278a248077 0xe401d83930966) (w 0x35041fe802f0342 0x4c0a983d5079a 0x2b1201cc3bd02fe 0xe442884d50126)) (q (w 0x129401781a106a2 0xe61de817f07fa 0xf545208f931081 0x4c1e6801502a6) (w 0x185c46d40158072 0x185c30e8db48073 0x1141e6801506a2 0x44c0428786802b))) (q (q (w 0xee4688ca71056 0x5602287d10029 0x236446482310515 0x11601788611046) (w 0x60478d86cd187d 0x20ca061c02f0e2a 0x1b2c36688350302 0xbc0618b931056)) (q (w 0x1ed430c88b8825f 0x245441884530392 0x4c64a08093010a 0x54a1dbc6cd14f5) (w 0xd0c4db8a270212 0x39ac4398d15029a 0x214c4a782011cc6 0x3c2415a83130c2e))))) (q (q (q (q (w 0x236433f81810902 0xedc49989410026 0x55c4fd43bd92ae 0x4c46c81c110e6) (w 0x32121e6c3b71266 0x1a2a1eaccb71312 0x13241ea81530212 0x24cc4a083cd196e)) (q (w 0x4c46c82b5076e 0x32dc4f48b3e879b 0xf3442981c719ae 0xef454286c31f2e) (w 0x24cc4a0826f11de 0x214a1fec957076e 0x50c43981c713f6 0x288c04f83d50552))) (q (q (w 0x4c46c8015154a 0x255c1db89331282 0x120461d8cfe894b 0x12944ad86c312b2) (w 0x24cc114895707fa 0x19d464743fd876e 0x135600984a586a2 0x1354477801318bd)) (q (w 0x256c31588b90452 0x1b8c17783fd0d8a 0x4c40808abd0e16 0x1354477801311b2) (w 0x18ac45c86c512b6 0x8a41db893307fa 0x18ac45c831310a6 0x1b1c7cb413187fa)))) (q (q (q (w 0x8c413780c311ce 0x68c43140c38262 0xff6292854f1022 0x2240848c6519f1) (w 0x118428088251086 0x32dc2bc8c81084a 0xf540a9861911c6 0x2e521eac8eb0026)) (q (w 0xff2280cc69054a 0x210c28088250112 0x27a42b68b39079e 0x32dc47183d50a96) (w 0x9bc542820f0c32 0x8c44758013049a 0x32240a943cf8262 0xf044128c570112))) (q (q (w 0x151c4f4856d1a36 0xf5621288eb0a4a 0x42467c8a0716bd 0x142404481531086) (w 0x15dc41284c909ea 0x238c21283d51462 0x23ac1e785710f6a 0x4c41188013049a)) (q (w 0x98e27b8262879f 0xf3c1eac3511b65 0x2aa1e7c2290026 0x2aa1fec1f303da) (w 0x2304150850199ce 0x2b3422a8c85080e 0x13b436b8c3b07fa 0xf3c11484f509e6)))))) (q (q (q (q (w 0x339c30780aa87fb 0x17f62b686d71876 0xdc42a81af0ee9 0x4c6d946119066) (w 0x194a314c36b0452 0xdc41a680e70ca2 0x17f42b686970c52 0x17122b6c229079e)) (q (w 0x109451a89550112 0x2c142e289528bfb 0x1bdc2fe86c31232 0x18642bc842508c2) (w 0x132436b862b0c2e 0x1d0a2e2c01302a6 0x377410082f117b2 0x36ec28886170212))) (q (q (w 0x142426480131876 0x1d0c65780368bfb 0xaa407a82ef0316 0x18a61f7832f17d6) (w 0x236c42a88330ade 0x4c3478943120a 0x2b3c08486288c63 0x242446f8859106e)) (q (w 0x99431886c51296 0x7c41a68f3b06e2 0x13fc18885fd0c92 0x7442e285090a0a) (w 0x339c26481310466 0x4c1fe81530ada 0x246a1fec229079e 0x22440b44ff923a)))) (w 0x149437b847909fe 0x15ec2bb842508c2 0x2b6c9c30622 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,183),(10,16980295867),(14,10847144907794660253719),(17,557135888315051691075982991500),(21,819750800968704143),(23,1425454),(24,118761685926023),(26,1080934836585889873),(27,1135039057962737692),(28,127005807738934),(29,39881505382408466216070057238125207584),(32,7464674526400366164448489207242776),(34,4746544415961650002709907979501600),(36,139100771688608),(37,9150436343705391923329),(43,32341680530503393123622950),(44,126033247002113479417102347),(47,6494024117452704669832),(50,1711436585998450748),(54,594281948618137126052137533466),(55,871585955591930147659150131232),(57,6383294111765882896523),(61,544755279439118145865691332752),(65,6641602578039987363855),(74,1582191371073917348503010435743750),(77,1585329197751664657),(78,7637771781922016583734),(79,139103926231197),(84,842270998598590603),(85,9298276004824792498305),(86,1139547607473242287),(87,86447494099214436525146126),(88,66498631664601462463430801),(89,7674638252319962136712),(90,435806883542358030672054009992),(92,123155503915032),(93,8412557565311149375641),(94,626470203914095002178764800033),(95,279805581928444819058503049233),(96,1139513522277163178),(97,8634085135075839959083),(102,2028471242300489109506482273075206),(104,127242468005662085500534803),(105,8117414157133615882380),(107,103366643605651),(113,1116978477884383260),(115,130307833176253),(116,123155772538913),(117,1695790),(119,8117409665079062012051),(123,517519691585273118271856623762),(126,61149599567608196705159238151102537776),(129,76473745632147224539922592),(131,5111761502069724527681245322559536),(140,75264044999733106697306269),(141,9335174021313803460781),(142,576493191587774490),(144,117659959230615),(145,13577312604388663763017),(148,8264961083725534986290),(149,8523409191281412472856),(150,8855504637148823773366),(151,42041582005198578042040072268585107478),(152,1053913238418612267),(153,562995037089275929),(162,15089733908563463725062),(163,75264118786712700137881800),(167,21270183498708504413061611276277768226),(169,14362787926),(172,1012721392766761445256486690830),(173,1711436585998180381),(174,927841588460568591),(176,8855157802246981025873),(177,12483518599),(179,8855446079355061403737),(180,136355616063566),(181,70728875868538639284846730),(183,562982392705556505),(184,28723617905),(185,3166841946425577600608726120151796729356886022),(186,199027308986435),(187,827030392408698227366784401425),(190,14362001441),(191,16980074671),(192,16980582641),(202,12027678003709698695174),(203,596749970051835241733584781457),(218,6641625096038930120737),(226,1013428677306949777),(230,80273610948643),(235,1026919682631073959),(236,94018043199622),(237,1013429227600052344),(238,1917155),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,194620672491619),(253,74961665921321318558793817),(259,1117024659453255708),(260,309521583996789457366903177249),(261,85772108693537),(262,819750800968704134),(263,1117024661466521658),(264,55012618834602977764950150),(266,932356183070220359),(267,7302553858654636807934968194465862),(268,119305132712040),(272,62266542718687526106284064),(275,70428083376767420421308561),(283,9297807593624872656977),(284,10994736874783114616842),(285,14905446625006609326090),(287,1117015862554853409),(289,1026944424528289937),(292,1053937981860438154),(293,1053944578930204810),(294,8633913996085943459883),(303,139104932552876),(305,9335065929422571151513),(307,7600869300870537412623),(310,123709487775768),(312,94912114091322507063074863),(314,8633923006042299809964),(320,9150666047630171045977),(325,17833426938439130822189073),(328,277328793864097631546246447120),(344,1427416490872854581979107158318139087715090466),(349,8486466127797655748697),(350,8892393607402762928297),(351,6346436650215787995169),(353,9150593984536695742522),(354,102266796671155),(355,100067639189650),(356,139104865837229),(357,102266796662930),(360,76171514127668782677631004),(370,1139547061006074068),(378,1558293301570953227),(379,12987070831177165439005),(380,1139534414742790297),(381,12987016787981905428497),(382,96218878550169),(383,576517383058546767),(384,113262180548635),(385,270248416054083598),(386,67706708906953357392609312),(387,188022394642502),(394,1139534415615557660),(397,100949475365900790123339790),(398,4612194984015327518779),(399,139099832058001),(406,8412557568608946045081),(414,1134992876326101017),(419,5132043909859803348068067643343020),(426,9335169523759611076778),(427,1139547057717428397),(436,1135011022429847708),(445,1585335794821431328),(454,576529478961520719),(456,139102986404021),(460,9335174029558328754288),(461,12027664488512367419398),(462,6862891389401107267606),(463,12027736550504451858438),(464,118761685901513),(465,127008090284233),(466,1044962121573064870),(469,1080987068086100022),(475,128651518361697),(477,1288059731944095769),(478,75264265928263093891588143),(481,136905304703000),(482,1085491219684065304),(484,102815746990234),(486,76473450475182061722755097),(487,76473192180249677116334123),(488,1026924081147371680),(490,139100771762346),(492,1139513522142937256),(494,626471408301416517852845170714),(499,262473514573395310948597170186),(501,121509860958346),(505,1630361895557636173),(506,1013428126208950296),(510,579423948469640480633718693931),(514,12987016787981637378080),(527,2596413379569350503910120593047566),(528,70373710495763),(533,9335110972568892022937),(535,123314603015258981840576578),(536,1135043458022514746),(541,117269494288329120636485649),(542,3858165046749624543627380540409872119138213894),(546,827020117424760866123138695182),(549,132503365599286),(551,3547423),(554,1085492869623087313),(556,1085492868750647441),(559,24830951459),(561,1035951069798907937),(562,1008905284121591904),(564,1080987069898670224),(565,12987016787981905813536),(568,247614305056154502556540813318),(569,5801299041201998564864136048803854),(571,576519581544865862),(573,104584702257689168430972947),(576,136905372737697),(578,14363025559),(579,8412728728487885799577),(580,316942876781513336416477904925),(581,1053968771675086944),(582,112443752373287389384572978),(583,59485062437019639940397353020015870024),(585,56221507621086530896347165),(586,8855504605810728960144),(591,1035949424760234190),(594,76473745650166568637087914),(595,1666390692912095282),(597,5608458770086332391440),(598,14315123814493904764994),(599,103371644007166285533864018),(604,916151798998420677817390448690),(611,74961665925842512922214550),(615,4612167947022185611293),(618,9335174029561348710570),(619,4192710258614144095408718211193115768867061794),(622,123314123386405014953541657),(623,14563647609),(626,14429577351),(627,136904567431383),(628,1693422187488927769),(629,2434136767347830231678982132613144),(632,1026940026482163865),(636,136903627759817),(639,1135043459364692046),(640,76171477063049897672245377),(641,1121521666105114777),(645,1135044010866090200),(646,1117015867454570648),(647,1080949682677350433),(648,819754099772031030),(649,66528037625944),(660,2596457946619690480110059970224162),(664,16624464202816157068238862),(666,247718872374001689),(668,123315045737123898500644930),(669,76171514195249168723312784),(671,123314123386407213708361757),(673,9187505493128194007185),(674,9335079445721696100561),(680,1139536064882999453),(682,138553499295945),(688,100066027552795),(694,41875570485077635957442551146319896623),(695,8855256894083166822423),(696,9335174022963675127968),(697,67706561197879582607540250),(704,136355885244595),(705,8855473062466562695215),(706,1117027413601517748),(723,9335151511563211866289),(724,68917073721255861844885649),(733,1139526716752281756),(734,13282160193960348811304),(735,111225787599529900205940815),(736,15053083657681976754216),(737,1139547061341356205),(738,5111781306389901393565158191669295),(740,544988887132012576),(742,1117024658647949328),(743,61479310120979048118855463603131711554),(744,76171514195260714602135752),(745,1117020816129196200),(746,1117024664621220008),(749,316944992623153177490748727310),(755,1139540462124204220),(758,170427993727014),(759,18777556488058128429460754557214982154),(760,7600743172038122463310),(763,8855432569109761081488),(764,277331515939597768003812868140),(765,563012083009773610),(767,104580717400733504317603866),(772,614091104940949280307501441192),(773,118761685942343),(774,940910601039015841510602686524),(775,9298244509317503516841),(776,41875550224947930218708569108662583343),(777,616566683526024983688425119951),(797,4543792111378217412362562374475800),(802,139104060145845),(804,9298239976027773534337),(805,2434166483349566530422012729810991),(806,1974318),(807,130307833077937),(809,138554572636289),(822,8486475169637500330190),(823,3394597274162481569814),(824,1139543209426722990),(826,9335174029561348718773),(827,136355885293748),(828,136355885252788),(829,138554908500148),(830,136355885326525),(832,66498926812497295967461516),(833,623996740063656312877886963864),(834,1121482629079769112),(840,114860719424489438734409757),(846,76171182126842490523484202),(849,1080987069696835665),(850,12766687180663011598369),(854,563013732679901276),(857,31132053730108164133830678),(863,72544183072845150305247286),(864,3473536),(872,14351864145614343323654),(873,270248416926449686),(874,14499438098204019736582),(875,138555110064257),(876,827011653689239581708784320526),(877,14942159955973048975366),(878,15089733908562725388294),(879,13614260138479987195921),(880,70376529477682),(881,3449143),(882,197366028484630),(883,3514655),(884,3547451),(885,6973711533054597242934),(887,125906296438807),(888,14315123789751604543522),(889,1135030261869674529),(890,1134986279256711183),(891,1135043455203942416),(892,1634850650502807566),(893,5756032738070379487248),(895,564565645203929936007949082760),(898,3416349),(903,109420552303951541581463578),(905,3539072),(907,1085491220019650705),(908,123155504037921),(909,563003285641101341),(911,139104597401773),(912,247605539200129040543652315146),(913,67706487500997274375421985),(914,940945656935814670477473579088),(916,1135020362305347662),(917,544997684231667760),(920,1771099123350495215630),(923,1080977167783157775),(924,396364598112100366),(925,50583373832247),(927,16624574905800796888285198),(930,3547447),(931,37783396389387154447810586),(932,32340979549720044529565710),(933,14942159963120948363279),(935,11879653422),(936,13208332681418425950255),(939,123709823770769),(940,1053968769124950074),(941,896344759255329837453257818154),(942,1013428126947156118),(943,14647165200672710262850),(944,1085490669324083278),(945,1121520016703488160),(946,15052993570294320398402),(947,80273610948709),(950,9187491977384999256209),(951,9150666003644001148943),(953,188569935462422),(955,3514703),(957,12322933991431280402446),(958,616562149463711930147339354166),(960,1035908187906162790),(961,1053968768856514614),(962,38689205310397983312052246),(964,3514711),(966,16980476085),(967,940910600448368705852150734908),(968,21269798123012238441691365367435345926),(969,9335174022963675242713),(972,3514715),(973,86446497957022803459268662),(974,86446092011554648097153052),(977,4722830383870988599310),(978,702641815480746012),(979,8634085150470546735193),(980,1116972981198831736),(982,1085492869622636697),(984,3449191),(985,68727597793372),(986,9335174022963675136160),(988,8264934073125571919968),(989,1053922586415644778),(991,5030607101828254327447160433016864),(992,2973999),(994,86446460892362136071905302),(998,9150666023438097121409),(1000,139100771680409),(1002,1666400589724663858),(1003,9187564039373594009696),(1004,3481969),(1006,61149599567608198992587028488545640496),(1007,9187577558973267247304),(1008,3416435),(1009,3449203),(1012,1121521666642018461),(1014,1396172513025081391),(1015,9298240005718076661856),(1017,8855473096552094556231),(1018,68725987016736),(1019,1288059732145324039),(1020,68725986951200),(1021,122408203798455938494070850),(1023,563013732679901244),(1024,1013428677374484683),(1025,67797767510161627584789409332214644768),(1027,112443752373287389384835154),(1028,190221686292539),(1029,123709555286161),(1030,3440768),(1032,579418204928159529598537957390),(1033,4722758341122505392198),(1034,4722848424660461813839),(1037,1026924630164873363),(1039,118761684885527),(1040,1753174),(1044,123314123386405015691821122),(1060,508960090113040416),(1070,1135039061318180942),(1071,247718872374001686),(1074,1427417850839105740554105698394806289617272838),(1076,56221692228169096567693370),(1078,199027308748835),(1085,8855274878243026100282),(1086,1666400588180938805),(1088,819735405792378934),(1090,837749804301860922),(1091,123160135016604),(1093,1292565532004139034),(1094,576520133112619050),(1095,963869287847886934),(1097,132502762291357),(1099,9335174029561080512725),(1100,7822338331537795268742),(1102,1026919683100868776),(1106,1026924081214480544),(1110,1135006073687965820),(1112,2535600816102142132265419658395682),(1114,1117024662808698958),(1115,1121528810581229622),(1116,1117024664687747178),(1119,1925166),(1120,9150670557826466250928),(1121,563016481458970684),(1122,9335169489123115278352),(1123,9150593965844059193473),(1127,563003285104230429),(1138,125355869544583),(1148,4722830402015615115286),(1167,24832032869),(1171,626471714997582534824546246801),(1173,1562782060006268954),(1201,12618036865013211848759),(1202,916151800548483178192161341490),(1203,1117024664419311718),(1205,125359158403281),(1206,1360149213027319825),(1207,139104395567264),(1208,9150621011627119288416),(1209,9150621011629736509529),(1210,7895909108658951888924),(1211,1008909682369298465),(1212,1288131758478589974),(1213,70729097265498520244568235),(1214,3449209),(1215,3481903),(1216,1008908581582118970),(1217,103365838348433),(1218,13872496542763753201752),(1219,126456320278555),(1220,9335079445721964552407),(1221,563016480049291293),(1222,3383424),(1224,1139547607473242282),(1225,70376865300568),(1226,576514084792041504),(1227,927827295346475041),(1228,576514084523606048),(1229,8855473062466563088465),(1230,3481959),(1231,576519583088295974),(1232,199018853261347),(1233,1008908577555275827),(1234,157233853997081),(1235,1026924080610386073),(1236,11142297321521979711530),(1237,1771099123350495248398),(1238,3506304),(1239,32644945066118975328665614),(1240,1734183115005916004366),(1241,10552654602935479763064),(1242,12766281923774676959310),(1245,118211527385238),(1246,810742502202245148),(1247,139104596893867),(1248,1139513522008588434),(1249,1085491219751624864),(1250,188022327394326),(1251,1139513522008596634),(1252,123709823844509),(1253,3514721),(1254,3481935),(1256,15369183352),(1257,1085491219751575712),(1258,24181431311148993462222862),(1259,594280738806801738289658585130),(1260,1053928084376207393),(1261,3416379),(1263,9298276004824792498293),(1264,1008886590141939808),(1265,8486322008206566809616),(1267,62266394973584953698418714),(1268,1139536065151606984),(1269,139102986281120),(1270,1026944424327389391),(1271,1734183115005916004369),(1273,16980418780),(1274,3449175),(1276,247614305056168015556996513807),(1278,7969961829223347151000),(1279,76473708756678421285077164),(1280,972895727079022663),(1281,4722830383871055749134),(1282,3547439),(1284,96218878574749),(1285,139099966382240),(1287,9150593984536427307062),(1288,3416445),(1289,68008792688825782694953014),(1290,102815881175164),(1291,139100771729562),(1292,1135030265225158734),(1293,14315123807345938333762),(1294,896344759624742151614636867626),(1295,16980418748),(1296,1135039057694302232),(1297,139100771664026),(1298,10551893424772149936153),(1300,2029313000838554394646),(1301,3383631),(1302,2892111),(1303,3416411),(1304,9187505493132220563601),(1305,190221686333466),(1306,9298172437973059895374),(1307,9335137992517120303182),(1310,138555109933185),(1311,136355549806721),(1312,1117015865105063990),(1314,13208413754460270542886),(1316,9335169517711760007320),(1317,123155772080155),(1318,1117019166458519654),(1319,1771099121151471960078),(1320,1035930179346415643),(1321,70370891841550),(1322,708174244735713846544371671072),(1323,8855473083357954695207),(1324,138553498763357),(1325,1080987070167130256),(1326,138554573062273),(1327,136351657074840),(1328,8264988119618695200826),(1329,1116992771535577142),(1330,12483526683),(1331,56826413423919739589304466),(1333,70376865202264),(1334,12550840474),(1335,8523422706478341521609),(1336,1364647315633487919),(1337,132506252288153),(1338,2028404384168011861222355525255174),(1339,2170465435547780508135207559380998),(1340,837748700830187535),(1342,11142315338119445266446),(1343,1414163272303042602),(1344,1080977166776803345),(1345,170428262178838),(1348,316950433453541337862360498264),(1349,14020088509751603503133),(1350,1121521664158687392),(1351,2213875031463086571546),(1352,1666385743700254775),(1353,8633918497494601515146),(1354,68916704763853643288092819),(1355,132503701790865),(1356,2213875031463086604326),(1357,3481963),(1359,9335169523762295701716),(1360,13355929156954645553199),(1361,3416427),(1362,139100771729578),(1363,626472622282310626644030046360),(1364,576490992228941846),(1365,1135043459364593742),(1367,1892398),(1368,139104597278907),(1369,14020088508102268911676),(1370,136123914096138966376646545428456040177678),(1371,8486497688185728516296),(1372,8486470663288824971398),(1373,1010197761372883679792179970073),(1375,8523422706478744264861),(1376,13577366650333239574576),(1377,247718872374026262),(1379,972895731106144403),(1380,4612194978516896579613),(1381,1026944424864243865),(1382,1026944424662982860),(1383,1121521666642092236),(1384,4665414777546231610184400822984736),(1385,129758144315562),(1386,1026942225236984008),(1387,134702389682322),(1388,31131869222130632009891854),(1389,139100771705005),(1390,14832787602),(1391,3394534208924291514397),(1392,16617317561419301641822431885672923142),(1393,12148146336),(1394,1080963428049485968),(1395,2028404386284037923462673126735878),(1397,14228807835),(1398,9150431837357522288792),(1399,1558366974286356509),(1400,1135044010866049236),(1401,14564352146),(1403,12322934004626561294353),(1404,123709555318944),(1405,9298276029012973977660),(1406,5132043911673302753455253155807404),(1407,102815948423322),(1408,123709823721632),(1409,139104060383445),(1411,238046415077390),(1412,247613398214211335395356065798),(1413,968389380350853254),(1414,136905573990569),(1415,819750799357165583),(1416,1139547061341618381),(1417,100953940049993599566864398),(1418,1026944424058912921),(1419,1288072925815160849),(1420,123709823754385),(1422,576514084792107040),(1423,70374918864922),(1425,68725986967626),(1426,1288061930698883089),(1427,1292566082363932698),(1428,1121520016703504534),(1429,247718872373968910),(1430,247725469443735566),(1432,1540287703248658454),(1433,13356005721448725102666),(1434,851280396406726710),(1436,1026944424662892697),(1438,1288072926284922897),(1441,98967925956720),(1442,576504186167099418),(1444,109960827576454),(1445,66496823744058005491163275),(1447,247725469443768342),(1448,13577312604388730871887),(1450,12987052816778052313120),(1451,1504246261309030447),(1452,576509136654090262),(1453,3408000),(1455,188022394642454),(1456,1823994135250690054),(1457,12987084341975443939360),(1458,576529479565672540),(1459,1139536065151492249),(1460,2068998919981883390543564107759622),(1461,9335151511563212128460),(1463,576509136654090295),(1464,247725469443760142),(1467,70372435574806),(1468,1288077325875019805),(1469,170434436194342),(1470,8486475169637500305608),(1471,616567892894588977933727752392),(1472,1121520017039089872),(1474,70370489188366),(1475,1288077325875019802),(1478,12617908257),(1479,13208413754460270772294),(1481,1771099123350495215633),(1483,4564057201006207573502769092558993),(1484,1414189110826254383),(1485,13208413748962376736809),(1486,1288077325875019790),(1487,190221686227003),(1489,170430141227058),(1492,203421664428114),(1493,9334894762398550466684),(1495,123708548259985),(1497,102816283861146),(1499,1040450275608510671),(1500,1288072926284955665),(1502,1026944424931295389),(1503,102816485294234),(1506,190223900885021),(1507,1139540463198052540),(1508,1012721393541574235948188811274),(1510,11611119761),(1513,37783101309046965963980814),(1514,123708816728209),(1516,235851150450710),(1519,819740897712545817),(1520,75264044999739703767072925),(1521,1932103069383385102),(1522,139104060407995),(1523,563012083009585200),(1524,851283146125410358),(1525,103366643761299),(1526,9298167937122211668057),(1527,70370891874326),(1528,68727262158908),(1529,11812470845),(1533,11543978038),(1538,7674696810111240904840),(1539,70374918905882),(1541,1010267275345448851108805279782),(1542,16980517037),(1543,1139544860908806301),(1544,1117021358502240355),(1545,1504253408134668358),(1546,32439284269081),(1547,1932092624492707862),(1549,98416425255046),(1550,70370891898894),(1551,842273197621723275),(1552,247614305093061503154592694290),(1553,139104597409979),(1555,157783878459414),(1556,1121521666105204940),(1557,4237315833064222388369022851401518292576829506),(1558,170428262178854),(1560,12618036865563303231567),(1561,576504185160417297),(1562,157232109068302),(1564,576504187979350030),(1565,132503701921952),(1568,1135044011470029001),(1569,1932103070188691482),(1571,544757697290793403921059741836),(1573,508960090381549647),(1574,1693419988130340905),(1576,32644945066119525420056590),(1579,118761685942470),(1580,2089335797133173826439968242941962),(1581,222108463186019),(1582,139104060407965),(1584,1026924630164873355),(1585,114852675792886373922201692),(1587,8855274904080005603375),(1588,132503768924305),(1589,1139543207614587025),(1590,1666395639640449079),(1591,1414190210337841178),(1593,118207567044679),(1595,14020088512500718198876),(1596,103916064104594),(1597,842273197286178962),(1599,129205167038618),(1601,576487143736950822),(1602,8892357587952868188320),(1603,14430118089),(1606,1139547609687875765),(1607,846779546498138282),(1609,138555176919241),(1610,70376529608786),(1611,15369625702),(1615,13060772240176380764199),(1616,1026944420635943057),(1617,1049457474863268041),(1619,8486511180284925698087),(1620,11437247068317661093903),(1621,8412728729037776216221),(1622,68917073748281311054004381),(1627,9335137994166656237728),(1628,16616688715103144019930474951534026758),(1629,8486475167988299972808),(1630,113259361722383),(1631,12322888959833724805134),(1632,111225898279992691517685777),(1633,576504186167099414),(1634,1540279456911474743),(1638,131951865233435),(1639,68010046828691326589157390),(1640,12322934001327489499150),(1642,163425616307353245215308726278),(1643,1085491218744606873),(1644,837768498281513018),(1646,56826413423925238221193362),(1647,842269349062525062),(1650,1139547061005811892),(1651,12550840490),(1652,9335151508261589835914),(1653,127558852591782),(1654,96218677321870),(1656,767592345192441872949510070319),(1657,1085495068377850032),(1660,1504261104783187982),(1661,8301958174457740894356),(1662,6715407572583371096198),(1663,136904902541418),(1664,1134986279055695888),(1666,9298172441827256565916),(1668,56826413423925238221193367),(1670,9335151511563211866284),(1671,1139542659670909103),(1672,136903022723096),(1673,138553297805468),(1674,1135030814645682332),(1675,123705796304985),(1676,1932092074401251350),(1677,1026944424327389329),(1681,74962293209714411527602344),(1682,231453774987314),(1684,117657945169943),(1685,1139544862318485692),(1686,1558304301116940314),(1687,1288072927291588630),(1688,1117024664621359272),(1690,127558852329543),(1692,8855450581309045489808),(1697,8389599320),(1698,1080981022584717456),(1699,190221350682650),(1700,1135035757279961163),(1702,16443400338),(1703,1053939631262097546),(1704,896308694488260742),(1705,1085467577835462710),(1706,8855364996965891448886),(1708,68917073743778261719703712),(1709,8412728725739174199456),(1710,564568667813847565138505597096),(1711,927841582420713487),(1713,14832787611),(1714,1855549574514278488),(1715,1612347497450889254),(1716,7140032177226189380179675566579744),(1718,9298194954321929101383),(1719,9298276032309361516649),(1721,14020088508102268649501),(1723,102816082534545),(1724,9150639029324163661929),(1726,1116991675178483832),(1728,116010692018355),(1730,123155772473377),(1731,1630361895557521450),(1732,1139536065151049873),(1733,10470252679),(1735,1139543211641249949),(1739,138555109974133),(1742,1135039055613829232),(1744,190229135458330),(1745,245128752427216087019908317190),(1747,123615100178949695544115210),(1752,1540297598852866070),(1753,103366643859626),(1754,9335169525961721348268),(1756,68727597662268),(1757,810742502202212376),(1758,1053941280395296874),(1759,70372703862798),(1761,1026919682631098536),(1762,927840490828922958),(1763,8486430115490425069607),(1765,1008919573410086987),(1768,117659959230487),(1769,8486186851289478258711),(1770,100953939941889616323723278),(1774,1035926881885814886),(1775,70372703862806),(1778,1116971880478416921),(1780,1504245711217672239),(1781,170430141227046),(1782,1288061932712206361),(1783,968367938397724810),(1784,1008919572671488015),(1786,238048227287062),(1787,576519582752784426),(1788,1116996623987441784),(1789,14351864157160289263626),(1790,16711983320),(1793,103365838373009),(1795,9150688561780017922200),(1796,103365704155281),(1799,1288055334098911249),(1804,1914089222441812010),(1805,846779546430816403),(1806,12987070839973862440977),(1810,563012083009732650),(1811,1013428677307007121),(1813,8412728726285708402833),(1814,10552672603039532548143),(1816,7708172342585058639872488351555610),(1817,132503769047200),(1820,1396146124410445865),(1823,792729753094307879),(1824,9335079445721964486801),(1825,2213875024314650247182),(1827,767614100285683728870908674075),(1834,797232252337733780),(1836,1558298802887548957),(1838,1026944424863801489),(1839,1693419988130340967),(1841,9187564041576979857568),(1845,75264524628598619060306077),(1846,576493741612130330),(1847,262474119626695491017844785186),(1850,67133518578305132504567109716080394274),(1852,1135043453593067613),(1855,70376529518642),(1856,262473514573395310948597170203),(1857,1288061930967343126),(1858,1771099121151471960081),(1860,391843407506702362),(1861,188031051685910),(1862,108202661326189092844003375),(1863,576504185160384529),(1864,190223900925981),(1868,1040450275608486038),(1870,1288072927291637782),(1875,1080943082922696719),(1877,8633923006042031358099),(1880,136905573605465),(1881,9039746869315570581650),(1884,1062978718367301770),(1885,1134986277444886544),(1890,4722848400468722704410),(1891,4722848401019082498074),(1896,576514083785015322),(1898,9297978721614015414304),(1899,102266795638811),(1900,166029410197518),(1901,355821206349496334),(1902,8264983604474263158880),(1903,9150548933144977547322),(1904,856684733725530249477381898246),(1905,8154420235271450837128),(1907,68727597400093),(1908,1080962878159519856),(1909,594245071879327059109264850984),(1910,1135035756072149085),(1911,576529479901134930),(1912,1396172515172605999),(1915,190222692925451),(1916,1414189110826295343),(1917,1026919682966642856),(1918,837755299107913761),(1919,13208350699117684908079),(1921,1630361895893065770),(1922,104581381609634147943546934),(1923,1288061931168702478),(1925,86445796998753055089745952),(1930,1139544862251368629),(1931,103365905424529),(1932,138554572284001),(1934,1080963428250927248),(1935,927843781712404495),(1937,1288082823701569558),(1938,1288131758478589966),(1944,837755300987248698),(1949,102815948341393),(1950,139100771663923),(1951,68725987016733),(1956,6641625096038661234721),(1958,85772108308513),(1967,810742502202146832),(1968,9298275989428407902297),(1972,9298086840441269624910),(1973,1288055334098878481),(1975,76171181775491893016797263),(1984,614090802635468669987398058016),(1986,9298240005716868702286),(1987,9150395803062139592792),(1992,132503768899729),(1993,70375254450201),(1995,9298212957725321977899),(1996,138550948364315),(1998,10552375358860546015254),(1999,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a32280cc3b0a01 0x15fc10081090dca 0xc4c2888ddd1b76 0x30ec2fec0130616) (w 0x18a41858dc48c53 0x8a42b685010c2e 0x270c61d83cf0262 0x185c55b450187fa)) (q (w 0x54c2bb89d30adb 0xff400989c30a02 0x14ec79d86528a03 0x15dc6fe86130a77) (w 0x4c0a9857b15f2 0x14ec36b46298dae 0x192229dc57b0802 0x20ca318c311069a))) (q (q (w 0x29da31ec8370d8a 0x7fc321c2b7055a 0x197617882ef03f2 0x1b1442a84790265) (w 0x18fc2ec851c8267 0x1d043a187d90f32 0x28d408484790cba 0x4cc4a5890910b2)) (q (w 0x1b1446d4133884a 0xda2ecc01311be 0xdc4142813317c2 0xc4c329857b069a) (w 0x37f4285840f0b5a 0x1b5c2bb85250a76 0xff428085d90c52 0x270a099c3cf0262)))) (q (q (q (w 0x3a345af88e30992 0x1d043a1899d0f12 0x804118810905e2 0x1406189884287fb) (w 0x8c4476843107fa 0x274c30c856c87fb 0xff40a984f5190a 0x1b1447886170eb2)) (q (w 0x9344758f970862 0x8c400983cf0266 0x1b1c45641338262 0x604188830b08ca) (w 0x87c1ec43cf9876 0x28f41a8837119ce 0x28fa1e7cc3b079e 0xf3c1feca5d094a))) (q (q (w 0x8a400981330186 0xf3e00983fc8267 0x67438586e30cb9 0x3a9c252c10107fb) (w 0x1b144a1890510aa 0x129604284a48a77 0x21621fec08507f9 0x14ec4a58909094a)) (q (w 0x252a29dc63d0bb2 0xfd2314c9430d8a 0x14ea31fcdd10202 0x71c0d0813109aa) (w 0x4cc11483cf0392 0x236c36488dc89ab 0x2fac759453b8026 0x1b5c5538351154a))))) (q (q (q (q (w 0x4c1e781c709aa 0x20921e7c1330452 0x71c0e48843094a 0x93447488e10186) (w 0x4c41188013079e 0x20921e7c1330342 0x238406181c907fa 0x684098823111d2)) (q (w 0x197409843fd8266 0x67438584a58dc6 0x135609981a1010a 0x2552068c47d01a1) (w 0x23ea32ec9310d8e 0x60424089090d8e 0x24241a883548d17 0x17a434589070d86))) (q (q (w 0xf3c099822902ea 0x2dc21aac7091546 0x1a3e361894b1e7a 0x1a4e4a586c71259) (w 0x1a3c4a381810902 0xd541e7822909aa 0x4cc0d08085033a 0x1a4c25244d587fa)) (q (w 0x6040998481094b 0x1b0c42b468f879e 0x28f40e3869390b2 0xfd60e383f48d2f) (w 0x1a5c55282a91659 0x1c2c1aa84d50d1e 0x6841148085033a 0x2d3a1aac3fd0266)))) (q (q (q (w 0x2a9451182a90286 0x1a2c25244d58342 0x8a41fe84d5147a 0xf3a252c133079e) (w 0x1c2c74e8a190c32 0xff426a81a1094a 0x1bda252c2290266 0x135425281c90902)) (q (w 0x4cc11483fd06aa 0xf5446f4355879e 0x4c24088dd0d86 0x290436388b687fb) (w 0x4c46483fd11a2 0x28f4189885887fb 0x1b1c189884a894b 0xf54252ca3d094a))) (q (q (w 0x44c0a9810107ea 0x4cc1e783fd06aa 0x4c11481310462 0x30c0e3884287ab) (w 0xff41aa810107aa 0x4c41188133079e 0xedc49940c38452 0x234436388de8263)) (q (w 0x29c44d441338026 0xb5c6a986171bba 0xa1415480c30026 0x23721aac29d0542) (w 0x21621dbc8df0d86 0x68c28783cf8d8a 0x40413643d5806e 0x2e8c177815307eb)))))) (q (q (q (q (q (w 0x21413d872f0dc6 0xa6c31e83fd8026 0x176414282a90ca6 0x1b5c52e80c30626) (w 0xc2c16244d586aa 0x1732347c0130d17 0x7040e482070516 0x69414546998342)) (q (w 0x395446282070517 0x87c06e80d50f9a 0x83c34c82cb05ae 0xa1406180130d1e) (w 0x1f4206ac4d506aa 0x540098aed04c6 0x18fc5c985cc84c7 0x98c0d081c70392))) (q (q (w 0x98e14280130a76 0x13d4165cd8113f9 0x169c16e82630626 0x30c00980d5002a) (w 0x353a06ac4d506aa 0x19d46478ad70016 0x28fc34580130b4e 0xd54137801301aa)) (q (w 0x222c79240d589aa 0x3aac163426394ca 0xb5c00982c506ae 0xd5e137818106ab) (w 0x35c4df86950981 0x360400a899107b2 0x28fc18882c5058e 0xd5e16b801306ae)))) (q (q (q (w 0xd5400a80d71651 0x4c16282c71b02 0x2dc442a435585ae 0xff61fe8085051e) (w 0x21840e48c351045 0xd5a26ac0130382 0xeda1aac26f06aa 0x1bdc34b808516e2)) (q (w 0xd5e0e481a10026 0x12042ec83fd0c79 0x6840e381c906ae 0x24c30c8a1886af) (w 0x4cc52e8b7107fb 0x68451e83130172 0xaa406a837106ae 0xc0a06ac3550186))) (q (q (w 0xd441624355834a 0x1a3e16c80130d17 0x1a664aa86c512a1 0xb6400986310589) (w 0x21431e46318dae 0x1b3e1a686528d8f 0x4c345863101a9 0x352318c0d505b2)) (q (w 0xd34162468f8d1e 0x68c1008ac28dcb 0x36ec4de8ddd0c7e 0xd34188831317d2) (w 0x4c1628617069e 0x1bb631880d505b2 0x2aa239c20b08e5 0x35416c80130dca))))) (q (q (q (q (w 0x4c1db46e58dda 0x21c40d18850876f 0x24c31f8ad9165a 0xedc009861909fe) (w 0x185c162834f061e 0x30c00986ed0dca 0x18c406a82d90552 0x35416c80130d16)) (q (w 0xb1434783fc858b 0x239c36588f28c63 0x2b6408084a48d97 0xaa406186170cba) (w 0x18c434782c50266 0x4c3458a5c894b 0x35416284a505b2 0x80415a8a9881ab))) (q (q (w 0x1c640808a4e858b 0x6ac3eb42d98172 0xff44d881a101d2 0x28f430b865d0402) (w 0x4cc05c81010186 0x5245938dec8267 0x28f4189813287fb 0xedc16284308267)) (q (w 0x129619c80c30626 0x18c606182c5076d 0x2cd443084cf0895 0xc441de82c511be) (w 0x18ac06180130c62 0x22440843bd8672 0x3cc40d7861911c6 0xc4466c835f10c6)))) (q (q (q (w 0x10c447a88251086 0xef625282df077a 0x1bdc10080850a61 0x6842408697076e) (w 0x4c31f89ee8863 0x3d7c6dd8201035e 0xc4c1888be9137a 0xd2c1a6834f0026)) (q (w 0x12960618133077a 0x1cbc371863f05e1 0x186427f808904fe 0x12c37b8201061e) (w 0xef41a684a5076e 0x12e09980c30026 0xef64aa86c312a5 0x185c6ee44a58c2e))) (q (q (w 0xd341a584a50622 0x18c62408ae28a63 0xd7c32885cb1bb9 0x33e443885e9084a) (w 0x244c04484cf1542 0x273454d86310c32 0x253c15a83210e9a 0x255441788ed11ae)) (q (w 0xce406180130c2e 0x1294099804b0a62 0x2141aa404b8096 0x32142e2857c86ab) (w 0x54a252c1330c1e 0x185c6e285fd0ec6 0x4c0558dbd0c32 0x2ae09984610392))))))) (q (q (q (q (q (q (w 0x174a267c1c915c5 0x19441e986170626 0x2ac1358197180a 0x12c26784610392) (w 0xc4425240ab8266 0x4cc02584610392 0xef2025c0ab03da 0xdc40e484810862)) (q (w 0x12c09980c30c2e 0x2ae08088428097 0xa84099c30b1bb9 0x65e0258617053a) (w 0x65c100830b1aa5 0x37120cbc0130096 0x15fc30c830b1b0e 0x4cc13c872d1546))) (q (q (w 0xa8430b819719fe 0x30c0258285053a 0x256c36189588267 0x361c30c84fe832f) (w 0x26a42bf872d1546 0xedc0618285077a 0x185c09981970096 0x26c430b8dc68097)) (q (w 0x684099ccbd0202 0x23344f48cb71016 0x152c58a88470026 0x19bc4714197946e) (w 0x26240a980150212 0x219c42381970992 0x4c58a8619119a 0x153c2a585250186)))) (q (q (q (w 0x24420cbc04b146e 0x65e0cb826b8c32 0x71c0e48133108d 0x4c46685790342) (w 0x238c19c83548267 0x27c5f286bd10ce 0x4cc23088270c8e 0x65c30c80c30096)) (q (w 0x65e1a882748267 0x9e61b0835d118d 0x9d21dec7991011 0x18643b043d3981a) (w 0x60467241338266 0xad402b443183d6 0x29340098a410402 0xd4436583390c2e))) (q (q (w 0x60409981310862 0x1be42f040578096 0x9fc3e085de8863 0x10c2252c2010afe) (w 0x185c52644cf87be 0x15c2f48093094a 0x290409881330186 0x15e009804b0302)) (q (w 0x4c406184a51499 0x12c0c080131482 0x191446344ff8c2e 0x17a40c08279181a) (w 0x12c02b809309fe 0x71c18b40578266 0x60413cc01306e2 0x12a27fc04b00ae))))) (q (q (q (q (w 0x5341ee43918722 0xf361e688528a63 0x4cc025815707ba 0x23b478f84a487bb) (w 0xf7413a88ef1192 0x1abc22a8617162a 0x4c1c885250a8e 0x103c06a80c304de)) (q (w 0x181c2f485950266 0x13fc02b804b0c0a 0x2a841e6804a8723 0x9ec3968aa3162a) (w 0x4cc20780c3197a 0x18142f4859500ae 0xa94142864f0096 0x22462843cd8722))) (q (q (w 0xf34477882507be 0xe4414282a504ea 0x30c13785e90c0e 0xe46099804b01aa) (w 0x2f1c35c86450cf1 0x15c1c8804b0302 0x4046c48dba8723 0x5241aa8e431ebe)) (q (w 0x14444f983cd8126 0xf764de8cd90026 0xf74292867d0a61 0xd746de8cd9137a) (w 0xce41a8836306c2 0x12c0c080c30722 0xaf21c8c0570266 0x151c07389e908aa)))) (q (q (q (w 0xe4415081ed00ae 0x185c47640e78096 0x3c7c1ef89af0402 0x30c00988ef1192) (w 0xc0a15ec133081e 0xc0a1eec5790342 0x109423084cf13b2 0x30c15e809307ba)) (q (w 0xd4419c80570266 0x39c35b85e906c6 0x60417242bd8096 0x12c07382bd0d62) (w 0xc0c66788ee81cf 0x2c0c65b81a114ca 0xaf4358809301ce 0x7b402b81330186))) (q (q (w 0xd8c1a883390722 0x289426a40e78096 0x1ccc6e886e7078a 0x684009827f1362) (w 0x9b423942bd838e 0x132434642e5944a 0x177c46b85750b3a 0x17a433086170c8e)) (q (w 0x60446e86bd0d76 0x2a8c4be8aef0026 0x2184384870b145e 0x4c0e082bd09aa) (w 0x4c46c83710126 0x12c02b81330186 0x12e07383910542 0x162150c2a106e1)))))) (q (q (q (q (q (w 0x2b9c65c805987c6 0xa1c17782ab0566 0x2404476887114a2 0x278c6e9894f1276) (w 0x8040e782130026 0x1b8c38482bd03fe 0x1c344bf827b0e16 0x3540f4827505ca)) (q (w 0x7040e481c704de 0x39c02582a10342 0x4cc04980570722 0x309a025c6170186) (w 0x3c1c14788550202 0x72410385cd0516 0x28fc29d820f013e 0x7a4188830f04ea))) (q (q (w 0x12c06a80c304de 0x98a02bc3710342 0x29944d58c67056a 0x2b1a073c04b0186) (w 0x5450b89c10b76 0x84e0a18a168267 0x208c14789ab008a 0x30c137801311b6)) (q (w 0x4ca022c04b01aa 0x9d44df8a5f0d2a 0x98e04f8013154a 0x27c0d080e70089) (w 0xdc40e382630392 0xa42022c26f01aa 0x3ba4478824f0556 0x2432073c1d31286)))) (q (q (q (w 0x1784573862307c6 0x24b447d88e7194e 0x39c36686350512 0x7fc0ce87091546) (w 0x2dc44d8873103f2 0x30c0e580a70202 0x12c1d581310342 0x15c1b880b90026)) (q (w 0x11451f83130cea 0xad463340578096 0x6f40808b71025e 0xdc40d0826f00ae) (w 0xc4c05c80130756 0x15e022804b147e 0x130401880d7023d 0x26fc35e86951ac6))) (q (q (w 0x2a9450b827504c2 0x28fc1898057002a 0x3541378013008a 0x25ec55240458096) (w 0x23c436688e680af 0x21d4366886a814f 0xeac77c80a681cf 0x276c02580130262)) (q (w 0x30c142827b0e5a 0x9bc06a804500ae 0x20e40808a82825f 0x81c43188610626) (w 0x5240cf41cb8026 0x6740d188428513 0xa26144820f0626 0x2324055c3130155))))) (q (q (q (q (w 0x1f32148c013041e 0xb8c0da8313118a 0x3c1c14581a1043e 0x9ec39986e70096) (w 0xa2414880c3050a 0x1b8c02585a70396 0x9ec39986e70e5e 0x11402b80c3050a)) (q (w 0x4bc04f826f01aa 0x4be0258652808b 0x2bc78386c511e1 0x29740d081c1006e) (w 0x256c3628956815f 0xbbc0fc8ae6836b 0x15bc0e5c39505e2 0x17dc2bb42898026))) (q (q (w 0x54c148c4f50af6 0x23c401a841d0512 0x1b5a144c40f0026 0x72a148ca5d0522) (w 0x23d414881530212 0xa24362877b10b2 0x176436b801306ea 0x18f478c8a5d0c52)) (q (w 0x5820e5c40f0096 0x58620d85e10c66 0x30c0b083e30395 0xa2602581b51e32) (w 0x30b4252862d11e1 0x188c34c82011ace 0xcbc057828910ba 0x4bc127825b0536)))) (q (q (q (w 0x1b8c3d886e70eee 0x1cb439787331546 0x354061828504f6 0x6d436b83130bb2) (w 0x2ba097c04b008a 0x26c4399863f0dce 0x1764061801304fe 0xa2602581a114ba)) (q (w 0x5ce34f86a102e5 0x5cc2ef82ad1b45 0x2b9c47883310286 0x257c01a841b07c6) (w 0x2174382890510aa 0x1de43e38709051e 0x2c1c0ce87310c46 0x8040ff82eb0d32))) (q (q (w 0xdc0e9828903f2 0x7041ab824f0c7a 0xdc432981a10392 0x3c6418981b5025e) (w 0x1b5c2ec862914ba 0x12c06a80c3008a 0x188c1a78610808b 0x12c2ec82010d32)) (q (w 0x4bc53f88f0825f 0x176402283390186 0x2752097c9db0096 0x1b1414784371a92) (w 0x188c42e80c3025e 0x18f42ec82010d32 0x2bc0e5412f8096 0x2be02581b507c6)))))))) (q (q (q (q (q (q (q (w 0xd3c01b81af14a9 0x215401a841b015e 0x1dc413d828f050e 0x4bc39687090e7a) (w 0x11406180130c7a 0x1a64311885d1e32 0xd602585d90402 0x1ddc057c3df02c1)) (q (w 0x9ec39687331546 0x6d478c80c3050a 0x29740e4862310ba 0xf7c0da412f8096) (w 0x1ba413888f082c3 0x10c43bc86350e8a 0x10940b0841b13aa 0xc4432982690046))) (q (q (w 0xd40e486cf025e 0x80434c862310ba 0x1b5c02283390186 0x12c0da8a5d0bb2) (w 0x54c6f585d88047 0x297436b857b09ea 0x9fc39786e30026 0x12c01182890186)) (q (w 0x15bc08483ce806b 0x1762097c5d90026 0x37f456a416185e2 0x2ca44dd857715f2) (w 0x3e4097815309ea 0x1b8c144803502c2 0x4c011827f0e5e 0x12c52e86d70186)))) (q (q (q (w 0x8e02586d70626 0x12c189830f0f99 0x114011835d06c2 0x3ba43668464806b) (w 0x39c1fe80b882c3 0x30c00983ab014e 0xd8c1a883390096 0xd601a80450046)) (q (w 0x9ec1c586390839 0x7dc4bf89cd19d6 0xad419087490e9a 0x3ba42888dbd1b8a) (w 0x4c311831119b2 0xd4419c804b0186 0x114011835d06c2 0xad4100874882e7))) (q (q (w 0x33642888dbd1bba 0x278c1478a568397 0x72a134c27f04f6 0x4c0b981cb8622) (w 0xd741b083510672 0x72a0b9c0450046 0xd841a883390026 0x72e022802306ba)) (q (w 0x26f428883cd1b89 0x72c31185c719b2 0x4c01a81730b26 0xd8c1a883390186) (w 0x114011835d06c2 0x7241aa85cc806b 0x5ce0258a3f0186 0x259c31180af1169))))) (q (q (q (q (w 0x273454d827f0402 0x534192874d12fe 0x83c103855b02e6 0xd451f853b1172) (w 0xce4011835106c6 0x8e02580c3008a 0x11242e680891169 0x15e457e8a3f1632)) (q (w 0x27cc58089eb0aee 0x12c51f86d70046 0x188c1628966806b 0x149456f83df116a) (w 0x30c1078173006a 0x27c10388b90a76 0xd602586d7147e 0x15c0f781e904f1))) (q (q (w 0x1612022c35104ea 0x9e42d3829b092a 0xd419c81ef03d2 0x9bc06a8a3f008a) (w 0x1f3202bc04b0dae 0xa7c3b740af85c6 0xdc40e4876e82e7 0x15c68680af02e6)) (q (w 0x28fc02280350672 0x12c06a826f0dae 0x15c431e40358046 0xd2022ccbd010a) (w 0xd7433a40578622 0x2bc0428f5e815f 0x8c02581c90d8e 0xb120b9c057006a)))) (q (q (q (w 0x15c46ee8a1f0672 0x14440498dc50c46 0x4c05783d919b2 0xd4011804b0186) (w 0x12c329817300ae 0xc4c2298b9680af 0x72414d885d06e2 0x30e0f486c70126)) (q (w 0x5ce0f8831f0089 0x299440c89e30a69 0x9bc0098b0f010a 0xc4c04f826f04c6) (w 0x32f431181a106c2 0x30c06a81730392 0x12c011803500ae 0x20ac3668ea680af))) (q (q (w 0xa7c0b0409f810a 0x52453040c38536 0x39c080885f0286 0x6840e181bd0172) (w 0x39e00983ab06e2 0x39c1b0831102c1 0x3546f88623194e 0x8c04f80c30026)) (q (w 0x15c01a8a5d015e 0xe6452e40e78096 0x23c4109885e82e7 0x70c05c864b0202) (w 0x25440b983710342 0x241448b862314ae 0x30c07386cd1286 0x8c06a8093013e)))))) (q (q (q (q (q (w 0x4c1d581310cfe 0xd402b8a5d015e 0xd840b040238096 0xd652e831106e2) (w 0x12e49886cd12a1 0x40c0f887930235 0xdbc10f8495054e 0x27e0a4888a80af)) (q (w 0x7243da8e411461 0x15e02b8370815f 0x30e1b0835d0f99 0x7cc0f681f10c91) (w 0x23c436288f481ab 0x2adc1e58af081cf 0x15dc2bd861f093e 0x12d2081c4f50c3a))) (q (q (w 0x187c42e83930ee6 0x4c011810302a6 0x4bc34c85d90402 0x8c081815308f2) (w 0x40e011861d0026 0xd8c022820b0e71 0x13d428281530bce 0x1ed405780130992)) (q (w 0x370c75c40458206 0x1141888af9001a 0x40c0578ae50046 0x1ad41a3404584de) (w 0x1143008acf0aee 0x40c3da802304de 0x1141b08056808b 0x11608180af04de)))) (q (q (q (w 0xce415a814d151d 0xc541ec8cd90402 0x23544f98a1f127a 0x7cc1c081ed03e2) (w 0x4c081861d008a 0x11601186150046 0x211a02bc6150045 0x21442128819017e)) (q (w 0x18743da80af0ae2 0x54c02b88551442 0x114427884104da 0xbba022c0230026) (w 0x1c2c42186e3156a 0x2141478b9d002a 0x215451081531ba2 0x213413688191072))) (q (q (w 0x6840098841108a 0x11424081c10392 0x46e30e80228207 0x1a6408082011655) (w 0xb2c099412f8d8e 0x4c00a84f50616 0x2b42098c0450382 0x2dc20b9c01318ce)) (q (w 0xad4011861f197a 0x40c097813102e6 0x6840e484810236 0x394068412f808a) (w 0x3460a480fb0572 0x39619d82af0645 0x234c46580d118b1 0x2324145822f0456))))) (q (q (q (q (w 0x2c3c411828f04fa 0x235a068c01304de 0x25fc07280d10c3a 0x1c24385870d13b6) (w 0x4c44648f070292 0x236c2ec8861161e 0x8c1378013025e 0x12040e081c90342)) (q (w 0x3a12022c103008a 0xa9437b81010352 0x1a4c57182850dae 0x2caa068c045076e) (w 0x1bdc081c0850202 0x1a4c06881a10392 0x81a068c045076e 0x153c08081571452))) (q (q (w 0xb8c69586bb0a76 0x83a097c35d0046 0x14d429d41318c2a 0x2b8c33881430342) (w 0x9bc097813114da 0x1b2442a412f8046 0x5ce42b86150263 0x4be0228023025e)) (q (w 0x5ce011804502e5 0x54084866f041d 0x202c6ad84c902a6 0x153c4f48d5d040e) (w 0x4c292854b0a8e 0x14ec0b981f303de 0x15c78e81c9008a 0x5ce068812f04de)))) (q (q (q (w 0x2c0435d8acd1c0d 0x1140b985771632 0x3c740e4835d03e6 0x344097826f00ae) (w 0x80430e896681a3 0x15c01180d10a76 0xb243e640d1808a 0x4c0688316825f)) (q (w 0x185436b40d1808a 0x215a0b9c0450046 0x53436941318262 0x1acc4b341cb8a76) (w 0x53419c853b0236 0x4c5768351041e 0x3440f58a49040e 0x14ec0808173008a))) (q (q (w 0x40c2e640d1808a 0x80406881a10392 0x46c022853b12ce 0x8c02286150262) (w 0x1b5c184812e808b 0x1141878023008a 0x116022831300ae 0x319a068c30b02c1)) (q (w 0x32f463f82d9182a 0x2adc4438bcd02f2 0xd435e81a10d2a 0x187c0f783610e3e) (w 0x297430e804b0402 0x11402b83ab0046 0x34201ac1270026 0x15c01a804b8622))))))) (q (q (q (q (q (q (w 0xc4c05c4035808a 0x12a01ac045006a 0x8c01a80d18c06 0xd6022805714ba) (w 0x15c52e80d10045 0x15c02540d1808a 0x3d472a4103808a 0x2c03485570626)) (q (w 0x19cc56983eb07fe 0xd8438f825b0d7a 0xd4068810303de 0x1140118a5d0c3e) (w 0xd84025403580ae 0x31b41de87e481a3 0x198435e852508f2 0xeac1b0871f0c06))) (q (q (w 0x29c00981530046 0x11452e8035002a 0x15c022804b00ae 0x8c02b8a3e8047) (w 0x186c51f4023808a 0x193201ac023005e 0xad410740458046 0x269438586e305de)) (q (w 0x4c408081c1040e 0x11429d8371038e 0x8c017817f006a 0xa5468787cc80af) (w 0xbc02b82990526 0x309c59241038046 0x4c4081820f0202 0x14ec2e687cd0612)))) (q (q (q (w 0xa6414a8293052e 0x15e011802f00ae 0xc640b2820b0739 0x46e1fa8d288207) (w 0x132427a8b5f02a5 0xc2c1ec8cd8824f 0xa5c14983110206 0xbc02b83130236)) (q (w 0x153c4e441038046 0xc4418589bd025f 0x2c9466c413180ae 0x113c1858dbb1ebe) (w 0x13d409380150f16 0x4c08d81030262 0xc4c14b82930622 0x40e011802f00ae))) (q (q (w 0xc44009830b0a21 0x8c01780570526 0xbc149804b0206 0x12e02b81810046) (w 0xbc60a80ad014d 0x4c0c083ab0046 0x68402b83130172 0x23c2053c04b06e2)) (q (w 0x309c47788630926 0xc4c0c0811b12f2 0x4c05681c90342 0xdc405381c100ae) (w 0x2b6011802f0096 0x2b435f86271199 0xdc405381c90382 0x8c01780130096))))) (q (q (q (q (w 0xbc31080570302 0x8c45f404b8046 0x29e1b5804a80af 0x14940a6892b1a59) (w 0x36f41b189bd0672 0xbc3138dc500ae 0x12c1b0835d0046 0x2bc051828280af)) (q (w 0x370c0eb800d0012 0xbc313805713e6 0xd741b080a70046 0x30a02bc3110096) (w 0x12c011802f0c36 0x81c08d81ca8147 0x12c1b183390c36 0xbc02b80a3061e))) (q (q (w 0xd601a80578046 0xd402b818101a1 0xc4429d40358096 0xd741b08511008a) (w 0xd60258013006a 0xd741b0831119b1 0x15e0258351006a 0xd402b861b041d)) (q (w 0x8c017804b06a2 0xd430d86d6806b 0x29d2025c023005e 0x7f410282351db6) (w 0x1fc34c81b510ba 0xacc31286210c4e 0xc9419182830556 0x217c4ed81f7039e)))) (q (q (q (w 0x39c6f681490e12 0x28241a6803707aa 0xce4510811b049e 0xbc1b883130ca6) (w 0x176452e804b0046 0xde01a80450c52 0x2b9c65c823500b1 0x52415582b31db6)) (q (w 0xcbc0fe820501ce 0x1b8c0e982a905e2 0x21c384870b165a 0x189c0da885d162e) (w 0x194c1b6824f0c42 0x6843148023005e 0x17640e3811b1442 0x18f402581c105a2))) (q (q (w 0x1a6452e80370392 0xbc3128035008a 0xa4c32940378046 0x8c0178045006e) (w 0x9743294037806a 0x3a0a02bc035006e 0xdc11482b5013e 0x46c329823d01ce)) (q (w 0x2a3451081c105a2 0x176406a80570626 0xd4011802f14ba 0x8e02280370096) (w 0x31e201ac437017d 0xde19980070026 0x306c2538b0b1251 0x254c01b87a901c2)))))) (q (q (q (q (q (w 0x8c154880d0fc6 0x307a01bc62112b2 0xde19b80370026 0x3a2022c0231689) (w 0x1a12025c1a11412 0x156c7a687190356 0x1660118cc280af 0x294a04fc0231359)) (q (w 0x2e1c2ff40a38046 0x2b60118c32814f 0x7440e981cf0e7d 0x2fe2668b088173) (w 0x21d2061cef1005d 0x35e44ab40d181c6 0x8c1ef875a81ab 0x8c23c8eee81c3))) (q (q (w 0x14cc2fa8b6481cf 0xf8429141038046 0x54423d413182aa 0x5ce610841a82c3) (w 0x47415a82771551 0x24c6e241798046 0x6d6011856a82ff 0x1a1a0e5c0230acd)) (q (w 0x8c34441d78046 0x816011864083d7 0x1aa2103c0230d4d 0x8c2b4420f8046) (w 0x98e01185648427 0x2c72138c0230d55 0x8c5bb42798046 0xa260118b6e850f)))) (q (q (q (w 0x2632145c0231025 0x8c4c942918046 0xa9e01187128543 0x2d6a155c0231019) (w 0x8c36042b38046 0xaf60118bee8573 0xbfa162c0230d21 0x8c4cc42cb8046)) (q (w 0xb66011899e85a3 0x3302172c0231929 0x8c4ca42ff8046 0xc7e0118b648607) (w 0x38c2190c0231871 0x8c641433b8046 0xd560118a02868f 0x3b421abc0231855))) (q (q (w 0x8c3c2435d8046 0xdb60118e8e86d7 0x39b21b7c0231f25 0x8c6df43918046) (w 0xe760118d688733 0x377a1d5c02314d5 0x8c3d143b78046 0xf160118b1e877b)) (q (w 0x2d8a1e6c02313ad 0x8c60343cf8046 0x476011811c87ab 0xe321eec02311f1) (w 0x8c60e438d8046 0xf8e0118df687c3 0x12221f5c0231119 0x8c40a43f58046))))) (q (q (q (q (w 0xffe0118b8487fb 0x1ba218c02316b1 0x8c370406f8046 0x11ce01189e688ab) (w 0x3b1223dc0231f01 0x8c63144818046 0x4a601181288913 0x882249c0231005)) (q (w 0x8c18242218046 0x12560118572860b 0x3b1a24fc0230fb9 0x8c3c844a58046) (w 0x133e0118a88894f 0x176a20fc023083d 0x8c73f44d58046 0x14160118aba89ff))) (q (q (w 0x1efa298c02310c9 0x8c21045358046 0xac601182b08843 0x53a23bc02308ed) (w 0x8c294414f8046 0x14dc621809e8047 0xd447198d0e8a53 0x159633181ea8a77)) (q (w 0x14dc1a1833b0649 0xad41434325829a 0xae42bf8e188677 0x159e48989150687) (w 0x23b22b4c4c90541 0x46a2b5c8ef05b2 0x16bc6b3456f838e 0x23b477f88c88ae3)))) (q (q (q (w 0x1e24662457391de 0x9e22c2c479013e 0x2124471459d8a4a 0x21ca2d3c8f111ce) (w 0xad424045bb834e 0x171e6b184c28b8b 0xf522e5c1b104f1 0x69c13c45cd829a)) (q (w 0x262c46f898911a2 0x132429288d511ba 0x23422e9c8c910c2 0x13f427a88410b96) (w 0x132429285d30b97 0x14942e545d390c2 0x16722e5c8610992 0x23544c488d10992))) (q (q (w 0x21045d588228b3b 0x16740d081b10366 0x235434d898911a2 0x6ce6a188de8363) (w 0x13242e588dd0362 0xb8c33b41b190c2 0x6c426481b31562 0x137c46e41b191ba)) (q (w 0x132429682788b97 0x234427e80e910c2 0x9e20d8c1b109ea 0x2c6441145d98992) (w 0x14b443041af835e 0x21842e981ae8bb7 0x9b446a8acd0362 0x6c42e941af89ee))))))))) (q (q (q (q (q (q (q (q (w 0x172c54f88de8ba7 0x13d427685790806 0x100e46a8acd0ba6 0x23347838627161d) (w 0x174c58c84030f36 0x2b3404f86e7035e 0x6c4464886111aa 0x6c61be8f9e835f)) (q (w 0x72a201c84911b5 0xa443cf852d034e 0x218426481af11a2 0x173400a88c8835f) (w 0x6bc0a988610bb6 0x17366c4882289db 0x17fa2e9c6231199 0x5346e88b670856))) (q (q (w 0x1e645af80151192 0x132446a809f0f12 0x23440d7815310c2 0x1e24745414d89da) (w 0x6bc0a984ed813e 0x132479f88d08bb7 0x37422efc8df10c2 0x5342ed85df0a12)) (q (w 0x350c46e41af835e 0x13240a688df035e 0x6be5ec809e829b 0x177e0a985db9ba2) (w 0x137c46e84f50a12 0x13242ef44df8992 0x15140e085788bbf 0x237c46a85df0a9e)))) (q (q (q (w 0x2f8a2a2c14d09be 0x284c46c815d084a 0x362424382f9013e 0x153c2a281bb0856) (w 0x53446a84df11be 0xb6e16d833085f3 0x1b440aa82f50335 0x172413c83b1095a)) (q (w 0x1b9c0d7810d0222 0x237a17ac09f0f32 0xbd4352852b002a 0x1e64183831311ba) (w 0x234c0a9809f0f12 0x234426488cb10fe 0x149434042f585f2 0x2eac46f442b829a))) (q (q (w 0x298c26781d689bf 0x31a446d842b09be 0x6b4411834f00ee 0xbe4468814d0992) (w 0x4f405b442b91ba 0x1dc069818b013a 0x101404d88cd1046 0x14943758b1111b6)) (q (w 0x172413c88df084a 0x272c3f8842b0fea 0x13f446e809f0522 0x132446a82f509e2) (w 0x27617c88d1029a 0x6c403b8c8d188d 0x1aea05bc3590706 0x62c25180f505ce))))) (q (q (q (q (w 0x34e0a6835901a6 0x3d61ac817b05b5 0x50c15e80f9098d 0x3bc57980f5030e) (w 0x6ac28680d306b2 0x53417c88d11082 0xd6435d84a10cee 0x30a2069c525029a)) (q (w 0x235429280d3016e 0x21041b78153029a 0x132413c82f911a2 0xbe446888410356) (w 0x32342058c46816f 0x30a427785530d7a 0x7bc03d40d386b2 0x167435d867705ce))) (q (q (w 0xd6405b80d30362 0x54c0d5814d11aa 0xbe4468884106de 0x27442081ab1daa) (w 0x27617c88d10992 0x2de0d583131081 0x149417c85d911a1 0x2de17c88d1016e)) (q (w 0x154427d86a502a5 0x6ac42085cb11be 0x27c13c87890f32 0x132446a8525016e) (w 0x2de17c88d1029a 0xd8c15086610d75 0x13240d980d38992 0x2de05b88dd029a)))) (q (q (q (w 0x167c12684110bc5 0x23643c185ad005e 0x185432888d70c36 0x1ec442488db0c2e) (w 0x109415c8a9b0556 0x132417c88d105a2 0x3d65e68bfa81df 0x6ac468854f17bd)) (q (w 0x1734468413d9082 0x5ee46a81a7034a 0x6b446841b3827a 0x6cc430854f05b7) (w 0xb9c07a882285cf 0x4f609e81b310c2 0x5ee07a817b10c1 0x6ce0bd8bdf1081))) (q (q (w 0x2f541b189270d75 0x21040d981ab11a2 0x4f40d088d502f6 0x2ce409f8cfa82f7) (w 0xd8c42088d10aee 0x68446a81a9035a 0x4f60bd8823027a 0x208c09e81a510c1)) (q (w 0x3974411413d82f6 0x69c0d2884111a2 0x5ee43088d50346 0x237479d898b1191) (w 0x237c0d0831317f6 0x208c0bd8525027a 0x21840d18841034a 0x15da07ac0f502f7)))))) (q (q (q (q (q (w 0x6840d688d105f2 0x316a0d9c0f51046 0x54c07381030ff6 0x235c5378a631a86) (w 0x224147872b17a6 0x2fec46e82fd115e 0x236c23484670626 0x4f446f88cb11a6)) (q (w 0x109407a882302f6 0x23340d9840111aa 0xb9c4498bfa85cf 0xb6a173c17b0342) (w 0x11b217ac1a11386 0xbd4200813d0aaa 0x32ac41188d512d6 0x3d40bd88d505ce))) (q (q (w 0x153458a42e78366 0x23540d982e705b6 0x3d607a882302f6 0x208a0d9c9cd0571) (w 0x15ec5de845d0352 0x5ec0d088d50aee 0x5ee17c80f51082 0x21040bd81ab11a1)) (q (w 0x6fc71540f581ea 0x6fe46a82f902f7 0xb6e0e08d591391 0x2ef42a6844d1ab5) (w 0x54a16dc1c105b6 0x2bdc21b841d0c16 0x15245f0877d02ba 0x23540df85771046)))) (q (q (q (w 0x15da173c8db05f2 0x1fc472f42f5995a 0x237453188db0522 0x236c0b8877705ce) (w 0x4bc46f81c111ae 0x10940bb412f85f2 0x2fc28e41718aea 0x11e4165811111ba)) (q (w 0x1e640a98c4102c2 0x27c6ad86e70f12 0x153405183af08b6 0x574292854f177a) (w 0x7044e18577119a 0x234c46b812f037e 0xbe407a88d510fe 0x374455f8170817f))) (q (q (w 0x6fc4118b3d0f5a 0x2fc17c80f511aa 0x27c3bb86e7119a 0x197c1698002825f) (w 0x2d843d581f50cb2 0x3140aa801f0a36 0x1dec1cc8cf90836 0x208c0ae8b3d1772)) (q (w 0x233407a88cb10fe 0x1f8c04f87770dce 0x233441184370556 0x166409788db037e) (w 0x188c05f412f817e 0x4643f440bf825e 0x5241c841198382 0x5c60d0896e825f))))) (q (q (q (q (w 0x6fe0c083670b85 0x348a169c08506a9 0xc5c0e388870bce 0x181c0f481ef0d7a) (w 0xd844b7829d0302 0xad40ab8e8885cf 0x6fc17482e686c3 0xb9e0ab85c4837f)) (q (w 0x186448942e9805e 0x10165a48ee286cf 0x76177801d05d9 0x3a205c3991191) (w 0x287c208c309061e 0xd8c0b88c6b0e32 0x69c437442b8342 0x10c059444d925e))) (q (q (w 0x10e15284590712 0x2302059c73b10c5 0x6041be86050802 0x10440744181854a) (w 0xe262158171089a 0x1006184830f0019 0x10464f081a70f49 0x10c77180290169)) (q (w 0x100403e8411007a 0xa940c0817101d2 0xe240d08d85089a 0x221417387ba807b) (w 0x380c30a802f11ca 0x27840d680108087 0x68402188e50023 0xf450a83630712)))) (q (q (q (w 0x4c09e81710d36 0x1c62021c1710802 0x68401e836318d2 0xd8c50f40438086) (w 0xf601e804300fb 0x36f2021c07d0899 0x144a03eccd905ce 0xb84006417189a6)) (q (w 0xb0a0c0c371043e 0x5e41ff42c38626 0x55c4bb802f05cf 0xe262a788e706c6) (w 0x2cc0d1866f1085 0x46c105880b0992 0x5f40748013027a 0x3a429289e9002a))) (q (q (w 0x213c0d1886e8167 0x2cc68d8d5a8857 0x3a42a3854b0856 0x2a9a059c1a10416) (w 0x2a343c682e30bca 0xdc410f8db308ca 0x4040d583890092 0xd8c09e8043007a)) (q (w 0x684059854f0026 0x10431d88428087 0xa9c1488a050fa6 0xf4292804310aa) (w 0x153c1b18977005e 0x55c1e2403d8166 0xe240d5884308f2 0xf40be80151ba2))))))) (q (q (q (q (q (q (w 0x14940598013027a 0x7dc0ee85aa807b 0xc4c3a28deb0592 0xf04537817d054e) (w 0x27a458a80bd0796 0xf40d081f112de 0x4c09e8d850a96 0xc2439d8cd88087)) (q (w 0x2f4537817d002a 0x152c292838114e6 0x4f401e81a1061e 0x10e6c280430026) (w 0xc544f481a51059 0x287a021cd850086 0x33640a583910672 0x36240f981f107b2))) (q (q (w 0xc54009813d061e 0xf6021803d175e 0x9f2021c69b1755 0x37ec37881f9051a) (w 0x327c32d40498322 0x1243d582d5185a 0x474115822f0db6 0x42c0c684810722)) (q (w 0x1d143f1833b021e 0xad415382ab140a 0x2ce07a87f48093 0x2f617c88d10992) (w 0x2104614836f02a5 0xbe446888d50a06 0x174c2198038827b 0x132417c88d105a2)))) (q (q (q (w 0x34c0a6403981ea 0x4f446e82790a4a 0xbe446887f511be 0x173a069c0f50992) (w 0x110429387e30a2a 0xb4413c82ab07c6 0x3d446588d30f06 0x28b46ea413d91b2)) (q (w 0x233421a8089036a 0x3d4126813d0c46 0x180462e4089915e 0x237c1f780890aa6) (w 0xa8c07740898cfe 0x181435e83650a22 0x3d421988db1b1e 0x5342a982f911a2))) (q (q (w 0x1e0c1f140ef81a6 0xfa446c824d0072 0xe645780d307ae 0x180446c824d0685) (w 0x188c20688d70bd2 0x109407788cd0072 0x1324044882300ee 0x237c0a68553016e)) (q (w 0xbe446880d3115e 0x234407a84c905a2 0x1a54607403985f2 0x237c0a685530072) (w 0xe605e80b701a6 0x17a446b82290685 0x1af43128c8f11b2 0x154c1ac8c8d0c42))))) (q (q (q (q (w 0x1dc05988de80ef 0x23440a684c90362 0x1de01c80d305f2 0xb44221861b11b5) (w 0xbe446880f50992 0x1dc0db88230072 0x10f203bc09d029a 0x55c1d8801f021a)) (q (w 0xc1c0d783990a4e 0xacc16889f5145e 0x13240a982790556 0x3d4465887f11a6) (w 0x34c1f782f911a2 0x2362044c0771192 0x148c30f865707c6 0x13c02888cd064e))) (q (q (w 0x28bc4ed8157011a 0x27607a83990566 0x1b44282843b0129 0x3fc07d809d0dba) (w 0xb441cc83b70a4e 0x232c43f88d304f2 0xbe446884c901ea 0x1dc464803904de)) (q (w 0xe604484fd1082 0x2da03bc62702b9 0x1a5433b40398072 0x27624b847e8113) (w 0x3d4466840311a1 0x2de08481ae8167 0xaaa05eced511a1 0x12ac41540d38fc6)))) (q (q (q (w 0x43673c893681df 0x5ca09ecd19013d 0xaca0a6c77b086e 0x155a0d8cab31422) (w 0x16542cb86b906c6 0x25240ed8af083bb 0x76e2c98387070a 0x2522115c3df1bd1)) (q (w 0x156c0ee422f971e 0x7761c2838713e6 0x197c0f080c90db5 0x15fc3358341046a) (w 0x161c35681b10bf6 0x235415a88ff112a 0xa3615587e30026 0x252430f8c771281))) (q (q (w 0x11ac26489111bfa 0x7b40ee88ad04f2 0x1ff43cf81f303e2 0x187449e42a38522) (w 0x1c9439589410593 0x7b40ee88ad0ac6 0x25240d081f303e2 0xc4c14289491a86)) (q (w 0x6ac1a7884f06e2 0x1ff43e9855b089a 0x14ac15181a10522 0x7c40f681dd115a) (w 0xa32151c94503e6 0x2a0c616810503fa 0x277c189884f192e 0x14ac18e86ad1222)))))) (q (q (q (q (q (w 0x1d1447588ad11aa 0xa8c4a281dd054e 0x7b40f9801303e2 0x22b42958c4a820b) (w 0x7740f981f1128a 0x7f66fe84c903da 0x25040fe861f1221 0x397c16441fd820a)) (q (w 0x25246cb82910fe2 0x2514082894103fa 0x11bc172410583ba 0x13240fd8b7d0afe) (w 0x156c1c086631a86 0x18544a081dd115a 0x7c408286171bba 0x252433f81f303da))) (q (q (w 0xbc20eec40f0626 0xa9c3a282010dde 0x7b40f886171bba 0x41430d88bd03e6) (w 0x9ac0ee801311aa 0xa3c1694105820a 0x13244e4886e83bb 0x1ecc6a185250a6e)) (q (w 0x49a0fdc105125e 0x76c4e88dfd1ba2 0xaac4fa81fb1292 0x25142f5869b0026) (w 0x49e082892f0c32 0x49e093861f1281 0xf6430f807d01d5 0x7b40f98127129a)))) (q (q (q (w 0x1f600988d503e2 0x49e0098eff11a9 0x129c07c875d0235 0x23fc44a838b072e) (w 0x1f4488809311aa 0x175c082892f005e 0x7c4009861d1bba 0xe4c49081f303da)) (q (w 0x18746ee807d1222 0x76e0f981ed03e2 0x109431b86511289 0x16542c985a316ae) (w 0xae44e682ab0f62 0x23541aa82850402 0xbc03e89110126 0x37740ed81fb8026))) (q (q (w 0x7c40f681f30c3a 0x277c321865a83b7 0x7cc09385b70b36 0x23fc2c381f103da) (w 0xaac3f187b111aa 0x1f448883970026 0x41449784e71292 0x7f61a78370824f)) (q (w 0x248447583d9024d 0x13541de81fb14fa 0x7b404988d50402 0xa9c50281f303e2) (w 0x1f44888013005e 0x2d2093c1db1282 0x3d7c0e48371069e 0x14142828f11d6))))) (q (q (q (q (w 0xac012827d14fa 0x7c404981f7041a 0xbc1538a0503e6 0x414497807d1222) (w 0x185c4a281db1282 0x7b40098127127a 0xae1c5822a804b 0x49c49e80250b56)) (q (w 0xae44e681db1282 0x1f448885930b22 0x49e3128025805e 0xa0c05a834f0495) (w 0x940f882971c06 0x28ac2648d6483b7 0x20b4233877b0af6 0xcc016802703b6))) (q (q (w 0xe041c583ad000a 0x16bc31585d7070a 0x41449784e71292 0x1f448881271bba) (w 0xb60f981ed03e2 0xe0423382190af5 0x24bc2738949070a 0xce315807d020a)) (q (w 0x226404b805f0421 0x1d7408a81170272 0xb40198297062e 0xe1c1c283810b5e) (w 0x139c4a480250026 0x49c6ee8105125e 0xb60f981ed03e2 0x28a019c61b0049)))) (q (q (q (w 0xb40d081c70236 0xcc4a2801311aa 0x2502016c105125e 0xb6012802d0c42) (w 0xe0404bc625156d 0x13dc2bb802500fa 0x7cc18b8105125e 0x24bc273801303da)) (q (w 0x7240414025820a 0x7cc01680250273 0x41449781f103da 0xa22012c07d1222) (w 0x3d7c0e4857b0992 0x235401989450636 0x377465f84250726 0x7cc0f8888f024e))) (q (q (w 0xae44e6891103da 0x940098105125e 0x7cc09c402d80fa 0x41449781f103da) (w 0x4e6016807d1222 0x7c403e80831221 0xb601681f303da 0x132432b876d045d)) (q (w 0x44c1448ba3096a 0xcc4a28139005a 0x1ec40938ddd0726 0xa9c155874513ea) (w 0x1f44888025111e 0x4c46a8105125e 0x7cc0f681f1070e 0x612016cd89004b)))))))) (q (q (q (q (q (w 0x2d2a019c06100d2 0x5ac5494061836e 0x3dac418406998f6 0x3a9c5f3883680fb) (w 0x2582041c19d010a 0x6ac421410597da 0xd3c0588370824f 0x4e610082f08163)) (q (w 0x25e20b5c2a70e8a 0x296a0dbcf9d00c2 0xcc02d84230c32 0x2602019c18500c2) (w 0x29940cf851f02f2 0x6dc0d080f50066 0xf142d78e7880b7 0x15cc4788b6b0fbe))) (q (q (w 0x3d40bc88ed11ce 0x50c0cc819f0c32 0x1b9c3cc87b100b6 0x189c017809f0556) (w 0x11bc07c8005023e 0xe0c06d8d4d0742 0x12ec62b8499093a 0x187c2428623096e)) (q (w 0xad4692405b8026 0x1e04442857f0556 0x5ac01740618f76 0x18408b862708c6) (w 0x188c23780f901ea 0x16c30f84850026 0x1fe47cc417981b6 0x109415e830516d6)))) (q (q (q (w 0xa408b84230c32 0x184440418581f2 0x16c1f68179030a 0xe0c06d8d4d08de) (w 0x12dc25d8c570932 0x4c30f84850c46 0xaf40a1806880b7 0x4c06d80f90c4e)) (q (w 0x3a2030c61f00b6 0x45c21187190162 0x277a034c1a10052 0x15fc1728ab10626) (w 0x78c0f281e70f02 0x184034811f0f76 0x36c6a6846f07da 0x315c24c849d0706))) (q (q (w 0x121431184b70976 0x18602d80130c3e 0x1c92034c15f0065 0x108c30c8ccd084a) (w 0x21cc1eb87fd0fa6 0x26428e83c5178a 0x1a46c28a590de6 0x1e6414881a11562)) (q (w 0x1ac63d4069813e 0x2962035c2bd0286 0x1864212821316d6 0x1e7c525806b0846) (w 0x28c03f82bd0522 0x1ac09b803280d7 0x47c03482bd0286 0x126402d8061000a))))) (q (q (q (q (w 0x315c6a68383093a 0x4c06d846f01f2 0x187c24284bb096e 0x108c40083ec8067) (w 0x160c0b58b0e80b7 0x1b9c03e80830146 0x15dc0d0802f013e 0x126c24c862316d6)) (q (w 0x114c4f684510892 0x16e012805b084a 0xa408f81c50141 0x36c07c862700b6) (w 0x121425d84b70026 0x2b742ba40298066 0x36c0198485096e 0xa630f802880b7))) (q (q (w 0x2b2c2bd849913d9 0x15da030c025038e 0x16c4f68499026e 0x47c0198485096e) (w 0x36c0098029000a 0x1b7c5604029804a 0x80416c40338886 0x2f34184800c80b7)) (q (w 0x269c5334069804a 0x47c035c025069e 0x12f2041c00502be 0x55c17340998052) (w 0x23ca050c8d711da 0xad418988f1148a 0x2322058c20105e6 0x28405880f5076e)))) (q (w 0x4c15587b10dc6 0xe2c01780f90106 0x47c0148bb70c4e 0x18640098005024a) (w 0x4c00281250132 0x4c002811f0276 0x107 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,8264798949741574537249),(9,183),(10,16980295867),(14,93702598165046504173453352),(17,309517352276665844811805614114),(18,229),(20,14161666199),(21,1504311684130005039),(22,139103321661585),(23,1425454),(24,118761685926023),(25,37783101309056309732311057),(26,34155954825249060334985233),(27,74961887160650264221007992),(28,14564114486),(29,39881505382408466216070057238125207584),(30,1139534415615197217),(32,7464674526400366164448489207242776),(33,1139513520800604305),(34,43433863675930),(36,279804674459222268203969560609),(37,1008902535409500193),(43,136899399000097),(44,43433863675926),(45,481941789675544623),(47,6494024117452704669832),(48,1013428677575827609),(50,1711436585998450748),(52,756691059329867915),(53,6899902025021552533650),(54,594281948618137126052137533466),(55,106394769969700992501547040),(57,6383294111765882896523),(59,819751349112979471),(61,544755279439118145865691332752),(62,86446829827249105673650198),(65,932331444663107723),(68,16443449524),(74,1582191371073917348503010435743750),(75,8154433776310459891887),(77,1585329197751664657),(78,14564376787),(79,428),(81,2147663886),(83,856740954015589664296890794010),(84,842270998598590603),(85,1121498565689401367),(86,43432856993809),(87,1139547610225057937),(89,8855446074959027961910),(90,435806883542358030672054009992),(91,48384350543897),(92,247723820377620494),(93,8412557565311149375641),(94,9298167919527609155616),(95,123707273224246),(96,1139513522277163178),(97,1396211548909396023),(102,2028471242300489109506482273075206),(104,1117024659453222940),(105,371),(106,9150666053128802877545),(107,103366643605651),(112,109417084870027133808402474),(113,1116978477884383260),(114,1414162722144362522),(115,68727597711447),(116,123155772538913),(117,1695790),(119,8264825971336050040848),(122,12214255649),(123,517519691585273118271856623762),(126,61149599567608196705159238151102537776),(129,68727262289997),(130,9298276029016866521177),(131,5111761502069724527681245322559536),(134,1135043460572577885),(140,1121521666642010269),(141,123705259122711),(142,32439284351002),(144,117659959230615),(145,13577312604388663763017),(147,837753100084658209),(148,1008906382290452530),(149,8523409191281412472856),(150,8855504637148823773366),(151,32989308706845),(152,190221015179275),(153,1139529465531351196),(156,1396172513025056790),(158,47834259308566),(162,15089733908563463725062),(163,75264118786712700137881800),(166,55497560983919755425553331417147121678),(167,2535566149850446600698311792255010),(169,14362787926),(172,1012721392766761445256486690830),(173,1711436585998180381),(174,927841588460568591),(176,12766687287315572318227),(177,12483518599),(179,8855446079355061403737),(180,136355616063566),(183,562982392705556505),(184,544997684231807063),(185,55497297280407560090479289735984594958),(186,199027308986435),(187,827030392408698227366784401425),(189,1026944424595398801),(190,14362001441),(191,7600869300870536617999),(192,8412562068910239817867),(202,12027678003709698695174),(203,9335106446426121814188),(215,5906292758),(216,563012083009683516),(217,335),(218,1585320401054597152),(223,139104395567159),(229,1585320401323098144),(230,80273610948643),(235,1693419988130267224),(236,94018043199622),(238,508963386433069073),(240,14905419600110310195234),(245,206716307144808),(250,194620672491619),(254,102816149667997),(258,1657386792527724592),(259,1711436585663037532),(260,309521583996789457366903177249),(261,85772108693537),(263,1711436585663037500),(264,55012618834602977764950150),(265,1585320401323032608),(266,932356183070220359),(267,7302553858654636807934968194465862),(272,7600896327964785492000),(275,70428083376767420421308561),(283,9297807593624872656977),(284,10994736874783114616842),(285,14905446625006609326090),(287,1117015862554853409),(289,1026944424528289937),(292,1053937981860438154),(294,8633913996085943459883),(303,139104932552876),(305,1585320401323098192),(307,7600869300870537412623),(308,747788327763868571996120236046),(310,123709487775768),(312,1711436585662906428),(314,8633923006042299809964),(316,53332488683552),(320,9150666047630171045977),(323,3691397142),(324,48384350666807),(325,391858252860178502),(328,413),(336,8121122904),(339,432),(341,420),(344,168798166894700920821188868643951332343842),(345,416),(348,424),(349,8486466127797655748697),(350,2147696662),(351,6346436650215787995169),(353,8265105217606986178618),(354,14021083914122044071965),(355,100067639189650),(357,56630755123279),(360,53332220182560),(364,58830784872486),(365,1026944424528699549),(370,7785431122),(371,265742617738952726),(372,95664692748343),(378,8412728726288862544029),(379,12987070831177165439005),(380,123709622239286),(381,12987016787981905428497),(382,96218878550169),(383,13577312602188029493265),(384,113262180548635),(385,53332488618016),(387,188022394642502),(399,68727262249052),(400,43435675926542),(402,114860719424487788259008541),(406,8412557568608946045081),(413,3959873558),(414,1134992876326101017),(417,59380809392170),(419,26391433527334),(426,463901001410535438),(427,517249969260297448407461202620828797698114),(430,53331481591834),(432,47832715681824),(435,132506587021390),(436,1135011022429847708),(437,3579082729849721454614),(438,43432856961041),(445,1585335794821431328),(454,68726658097231),(456,32989308706842),(460,3959685134),(461,12027664488512367419398),(462,871585959134056320822714048544),(463,12027736550504451858438),(465,127008090284233),(466,1044962121573064870),(469,8121024600),(475,3959685142),(477,1288059731944095769),(478,463901001343385614),(481,136905304703000),(482,6174687258),(484,102815746990234),(486,72544035498868367010684970),(487,1585320400450592800),(488,1026924081147371680),(489,76473450475214502752567470),(490,6174728218),(494,463919145969901590),(496,2147721230),(497,58830449360938),(499,262473514573395310948597170186),(501,59380809195562),(505,1630361895557636173),(506,30226724455986042302103581),(510,481941790816600143),(511,1745010702),(512,125355869544587),(514,547233880043450850055872970886),(517,837769589873180686),(520,8264843986837359869985),(527,264950301936689644872428437518),(528,4966318099),(535,123314603015258981840576578),(536,48384350666774),(546,827020117424760866123138695182),(549,132503365599286),(551,3547423),(554,7785300018),(559,24830951459),(562,1008905284121591904),(565,12987016787981905813536),(568,247614305056154502556540813318),(569,7600878292671192629274),(571,58829241442374),(573,74962256181087482048905248),(576,481917599077490714),(579,8412728728487885799577),(580,14020088509751939129436),(581,1053968771675086944),(582,112443752373287389384572978),(583,59485062437019639940397353020015870024),(585,8276094665860160089353458796740640),(586,8264961083723386978330),(591,7464550728467797728579036809797680),(594,481918149437284378),(598,14315123814493904764994),(599,103371644007166285533864018),(604,916151798998420677817390448690),(619,4192710258614144095408718211193115768867061794),(622,123314123386405014953541657),(626,14429577351),(628,1693422187488927769),(629,2434136767347830231678982132613144),(630,14563336214),(632,1026940026482163865),(636,136903627759817),(639,7785340978),(640,136901680381976),(642,123314123386399516724035609),(645,1135044010866090200),(647,1080949682677350433),(648,819754099772031030),(649,66528037625944),(660,563008782595235866),(664,170158133145859495819728945311153234526214),(666,614087780984840282234478526496),(668,123315045737123898500644930),(669,1139513522210070688),(671,123314123386407213708361757),(673,9187505493128194007185),(680,1139536064882999453),(688,100066027552795),(690,206716575621224),(691,8634112167667311427626),(692,14563614836),(693,8634112156669644849190),(694,8892326057807338651848),(695,123705863102487),(696,13208413754460539248678),(697,886435798775119776134115835951),(704,136355885244595),(705,8855473062466562695215),(706,5906292791),(723,72543814246066556087255072),(724,68917073721255861844885649),(733,1053928081825996833),(734,13282160193960348811304),(735,111225787599529900205940815),(736,15053083657681976754216),(738,481917599413035034),(739,8154433776309922652310),(744,76171514195260714602135752),(746,1117024664621220008),(749,963870386016682071),(758,170427993727014),(759,18777556488058128429460754557214982154),(760,7600743172038122463310),(764,277331515939597768003812868140),(765,563012083009773610),(772,614091104940949280307501441192),(774,940910601039015841510602686524),(775,9298244509317503516841),(777,616566683526024983688425119951),(806,1974318),(822,8486475169637500330190),(829,138554908500148),(833,623996740063656312877886963864),(846,76171182126842490523484202),(849,1080987069696835665),(854,563013732679901276),(863,72544183072845150305247286),(872,14351864145614343323654),(874,14499438098204019736582),(876,827011653689239581708784320526),(877,14942159955973048975366),(878,15089733908562725388294),(881,3449143),(883,3514655),(884,3547451),(888,14315123789751604543522),(890,1134986279256711183),(893,5756032738070379487248),(895,564565645203929936007949082760),(903,109420552303951541581463578),(907,1085491220019650705),(908,123155504037921),(909,563003285641101341),(912,247605539200129040543652315146),(913,67706487500997274375421985),(916,1135020362305347662),(917,544997684231667760),(923,1080977167783157775),(930,3547447),(931,37783396389387154447810586),(933,14942159963120948363279),(935,11879653422),(936,13208332681418425950255),(939,123709823770769),(940,1053968769124950074),(943,14647165200672710262850),(946,15052993570294320398402),(947,80273610948709),(955,3514703),(957,12322933991431280402446),(961,1053968768856514614),(964,3514711),(967,940910600448368705852150734908),(972,3514715),(973,86446497957022803459268662),(974,86446092011554648097153052),(979,8634085150470546735193),(982,1085492869622636697),(984,3449191),(985,68727597793372),(988,8264934073125571919968),(989,1053922586415644778),(994,86446460892362136071905302),(1000,139100771680409),(1002,1666400589724663858),(1007,9187577558973267247304),(1008,3416435),(1009,3449203),(1014,1396172513025081391),(1015,9298240005718076661856),(1017,8855473096552094556231),(1018,68725987016736),(1019,1288059732145324039),(1020,68725986951200),(1021,122408203798455938494070850),(1023,563013732679901244),(1027,112443752373287389384835154),(1029,123709555286161),(1037,1026924630164873363),(1039,118761684885527),(1040,1753174),(1044,123314123386405015691821122),(1060,508960090113040416),(1076,56221692228169096567693370),(1078,199027308748835),(1085,8855274878243026100282),(1086,1666400588180938805),(1097,132502762291357),(1099,9335174029561080512725),(1102,1026919683100868776),(1106,1026924081214480544),(1110,1135006073687965820),(1112,2535600816102142132265419658395682),(1119,1925166),(1121,563016481458970684),(1127,563003285104230429),(1138,125355869544583),(1167,24832032869),(1201,12618036865013211848759),(1202,916151800548483178192161341490),(1206,1360149213027319825),(1207,139104395567264),(1208,9150621011627119288416),(1209,9150621011629736509529),(1210,7895909108658951888924),(1212,1288131758478589974),(1214,3449209),(1215,3481903),(1217,103365838348433),(1218,13872496542763753201752),(1219,126456320278555),(1224,1139547607473242282),(1227,927827295346475041),(1229,8855473062466563088465),(1230,3481959),(1232,199018853261347),(1233,1008908577555275827),(1234,157233853997081),(1235,1026924080610386073),(1241,10552654602935479763064),(1242,12766281923774676959310),(1246,810742502202245148),(1249,1085491219751624864),(1250,188022327394326),(1251,1139513522008596634),(1252,123709823844509),(1253,3514721),(1254,3481935),(1257,1085491219751575712),(1260,1053928084376207393),(1261,3416379),(1264,1008886590141939808),(1265,8486322008206566809616),(1268,1139536065151606984),(1274,3449175),(1276,247614305056168015556996513807),(1279,76473708756678421285077164),(1280,972895727079022663),(1282,3547439),(1284,96218878574749),(1285,139099966382240),(1287,9150593984536427307062),(1288,3416445),(1290,102815881175164),(1291,139100771729562),(1293,14315123807345938333762),(1294,896344759624742151614636867626),(1297,139100771664026),(1298,10551893424772149936153),(1303,3416411),(1304,9187505493132220563601),(1305,190221686333466),(1314,13208413754460270542886),(1317,123155772080155),(1323,8855473083357954695207),(1324,138553498763357),(1327,136351657074840),(1329,1116992771535577142),(1330,12483526683),(1334,12550840474),(1339,2170465435547780508135207559380998),(1340,837748700830187535),(1344,1080977166776803345),(1349,14020088509751603503133),(1352,1666385743700254775),(1353,8633918497494601515146),(1354,68916704763853643288092819),(1355,132503701790865),(1357,3481963),(1361,3416427),(1362,139100771729578),(1365,1135043459364593742),(1367,1892398),(1368,139104597278907),(1371,8486497688185728516296),(1372,8486470663288824971398),(1375,8523422706478744264861),(1380,4612194978516896579613),(1381,1026944424864243865),(1382,1026944424662982860),(1387,134702389682322),(1389,139100771705005),(1392,16617317561419301641822431885672923142),(1393,12148146336),(1397,14228807835),(1398,9150431837357522288792),(1404,123709555318944),(1405,9298276029012973977660),(1407,102815948423322),(1414,136905573990569),(1415,819750799357165583),(1417,100953940049993599566864398),(1419,1288072925815160849),(1420,123709823754385),(1425,68725986967626),(1428,1121520016703504534),(1432,1540287703248658454),(1433,13356005721448725102666),(1434,851280396406726710),(1438,1288072926284922897),(1441,98967925956720),(1448,13577312604388730871887),(1450,12987052816778052313120),(1455,188022394642454),(1456,1823994135250690054),(1459,1139536065151492249),(1460,2068998919981883390543564107759622),(1468,1288077325875019805),(1469,170434436194342),(1471,616567892894588977933727752392),(1472,1121520017039089872),(1475,1288077325875019802),(1478,12617908257),(1479,13208413754460270772294),(1484,1414189110826254383),(1485,13208413748962376736809),(1486,1288077325875019790),(1487,190221686227003),(1492,203421664428114),(1495,123708548259985),(1497,102816283861146),(1499,1040450275608510671),(1500,1288072926284955665),(1502,1026944424931295389),(1503,102816485294234),(1506,190223900885021),(1508,1012721393541574235948188811274),(1510,11611119761),(1525,103366643761299),(1528,68727262158908),(1529,11812470845),(1541,1010267275345448851108805279782),(1542,16980517037),(1544,1117021358502240355),(1545,1504253408134668358),(1546,32439284269081),(1547,1932092624492707862),(1553,139104597409979),(1560,12618036865563303231567),(1562,157232109068302),(1565,132503701921952),(1573,508960090381549647),(1574,1693419988130340905),(1580,2089335797133173826439968242941962),(1584,1026924630164873355),(1587,8855274904080005603375),(1591,1414190210337841178),(1593,118207567044679),(1595,14020088512500718198876),(1596,103916064104594),(1597,842273197286178962),(1599,129205167038618),(1602,8892357587952868188320),(1603,14430118089),(1607,846779546498138282),(1609,138555176919241),(1616,1026944420635943057),(1617,1049457474863268041),(1619,8486511180284925698087),(1620,11437247068317661093903),(1627,9335137994166656237728),(1629,8486475167988299972808),(1630,113259361722383),(1638,131951865233435),(1640,12322934001327489499150),(1642,163425616307353245215308726278),(1643,1085491218744606873),(1644,837768498281513018),(1646,56826413423925238221193362),(1647,842269349062525062),(1650,1139547061005811892),(1652,9335151508261589835914),(1653,127558852591782),(1654,96218677321870),(1656,767592345192441872949510070319),(1657,1085495068377850032),(1660,1504261104783187982),(1661,8301958174457740894356),(1662,6715407572583371096198),(1664,1134986279055695888),(1666,9298172441827256565916),(1668,56826413423925238221193367),(1670,9335151511563211866284),(1672,136903022723096),(1673,138553297805468),(1674,1135030814645682332),(1675,123705796304985),(1686,1558304301116940314),(1687,1288072927291588630),(1688,1117024664621359272),(1690,127558852329543),(1692,8855450581309045489808),(1697,8389599320),(1698,1080981022584717456),(1699,190221350682650),(1700,1135035757279961163),(1704,896308694488260742),(1706,8855364996965891448886),(1709,8412728725739174199456),(1711,927841582420713487),(1713,14832787611),(1715,1612347497450889254),(1718,9298194954321929101383),(1719,9298276032309361516649),(1721,14020088508102268649501),(1723,102816082534545),(1726,1116991675178483832),(1728,116010692018355),(1730,123155772473377),(1731,1630361895557521450),(1733,10470252679),(1742,1135039055613829232),(1744,190229135458330),(1747,123615100178949695544115210),(1752,1540297598852866070),(1753,103366643859626),(1754,9335169525961721348268),(1756,68727597662268),(1757,810742502202212376),(1758,1053941280395296874),(1761,1026919682631098536),(1762,927840490828922958),(1765,1008919573410086987),(1768,117659959230487),(1769,8486186851289478258711),(1774,1035926881885814886),(1778,1116971880478416921),(1780,1504245711217672239),(1783,968367938397724810),(1784,1008919572671488015),(1786,238048227287062),(1788,1116996623987441784),(1789,14351864157160289263626),(1793,103365838373009),(1796,103365704155281),(1799,1288055334098911249),(1805,846779546430816403),(1806,12987070839973862440977),(1810,563012083009732650),(1811,1013428677307007121),(1814,10552672603039532548143),(1820,1396146124410445865),(1823,792729753094307879),(1827,767614100285683728870908674075),(1836,1558298802887548957),(1838,1026944424863801489),(1839,1693419988130340967),(1841,9187564041576979857568),(1845,75264524628598619060306077),(1847,262474119626695491017844785186),(1850,67133518578305132504567109716080394274),(1852,1135043453593067613),(1856,262473514573395310948597170203),(1864,190223900925981),(1868,1040450275608486038),(1875,1080943082922696719),(1880,136905573605465),(1885,1134986277444886544),(1899,102266795638811),(1900,166029410197518),(1902,8264983604474263158880),(1903,9150548933144977547322),(1904,856684733725530249477381898246),(1905,8154420235271450837128),(1907,68727597400093),(1909,594245071879327059109264850984),(1910,1135035756072149085),(1912,1396172515172605999),(1915,190222692925451),(1916,1414189110826295343),(1917,1026919682966642856),(1918,837755299107913761),(1919,13208350699117684908079),(1921,1630361895893065770),(1922,104581381609634147943546934),(1923,1288061931168702478),(1925,86445796998753055089745952),(1930,1139544862251368629),(1931,103365905424529),(1935,927843781712404495),(1937,1288082823701569558),(1938,1288131758478589966),(1949,102815948341393),(1956,6641625096038661234721),(1958,85772108308513),(1967,810742502202146832),(1968,9298275989428407902297),(1972,9298086840441269624910),(1975,76171181775491893016797263),(1986,9298240005716868702286),(1987,9150395803062139592792),(1992,132503768899729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2500257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x318204cccbd07fd 0x1cc20040a1804a 0x4c002811f0372 0x1408f8135004a) (w 0x26401740738026 0x50c07c83fe8133 0xa4c20040b180e6 0x9400280130422)) (q (w 0xbc65e80b081b7 0x19c041830f01b6 0x1408f807300c6 0x9412140638026) (w 0xc3c034806280e7 0x160098005023e 0x18e1be829d0c11 0x13c2034c02513d1))) (q (q (w 0x9454a4083804a 0x36e0128acc8163 0x3a08fc02516fd 0x94006400f804a) (w 0x260128008801b 0x1542092c0251909 0x9444e4135804a 0x4ee0128b66826f)) (q (w 0x32820afc0251cb9 0x946e1416b804a 0x61601285a882f3 0x32da0cfc0251779) (w 0x943d641b7804a 0x2ee01280ba838b 0x22920e3c0251ab5 0x9477d41db804a)))) (q (q (q (w 0x79601289a683c7 0x150a0f3c02511c9 0x9419641ed804a 0x7ce012881a83e3) (w 0x2b2a0fdc025090d 0x941e8420d804a 0x8660128a308423 0x2ba115c0251cc5)) (q (w 0x9455f40af804a 0x90e0128612845f 0x5ea125c0251cd5 0x9416d417b804a) (w 0xa3601282f484d7 0x1bfa08cc0250231 0x9420042a3804a 0x9601281808593))) (q (q (w 0x21ac1a6816f11cd 0x11941498a0906e2 0xc2c18983111096 0x5be49c801311a2) (w 0x282c185831108c9 0x14ec4d1416f82de 0x25ca0c0c01311a2 0x198c6a18e5f0c4a)) (q (w 0x4a44be81811272 0x4c49a83090556 0x230a0c0c16f126e 0xa4c505893917e6) (w 0x24cc49a818108ca 0x3a20b7c16f126e 0x1f120c0c0a303fa 0x189c0fe890d016a))))) (q (q (q (q (w 0x239c054818100fe 0x4a422782a9056a 0x88c10f81e9054e 0x5bc187884b0202) (w 0x2a630d801311a2 0x4a6473812f10d5 0x28a097c6631cbd 0x21c36c416f8202)) (q (w 0xcea10fc90d1056 0x5bc42542d38226 0x4c46880a90342 0x189c486882b010e) (w 0x14d4332893682df 0xe3c26484fd0eca 0x87c3bd817707b6 0x1b9c3bb810f028a))) (q (q (w 0x21ac04f836d015a 0x1a8c043816f0372 0x24b447d88911056 0x24d405481a111a2) (w 0x189c48689330c36 0x2b600986251262 0x4c0d08a4b0929 0x2a405681c3037a)) (q (w 0x20ac0de8a4a815b 0x54c089836d057a 0x684313890d015a 0x2a600988d10152) (w 0x3a62056c1730839 0x2a42014cbb70052 0x37a20b7c37706f2 0x34c0b741738366)))) (q (q (q (w 0xdd41b9817281a7 0x5ce089813c82df 0xae2069c0d311c1 0x8042d28177933a) (w 0xde41b9861b1166 0x240a10fc6171202 0x188c30f890100b6 0x22cc1b9816f11ee)) (q (w 0x5d42f783e280b7 0x16cc156861f1206 0x1f8c54d859f0cbe 0xc6415582b90f62) (w 0x23f41bc837506e6 0x16c13783770002 0x2404069821f120a 0x18bc31081748003))) (q (q (w 0x273454d859f0832 0xdcc15582b90f62 0x240402d837906ea 0x447b821f120a) (w 0x232a000c05b0c4a 0x66a000c0010026 0x369a02dc08d02aa 0x386a069c00101f6)) (q (w 0x280432f416f86a6 0x8dc4af41758b3e 0x1e7c0da87f504f2 0x110c07741b58522) (w 0x1e7c0da806f02ce 0x2c6406d406f8522 0x24e4039883681df 0x59e19e81ab0352)))))) (q (q (q (q (q (w 0x1340a8801b16d1 0x28c15e813d09a2 0x6d60008479035e 0x95466a810f05dd) (w 0x195428d83e30bba 0x1b8c1598aa30afe 0x40a881550556 0x167c1d981d6843f)) (q (w 0x37ec25641d78b6a 0x9e4373842d00b6 0x8de000809f05a2 0x157425683b308ed) (w 0x7946d942db8002 0xb4217ac013069e 0x255a182c431082a 0x141c0cf43158afe))) (q (q (w 0x27c3bb80ac8637 0x7ea18ec425015b 0x6ee0dd828d0636 0xffa0fdc52507a9) (w 0x152c2bc431b8e6e 0x2042234327838e 0x1d7c6fd877f00b6 0x2060008527095a)) (q (w 0x1fea196c00114ed 0x436d433d8002 0xd4e00086dc8683 0x286a1b2c0011791) (w 0x43b2436d8002 0xdce00086d086df 0x22c21bac0010da9 0x45b043778002)))) (q (q (q (w 0xdf60008cd486f3 0x5121c0c00118b1 0x42fc41458002 0xe1600084d68707) (w 0x1d2a1c3c0010a71 0x46fd43898002 0xe86000853e871f 0x13721abc00106ad)) (q (w 0x40ac43c18002 0xf2e00084ea82b3 0x10ba1e8c0011051 0x41fa43d98002) (w 0x256000809487b7 0x107a1f4c0010925 0x428243ed8002 0xfd6000853087df))) (q (q (w 0x8a001c0010005 0x415840238002 0x100600084ac8563 0x822201c00115c1) (w 0x40a742098002 0x60008048829f 0x2cd2024c2e30111 0x2c00240898026)) (q (w 0x18e0f48062800b 0x90a171c0130f35 0x92c115424388a2 0x92e0098aec8457) (w 0xf6a1e9c35107a5 0x18ac07e43db834e 0x1036009868281fb 0x236c46882fb1045))))) (q (q (q (q (w 0xee01d802e882b 0x2c3c41885c51049 0x27c373819b1c1e 0xdcc1b6441f805e) (w 0x6ce0d984448857 0x10be2898c731489 0x361c2ee825506f9 0x5dc6b3425587be)) (q (w 0x27c32a8c1682ef 0x42608482a1050e 0xa861d883f70199 0x1bc2182c3050145) (w 0x68457143b186e6 0x224c18782be87ef 0xafe2ad87190342 0xd0a218c1ad1065))) (q (q (w 0x146c5d442b18562 0x2d7c2af83d4886f 0xc8221dc191031e 0xe3c20043218726) (w 0x1b9c4e5805b16aa 0x10f629588ab1296 0x14423a84e10855 0x39640e5821307e2)) (q (w 0x1e644e5819b173e 0xd4a028c52d0dce 0x5c23e836f07ca 0xaf41e2835d0a42) (w 0x27c3cc814b07c2 0x234c1a983ee8397 0x289407f80fb10fe 0x27c373805b00b2)))) (q (q (q (w 0x2440a8835281f7 0xfbc06980a3057a 0x1b9c02d887f11a6 0x5441b940ff813e) (w 0x34c05182bd0122 0x34e04f86e700b6 0x2040cd80911dc1 0x1002040c2bd0336)) (q (w 0x106c00d83b306e6 0x16c0a885190832 0xdb426d827887cb 0x8dc26d836c87e3) (w 0x27c373805b071e 0x10b421980808833 0x27c3cc86e7084e 0x4c00080f48103))) (q (q (w 0x10ae0098a5e8003 0x55c15a852b0e8d 0xd3c1b1884310b2 0x215c5c684418672) (w 0x36ec14f801301ea 0x6ac7a680570856 0xfda215c55b0e32 0x2134000802f052e)) (q (w 0x156c21587191076 0x3e4442a43f78356 0x3d34220871907ee 0x15c42b801301ea) (w 0x21621fbc1ab0ab6 0x8243e98a050082 0x2a5c42a8291054e 0x10ac16683f7024e))))))) (q (q (q (q (q (q (w 0x3d3402b88570882 0x20ec00980f50e32 0x212a020c55b0356 0x350c47a405784da) (w 0x14dc071420991e6 0x25a136c67f1b72 0x13d410c8e271016 0x25e0398297081a)) (q (w 0xc4430d80e30a1d 0x25c79d81a3137a 0xb7c020805702ce 0x25e03981a11c06) (w 0x117406d80690aed 0x68404b832708ae 0xd3c19d8824812f 0x8bc395882e8433))) (q (q (w 0x33ec0e3807b084a 0x20cc18582e1106a 0xa1414a82991ebe 0x6a4080821906e2) (w 0x684504801301ea 0x25c105804100ae 0x25e19d88e680f7 0x10403d86210151)) (q (w 0x6845e687b880f7 0xe240f042198082 0x329c1d28df0845f 0xa9c3a282f10302) (w 0x89410e833b11ce 0x3d40d081010432 0xbc02080570026 0x60a0c0c07300f6)))) (q (q (q (w 0x961ad8071004a 0x3b74012816f13c1 0x9614d829f08ca 0x33ac69883a30ba9) (w 0xbc40fb8ca70752 0x40400982a70e8a 0x1194185802500ae 0xa7c01782a500e6)) (q (w 0x1cc08080970536 0x4c07a81a10302 0x9603d804100ae 0x68c03480e302cd) (w 0x94020805701d2 0x25e279880a80e3 0x2992071c0ef0aed 0x24c4de83ff1e76))) (q (q (w 0xc2c71388670622 0x1ec017807109ea 0x38c00980f50202 0x3a404b81a10346) (w 0x1c60208057004a 0x11840e3822719e5 0x38c038850f054a 0x960d0802501d2)) (q (w 0x67c2a68c87038d 0x9438c820b0342 0x25e1ba876880e3 0x16e40ff839f00aa) (w 0x32c20e841b0a26 0x209c41982ef05e2 0x6a408083ff103a 0x1d1404f87770756))))) (q (q (q (q (w 0x379465e84a9054e 0x49426484f5084a 0x9ac03885770af2 0xbc012820b0e32) (w 0x684020805700f6 0x67a012c01301ea 0x15dc2bd8041990e 0x21e203dc4f700e3)) (q (w 0x187c4ec40cb81a2 0x20d441b8d010d5a 0x90c06581a51066 0x15ec57c8d1308ce) (w 0x13dc2bb803d0a4a 0xf60d0802500f6 0xf430c8cd70ad9 0x68401284f70aee))) (q (q (w 0x2ee79d80ba807b 0x3461738f1f07fd 0xc3c05d8a65155e 0x61407c8e27156e) (w 0x2ebc27b857b0aee 0x684012803d0177 0xf40b5801301ea 0xc3c012403d804a)) (q (w 0xd6c1af88ac81df 0x59e78b8024824b 0x11942af83131f0d 0xd8c1ad835f024a) (w 0x3bc01e802502ce 0x20140c68df482cf 0xc4c6be80650e8e 0xd7c0928cd9056a)))) (q (q (q (w 0x9419c836306b6 0x59c077801301ea 0xba032c0251e2e 0x7f403241258002) (w 0x4dc19740658342 0x3bc184829b03c6 0x20b3c02500ca 0x3c000c767039a)) (q (w 0x33645a1800d0012 0x3bc01281670612 0x19414b802f0536 0x2d0c004800082cf) (w 0xd6c05081f319b2 0xa6c0178167069e 0x60778065052e 0xb240f3800f0821))) (q (q (w 0xc3c0d083710536 0x26f40d3846480cb 0x9400080648143 0xd146dc4065807a) (w 0x8045bd842e82cf 0x407780a082df 0x29941c840ef807a 0x3d419c81291dfa)) (q (w 0x401e834d0026 0x94184806501de 0x19618480248003 0x42077c1ad1061) (w 0x36140128115000a 0x1c8a094c03d0002 0x6066c2835f061e 0x79c0b1826503f9)))))) (q (q (q (q (q (w 0xa8c6a880b0830b 0x37c187800f00f2 0x62c02e81850022 0x361401281a1030e) (w 0x176032803d0002 0x361402e830f03e5 0x1e6012803d0002 0x79c03c82c90021)) (q (w 0x46c2805d06be 0x1312008c025007a 0x11a02ec4fb078e 0x4012805d061e) (w 0x6041b840478252 0x9401e800100ca 0xafc232405d8342 0x239a03ccd85053a))) (q (q (w 0x3b7449a8293024a 0x60c448892d08ca 0x440a080830812 0x17403c81811b0a) (w 0x6840948047061e 0xf40008065004a 0x1e7c4cd82628163 0x149431182910a26)) (q (w 0x350c625891a81bf 0x1e4058843101be 0x13ec11f813500ba 0x50418783130992) (w 0x940d08129008e 0x19401e80011b0a 0x58a008c0110a4a 0xd7c132818305ea)))) (q (q (q (w 0x46c281a103ce 0xdc40128011007a 0x361400881e706be 0xf400080250342) (w 0x9408b81288023 0x13040798482808f 0xf40008d8501da 0x11c0128011027e)) (q (w 0x36c02085768003 0x96141802e8023 0x71a01ec3ad0b8d 0xc3c6de40118022) (w 0x36f2020c35f06b6 0xc3c0d083091c12 0x2dc46c40418082 0x43d3817d0026))) (q (q (w 0x3bc02088530ab6 0x207c1e240418b76 0x143dd4047857a 0x162608031022a) (w 0x1bc43938e390471 0x13c19f838f0682 0x42c08e839101ca 0x3c8c7838149021e)) (q (w 0x5bc7374031856a 0x282c4ab802f1c72 0x256c333824f12de 0x1f5422a865f1b7a) (w 0x14237830f0612 0xad401888730372 0x10449f889f11de 0x1d14227801311b2))))) (q (q (q (q (w 0xc4c4ac82a70dd2 0xaac3d882b30fc2 0x28546b18afe8063 0x256c3308ab103ca) (w 0xacc3f087d508aa 0x2a9202ec46f069e 0xf9a032c34f03ca 0x9641c1805508d6)) (q (w 0x11c27084db07f2 0x1fe45f882071646 0x256c77686630fea 0x11bc02e82a900ca) (w 0x2564020893f000a 0xa443fe879f0626 0xddc0f540058062 0x150427084db06ae))) (q (q (w 0x198c38d88cf1516 0x1fc4020893f113e 0x256a02ec2910ffa 0xaa4156805d0266) (w 0xc4c4ac801311b2 0x19600288730062 0x1984260846f08a9 0x285c0338ce91bde)) (q (w 0x1302033c351154a 0x1e62c08ad701ae 0x101c09681bf0fa1 0x19c03c8c231562) (w 0x172033c01306a2 0x19c4ad854102ce 0xc4002887300ca 0xc4c4ac801311b2)))) (q (q (q (w 0x188c4248914800b 0x132430b804112ae 0x2b8c6de4031800a 0x20c40e182a5061e) (w 0xb44212843500c6 0xc4c30c8041122a 0x17600280830992 0x253c02e851312ad)) (q (w 0x132418989590062 0xc4c4ac4005800a 0x54776836b09a6 0x4c46c81130082) (w 0x23ba018c005124a 0x2494020803106c2 0x1600988d9000a 0x255a018c6271229))) (q (q (w 0x10401888490c36 0xc0c06984008063 0x227c48a843307de 0x255c2718041127e) (w 0xc400288530c36 0x40417840318c4e 0x1d1446c894f0402 0x144298013054e)) (q (w 0x1763118031005e 0x10402e80fb1229 0xbc00288530026 0x54415e40058062) (w 0x6400d82d88063 0x14c02a83e28033 0x17611e802e8083 0x18e05f85610579)))))))) (q (q (q (q (q (q (q (w 0xa82032c7f510b1 0x9e4168890f1112 0x28c026801b060a 0x27c3c484b1057a) (w 0xf743c4890d0966 0xc14498404d813e 0x252026c04d1226 0x14499401b8036)) (q (w 0x66c02a8320800b 0x10b46188471011a 0x113c4fa89cd1826 0xae413c82d10222) (w 0xe4c1ee82a70556 0x1e659e882480cf 0x2332041c113050d 0x234c089887f00ce))) (q (q (w 0x21244a840678226 0x10fc16840b19226 0x13403380b0816f 0x19e0898b30809b) (w 0x2c605f8e9110c1 0x13240c681fb0af9 0x1e240d08307027a 0x351a069c479013e)) (q (w 0x58442d8a6507ea 0x11e45e287890dce 0x218206bc09f0f32 0xc3c66c40db817e) (w 0x3961a983d881bf 0x21fc46483db10c1 0x104c29040ef91a6 0x3bc46840f38606)))) (q (q (q (w 0x23245aa841881df 0x272c1e788e911e6 0x10f446f40fb813e 0xaf4079810d0a56) (w 0x44604f86e70336 0x208207dc0fb11cd 0x114557411580e6 0x4544bc411782ae)) (q (w 0xb4421811b1b62 0x49616980f4822b 0xcf41a08395060d 0x58409881f50f56) (w 0x198c1c680e70206 0x23d422787890f32 0x210c01682a7013e 0x220c47188f3104a))) (q (q (w 0x84a073c47911d2 0x2d42081c4270a7a 0xfa2094c58b0b1a 0x40c5aa836f09b6) (w 0x4c61f58566825b 0x27c3cc81570221 0x4ce27b88208223 0x4d621983e508d5)) (q (w 0x14ac3fa84c9008d 0x5065988952827f 0x34c24881910639 0xf5459881610596) (w 0x229c4a989190726 0x1e643c486e702fa 0xaac3f1891f013e 0x146c25a40d38002))))) (q (q (q (q (w 0x238a0a4c3930642 0x2443fb416190f6 0x108402d83728123 0xf7c37382db072e) (w 0x27c16884770606 0x23b4471816111de 0x32ea0b1c8e91106 0x13041e58897075e)) (q (w 0x227c71288aa82cf 0x4aa0b7c1d103aa 0x25e20c0c4f7182a 0x60e2bb89c90ade) (w 0x20920c2c3a300d2 0x46c4798b17022a 0x61427b81810256 0x45604f87890dce))) (q (q (w 0x2be400884990ab1 0x3e42b784c10aee 0x25e40e080708023 0x60410440718022) (w 0x27c37380710992 0x4540c088e28257 0x27c373812b030a 0x2094276817a822b)) (q (w 0x25e41808b3d076e 0x4544108113170e 0x1a208ac09f0dce 0x5742bb88df1016) (w 0x3c94171815b0257 0xbe446688c910c2 0x1b9c08a88dd017e 0x4c148809f0ffa)))) (q (q (q (w 0x13d40c28070822b 0xedc0f6882480e3 0x25e418081c1167a 0x1c44108113170e) (w 0x1c608a809f0dce 0x57416280af11bd 0xe643fe87990dd2 0x2184148809f054e)) (q (w 0x1c44648013017e 0x219a038c1150026 0x212a08ac915064a 0x19626484fd00ca) (w 0x34420adc0a9005d 0x6061db8101022e 0xc41a983ef0a01 0x1b9c02d888311d2))) (q (q (w 0x238c04880ab013e 0x1b9c038818111ce 0x171400e4181813e 0x4fc1a481df1cea) (w 0x2464487890d07b6 0xd043a9871d022e 0x94c027838f06ea 0xe6408e839103a2)) (q (w 0x1f8c371859902ae 0x43c08582b50556 0x1c41db81131042 0x10041f8401d8302) (w 0x16c07d803106e6 0x238c5aa83cf0122 0x23a444188f311ce 0x1e7c3738181003a)))))) (q (q (q (q (q (w 0x1c40098291013e 0x5744c1802e803b 0xe640228363009f 0x233446880ef0222) (w 0x3ee00988c91dae 0xe640228089009d 0x232476b88cd01de 0x7407d83110026)) (q (w 0x246200ec62300e2 0x13dc08d404f8be2 0x276c08a40118022 0x5f2038ca11145e) (w 0x22607a800105a6 0x49207dc013003a 0x446000817d0026 0x69442181bb10c5))) (q (q (w 0x2b208ac8250352 0x5840d781510996 0x220c4718f1f11ce 0x44c07d80d111d2) (w 0x40be801301ea 0x2b65578623003a 0x544266814d01cd 0x1ddc3c481af1b62)) (q (w 0x44c2cc80d1013e 0x40be801301ea 0x220c47480ad003a 0x188c78f88f111c6) (w 0x34d2073c0fb11e6 0xbfc3bd81f70b5a 0x23c4633882504fa 0x45c0f68a64822f)))) (q (q (q (w 0xa9c3e98777140a 0x39c0688291013e 0x68407d88e31e3e 0x5f400980f50226) (w 0x2b4311801d0002 0xc3c184886881a3 0x6a40d2884310c6 0x29941ea40e78342)) (q (w 0x13242bb817b0a4a 0x3ec0738825035e 0x68405680d1005e 0x5f400980f50226) (w 0x5f2056c01d0002 0x3d2041c0010106 0xb0c0be80130b0a 0x407d88e7024e))) (q (q (w 0xe5406b40d1803a 0x6dc471819f11ea 0xecc4e189d30aee 0x16640d7813d0992) (w 0x4c07a81130342 0x2b4068847911d2 0x74000817d01f6 0x243c011891a803b)) (q (w 0x55c18d8d2f02de 0x5f404f86e70226 0xc2406f40ad8002 0x132471340d1979a) (w 0x2b4697891481af 0x27c373811302ae 0x265a056c00102fa 0x237a06fca651a5e))))) (q (q (q (q (w 0x236446d824d1c4a 0x53c4aa40fb8f06 0x391c0e782011276 0x8c407d82b50b8a) (w 0xa9c50282ab0dc6 0xd241a0875481f7 0x23c04580c7055e 0xedc5cc84a518de)) (q (w 0x3b5c205834302ca 0x8c446b887f01de 0x4c08882a70dd2 0x3ec34d8ef9003a) (w 0x7400982a70dd2 0x8c4aa40fb800a 0xef405c80239276 0x4e401140b98462))) (q (q (w 0x2e40c7848103a6 0x4c07a82ab0dc6 0x2e607d802e8047 0x16bc420831311b9) (w 0x2cc2df81030806 0x17ec11a8627119a 0x235c05c80a9000a 0x4c46d887f11a6)) (q (w 0x7414887d30f3e 0x16cc1d840b3802e 0x196c0ba80c905aa 0x1f8c3d883230cbe) (w 0x3e415386e90556 0x102c05988de81f7 0x1da059c013076e 0x102c05983631306)))) (q (q (q (w 0x1de00980b901de 0x9e2059c13f12a9 0x13240328b9b021a 0x163c16a80fb0de2) (w 0x94c11a865b071e 0xe4415a811d0afe 0x43c15587e30f62 0x140b782bd0202)) (q (w 0x4fc4af40658152 0x2e1c41080b300ca 0x1b9c05c80a902ae 0x19600e8077013e) (w 0xc2417e830f1bb9 0x226c42883db10e2 0x1441a440ef9276 0xb543a987e7091a))) (q (q (w 0x8d432d838f0b1e 0x4742bf825303a2 0xaac3f18391056a 0xaf4087810b013e) (w 0x55c15e810101de 0x7403b80650d36 0x44405c80a9000a 0xc2c0258dba80a3)) (q (w 0x142025c3130622 0x32a408e40658c42 0x1b9c01781570336 0x19415586e3013e) (w 0x2a627080b680ef 0x11405bc61f1199 0x4c0178ed70173 0x224032805100ee))))))) (q (q (q (q (q (q (w 0x4c76b40518026 0x1de30d805080cb 0xbc03280450895 0x1403b801305d2) (w 0x146028861500a2 0x4c028808301e9 0x4c02880f5056a 0x1960b188e680a3)) (q (w 0x15ac6b383b50735 0x197a03bc8ef11da 0x1dc175865b043e 0xdd43b48065081e) (w 0x220c089810f0216 0x1f8c3d888c911da 0x23bc3ac80410556 0x74028806480ef))) (q (q (w 0x1004270880680cb 0xbec70e85170a4e 0x1fac04a83730136 0x19420783790062) (w 0x10403b80a30032 0x23b444188e90eb2 0xa443cf88ef11ce 0x7400982ab0fc6)) (q (w 0x66137805111e2 0xc4c1b68b5511e5 0x23424883f3071e 0x23a447185a708d6) (w 0x1e7c47788e71106 0x23c41598aa30522 0x210c04f86e70336 0x232400c82bd0202)))) (q (q (q (w 0x14400e87590026 0x25c1cd40198c4e 0xc6089810f0216 0xcb2032c5fb0561) (w 0xbcc04782b7055a 0x2ac15586e30146 0x15c42d988f300ca 0x220c47485730ad6)) (q (w 0x80415587b111de 0x7447680131192 0x1444788019005e 0xc4c0b888f28033) (w 0x64000817d024e 0x14447388ed11e2 0x157467c4019803a 0x238c78f823707da))) (q (q (w 0x239c44188e90c32 0x6404f877711de 0x7400988ed1192 0x19600c864d00a2) (w 0x28c32686191e3d 0x19600c805100ca 0x40be861b0185 0xaac371801900ca)) (q (w 0x4c464801d11da 0xd0411d401980a2 0xef41aa805304a2 0x14e085810f0326) (w 0x14c0cd861f1e3d 0x642eb88ed1106 0x232400e809f0dce 0x169a032c0510026))))) (q (q (q (q (w 0x22fa03bc8e3026a 0x3342032c01900ca 0x156046819b00aa 0xaf403b861f0031) (w 0x239c44188e900ca 0x1b9c148879f11e2 0x196028809f0eee 0x6b441280d1024d)) (q (w 0x14447380651dfa 0xbc029804480a3 0x6430a805080cb 0x34541d384048033) (w 0x13dc68280610986 0x4ec0dd820d0176 0x44c08d856f1042 0x4c464801901f2))) (q (q (w 0x23cc76f851280a3 0x25e408c826b0376 0x1b9c476801900a2 0x192030c01d013e) (w 0x23b444185d70c42 0x19600988c9003a 0x238c0328059117d 0x389a02cc8f100c2)) (q (w 0xbe41cc8b0f0392 0x3c07b40618026 0x196184854f00d2 0x114785816b0175) (w 0x2084310802f02ae 0x64089811b0ade 0x187c04f86e700b2 0xb14171812a80d3)))) (q (q (q (w 0x2fc43088cd0732 0x1e64374806905f2 0x27c15387fd0dce 0x16400c80130522) (w 0x185402c83b70c3e 0x45406b81ae80b3 0xcec000817d0342 0x40be81130032)) (q (w 0x1a6009805901ea 0xb4c4768b3111c5 0x74034809f0f12 0x3d4000817d0226) (w 0x209202cc01300b2 0xd4412406981ce 0x23ca01ac8ed11c6 0x1de47688f10a26))) (q (q (w 0x132403b8111076d 0x4640dd828d0236 0x6400980bf0382 0x44c0994083803a) (w 0x189c03080898236 0x6471382bd00a2 0x189c20f405194ca 0x186532801300b2)) (q (w 0x182028c08300a2 0x144030c0190392 0x368421140518106 0x132429282890716) (w 0x6842298e270eae 0x44c53283ff00fe 0x27c3cc817d01ea 0x23600c80130002)))))) (q (q (q (q (q (w 0x45409d802301d5 0x44c046820b13b2 0x144000817d01ea 0x7400c80130106) (w 0xedc03b402380b2 0x7b40bd8dd10992 0x4c0e0807302d6 0x2082028c01d0032)) (q (w 0x2fc08d811300f6 0x1ee00c81c10026 0x6641db80790601 0x1b9c011805100f6) (w 0xcec03b4051813e 0x7040f6817b0992 0x40be8113003a 0x6400980bf00a2))) (q (q (w 0x1a401a802e80ef 0x40be801d11e2 0x5f403b82d3006b 0x4c05f80510002) (w 0x2082028c0230032 0xaf408d81130176 0x1a60288a650032 0xb429280e31ba1)) (q (w 0x14a43cc88df1a5a 0x21840318013013e 0x4c03488d9119a 0x299401180590032) (w 0x282c032406380a2 0x2be41878d450ab2 0x22420f81830af6 0xaf437380f90236)))) (q (q (q (w 0x16400c8013013e 0x18c0288a650046 0x1a635f88cc80cb 0x164009806300ca) (w 0xaf2031c0510046 0x1a4032c0190ade 0x6400980630392 0x144532802300b2)) (q (w 0xbc412e8e3e80c7 0x1a6701829706d2 0x1a401780ad1e3d 0x1fc15387450342) (w 0x29940be811307fe 0x16400980f50002 0x33b402f80b480d3 0x282c16f83170446))) (q (q (w 0x37c0178e03052e 0x8c03480af005a 0x1fc04f86e70342 0x29940be811307fe) (w 0x18c07a800100a2 0x99a016c0190026 0x17e18783091416 0x1bd2034c0711235)) (q (w 0x17c03480870df6 0x82c4ec80350132 0x44c15983ff005a 0x684000817d01ea) (w 0x8c0288a6500c6 0xc5a011c01300b2 0xdc42a7860f05be 0x4c23082a50e2e))))) (q (q (q (q (w 0xb60e0822b038a 0x88405183b714f1 0x261c0a48300806b 0x146000817d031e) (w 0xffc02fccbd0c99 0x27c3c4803500a2 0x71408d802d0c32 0x4c02c801d017e)) (q (w 0x233200ec0230032 0xbc15e80450112 0x11842bd861b0c32 0x299401180190026) (w 0x9c25f402d803a 0x341424c8ee3080a 0x1b9c0c189d3036e 0x3e4044811b1042))) (q (q (w 0x4c15e8473013e 0x8c30c801d14ca 0xe62013c02d0032 0x9c01ac8c902ba) (w 0x8c30c8013005a 0x1184276857a804f 0x3d408983ff00be 0x1864013800102fa)) (q (w 0x299401180190026 0x740304023803a 0xd2013c0230342 0x6840e4802700ca) (w 0x4c00e8a650046 0x38744aa40198032 0x7610089e314ae 0x2462011c28f0065)))) (q (q (q (w 0x237a013c9130972 0x233c7b0402d8ff2 0x1364084403585a2 0x16614b802e80a3) (w 0x92202fc245005d 0x9bc052406184de 0x196149802e80c7 0xba034ccfd005d)) (q (w 0x380c01740719412 0x1e61378a9280ef 0x9d203dcd77005d 0x2b6c017408384de) (w 0x22613783d2810f 0x65a01bc037005d 0x337c017408d84de 0xee137803a812b))) (q (q (w 0x5f2017c04b005d 0x14dc0d8404b8002 0x163c2c4865a812f 0x26e64985d08133) (w 0x3baa052c31512a1 0x13c5af40ab8be6 0x50415d8b5e809f 0x2b64e2804f0726)) (q (w 0x27145af83930575 0x1c6c48d404f809e 0x62057c90d10ce 0x1746da40c38632) (w 0x3432068c01906a2 0x2a945f580d795ae 0x641a880d10182 0x105c0ac83a08183))))))))) (q (q (q (q (q (q (q (q (w 0x17ec4b040df88d6 0x3542b240e792a6 0xa443f8895912b6 0x237c45580de81ab) (w 0x28741f18b8f0b1a 0x1e7c2bf83430bf6 0x2674153844f0522 0x37e05482b91536)) (q (w 0x3be4aa8ac91225 0x104c0ac40df81be 0x29409688cf07c6 0x228c4a1891712be) (w 0xa443cf80df11b6 0x257206fc2a7089e 0x1fbc1a140e781ce 0x1041be40f79262))) (q (q (w 0x1fc0cd80a3018a 0x841428251004a 0x15c45c7849f03ee 0xa443e9857f0b5e) (w 0xae44ce82a7089e 0x8606f80ef0186 0xab454584db0155 0x40c5aa82f71736)) (q (w 0x257c05289651b3a 0x8446d891712a2 0x267414887fd0f3e 0x8615587e30572) (w 0x62012c1ab005d 0x264400c402f84be 0x31607b89328157 0x62077c2c10031)))) (q (q (q (w 0x90400c40f78696 0x40e123801881f7 0x6202fc05f0031 0xcbc00c4109869e) (w 0x4461998018821b 0x6208ac3350031 0xd6400c41178662 0x49619b8018823b)) (q (w 0x6202ec05d0031 0xd3400c412786a2 0x4b619480188257 0x62099c32b0031) (w 0x30ec00c413995fe 0x50663f80188277 0x620a4cbeb0031 0x342400c414d9446))) (q (q (w 0x55e66e8018829f 0x1c820acca6d0031 0x37e400c415d8186 0x58e79d801882c3) (w 0x6203cc0790031 0x323c00c41659b66 0x1ee03d801882d7 0x620b7c3c90031)) (q (w 0x20c00c41719766 0x5d663d80188107 0x620bdc1f10031 0x30c001417d942e) (w 0x5600a80188007 0x62043c0870031 0xdc00c40898112 0x6065df8018806f))))) (q (q (q (q (w 0x62046c08d0031 0x1ac00c4095812a 0x10e021801880d7 0x9520c1c1fd0031) (w 0x271c00c41858186 0x14e06180528033 0x31c06487830cbd 0x258c48c40c38216)) (q (w 0x12bc50784d312a6 0x298c32c40c782a6 0x254a064c78311be 0x3bc4ff418b9822) (w 0x22fc06040ef825a 0x3aec63b8836831b 0x64401989548323 0x17ec46f403381fa))) (q (q (w 0x3c0c4aa40fd91ae 0x38401341918bd6 0x1f8c15c8a9b12ca 0x6f41ce40e18556) (w 0x1ec1ce41978372 0x32c07082a902f6 0x22fc148879f01be 0x11e4063407b81ce)) (q (w 0x37e000804b018f 0x27c3c4800500f6 0x8a407588bf018a 0xa14083407b831a) (w 0x4541b880770552 0x840658109032e 0xdc45f82910f3e 0x1e24002815b01be)))) (q (q (q (w 0x1ec07588bf013e 0x4a44874077831a 0xb66aa802c80f7 0x4c47c2870f01c1) (w 0x1dc0a180d1000a 0xae454d809f0f32 0x34602f822901d6 0x37e46b8f031199)) (q (w 0x3864a88f03122d 0xa1402c803300d9 0x32c084819706e2 0x1ff43e9879f0042) (w 0x39e423540218522 0x304010895d1232 0xa443cf8143000a 0x1dc07588bf01a2))) (q (q (w 0x52406b810c8043 0x27c3c480c68067 0x3ac01080010096 0x8445f815a8043) (w 0x6421b83e28043 0x1f8c48a88670afe 0x21b41f240598556 0x113c219884908d6)) (q (w 0x1ddc148879f054e 0x1b615c8a9b013e 0x444489822900b1 0x1b202cc867023a) (w 0x1b614887d300f6 0x255c0c2809111b5 0x52c02c806d014a 0x113c45f815102aa)))))) (q (q (q (q (q (w 0x1de15c8a9b054e 0x14b46c0801910cd 0x13f418680470982 0x113c0cc80f9108e) (w 0x13240b34019854e 0x6407988490a4e 0x12a404f87990cfe 0x113c0cc80f90336)) (q (w 0x1f4c03d835d054e 0x3fc46640c18522 0x6144ab40c78202 0x64060805b014a) (w 0x66c0618017018e 0x113c45f80770332 0x1f8c15c8a9b054e 0x19c46d40198556))) (q (q (w 0x117c02c813512a2 0x13405384790296 0x1f8c00c8153123e 0x1e7c3bb87890f32) (w 0xa4404f82ab089e 0x8407588bf054e 0x130444b8aea8033 0x21340408846809b)) (q (w 0xe427e82d11076 0x54c063804d0992 0x50c0cc80a701f2 0x27c3cc82a7089e) (w 0x8400c80eb117e 0xc43db82168033 0x10840c24059871e 0x35242bf80550122)))) (q (q (q (w 0x257c4aa895b1236 0x1ddc153844f117e 0x15615c8a9b013e 0x255a033cf850acd) (w 0x1de033843301c2 0x19a40ae85b3091d 0xc7c2bf825305aa 0x244c7c289150c1a)) (q (w 0x22fc03d806d0872 0x267414887fd0fa6 0x55429587f90572 0x255c048818480f7) (w 0x55403d80a5122e 0x22fc254813f02a2 0xae454d82a7089e 0x12d4209801a80f7))) (q (q (w 0x2e740a881550a3a 0x54c05384790226 0xee403b81d100f6 0xdec3fc852b1502) (w 0x1e243cc8a9b00aa 0xae4016844f0f3e 0x22fc1538291013e 0x8200cc01901d6)) (q (w 0x61200cc019004a 0x16c04884210916 0x2a6c075890d1b96 0x24cc15382b9089e) (w 0x6e00c88d1117e 0xa2c1dc842913f1 0xe4c1fe83dd0642 0x24cc075890d1b96))))) (q (q (q (q (w 0x6c0258113117e 0x24d4498892d1122 0x66326801911a2 0xf4477b819306c9) (w 0x4c00c401b87aa 0x1934077817c8033 0x8602e88bf012a 0x19340be8c7901ad)) (q (w 0x17445f8021000e 0x9608d88608043 0x38202ac2d7058d 0x19c06a81310322) (w 0x22fc15c8a9b0452 0x6741f0802480b7 0x16a012c09f0dce 0x8601080eb0c9a))) (q (q (w 0x1d3c0ba8181001d 0x9202dc06900ca 0x6040b7800f061e 0x16c03f813902ea) (w 0x3c0038174801f 0x36a010c0190042 0x54c0cd8b9d0296 0x3c12012c09f0dce)) (q (w 0x3f446d405b817e 0x17ec417406591b2 0x1bd441980699062 0x1ee06f88d880ef) (w 0x57c5d78d8b0079 0x1dc01ec4f700e6 0x66c6da80671772 0x1e6437380a702a6)))) (q (q (q (w 0x1ec08d80f9013e 0xae454d8143057a 0x17409980eb0c9a 0x8400c822900be) (w 0xc3c07b826680ef 0x237c46188da80f7 0xca040c8dd11b2 0x22fc03b8087024e)) (q (w 0x1ee095807a8067 0x1ec0a48d390981 0x3e408d84f7007a 0x16c15e819b02a6) (w 0x840a18019014e 0x27c3cc86e700ee 0x193401980eb117e 0x2c4c0c783d48043))) (q (q (w 0x12c00080670067 0x5ec1848136807b 0x26d2038c30f00e2 0xdc02780710066) (w 0x1494212803d0452 0x6bc26485770af6 0x6432680150226 0x407a804b0342)) (q (w 0x1e643c487770042 0xce45f80eb013e 0x81c62682ad0709 0x15dc33187d50a4a) (w 0x132426687f31ada 0x11e40d7845f027a 0x193400a811301a6 0x12c00081a10032))))))) (q (q (q (q (q (q (w 0x1ff43f8802101ea 0x3ac15587e30522 0x5e2010c0330286 0x17418580338622) (w 0x4ac0ab40378042 0xc4400780070012 0x6401080370616 0x19408d82bc8013)) (q (w 0x17401783130c9a 0x8400c822900be 0x46a007c0090286 0x1e6402d82bd0626) (w 0x6405580eb013e 0x2400788bf0286 0x32ec33640098042 0x126c08f400f990e))) (q (q (w 0x13d4643866d001e 0xdfc651850a801f 0x13d400781471702 0x21e42448872801f) (w 0x5404d402f999a 0x6842bb857b0002 0x6401080090c9a 0x132428485da806f)) (q (w 0x12c00c8021006e 0x2600980090002 0x1b9c0cd80170579 0x11e40b94017813e) (w 0x1e240a98307141e 0x52c0174019813e 0x2abc00440218cc2 0x25fc65e82688013)))) (q (q (q (w 0x124674402f8572 0x2c2608ab90c3e 0xb1c6c080d9000e 0xde0be8015024e) (w 0x329a01ec1bd03b5 0x3dbc7b4401d803a 0x4c201ac47b006a 0xef44a789550bd6)) (q (w 0x12603383cd0126 0x8a401781090079 0x13e01a8afa807b 0x16e0e482230169) (w 0x13e06580e9009d 0x374402ec7890159 0x2d4272809f02a6 0xfc19c804f0392))) (q (q (w 0xb1c0ec811702e2 0xbc187829f0206 0x2411480370c3e 0xf8201fc0fb02f2) (w 0x32c07480351be2 0x1c01e806300b6 0xbc14f830f007e 0x40c07d861f02f2)) (q (w 0xbe01b82290012 0x26cc42a826d10b1 0x32c00689a5061e 0x5c403c83390256) (w 0x27c3738065022e 0xbb40e189e2801b 0x25b403081e9062e 0xb1c10889650016))))) (q (q (q (q (w 0x1f8c00682a9025a 0xae4155897f0dc6 0x8a4004802f00ca 0x1bc01d400d806e) (w 0x2418981190e32 0x3ec019402f82a6 0x843ef4035801a 0xa443fe84f9008e)) (q (w 0x54c5bc89748043 0x296413c84c90042 0x7240e181bd018a 0x68404f86e700ca) (w 0x160c2fd88368043 0x9fc1a38ea7010a 0x272c0328005003a 0x7615c897f013e))) (q (q (w 0x8a401081630065 0x40178d848043 0x1a200ec009003a 0x9ea017cea7010a) (w 0x38b401783bd0b06 0x34010801d0232 0x1b9c01b822900ca 0xd415c897f013e)) (q (w 0xd403280490012 0x360048229006e 0xc3c6e8805d013d 0x49406c8ab902a6) (w 0x360430f8175000e 0x340a08125026e 0x863c78004803b 0xce4a981dd1069)))) (q (q (q (w 0x25544ad8d6f1dfd 0xcc01bc26d006b 0x26cc18781608077 0x3b9c4af403d8212) (w 0x204065803d006e 0x27c37383390212 0x92a01bc2b9133a 0x2f340de8137061e)) (q (w 0xd601a88de807b 0xc3c78b829b026d 0x1452c8c76807f 0xfc4d9824b0392) (w 0xaa44b2803d006a 0x1b9c0a68037022a 0x267414887fd013e 0xde15587e30572))) (q (q (w 0x3a9c01ecc351065 0x42404080cb0076 0x267404f86e70672 0xcc531403b8572) (w 0x15a426040338cc6 0x196c27f818b02a6 0x36044b280350066 0xec08a814f0552)) (q (w 0x2674006814d006e 0x7415587e30572 0x3ac4257401d8012 0x1e2427f84790cc2) (w 0x36455c8153013e 0x4dc00382a91b02 0x5040ba81250c3e 0xbcc13b802e800f)))))) (q (q (q (q (q (w 0x37440a980b1004a 0x22b46b989bc804b 0xce4188802f9b7a 0xf0a019c12b0212) (w 0x236c66688750776 0x4da019c1090066 0x255201bc311179a 0xa1a01dc8df0fda)) (q (w 0xaac37182ed1ba6 0x19a409181ca808f 0x1f4c2f584891342 0xae454d82910ffa) (w 0x235c468886111b6 0x1452c803b008e 0x4dc0b181a10392 0xaa404c80370622))) (q (q (w 0x5340198115007e 0xa443fe809f0dce 0x1c15587e30dc6 0x2c3427a809c8067) (w 0x198408f40378cf6 0x1f400784f90ffe 0x27c37380f90242 0x1e7404b807c801f)) (q (w 0xdc0078b291ba2 0xbc010830f0416 0x4ac19c82910ffa 0x27c37381091c5a) (w 0x3a9c01e8874801f 0x27c3738109001e 0x25540ee8836801f 0x236446d802311be)))) (q (q (q (w 0x3d405f88d11046 0x1052010c313008e 0x27c4e58a59008e 0x2ca401240238416) (w 0x1b8c3cc820b0046 0x27c3738e2d0556 0xaa46c080210626 0xcc0078115029e)) (q (w 0x340a6801d000e 0x9844ff40078012 0x14c0cd400d99ca 0x2c030400f8146) (w 0x5f460682c70c2a 0x1854003400b829a 0x1c0058008803b 0x1b9c76c800e8017))) (q (q (w 0x3e15c897f013e 0xd045cd858b03c1 0x8cc116857f1dfe 0xef400780c3021e) (w 0x26744bf80a31db2 0x8042f687e30572 0x8ba010c2ab0dc6 0xd0c1a382571112)) (q (w 0x15fc15b8b9b065a 0x186448a8027121e 0x17b4010808f0126 0x1f8c37182b9133a) (w 0x8600482010556 0x86c11983531815 0xd541de80c3021e 0x168415587e30146))))) (q (q (q (q (w 0x8e15c899d0402 0x2564011809302d1 0x18ac01088a70316 0xde43de40218012) (w 0x350c0f583bf0b7a 0x198c14887f103f2 0x86c0f54025821e 0x17b413e827f065a)) (q (w 0x30c0878025804a 0x27c37380a30336 0xae44bf82910fe2 0x226c15587e30dc6) (w 0x9e331894f1276 0x9c017c09306cd 0x24010895312aa 0xfec06640218c56))) (q (q (w 0xc1678db9041e 0x7c16c4003819e 0x66c02080030406 0x1ff404f86e70146) (w 0x75c15587e30cb6 0xa443f882b9133a 0x9e30c8d5e8007 0x237453188d90006)) (q (w 0x235c06488df0f06 0x1f8c010887f11a6 0x1c004801d0556 0x15fc01140038016) (w 0xae44bf8ed9001e 0xed402c82f0801f 0x22242bf8eff05b2 0x22c30c8915121e)))) (q (q (q (w 0x18ac100800f0126 0x1b8c15c899d0cfe 0x2142007c0090556 0x3c05181010626) (w 0x74004800f005e 0x9c2007c0070006 0x196c17282cf0a2e 0x234c12783810cd6)) (q (w 0xaac3f182910ffa 0x86c1a985c0803b 0x5dc13e801f076a 0xc44288401f85b2) (w 0x30c020801f003a 0x19fc31580a30336 0x27c37388df10fe 0xaac3f182b912fe))) (q (q (w 0x9c46c878311ae 0x2c001800f0c2a 0x3d2001c0070012 0xaac371804b1de2) (w 0x13a44a9400b8012 0x3774187831110a2 0x2c00a813b12aa 0x68400382910fe2)) (q (w 0x564001804b0002 0x23745318e5e8007 0x23416e8f14800f 0x15c442b400b83de) (w 0x761da8030801f 0x215a00fc30910a1 0xc2442a8859025e 0x1fc4080801f0616)))))))) (q (q (q (q (q (q (w 0x50c30a82bd0522 0xc2c003401f8006 0x7c46b88df11b6 0x1e30a82910fe2) (w 0x371200fc61f1225 0x2912010c31102c6 0x2aac48c8985032a 0x70c1a9876b0042)) (q (w 0x1cdc41388471112 0x42c00f82010c3e 0x1140038b870202 0x267414887f1002e) (w 0x22c70782bd0572 0x185404f86e70336 0x2dc00480030286 0x240018143008a))) (q (q (w 0x7e0e18042800f 0x383c30f8827108e 0x27c15e86e70202 0xc0a18009008a) (w 0x50c05c4007800e 0x1e00380030012 0x24c4011c26b0175 0x20bc42881c30166)) (q (w 0x40470780451226 0x1b9c5c38153057a 0x9e0a18009013e 0x3bfc16c85b10061) (w 0xbe1008831103a 0x2943a8801d0b41 0x80415c899d1146 0x131427e883a8067)))) (q (q (q (w 0xb642d8838b0062 0x3e400880051dfe 0x214a018c2010202 0x70c011400f801e) (w 0x162c2d9832c8047 0x3bfc2b880e710fa 0x3c01180050afe 0xcc0178031006a)) (q (w 0x11415c899d0c32 0x1f8c0618e0f002e 0x22c15e81010556 0x1b9c5c381530336) (w 0x9c1008143013e 0x3e0048003000e 0x222477f801d05b1 0x9c100800f122a))) (q (q (w 0xaf402282b9133a 0x27c373819b0116 0x240018143000e 0x20bc00f8850801f) (w 0x22406e8054802f 0x20ec15882d8803b 0x7c1148853109a 0xcc005802f02d6)) (q (w 0xae44ce8127003a 0x80404581010d36 0x1140cd8101002e 0x113c0a182bd1c1e) (w 0xc0078009054e 0x134006400f800e 0x74093800b02d6 0xaf407c8039002a))))) (q (q (q (q (w 0xc0a18009001e 0x8542d24017800e 0x9dc139820507ae 0x236c03285eb1666) (w 0xaac3d882910fa6 0x235c3c182b31546 0x186446f807f11b2 0x1140cd88cd002e)) (q (w 0x50c153844f001e 0x1e0048003000e 0x664154814302f9 0x7c423810105de) (w 0xa9c65e844f0e8a 0x1c00480930c46 0x211c11b8056801f 0x26426084c909fa))) (q (q (w 0x5f400682a91b02 0x188c093800b029a 0x3b640cd81530286 0x1f8c07c81010226) (w 0xaac0518a05089e 0x3c30b8009054e 0xac262400b800e 0x1ddc07c80150012)) (q (w 0xe4466809f0146 0x2c003862311b2 0x343118d5e801b 0x187400380090016) (w 0x1874003400b800e 0xc4c0368056801b 0x2e740a9819b0786 0x28c080809f0dce)))) (q (q (q (w 0x28c0808d11001a 0x5e1858020801f 0x51446784390781 0x219c6f880af0776) (w 0x70c0de81c9108e 0x243c444891b002e 0x32f404780930e6e 0x27c373800b001e)) (q (w 0x440d9400f8012 0x106c29780e4802f 0x372c4968c770466 0x4400289370d3a) (w 0xa443fe877700da 0x42c1538a051db2 0x1b9c0cd80a3021e 0x92002c009013e))) (q (q (w 0x250c4ab895d1b3a 0x1fc43a28017000a 0x281476c85990522 0x28c087810b054e) (w 0x1b9c0cd8b9d02a6 0x1aa002c009013e 0x219c0dc818701da 0x83c292816d0672)) (q (w 0x2aac48c88470f66 0x50c002891b1f0a 0x1b9c051819b0202 0x1614887fd013e) (w 0x219c03987291be1 0x460048cbd02da 0x38c6f880a9070d 0x4041a988470386)))))) (q (q (w 0x32f400882bd0216 0x243c39b808f0116 0x1ff4555820f1112 0x3e143d985250522) (w 0x14049891b1232 0x340058007001e 0x3c40bf40118012 0x219c0c4818700ea)) (q (w 0x50c0b681c3061e 0x54c0288b87108e 0x83c29283390022 0x3e1455589190f66) (w 0x1465e80931236 0x1b9c0058007001e 0x2414887fd013e 0x160038617001a))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1761313),(1,15436529818),(2,113261911924768),(3,15436529696),(4,46),(5,16980033568),(9,183),(10,2072790),(12,1117015867252981830),(13,31608162059501635844994437349188368909547776245783),(20,127008090284239),(22,76171182000718603897716768),(28,14564114486),(37,704545),(65,1053945678844493871),(79,428),(80,8264952087524081369121),(88,12766160308987115528246),(94,9298167919527609155616),(109,123707272380444),(122,12214255649),(130,9298276029016866521177),(132,1548445),(169,14362787926),(177,11611144337),(178,12617957546),(187,58830852251686),(193,11812470941),(215,5906292758),(218,30831187460379394424700950),(320,9150666047630171045977),(323,3691397142),(339,432),(341,420),(454,68726658097231),(490,6174728218),(496,2147721230),(499,262473514573395310948597170186),(511,1745010702),(541,1540284404713398287),(562,1008905284121591904),(883,3514655),(908,123155504037921),(930,3547447),(964,3514711),(972,3514715),(1009,3449203),(1018,68725987016736),(1020,68725986951200),(1167,24832032869),(1208,9150621011627119288416),(1242,12766281923774676959310),(1305,190221686333466),(1455,188022394642454),(1619,8486511180284925698087),(1656,767592345192441872949510070319),(1675,123705796304985),(1687,1288072927291588630),(1699,190221350682650),(1711,927841582420713487),(1730,123155772473377),(1856,262473514573395310948597170203),(1956,6641625096038661234721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2500257 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x12006c10516bd 0x36a002c0070c46 0x185c01688d107c2 0x1400380091abe) (w 0x3a0428e400f8016 0xee421c83d50996 0x1fe429587f508f2 0x27c3cc840f11a6)) (q (w 0x1c007802902a6 0x2c00288df0072 0x2c446840118bae 0x54c04f87990022) (w 0xe4003800f0052 0x46005800511be 0x11e40da84390035 0x23443fc80bd0a56))) (q (q (w 0x103c469887f0b32 0x236c04f87990dce 0x237c01c802902a6 0x1e6400880b111b2) (w 0x2c46f88db013e 0x1c007802902a6 0x1c30b80050072 0x58c05040058026)) (q (w 0x1192003c1a11b0a 0x60c38c829b1e92 0x68418580070626 0x2e0a58878800f) (w 0x2c0a5838d10e5 0x1b9c00089b51a5e 0x2e025809f0f32 0xaa4041825b02c9)))) (q (q (q (w 0x2c0848183050e 0x44c00081a1002a 0x24002804b01ea 0x24c678400b8c3a) (w 0x44c15383ff0e8a 0x24002804b01ea 0x4c00580030286 0x1e18880068017)) (q (w 0x5da007c6230015 0xf9c4988971194e 0xa041d984910a66 0x6bc5198d470876) (w 0x1e240038019001a 0x1f8c48f809f0f32 0x22c00080150556 0x4c07a811307fe))) (q (w 0x345c51940018096 0x44c0a18001035e 0x1e6400980f50006 0x684004800f013e) (w 0x2c20780050096 0xb0c32 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500257 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,Z935,(R u98 Z1942 98),Z2787⟩,⟨⟨(R u15 Z302 15),Z3984,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u119 Z1159 119),(R (R Z2112 u97 97) u109 109),Z3082⟩,⟨⟨(R u15 Z518 15),Z4091,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u96 (R u92 Z1425 92) 96),Z2262,Z3434⟩,⟨Z712,(R u98 Z1737 98),Z2511,Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),(R u119 Z1990 119),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R Z347 u79 79),Z4008,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u96 Z1226 96),(R u98 Z2157 98),Z3192⟩,⟨⟨(R Z561 u79 79),Z4117,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1469 u31 31) u61 61),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3517⟩,⟨Z777,Z1777,(R (R Z2616 u55 55) u59 59),Z3760⟩⟩,⟨⟨⟨Z174,Z3923,Z174,Z174⟩,Z1058,Z2029,(R Z2883 u55 55)⟩,⟨⟨(R u1 Z411 1),Z4029,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1267,(R (R Z2219 u111 111) u123 123),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z613,Z4144,Z613,Z613⟩,Z1509,Z2345,Z3577⟩,⟨(R u96 Z819 96),(R u98 Z1826 98),Z2673,Z3803⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3944,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),Z2057,Z2965⟩,⟨⟨(R u65 Z452 65),Z4051,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u92 (R u82 Z1328 82) 92),Z2240,Z3331⟩,⟨⟨(R (R Z666 u79 79) u109 109),Z4167,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,(R u96 Z1541 96),Z2449,Z3637⟩,⟨(R u18 (R Z900 u2 2) 18),(R u45 Z1867 45),(R (R Z2724 u55 55) u61 61),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u98 Z1949 98),Z2795⟩,⟨⟨Z310,Z3993,Z310,Z310⟩,Z1186,(R u34 Z2119 34),(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z522,Z4101,Z522,Z522⟩,(R u96 (R u92 Z1432 92) 96),Z2268,Z3462⟩,⟨Z721,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2551 18) 34),Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3907,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,Z2014,(R u119 Z2855 119)⟩,⟨⟨Z366,Z4014,Z366,Z366⟩,Z1235,Z2170,(R Z3199 u61 61)⟩,⟨⟨Z572,Z4122,Z572,Z572⟩,Z1478,(R u45 Z2331 45),Z3525⟩,⟨(R u15 Z782 15),Z1792,(R u119 Z2639 119),Z3765⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3929,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1072,Z2039,(R u119 Z2891 119)⟩,⟨⟨(R u1 Z421 1),Z4034,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1286 u121 121),Z2223,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z621 15),Z4150,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1526 u32 32),Z2368,Z3591⟩,⟨(R u96 Z823 96),(R u98 Z1836 98),Z2690,Z3810⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3950,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),Z2061,(R u57 Z2971 57)⟩,⟨⟨Z472,Z4057,Z472,Z472⟩,Z1341,Z2244,Z3339⟩,⟨Z679,Z1551,(R Z2459 u47 47),Z3644⟩,⟨(R u82 Z906 82),Z1881,Z2753,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3885,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z967,Z1959,Z2804⟩,⟨⟨(R u15 Z318 15),Z3999,(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1208 u32 32),(R u34 Z2128 34),Z3111⟩,⟨⟨(R u15 Z530 15),Z4107,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u96 (R u92 Z1438 92) 96),Z2274,Z3467⟩,⟨(R u15 Z729 15),Z1754,(R u98 (R u82 Z2577 82) 98),Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3913,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,Z2018,Z2872⟩,⟨⟨Z395,Z4018,Z395,Z395⟩,(R u57 Z1245 57),(R (R Z2193 u47 47) u59 59),Z3221⟩,⟨⟨(R Z590 u28 28),Z4135,(R Z590 u28 28),(R Z590 u28 28)⟩,(R (R Z1496 u95 95) u125 125),(R u45 Z2336 45),Z3540⟩,⟨Z790,(R u34 Z1800 34),Z2653,Z3787⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3934,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),Z2045,(R Z2911 u128 128)⟩,⟨⟨Z429,Z4041,Z429,Z429⟩,(R u18 Z1296 18),Z2228,Z3317⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z4154,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,(R u96 Z1530 96),Z2374,Z3596⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z2696,Z3823⟩⟩,⟨⟨⟨Z275,Z3955,Z275,Z275⟩,Z1130,(R u45 Z2065 45),Z2991⟩,⟨⟨Z497,Z4061,Z497,Z497⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2253,Z3363⟩,⟨Z693,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2476,Z3682⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),Z2761,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3895,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),(R (R Z1979 u47 47) u55 55),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z330,Z4004,Z330,Z330⟩,(R u96 Z1217 96),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z548,Z4112,Z548,Z548⟩,Z1447,(R u45 Z2285 45),Z3496⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1766,Z2594,Z3739⟩⟩,⟨⟨⟨Z159,Z3918,Z159,Z159⟩,Z1046,Z2025,Z2879⟩,⟨⟨Z402,Z4025,Z402,Z402⟩,(R u57 Z1254 57),Z2205,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u92 Z599 92),Z4140,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1500,Z2341,Z3559⟩,⟨(R u96 Z815 96),(R u34 Z1810 34),Z2664,Z3794⟩⟩,⟨⟨⟨Z218,Z3939,Z218,Z218⟩,(R u18 Z1094 18),Z2053,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4045,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1319 82),Z2233,Z3323⟩,⟨⟨(R u45 Z637 45),Z4160,(R u45 Z637 45),(R u45 Z637 45)⟩,Z1536,(R Z2380 u109 109),Z3620⟩,⟨(R u82 (R u65 Z862 65) 82),(R u45 Z1854 45),Z2710,Z3829⟩⟩,⟨⟨⟨Z293,Z3960,Z293,Z293⟩,(R (R Z1151 u31 31) u55 55),(R u57 (R u45 Z2076 45) 57),(R Z3015 u121 121)⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,(R u92 Z1375 92),Z2257,Z3405⟩,⟨Z701,(R u34 (R u1 Z1669 1) 34),(R (R Z2485 u111 111) u128 128),Z3688⟩,⟨Z922,(R u34 Z1917 34),Z2776,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3876,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z936,(R u98 Z1943 98),Z2788⟩,⟨⟨Z307,Z3985,Z307,Z307⟩,(R Z1176 u95 95),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3085⟩,⟨⟨(R u15 Z519 15),Z4093,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u96 (R u92 Z1426 92) 96),Z2265,Z3437⟩,⟨Z718,(R u98 Z1739 98),(R (R Z2538 u97 97) u121 121),Z3718⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3901,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 (R u82 Z1010 82) 92),(R Z2006 u111 111),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R Z348 u79 79),Z4009,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1227,(R u98 Z2158 98),Z3193⟩,⟨⟨(R Z563 u79 79),Z4118,(R Z563 u79 79),(R Z563 u79 79)⟩,(R (R Z1470 u31 31) u61 61),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3519⟩,⟨(R u15 Z778 15),Z1780,(R (R Z2619 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨Z185,Z3924,Z185,Z185⟩,Z1063,Z2031,(R Z2884 u55 55)⟩,⟨⟨(R u1 Z415 1),Z4030,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1273,(R Z2220 u123 123),(R u63 Z3265 63)⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,Z1510,Z2348,Z3578⟩,⟨(R u96 Z820 96),(R u98 Z1827 98),Z2678,Z3806⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3945,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),Z2058,(R u57 Z2966 57)⟩,⟨⟨Z459,Z4053,Z459,Z459⟩,(R u92 (R u82 Z1329 82) 92),Z2241,Z3333⟩,⟨(R (R Z670 u79 79) u109 109),(R u96 Z1542 96),Z2453,Z3639⟩,⟨(R u82 Z901 82),Z1868,(R (R Z2726 u55 55) u61 61),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,Z941,(R u98 Z1950 98),Z2799⟩,⟨⟨(R u15 Z314 15),Z3994,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1188,(R u34 Z2122 34),(R (R Z3094 u28 28) u59 59)⟩,⟨⟨(R u15 Z524 15),Z4103,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u96 (R u92 Z1433 92) 96),Z2269,Z3463⟩,⟨Z723,Z1746,(R u34 (R u18 Z2557 18) 34),Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3909,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1025,Z2015,Z2859⟩,⟨⟨Z372,Z4015,Z372,Z372⟩,Z1236,Z2172,(R Z3200 u61 61)⟩,⟨⟨Z574,Z4123,Z574,Z574⟩,Z1481,(R u45 Z2332 45),Z3536⟩,⟨(R u15 Z784 15),(R Z1794 u97 97),(R Z2644 u123 123),Z3773⟩⟩,⟨⟨⟨Z194,Z3931,Z194,Z194⟩,Z1074,Z2041,(R u119 Z2895 119)⟩,⟨⟨(R u1 Z423 1),Z4036,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1287 u121 121),Z2224,(R u63 Z3270 63)⟩,⟨⟨(R u45 (R u15 Z622 15) 45),Z4151,(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,(R u96 Z1527 96),Z2369,Z3593⟩,⟨(R Z825 u79 79),(R u98 Z1837 98),Z2691,Z3813⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3952,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),Z2062,(R u57 Z2972 57)⟩,⟨⟨(R Z484 u2 2),Z4058,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1355,Z2247,Z3341⟩,⟨Z680,(R u96 (R u92 Z1643 92) 96),(R Z2460 u47 47),Z3651⟩,⟨(R u82 Z907 82),(R (R Z1900 u97 97) u109 109),Z2755,Z3848⟩⟩⟩,⟨⟨⟨⟨Z88,Z3886,Z88,Z88⟩,Z970,Z1962,Z2805⟩,⟨⟨(R u15 Z320 15),Z4000,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u96 Z1210 96),(R u34 Z2134 34),(R u92 Z3112 92)⟩,⟨⟨(R u15 Z531 15),Z4108,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u96 (R u92 Z1439 92) 96),Z2275,Z3488⟩,⟨(R u15 Z735 15),Z1763,(R u98 (R u82 Z2583 82) 98),Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3914,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,Z2019,Z2873⟩,⟨⟨Z399,Z4020,Z399,Z399⟩,Z1247,(R (R Z2195 u47 47) u59 59),Z3222⟩,⟨⟨(R Z591 u28 28),Z4136,(R Z591 u28 28),(R Z591 u28 28)⟩,(R (R Z1497 u95 95) u125 125),(R u45 Z2337 45),Z3542⟩,⟨Z792,(R u34 Z1801 34),Z2654,Z3789⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3935,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),Z2046,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),Z2229,Z3318⟩,⟨⟨(R u15 Z632 15),Z4156,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1532,Z2375,Z3598⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z2697,Z3826⟩⟩,⟨⟨⟨Z281,Z3956,Z281,Z281⟩,Z1132,(R u57 Z2067 57),Z3003⟩,⟨⟨Z498,Z4063,Z498,Z498⟩,(R (R Z1367 u31 31) u59 59),Z2254,Z3385⟩,⟨Z694,(R u34 (R u1 Z1663 1) 34),Z2479,Z3683⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),Z2762,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3896,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R (R Z1982 u47 47) u55 55),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z332,Z4005,Z332,Z332⟩,(R u96 Z1222 96),(R u98 Z2151 98),Z3177⟩,⟨⟨Z554,Z4113,Z554,Z554⟩,Z1453,(R u45 Z2294 45),Z3498⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1768,Z2597,Z3741⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3920,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1048,Z2026,(R Z2880 u55 55)⟩,⟨⟨Z403,Z4026,Z403,Z403⟩,Z1256,Z2211,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u92 Z601 92),Z4141,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1506,Z2342,Z3572⟩,⟨Z816,(R u34 Z1811 34),Z2665,Z3795⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3941,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1103 82),Z2054,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1322 82),Z2235,Z3325⟩,⟨⟨(R u45 Z638 45),Z4161,(R u45 Z638 45),(R u45 Z638 45)⟩,(R u96 Z1538 96),Z2435,Z3632⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,Z2719,Z3830⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3981,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R u45 Z2077 45),(R Z3016 u121 121)⟩,⟨⟨(R u15 Z513 15),Z4085,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1393 u95 95) u123 123),Z2258,Z3412⟩,⟨Z702,(R u34 (R Z1729 u2 2) 34),(R (R Z2486 u111 111) u128 128),Z3689⟩,⟨Z924,(R u34 Z1922 34),Z2778,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,(R u98 Z1944 98),Z2793⟩,⟨⟨(R u15 Z308 15),Z3986,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1182,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3088⟩,⟨⟨Z520,Z4095,Z520,Z520⟩,(R u96 (R u92 Z1427 92) 96),Z2266,Z3452⟩,⟨Z719,(R u98 Z1740 98),(R (R Z2539 u97 97) u121 121),Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 (R u82 Z1011 82) 92),Z2011,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R Z352 u79 79),Z4010,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u96 Z1228 96),(R u98 Z2160 98),Z3194⟩,⟨⟨(R Z564 u79 79),Z4119,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1471 u31 31) u61 61),Z2329,Z3521⟩,⟨(R u15 Z779 15),Z1789,(R (R Z2620 u55 55) u59 59),Z3763⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3926,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1064,Z2032,(R u119 Z2886 119)⟩,⟨⟨(R u1 Z417 1),Z4032,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1283 u121 121),(R (R Z2221 u111 111) u123 123),(R u63 Z3266 63)⟩,⟨⟨(R u15 Z619 15),Z4146,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1519,Z2349,Z3579⟩,⟨Z821,(R u98 Z1828 98),Z2681,Z3808⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3947,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),Z2059,(R u57 Z2968 57)⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,(R u82 Z1332 82),Z2242,Z3335⟩,⟨Z671,Z1545,(R Z2456 u47 47),Z3641⟩,⟨(R u82 Z902 82),(R u45 Z1872 45),(R u119 Z2730 119),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,Z1955,Z2800⟩,⟨⟨(R u15 Z315 15),Z3995,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1189,(R u34 Z2125 34),(R (R Z3095 u28 28) u59 59)⟩,⟨⟨(R u15 Z525 15),Z4105,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u92 Z1436 92),Z2272,Z3464⟩,⟨(R u15 Z725 15),Z1751,(R u34 (R u18 Z2560 18) 34),Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3911,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1027,Z2016,Z2870⟩,⟨⟨Z377,Z4016,Z377,Z377⟩,(R u57 Z1239 57),Z2179,(R Z3201 u61 61)⟩,⟨⟨Z587,Z4133,Z587,Z587⟩,(R Z1494 u95 95),(R u45 Z2333 45),Z3538⟩,⟨(R u15 Z786 15),(R Z1795 u97 97),Z2647,Z3774⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3932,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1075,Z2042,Z2897⟩,⟨⟨(R u1 Z424 1),Z4038,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2226,(R u63 Z3272 63)⟩,⟨⟨(R u45 Z628 45),Z4152,(R u45 Z628 45),(R u45 Z628 45)⟩,(R u96 Z1528 96),Z2370,Z3594⟩,⟨Z830,(R u98 Z1838 98),Z2692,Z3816⟩⟩,⟨⟨⟨Z249,Z3953,Z249,Z249⟩,Z1126,Z2063,Z2977⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2250,Z3352⟩,⟨Z681,(R u96 (R u92 Z1644 92) 96),Z2472,Z3661⟩,⟨(R u82 Z909 82),(R (R Z1903 u97 97) u109 109),Z2756,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3890,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z971 18),Z1965,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z323,Z4002,Z323,Z323⟩,(R u96 Z1213 96),(R u34 Z2135 34),(R u92 Z3113 92)⟩,⟨⟨Z542,Z4109,Z542,Z542⟩,(R u92 Z1440 92),(R u45 Z2281 45),Z3491⟩,⟨(R (R u15 Z745 15) u31 31),Z1764,(R u98 (R u82 Z2586 82) 98),Z3737⟩⟩,⟨⟨⟨Z146,Z3916,Z146,Z146⟩,Z1043,Z2020,Z2874⟩,⟨⟨Z400,Z4022,Z400,Z400⟩,(R u57 Z1248 57),(R (R Z2196 u47 47) u59 59),Z3223⟩,⟨⟨(R u92 Z594 92),Z4137,(R u92 Z594 92),(R u92 Z594 92)⟩,(R Z1498 u125 125),(R u45 Z2338 45),Z3543⟩,⟨Z795,(R u34 Z1802 34),Z2655,Z3791⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3936,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1083 18),Z2051,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z440 65),Z4043,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1306 18),Z2230,Z3319⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z4157,(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,Z1533,(R Z2376 u109 109),Z3603⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z2699,Z3827⟩⟩,⟨⟨⟨Z287,Z3957,Z287,Z287⟩,Z1135,(R u57 (R u45 Z2070 45) 57),Z3004⟩,⟨⟨(R Z509 u66 66),Z4064,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u92 Z1369 92),Z2255,Z3399⟩,⟨Z695,(R u34 (R u1 Z1666 1) 34),(R (R Z2482 u111 111) u128 128),Z3684⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),Z2767,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3898,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 (R u82 Z998 82) 92),(R (R Z1983 u47 47) u55 55),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z333,Z4006,Z333,Z333⟩,(R u96 Z1223 96),(R u98 Z2152 98),Z3188⟩,⟨⟨Z558,Z4115,Z558,Z558⟩,Z1455,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3500⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1769,Z2598,Z3756⟩⟩,⟨⟨⟨Z172,Z3921,Z172,Z172⟩,Z1051,Z2027,(R Z2881 u55 55)⟩,⟨⟨Z404,Z4027,Z404,Z404⟩,Z1262,(R (R Z2217 u111 111) u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z606,Z4142,Z606,Z606⟩,Z1507,Z2343,Z3574⟩,⟨(R u96 Z817 96),(R u34 Z1812 34),Z2670,Z3799⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3942,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1107 82),Z2055,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1323 82),Z2236,Z3327⟩,⟨⟨Z650,Z4163,Z650,Z650⟩,(R u96 Z1539 96),Z2446,Z3633⟩,⟨(R u82 (R u65 Z866 65) 82),(R u45 Z1860 45),(R (R Z2721 u55 55) u61 61),Z3831⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3982,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1154 u31 31) u55 55),(R u57 (R u45 Z2083 45) 57),Z3017⟩,⟨⟨Z516,Z4087,Z516,Z516⟩,(R u96 (R u92 Z1421 92) 96),Z2259,Z3415⟩,⟨Z704,(R u98 Z1735 98),(R Z2487 u128 128),Z3690⟩,⟨Z926,(R u98 Z1932 98),Z2779,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R u98 Z1948 98),Z2794⟩,⟨⟨(R u15 Z309 15),Z3991,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1185,Z2117,(R Z3092 u59 59)⟩,⟨⟨Z521,Z4099,Z521,Z521⟩,(R u92 Z1429 92),Z2267,Z3460⟩,⟨Z720,(R u98 Z1742 98),Z2541,Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3906,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),Z2013,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z353,Z4013,Z353,Z353⟩,Z1231,(R u98 Z2161 98),(R Z3198 u61 61)⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,(R (R Z1473 u31 31) u61 61),(R u45 Z2330 45),Z3524⟩,⟨(R u15 Z781 15),Z1790,(R u119 Z2626 119),Z3764⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3928,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1069,Z2034,(R u119 Z2888 119)⟩,⟨⟨(R u1 Z420 1),Z4033,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1285 u121 121),(R (R Z2222 u111 111) u123 123),(R u63 Z3267 63)⟩,⟨⟨(R u15 Z620 15),Z4149,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1520,Z2367,Z3589⟩,⟨(R u96 Z822 96),(R u98 Z1829 98),Z2682,Z3809⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3949,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),Z2060,(R u57 Z2969 57)⟩,⟨⟨Z471,Z4056,Z471,Z471⟩,(R u82 Z1334 82),Z2243,Z3337⟩,⟨Z678,Z1546,(R Z2458 u47 47),Z3642⟩,⟨(R u82 Z903 82),Z1875,(R Z2751 u125 125),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,Z1958,Z2802⟩,⟨⟨(R u15 Z317 15),Z3996,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1192,(R u34 Z2126 34),(R (R Z3096 u28 28) u59 59)⟩,⟨⟨(R u15 Z529 15),Z4106,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u96 (R u92 Z1437 92) 96),Z2273,Z3465⟩,⟨(R u15 Z726 15),Z1752,(R u34 (R u18 Z2561 18) 34),Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3912,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,Z2017,Z2871⟩,⟨⟨Z378,Z4017,Z378,Z378⟩,(R u57 Z1242 57),(R (R Z2191 u47 47) u59 59),Z3220⟩,⟨⟨(R Z588 u28 28),Z4134,(R Z588 u28 28),(R Z588 u28 28)⟩,(R (R Z1495 u95 95) u125 125),(R u45 Z2335 45),Z3539⟩,⟨Z788,Z1799,Z2652,Z3786⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3933,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,Z2044,Z2901⟩,⟨⟨(R u1 Z426 1),Z4039,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1293 18),Z2227,(R Z3290 u32 32)⟩,⟨⟨(R u15 Z630 15),Z4153,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u96 Z1529 96),Z2371,Z3595⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z2693,Z3817⟩⟩,⟨⟨⟨Z261,Z3954,Z261,Z261⟩,Z1129,Z2064,Z2978⟩,⟨⟨Z491,Z4060,Z491,Z491⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2252,Z3353⟩,⟨Z692,(R u96 (R u92 Z1649 92) 96),Z2474,Z3680⟩,⟨(R u82 Z910 82),Z1905,Z2757,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3891,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z974 18),Z1971,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z329,Z4003,Z329,Z329⟩,(R u96 Z1216 96),(R u98 Z2145 98),(R u92 Z3117 92)⟩,⟨⟨Z547,Z4110,Z547,Z547⟩,(R u92 Z1444 92),(R u45 Z2283 45),Z3495⟩,⟨(R (R u15 Z746 15) u47 47),Z1765,(R u98 (R u82 Z2587 82) 98),Z3738⟩⟩,⟨⟨⟨Z158,Z3917,Z158,Z158⟩,Z1044,Z2021,Z2878⟩,⟨⟨Z401,Z4023,Z401,Z401⟩,(R u57 Z1251 57),Z2200,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u92 Z597 92),Z4139,(R u92 Z597 92),(R u92 Z597 92)⟩,(R (R Z1499 u95 95) u125 125),(R u45 Z2339 45),Z3547⟩,⟨Z814,(R u34 Z1803 34),Z2656,Z3793⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3938,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),Z2052,(R u57 Z2932 57)⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R u82 Z1316 82) 92),Z2231,Z3321⟩,⟨⟨(R u45 (R u15 Z634 15) 45),Z4158,(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,Z1535,(R Z2377 u109 109),Z3613⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z2700,Z3828⟩⟩,⟨⟨⟨Z288,Z3959,Z288,Z288⟩,Z1141,(R u57 Z2074 57),(R Z3013 u121 121)⟩,⟨⟨(R Z510 u66 66),Z4079,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u92 Z1370 92),Z2256,Z3403⟩,⟨Z699,(R u34 (R u1 Z1668 1) 34),(R (R Z2484 u111 111) u128 128),Z3686⟩,⟨Z917,(R u34 Z1916 34),Z2768,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 (R u82 Z1007 82) 92),(R (R Z1984 u47 47) u55 55),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z336,Z4007,Z336,Z336⟩,(R u96 Z1225 96),(R u98 Z2154 98),Z3191⟩,⟨⟨(R Z559 u79 79),Z4116,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1464,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3505⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1770,(R (R Z2615 u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨Z173,Z3922,Z173,Z173⟩,Z1057,Z2028,(R Z2882 u55 55)⟩,⟨⟨Z405,Z4028,Z405,Z405⟩,Z1264,(R Z2218 u111 111),(R Z3229 u128 128)⟩,⟨⟨(R u92 Z607 92),Z4143,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1508,Z2344,Z3575⟩,⟨Z818,(R u34 Z1813 34),Z2671,Z3800⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3943,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),Z2056,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R u82 Z1325 82) 92),Z2239,Z3328⟩,⟨⟨Z652,Z4164,Z652,Z652⟩,(R u96 Z1540 96),Z2448,Z3635⟩,⟨(R u18 Z891 18),(R u45 Z1866 45),(R (R Z2722 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨Z300,Z3983,Z300,Z300⟩,(R (R Z1155 u31 31) u55 55),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3071⟩,⟨⟨(R u15 Z517 15),Z4088,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u92 Z1424 92),Z2261,Z3432⟩,⟨Z706,(R u98 Z1736 98),(R u57 Z2499 57),Z3691⟩,⟨Z934,(R u98 Z1936 98),Z2781,Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
