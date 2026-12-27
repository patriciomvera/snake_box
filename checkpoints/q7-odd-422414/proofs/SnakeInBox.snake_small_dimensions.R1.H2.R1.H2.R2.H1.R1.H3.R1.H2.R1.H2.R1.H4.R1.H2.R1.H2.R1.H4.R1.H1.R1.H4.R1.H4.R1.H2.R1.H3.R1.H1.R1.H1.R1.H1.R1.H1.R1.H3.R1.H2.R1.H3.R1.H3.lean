import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899417102) (lf 9298154428528259072156) (lf 15369109520)) (node (lf 10671497359) (lf 12416639145) (lf 64329148424243) (lf 14631067738)) (node (lf 10330428900450345598996) (lf 1646729) (lf 3547567) (lf 133055537627226)) (node (lf 53328528777241) (lf 16443482325) (lf 3490145) (lf 53328528777241))) (node (node (lf 4765048839) (lf 63225878454323) (lf 106994141352965631956762658) (lf 10201374744)) (node (lf 1812111379) (lf 12550824091) (lf 68727329415221) (lf 15033172014)) (node (lf 50031738707979) (lf 14832771277) (lf 3178789) (lf 16644874360)) (node (lf 1417385) (lf 16711950537) (lf 3375473) (lf 1417385))) (node (node (lf 900812294115631238) (lf 8929061901273753084066) (lf 1908841) (lf 123155772080156)) (node (lf 1220629) (lf 614467) (lf 1693423836756607080) (lf 12214681654)) (node (lf 6862900449933387776138) (lf 6510223437) (lf 3506487) (lf 6862900449933387776138)) (node (lf 1384489) (lf 120960977551514) (lf 3408249) (lf 1384489))) (node (node (lf 95117487743115) (lf 1396146674501828646) (lf 7315742797) (lf 123155906297886)) (node (lf 87421443301523) (lf 1026937276964864194) (lf 1056893) (lf 15033172035)) (node (lf 10551960966121102983190) (lf 133605361361107) (lf 3342663) (lf 10551960966121102983190)) (node (lf 32438747488267) (lf 123709890978005) (lf 3473791) (lf 32438747488267)))) (node (node (node (lf 1597575) (lf 26941189365777) (lf 6376087583) (lf 136349106503696)) (node (lf 1187857) (lf 12416622745) (lf 1666395090623021106) (lf 868387)) (node (lf 828746454143238280) (lf 14698520779) (lf 3490067) (lf 15369764960)) (node (lf 319523) (lf 14094483606) (lf 3309923) (lf 319523))) (node (node (lf 10134610055) (lf 63225610002451) (lf 893029) (lf 133051108442136)) (node (lf 3422773267) (lf 1532061) (lf 112434676557187076642734132) (lf 868398)) (node (lf 120407194837147) (lf 14832738445) (lf 3359023) (lf 16643981414)) (node (lf 1876141) (lf 1794139) (lf 3482023) (lf 1876141))) (node (node (lf 5033271307) (lf 3825639475) (lf 8121032777) (lf 10469851164)) (node (lf 86321931657363) (lf 1663171) (lf 136905574121656) (lf 12482797626)) (node (lf 51129237069845) (lf 14027432081) (lf 3440955) (lf 51129237069845)) (node (lf 11879653543) (lf 53332555817037) (lf 3539321) (lf 11879653543))) (node (node (lf 918828892453707914) (lf 101717107957927) (lf 139104127393965) (lf 10604068894)) (node (lf 10671562903) (lf 1630343) (lf 1056865) (lf 1597542)) (node (lf 87421577519247) (lf 133605361344659) (lf 3342667) (lf 87421577519247)) (node (lf 94569476931722) (lf 139103053766869) (lf 85771570872336) (lf 94569476931722)))) (node (node (node (lf 1335443) (lf 3288719377) (lf 12987084341976450695200) (lf 10200834072)) (node (lf 114910844559503) (lf 9150418326558640242840) (lf 134156727763122) (lf 16643981347)) (node (lf 32437673631771) (lf 1679437) (lf 3490073) (lf 136354475212896)) (node (lf 1368227) (lf 1843401) (lf 3424615) (lf 1368227))) (node (node (lf 13356032135) (lf 100617462112403) (lf 1941733) (lf 10469269532)) (node (lf 10403094675) (lf 2072757) (lf 139104664576181) (lf 102266795671606)) (node (lf 120409073885339) (lf 14027382927) (lf 3506479) (lf 16912449642)) (node (lf 30239724216359) (lf 12765570287405265141786) (lf 3391859) (lf 30239724216359))) (node (node (lf 5033517067) (lf 12416622771) (lf 59930565173291) (lf 10603487262)) (node (lf 1237015) (lf 1679555) (lf 1711438235534524524) (lf 12483076154)) (node (lf 14832345243) (lf 123709085556881) (lf 3350935) (lf 14832345243)) (node (lf 11879653513) (lf 68725718605901) (lf 3391869) (lf 11879653513))) (node (node (lf 25840603766799) (lf 101167352135830) (lf 7315726385) (lf 376867)) (node (lf 10671546515) (lf 7047094345) (lf 3227907) (lf 16643981379)) (node (lf 87421510402190) (lf 7852499029) (lf 3490139) (lf 87421510402190)) (node (lf 1450157) (lf 139103053766813) (lf 9664053264) (lf 1450157)))) (node (node (node (lf 2617319431) (lf 97318323159184) (lf 15101296848) (lf 102264782405656)) (node (lf 936845489248256140) (lf 172627285393434) (lf 68727597867123) (lf 12482723886)) (node (lf 32437673615379) (lf 7315628109) (lf 3440927) (lf 1876074)) (node (lf 10773348927599370633250) (lf 1646745) (lf 3391851) (lf 10773348927599370633250))) (node (node (lf 92919001325703) (lf 133603213631667) (lf 1612345848116297798) (lf 102265050841116)) (node (lf 14161207443) (lf 1135009372759752860) (lf 9298262528114529304756) (lf 123157516910646)) (node (lf 120407194820747) (lf 1663119) (lf 3359031) (lf 120407194820747)) (node (lf 56628003266567) (lf 120410684874907) (lf 3539315) (lf 56628003266567))) (node (node (lf 11476787339) (lf 16443187381) (lf 1630362445917274154) (lf 102265185058846)) (node (lf 30238650343447) (lf 1876169) (lf 139104597410012) (lf 133053390143546)) (node (lf 18144022454295) (lf 12470404363979179180050) (lf 3227973) (lf 18144022454295)) (node (lf 1400875) (lf 68725987057741) (lf 3359103) (lf 1400875))) (node (node (lf 87420906365067) (lf 66524279136309) (lf 1657395038865129520) (lf 12482723875)) (node (lf 12282224791) (lf 13490512009) (lf 3416479) (lf 14630559834)) (node (lf 18144022437905) (lf 16443416787) (lf 3375457) (lf 18144022437905)) (node (lf 26941189349415) (lf 123709890863261) (lf 13087408144) (lf 26941189349415))))) (node (node (node (node (lf 1138823) (lf 1360113478899384334) (lf 9298167940976408625308) (lf 9664512016)) (node (lf 10671480971) (lf 12416639129) (lf 1666395641519816786) (lf 15033172003)) (node (lf 10330428900450345598984) (lf 1663051) (lf 3383707) (lf 136354072559706)) (node (lf 53328528777233) (lf 1728711) (lf 3514795) (lf 53328528777233))) (node (node (lf 9597689991) (lf 63225475784723) (lf 125359560868002) (lf 15369175064)) (node (lf 1812127763) (lf 102816283967642) (lf 68727597867093) (lf 827438)) (node (lf 87421711769747) (lf 15906513101) (lf 3227941) (lf 16913309820)) (node (lf 1482921) (lf 15101141145) (lf 3408241) (lf 1482921))) (node (node (lf 900812294652502150) (lf 8929043885775664726162) (lf 8121032807) (lf 10469810204)) (node (lf 46731190542357) (lf 680003) (lf 13872528070710125199416) (lf 133053121708086)) (node (lf 8043492070650799079562) (lf 6510223433) (lf 3522871) (lf 8043492070650799079562)) (node (lf 3825541159) (lf 120410617757850) (lf 3424633) (lf 3825541159))) (node (node (lf 112710479093899) (lf 1396146674501828630) (lf 7315742765) (lf 10604027934)) (node (lf 10268893331) (lf 1630279) (lf 8658067553) (lf 15033983072)) (node (lf 10551960966121102983182) (lf 16309248211) (lf 3162443) (lf 10551960966121102983182)) (node (lf 58827831894059) (lf 123709890977997) (lf 3506559) (lf 58827831894059)))) (node (node (node (lf 1204363) (lf 3288719405) (lf 1843297) (lf 138548129792016)) (node (lf 44532435656719) (lf 12416524441) (lf 134706483585203) (lf 1335402)) (node (lf 1269787) (lf 13758980235) (lf 3178773) (lf 15033221216)) (node (lf 352291) (lf 1843413) (lf 3342691) (lf 352291))) (node (node (lf 11208351879) (lf 63225878437907) (lf 958565) (lf 136349643374616)) (node (lf 5570453523) (lf 2072763) (lf 139104933028083) (lf 16241279022)) (node (lf 120407060603027) (lf 8707854109071898132620) (lf 3408175) (lf 16912449638)) (node (lf 1876149) (lf 51133398278219) (lf 3506545) (lf 1876149))) (node (node (lf 1812062219) (lf 7852171315) (lf 8121032745) (lf 133051376877596)) (node (lf 99516339658901) (lf 1728707) (lf 2072701) (lf 13087752250)) (node (lf 85837127537679366701088780) (lf 15101206729) (lf 3473723) (lf 85837127537679366701088780)) (node (lf 12416524455) (lf 68725987057755) (lf 3187075) (lf 12416524455))) (node (node (lf 1171471) (lf 101717107957911) (lf 130307430383788) (lf 133051511095326)) (node (lf 10268893319) (lf 1646665) (lf 3162371) (lf 1597546)) (node (lf 10671571094) (lf 8929206032956583854226) (lf 3162451) (lf 10671571094)) (node (lf 3288703019) (lf 121510733455517) (lf 86871082516496) (lf 3288703019)))) (node (node (node (lf 1597587) (lf 3288702993) (lf 106390194929471084095471648) (lf 10939990040)) (node (lf 792713258540826760) (lf 1531963) (lf 1099011914909499570) (lf 16644333688)) (node (lf 50029859676187) (lf 6241755211) (lf 3391773) (lf 138553498501216)) (node (lf 1400995) (lf 2040033) (lf 3457383) (lf 1400995))) (node (node (lf 7305658333200028598407) (lf 133602945179827) (lf 2007269) (lf 10940022812)) (node (lf 12013707411) (lf 1417373) (lf 139104933028053) (lf 12214362166)) (node (lf 102815008776339) (lf 1712271) (lf 3522863) (lf 136355683172466)) (node (lf 56628003282983) (lf 121510733439179) (lf 3424627) (lf 56628003282983))) (node (node (lf 9597722763) (lf 1482931) (lf 59930564976683) (lf 10940039198)) (node (lf 17044108140563) (lf 1745091) (lf 1711438235534524508) (lf 15369453626)) (node (lf 10537312397) (lf 123709085524113) (lf 3547567) (lf 10537312397)) (node (lf 15637815465) (lf 68725718605853) (lf 3416479) (lf 15637815465))) (node (node (lf 25840603750411) (lf 101167352037526) (lf 7315529777) (lf 1335342)) (node (lf 12282159251) (lf 5436416009) (lf 3293443) (lf 16644595832)) (node (lf 18144022470681) (lf 6241820693) (lf 3539291) (lf 18144022470681)) (node (lf 11879686285) (lf 139103322218709) (lf 100065222246416) (lf 11879686285)))) (node (node (node (lf 1543626759) (lf 1466419) (lf 1859683) (lf 13087473688)) (node (lf 936845489248256136) (lf 172627285327898) (lf 66528306159701) (lf 548910)) (node (lf 32437673615371) (lf 14027432139) (lf 3473695) (lf 16241279077)) (node (lf 1384611) (lf 2039961) (lf 3441003) (lf 1384611))) (node (node (lf 92919001391241) (lf 133602945163411) (lf 1612345848116297766) (lf 10469531676)) (node (lf 12013756563) (lf 1515697) (lf 9298276040562678857908) (lf 12214640694)) (node (lf 120409073901723) (lf 1630351) (lf 3408183) (lf 120409073901723)) (node (lf 100616656707719) (lf 120960977617098) (lf 3309941) (lf 100616656707719))) (node (node (lf 13624369291) (lf 1482901) (lf 1630361895557480490) (lf 10603749406)) (node (lf 30238247673863) (lf 1745101) (lf 1056863) (lf 136351925076026)) (node (lf 18144022421519) (lf 14698586323) (lf 3293509) (lf 18144022421519)) (node (lf 32438747504683) (lf 53332555702301) (lf 3383707) (lf 32438747504683))) (node (node (lf 9731956875) (lf 66524279136281) (lf 1657395038864932912) (lf 12483584058)) (node (lf 12282159239) (lf 1712329) (lf 3449251) (lf 15369715802)) (node (lf 53328528793625) (lf 1810645) (lf 3408225) (lf 53328528793625)) (node (lf 26941189349391) (lf 8265136760400524181660) (lf 119856431841296) (lf 26941189349391))))) (node (node (node (node (lf 1204359) (lf 1360112928808026126) (lf 6510338139) (lf 9664544784)) (node (lf 10671480967) (lf 16711622839) (lf 1666395641519816754) (lf 15033720928)) (node (lf 10268893333) (lf 58829979607051) (lf 3211535) (lf 138553095848026)) (node (lf 53328528744465) (lf 1728663) (lf 3539297) (lf 53328528744465))) (node (node (lf 10134560903) (lf 32439284424723) (lf 827491) (lf 10201382936)) (node (lf 3422740499) (lf 1532085) (lf 68727597867061) (lf 1876014)) (node (lf 87421711769739) (lf 14027432077) (lf 3309861) (lf 868454)) (node (lf 1876137) (lf 16711753881) (lf 3441009) (lf 1876137))) (node (node (lf 900812294652559497) (lf 8929061900174174208146) (lf 7047274569) (lf 15369207836)) (node (lf 46732801187861) (lf 811075) (lf 1693423836756607032) (lf 136351656640566)) (node (lf 8043618171440365453450) (lf 6510223377) (lf 3359035) (lf 8043618171440365453450)) (node (lf 7046832169) (lf 1810525) (lf 3449251) (lf 7046832169))) (node (node (lf 112711552835723) (lf 1396146674501730326) (lf 8389501005) (lf 15369224222)) (node (lf 87421443301511) (lf 1468213065706651654) (lf 1056889) (lf 1876163)) (node (lf 10551960966121102950414) (lf 14698569875) (lf 3195211) (lf 10551960966121102950414)) (node (lf 58827026554891) (lf 139103322218715) (lf 3539327) (lf 58827026554891)))) (node (node (node (lf 1335435) (lf 26941189333009) (lf 53332555735073) (lf 85772107743256)) (node (lf 82209907429036952849072140) (lf 16711622825) (lf 134156727894226) (lf 16241279011)) (node (lf 17044376608787) (lf 14698504331) (lf 3375385) (lf 15033253984)) (node (lf 417827) (lf 2040021) (lf 3359079) (lf 417827))) (node (node (lf 13355835527) (lf 92487031319405306755432466) (lf 1876195) (lf 138548666662936)) (node (lf 82814444134824463330082835) (lf 16980074653) (lf 136905641320629) (lf 16643981358)) (node (lf 102814874558603) (lf 14027415751) (lf 3440943) (lf 16241279082)) (node (lf 1026919682631073954) (lf 12765570287955625000986) (lf 3539313) (lf 1026919682631073954))) (node (node (lf 2885902347) (lf 7852204085) (lf 136355080077512) (lf 136349911810076)) (node (lf 954862087250813074) (lf 1859779) (lf 68727329366109) (lf 119859250413626)) (node (lf 10537361557) (lf 14027399313) (lf 3506491) (lf 10537361557)) (node (lf 11342766217) (lf 53332555816989) (lf 3219847) (lf 11342766217))) (node (node (lf 25839664226315) (lf 100617327796375) (lf 8657936489) (lf 136350046027806)) (node (lf 12282175639) (lf 5436416071) (lf 3187075) (lf 16241279043)) (node (lf 10671571086) (lf 1744981) (lf 3359067) (lf 10671571086)) (node (lf 7315234859) (lf 139103053766861) (lf 9663963152) (lf 7315234859)))) (node (node (node (lf 873787397950750854) (lf 11879686289) (lf 12987084341976450596896) (lf 10200924184)) (node (lf 936828446616682632) (lf 32439015923739) (lf 133605831098546) (lf 16912769148)) (node (lf 32437539397643) (lf 7315497035) (lf 3359007) (lf 1876070)) (node (lf 1466531) (lf 1843353) (lf 3539303) (lf 1466531))) (node (node (lf 84122371432583) (lf 102816485367955) (lf 57731273482279) (lf 10469359644)) (node (lf 10403111059) (lf 2072749) (lf 139104933028021) (lf 13087719478)) (node (lf 120407194820755) (lf 1663175) (lf 3309875) (lf 138554706460786)) (node (lf 30239724199943) (lf 121510733439131) (lf 3473779) (lf 30239724199943))) (node (node (lf 10403029131) (lf 16443154611) (lf 1630362445917470794) (lf 10603577374)) (node (lf 30238247673875) (lf 1679561) (lf 1711438235534458972) (lf 12483084346)) (node (lf 990878240020267148) (lf 1728595) (lf 3178821) (lf 990878240020267148)) (node (lf 12416524425) (lf 68725987057749) (lf 3441021) (lf 12416524425))) (node (node (lf 25840603750407) (lf 100617260679318) (lf 7047094321) (lf 12214255651)) (node (lf 100615985488007) (lf 7047028745) (lf 3326211) (lf 16913031292)) (node (lf 18144022470673) (lf 1745107) (lf 3244381) (lf 18144022470673)) (node (lf 1417357) (lf 123709890928797) (lf 102264245534736) (lf 1417357)))) (node (node (node (lf 2617368583) (lf 32439284441139) (lf 63229100089443) (lf 119856968712216)) (node (lf 936845489248239752) (lf 1414162721943142426) (lf 66528306159669) (lf 1597486)) (node (lf 50031738740763) (lf 14832738507) (lf 3490079) (lf 16242221170)) (node (lf 1417379) (lf 16711950549) (lf 3457387) (lf 1417379))) (node (node (lf 110512261177481) (lf 133603213598867) (lf 1612345848116068390) (lf 13087506460)) (node (lf 14161240211) (lf 1507504) (lf 2039929) (lf 15369420854)) (node (lf 120409073868947) (lf 114362766901390) (lf 3424567) (lf 120409073868947)) (node (lf 100066833784994) (lf 990912328639266970) (lf 3252619) (lf 100066833784994))) (node (node (lf 13624500363) (lf 2007221) (lf 1941613) (lf 13087522846)) (node (lf 30238650327059) (lf 1876173) (lf 25636634718) (lf 138550948364346)) (node (lf 17044242358287) (lf 16309199059) (lf 3342661) (lf 17044242358287)) (node (lf 58827026571307) (lf 68725987057693) (lf 3408255) (lf 58827026571307))) (node (node (lf 87420906365063) (lf 66524279021593) (lf 1657395038596497456) (lf 1597475)) (node (lf 6715326495144419672198) (lf 14027399305) (lf 3482023) (lf 14630568026)) (node (lf 53328528793617) (lf 2007253) (lf 3440993) (lf 53328528793617)) (node (lf 25841409253391) (lf 9298167940976811344028) (lf 123154966773776) (lf 25841409253391))))) (node (node (node (node (lf 1335431) (lf 1450033) (lf 6510338079) (lf 133050571571216)) (node (lf 711647915559436422) (lf 136901614297257) (lf 1666395641519685682) (lf 1335398)) (node (lf 12416393353) (lf 12175256454401242972170) (lf 3522833) (lf 15033213024)) (node (lf 1335331) (lf 1630359) (lf 3162467) (lf 1335331))) (node (node (lf 13355786375) (lf 63225878470707) (lf 860261) (lf 10201415704)) (node (lf 5570224147) (lf 1532077) (lf 112434676543674628493180980) (lf 835630)) (node (lf 102815008792731) (lf 15906611405) (lf 3326245) (lf 16241279078)) (node (lf 1482925) (lf 1117015867118911640) (lf 3457393) (lf 1482925))) (node (node (lf 1138699) (lf 1482805) (lf 7047274537) (lf 10469818396)) (node (lf 10182981059645553156114) (lf 1630403) (lf 1693423836756508728) (lf 138550679928886)) (node (lf 1286173) (lf 15101206733) (lf 3391803) (lf 1286173)) (node (lf 7046897705) (lf 53332555817045) (lf 3473785) (lf 7046897705))) (node (node (lf 112710479126669) (lf 1396146124410372118) (lf 8389500973) (lf 10604036126)) (node (lf 100615985504407) (lf 1646791) (lf 8658034785) (lf 835651)) (node (lf 10551960965571011592206) (lf 16309182611) (lf 3244363) (lf 10551960965571011592206)) (node (lf 58827831861259) (lf 123709890977949) (lf 83572547584016) (lf 58827831861259)))) (node (node (node (lf 1597579) (lf 3288719401) (lf 12987084341976450695248) (lf 86871619387416)) (node (lf 97316511015049) (lf 16711622809) (lf 134156727894194) (lf 16241680498)) (node (lf 17044376608779) (lf 981896882577490058) (lf 3424537) (lf 133055940280416)) (node (lf 811043) (lf 1745049) (lf 3408231) (lf 811043))) (node (node (lf 11208417415) (lf 102816619602099) (lf 1908965) (lf 86871887822876)) (node (lf 10134659219) (lf 1482909) (lf 139104664576213) (lf 16912449582)) (node (lf 120407060603019) (lf 1712331) (lf 3457327) (lf 16643981418)) (node (lf 1368103) (lf 12765570287955624935450) (lf 3359091) (lf 1368103))) (node (node (lf 5033385995) (lf 11363716797751741530132) (lf 128108407095464) (lf 138548935098396)) (node (lf 954862087519248530) (lf 11953940565911115726914) (lf 14020102025498824900700) (lf 123157785346106)) (node (lf 10537361549) (lf 15101206673) (lf 3522875) (lf 10537361549)) (node (lf 15637749927) (lf 68725718605909) (lf 3375485) (lf 15637749927))) (node (node (lf 25839664226311) (lf 101167352135846) (lf 7315726417) (lf 138549069316126)) (node (lf 100615985488019) (lf 7047028807) (lf 3195139) (lf 16241942642)) (node (lf 10671538318) (lf 6241820755) (lf 3391835) (lf 10671538318)) (node (lf 1417387) (lf 121510733389981) (lf 10939924496) (lf 1417387)))) (node (node (node (lf 1105927) (lf 11879653521) (lf 12987084341976316379168) (lf 100065759117336)) (node (lf 7674638247921714299016) (lf 172627285393450) (lf 2007157) (lf 12214255662)) (node (lf 50031738724379) (lf 6241787981) (lf 3408159) (lf 868453)) (node (lf 1859747) (lf 2040009) (lf 3359083) (lf 1859747))) (node (node (lf 110510650499207) (lf 102816619585683) (lf 57731273252903) (lf 100066027552796)) (node (lf 12013723795) (lf 2072733) (lf 9150688575524852891828) (lf 119858981978166)) (node (lf 102815008776331) (lf 13624729743) (lf 3424565) (lf 138555109113976)) (node (lf 56628540203047) (lf 121510733373595) (lf 3506547) (lf 56628540203047))) (node (node (lf 10403045515) (lf 1515701) (lf 1630362445917470762) (lf 100066161770526)) (node (lf 17044108140551) (lf 1745097) (lf 16980549853) (lf 12483117114)) (node (lf 1302559) (lf 63228026183699) (lf 3195205) (lf 1302559)) (node (lf 8560118009301034123400) (lf 53332555767837) (lf 3539325) (lf 8560118009301034123400))) (node (node (lf 9961376916589078724614) (lf 1515577) (lf 1657395038865129552) (lf 12215148598)) (node (lf 10671546503) (lf 1646791) (lf 3350935) (lf 123159932829786)) (node (lf 53328528793629) (lf 14832804051) (lf 3318163) (lf 53328528793629)) (node (lf 1941677) (lf 139103322218701) (lf 9664225296) (lf 1941677)))) (node (node (node (lf 4764852231) (lf 63225610018867) (lf 106993846205060452603936802) (lf 123155503644696)) (node (lf 1204243) (lf 12550824107) (lf 68727329415253) (lf 14630469678)) (node (lf 50031738707987) (lf 15906480331) (lf 3522847) (lf 16643981413)) (node (lf 1482915) (lf 15101239449) (lf 3539307) (lf 1482915))) (node (node (lf 900803498022609030) (lf 6863008549520194945170) (lf 1612345298024710182) (lf 119857237147676)) (node (lf 14161436819) (lf 581699) (lf 66528306077753) (lf 12214648886)) (node (lf 120409073868939) (lf 1712209) (lf 3473719) (lf 120409073868939)) (node (lf 92370185240710) (lf 120960977617050) (lf 3375481) (lf 92370185240710))) (node (node (lf 1155085) (lf 1499191) (lf 8389501035) (lf 119857371365406)) (node (lf 30238650327047) (lf 1876181) (lf 8658067577) (lf 14631329882)) (node (lf 10551681742394114621454) (lf 14295916691) (lf 3211591) (lf 10551681742394114621454)) (node (lf 58827831877675) (lf 105180088500219139439820828) (lf 3441023) (lf 58827831877675))) (node (node (lf 9731956871) (lf 12416639157) (lf 1990771) (lf 1597603)) (node (lf 1253401) (lf 1908937) (lf 3514795) (lf 14630600794)) (node (lf 18143888220177) (lf 1745045) (lf 3473761) (lf 18143888220177)) (node (lf 1360113478899417126) (lf 9298167940976811278492) (lf 9664503824) (lf 1360113478899417126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce62fe82110d41 0x1cee15f82c50871 0x1cf60c4818f0875 0x80239fc2fb05c1) (w 0x176c2c6474180e2 0x14562ed85148e87 0x16443a2c5c50a59 0x1c2c22187108e8f)) (q (w 0x1d2e2e285c28e93 0x16962e185c50b49 0xb822e1c2fb074d 0x176c294474d8732) (w 0x1d3e28a85be8a53 0x1b523a8c4430981 0x15e23a9c6fd023a 0x176426e47558a2a))) (q (q (w 0x176c2df47578a06 0x1d6e2ed85d88eb3 0x10543aec4dd0af2 0x10e43a185be8ebf) (w 0x15123b0c4430ea2 0xd1430147638bb6 0x1d9e1a285ea8ecb 0x6642ad85770a49)) (q (w 0x13f42c94769859e 0x9c23b6c43f0ed7 0x1d6c2df476f8396 0x14e23b8c4dd0eb7) (w 0x9dc13847598eb2 0x1dd61b183ba8ee7 0x168239fc31b0e7d 0x17662ec87778bb6)))) (q (q (q (w 0x1de61a4834d05c1 0x147a3bdc0bb0929 0x6dc0ff451f8a02 0x14a629485a08efb) (w 0x13fc2f1c5e309b9 0x16a428d477f8a3a 0x344138451b8a5e 0x1e0e08e81628f03)) (q (w 0x1e1620284070cbd 0x1e1437b84090cc1 0x1e1e0f182008f0b 0x523c4c6550cb2) (w 0x12ea11ec195047a 0x1ddc2c6425984b2 0x131c2d284788b1b 0x1e2e22f84430eef))) (q (q (w 0x146c0b1478d89be 0x15d42de85588a37 0x12421efc3df059e 0xa240d645758956) (w 0x17442e9857a8f1f 0x1e46074816a8af7 0x19523c9c0e902dd 0x160c2c047958f22)) (q (w 0x1e6627d853c8f2f 0x15e42b6c5db0ad9 0x1e762e985468f37 0x1a0400a479f8a2e) (w 0x1bd400a46818dbe 0x1b8c00a47a18d2a 0x19ec00a47a38d0a 0x48c092867b8d96))))) (q (q (q (q (w 0x1e9e0f882b88f4b 0x177c26e47a9857a 0x10623d5c4fb0bbf 0xb841fb87ad868e) (w 0xb823d7c3a3073e 0x1e3a3d8c3f707e6 0xc241e0478f8516 0xe3c3a647b387da)) (q (w 0x1ed604186808e9b 0x1e8a3dbc4fd0a5d 0xd1c17047b98106 0x3c00981408f77) (w 0xb2416583ba8f7b 0x1d663ac82648f7f 0x15023e0c21b0531 0x1f0e28e826509fe))) (q (q (w 0x1f16218843309b1 0xf9420c83bb0e7e 0x1f1e3cc85188e7f 0x1f2635a86770029) (w 0x137429785a90bc1 0x14ca3e5c2030a5f 0x1f3610185338a02 0x17423e7c3ed05c1)) (q (w 0x13fc28e47d18ba6 0x1476041816c89ff 0xa9c3c747d3826e 0x1e3e35886bd0cee) (w 0x6b23eac555059d 0x149a34ac7230d2a 0xf0227bc19909ee 0x3840b54527861a)))) (q (q (q (w 0x123a3ecc1330faf 0x9d23edc42d0866 0x1a023eec191032a 0x1f7e09d81370266) (w 0x1f8616382cb0711 0x9c402b80bb0029 0x1f8e07c816f02d6 0x105a3f2c79d0a75)) (q (w 0x12ac247457b8af6 0x1fa609a816a8fcf 0x1c422b7c5d30add 0x14f23f5c4e509d2) (w 0xc7420c47458e8a 0x1fbe0a680ce8fdb 0x1c0a3f8c30d0775 0x10f23f9c66d0812))) (q (q (w 0x163423e47f58886 0x19cc34e80148b1b 0x1f843ee80148fef 0x1c2c20386668ff3) (w 0x1ff620e86688ff7 0x107438647ff8cd6 0x1ffc203870f1003 0x199420387089007)) (q (w 0x1a142038652900b 0x10b4219848c8d0b 0x6fe0c881be900f 0x1b5433381110c8d) (w 0x202e3bf81649013 0x203621784330991 0x1bda2d3c4fd0b4d 0x203e320871307a6)))))) (q (q (q (q (q (w 0x16fc2cbc5db0b2d 0x11dc2d284c69023 0x20560f1829a9027 0x205e0d081a70521) (w 0x16ca40cc52908f1 0x176c2d7481b8b8a 0x176e0e581bc8b5f 0x5240ec2e90065)) (q (w 0x6dc37e481f810a 0x16bc2d048218d6e 0x209612b82b89047 0x209e07b80f10029) (w 0x136c22f84431025 0x20a63e885c09027 0x78c102874504c1 0x172c2754745844e))) (q (q (w 0x66400085211057 0x20be0ee81e5105b 0x20c632c80810be9 0x16c2419c4990cd9) (w 0x16bc2df45b18ba6 0x20de0f18204906b 0x33a41cc08f0211 0xc04020437f86fe)) (q (w 0x20ce419866e9077 0x13ae27684eb0001 0x121a276c7d10b45 0x1f94133483d8932) (w 0x20fe2e9852a8fcb 0x6440de48418a8e 0x207417e8044837b 0x68c15c4843837a)))) (q (q (q (w 0x78c35648458342 0x89c14e48478db6 0x212e0db82049093 0x1312280c5010a9d) (w 0x6dc21f454f84f6 0x1d8e3b185ce909b 0x1b3a427c08502dd 0x3dc3d148518546)) (q (w 0xd14108847c90a7 0x131a42bc4db10ab 0x125c26c48598886 0x183c203861e90b7) (w 0x1ae4203865690bb 0x1f3e1f487ce90bf 0x206410048618776 0x206626d86a10e72))) (q (q (w 0x543d184070cb9 0xdf425b46858d0a 0x120c22e885a90c7 0x1a84203865490cb) (w 0x21a609e83be90cf 0x21ae38684070cd1 0x152c2d4c5a90b39 0x136412e84b690db)) (q (w 0x21c6113829890df 0x115a439c5d30b31 0xa6a436c29b10da 0x166a43ac4f90a8e) (w 0x120c22d85b30b8a 0x21de28082968b67 0x80243cc5a710ad 0x20fc2cc45298a52))))) (q (q (q (q (w 0x20fe22d82010b33 0x1ad433b8083103d 0x1ee420287b48cef 0x101436747b5810a) (w 0x207e09a81330d9a 0x21ee38584050df9 0x21f616482cb0785 0x158a2b5c5cb0ad5)) (q (w 0xb3c18385550b96 0x21fe04287f68ac7 0x1352440c4db10b1 0x86c138488388be) (w 0x221e1c582e0910b 0xf0a444c38905ce 0x117c23d488b86c6 0x16462e28590911b))) (q (q (w 0xb823b7c76f037d 0xdec170488f87c6 0x224e19082fb1123 0xc601580310679) (w 0x5c244ac30905c1 0x114423c4897826a 0xb8244cc1ff0876 0xe2244dc38b0722)) (q (w 0xe84170489d85d2 0x228610d8274913f 0x12642628835090d 0x22961a3889a9147) (w 0x10d422b48a7867a 0x14ac2ce847903fe 0x140c27c84fd0b42 0xa6c2a285470a96)))) (q (q (q (w 0x13e60f184db08be 0x17222a2c3e1111d 0x86c15145478f9a 0x1f3643284548b3b) (w 0x168429685931131 0x14fc28184fb09fa 0x110c13285390a7a 0x13ee0db84db04f6)) (q (w 0xd2c3dd44fd8422 0xd3c040833c8697 0x14e60db86e88a07 0x1ad430d84fd0de5) (w 0x34407c80e90726 0x164e3f086e90dd6 0x151e0db85471101 0x140c2fc85930fed))) (q (q (w 0x240078013058e 0x1eee0e581be8b27 0x52432c76f04e9 0xaf2309c61b0c26) (w 0xa4427d888f840e 0x66c0cf86870d16 0xb242c944fb897a 0x13ec1c986928b27)) (q (w 0x184c3e48593002a 0x3a407c80d10fee 0x13f439044fb81e2 0x1c6435286bd0e2a) (w 0xcf41a586010c46 0xe4c1c3838b0a06 0x344041816d00b6 0x13f600780e901f2))))))) (q (q (q (q (q (q (w 0x804281c8750a55 0xaf244cc1e30b27 0x10c04a48a984ae 0x22ae03c8099042e) (w 0xb3c000882b0aa9 0x13ee27e84fa8aab 0x20b227ec253047d 0x10ea415c21d044a)) (q (w 0x163622181b70b1a 0x22b626b825d0975 0x522c6c4db0b19 0x8442a3419b8336) (w 0x1a4c2f7868704f6 0x5430987c90fee 0x20419d8389017a 0x15c03587e1072a))) (q (q (w 0x151e27d816f02d6 0x2ec14081bf04e9 0x1f843fc87dd0fc6 0x1f760b7816b00ae) (w 0x13ec3ee83930a8d 0x151e0f882bc89f7 0x21b23eec07902d9 0x8e413a47e383c6)) (q (w 0x22be07b884e90db 0x11ac26c44fb89f6 0x1fb2458c2e106fa 0x2122197c30f065e) (w 0x2d40b747ed9082 0xbec20c484182da 0x22d61be84d89167 0xb82211c42d0845)))) (q (q (q (w 0xffa01ec1a5007a 0x10521fec3fd05b6 0x20c0b743ff868a 0x16ae2c185aa916f) (w 0xd841df83810919 0x22e617b838886c3 0x5843aac7550821 0xeec08583c51177)) (q (w 0xefa45ec3631116 0x125245fc3c3063a 0xd4420c48c18472 0x13743ad84c49187) (w 0x1042462c4990eb7 0x15bc2ee48c78eba 0x98c3e381649193 0x116c14a84889197))) (q (q (w 0x233622f8454852b 0x9e01382f90085 0xb82467c11d02c1 0x227a468c3a3073e) (w 0x4440b0489f873a 0x179c0ba860c91a7 0xeb43cd841091ab 0x16062d585808f37)) (q (w 0x16ae222834308ed 0x14f246bc12902d9 0x58229ec2630f56 0x49431a47ab8efe) (w 0x23660bd81810caa 0x185246dc2170579 0x177426e48dd82f6 0x23861ee88c691bf))))) (q (q (q (q (w 0xf3435782ad0c69 0xf2c46348e38796 0x17442e985dc91cb 0x177626784dd0ba3) (w 0xaf22aec55d059d 0x173c26848e783aa 0x5c6041817091d3 0x23ae26e85d109a9)) (q (w 0xa74476c5010bc9 0x169423b48ef89ba 0x154c2a148f18ea2 0x13742e884d08a87) (w 0x23ce13b82bc8ba3 0x1d4247ac54304cd 0xbc0df48f78ee2 0x137247cc26f04e2))) (q (q (w 0x110c21c45d98bb2 0x15662ac82ce91f7 0xaf247ec28504e5 0x12ac26c48ff83a6) (w 0x237646e86549203 0x19cc00a882701c6 0x47414e46738d3a 0x73e0e7844e904f)) (q (w 0x9ca481c33f0831 0x156c1674905839e 0x125412a84ba8ab7 0x1dc42634907891a) (w 0x3b414182708ee3 0x160c2b849098472 0x242e1bd83ba8ae3 0x1a9a476c8ed09b9)))) (q (q (q (w 0x23b414c490d91ee 0xfce1f984d891db 0xeb2487c75d0825 0x1062464c4dd1192) (w 0x1ec426c491186f6 0x24561c986ac9227 0x108a48bc4e50d59 0x6541224423832e)) (q (w 0x12de21984b6848b 0x90a25cc4330971 0xb2c1b54243832a 0x7a60c981e886d7) (w 0x8fa120c1950481 0x10cc12c423f832a 0x12ee21984ba84b3 0x11aa187c2c9061d))) (q (q (w 0x10bc22644318862 0x10be217844e889b 0x21fa227c7b50f09 0x6442ed446b8106) (w 0x1ed621988628bb7 0x1d42431c3811159 0x10ac253475189ca 0xb061608306894f)) (q (w 0x8b2183c42b0951 0xb0c1ac422d831a 0xb9615f82e48587 0x107a1acc18f0841) (w 0xa0c3c7441f831e 0x12a6273854e8843 0x233a2a7c67710bd 0x13943b046778812)))))) (q (q (q (q (q (w 0x13f60ca84fc8ec3 0x224a1ffc4e907fd 0x1f84444478f8fc2 0x62e0c5882e90ff) (w 0x1e6a417c40511c9 0x13cc000479b880a 0x13d627a800089e7 0x2277c4ef0001)) (q (w 0x1424056400189e2 0x13c62908198815b 0x662284c5230331 0x14dc12741998a4a) (w 0xb3e2ab82ce849f 0x1372290c5e509b9 0x174c28944dd8bc2 0x143e2e2850e8a27))) (q (q (w 0x1442127c5c5049d 0x160c05645118b06 0x141e2a98506815b 0x1592291c5cb0b0d) (w 0x173427745258b9a 0xb3e2e682ce89df 0x1422000c5bd0001 0x16f42ac45098b7a)) (q (w 0x13ce2bb84f28a6f 0x13d22a9c5770ab5 0x64400a44f58aa2 0x67e0cf80148323) (w 0x520cbc1970029 0x64c00a4187830e 0x6560ca80148327 0x520cec19d0029)))) (q (q (q (w 0x1a1c00a45518ca6 0x156634780148aaf 0x522adc6330029 0x1a2c00a45658d26) (w 0x562f780148aef 0x6b2003c0070359 0x440d6400d801a 0x6b633f81ac8023)) (q (w 0x107a1acc2c506b1 0x10941ac441f858a 0x107e212841e86b3 0x218a2c1c2cd0845) (w 0xb340cb45878866 0x61e33e8186832f 0x15420d6c6e50359 0x1ba42ab45518cba))) (q (q (w 0x156637785588aaf 0x15922adc63d0ab5 0x1bac2bb45658de6 0x562fc80148aef) (w 0x20ba197c2c9065d 0x244c35745bd89c6 0x110c23b845d08be 0x171635486a50d3a)) (q (w 0x12322e5c1170531 0xdf42e6c69d0846 0xd7434e86a505c2 0x174e34e86a505c2) (w 0x6522f0c76309a1 0x17122f2c00d000e 0x18d41fc8419067e 0x237c2d3879d0b96))))) (q (q (q (q (w 0x16fc42c45c589ba 0x18ce13d85ef8eae 0x22dc235832f114d 0x1a9434e84090caa) (w 0x18cc34b46538d3e 0xc8c20c46338472 0x18cc2e286988cfb 0xe541c286150ca6)) (q (w 0x2fc10d869f0706 0x174c34e8423091e 0xe4c35685cd0d4e 0x171427289148b8b) (w 0x1405c88648b8b 0x18ce2c384188b9b 0x7be15181ef03d1 0x18ca329c00b017a))) (q (q (w 0x17142e983470726 0x18ce171833c8b8b 0x14d233fc5d908f5 0xc6c20c453589e6) (w 0x17141b183e30776 0x150c131431b8ba6 0x123c1bc84948b8b 0x1a74352888686f3)) (q (w 0x23342d484dc8ba7 0x7dc21846878d52 0x5521f9c3f30d17 0x1a3e092816d00a6) (w 0x554057825b0199 0xfe446140af82d6 0xa9c02c81e8819b 0x1342349c16d0546)))) (q (q (q (w 0x1c3fb44ed89da 0x1242372c00d0022 0x117c475482f86aa 0x19fa431c6a910b3) (w 0x15c043467f88be 0x3cc07d87f6810f 0x22260e4826e910f 0x23ca453c7d109a5)) (q (w 0x229c46f48ad840e 0x172c24083ac914f 0x3443d5448189a6 0x1e0610d87808b97) (w 0x2332467c07d02dd 0x126420e87511022 0x119c23287689023 0xaf40f8821888cb))) (q (q (w 0x23962ec84768ed3 0x12ce259868b09b1 0x12061e981170901 0x1a2e08983d30759) (w 0x12da2e6c0bf0b99 0xa9412144b784ba 0x244e171838891d7 0x229a016c02d0711)) (q (w 0x12dc26c49158932 0x246615b8634896f 0x22d2372c6a50dc9 0xec245ac4b706f6) (w 0x117c2674295852a 0x133e24c84d28763 0x246e14582890dc9 0x2476263824d094d)))))))) (q (q (q (q (q (q (q (w 0xdf448fc35d0919 0x247a491c2e11243 0x2474260491f895e 0x12c6258848e923b) (w 0x1b92492c49909a1 0xad415e82b1042e 0x249e0c186e58be2 0x121424180ab0585)) (q (w 0xb0e157800c8157 0x1852492c45f1249 0x24640c089271236 0x3dc07588dc9233) (w 0xc4c22a46738ce6 0x4bc20148dd8632 0x246e24c83b08807 0xe22493c25d0975))) (q (q (w 0x94c121492981a2 0x23ae47582a29257 0x1f02496c0bb04e1 0x24be1df84910216) (w 0xc6a329c0bf0ca5 0xb6c25b49318722 0xe443d849338646 0x24de11c826e926b)) (q (w 0xfae1f783eb05c1 0x185403c81850be1 0x5ac3ca816d0ce6 0xad448c47958caa) (w 0x24e6094816a9233 0xf041aa83030f99 0x94412247cd877e 0x231a128c27504e6)))) (q (q (q (w 0xe6c30a493b878a 0xe5c1c682e0927b 0x250614782bc927f 0x120a2b4c4f50ad1) (w 0x9d24a1c5df1036 0x97425c4945846e 0xb5c16d85d2928f 0x79c1ab84f49293)) (q (w 0x238c2ae8699052a 0x1a6c35183c9078e 0x12520f3c45b0ce2 0x3640b0429586d2) (w 0xc9c18f83ba86af 0xc9e1f68900863f 0xc7e1b1831f127d 0xc9a1b4c32105c1))) (q (q (w 0x11f218fc93f063e 0x2040b643278bb2 0x204339816e8bb3 0x19543ca85f111b2) (w 0x1762339c17b030a 0x195431a85f10252 0x17c60bd8181030a 0x5aa028c0510ac5)) (q (w 0xc1a2b1c0f10246 0xc1e24184890496 0x11ea259c4b305c1 0x87c24245818b02) (w 0xcb41dd44a18942 0x11e40f58456865b 0x154c0e1819908c6 0x126c24e84c70876))))) (q (q (q (q (w 0x243422183430682 0x1074338869b0d46 0x16443ab85bf0b42 0x1a9c46f88730bbe) (w 0x19c6167855e83d7 0x131c1a282770dc9 0x19cc49e440f881e 0x1a843ae84110d5a)) (q (w 0xc7618e88908d33 0xc3432a86731179 0x3b444380f90c2a 0x218c357467381a2) (w 0x1e5605d83be8dcb 0x1d5c2bc85bf081d 0x1a6437286a70886 0x1dbc436440f8d42))) (q (q (w 0x154c2dd46998472 0x115c2d580508dcb 0x137434388730b4e 0x1a6c351841d11be) (w 0x102028c6a908be 0x1443534041811e 0x103c1e583d907aa 0x14635786ab0d42)) (q (w 0x19543fb85cb1139 0xefc08581290256 0x18d41e283630fe2 0xf2c34f805107ba) (w 0x146350840f0d5e 0x10e2047c37506d5 0x79c237843b0042 0x7ac18383ab08aa)))) (q (q (q (w 0x15c435384cb083a 0x237c2d888730bc6 0x154c2dd85df0b22 0xf1c34d86a30686) (w 0x1aa420786a10792 0x1443ab8579082a 0x4ae34f86ab0d42 0x117426c84970155)) (q (w 0x1f54181856b08aa 0x1a8c1aa836f0776 0x23741d483c50d36 0x1b9418340ab883a) (w 0xd0c055848306e2 0x16c420a88dd03d6 0x1d5c46f857910e6 0x1a6c35186a9083a))) (q (q (w 0x144265840f0d42 0x2ae35586a70256 0xf3431a82b700a1 0x1322095c40f0d42) (w 0x79e1438385120a 0x12a2095c12b0d3d 0x195434b81610e9e 0xe2407b80d10ce6)) (q (w 0x125c05d82e70fee 0x247c2468495074e 0x42c3a686150846 0x1fc41df86ad0612) (w 0x1a741b1831f0776 0x103c1e286a10d4a 0x14609580510156 0x110c10389410d59)))))) (q (q (q (q (q (w 0x1d5c2d0847708f6 0x185435486a708be 0x1abc1e5869f0be2 0x1a842078051081a) (w 0x14635080511232 0x5aa055c4991219 0x2ac356412b81de 0x1abc35580510726)) (q (w 0x1062055c0511262 0xd2c05581eb8f62 0x14434e86a51292 0xa1e035833c8157) (w 0x2aa183c21b04dd 0x1062028c0510722 0x13a435040ab87ca 0x10641d087b0863f))) (q (q (w 0xeae06c88ca8743 0xc7c1c9891700a1 0x140414d405180a2 0xf261a3889e863f) (w 0x1324206c37d0971 0xd142c083fe881f 0x15ae040816e88df 0x160625284a308c9)) (q (w 0xf0a2d5c1230f91 0x172e1b28389066e 0x1196224844b08c9 0x16aa2f8c0f702dd) (w 0x46c27a45ab824a 0xfd417046358232 0x4ec1e143f587f2 0x4400687c88ce7)))) (q (q (q (w 0xeea343c0070d7a 0x247234ec3c1017a 0x1af434346a38dca 0x1a961a784188d0f) (w 0x85c372c28b0579 0x2640e880268e9f 0xabc34347d5812a 0xa9434348638566)) (q (w 0xa2c343486d854e 0x10240b148878512 0x204433748bd8226 0x1d2c44048cb8cda) (w 0x22d422e84550b36 0xc0c23f841d1196 0x19b413d886b076e 0xc243a6885d127e))) (q (q (w 0x101c32e88050f0a 0x172406885c49197 0x125c34284a9113a 0x1254246821b0176) (w 0xc3421188cb0cd6 0x24fc336827b0772 0x1e14184874d10ba 0x199c203865d100a)) (q (w 0x228442f45c5880e 0x41c0ea80449143 0x232e0e882bc808b 0x1634336839b1086) (w 0x2074022827310be 0x1e1444e83631006 0x844199833f0ff6 0x12e2022c8670bd6))))) (q (q (q (q (w 0x68c33684c90556 0x217c2ed81bd0b1a 0xcce3fd880310ce 0x9c412b82a7000d) (w 0x196419981bb0542 0x6bc0e781ff03c6 0x21ac1ad8533008a 0xcfc3c2889d06c6)) (q (w 0x219c2f58211100a 0x120c42d866e808b 0xcce2d685b9111a 0xf042f58211008a) (w 0xcfc44983490646 0xd5432e880509b6 0x200c43588670cd6 0x1fec3c2889d06c6))) (q (q (w 0x136c199404585aa 0x16360c1862e8667 0x141c3c4808d0262 0xcac02f83330a66) (w 0x9d442f405f868a 0x12240db88a0811b 0x168429985af0406 0x17c3d945078b5a)) (q (w 0x11ec337845d0f9e 0xd141088507111a 0xc4035807f0bd6 0x136c16a8045067a) (w 0xba4330865d100a 0x21ac433866b06aa 0x1e1444e83631006 0x141c42b40458ff6)))) (q (q (q (w 0x1ac03f85eb0422 0x170c221833d0062 0x11449f874d0cda 0x20143fd88671006) (w 0xd5417486610cba 0x22741b1866b06b6 0xc7c19940458f0a 0xe243c7832c80bf)) (q (w 0xb841ad890a865b 0xcce40287850cba 0x171434280fb10bd 0x224c1df85db816a) (w 0x19841968333061a 0x197440282e106b6 0xcb61a4834d0f0a 0x1e12199c0b50d09))) (q (q (w 0xa419e478f8776 0x1f8a421c2e9113a 0x2ec32c84951006 0x216e0858785027a) (w 0x228640a87631105 0x216c342813f0cb2 0x1e1426d845f0846 0x216e08587fb0cba)) (q (w 0x1e3c1e283c310d6 0x2014430866f10ce 0xcb4421865d0f0a 0x1ec19983c28f1f) (w 0x1e3c1738389067a 0xcce19687851086 0xcac32c845d0fc5 0x1e3e08583b5027e))))))) (q (q (q (q (q (q (w 0x1ec3f1c3830679 0xcf246cc333065a 0xcca471c2e900fe 0x1a12199c78506ca) (w 0xcb4471833311b2 0xcce0d78202865b 0x219c0db87591101 0x3443acc27b0ff6)) (q (w 0xc2449f866d0712 0x19744028785065a 0x3cc07d868491b3 0x240446c885e9203) (w 0xc341c4839910ba 0x23661738785065a 0x1f3643985b10f99 0x1974221893f0cd9))) (q (q (w 0x2074480885e920b 0x241421d81af036e 0x219c40187cd0b1e 0x19ac03f80370ff6) (w 0xee41b183b30d0a 0xc2440288d906ca 0xcb44358785061a 0xc342ed8388806f)) (q (w 0x1dcc44045db8f0a 0x110c21c87430b7e 0x1dce211891f1006 0x1714336885f0cce) (w 0x1a1405a80bb071a 0xefc2ed82e305d2 0xdc17087cf06b6 0xc24330865d100a)))) (q (q (q (w 0xde3c2832d061a 0x241a1c6c3350659 0x2044335836306c2 0x10ea1b0c66f0cda) (w 0xd8246cc59b0b22 0x19744028423127e 0x21ac3c283090606 0x176a01bc037065a)) (q (w 0xe343fd80370772 0xde3308785065a 0x217c13d83451025 0xdc2f586611202) (w 0x19b41c4886b0cde 0x20143a6885d127e 0xdec201432d8cba 0xcb418683bb0786))) (q (q (w 0x210c043432d8f0a 0xeec1e18893067a 0x20141968309010f 0xcb601b865d0f0a) (w 0xd861a2857b1105 0xf0c43383c510b5 0x21ac33787850776 0xcb419a832d05d2)) (q (w 0xdee1138484865b 0x110c241882308ed 0xe3626d866d1066 0x4bc31783dd06c1) (w 0x11442e8685030a 0xc841e083850736 0x201426d893f0612 0xdc2f586610cba))))) (q (q (q (q (w 0xc863c283650cde 0x141c199c5330665 0xe14108888d0b5a 0xc2419e806b10ce) (w 0x24fc3c2835509b6 0xe3432e88050642 0x198401b85eb068a 0x200c435866f08be)) (q (w 0xd543c283630cd6 0xc861968383065a 0x1e242988797082d 0xcb6108834509b6) (w 0xb0412585090acd 0x12240d9846108c6 0x7fc22b845b0906 0x168429985970b5e))) (q (q (w 0xbec19e43618b5a 0xcb60c1832d00d6 0x7641c6c59d0911 0x215c2d083610b5e) (w 0x19ac3318651120a 0xd8423d44038422 0x100c196436188ba 0x1f3c1f683f10c5e)) (q (w 0x19741d483c5076a 0x17a196c36306aa 0x4fc32c81e306c2 0x11c19683c10216) (w 0x198c32883a909b6 0xd141b1866b06aa 0xe14022432d8422 0x2014433832d0d0a)))) (q (q (q (w 0x21ac01b85eb0cc2 0x1e141b1880306ca 0x84402f40458642 0xd543c7833f0646) (w 0x19640f180550216 0xdc2f583c1027e 0xd8c401866b10d6 0x1f3c1b282e90d0a)) (q (w 0x11417382e10642 0x1974402878506b6 0xaac32c404590ce 0x136424b85b303c6) (w 0xd14108847b08ba 0x219c3e685a309b6 0x11418183b90766 0xd541b1866b1006))) (q (q (w 0x1e1401b85eb0cc2 0xefa022c32110d6 0x17e3c283bb0b8a 0xb8405d87730cd9) (w 0xb9c48086850966 0x176c42f82e305d2 0xeec1df805f0612 0x1e1433088050fe2)) (q (w 0x116022865d0642 0x105c48288790afd 0xfb41f8862f0306 0x136c1a28045078a) (w 0x17ac3308785100a 0x199c4338321006e 0x4fc09e8684806f 0x42c1e288a10d9e)))))) (q (q (q (q (q (w 0x21841e183bb0e26 0xe2444e82e7066a 0x1b8c3c2880509b6 0x21ac4338037080e) (w 0x1c443ac885c808b 0x217c49f874d00bf 0x22fc1e1830d1202 0x101c3718785100a)) (q (w 0xc8602280d1006e 0x210c196c07b0d09 0xe1c4498087067a 0xdc20386e3100a) (w 0x1e141db8045016a 0x24fc02f40878642 0x1a14184885f01d6 0x21c3f883bb1202))) (q (q (w 0x1140688321016a 0x101c3718785100a 0x22d43894045806e 0x120a02fc45d08be) (w 0x11e2043c751106a 0x238c03587390a0e 0x10c4191833d0062 0x126438984b703ee)) (q (w 0x1c443a4805f010e 0x1c3c1ad835509b6 0xe141c18037080e 0x200c43588670772) (w 0x1fec3c2804506c6 0x95c1468006810f 0x141c23c84410992 0xc4471806b0e72)))) (q (q (q (w 0x11741918469067a 0x1c3c1aa84db09b2 0x219c1dc83850706 0x1e1402283631006) (w 0x1b8c402893f0ff6 0xc860438037080e 0x30c06982230159 0x190429b85090002)) (q (w 0x1b3c16081310ace 0x115c0f181e503ba 0x1c1c37083a908aa 0x101c38783550d06) (w 0x21ac433810b006e 0x1e1402283631006 0x16d42d485b70ff6 0xaac40a86ce8003))) (q (q (w 0x219c0858037080e 0x120c2dc850110d6 0x1c3c1aa8321092e 0x1e1402283631006) (w 0x2b601b84070ff6 0x11e421d81f908ad 0x136c2d3876b0b52 0x6bc0db808c8187)) (q (w 0x238a046c8670ff6 0x11e423b8739067e 0x23421d87430b42 0x30c2da84890436) (w 0x101c387835509b6 0x200c4358867006e 0x1fec3c2804506c6 0x115c2cc81fe83f3))))) (q (q (q (q (w 0x157427b820b03ba 0x86c125849f011a 0x111400084890906 0x1c4c22f81f9088e) (w 0xe6c188885d015a 0x201400b8087127e 0x1a0c38386e30dc2 0xdc203870f06aa)) (q (w 0x21ac43383b9070a 0x1e1402283631006 0x1c42c940018ff6 0xb841a485fd0e72) (w 0xcf436782fb03c6 0x43428057027e 0x1b8c402886710d6 0xd6c1b28037080e))) (q (q (w 0x1141dc810b0706 0xce41e040018f0a 0x2362043c0010f0a 0x17c0198455035e) (w 0x24fc34283010e92 0xc0c184830d05c2 0x1fec40180870782 0x1b8c402800110d6)) (q (w 0xd8c1b28037080e 0xe141c1878506b6 0x78c2944001808a 0x23ac3674033911a) (w 0xdc203886703c6 0x41da836306ca 0x17e0ec8785008a 0x10ec043c93f0e91)))) (q (q (q (w 0x1ac425852d0b22 0x1ecc3e782e7067a 0x101c1da86e3100a 0x1fec43381b7006e) (w 0x1e1402280010766 0x10fc0358632815b 0x166c2998591040a 0x1c4c22f84570b3e)) (q (w 0x101c12f805f015a 0x1fec43381b7006e 0x1e1402280010766 0x17e01b84070e1a) (w 0x1141da87b3010d 0x437188050f0a 0x2142043c037080e 0x12240ec81e30436))) (q (q (w 0x163c29985b1040a 0x1c3c1aa843b0b2a 0x200c4358001076a 0x1141b18037080e) (w 0x1b3a056c7fb0f0a 0x1ec15187390f0e 0x86c046890100b2 0x163c29985b10912)) (q (w 0xed438783550b2a 0xd8c401886b0002 0x1ac3fd8785008a 0x2364338037080e) (w 0x21ac0f182ab0d9d 0xcb20fcc037080e 0x1e14022836500fe 0x124062814a8447))))))))) (q (q (q (q (q (q (q (q (w 0xb3c27b8513009e 0xc54231852b0582 0x20640ba8201107e 0x7e411185fd0e72) (w 0xb942af85610a4a 0x6cc0dc808d0872 0x1ac4338087015a 0xbac1738641067a)) (q (w 0xea440287cf07e2 0xf1434187070dc2 0x200c02f885f10d6 0xd8c01b84070dc6) (w 0x11400083b30ff6 0xe3436740498f0a 0x30c0ec81e30b6a 0xed438783551032))) (q (q (w 0x101c401886b0002 0x1e140228363006e 0x88c03588670ff6 0x68c25c81e6809f) (w 0xe5c47e8031037e 0x20140278749070a 0x200c02f885f06b6 0x1c4c22f87fb06c6)) (q (w 0x41d9886b0092 0xdc20380450f0a 0x11400083b30fc6 0x201400088930f0a) (w 0x601b84070dc6 0x225a01bc0f10fd1 0x4dc429404581e2 0x40b7816d103e)))) (q (q (q (w 0x2dc0ca40498d9e 0xf041bb8368809f 0x4e40b6405f8786 0x123412a823e810f) (w 0xd9c3bd408d892a 0x316092816c815b 0x12520a5c3630929 0x79e1b1848d04aa)) (q (w 0xd8c0f3823f0929 0x84e109819883f3 0x88e07b80f10d01 0x113c04280bb10c9) (w 0x407c816f02d6 0x2f419d838884bf 0x113c111816b059f 0x1bfa175c0010106))) (q (q (w 0x1edc366884b03c6 0x34413b82650a7e 0xa6a17dc1b702de 0x78c0ff431583f6) (w 0x1e7417d83150dfe 0x99429f853b0f6e 0x34434f81b704ee 0x1b340b6810b02de)) (q (w 0x78c28181fe85f7 0xaf410386ff0643 0x42c3ef86cd05f6 0xbac0b7816d01ee) (w 0x21ec12f86b7036e 0x1c32175c0010d3e 0x1a8415e82070642 0x42c17584050092))))) (q (q (q (q (w 0x212a17dc00102da 0x1c340f181ff062a 0x14fc29d87b70f3a 0x42c17d827704ca) (w 0x3c43dc816d0092 0x1a840db800101ee 0x1c32024c2eb080a 0xb3c22742fb83c6)) (q (w 0x124167c16f02d6 0x34416740498002 0x97c35c80010092 0x126175840510f6) (w 0x1b3a12fc3751139 0x1fb410042cf85f6 0x89c3f2884885d7 0xc56078816a85f7))) (q (q (w 0x6dc13b87450cf5 0x15dc2ab87690d26 0x2040cd81950ab2 0xa4035808308d6) (w 0x222c07c854f02d6 0x12443e83c30172 0x2e619c800102d6 0x78c10882eb0ab1)) (q (w 0x1fe42bb81f90a9e 0x21400a867b032e 0x4d40b4846b0102 0x2e4085813b0272) (w 0x2e603580490002 0x5ba175c0f10c25 0x1562190c0010172 0x19ec0fc81e305f6)))) (q (q (q (w 0x155c085813b036e 0x1f240cb816d0aee 0x3e406880870fee 0x124000832101ee) (w 0x405c80450172 0x91413840018092 0x9440df81a30396 0x6e40d9882c8093)) (q (w 0x72e10885f48173 0x1c8217dc4ed08f1 0x19c41724321901a 0x14cc0ff4323857e) (w 0xce61138260865b 0x251a160c5690581 0xac128436189ae 0xf141e042518092))) (q (q (w 0xa5c0d7830686d3 0xc1e299850103fe 0xa5a1bac1b70e15 0x117c2684377843a) (w 0xece20e8484871b 0x8121dac3930001 0x6dc3e543b78a5e 0xdd61ba86b88773)) (q (w 0x1482201c3630919 0x1c2ac441790ee 0x19ea211c71d001a 0x1106369800d000e) (w 0x1f5a227c13b0545 0x442204455826a 0x1c00685508883 0x118633280110cca)))))) (q (q (q (q (q (w 0x11ae247837904b1 0x120e13a80bb0255 0x127e1e583cd0c9d 0x1b3c09b81330f45) (w 0x12e607c816e8967 0xe9c16c82b3000d 0x1b3c1e6863889af 0x84e2a9821289db)) (q (w 0x13de27b858b06b1 0x1fe218ac1330629 0xd7c170450381f2 0x1e403e87f886bf) (w 0x2143fc450781f2 0xf743824509826e 0x1cb224fc49f0c7e 0x126430345138932))) (q (q (w 0x90c15145258c16 0x14b620e86be8a53 0x24c04d832500d1 0x14de02c88ea8a63) (w 0x39401c837f0211 0x14fe0e8810886ff 0x10022a7c497105d 0x203a2b3c2d505ae)) (q (w 0x159c459449f893e 0x15a614682bc8acf 0xb822bdc45f0cd1 0x73a2bfc35106a6) (w 0x10340e7c4c905fe 0x162e27084d0881b 0x5022c7c44308f1 0x4c41df459380b6)))) (q (q (q (w 0x138422f88e48b33 0x16760f184568b37 0x9c22cfc3cb0cbd 0xa1413745a388d6) (w 0x10743b684dc8b5b 0x16de14082bc8b67 0x120a2e2c0f904e5 0x2fc122448381de)) (q (w 0x9122edc2550916 0x19c6139826f016e 0x724342c0ed04e5 0xacc15784608d27) (w 0xd5e0b983568d43 0x1a1e10a82170d0d 0x226a370c8a50831 0xe5430b474587c6))) (q (q (w 0x38407287c88eb3 0x13ee27d80008edb 0x221a1b0c38106c1 0xb2418e43818506) (w 0x39e073876c863b 0x17923b6c4e11119 0x137c26745e58022 0x1dce2708882899f)) (q (w 0x1a2a3bdc0e5119d 0x10243c1468b8812 0x1e1640389068f07 0x17a3c4c4e11141) (w 0x20340e7405f90fa 0xdfe0d1837e839f 0x22aa3c7c4e511ed 0x137c46247b98006))))) (q (q (q (q (w 0x11be274846e8f97 0x1602232c42708c9 0x62405c44298852 0x16060d685e48173) (w 0xdfa2f2c4e51235 0x1384019437f800a 0x1c4c0bb864e8067 0x110636984408f9b)) (q (w 0xde61bc84bb091d 0xefa016c0290059 0x107421d47e5878a 0x1fb63cb84108fd3) (w 0x1fde1228005037d 0x4aa3fdc02904e5 0xe1424648038246 0x203e1e28902900b))) (q (q (w 0x1cda18ec31d0831 0x4aa409c72b0886 0x1cca077c0ef125a 0x1592095c7270886) (w 0x1c84003800d0022 0x10a621484d49033 0x9c240fc3851181 0x8e4235482381da)) (q (w 0x20be1fc889a905b 0x1c8438e84990e45 0x1e8424c8422906b 0x1c00680110aca) (w 0x440cb483f906a 0x10b62168007001a 0x1c0a421c22f0b01 0x226a424c64d07a6)))) (q (q (q (w 0x43427a484b8612 0x85c230410d821e 0xaf415382a5021f 0x9c2428c1830bd6) (w 0x215e11c8937005e 0xe243f082f71121 0xae01587fa90b7 0x13023fdc1c90579)) (q (w 0x17aa2eac5d50e96 0xd543f2485d8422 0x217e26f89148fcb 0x153e1d6854f09a5) (w 0x178c3ab85710b9e 0x2144145860e90c3 0x1184154862f0302 0x446382a7054a))) (q (q (w 0x19bc33083dd09c6 0x2146154862f0556 0x183a433c22704c5 0x21ae30e840909f6) (w 0x186c31187450001 0x3dc175486b90d6 0x34008861285d7 0x21e631180070c46)) (q (w 0x4400680070aed 0x1c0c9487b8e32 0x44431f48838022 0x1e0e0b18783110f) (w 0x221a446c4ab0991 0x78c3604887823a 0xf3434048918d62 0x1c44bc55b0f46))))))) (q (q (q (q (q (q (w 0x1e8a450c00d0022 0x22ae0068011000e 0x22d60c181810bcd 0x18ba462c4e70ebd) (w 0x189246cc117023a 0x17f2472c1b701b2 0x5247bc17902f6 0x1c2445548fd801a)) (q (w 0x4400385569157 0x240e38a8901801a 0x1482211c0110845 0x216c1df4905865a) (w 0x1372483c363117e 0xa40b5490b89c2 0x66248ac16d121b 0x70e21581c3049a))) (q (q (w 0x1b04126c1b70e49 0x167248bc2030f0e 0xb4c3c2491988be 0x15f248dc2cd0596) (w 0xf542a9457d8a1e 0x16241ac43d987b2 0x126425284f6923b 0x24b609385d889ef)) (q (w 0x12fe23c84bf09a1 0x10ea3ebc1230fad 0x115a498c443036e 0xf2c209493d8b52) (w 0x252609287dc928f 0x242a4a5c11b09d5 0x14824a6c45f127a 0x114c1d7431f863e)))) (q (q (q (w 0x15bc2a743af89aa 0xd144a344538fa2 0x37c275454f89c2 0x251e1a388d089d7) (w 0xf7414c87ed0a99 0x101e27184070222 0xe7e20c839f0afd 0x1fb62a683cd0fd9)) (q (w 0x16724a7c3cd121d 0x574133495186b2 0x4644a54953840a 0x13ae06e84ea9297) (w 0x7840da81b11055 0xf2c269495583b6 0x105e0f1841692af 0x256620c83f9113d))) (q (q (w 0x66420f849d0909 0x1cc279495b8b12 0x2fc11f495d80ea 0xf2c08e845292bf) (w 0xa5a3e0c11d0f82 0x8cc47c496183c6 0x259620e894c92c7 0x9560e782550819)) (q (w 0x9ba258c2330961 0x227a12bc25304ae 0x1ec24b3c41906a2 0x259e1d0896706a6) (w 0x25a632584990c9d 0x63405485350459 0x8b603885e88153 0x229a29ac1131175))))) (q (q (q (q (w 0x3444148a78796 0x340a14883835a 0xf3446341438022 0x14d24b5c6491177) (w 0x201c38e4535879a 0x108e38e842292db 0x1f124b7c19104dd 0xf2c2fd43fb87f6)) (q (w 0x167c33749718c16 0x160444182a28b3f 0xf6c1eb855c92e7 0x344199827292eb) (w 0x23b2199c80b0a42 0x78c18f49778436 0x10ac21384c092f3 0x1c00888fc92f7))) (q (q (w 0x25f608e86b091fb 0x1cba4b7c19512dd 0x119423e4847908e 0x260611388ec92ff) (w 0x156a4c1c03b0211 0x261600680070022 0x261e39883cb0dfd 0x47e08f812109e5)) (q (w 0x209a090c33f050d 0x5dc31c428783c6 0x26260db87e8904f 0x262e0bb817d0bd1) (w 0x147c101816310b9 0x44440a498d8a66 0x26460be85f4931f 0x21da3e6c7cd0cdd)))) (q (q (q (w 0x86243bc58503c6 0x17aa10cc1a3034e 0x19ba2c6c98b0b1a 0x5dc469476d8eda) (w 0x26560ba86409327 0x1a024cbc41d0b39 0x2666008800d000e 0x266e38185350c99)) (q (w 0x26760bd81770c19 0x267430781810c5d 0x266637d8998933f 0x17a24d0c60111f9) (w 0x22d645a860d030a 0x231a4d1c0710be9 0xf7432649a5893e 0x85c2b449a78e6e))) (q (q (w 0x74c49b840e9353 0x24de14081a30392 0x26ae0be81850c1d 0x26ac2f5817b0bcd) (w 0x26be3e58422935b 0x16024d8c2570ce1 0xabc21143218642 0xacc15789989367)) (q (w 0x26de1b886a2936b 0x1e124dcc5470b01 0x84401949bb9242 0x2252019c071068a) (w 0x26e40a549bd8592 0xa140f38363100e 0xd8c2c189210f0a 0x222c0a883ba937f)))))) (q (q (q (q (q (w 0xe5c42289bd06c6 0x201c2c189210f0a 0x1fc4027415186c6 0x5460a889be9243) (w 0xa142648397085d 0xe9c16c89b8937b 0xf2c08e879a85b3 0x5ec4cc86950882)) (q (w 0x26e61be84ba8f37 0x19da4dfc7fb04e5 0x1d561e5817b0eaa 0x1054208834512e1) (w 0x1a543aa844092e3 0xacc4d247559332 0x23e41198755134b 0x3440a8817b0816))) (q (q (w 0x176c4de82d88eab 0x9cc0df889d04be 0x102c3aa82710466 0x160c23542d981fe) (w 0x11ae16c828504d6 0x5440bd875d12e1 0x168e2c185a28bb7 0x16043cd8355100d)) (q (w 0x1e6e18080428eab 0x1f841a683491245 0x1ec0308096869b 0xe9a3cdc7f90f36) (w 0x97c03f881d0602 0x6a410a834d0f36 0x168c11d82690eaa 0x102c23585830bb6)))) (q (q (q (w 0xa1413f815101fe 0xe1424a407f85b2 0x4742fa42698b06 0x5940b080710bf6) (w 0x25c42c2851f05b3 0x236c0a8817b01a2 0xa044df807f0502 0xa1447c407f80fe)) (q (w 0x10b21a6c23902a3 0xa941a68379054e 0x160c40f434d8472 0x8e41a6828104e2) (w 0x1e2203fc07f069b 0x15dc2ad83dd0222 0x912235c67b0f42 0x54405b858584a6))) (q (q (w 0x26bc40c415180fe 0x102c4d285a38d2a 0xb0e15982c28bb7 0x181c30487cb0c15) (w 0x5ec3bf816500e2 0x9c04b475581a2 0x1843af833f067a 0xacc235830d00f6)) (q (w 0x3ec2d185db042a 0x9dc13f875501e6 0x1fc0bd80ff11f2 0x4bc1de402782a2) (w 0x9b412b824480c3 0x9e03f8027016e 0x9ca097c0050b09 0xa14406827104aa))))) (q (q (q (q (w 0x25a41ee881282a3 0x177c3a5875b098e 0x1b740f1873084ab 0x9cc09781be84af) (w 0x9544d3412f84e2 0xacc3ae82558822 0x4bc13b827f0b46 0x1fc0bd802702a2)) (q (w 0x1cbc4238964804f 0x4be39b87330e52 0x14cc102804d02c5 0x1cc2f1852109fe) (w 0x17d422f8996809b 0xffc30286070c16 0x237c3b2879710e6 0x103409788c50bc6))) (q (q (w 0x19c40d2817b11b6 0x9c140807f0346 0x5461538842804f 0x8bc20782ff085d) (w 0x1c5217fc28511f2 0x2064421883f0ea2 0x14943a8440f845e 0x542235c6090eca)) (q (w 0xbfc47c840f0352 0x168c159825482a3 0x1e5c0a8827704fe 0xbfc3ab85bf0bc6) (w 0x546013807f02f6 0x25a12ac9370ad1 0xc240cd8069004a 0xefc1e085cd061a)))) (q (q (q (w 0x85c154849f0f7e 0x42c035807108d6 0x102c06887ab1016 0xf143af833f0342) (w 0x963ab85bf118e 0xaa41508527093d 0x9c40dd82370ff2 0x231c1e2802504e6)) (q (w 0x544140840b04aa 0x960bd807f004e 0x9e2c0800710c9 0xac4122407f856a) (w 0x161c3df8920812f 0xd8c0a584030956 0x6ee255880482a3 0x95632385350df9))) (q (q (w 0x25ec1b8873b0d45 0xd041a1878f0886 0x177c3af85bf0b22 0x266c12a88c70eae) (w 0x3ec0a881bb056e 0x34423f84cb0b06 0xe9a0a8c02502f6 0x12ac150c38905ee)) (q (w 0x160c2018363123e 0x11ae25581ce881f 0x170c16a830f0061 0x6fa187c003074e) (w 0x11ac18783a78ff6 0x9cc2c1840f123e 0x54401280ff0816 0x9d41878864881f)))))))) (q (q (q (q (q (q (q (w 0x160416e83fa861f 0xd8c18782b7056a 0xa042c1891f0542 0x544207827f050a) (w 0x54601280ff0816 0x25a187c8750a2d 0x12d412243fb817e 0x642207c8f9137a)) (q (w 0x24fa29ac7f10f7e 0x1ac007833d0616 0x231c405833f112e 0xadc1b085350ebe) (w 0x103c0d18671039e 0x3ec0798387070a 0xd86406840b01a2 0x1c0432587ed12c1))) (q (q (w 0x202a207c72d0db2 0x157427a80d700ea 0x63c162842506de 0xd0c2078485090e) (w 0x1d7c463804d0b62 0x2ec3d982b711be 0x12d41888245013e 0x6bc0e7893f092e)) (q (w 0x9c413987e10436 0x1360bd880d06c2 0x9bc1e0830d0321 0x3cc3d580970216) (w 0x27e3df80d101f6 0x9c404b85cd0f29 0x43431c4097813e 0x1cec1b8855d0c6a)))) (q (q (q (w 0xd0c221878f0e7a 0x1d44cd825512f6 0x16fc3d5880b056e 0xc5c2ef85910eae) (w 0x22c204fc75f118e 0xb9c16f82db0342 0x22741c482a1037e 0x9c413987e107f6)) (q (w 0xf1404b809f01a2 0x3fc026840b118e 0xe141df404d82f6 0x1fc06887ab0216) (w 0x17bc12a407f8f8a 0x27e0bd82b71336 0x9c4cc88bb0c89 0x27c06882b7056a))) (q (q (w 0x5ec46383c500fe 0xa14140827f04ee 0xaac0128151009a 0x26a43504025804a) (w 0x1fe46d86a0809b 0x9fc14082b308c1 0x26ac02685ea813f 0x11bc2f540d7933e)) (q (w 0x21dc208410d90ba 0x23e4317821b07ba 0x117c08688db009a 0x9414286590cde) (w 0x3fc06b80250cd2 0x82c0cc404d804a 0x168413e858f07b2 0x1dc425284cd0686))))) (q (q (q (q (w 0x1e3c46288c70eae 0x194432d86670886 0x436336866f0cc6 0x26ac2f5809f00fd) (w 0x3fc026810d133e 0x160c0dd404d804a 0x1fe142846b04e6 0x78c2ce8473060d)) (q (w 0x237c43986690ffe 0x199c03f875f0a42 0x196407f828501ae 0x267a03fc04d004a) (w 0xd0c4db409f856e 0x231c3c785bf0682 0x4362218757118a 0x11fc26586630cb6))) (q (q (w 0x1fc3368667009a 0x13407f809f004a 0xa0415a846082a3 0x82c18341cf84fe) (w 0x9f42a9819903b6 0xd0c3b8849b093a 0x231c18b84430f1e 0x198c328865b118a)) (q (w 0x19640a8866b0a42 0x9403f866d0cce 0x73c02680ff013e 0x2142026c025009a) (w 0x96012804d0816 0x21ea026c2af10f1 0x16b203fc2af0566 0x226204fc0110322)))) (q (q (q (w 0x23f207fc0710422 0x5f44c58601055e 0x6bc0f1890482a3 0x19c4220887b040e) (w 0x64615782b3057a 0x17420e7c97f08f5 0x1e7440a425588be 0xcc2f3426f8a2e)) (q (w 0xce30c862d0c4e 0x215213ec25311f1 0x1a4c15e42a18886 0x101c3c089928687) (w 0x1321b0c99d0c1a 0xc9a026c2b311b6 0x258c15c43278886 0xdbe15e8547042e))) (q (q (w 0xfee47c87f70ce1 0x101e42288f904a6 0x9402680250065 0xd84088826e8067) (w 0x18b431380330c1a 0x1102019c0250c32 0x1fc159804d882e 0x117c2c7426f8436)) (q (w 0x9ba1b0c60b0c0a 0xd0e1a188f90466 0xaf410b826f11f1 0x13443d426f855e) (w 0x23e410d8233009b 0xd0e1a18032881f 0x211415e81f1081d 0x117c28943438686)))))) (q (q (q (q (q (w 0x1c9c4928724884b 0x324084446b8e56 0x208c122826d0193 0x6440d18671039a) (w 0x101a019c3430066 0x17aa019c0330686 0x1d5c2d082a104de 0x94307839b0cda)) (q (w 0x17aa0c8c0330cce 0x1d5c2d082a106de 0x183c0c8839b0cda 0x7360198667004a) (w 0x13241d28845085d 0x217c269866d092e 0x173c0c8862f07ba 0x19bc0e6866b0eae))) (q (q (w 0xce01280330c1e 0xa0413f82b310f1 0x64601280330506 0x183408889790c4d) (w 0xa0c30786190322 0xadc019c0250066 0xa0415a88788323 0x78c31341cd84fe)) (q (w 0x1404138821b053a 0x26743d5852101a2 0x183c0c8860d0222 0x940e680250c32) (w 0x223c0ff41cd8066 0x6bc14e854b0f6e 0x3b441182730436 0x1b6c3268111108e)))) (q (q (q (w 0x7340c882830736 0x44431d810c83ff 0x14044bd82991012 0x132c3ab85210b7e) (w 0x43436a426f88fe 0x86c13786d10d92 0xa0c0c884cb1046 0x7fc019847f039a)) (q (w 0xac410b898483ff 0x262c15e85470c8a 0xcc0ff826f82ee 0x7fe0e682830322) (w 0xd0e46986770c7d 0xa721b7c96b0dfd 0x78c0ae80d1110a 0x1b320aec7830686))) (q (q (w 0xdbc0ae86391176 0x148428085e309fe 0x57449d809682bb 0x73414181910066) (w 0x644019826f03fe 0x43a04bc1cd0506 0x43e15e82b50562 0xe6c2d082a10cd9)) (q (w 0x43c2f586670eae 0xcc0e68283012e 0xf743b986268067 0x1d5c2e782a90c1a) (w 0x9601980250c5a 0x9204bc45f0bb9 0x1a12087c0331212 0x203417f81a3081a))))) (q (q (q (q (w 0x1cba0aec0330506 0xaa44d387370ee6 0x43c0ae87570b9e 0xcca0aec0250066) (w 0xf74322419180e2 0x1a5443d85810bca 0x1d5c2e782a70846 0xa0c15488f9045e)) (q (w 0x5740878033004a 0x7fe0768024839b 0x110c30287e90c0d 0x9cc0d7846b0542) (w 0x1684012828303fe 0x177c2c887570b9e 0x73446d815d021e 0x802012c0250506))) (q (q (w 0x19144c2410f8a36 0xcc155802482bb 0xce07c816a804b 0x736164830d12dd) (w 0x17120ffc1250a39 0x9415e87690392 0x9be10b81ac845f 0x1e3a043c079010d)) (q (w 0x141c25c429d8932 0x8be117802501de 0x140a150c02b0ff1 0xca17fc0251006) (w 0xd7426b4033824a 0xa0c13f840b005a 0x3d40b78281050a 0x94117803305fe)))) (q (q (q (w 0x140df84828067 0x6fe1b1802c81eb 0x5bc02b81450ff2 0xcc07a80f902d6) (w 0xce1178281004a 0x24c04c82fd0085 0x3d4128816e8087 0x8bc140802501f2)) (q (w 0x3a417540338066 0x70e0c481c28133 0x153a117c4e50b1d 0x63c27b42eb880a) (w 0xbf60c68954831f 0x229a0c6c18d1055 0x137c0e742ff89c6 0xd0e20287c0839f))) (q (q (w 0xfca1b7c4e312ad 0x10ac0c743a5895e 0xfce270867e831f 0xd0a17fc40505fd) (w 0x14240b7434389c6 0xb2202c31502d6 0x1014019408f811e 0x17a2012c02501f2)) (q (w 0x16da019c5fb079a 0x45c3244405842e 0xa82203c41711da 0x5ac0b7805701de) (w 0xadc0a242a181f2 0x1fe40168363081b 0x3e40b5816f00ae 0x117c386402d81ea))))))) (q (q (q (q (q (q (w 0xeec11d859281eb 0x11e2215c495077e 0x10be337885d0af6 0x11be0f182110c09) (w 0x11ce3b887cb1025 0x22f224ec1790bd1 0x1c14327807102ea 0x183a257c66f0c16)) (q (w 0x5cc32744b591aa 0xa9440c44b98cde 0xa9421144cd854e 0xabc45544d7854e) (w 0x12d40b9849c89ef 0x1c006809e893b 0xa9449b81ad0642 0x7c4142880d097a))) (q (q (w 0x6b622f822e813f 0x101e20b84070dfd 0x141e11785a50ea1 0x1c4c387829d0e15) (w 0x1dc4239812a853b 0x17f44ca86608257 0x203c23b44738b1a 0x171c3e885a70ee6)) (q (w 0x110c22f84c70b82 0xccc03886048a13 0x168423c842f08be 0x64433643338eae) (w 0x101443d442f8c12 0x110c117833308be 0xd82199c7570b42 0x1a5433784050322)))) (q (q (q (w 0x1d5c2d082070666 0x8bc212878e8323 0xccc25c862c8667 0xa94103846b0322) (w 0x1d5c2e785a1054e 0x10140b9842e8323 0x18ac266864d0cda 0xaec10382a10322)) (q (w 0x117c24c82fa8323 0x1a9c35586a90886 0x64217dc6ad0d5e 0x64610382fb0552) (w 0x8621d80210645 0x1a5443d883f04a9 0x22a415e82a70502 0x5cc32041918322))) (q (q (w 0xcce108860284ab 0xa720c8c34d0321 0x8e410382fb004a 0xaf40e48395099a) (w 0xa0c41180ed04e6 0x7241fd41918322 0x68c13e42398ce2 0xb9213ec2bd0472)) (q (w 0x64413e42838ac2 0x2fc489843c84fb 0x19c412281af04da 0x9dc095424584a6) (w 0x4ae0c8812f04fa 0x4be22f888f045d 0x1b7412b888f060d 0x226c1fc82b884af))))) (q (q (q (q (w 0x11f419f841903e2 0x1c343758719040e 0x68c207427d804a 0x4bc15e81f104fa) (w 0x1684290844304ae 0x4ac0c880510eae 0x95e0f18306825f 0x148415e820700a2)) (q (w 0x4bc36a872504fb 0x125c201412f8322 0xf4c26886fd053b 0x9dc2f742fb89aa) (w 0xacc4804307825e 0x1d5c2e782fb0c8e 0x1cac38a872508be 0x9fc0958583060e))) (q (q (w 0x2122097c12f0502 0xa7626a84d1053a 0x206213ec27d0db5 0x9f413f82810566) (w 0x117c3ab85cf053a 0x4ac09787370e5e 0x22aa095c1910b06 0x3b413981c9072a)) (q (w 0x18a40b9864a825f 0x9f6088831e8323 0x1cb213fc2b309ed 0xa7632586d9131e) (w 0x18e42fa80711179 0xaac09542fb8d9a 0xac415d8238860f 0x206211cc3070256)))) (q (q (q (w 0x9dc14089030bde 0x8e415882bd056a 0xf9421542398256 0xd8644488f8869b) (w 0x123c37b821b050d 0x1d2c26184970806 0x1d2429085df0a02 0x1b3c388870d0cc2)) (q (w 0xd8c1a643fb8b06 0x11a4032832a869b 0xd2c3d887f9066a 0xe4444e838910fe) (w 0x8ec24585810fc2 0x9f2032c43304d6 0x1c34330864103c6 0x85c17d427d8d9e))) (q (q (w 0x196422084ff02e6 0x101c2f186190c72 0x4bc13e821b069a 0xaf42a382b706c2) (w 0xc1c02880250542 0x4be2c1812b0562 0xd2c13ec39103d5 0x19424a82cb0543)) (q (w 0x13217dc91f0866 0xbec24782b50436 0x9dc140802d07f6 0x1440128583025e) (w 0x4ac1588239060e 0x18bc0bf85ea805b 0x197a026c49d096a 0x1aa2095c8d9110e)))))) (q (q (q (q (w 0x1d442e087d1071a 0x1ab435584990d4e 0x8e619f8632825f 0x3be07787bb0905) (w 0x8de11b876f1289 0xbee09981270ab5 0xa52183c83b0211 0x4dc2b242958476)) (q (w 0x25242b243358266 0xe364168856869b 0x100c1c5873f0975 0x24000836303ce) (w 0x94419e41e7876a 0x226c00042518612 0x12da201c00907f7 0x1f1420182db0cfa))) (q (q (w 0x79c1da800107ca 0x30c2e344078b06 0x110c3a8841d08be 0x1c6438e8723106a) (w 0x226c2e987210e2a 0xd1c12840c38002 0xed400480050186 0x41c8858303ce)) (q (w 0x94620380fb05d2 0x21743c544078556 0x136c33486550cde 0x1cd42288488881f) (w 0x136c3c687770402 0x16bc2e485330886 0xeca212c8810b7e 0x109410886070a4a)))) (q (q (q (w 0xece44085bf0b5e 0xecc396883d0e61 0xece44085bf0b5e 0x4be26d812f0d5d) (w 0xecc39388a30e55 0x34c16043b389b6 0x8040af88cd03ca 0x16d4299851f0b52)) (q (w 0x84420e84890b72 0x1cbc399862b0cda 0x1bc430487290e6e 0x86c09783b30d22) (w 0xac13a804d04ee 0xc4085813100d6 0xc241e088e3067a 0x30c18883e3068e))) (q (q (w 0xea41da80170012 0x101c128858303ce 0xd5400083950722 0xae07d82e9113a) (w 0xae01580fb109d 0x34e15782b3004d 0x17ec108888709f1 0x102437f86cd0e0a)) (q (w 0x1024333412f881e 0xcbc47141318dfa 0x9c06982b5025e 0x9cc11982770502) (w 0xed43f9800304ea 0xc6c1a3802b0262 0x407d840305aa 0x4f)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1835103),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,7261360160768999016160686208778311),(18,824229107063308335),(19,601707774727425892885764038751),(21,120408805269599),(22,136351723815006),(24,114362766647431),(25,8043483056850581823504),(27,14698143891),(30,7822338328240803946633),(32,7379494858986439647366),(33,53198934853679317580349574),(34,120407194755214),(36,8929061901821495361670),(38,711654513233231905),(39,873796744135131270),(40,770094),(47,8412701700842472407194),(48,8117553796212875042955),(50,42041805158757728132137655651290996904),(63,11275575402),(67,120407194738827),(70,8966135548799832473746),(71,1089990966390153351),(75,4722929496601922355292),(76,87421308977176),(79,1135044007845879985),(84,282270278373146871828672757766),(85,139103322202320),(86,133605830647955),(87,66498742214450520209424524),(92,2089335797133173826439968242941962),(97,76171477310765471377145951),(98,87421711663243),(100,6789108968389319221384),(102,123708816728209),(107,9187190201017874784286),(115,716156463526002742),(119,100615985455238),(122,123153691811936),(127,3947868969992462745617),(134,21270163250965454466994218360239570976),(135,232747236229669978938445873166),(143,122407096840672632358789126),(144,111063962624015),(149,981871590654828571),(151,343040851092110532613663284310624159858735),(152,119857371463775),(161,564566551012904980684949651611),(165,133605831172274),(168,6346436645264831029279),(174,810742502202245148),(184,87421510402187),(195,80273610948643),(197,2170465435547780508135207559380998),(198,2028404386284037923462673126735878),(199,37783396502000237560561704),(200,8928926776787827171359),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(214,13577366654731286274096),(221,1139547611231699095),(222,12215189671),(223,133605360787591),(225,1819518574713471015),(229,837748699420827695),(230,8080588236176491692166),(231,7464236255726741517752486557253666),(244,11544125578),(245,9335079445721091997890),(247,102816283836554),(252,8966135553747634798738),(255,10671595659),(265,16617053857906804222948496783427518481),(268,12148154512),(273,981872140075745370),(278,5756032695184325312527),(279,1657391190574424112),(283,842273745699758214),(284,111060204527687),(286,8965991420966902775942),(287,837769598330101906),(288,1089973376620331187),(289,1089971177462849682),(290,886438215003436520261559320679),(294,58277807644711),(295,15532680958410100195348),(298,8264843959342521901081),(299,130873009199320292917641263),(300,1135043461982617785),(303,14295416967),(308,16308912279),(311,878300895263424657),(318,1139536065151500482),(319,123156577886304),(321,224305204486150),(323,94904624852840169098043423),(330,1094498968963309715),(334,94909605901635365886091295),(336,1139536065151533250),(353,125355601141899),(359,1008908577555210283),(364,5801308944721869864786460504481814),(370,179225227747334),(373,12987070831177366765585),(381,6899798441129537486876),(382,247607957310063223079140941863),(383,68727262158939),(387,55616786497414924738887814),(391,157783878352922),(394,12550660243),(398,1026944424058904776),(399,576512433309696026),(400,6789212565475876470904),(401,3689727158896883720198),(403,4722911475055714762800),(406,1950085030084952102),(407,123709689520266),(409,79171682705455),(410,9150427321111833264248),(412,11437499272096421175334),(417,1032536902406527520764768772127),(421,1026944424327389378),(422,74959267587867864047075448),(427,86441664338046867269173273),(428,194621209362531),(431,8412665669296540106899),(432,101167352135857),(436,120410080493661),(437,1089990970819895442),(439,1711436585662947419),(442,1008906378531954727),(443,1414162722278776874),(444,9298276039463032750258),(445,13651113095330338922551),(447,6789163014883785252999),(448,101716369547318),(454,76171477315281164759916679),(463,8412728728487013326993),(464,9335174022963675136194),(466,1139544311488749772),(467,12349399174),(469,232749654376493142173167067150),(471,63145347830456800377844449370605707290),(472,14020102025498824892508),(474,2039903),(475,4722789847075960176654),(476,38689426680315922522431502),(484,1121521666642026690),(492,122408351372412926619615298),(495,2028478672963555933725056765018140),(501,8412710713539151020189),(505,563008783602286640),(506,8412728729037172129949),(509,125358017364063),(510,1135030266232520860),(511,1585320401456857105),(513,125358016880735),(514,12282306705),(518,9335034388280784339082),(523,4722848419710780194863),(527,194620672491619),(528,101715093700662),(529,1089970077414260850),(532,63140926257734355521085995869398171682),(534,124806650757288),(536,15906472108),(544,837768498281513018),(550,16644907208),(551,986391134678106271),(553,8458366497383761163935109322858522),(554,120407194804371),(560,810742502202261534),(562,309521583849251543470790049826),(567,648550785223090219),(569,1008893188419747873),(576,63145348290971402350547985950191345693),(591,1135030266030686301),(592,13651153627726985224245),(595,13724936101522781667380),(596,13872496542762679066649),(599,708177872841365309530366246959),(600,1139544311555612853),(601,8264857502583775559738),(603,9335169527061367455956),(604,9297870667660967288857),(605,1135043461982617780),(607,940945655755223054158175608880),(615,1711436585998639196),(619,133053457694834),(622,28455207006),(629,117570471175457090184601610),(630,8264979100320718872634),(631,14499438098204019736582),(632,14315123789751604543522),(633,14942159955973048975366),(634,15089733908562725388294),(637,1302623),(638,102266796662930),(639,3514655),(640,3547451),(641,824246152782233734),(643,544999333834842160),(644,68006800282822241778720824),(647,3449113),(648,3514649),(650,3383583),(654,10671571083),(655,3547423),(656,28992077918),(657,3187043),(658,9298248963432396005392),(659,120960977158283),(660,73146911988722732079726738),(662,819718361281486902),(663,20335034462),(664,53199082445646305766228104),(665,3547439),(667,73146911988708436817862795),(668,107206075080743),(670,4722789852024635015190),(671,6789199049178161004692),(673,3547447),(674,8412728729038447247554),(680,711649014735487006),(681,14942313105852063088706),(682,2028448957264014187361744988487686),(683,80273610948710),(684,1089951383434608754),(685,702641815480746012),(689,10671595667),(690,1116972981198831736),(691,1135030815786868892),(692,16711549097),(693,10671538321),(694,3383643),(695,3416411),(696,3514715),(698,1139547611231568050),(699,80273610948714),(701,86869808095262),(702,2892057),(703,8412728724089973784721),(704,1026919683100868776),(705,227),(707,16645005533),(709,208915598835820),(712,3449191),(715,3383659),(716,990912328639144093),(717,563008784273490000),(719,9298140884736309698590),(723,3481969),(724,3481963),(725,6715331001493094449206),(726,136901480038566),(729,38689869460746878073749542),(734,68725987041312),(741,986372990857011343),(742,14161469587),(746,1715941834893459560),(748,10671571089),(751,28186771550),(752,1418704259755442284),(753,28723642462),(754,14020088512500852416604),(759,576527279669887032),(760,10671472775),(777,684627416971264024),(809,14161502355),(824,8929061902373466046630),(825,986403780672577695),(829,837749804301860922),(832,981864992377716826),(835,819754100107386934),(837,12765709898993713274909),(839,990879339733221515),(842,1135006073687965820),(844,1094477526070378630),(846,120960977551507),(848,92369581219870),(850,15101296785),(880,125359426863298),(882,11812544665),(924,123154966773809),(928,11142049619144025038865),(929,3383655),(930,1026944424931451074),(931,2941231),(933,3449209),(934,125358017364121),(935,11342651537),(936,206716307144807),(937,981886980193509403),(939,27717009502),(940,123707272380440),(941,576527280542302264),(943,576514084926259232),(944,544999333499256902),(945,3121467),(946,79171683098705),(947,711647912471961630),(948,12349407376),(949,3481959),(950,111230473275186604052709406),(952,576527279736995896),(953,208915598762076),(954,133605428519114),(956,1026937277300359313),(957,87421443252359),(958,11142297321521979711530),(962,9298276039463033012434),(963,11142315338119512449038),(967,66528238952542),(968,10671571097),(969,10671562894),(971,3514721),(972,3449143),(974,3416379),(975,2580767),(976,1134987379708313724),(977,1008886590141939808),(978,6862904954082770862138),(979,1135009372759793820),(980,1135009373028253852),(981,4722789838828884672534),(982,15101296845),(983,1139536065151385753),(984,9335079445721964413122),(985,139102919434394),(986,136355885498548),(987,3481903),(988,62871522033746114272919691),(990,878304192523108507),(991,14765744323),(993,1292563883072208918),(994,16980418780),(995,2547999),(996,819735405792378934),(997,563016481593081912),(998,9298167906338033598497),(999,9335079443522806939842),(1000,3416445),(1001,12550660235),(1002,7674741834561635860620),(1003,87421711753363),(1004,102815008759955),(1005,16309330098),(1006,87421510361227),(1007,842260551895662682),(1008,1597590),(1009,116012437029006),(1010,120406858768467),(1011,1139547611231699122),(1012,13208386729564038815782),(1013,16644833409),(1015,954862087452139666),(1016,120960977617035),(1017,1117012564959494239),(1018,1612355193964904486),(1020,824241204979908742),(1022,711631969956159518),(1024,1008869545362612320),(1027,16309330130),(1029,4722789838828884639758),(1031,15100256337),(1032,4612231017211399823434),(1033,138555109113961),(1034,1414189110826229786),(1035,1116994424628682904),(1036,1116991675178483832),(1037,3449203),(1038,747680011046158471),(1040,981884780365078567),(1042,1135009373095297180),(1043,6862891410292029530143),(1044,3121529),(1047,1026944424931246237),(1048,837748149664858128),(1049,9298275992726473170974),(1050,1135043461781430389),(1051,11142315338119445266446),(1052,55617118538808251510825103),(1056,10671513742),(1061,1026944424797102274),(1062,13208332681418425950255),(1063,10671538311),(1065,8264857500385557954656),(1068,576529478961578076),(1069,1026942225169875094),(1070,711647909250457630),(1071,563016481593081948),(1072,601692661014597149105536589850),(1073,100066833702966),(1074,100617260548230),(1075,11437499272096421175318),(1076,990912328639144083),(1077,121506236194840),(1078,102816552386614),(1079,76473708765686722736128212),(1080,1414193508872806426),(1081,3416427),(1082,229252134158362),(1084,810742502202212376),(1085,98967590600810),(1086,14698438810),(1087,1026944424193130646),(1089,1026919682631098536),(1091,981870484633411611),(1093,133605361270938),(1094,1139547611231748280),(1095,1507377),(1096,837769589873303595),(1097,125359158337730),(1098,8412701702491806957762),(1099,67707889381477186628796509),(1100,3947868970543292301326),(1101,125359426732226),(1102,14094090375),(1103,1121521666641985730),(1104,564568365803622983227350941789),(1106,125359426773186),(1108,1482928),(1109,1008905284121591904),(1110,466993),(1111,1302663),(1112,76472970796826988486607020),(1113,15101296841),(1114,702645114417979425),(1115,10671538315),(1116,14094508182),(1119,120410617782426),(1120,1094498968359362743),(1121,123709823754385),(1122,544988887534665760),(1123,576514084926357536),(1124,4722789871818260496410),(1125,12349415561),(1126,1630371791766306890),(1127,87421241925767),(1128,1026944423790395545),(1131,120407194837134),(1132,711654509138894875),(1133,12349415569),(1134,1630361895557636173),(1135,27918336094),(1136,4722929486155688968221),(1138,5608057922228349820951),(1139,11812544649),(1140,1855553423610380396),(1141,8929066404872709161106),(1142,576512433309761562),(1143,4722789853673566847002),(1144,38690090862210908685131856),(1145,1441849),(1146,1950088878576943126),(1147,1008885483583037465),(1149,1612355193965133894),(1151,15637872809),(1153,98967590600806),(1154,4722789847626051567654),(1155,1094500068474699926),(1157,28455182430),(1158,87421510344839),(1159,4722803383716721328160),(1160,15101239504),(1162,10671571079),(1163,11142653108091565236238),(1164,13356005718149585920047),(1165,138555110088899),(1166,222109000056931),(1167,139104530219221),(1171,138555110105300),(1172,14094483479),(1173,133053122240658),(1174,102815008792721),(1175,94909679945352030904270907),(1176,13208413748962376736815),(1177,9335169527060293624013),(1178,1139536065151606978),(1180,120407194837142),(1182,1914089222441812010),(1183,136904500150466),(1184,16711549081),(1185,4722888963654916227154),(1187,1026944424125939865),(1188,87421711687819),(1189,117570471193471488694116358),(1190,563008783870836778),(1191,38689205319406831364472861),(1192,896375582583995310105178890287),(1193,6288294709540321106910483858055195),(1196,9187505493131415535773),(1197,549957784193497929607120731413282958934050),(1198,122406174417886809864421391),(1199,950361788171845811),(1200,1414189110826254383),(1203,9335174022963675021457),(1206,15369650290),(1209,8412557569709464420506),(1210,123314123386407213708361757),(1211,806214708352213018),(1213,206716776947813),(1214,6863008500583537827867),(1216,4722884448507799199770),(1217,6789163011584847675537),(1219,1135026959979126877),(1220,108203104088588605979025455),(1222,8782674590958385179438610970263566),(1224,6862837367096501084191),(1228,981883686357368922),(1231,711654513232846881),(1232,810742502202146832),(1233,6862837345655286128655),(1236,16711491729),(1238,711652313672720417),(1240,1089973376754573478),(1241,1089965679099224178),(1242,119858043002970),(1244,138555110105268),(1245,1135043461848514770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34e38284090cdd 0xc013832f0061 0x100c00083470056 0x9c0f5838c804f) (w 0xdac1c88583076a 0x41a58005113a 0x3ec015825f0012 0x199420486fa804f)) (q (w 0x13ec01580270063 0xae002808e804f 0x136c3d083b10aed 0x3ee09c8170811f) (w 0x1e143de839705c1 0xf941f183e107ce 0x9ac0e6888b0776 0x201c013800101f2))) (q (q (w 0xd8c4608495052a 0x6541f187f082bf 0x40af87e110fe 0x125414a8807004e) (w 0x1a020afc58306c6 0x75a0b8c5510812 0x11a4283800d040e 0x1ec195803f08ba)) (q (w 0x123419e849700a6 0x226c1c2844d0616 0x1f141a58391070e 0x6ec48f8001001e) (w 0x226c1c28806807f 0x17ec44380fe839b 0x102437f869f0d9a 0x1a7c204865481ff)))) (q (q (q (w 0xfc1fb81cc83af 0x9b413581bb0fe6 0x3b42c182690962 0x3cc0b8800f0262) (w 0x40af80f9004e 0xe2c1c28784807f 0x160c01f80010726 0xb8c3b087f2807f)) (q (w 0xe241c984970836 0x8ec1b38491092a 0x236444c40ed8002 0x197c334865910ba) (w 0x6ee15b81d701fe 0xfe409782770f51 0x4be0eb80010832 0x1a6443282330376))) (q (q (w 0x1fcc19e806b00f6 0xb8418583930706 0x41c887e106ba 0x4c407681710062) (w 0x3b6013815f007e 0x12ec139828100c9 0x1fd40d7838b0466 0x125c3a885bf0e86)) (q (w 0xe4c3f9838905c6 0x3b424a848d0002 0x1960af803f0262 0xd1c1a5835d10fd) (w 0x3b42c1806481db 0x57c01f87e10062 0x162a01fc4fb0002 0x117c46685970b9e))))) (q (q (q (q (w 0x5043d94065883a 0x1ed426c8431056e 0x1efc0ce819f0556 0xfc013800107ca) (w 0x21fa076c0010726 0x3cc1b2869d0612 0x41f287c501da 0x91412b859481db)) (q (w 0xa04334865910ba 0x11a415b801101fe 0x173411b84d910fe 0xac43da81d710ca) (w 0x1ec401f80270d4a 0xc400980f30722 0x4c43f984430002 0x4c1af887e81ff))) (q (q (w 0xe4c07f415f8722 0x9c00080ed02e2 0x3fe1c283ba81db 0x6ee22184db0ba9) (w 0x126407f830300c9 0x6ec04783c50ff2 0x9c2bb87a10932 0x23e1c9856480cb)) (q (w 0x42ac855700ca 0x196076803f004e 0x1c6439188110e41 0xc240af87150e3a) (w 0xf8c06141cd8606 0xe4c1c881cd0d3a 0x4032801301e6 0x2192032c0ed007e)))) (q (q (q (w 0x57a061c0f3017e 0x401880f30f5a 0x1bfc2048668839b 0x1f54118812e83af) (w 0x4c419d8865046e 0x30c1c483950652 0xc40af8347039a 0x3b407980270002)) (q (w 0x30e032802702e2 0x19406183930fe5 0x4fc02440658002 0xc34024c0ff0782) (w 0x41f2800b004e 0x122061c03f00ca 0xc34005803f004e 0x3c1fd404980ca))) (q (q (w 0x6ec2f240ed80ca 0x1c8c41a872101e7 0x3fe38a871d0e32 0xe4c1e2803f01da) (w 0x402483e30186 0x30e24c80f28093 0xc4032800f0dc1 0x1ec4076c0490002)) (q (w 0xe440188065001e 0x19aa032c0010092 0x30a079c7010812 0x19407680d3078a) (w 0xfc07981310fe6 0x41c9804903ae 0x20d422f88f0807f 0x110c26d87190e46)))))) (q (q (q (q (q (w 0x3c00981708093 0x1fe401380ee80cb 0x22dc01f80f9004e 0x2013c03f01f2) (w 0x24cc44d403f8832 0xb2442540c38726 0x1c84024871481db 0xd1c00083931136)) (q (w 0x43df803f067e 0x1243e280c28093 0x126000803f0f7e 0x9c32b84090d6d) (w 0x196004806481df 0x401888a5007d 0x126024803f80ca 0xeec40380ed0001))) (q (q (w 0xd2a024c04906c6 0xfa076c347074a 0x3f43f0403f8092 0x12644d80090026) (w 0xe4439086f305c1 0x3fc02440f38726 0xf8c1f283c5004e 0x41ca8393007e)) (q (w 0xd8c403889a804f 0x1241c9891a8093 0xfc1f183e5004e 0x9ec28440278002) (w 0x426d839510d6 0x9c3f980ef007e 0x12449a80d28093 0xc401f80010262)))) (q (q (q (w 0xe4c01381d700ca 0x3dc46740018002 0x627d8000804f 0x1a2018c0e5109d) (w 0xfe04a809b03e6 0x12636088150d61 0x19615e88171049 0xb3416580130119)) (q (w 0x3be000875681a7 0x3e6000811d0759 0x26b430f88f70cc1 0x4be0a888aa81ff) (w 0x4c600084e110b1 0x54600084e9118d 0xb20afc0f7009d 0x25dc430402d8002))) (q (q (w 0x6dc1db41718002 0x45c0b841bb8002 0x7364a4857682e3 0x1cda0ebc79d0685) (w 0x448741e589ca 0x43e1816083cf 0x7ce272872e83d7 0x19b2118c4e50e05)) (q (w 0x1394394423789ca 0x427484108477 0x79627081e4848b 0x946224844b0851) (w 0x19b4362811306ad 0x95e000862b0c9a 0x97e30181b70be5 0xa42134c0010a5d))))) (q (q (q (q (w 0x3d4389426b872a 0x6dc472866681eb 0x13a4270871284db 0xa5600085de84eb) (w 0x2322160c001118d 0x1d8c26742d58002 0x40b0431b8532 0x596000816482c3)) (q (w 0x1042194c0010829 0x40b1432f8002 0x59e000816682c7 0x104a1a1c0010759) (w 0x4405435d8002 0xd9600083fe86bf 0x14f21b5c0010f95 0x43ad43838002))) (q (q (w 0xea60008520871b 0x178a1d6c00111bd 0x426e43b18002 0xed600088ee8767) (w 0x12021dbc0010f55 0x402843bb8002 0xfee000875e80a3 0x16ca1ffc0010b35)) (q (w 0x44a144038002 0x1026000878e880f 0x217a1abc00106ad 0x4476440f8002) (w 0x104e00088608823 0x242a20ac0011189 0x44a644258002 0xebe00083ae8853)))) (q (q (q (w 0xfca20bc001082d 0x422943f38002 0x10be000894e8857 0xee2219c0011209) (w 0x418f43b98002 0x10ee000898c863f 0x26021d5c0010755 0x4086443d8002)) (q (w 0x43e000810e821b 0x17ba012c0010049 0x404b444b8002 0xb6600082d8812f) (w 0x2382226c0010ee1 0x419344518002 0x8ce11983208003 0x25ca193c7bd10f9))) (q (q (w 0x3c42ac41438286 0x114e062816f01ee 0x16841ae831908f5 0x58a18cc3410af2) (w 0x2842aa43418222 0x1e42ac40a186e6 0x3a4314407d80fa 0x2524303818506e7)) (q (w 0x394070855888d3 0x181c03e845281c3 0x11a40708629030a 0x6041b940e181e2) (w 0x26ca070c0e10c96 0xa242114373842e 0xdcc15e84698516 0x18a4303864b0566))))))) (q (q (q (q (q (q (w 0x19ac0bd817d02ee 0x236c21140e181c2 0xacc23480cb06e7 0x42401d89b288d7) (w 0xacc234846b0903 0x5f40bb86070c96 0x11ae070816b0cd6 0xacc0a684690901)) (q (w 0x120e4c184228903 0x5dc30384810c95 0x120623580e102fa 0x15c09180850ab1) (w 0x181a24ec16f0917 0x127432581830102 0x11ac240866b02de 0x1f40b7446b81c2))) (q (q (w 0x181c325816b0246 0x5ec0c281810cd6 0x1f6070846b0c52 0x3860b3851f0751) (w 0x1c74091c0cd1135 0x59e03e870f0dde 0x1bbc38e882f0831 0x1562235c07d0e1e)) (q (w 0x122c05744818056 0x114c44d838b064a 0x5e4335807d0e1e 0x1bbc23588930c52) (w 0x59e0b386070e3a 0x1c74229c38b0afd 0x181c03e870f0dde 0x18a40b3864b02fe)))) (q (q (q (w 0xe342e7825088d7 0x1b0c13d80ef089a 0x1a343768733005a 0x11ac20c83c50726) (w 0x946314807d0e1e 0x1c3c377871d04f9 0x1bbc38e845300fa 0x5fc303807d0e1e)) (q (w 0x1cd431481670c96 0x259c39a425184a2 0x1c7427284e10e66 0x94403e870f0dde) (w 0x59c325817f0c0e 0x1f438783950c52 0x59e0f183b480fb 0x272128c2110e81))) (q (q (w 0xa6a13ec1f103ea 0x89c13341ed83da 0x2c02e852888a7 0x3c009801480bb) (w 0x122e038816288d7 0x245c36a83b90d61 0x12c62d383b2893b 0x10aa0b8c3d302e1)) (q (w 0x44c1ab442b87a6 0x12d62d483b286af 0x117c27080ef11d1 0x130e05f82428977) (w 0x72a266c34506b9 0x11be101820508de 0x116a26cc39303c9 0x23d41d444b5896a))))) (q (q (q (q (w 0x137611383b489b7 0x13de2f3827b0c11 0x27e142809f0579 0x1b6439681e30865) (w 0x137c1c9873289f3 0x274029806889f7 0x1c408740538136 0x26e400870a80d3)) (q (w 0x27a087c3c90741 0x167c330409f8556 0x141e10a82bc8743 0x11da284c34b12b1) (w 0xe9a176c2ed05de 0xbe017802d050a 0x85c10a82331361 0x16b414284bd057a))) (q (q (w 0x1b3c4b0870c8467 0x8ce119802c874f 0x178223bc49f0ee5 0x941d3871301ea) (w 0xe4c01685ad0436 0x74c264888d092e 0x8cc15e87691362 0x1440168285005e)) (q (w 0x3d60f88320805f 0x1da20e9c3930059 0x9cc0e4c2bd0392 0x15ac0168285005e) (w 0x94c07a4233805e 0xa1425e82bd080a 0xa14017827101eb 0x9a41014271805a)))) (q (q (q (w 0x9c42fe873900e2 0x6bc0e982330cc2 0xb4142802f04e6 0xaf2012c051004a) (w 0x2062017c28506c2 0x6be15882b509ca 0xba0e9c1e5080a 0xbe01281d301ea)) (q (w 0x223207ac2810392 0x68c07a867111fe 0x1bd428440f58502 0x9d43d4839d09c2) (w 0x6940d1802501ea 0xe2c15040f58502 0x6940f287eb0de6 0x3d601280f509ca))) (q (q (w 0x3d401281af03c9 0x3d40178768804b 0x1cd2012c025050a 0x444034402f89f6) (w 0xb415581e480d3 0x96012809f004a 0x2aa016c0710cc1 0x21c2bb409f8186)) (q (w 0x3ca061c4550ef6 0x4dc17d40f38716 0x6be255848c81eb 0x13320e4c2db0749) (w 0x13a418c41d389d2 0x17602d805c8467 0x114204bc4e1012d 0x1394000426989c6)))))) (q (q (q (q (q (w 0xcf41c3816e8003 0x112a138c34f0102 0xa24003427389ca 0x45c32042818516) (w 0x193408886da850b 0x139430442a189ca 0xbee272864c85b7 0x187a18cc4e50db5)) (q (w 0x19ba12ac99f04aa 0xc8632f86610b7a 0xd8630e80d90d6d 0x1c4413d80d90705) (w 0xe7635c86610c3e 0xb021d2c27b0719 0x38c06443a7879a 0x101608583b68193))) (q (q (w 0x9c2225c2af08e5 0xc762b3834f063a 0x8e072802302dd 0x173c1e287730cd1) (w 0x1ec433784e101de 0x18e2228c6650cba 0x221c366811311b2 0x85c01e80528957)) (q (w 0x14e0f1831e807b 0x10e2264c97d0d6d 0x9431b40218042 0x1b5221cc60d04f6) (w 0x1b02266c6d7083a 0x78c3be44fb8a5a 0xeae03583aa8a13 0x1062050c2f30141)))) (q (q (q (w 0xbf418f42f387ea 0x1d940f345138822 0x4a448688d68a2f 0x11f6258847c8a37) (w 0x1ccc39a81ad0e59 0x9244ad41ad8e4e 0x134422f846708ca 0x13040e3844907b2)) (q (w 0x18ec31886430812 0x173c2df83d50932 0x139414a881b01de 0x71c1b5864c838f) (w 0x19320e3c6410c9a 0x71e1ca81c7081e 0x19340e3843906d5 0xf564a38418838f))) (q (q (w 0x1e1c3be895d1239 0x6ec1ac443983c6 0x13c40cc852312ba 0x246421c820b041e) (w 0x161c248435983c6 0x61400a443989fa 0x26607880f70132 0x119615782b30021)) (q (w 0x119e27183cb03cd 0x11a2260c8ad08f1 0x4dc2ac44d1854e 0x14860b7816d01ee) (w 0x5ac09d81370901 0x1562240c3150a42 0x12040b480290a6e 0x5a601283150a42))))) (q (q (q (q (w 0x84a240c4b1039d 0x131c25283f30892 0x10643998607067e 0xf3c0e0828d0d4a) (w 0x12ec21183c507a2 0xaf413b82b30ee6 0x1c6c376868d1152 0xa543a583ad0fa2)) (q (w 0x6b2109c735005e 0x81c23d833f12b2 0x117c377871d0426 0x1cd401783b30b4e) (w 0x11640ef818e835b 0x11241ef831311ba 0xdc414687330886 0xacc25d86d90846))) (q (q (w 0x71445482bd0552 0xfcc1ff8773040e 0x1c041f38419067e 0xeb42d487d1035a) (w 0x51c38d86ed0766 0x1cd422f802f0816 0x9418a8242828f 0xee4393418f854a)) (q (w 0x13841558734835b 0x1c401286c3035a 0x19ac35586070422 0xa9c24141ad831e) (w 0xa9c1b941c589a2 0x6441d5853083bf 0x85c0ea82a90c52 0x9436182770846)))) (q (q (q (w 0x6b40e281df054e 0x2c05b82350166 0x24ac0c7866b0436 0x137c1d4418f804a) (w 0x147c39982ab0e6a 0x11a446d84d68323 0x5d424541ad854e 0x181c03e848a838b)) (q (w 0x6463558191035a 0x181c1d4853304a1 0xa8c0ec873309be 0xaac39a86ab035a) (w 0x6460c781910216 0x49c268837f09ad 0x1f643c881370ab2 0x6461cd81910cd6))) (q (q (w 0x147c1ab82a90c95 0x19ac01286c30752 0x1c040c8862902d2 0x1c3c0878734835b) (w 0x139427484e10e66 0x1352087c6ef0e3a 0x117c02e87d106d2 0xa9439681ef075a)) (q (w 0x6b41558735080a 0x1b0c06c818f021e 0x5a4335807d004a 0x254202ec1910c52) (w 0x63427981ed0b12 0x5b408583b5044a 0x1ac038806d0cd6 0x142410081b50362)))))))) (q (q (q (q (q (q (q (w 0x1c6c376868d0866 0x14cc0f180250d86 0xecc2d483a90a02 0x192c15b814682d3) (w 0x1b643808053022e 0x43c02e86ab0e5a 0xf3415b864a828f 0x1f42de82c10e6a)) (q (w 0x51c387810f0e02 0x8440878168828f 0x1aac02e872d0db2 0xeb4085887482d3) (w 0x78c040810f02da 0xddc1ac418f8e5a 0x46432582b70e6a 0x1edc2d4879d0222))) (q (q (w 0x43c1d983ad076e 0x1a340c7866b01b2 0x94361871b0dda 0x1f639681e300fa) (w 0x1c3c01783e50d49 0x1f4303410f89d2 0x17436c86ab02d2 0xa740b7866a80fb)) (q (w 0x11a413282b301a2 0x1ac10382bd04ee 0x1c9c0db81bb0efa 0x78c29985430a02) (w 0x1aac087872d0752 0x17436c80250d86 0x43e03e8629028e 0x6340b780d104cd)))) (q (q (q (w 0x1c4037806d0cd6 0x8240f181bb00d6 0x13e43968799041a 0x1bb439381b7052a) (w 0x9436186ab0e36 0x43c303805d0db2 0x1c3c3d7802e80bb 0x1f4314805d09d2)) (q (w 0x10ca017c6ef0e3a 0xecc3b587e908e2 0x2584155861880bb 0x1404247821b00a2) (w 0x160c20483a9092e 0xe4c31584e50c4e 0x1304139406d8c4a 0x3bc2d0844308be))) (q (q (w 0x189c036862d09be 0x1b61c9862b0c4a 0x1ec4176845d10dd 0x1dac316802111f6) (w 0xecc24c849b0b42 0x1394221840901de 0x226c18883910c42 0x18ac1c586230c36)) (q (w 0xbc20e802f0726 0x86313862500da 0x125c036c363125d 0x126425d406f805e) (w 0x9c2b1861280fb 0x8941ac410f9292 0x14cc2d48227043a 0x51e1d483b3082e))))) (q (q (q (q (w 0x89c0a5c14b005d 0xdf449341698436 0xacc15788791352 0x2dc42d418f856e) (w 0x1b4248843907de 0x42c3f2406d86c6 0x89c21e840f090e 0x206c036802f0932)) (q (w 0x18ac1d482950a02 0xabc30c88791352 0x188c0c782a90566 0x18b427180250c2e) (w 0x184a036c61f056e 0x146c01b88d70106 0x184a036c06d01fe 0x22d40438027006e))) (q (q (w 0x1b630f806d133e 0x185427481670c4d 0x4dc30c82270216 0x5b40128617005e) (w 0x18aa0c7c61f00f2 0x106c2ba86151262 0x18b41aa808d09fa 0xa540b882d50b22)) (q (w 0x9431286190c2e 0x184c0b681370216 0x18741e684e9031e 0x9c30980790c3e) (w 0x63c078856a831f 0x1b430f860d133e 0x6460eb802e831f 0x47415b843d0c5a)))) (q (q (q (w 0x18741d6810f0c1e 0x13a430b818f00da 0x187a036c0250c3e 0x13a435c41ad8042) (w 0x18240be871083ab 0x139c19441d78cda 0xd94019832e83bf 0xd7c08889a28067)) (q (w 0x7b61af822d076e 0x7ca104c4e9059d 0x7ce274870d0726 0xe4c0f981e30631) (w 0x9d20f9c4d90556 0x7ce0f982090556 0x1b12104c0d90041 0x1c32106c02509ca))) (q (q (w 0x1d1c4c4421389d2 0xfdc01e42258efa 0x6ba116c57f0832 0x1e7c24542358b06) (w 0xa8416d804d052e 0x15a411682370632 0x5ac40385810dca 0x2dc05d80bf0392)) (q (w 0xad427e82410026 0x9426c82ab056e 0x726129821b03e6 0xc6416d804d00d1) (w 0x8d4084823705f6 0x201c2c0821703a2 0x2ec05f80b302d6 0xadc27e8241016e)))))) (q (q (q (q (q (w 0x94c0f980250556 0x7240f882bb040e 0xa2c4c1406989b2 0x90405f82348393) (w 0x1fac13a82ab09fa 0x1a60348253004a 0x1e643be88ad0671 0xa5c2a585490f6e)) (q (w 0xba116c1b7044e 0x34c25b4235892a 0xf943df423785a6 0xa3612886048483) (w 0x1faa14ec4e91155 0x8dc45842a1868e 0xad420c82a10862 0x79401287c51166))) (q (q (w 0x8b411a42378fd6 0xd0c2c1823b06aa 0x45c14d854d0ae2 0x8dc1e283e50462) (w 0x83403481f30632 0x7943f582b705f6 0xe4c0f2c1e50556 0xad44d4829c841b)) (q (w 0x11b422b422d84ea 0x14ac04d822510e6 0x1c2c3f3877d005e 0x7cc27487390b06) (w 0x940ea821300d2 0x83413a82b1045a 0x5140b6406983ca 0x88414c41d59082)))) (q (q (q (w 0x7ce461889a83cb 0x142106c575005d 0xde4017406980d2 0x896247802e8427) (w 0x1a9416e82df0801 0x614309422d863a 0x8de034847c8463 0x18618683eb00c1)) (q (w 0x137411381fd09b5 0xd8c017423b80d2 0xa76256802e84eb 0xba150c48d005d) (w 0x124c01742bb8922 0x8f611e802e8583 0xca2121c47f0485 0x1a426242cf80d2))) (q (q (w 0xb6e1b3802e85a7 0x135216ec06908f5 0x1a423c42df80d2 0xbee034835c85db) (w 0xd7a188c06909a5 0x222c017431380d2 0xc7603483828633 0xe32077c06901dd)) (q (w 0x1a41d4432980d2 0xa560348294865f 0xec219cc0690759 0x1a41d9434380d2) (w 0xd6603483b6868f 0xba1aec0690775 0x1a41fd41f983f2 0xd8e23f88ea86bf))))) (q (q (q (q (w 0x101a1b3c0690805 0x1f9c017436980d2 0xdce23f852486e3 0xba0f3c06903cd) (w 0x23401743779236 0xde60348410811b 0xdfe0348413005d 0xeba1c1c907005d)) (q (w 0x1a420b438d80d2 0xeae034842e8753 0x25ea1d6c0690865 0x1a41dc43af80d2) (w 0xc7e034831e8763 0x4321d9c0690879 0x1a4226410d80d2 0xae23f802a876b))) (q (q (w 0x6ea056c0ad005d 0x1dd401741bb80d2 0xb5603482d4876f 0x5c2069c0d3005d) (w 0x12720b8c02f00d2 0x6bc01743b980d2 0xeee03484b4835f 0x3821d3c069074d)) (q (w 0x1a421540e180d2 0x11fc04f43cf805e 0xf463ed802e813f 0xe920b3c06902cd) (w 0x1a41ce43a580d2 0x14e0348052873b 0xba1efc0690a25 0x1a428b43eb8872)))) (q (q (q (w 0xfde034848087df 0xba1fdc47f0985 0x3b401744039376 0xbe0df802e81db) (w 0x12fa02ec06900b9 0x1a40a341bf80d2 0xce0348032828f 0x1f22034c06903d9)) (q (w 0xe3414d41ed8a06 0xc721c6c11707a6 0x107449e4405844e 0xadc3244407868e) (w 0x104e3e882de8823 0xcbc280822112c1 0x105e22187e88443 0x1b5c36a89890d61))) (q (q (w 0x19240bb86688837 0x10ae11381668847 0x158c4a480270f91 0x61432b85f3085f) (w 0x24d435c443182f6 0x10e60c082688867 0x10f6363807d0d81 0x11260bf88c30be5)) (q (w 0x113607b802b02dd 0x1f2222bc3dd081d 0x1dec22ac455010e 0x116632b86170be6) (w 0x2be1708325015d 0x195c2f9842f0c6d 0x10cc0bd81850302 0x10be35a86bd0c2e))))))) (q (q (q (q (q (q (w 0xe0415e82b10d0d 0x60c219445d856a 0x1ad435e845d0be6 0xadc31b442f885e) (w 0x7cc35c442f885e 0x1af431b81f38302 0x117430b842f0d6a 0xe5435c442f856e)) (q (w 0x5fc0c186170867 0x10bc2f982b70c6e 0x18dc2248758885f 0x1ac41ae81708893) (w 0x17cc1c088db10da 0x1ae40c086170306 0xd0c2b880ef0b9e 0x10bc363832f0a02))) (q (q (w 0x9f408387a886bb 0x60430b842f034e 0x41e31b81830be6 0x41c1c088390579) (w 0x5ac0b787d90162 0x185c3bd80e70f92 0x195c0c185f30302 0x41e31b86b902ee)) (q (w 0x195c08380790f25 0x185c0c185f302ee 0x18dc22486b90302 0x108422b8170820f) (w 0x1b1c4a082bd0d8a 0x1dec22a86b7085e 0x60c2f981770cae 0x9f635c81810c2e)))) (q (q (q (w 0x60c2f98349020d 0x41e31b84490d72 0xd7213ec27d0c6d 0x1adc31b827d042a) (w 0x1af41cf877b08aa 0x7cc30b427d8d6a 0x18dc35a86bd04fa 0x185c46886b883e7)) (q (w 0x7cc2f9817f0306 0x41c31b86b50d7a 0x1ae41cf85f2820f 0x5cc0bb81750c2e) (w 0x1ad435e81070cae 0x5dc22c41078c6e 0x1ae41fe81810306 0x5d631b8107085e))) (q (q (w 0xf8c11641f3872a 0x9f60ba8107085e 0x5d435a86bd113d 0xd4c01e434984fa) (w 0xa44116854507c2 0xaf44548349102e 0x41c21786b50d7a 0xf613e81f302ea)) (q (w 0xdb4488833f07ed 0x1b1c35986750802 0x9f40ba8107085e 0xf43438247040e) (w 0x1ad435e87450d8a 0x5d41c98175020e 0x17cc0bf8758807b 0xf631b8175007a))))) (q (q (q (q (w 0x18dc0ba81730eb1 0x1d3201ec03d0cae 0x19c083c6b50d7a 0xf2033c03d012a) (w 0xc94083409582a6 0xf41578686820f 0x19e03381070126 0x24603380910579)) (q (w 0xa401e80c90f91 0x19c03d80670212 0x24404a809c8053 0xa406586870052) (w 0xa2c4314029807a 0xf2014c029007a 0xa6014803b10c6 0x1a3c0e880e70211))) (q (q (w 0x5f4219403b8dca 0x218c01d80678cae 0xee01485f3007a 0xf401d82b30701) (w 0x2461fc88d08077 0xc42d5851d0f91 0x1ae40be86570fae 0x1af435a803b0122)) (q (w 0xee01e80290be6 0xea048c1250f21 0xf4073816b029a 0x17cc033803d0122) (w 0x86c15d40298052 0x1ad435e81228077 0x9cc35f4067807a 0x218c13b85690d8a)))) (q (q (q (w 0x1afa048c03d057a 0x14aa000c6c50002 0x10643c383c50826 0x117c000833f0116) (w 0x1a5c360842f0d8e 0x81c01e82a90d62 0xe4c03385f30122 0x19e1aa82a08003)) (q (w 0xf400084310d71 0x1b82000c0290c2e 0x1ad435e8029905e 0x22e1e48958807b) (w 0xeca048c2750b31 0x1c41d840958222 0x32614286f6813b 0x32e144828b0019))) (q (q (w 0x39e3d1817d0029 0x214a083c23b01c1 0x9ec18e415381e2 0x7464cf866082eb) (w 0x5ac113810b06f1 0x24e473809283e7 0x9c04380370f45 0x26840c1815c8477)) (q (w 0x18fc0bb86f6848f 0x6c4107820284fb 0xa160ad84eb09e2 0x1212150c0950d9d) (w 0xea40ed841f0386 0x6d42798589052e 0x99c08d8119036e 0x150c1138107063a)))))) (q (q (q (q (q (w 0xa5440d832f0a02 0x70c0ac83b28387 0x2b405b83828387 0x22720fcc1f90296) (w 0xd6432b429784ea 0xa5c068800101ee 0x3de13a83bf0216 0xaec17b837d1129)) (q (w 0x1f2405a80bb0712 0xedc1df805b01ee 0x16e13a86bd0d6a 0x54201dc4970075) (w 0x1d1435c83c50002 0x16e35e805b0d6a 0x19ea01cc0390211 0x101a05ac1350272))) (q (q (w 0x257c4b640f788be 0x14214bc1ab07a2 0x89c38c82f78752 0x1b4c01286bd052e) (w 0x4c438c43258556 0x6a40d283250d2a 0xaa432243498356 0xc9434a834907ba)) (q (w 0xd260d581a9034a 0x1421a9c3cb0261 0xa5c38a841d1232 0x1b4c34a84250b52) (w 0x940d48349064a 0xa5e38c81a50356 0x82204ec2110139 0x9ac4474349872a)))) (q (q (q (w 0x117c1c98721045e 0x3bc2d083250d2a 0x9414b87090e32 0x6ac0d281a91206) (w 0x6a611383a8834b 0x6ae0d288d10099 0x8be03d87790679 0x8ba135c0710625)) (q (w 0x39c2a8422f834a 0x1c2c0be826a81cf 0xadc317426b8c06 0x18140a3860a852f) (w 0x17d42fb85ff0bda 0x1b3c1088508864b 0x1ae438685fd0e16 0xd7619781e70a66))) (q (q (w 0x182161c1a50585 0x1860d2800f0732 0x99c11389910d9d 0x9ac16c8001036e) (w 0xa543cc834309fe 0x19640db845284d7 0x1e6413586670cae 0xaa41f5826b852a)) (q (w 0x3c014802502aa 0x694031806100a2 0x9ac2c1808c80c7 0xc2c1178063025a) (w 0x4141cd874d071e 0xa40288061070e 0x3f400780d1070a 0xe0d280250006))))) (q (q (q (q (w 0x24fa030c1a50245 0x6941704063834a 0x48e0d287ae820b 0x1f3a096c1a50f61) (w 0x6941a54155834a 0xb660d2889a84d7 0x32008c1a50021 0x694003400d834a)) (q (w 0xb860d28892800f 0x160202fc1a500bd 0x694450430b834a 0xdb60d2885a8697) (w 0x220a1bcc1a50705 0x69449a437d834a 0xe0e0d285448703 0xfd21c3c1a5105d))) (q (q (w 0x6940a1439f834a 0xea60d287788287 0xa0204fc1a5013d 0x6942324281834a) (w 0xbce0d282f28793 0x3b21e8c1a507a9 0x69405740ed834a 0xa60d28028815f)) (q (w 0x32a045c1a50115 0x6940fc40cb834a 0x6960d2874483f3 0x1ac0b6810b00a5) (w 0x81c0df43d5906e 0x40a0dfc277057a 0x28618b81010142 0x6dc21f876b068d)))) (q (q (q (w 0xafe37382c5057e 0x1a6a162c3810831 0x9435942bf857e 0x1a740a042bf857e) (w 0xc0401f41418782 0x158c013834c8603 0xc3e1878160862f 0x182a1a6c8c305b1)) (q (w 0x5ec0bc871300c2 0xf8637a866f0972 0xfae24b83550581 0x7e21fac05b0d6d) (w 0x125c11243f78b06 0x98c3e38160844b 0xf441d1839e84c7 0x62e15f818a873f))) (q (q (w 0x154a1d1c2bf09e9 0xafc27743d1857e 0x2e615f80b887f3 0x13aa1ecc2bf07b1) (w 0xafc0c64401857e 0x104e15f894a831b 0x25d217ec2bf05f9 0xafc054441f857e)) (q (w 0x47e15f811e8153 0x73a086c2bf0219 0xafc1ef41cf857e 0x51e15f814687bf) (w 0x70a142c2bf0509 0xafc05041c3857e 0xafe1e281508143 0xee194803b0639))))))))) (q (q (q (q (q (q (q (q (w 0x12aa12ac15704a9 0x2c001432982ae 0x74612a81d08007 0xd8a12ac02509f9) (w 0x940324421804a 0x59e115816680cb 0x11ba115c33f07e5 0x17ca1f9c06b00f6)) (q (w 0x17aa212c6b903a6 0xcfc3f14325864a 0xf141e1805106ba 0xd76012830d0782) (w 0x1ff2217c2511065 0x26c1f7841d051a 0xdcc304409b80a2 0x17c3f1428d885e))) (q (q (w 0x144146839700bf 0xcbc299838501f6 0xda4155830d0786 0xd741b181d90136) (w 0xd54005832f0a66 0x3ec01283c1078a 0x9d418683c3070a 0x1db204dc30d0786)) (q (w 0x5f4334885d0ece 0x198404e870a851b 0x3bc19285a1051a 0x423983f10552) (w 0x941e080510136 0xc341e1838501f6 0x3c18683c1034a 0x3ee19f81e68137)))) (q (q (q (w 0xc3402f830d0785 0xb5c173822e80bf 0x26c186800f00be 0xfcc146837480bf) (w 0x3bc29985a1064a 0x11cc15b8421065e 0x16403d80510016 0xc3418c805f0106)) (q (w 0x6aa04dc0250002 0x9aa0d5c3e707c6 0x6ac1de841906b6 0x1ec186800f0136) (w 0x149a03dc05f0106 0xdd2041c00f034a 0x2c1b183f302a2 0xf14197853300b2))) (q (q (w 0x17c02880250782 0xc3418c808300f6 0x17c09f83f680bf 0x42c024407b804a) (w 0x17c09f832f0a02 0xd9a024c051004a 0x6dc1d184450506 0x10ac36a86790836)) (q (w 0x20c1d986d68107 0x58c00d804901ba 0xa541ac84ff0b22 0x42c023807b0686) (w 0x9402f813f00a2 0x196421581f88093 0x26e2c186570cd2 0x6dc041822904cd))))) (q (q (q (q (w 0x38436a86d700ea 0x16441978543020e 0x7941424107852a 0x1a2438b86d70416) (w 0x37c0ad80830772 0x14042c8810701ba 0x1ec19782950a66 0x11c04d80490002)) (q (w 0x4fc0858051004a 0x12602f80478272 0x144448831f0d61 0x1ee13a83be80bf) (w 0xeb42d0843505d9 0x125c033408381de 0x26e118801480cf 0x41e13380d10fc1))) (q (q (w 0x3f63f0839501f9 0xa543cc81b7020d 0xb2c14f8234820f 0x101a09cc193032e) (w 0x3dc2bb405d80ba 0x76415587a10aae 0x9406941398272 0x1f24113810681a7)) (q (w 0x19ec02880d3004a 0x34e2ab81930272 0x41e3df83f1064d 0x196209cc2270635) (w 0x5ec336413f904e 0x3440f9415b8c56 0x150c0db8264834b 0x344028832f0c8e)))) (q (q (q (w 0x22d4326856b04f6 0x40c0840b03a2 0x101401d41ab804a 0x19ec068838504f6) (w 0x24b4013856b062e 0x213a0f2c1ff0ac6 0x7940f9c0150132 0x40c2856303fe)) (q (w 0x9cc33341e5804a 0x56c13d817b045f 0x9400081ab03ca 0x56c0bd80d682b7) (w 0x155c041842881af 0x21ec34a81e308be 0x14410a8207001a 0x20c14e82ba8107))) (q (q (w 0x53c4124083841a 0x20c15e804303ea 0x9544d483b3041a 0x5b41c280f10216) (w 0xa4c04080270ad6 0x158c0ff81f28107 0x1e9431c414f916a 0x9c041816d01ea)) (q (w 0x406b814f0102 0x56c0c08185004a 0x5bc06280988107 0x940e180008133) (w 0x35e1aa82d4818b 0x20c154806d0c31 0x1b620580ff133e 0x3d6205818f1169)))))) (q (q (q (q (q (w 0x2640ff80850135 0x1b407a8563021e 0x213c3d1406d8106 0x1b42b181ff02a6) (w 0x12cc3ee87a28107 0x2660138293062a 0x19041e983b306fd 0x26e36780c90dee)) (q (w 0x22ac04d82b10e25 0x10a04dc217042a 0x15427e809b0126 0x4005807902da) (w 0x26411d8027004a 0x20c320817f0bfa 0x15aa005c06d035a 0x5fc2fe800b02a6))) (q (q (w 0x1b40d680830c82 0x10e1c0834c8017 0x15da03cc08103a9 0x2d40cb81f90856) (w 0x20e0858001006e 0xb0424b83a501e5 0x65c12a82cb0766 0x158c03080cd0f4a)) (q (w 0x4085808300f2 0x2c03681ad004a 0xe1411a4079804e 0x184159826e8107) (w 0x9dc2ad82af057a 0x89c1d9831d022e 0x65c06882230106 0x3c412a80270cf6)))) (q (q (q (w 0xc7413d808e8107 0x19ec04181f9044e 0x5ac06880f1032e 0x6b4012800100f2) (w 0x1e6013800b00da 0x113c0b5887d02bd 0xe4c1bb40838276 0x57c155802506c6)) (q (w 0x34c151816b062a 0x8b2047c027062a 0xc5406980830556 0x1e4013808f024e) (w 0xd4416c40798016 0x10c02a85670f72 0x3c4a480870fba 0x18e2021c00b00f2))) (q (q (w 0xcb202ac5f502fe 0xcbc0db81e30422 0x1e62f486470c92 0xe4c30484f70075) (w 0x5fc06883b3070a 0x15c0b7805500f2 0x94000810b024a 0x2c021806d035a)) (q (w 0x6dc199403b8a3a 0x9cc301405588de 0x1e61c9860909ee 0x191c041c27b04e5) (w 0x1e40bf83930c9a 0x1b40d680250002 0x1e9a03cc0430016 0x1bd2032c0650432))))) (q (q (q (q (w 0x9ec04682b706d6 0xb3416582d101e6 0x1b40d680250002 0x73a043c00b0ac6) (w 0x1b74047c4a50946 0x1ac101818907be 0x1da4103819b0be2 0x14cc07785a1057a)) (q (w 0x7840c64093865e 0x140414c831f03b6 0x72c0474099865e 0x5c04c86dd0cf2) (w 0x24c14881c10336 0x168401283af074a 0x262047c0ef0b7e 0x1c7c40c80170382))) (q (q (w 0xacc04785650db6 0x2bc08582b7055e 0xe4c1c382f3067e 0x21c2b1838b0722) (w 0x94000803b00f2 0x10c005806d035a 0x103c1e981c68017 0xaa403c4017897a)) (q (w 0xb44079400b8016 0x2e00580508077 0x10e32e81790bf1 0xadc36781470e25) (w 0x1c1c34180510552 0x94000870d0cc2 0x3f203cc00b00da 0x1e403080090026)))) (q (q (q (w 0x230a030c00b004a 0x1e61c882d908a2 0x4c41f040878cba 0x5cc324863d025a) (w 0x6b400581d1010e 0xd341e2806100da 0xe4404381730c7a 0x1b40d6806103a2)) (q (w 0xfe42af40618016 0x3fc0218028810f 0x6b40058061009a 0x71c327400b80da) (w 0x1361ca800a8087 0x2a030c40101c1 0xacc34a406d8e9e 0x1b415b808f855e))) (q (q (w 0x26d41e5827e8127 0x24e036804d0126 0x9dc147836b1031 0x23c21681f9057a) (w 0x24c15b82af0566 0x24e036800b004a 0x5642a188f310cd 0x2064267831b0bae)) (q (w 0x11040fc82271282 0xacc350808f085a 0x400582b7055e 0x266049806d004a) (w 0x206406b81390469 0x47415e842d051e 0x8941b7409b8882 0x15b428085cf10e2))))))) (q (q (q (q (q (q (w 0x47421680f90ae6 0x26c04740af8882 0x1a841e489b509fa 0x26415b82af0566) (w 0x2c01280010126 0x7e2049c2a900da 0x110401280010386 0x440068187085a)) (q (w 0xd5411a4099800e 0x26641e580c5015e 0x1c4558099030e 0x13f40478441085a) (w 0xabc35082c30792 0x85402882a9056e 0x94000806d0126 0x5dc455408f809a))) (q (q (w 0x19b2049c15d08c2 0x2c13b828f045e 0x2ec07183788133 0x9d424b82bb09fa) (w 0x5c42e7865f0622 0x264283409b81de 0x2bc46d8460815f 0x1b404940998132)) (q (w 0x1c32036c04d011e 0xa8432040af8846 0x5dc4a08042818b 0x85404c808f0016) (w 0xa9c062806d056a 0x134012800100da 0x1c32036c099011e 0x415a87cd028e)))) (q (q (q (w 0x1b3c3838683004a 0x13404780510132 0x24e3a780928133 0x23c026800b0132) (w 0xf14037849e8133 0xcbc09884bb0a02 0x13415a87cd015e 0x2c04c8093027e)) (q (w 0x1b6036804d011e 0x2c03682a70125 0x9f2036c04d011e 0xaec19c82750322) (w 0x1f340bb813f0086 0xf7422b809a80df 0x198431786590cda 0xaec13a86f68127))) (q (q (w 0x44419c83b3079e 0x24c03786410d9e 0x1f3400580250002 0x974129839b009a) (w 0x23c005806d0562 0x182036c06d054a 0x6c40da84f10826 0x80410181e103b6)) (q (w 0x112a030c32f0a66 0x1a037c04d00da 0x1e07582810072 0x2c071800301cd) (w 0xe026806d08e6 0xacc145812f0d41 0xa2c465403988e6 0x13403684730792))))) (q (q (q (q (w 0x32c465408f8016 0x1c04780e70586 0x13403684730566 0x422047c00b00de) (w 0x1c001808f0072 0x1b4239800b0566 0x19ba001c06f009a 0x23e389860b02fa)) (q (w 0x93a049c39b0015 0xa5413c821d094a 0x1c1c33086cf00c2 0xc92030c0710d06) (w 0x1842fe4099851a 0x3bc2d080990cc2 0xaf426581d7040e 0x30404980250002))) (q (q (w 0x1b423982a90006 0x2c01c8051009a 0xe026806d00de 0xc04782b708e5) (w 0xe22001c04d00da 0xc419d801505b6 0x33a00ac0e90f26 0xe60028007056e)) (q (w 0x2b42ab82110761 0x14401c80150b06 0x41c782b50562 0x1e4c02b806b004a) (w 0x5600580030f22 0xe615583b30cf5 0x44372828b0a7d 0xc401c404d8162)))) (q (q (q (w 0x1e44085879300ae 0xad43c880e9009a 0xc15880250002 0x103200ac0150016) (w 0x19ec11f83b30296 0xaac15a804d032e 0x41588015004e 0x1e4c02b80e9004a)) (q (w 0x2c00187910216 0xe60408792802b 0x1860cb81950425 0x1415982a70289) (w 0x1e4c3c88057005e 0x1b43f7800680db 0x161c78791000a 0xb02003c14d060d))) (q (q (w 0x1c147825901ae 0x52c4cc82470796 0x1e840ca819b0f46 0x1e4c02b804d032e) (w 0xe541c787910216 0x1407487e10072 0xe60058003002a 0x2ec1cd89b90575)) (q (w 0x1401c819d05b6 0x543c8879300ae 0x2c00180e90fc2 0xe640118040800b) (w 0x1e4c454825b0212 0xa240d1800301d2 0x1600280238016 0x66c18a87d70571)))))) (q (q (q (q (q (w 0x1e443c980570342 0x103c1cd83348073 0x156c15c87df07a6 0x20e2020c7a10f22) (w 0xe40208007029a 0x1343c980570fc2 0x1e4407482bd03e2 0xcdc198832a800f)) (q (w 0x443c981f703ea 0x1401180070516 0x1f841c781050712 0xe541fe80e91172) (w 0x2c3eb8791017a 0x460018037002a 0x1e8c1b7882905a5 0x126402b8681072a))) (q (q (w 0x4ec09488248073 0x1e842b2819d0072 0x9dc14787e10022 0x1e4c02b80e9000e) (w 0x5400580030f22 0xdaa003c023000a 0xecc36d401184ee 0x463d4810b0022)) (q (w 0x60c32789390055 0x54002860b0e26 0x1e4c0038395004e 0xe6005800301d2) (w 0x4a43d4828f0021 0xe401587910276 0x540028023000e 0x400580030f26)))) (q (q (q (w 0x67c0304001804a 0x1dec3eb81cc8007 0x141d38648800b 0x1600080c30dfe) (w 0x1814000834506bd 0xaa436b4005800a 0xadc04a8648800f 0x126439882ab0dae)) (q (w 0x9436087250812 0xe6c39780050cd2 0x192404881f8800b 0x54413483c5130e) (w 0x1401287310002 0xf34208400b8b06 0x54415581f90dfe 0x1401280010016))) (q (q (w 0x26a443d40058b06 0xd9430282b1056a 0x2e07785790002 0x10e432489a900fd) (w 0xd94302800b0e62 0x189c00080ef0af2 0x40a8400b800a 0xadc2de87308023)) (q (w 0xc3a00ac6490002 0x9ec13181eb05fa 0xe94397402381b2 0x189c01286c10016) (w 0x3bc286402b800a 0x104c28580c70202 0x144000868900ea 0x364005872f04f6))))) (q (q (q (q (w 0x1431380250d82 0x6405040398232 0x40c13281df048a 0x145428787990af2) (w 0xe200cc27b0a32 0x1cc401584a50946 0x8c08d801902ca 0x1c5c005872f00a2)) (q (w 0x1b0433480d90d12 0x40028627004a 0x19240038649056e 0xf1424c807a800f) (w 0x15e42df82450952 0x4a415b873101de 0x400a86ff000e 0x2c39780250d82))) (q (q (w 0x1e32480050c4e 0x1b5c08a81e10535 0x1cc43ce83a30556 0x9a419c82f1083e) (w 0x1a2420a83b502a2 0x9ec02880010e2e 0x36c003800b0e5e 0x189c01286c101aa)) (q (w 0x92c18e4015800a 0x661e885bb094e 0xbd4167857d0205 0x9ec1da801905e2) (w 0x189c005872f002a 0x401286c1000a 0xf741ed83d70e2e 0x2c39783a5000e)))) (q (q (q (w 0x9436080050c4e 0x21c200cc00102a2 0x14443ce81010292 0x8e43385410a76) (w 0x1cc401182ab0dad 0x5400c801107ba 0x2c397827b000e 0x9436080050c4e)) (q (w 0x7c1b340058002 0x2c3864007803a 0x462de862c8017 0x1afc35d810d0d89) (w 0xf94120809e802b 0x7607680aa8033 0x7e06c839b0c31 0x461b080110c3d))) (q (q (w 0x1b72011c74f0881 0x10a4363402b8ee6 0xe627d86c11122 0xe2002c0050e19) (w 0xbe419e40398352 0xfb403583a9007e 0x5041a083e902aa 0xc0c2f982b70c6e)) (q (w 0x78c27d845b04a2 0xcbc299834309fe 0xe4083833910e6 0xfe0248157004a) (w 0x4440db82b70c8d 0xfc113842b12a6 0x14cc14a879903c6 0x140128039065e)))))))) (q (q (q (q (q (q (q (w 0x9426480528073 0xa1c4108952807f 0xe401f82270856 0x1e6429985010002) (w 0x78c0128295065e 0x82c0c64039800a 0x940fc4041841e 0x14401c804d8b06)) (q (w 0x14401f80048073 0x1d4020403f8072 0x6dc0dd86f912a6 0x1d4c08e811b0a12) (w 0x14cc14a879903c6 0x1401f8053065e 0x1caa01cc03900a2 0x109201fc6fd0b7a))) (q (q (w 0x21c1724041878a 0x62a02bc0df01ba 0x99c03a8229043e 0x7c14a87990626) (w 0x105c22386db00ba 0x164436b86d10836 0x9435881b7052a 0xad4011401f8daa)) (q (w 0x1b342de86dd0562 0x1b3c06c861903f2 0x1b5404e85f50b06 0x14400f80250d62) (w 0x92405440238072 0x99403a807300bb 0x8c1ac831304ce 0x1b5402881b7003e)))) (q (q (q (w 0x9414a87990d62 0x99200fc0010072 0x6dc03a826700ba 0x150c0b081650096) (w 0xd2400f40238a3e 0x17601286b10073 0xe0a030c029003d 0xd3c35283e30602)) (q (w 0x7c189806900d6 0x17a034c0610092 0x17401c86370222 0x144012806100d2) (w 0x20c36d40398002 0x1b0202fc6d50c32 0x174028834900a6 0xca400f802506b2))) (q (q (w 0xe600080610072 0xef202ec34906b1 0x44436f863d07ce 0xb24165810b023a) (w 0x1ad400086cb00ba 0x7e012801f0072 0x141201cc2b70641 0x17600d807707f2)) (q (w 0x7c32c883102d9 0x12c051805c80c3 0x12c0b482668097 0x1440f181b70376) (w 0x19a4328808900c2 0x42c2ec801f0cce 0xe4095404b8b06 0x18419785430096))))) (q (q (q (q (w 0x42c2ec801f0112 0x12e15f807a8073 0x7c32c842b0099 0x17602880050072) (w 0x232030c0270169 0x942c180610856 0x15ac1c28051000a 0xe402e85d9026a)) (q (w 0x7c029865880bb 0xaa030c051000a 0x110415782b109da 0xae15e8217042a) (w 0x9dc13281b70da9 0xcbc2a186cd0056 0x14400280ef0b9e 0x184029856b01a2))) (q (q (w 0x1401c805d00a2 0x196411382f68057 0x42c0258005003e 0x13201cc01f0cc2) (w 0x7c32c80390766 0x12e45780b48073 0x5b404280370cf5 0x258201bc0490096)) (q (w 0x140401b804b844e 0x1340288005065e 0xeac14b40378072 0xe600f865f0ece) (w 0x198401c83a102a1 0xe601b802b003e 0x6dc12f82eb0e55 0x89c0d28266809b)))) (q (q (q (w 0x1c1e3832280bb 0x72c23781d30466 0x1b54426843705de 0x3bc01284cd0836) (w 0x164429983430f2e 0x17d436686d1052a 0xcbc28080510096 0x144002804b0d9e)) (q (w 0xdc015832f0a02 0x2b41c2808c800f 0xee201bc16d02de 0x160c01b806b00aa) (w 0xcbc299802500a2 0x1e00380390056 0xdc40d780bf04a9 0xcbc29983d48057))) (q (q (w 0x1a742ec8040806f 0x1f2201cc025026a 0x7c32b8039115e 0x16a01cc049004a) (w 0xe418183bb09f6 0x224400283430f2e 0xe6003802500a2 0x66405c811f02cd)) (q (w 0x116c23183050442 0x19d435d84fb080e 0x6e40d9833910e6 0xac00a40418d7e) (w 0x1b1a00ac0250996 0xdc020801506a6 0x142c180511122 0x7c32b86b90d62)))))) (q (q (q (q (q (w 0x1c01c80250d6e 0x19ec0db805c800f 0x14e401b40158aae 0x20c307402b80a2) (w 0x19b43338395006f 0x6400e4039803e 0x4c00a40198482 0x560918031001e)) (q (w 0x150c025824d00b9 0x17c00ec32f0a02 0x1441978543002a 0xac37540158072) (w 0x3b4162402b8d96 0xe400a802b0083 0x1b6c221841a802b 0x1644012801d0daa))) (q (q (w 0x54003401d852a 0xdea00ac0070726 0x196433387fd1066 0xac00e80508057) (w 0x7e414a881b003e 0xda00ec0250b06 0x197c1c6862f073e 0x199c337866d0cd2)) (q (w 0xd0c2b8801f0cb2 0x3bc2e7832f0a02 0x8b4032401f803a 0x7400f83950052) (w 0x117c0df83b4803b 0x1ba437a86eb0886 0x16842e7801d0de6 0xe4c00a800701de)))) (q (q (q (w 0x40034015800e 0x560008014800f 0x14a00ec393000d 0x18dc00c86b7022e) (w 0x14401286c1007a 0x9400a80070d62 0xffc40787728033 0x1c22180190d8e)) (q (w 0x173c36086c50d7e 0x7400a802501de 0x5645f836c800f 0x1a00cc293000d) (w 0xaa4003401d8556 0x1ca407b8736803f 0xae07b866e8053 0x1a01bc2a5000d))) (q (q (w 0x4f40034039847a 0x14e09d80068097 0x1a02ac137000d 0x4cc003405d824e) (w 0x186151800680bf 0x1a032c2a7000d 0x1f640034069853e 0x1be3ef800680db)) (q (w 0x1a03ac653000d 0x64259407790d2 0x1fe18a800680f7 0x1a042c335000d) (w 0x50c003408783de 0x23615680068113 0x1a047c673000d 0x113c003409186c6))))) (q (q (q (q (w 0x25649680068127 0x8a003c7d3000d 0x13ec24440198032 0x8e06e80a5014e) (w 0x1b1a04cc2750805 0x1b0204dc6bf01ee 0xac334409f8ee6 0x3dc37f402b8cce)) (q (w 0x5d2050c6fd0e0a 0x26c36040a38692 0x181407b86028137 0x29e21e86c4814b) (w 0x13fc0b1801b06b1 0x11c2ab401b8686 0x1f433740478096 0x95c381404b8cd2))) (q (q (w 0x208402683748153 0x2a400b862c809b 0x1d3c05284ae8157 0x44c1ab81c50156) (w 0x10c024800d0142 0x26c00f808700ca 0x1a41a184ff0056 0x3600e81d900a2)) (q (w 0x1c419980f70c15 0x2c0268205075a 0xd0c3cb802b0136 0x1da021c3470f6e) (w 0xfec05b8015802a 0x1a602480870486 0x28603289a906f9 0x10e02880010085)))) (q (q (q (w 0x802052c0710149 0x12bc05281bb0666 0x1a405080430116 0x764015809b001a) (w 0x1edc1a184ff003a 0xe72006c051068e 0x82021c49f02a2 0x2a400080430146)) (q (w 0x2a4025834309fe 0xd0c27f81c9002a 0x1d4032830b003e 0x29c04880b70166) (w 0x3400e80610436 0x10e23b80048043 0x12e03e80170dfd 0x19b4394809d0c11))) (q (q (w 0x1cc4409898880d3 0xf1403b407d8e56 0x1a403e804b081e 0x24403a80a70042) (w 0x1dac006801d003e 0x1b1a010c051068e 0xe4c021404b80fa 0x2dc4d48015095e)) (q (w 0x244030830b00ea 0x13fc00e801f00ca 0x8407785cf0686 0xc72006c051001a) (w 0xa543cc826104da 0x3601b800c802b 0x1982010c4170c55 0x6f440e404380f2))))))) (q (q (q (w 0x1c2a01ac0350e9e 0xd4023803f072a 0x34424586030c4a 0x58c035835901b2) (w 0x42c028834309fe 0x15c1cd8610806b 0x144c48367088a 0xfe0db80d90692)) (q (w 0x62a010c0210c4d 0xa42508427088e 0x1420e8989082e 0xfc0258021072a) (w 0x8c00d83470ed6 0xd6406c82951036 0xd0c27f816300e6 0x3401a81b70216))) (q (q (w 0xf6417d401b80a2 0xec421d84750086 0x1e5c197800d0216 0x6dc1b382ef0686) (w 0x198c01581dd0332 0x206c33787fd0942 0x26242238651052a 0x199c1a3876b0cd2)) (w 0x10c0510036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,33),(1,76171477094560799264915570),(2,1835114),(3,1302667),(5,16711942250),(6,873798393872466035),(8,5111721883150993265602720056934423),(10,5829855705225595600943),(11,702630269467648091),(12,1072090532207275337998464704534),(13,623980419417409442861143031839),(14,253),(15,157),(16,623980419417409442861143031822),(18,183),(19,10671497351),(21,1134993975233822750),(22,8264852966542716051471),(23,120406120915058),(24,10671562887),(25,12987489698381862543392),(27,181),(28,873796743262683250),(29,15101091960),(30,123707273224246),(32,139103321997426),(34,120407194755214),(36,1794187),(38,58491143536419449400997097220830715936),(39,873796744135131270),(40,46),(41,14698143899),(42,10671579275),(45,120408737988662),(46,10671595675),(47,10671579283),(48,11946770586),(49,16711778498),(50,173),(51,124252666609747),(54,10671562899),(55,87421577379930),(61,1008893738108371040),(63,1302675),(65,66527366144025),(66,1116980129165262968),(67,11946639498),(68,8043591158639566766236),(70,2072733),(71,120410617757855),(72,819748601005752435),(73,120408470012063),(74,10671595665),(75,68727262240860),(76,1135043460707606642),(77,1135007169373454378),(79,1711467922348277814),(119,413),(125,114905475416096),(144,111063962624015),(152,8389484636),(165,124259512238194),(168,6510313504),(177,1288047087694594062),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(233,1585320401322639377),(243,53332488618016),(244,11544125578),(246,716152614362857526),(260,1013393482733314071),(265,9298276030114096889970),(277,114907354587184),(283,6979977264),(284,111060204527687),(289,819754100241612915),(312,123708615418001),(330,420),(362,50583642456090),(366,202317387923504),(367,208915598770268),(368,14832771266),(383,68727262158939),(393,17594266599438),(407,432),(412,416),(417,428),(419,424),(421,67707889489577873350295645),(431,6510215200),(435,517972787932479526),(464,9298167939323516395550),(472,463901001410535438),(475,120960977551474),(501,1017911380173275219),(506,100063209275446),(530,106393737087166692446355488),(550,119857438842995),(563,563003285842821152),(565,107212048482320),(591,1135030266030686301),(637,100063276458038),(655,3547423),(665,3547439),(695,3416411),(701,86869808095262),(705,227),(712,3449191),(724,3481963),(734,68725987041312),(741,986372990857011343),(748,10671571089),(837,12765709898993713274909),(935,11342651537),(948,12349407376),(953,208915598762076),(971,3514721),(976,1134987379708313724),(977,1008886590141939808),(1022,711631969956159518),(1081,3416427),(1099,67707889381477186628796509),(1111,1302663),(1126,1630371791766306890),(1162,10671571079),(1172,14094483479),(1228,981883686357368922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1ac0fd822b0679 0xac46683030042 0x19bc3fe83470b52 0x6dc334836705c6) (w 0x74028801b0cce 0xc0c11c843e8037 0x23340fe81fb05ba 0x3bc2d0809b08be)) (q (w 0xce443982950b22 0x1ac36086bf09f6 0x195c0b1801d0d8e 0x42c197851f0036) (w 0x40128051001a 0x90c0d381e8801b 0x11200dc0870122 0x13c04340218b96))) (q (q (w 0x16404840238092 0x21c01081948053 0x8648a80490046 0x8e1a187970065) (w 0x173c01187730e25 0x84002849f01de 0x3400f85d9003a 0x1ec44b81508047)) (q (w 0x14c02f805d00aa 0x340118053089a 0x6e014801a8047 0x6a011c0010045) (w 0x5ac0b6802501e2 0xe4c011401b801a 0x1e8400b80848053 0x17c02e805500de)))) (q (q (q (w 0x34014801d0036 0x1da200bc00d004e 0x1540cd819f0522 0x34012801b00be) (w 0x113200bc0170052 0x3400d801700a6 0x341ca8022801b 0x5e00c832e801b)) (q (w 0xc2419e82e1076d 0xe403182e9005e 0x6e024800d0296 0xb7a008c0d90021) (w 0x7c22f864707ba 0x36400c872b0e16 0x173c197800d00a2 0xf2c16f402381de))) (q (q (w 0x187c22f801b0c3a 0x160c00e80230c5a 0x2e07785cf0016 0x15ec00d83a105bd) (w 0x3bc2e7800b0cde 0x2e1c98583003a 0x6c35b83cb013d 0x173c36385830d72)) (q (w 0x74012800b01de 0x16f437e400b8726 0x26200dc72b0e16 0x2c2c1801d001a) (w 0x6c00880188047 0x34028832f0046 0x142008c025003a 0x84a00bc00d002e))))) (q (q (q (q (w 0x160c00a80370436 0x5c312872904f6 0x3402880110412 0x19b2008c00b003a) (w 0x4430786670106 0x16f41fa400b8016 0x1a2c03380968023 0x9402d86b707a6)) (q (w 0xf431b85830d82 0xce42b780110d72 0x7400586570d8e 0x82005c025001a) (w 0x127c0a8401180a6 0x4c43894015803e 0x74008849f002a 0x16002800b003e))) (q (q (w 0xa008c00d0081 0x1fc0038011115e 0x2c0028393001a 0x161cd80038002) (w 0x2e00081510bf9 0x1d3c01b80650111 0xe404940118006 0x394036800d0326)) (q (w 0x56001805302d6 0x3400285830131 0x7c0088005803a 0x74c01682028023) (w 0x14cc1088425009a 0xd0c197800b0f2e 0x74002849f0022 0x400f802500a2)))) (q (q (q (w 0xb541f582fe800b 0x1844cc834b0216 0x67c3d087a3002a 0x6740c9819b032e) (w 0xc403680070072 0x3400e8005003e 0xe00183950006 0xb2c00140058012)) (q (w 0x261638002800f 0xa005c00f0005 0xb24001400d8026 0x19744948312801f) (w 0xc00480070002 0x225c04686f48023 0x1b8c000835e8027 0xcf4235833f069e))) (q (q (w 0x1974008806b00e2 0x3c00480050006 0xcf444b80fa8023 0x1b8c0478081012a) (w 0x2400680050016 0x560038003001e 0x1b7c233801303cd 0x1400586e3011e)) (q (w 0x3c0038003001a 0x1b8c00a846b068a 0x8da003c0050006 0x11ac10883b10242) (w 0x1c01d82710886 0x4400081ed0dd2 0x14001800f0012 0x28800b001a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h56 h59 h61 h80 h94 h95 h96 h103 h107 h108 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1153 u31 31) u55 55),Z2380,Z3911⟩,⟨(R u103 Z335 103),(R u96 Z1425 96),Z2922,Z3998⟩,⟨(R Z588 u44 44),(R u108 (R u98 Z1840 98) 108),Z3339,Z4130⟩,⟨Z790,(R u98 Z2160 98),Z3762,Z790⟩⟩,⟨⟨(R u1 Z104 1),Z1242,Z2512,Z3932⟩,⟨(R u1 Z411 1),(R u94 Z1479 94),Z2972,(R Z4025 u87 87)⟩,⟨Z638,(R u98 Z1942 98),Z3488,Z4150⟩,⟨(R u82 Z906 82),(R u108 Z2266 108),Z3826,(R u82 Z906 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1283,Z2647,Z3952⟩,⟨Z459,(R u34 (R u1 Z1666 1) 34),(R (R Z3092 u44 44) u59 59),(R Z4045 u117 117)⟩,⟨Z665,(R u56 Z2025 56),Z3578,Z665⟩,⟨Z970,(R (R Z2326 u111 111) u125 125),Z3859,Z970⟩⟩,⟨⟨Z276,(R (R Z1363 u31 31) u59 59),(R u56 Z2756 56),Z3972⟩,⟨Z539,(R u98 (R Z1745 u66 66) 98),(R u63 (R u56 Z3266 56) 63),Z4085⟩,⟨(R Z747 u31 31),Z2096,Z3651,(R Z747 u31 31)⟩,⟨Z1037,Z2356,Z3884,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1185,(R u63 Z2398 63),Z3916⟩,⟨Z353,(R u96 Z1432 96),(R (R Z2938 u59 59) u61 61),(R Z4007 u117 117)⟩,⟨(R Z612 u80 80),(R u103 Z1880 103),Z3408,Z4134⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3773,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1251,(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨(R u1 Z423 1),(R u96 (R u94 Z1529 94) 96),Z2991,(R (R Z4029 u87 87) u117 117)⟩,⟨Z648,(R u98 Z1949 98),Z3536,(R Z4156 u115 115)⟩,⟨(R u82 Z912 82),Z2276,Z3830,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z201 1),(R u18 Z1290 18),(R u56 Z2664 56),(R Z3956 u117 117)⟩,⟨Z486,(R u98 (R u65 Z1692 65) 98),(R (R Z3119 u123 123) u128 128),Z4051⟩,⟨Z678,(R u103 Z2041 103),Z3593,Z678⟩,⟨(R u82 Z997 82),Z2331,Z3864,(R u82 Z997 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1369,Z2799,(R Z3976 u117 117)⟩,⟨(R u107 Z545 107),(R u107 (R u103 Z1790 103) 107),(R u63 (R u56 Z3272 56) 63),(R Z4092 u115 115)⟩,⟨Z761,Z2109,Z3670,Z761⟩,⟨(R (R Z1072 u87 87) u117 117),Z2361,Z3896,(R (R Z1072 u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1192 56),(R Z2458 u44 44),Z3920⟩,⟨Z389,Z1444,(R (R Z2961 u123 123) u125 125),Z4013⟩,⟨Z621,Z1905,Z3437,Z4139⟩,⟨(R u82 (R u65 Z859 65) 82),(R u108 (R u107 Z2254 107) 108),Z3787,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1264,(R u98 (R u82 Z2586 82) 98),Z3941⟩,⟨(R u65 Z437 65),(R u96 (R u94 Z1539 94) 96),Z2998,Z4034⟩,⟨Z654,(R u103 Z1991 103),Z3542,(R Z4161 u117 117)⟩,⟨Z922,(R Z2302 u61 61),Z3835,Z922⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1316 82),Z2707,Z3961⟩,⟨Z512,(R u98 Z1731 98),(R (R Z3199 u30 30) u61 61),Z4057⟩,⟨(R u94 Z707 94),Z2052,Z3613,(R u94 Z707 94)⟩,⟨(R u82 Z1008 82),Z2337,Z3874,(R u82 Z1008 82)⟩⟩,⟨⟨Z308,(R (R Z1390 u95 95) u123 123),(R u56 Z2872 56),(R Z3981 u87 87)⟩,⟨(R u107 Z551 107),(R u34 Z1811 34),Z3321,Z4099⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z2134 34),Z3739,(R (R Z776 u95 95) u111 111)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2365,(R Z3900 u87 87),(R u94 (R u82 Z1113 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1231 u87 87) u120 120),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3924⟩,⟨(R Z403 u80 80),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2966,(R Z4018 u87 87)⟩,⟨Z630,(R u34 Z1922 34),Z3463,(R Z4144 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u108 (R u107 Z2258 107) 108),Z3803,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z175,Z1274,(R (R Z2615 u55 55) u59 59),Z3945⟩,⟨(R u65 Z447 65),(R u94 Z1551 94),Z3016,Z4041⟩,⟨Z659,(R u119 (R u103 Z2000 103) 119),Z3572,Z659⟩,⟨Z936,Z2320,Z3841,Z936⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),(R (R Z2724 u55 55) u61 61),Z3965⟩,⟨Z518,(R u98 Z1737 98),(R (R Z3224 u125 125) u128 128),Z4062⟩,⟨Z725,(R Z2086 u43 43),Z3635,Z725⟩,⟨Z1023,Z2343,Z3880,Z1023⟩⟩,⟨⟨Z328,Z1398,(R u56 (R Z2881 u55 55) 56),Z3985⟩,⟨(R u107 Z557 107),(R u98 Z1829 98),Z3331,Z4125⟩,⟨Z782,(R u98 Z2151 98),Z3758,Z782⟩,⟨Z1130,Z2370,Z3905,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1154 u31 31) u55 55),Z2381,(R Z3912 u115 115)⟩,⟨(R u103 Z341 103),(R u96 Z1426 96),(R (R Z2933 u59 59) u61 61),Z3999⟩,⟨(R Z590 u44 44),Z1852,Z3341,Z4131⟩,⟨Z792,(R u108 (R u107 Z2198 107) 108),Z3763,Z792⟩⟩,⟨⟨(R u65 Z115 65),Z1245,(R (R Z2537 u115 115) u117 117),Z3933⟩,⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),Z2977,(R Z4026 u87 87)⟩,⟨Z645,(R u98 Z1943 98),Z3491,Z4152⟩,⟨(R u82 Z907 82),(R u108 Z2267 108),Z3827,(R u82 Z907 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1285,(R u56 Z2652 56),Z3953⟩,⟨Z472,(R u34 (R u1 Z1668 1) 34),(R Z3093 u59 59),Z4047⟩,⟨Z666,(R u56 Z2028 56),Z3579,Z666⟩,⟨(R u18 Z972 18),(R (R Z2328 u111 111) u125 125),Z3860,(R u18 Z972 18)⟩⟩,⟨⟨Z282,(R (R Z1364 u31 31) u59 59),(R u56 Z2757 56),Z3973⟩,⟨(R u107 Z542 107),Z1746,(R u63 Z3267 63),Z4086⟩,⟨(R Z748 u31 31),(R u107 Z2102 107),Z3661,(R Z748 u31 31)⟩,⟨Z1038,Z2357,Z3885,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u56 Z1186 56),Z2435,Z3917⟩,⟨Z362,(R u96 Z1437 96),Z2948,(R Z4008 u117 117)⟩,⟨Z618,(R u103 Z1882 103),Z3412,(R Z4135 u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u108 (R u107 Z2250 107) 108),Z3774,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1254,(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨(R u1 Z426 1),(R u96 (R u94 Z1530 94) 96),Z2992,(R Z4031 u87 87)⟩,⟨Z651,Z1955,Z3538,(R Z4157 u115 115)⟩,⟨(R u82 Z914 82),Z2281,Z3831,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1297 18),(R u56 Z2665 56),Z3958⟩,⟨Z497,(R u98 (R u65 Z1694 65) 98),Z3177,Z4052⟩,⟨Z693,(R u103 Z2042 103),Z3594,Z693⟩,⟨(R u82 Z998 82),Z2332,Z3866,(R u82 Z998 82)⟩⟩,⟨⟨Z300,Z1370,(R (R Z2802 u117 117) u120 120),Z3978⟩,⟨(R u107 Z547 107),Z1799,Z3317,(R Z4094 u117 117)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2115,Z3697,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1077 18),Z2362,Z3897,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z1198 56),Z2459,Z3921⟩,⟨(R Z400 u80 80),Z1447,(R Z2963 u125 125),Z4014⟩,⟨Z622,(R u34 Z1910 34),Z3452,Z4140⟩,⟨(R u82 (R u65 Z862 65) 82),(R u108 (R u107 Z2255 107) 108),Z3789,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z139,Z1265,(R u98 (R u82 Z2587 82) 98),Z3942⟩,⟨(R u65 Z440 65),(R u96 (R u94 Z1540 94) 96),Z3003,Z4036⟩,⟨Z656,(R u119 (R u103 Z1994 103) 119),Z3543,Z4165⟩,⟨Z924,Z2307,Z3837,Z924⟩⟩,⟨⟨(R u65 Z221 65),(R u94 (R u82 Z1319 82) 94),Z2710,Z3962⟩,⟨Z513,(R u98 Z1732 98),(R (R Z3200 u30 30) u61 61),Z4058⟩,⟨(R u94 Z714 94),Z2055,Z3620,(R u94 Z714 94)⟩,⟨(R u82 Z1009 82),Z2339,Z3875,(R u82 Z1009 82)⟩⟩,⟨⟨Z314,(R (R Z1392 u95 95) u123 123),(R u56 Z2875 56),(R Z3982 u87 87)⟩,⟨(R u107 Z554 107),(R u34 Z1812 34),Z3325,Z4100⟩,⟨Z778,(R u34 Z2135 34),Z3741,Z778⟩,⟨(R u82 Z1114 82),Z2367,Z3901,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1235,Z2488,Z3927⟩,⟨(R Z404 u80 80),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2968,(R Z4020 u87 87)⟩,⟨Z632,(R u98 Z1932 98),Z3464,Z4147⟩,⟨(R u82 Z901 82),(R u108 (R u107 Z2259 107) 108),Z3805,(R u82 Z901 82)⟩⟩,⟨⟨Z184,Z1277,(R (R Z2616 u55 55) u59 59),Z3947⟩,⟨(R u65 Z449 65),(R u96 (R u94 Z1643 94) 96),Z3017,Z4042⟩,⟨Z660,(R u119 (R u103 Z2003 103) 119),Z3574,Z660⟩,⟨Z951,(R (R Z2323 u111 111) u125 125),Z3848,Z951⟩⟩,⟨⟨(R u65 Z238 65),(R u94 (R u82 Z1331 82) 94),(R (R Z2726 u55 55) u61 61),Z3967⟩,⟨Z520,(R u98 Z1739 98),(R u63 Z3235 63),Z4063⟩,⟨Z729,(R u107 Z2091 107),Z3639,Z729⟩,⟨Z1025,Z2344,Z3881,Z1025⟩⟩,⟨⟨(R u103 Z330 103),Z1404,(R u56 (R Z2883 u55 55) 56),Z3986⟩,⟨(R u107 Z558 107),(R u108 (R u98 Z1836 98) 108),Z3333,Z4126⟩,⟨Z784,(R u108 (R u98 Z2154 98) 108),Z3759,Z784⟩,⟨Z1132,Z2377,Z3908,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1155 u31 31) u55 55),(R u63 Z2385 63),(R Z3913 u117 117)⟩,⟨(R u103 Z344 103),(R u96 Z1427 96),(R (R Z2934 u59 59) u61 61),Z4000⟩,⟨(R u108 Z595 108),Z1872,Z3384,Z4132⟩,⟨Z795,(R u108 (R u107 Z2200 107) 108),Z3764,Z795⟩⟩,⟨⟨(R u65 Z116 65),Z1247,(R u34 (R u18 Z2551 18) 34),(R Z3934 u115 115)⟩,⟨(R u1 Z420 1),(R u96 (R u94 Z1527 94) 96),Z2978,(R Z4027 u87 87)⟩,⟨Z646,(R u98 Z1944 98),Z3495,(R (R Z4153 u115 115) u117 117)⟩,⟨(R u82 Z909 82),(R u108 Z2269 108),Z3828,(R u82 Z909 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1286,(R u56 Z2653 56),Z3954⟩,⟨Z478,(R u34 (R u1 Z1669 1) 34),(R (R Z3094 u44 44) u59 59),Z4048⟩,⟨Z669,(R u56 Z2031 56),Z3589,Z669⟩,⟨(R u18 Z983 18),Z2329,Z3861,(R u18 Z983 18)⟩⟩,⟨⟨Z283,(R (R Z1366 u31 31) u59 59),(R u56 Z2767 56),Z3974⟩,⟨Z543,(R (R Z1768 u39 39) u43 43),(R u63 (R u56 Z3269 56) 63),Z4090⟩,⟨(R Z749 u31 31),(R u107 Z2103 107),Z3663,(R Z749 u31 31)⟩,⟨Z1039,Z2358,Z3886,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1188,Z2450,Z3918⟩,⟨Z377,(R u96 Z1438 96),(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨Z619,(R u103 Z1893 103),Z3432,(R Z4136 u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u108 (R u107 Z2252 107) 108),Z3784,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1260,(R u98 (R u82 Z2577 82) 98),Z3939⟩,⟨Z429,(R u94 Z1536 94),Z2995,(R Z4032 u87 87)⟩,⟨Z652,(R u103 Z1985 103),Z3539,(R Z4159 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2299 u61 61),Z3832,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1303 18),(R (R Z2694 u115 115) u120 120),Z3959⟩,⟨(R Z509 u66 66),(R u98 (R u65 Z1695 65) 98),Z3194,Z4055⟩,⟨(R u94 Z703 94),(R u103 Z2044 103),Z3595,(R u94 Z703 94)⟩,⟨(R u82 Z999 82),Z2333,Z3868,(R u82 Z999 82)⟩⟩,⟨⟨Z303,Z1381,(R u56 Z2870 56),Z3979⟩,⟨(R u107 Z548 107),(R u34 Z1800 34),Z3318,Z4097⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2117,Z3733,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1083 18),Z2363,Z3898,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 Z1222 96),(R Z2460 u44 44),(R Z3922 u87 87)⟩,⟨(R Z401 u80 80),Z1464,(R (R Z2964 u123 123) u125 125),Z4016⟩,⟨Z626,(R u34 Z1911 34),Z3460,(R Z4142 u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u108 (R u107 Z2256 107) 108),Z3792,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z172,Z1267,Z2598,(R Z3943 u87 87)⟩,⟨(R u65 Z443 65),(R u96 (R u94 Z1541 94) 96),Z3004,Z4037⟩,⟨Z657,(R u119 (R u103 Z1996 103) 119),Z3560,Z4166⟩,⟨Z934,Z2309,Z3839,Z934⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1323 82),(R (R Z2721 u55 55) u61 61),(R Z3963 u87 87)⟩,⟨Z515,(R u98 Z1735 98),(R (R Z3201 u30 30) u61 61),(R Z4059 u115 115)⟩,⟨(R Z719 u80 80),Z2064,Z3632,(R Z719 u80 80)⟩,⟨(R u82 Z1010 82),Z2341,Z3876,(R u82 Z1010 82)⟩⟩,⟨⟨Z317,(R (R Z1393 u95 95) u123 123),(R u56 Z2878 56),Z3983⟩,⟨Z555,(R u34 Z1815 34),Z3327,Z4102⟩,⟨Z779,(R u108 (R u98 Z2145 98) 108),Z3745,Z779⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2368,Z3902,(R u94 (R u82 Z1119 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1236,Z2499,Z3930⟩,⟨(R Z405 u80 80),(R (R Z1473 u31 31) u61 61),Z2969,(R Z4021 u87 87)⟩,⟨Z634,(R u98 Z1936 98),Z3465,Z4148⟩,⟨(R u82 Z902 82),(R u108 Z2261 108),Z3806,(R u82 Z902 82)⟩⟩,⟨⟨Z186,Z1280,(R (R Z2619 u55 55) u59 59),Z3948⟩,⟨(R u65 Z450 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3071,Z4043⟩,⟨Z663,(R (R u103 Z2006 103) u111 111),Z3575,Z663⟩,⟨(R (R Z965 u87 87) u115 115),(R Z2324 u111 111),Z3854,(R (R Z965 u87 87) u115 115)⟩⟩,⟨⟨(R u65 Z239 65),(R u94 (R u82 Z1332 82) 94),Z2753,Z3968⟩,⟨Z524,(R u98 Z1740 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4064⟩,⟨Z735,(R u107 Z2093 107),Z3641,Z735⟩,⟨Z1027,Z2345,Z3882,Z1027⟩⟩,⟨⟨Z331,Z1414,(R u56 (R Z2884 u55 55) 56),Z3990⟩,⟨Z559,(R u98 Z1838 98),Z3335,(R Z4127 u115 115)⟩,⟨Z786,(R u108 (R u98 Z2157 98) 108),Z3760,Z786⟩,⟨Z1141,Z2378,Z3909,Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1182,(R u63 Z2392 63),Z3915⟩,⟨(R Z347 u87 87),Z1429,(R (R Z2935 u59 59) u61 61),(R Z4006 u115 115)⟩,⟨(R u108 Z611 108),(R Z1874 u39 39),Z3399,Z4133⟩,⟨Z830,(R u108 (R u107 Z2205 107) 108),Z3765,Z830⟩⟩,⟨⟨(R u65 Z118 65),Z1248,(R u34 (R u18 Z2557 18) 34),(R Z3935 u117 117)⟩,⟨(R u1 Z421 1),(R u96 (R u94 Z1528 94) 96),Z2990,(R (R Z4028 u87 87) u115 115)⟩,⟨Z647,(R u98 Z1948 98),Z3496,(R Z4155 u115 115)⟩,⟨(R u82 Z910 82),(R u108 Z2275 108),Z3829,(R u82 Z910 82)⟩⟩,⟨⟨Z194,Z1288,(R u56 Z2654 56),(R Z3955 u115 115)⟩,⟨(R Z484 u2 2),(R u98 (R u65 Z1689 65) 98),(R (R Z3096 u44 44) u59 59),Z4049⟩,⟨Z671,(R u103 Z2039 103),Z3591,Z671⟩,⟨(R u18 Z985 18),Z2330,Z3862,(R u18 Z985 18)⟩⟩,⟨⟨Z288,(R (R Z1367 u31 31) u59 59),(R u56 Z2768 56),(R Z3975 u115 115)⟩,⟨Z544,(R u107 (R u103 Z1777 103) 107),(R u63 Z3270 63),(R Z4091 u115 115)⟩,⟨(R Z750 u31 31),(R u107 Z2106 107),Z3665,(R Z750 u31 31)⟩,⟨Z1043,Z2359,Z3895,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u56 Z1189 56),(R Z2456 u44 44),Z3919⟩,⟨Z385,(R u96 Z1439 96),(R (R Z2960 u123 123) u125 125),Z4012⟩,⟨Z620,(R Z1903 u117 117),Z3434,Z4138⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 (R u107 Z2253 107) 108),Z3786,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1262,(R u98 (R u82 Z2583 82) 98),Z3940⟩,⟨(R u65 Z434 65),(R u96 (R u94 Z1538 94) 96),Z2997,(R Z4033 u87 87)⟩,⟨Z653,(R u119 (R u103 Z1987 103) 119),Z3540,(R Z4160 u117 117)⟩,⟨Z917,(R Z2300 u61 61),Z3833,Z917⟩⟩,⟨⟨(R u1 Z212 1),(R Z1311 u30 30),(R (R Z2696 u115 115) u120 120),Z3960⟩,⟨(R Z510 u66 66),(R u34 (R Z1729 u2 2) 34),(R Z3198 u61 61),Z4056⟩,⟨(R u94 Z705 94),(R u103 Z2046 103),Z3596,(R u94 Z705 94)⟩,⟨(R u82 Z1000 82),Z2335,Z3873,(R u82 Z1000 82)⟩⟩,⟨⟨Z306,(R (R Z1389 u95 95) u123 123),(R u56 Z2871 56),Z3980⟩,⟨Z550,(R u34 Z1802 34),Z3319,Z4098⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 Z2122 34),Z3735,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2364,Z3899,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1225 96),(R Z2461 u44 44),Z3923⟩,⟨Z402,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2965,(R Z4017 u87 87)⟩,⟨Z628,(R u34 Z1916 34),Z3462,(R Z4143 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u108 (R u107 Z2257 107) 108),Z3801,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z174,Z1273,Z2604,Z3944⟩,⟨(R u65 Z446 65),(R u96 (R u94 Z1542 94) 96),Z3015,Z4040⟩,⟨Z658,(R u103 Z1997 103),Z3566,Z4167⟩,⟨Z935,Z2311,Z3840,Z935⟩⟩,⟨⟨(R u65 Z231 65),(R u94 (R u82 Z1325 82) 94),(R (R Z2722 u55 55) u61 61),Z3964⟩,⟨Z517,(R u98 Z1736 98),(R u94 Z3222 94),(R Z4060 u117 117)⟩,⟨Z724,Z2083,Z3633,Z724⟩,⟨Z1021,Z2342,Z3879,Z1021⟩⟩,⟨⟨(R Z322 u39 39),Z1394,(R u56 (R Z2880 u55 55) 56),Z3984⟩,⟨(R u107 Z556 107),(R u108 (R u98 Z1827 98) 108),Z3328,Z4124⟩,⟨Z781,(R u98 Z2148 98),Z3756,Z781⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2369,Z3904,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1239,Z2511,Z3931⟩,⟨Z406,(R u94 Z1478 94),Z2971,(R Z4024 u87 87)⟩,⟨Z637,(R u98 Z1937 98),Z3467,Z4149⟩,⟨(R u82 Z903 82),(R u108 Z2262 108),Z3809,(R u82 Z903 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1282,(R (R Z2620 u55 55) u59 59),Z3951⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1663 1) 34),Z3086,(R Z4044 u115 115)⟩,⟨Z664,Z2011,Z3577,Z664⟩,⟨(R (R Z966 u87 87) u115 115),(R (R Z2325 u111 111) u125 125),Z3858,(R (R Z966 u87 87) u115 115)⟩⟩,⟨⟨Z247,Z1341,(R u56 Z2755 56),Z3971⟩,⟨Z529,(R u98 Z1742 98),(R u63 Z3265 63),Z4084⟩,⟨(R Z745 u31 31),(R u107 Z2094 107),Z3644,(R Z745 u31 31)⟩,⟨Z1032,Z2351,Z3883,Z1032⟩⟩,⟨⟨(R u103 Z333 103),(R u96 Z1421 96),Z2912,Z3992⟩,⟨Z565,(R u108 (R u98 Z1839 98) 108),Z3337,(R Z4128 u117 117)⟩,⟨Z788,(R u108 (R u98 Z2158 98) 108),Z3761,Z788⟩,⟨(R (R Z1151 u31 31) u55 55),Z2379,Z3910,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
