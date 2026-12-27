import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2575554 : Store4 := (node (node (node (node (node (lf 90119) (lf 103916399599773) (lf 3187075) (lf 90119)) (node (lf 31337759301641) (lf 15906480331) (lf 3244381) (lf 31337759301641)) (node (lf 30239724199943) (lf 14832722075) (lf 138548666662936) (lf 30239724199943)) (node (lf 3825639475) (lf 68727060930605) (lf 12483076154) (lf 3825639475))) (node (node (lf 13355835527) (lf 12953526449) (lf 3424537) (lf 13355835527)) (node (lf 12550627467) (lf 7583965201) (lf 3375473) (lf 12550627467)) (node (lf 1400875) (lf 16980386013) (lf 12214255651) (lf 1400875)) (node (lf 35737953558553) (lf 134156727894226) (lf 138551351017536) (lf 35737953558553))) (node (node (lf 13624500363) (lf 1745097) (lf 3359023) (lf 13624500363)) (node (lf 12953297049) (lf 14564368595) (lf 3309947) (lf 12953297049)) (node (lf 12684992683) (lf 123709823844560) (lf 16241680498) (lf 12684992683)) (node (lf 136901614182553) (lf 2039929) (lf 136354475212896) (lf 136901614182553))) (node (node (lf 14161240211) (lf 14564270279) (lf 3506497) (lf 14161240211)) (node (lf 811043) (lf 53332287234073) (lf 85772107743256) (lf 811043)) (node (lf 62126769446953) (lf 1908841) (lf 16912449582) (lf 62126769446953)) (node (lf 103366643761306) (lf 8389566573) (lf 16912449648) (lf 103366643761306)))) (node (node (node (lf 1204359) (lf 139101174472861) (lf 3293443) (lf 1204359)) (node (lf 14563877015) (lf 14832738445) (lf 3473761) (lf 14563877015)) (node (lf 100616656707719) (lf 14765605018) (lf 102265050841116) (lf 100616656707719)) (node (lf 1396146674501828646) (lf 15906480301) (lf 133053390143546) (lf 1396146674501828646))) (node (node (lf 9740205152083657170950) (lf 614467) (lf 3473695) (lf 9740205152083657170950)) (node (lf 51129237069837) (lf 123709085556881) (lf 3506545) (lf 51129237069837)) (node (lf 102815948431499) (lf 16980353229) (lf 12885426211) (lf 102815948431499)) (node (lf 35737953542169) (lf 2007157) (lf 835651) (lf 35737953542169))) (node (node (lf 918828892453707914) (lf 1026937276964864194) (lf 3522863) (lf 918828892453707914)) (node (lf 12953264273) (lf 16443449557) (lf 85771570872336) (lf 12953264273)) (node (lf 166029477404714) (lf 827491) (lf 12214255662) (lf 166029477404714)) (node (lf 4094124083) (lf 1693419988130136120) (lf 1876080) (lf 4094124083))) (node (node (lf 3691192343) (lf 15638143177) (lf 3227973) (lf 3691192343)) (node (lf 1859747) (lf 14564368537) (lf 100065759117336) (lf 1859747)) (node (lf 97318323159184) (lf 128108407095464) (lf 13087719478) (lf 97318323159184)) (node (lf 35738222026781) (lf 8389500989) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 1335435) (lf 1135012671898615964) (lf 3482023) (lf 1335435)) (node (lf 1946378251) (lf 22415016006) (lf 3260771) (lf 1946378251)) (node (lf 3825606697) (lf 68725987057749) (lf 10469810204) (lf 3825606697)) (node (lf 101717107957911) (lf 1657386792527724592) (lf 13087801408) (lf 101717107957911))) (node (node (lf 110512261177481) (lf 1728707) (lf 3227941) (lf 110512261177481)) (node (lf 14832345243) (lf 1745107) (lf 3375481) (lf 14832345243)) (node (lf 837764100167843978) (lf 139103322218701) (lf 1597603) (lf 837764100167843978)) (node (lf 66524816023577) (lf 112434676543674628493180980) (lf 16241279043) (lf 66524816023577))) (node (node (lf 7674638247921714299016) (lf 12027736542807803314182) (lf 3473719) (lf 7674638247921714299016)) (node (lf 105563586494608) (lf 118761350283414) (lf 102264245534736) (lf 105563586494608)) (node (lf 35737416622125) (lf 1876195) (lf 1597486) (lf 35737416622125)) (node (lf 3959840795) (lf 136905574121656) (lf 16912449637) (lf 3959840795))) (node (node (lf 10268893331) (lf 1679563) (lf 3162443) (lf 10268893331)) (node (lf 1417379) (lf 16711885001) (lf 13087473688) (lf 1417379)) (node (lf 92487031319405306755432466) (lf 15906660555) (lf 12214648886) (lf 92487031319405306755432466)) (node (lf 68723839311925) (lf 139104664395965) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 873787397950750854) (lf 175926223011888) (lf 3211529) (lf 873787397950750854)) (node (lf 102814874558603) (lf 7583965261) (lf 3539303) (lf 102814874558603)) (node (lf 15637749927) (lf 68725987057693) (lf 136349911810076) (lf 15637749927)) (node (lf 100617260679318) (lf 7852679219) (lf 12885737536) (lf 100617260679318))) (node (node (lf 10403029131) (lf 1646787) (lf 3162407) (lf 10403029131)) (node (lf 2342938) (lf 16309182611) (lf 3539321) (lf 2342938)) (node (lf 7315234859) (lf 1585320401323098192) (lf 1335398) (lf 7315234859)) (node (lf 101717107875993) (lf 1135043461982863588) (lf 15369764960) (lf 101717107875993))) (node (node (lf 10403111059) (lf 7047159881) (lf 3350935) (lf 10403111059)) (node (lf 1335331) (lf 1777753) (lf 9664512016) (lf 1335331)) (node (lf 35737416622097) (lf 1612345848116297798) (lf 835630) (lf 35737416622097)) (node (lf 103916399583387) (lf 1024059) (lf 16643981414) (lf 103916399583387))) (node (node (lf 12282159251) (lf 7315529805) (lf 3440975) (lf 12282159251)) (node (lf 125355869667490) (lf 136904298930377) (lf 10201382936) (lf 125355869667490)) (node (lf 133603213598867) (lf 1663147) (lf 138550679928886) (lf 133603213598867)) (node (lf 95509714816837451367415836) (lf 139104597278908) (lf 95509714816837451367415836) (lf 95509714816837451367415836))))) (node (node (node (node (lf 155659) (lf 139100906021037) (lf 3195139) (lf 155659)) (node (lf 48929945346057) (lf 14832771277) (lf 3318163) (lf 48929945346057)) (node (lf 56628540203047) (lf 14161633435) (lf 10940022812) (lf 56628540203047)) (node (lf 4094107701) (lf 13429788191944442740780) (lf 15369453626) (lf 4094107701))) (node (node (lf 11208417415) (lf 106115490054320) (lf 3244315) (lf 11208417415)) (node (lf 837755303000948874) (lf 62128917192781) (lf 3441009) (lf 837755303000948874)) (node (lf 32438747504683) (lf 15101304989) (lf 12215148598) (lf 32438747504683)) (node (lf 66524816023607) (lf 134156727894194) (lf 15033983072) (lf 66524816023607))) (node (node (lf 15944059559947) (lf 1876169) (lf 3440943) (lf 15944059559947)) (node (lf 15100780697) (lf 14832804051) (lf 3342715) (lf 15100780697)) (node (lf 15906250925) (lf 1859683) (lf 16644333688) (lf 15906250925)) (node (lf 864792845495894168) (lf 66527500640313) (lf 138553498501216) (lf 864792845495894168))) (node (node (lf 14161436819) (lf 15638012103) (lf 3522881) (lf 14161436819)) (node (lf 1368227) (lf 66526963769369) (lf 10200834072) (lf 1368227)) (node (lf 62126769446929) (lf 66528037642343) (lf 102266795671606) (lf 62126769446929)) (node (lf 846779546229620890) (lf 8389566557) (lf 136355683172466) (lf 846779546229620890)))) (node (node (node (lf 1335431) (lf 139100905906333) (lf 3326211) (lf 1335431)) (node (lf 7969822186296669536392) (lf 15906480269) (lf 3490145) (lf 7969822186296669536392)) (node (lf 92370185240710) (lf 120960373571738) (lf 105563585773596) (lf 92370185240710)) (node (lf 1396146674501828630) (lf 1135037413527748780) (lf 136351925076026) (lf 1396146674501828630))) (node (node (lf 84122371432583) (lf 811075) (lf 3490079) (lf 84122371432583)) (node (lf 51131384569883) (lf 123709085524113) (lf 3539313) (lf 51131384569883)) (node (lf 12550774955) (lf 14832738461) (lf 12886237248) (lf 12550774955)) (node (lf 66524816023605) (lf 66528306159669) (lf 1597542) (lf 66524816023605))) (node (node (lf 1225005488064790536) (lf 1630279) (lf 3277107) (lf 1225005488064790536)) (node (lf 15100747921) (lf 16443482325) (lf 10939924496) (lf 15100747921)) (node (lf 166029477404710) (lf 860261) (lf 12482723886) (lf 166029477404710)) (node (lf 4094124075) (lf 1693419987324829752) (lf 16241279077) (lf 4094124075))) (node (node (lf 3691175955) (lf 1663051) (lf 3293509) (lf 3691175955)) (node (lf 368681) (lf 15101272265) (lf 102264782405656) (lf 368681)) (node (lf 1466419) (lf 1941731) (lf 123157516910646) (lf 1466419)) (node (lf 68723839311931) (lf 8389369917) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 1597579) (lf 1581121) (lf 3514795) (lf 1597579)) (node (lf 3959660571) (lf 22414966854) (lf 3359079) (lf 3959660571)) (node (lf 11879653543) (lf 53332555767837) (lf 10469818396) (lf 11879653543)) (node (lf 101167352135846) (lf 1657386792259289136) (lf 123158187999296) (lf 101167352135846))) (node (node (lf 900812294652502150) (lf 1859779) (lf 3260709) (lf 900812294652502150)) (node (lf 19193348118) (lf 1990867) (lf 3424633) (lf 19193348118)) (node (lf 3288703019) (lf 139103053717661) (lf 15033720928) (lf 3288703019)) (node (lf 106115288719529) (lf 139104933028083) (lf 16241942642) (lf 106115288719529))) (node (node (lf 1204243) (lf 13490512007) (lf 3506487) (lf 1204243)) (node (lf 123155772539024) (lf 14497235094) (lf 105562780467216) (lf 123155772539024)) (node (lf 62125695688749) (lf 1908965) (lf 15033172014) (lf 62125695688749)) (node (lf 3959775259) (lf 136905573990584) (lf 16913309820) (lf 3959775259))) (node (node (lf 100615582834823) (lf 1663115) (lf 3244363) (lf 100615582834823)) (node (lf 1417385) (lf 14564270233) (lf 123155503644696) (lf 1417385)) (node (lf 102816619585683) (lf 15906463915) (lf 12214730806) (lf 102816619585683)) (node (lf 35738221912093) (lf 139104127525053) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 2617434119) (lf 175926222979120) (lf 3457297) (lf 2617434119)) (node (lf 10537361547) (lf 6510223433) (lf 3244397) (lf 10537361547)) (node (lf 12416589993) (lf 12839492372788570325020) (lf 138548935098396) (lf 12416589993)) (node (lf 1515577) (lf 7718330419) (lf 12885819456) (lf 1515577))) (node (node (lf 10403045515) (lf 1679555) (lf 3162411) (lf 10403045515)) (node (lf 2342934) (lf 1744981) (lf 3187075) (lf 2342934)) (node (lf 7315267629) (lf 193520556802136) (lf 917539) (lf 7315267629)) (node (lf 136901614297257) (lf 1117027414004498644) (lf 15033221216) (lf 136901614297257))) (node (node (lf 12013723795) (lf 5973286921) (lf 3375425) (lf 12013723795)) (node (lf 319523) (lf 66526963769429) (lf 9664593936) (lf 319523)) (node (lf 62126769446959) (lf 1612345848116297766) (lf 917550) (lf 62126769446959)) (node (lf 102816351084699) (lf 942139) (lf 16912449638) (lf 102816351084699))) (node (node (lf 12282159239) (lf 7315628109) (lf 3457359) (lf 12282159239)) (node (lf 1368103) (lf 9150593986187708924056) (lf 10201464856) (lf 1368103)) (node (lf 837769598262853778) (lf 15235375275) (lf 105565599039546) (lf 837769598262853778)) (node (lf 106115557187757) (lf 139104060407996) (lf 106115557187757) (lf 106115557187757))))) (node (node (node (node (lf 9518817198302440800262) (lf 139100906021021) (lf 3227907) (lf 9518817198302440800262)) (node (lf 48932092846089) (lf 15906513101) (lf 3375457) (lf 48932092846089)) (node (lf 56628003266567) (lf 14765670602) (lf 10469359644) (lf 56628003266567)) (node (lf 7852204085) (lf 16980484301) (lf 12483084346) (lf 7852204085))) (node (node (lf 13355901063) (lf 1597507) (lf 3359007) (lf 13355901063)) (node (lf 1286173) (lf 62128917192777) (lf 3457393) (lf 1286173)) (node (lf 32438747488267) (lf 16980353237) (lf 12482723875) (lf 32438747488267)) (node (lf 31339772715033) (lf 134156727763122) (lf 1597541) (lf 31339772715033))) (node (node (lf 24740957921293) (lf 1745101) (lf 3457327) (lf 24740957921293)) (node (lf 15100780689) (lf 16443416787) (lf 3383707) (lf 15100780689)) (node (lf 15906349229) (lf 13060808269526108487714) (lf 16912449571) (lf 15906349229)) (node (lf 1116998273120665752) (lf 1693419988130267224) (lf 835685) (lf 1116998273120665752))) (node (node (lf 116558702747794) (lf 14564335817) (lf 3547567) (lf 116558702747794)) (node (lf 1400995) (lf 15101272277) (lf 10939990040) (lf 1400995)) (node (lf 106114751766673) (lf 62129454243881) (lf 105565330604086) (lf 106114751766673)) (node (lf 102816283967642) (lf 8389566525) (lf 138554706460786) (lf 102816283967642)))) (node (node (node (lf 1597575) (lf 864795044787617948) (lf 3350935) (lf 1597575)) (node (lf 1269787) (lf 183623811153990) (lf 3514795) (lf 1269787)) (node (lf 1384489) (lf 14094516378) (lf 13087506460) (lf 1384489)) (node (lf 1396146674501730326) (lf 1657386792527921232) (lf 138550948364346) (lf 1396146674501730326))) (node (node (lf 92918464454791) (lf 1630403) (lf 3522847) (lf 92918464454791)) (node (lf 51131384569877) (lf 123159329734856) (lf 3342709) (lf 51131384569877)) (node (lf 11611234443) (lf 16980353181) (lf 1597475) (lf 11611234443)) (node (lf 35737953443865) (lf 68727597867093) (lf 917571) (lf 35737953443865))) (node (node (lf 1225023082331250700) (lf 6912811079) (lf 3359031) (lf 1225023082331250700)) (node (lf 15101075609) (lf 14564352151) (lf 9664053264) (lf 15101075609)) (node (lf 166029410254886) (lf 893029) (lf 12885426222) (lf 166029410254886)) (node (lf 4094124059) (lf 136905641238713) (lf 16242221170) (lf 4094124059))) (node (node (lf 3691175943) (lf 5167996939) (lf 3342661) (lf 3691175943)) (node (lf 10773348927599370633250) (lf 16711950553) (lf 105563317338136) (lf 10773348927599370633250)) (node (lf 32439284441139) (lf 1941707) (lf 12214640694) (lf 32439284441139)) (node (lf 68723570860061) (lf 139104664527069) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 1335443) (lf 35738222010417) (lf 3547567) (lf 1335443)) (node (lf 10404224881745549475850) (lf 1712209) (lf 3424615) (lf 10404224881745549475850)) (node (lf 12416524455) (lf 68725987057741) (lf 10469900316) (lf 12416524455)) (node (lf 101167352135830) (lf 1990771) (lf 12885729344) (lf 101167352135830))) (node (node (lf 2885902347) (lf 696397) (lf 3309861) (lf 2885902347)) (node (lf 19193348118) (lf 1728659) (lf 3449251) (lf 19193348118)) (node (lf 4094009387) (lf 9298167940976408625308) (lf 1335397) (lf 4094009387)) (node (lf 106115288719513) (lf 139104664576213) (lf 16644595832) (lf 106115288719513))) (node (node (lf 1812127763) (lf 109964519030918) (lf 3522871) (lf 1812127763)) (node (lf 123158188490904) (lf 14497136790) (lf 13087408144) (lf 123158188490904)) (node (lf 35737416622121) (lf 1941733) (lf 827438) (lf 35737416622121)) (node (lf 103916399648939) (lf 136904768684216) (lf 917606) (lf 103916399648939))) (node (node (lf 10268893319) (lf 1679437) (lf 3342667) (lf 10268893319)) (node (lf 1876137) (lf 16711884953) (lf 10201374744) (lf 1876137)) (node (lf 133603213631667) (lf 1859787) (lf 133053121708086) (lf 133603213631667)) (node (lf 68723839311917) (lf 139104597410012) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 13355786375) (lf 12953559225) (lf 3490065) (lf 13355786375)) (node (lf 12550643867) (lf 7584096337) (lf 3342701) (lf 12550643867)) (node (lf 15637815465) (lf 15101305045) (lf 376867) (lf 15637815465)) (node (lf 35737953558581) (lf 134706483716275) (lf 133053792796736) (lf 35737953558581))) (node (node (lf 11476885643) (lf 1745091) (lf 3244331) (lf 11476885643)) (node (lf 19193348118) (lf 6241853525) (lf 3219847) (lf 19193348118)) (node (lf 7315365933) (lf 193520556802128) (lf 1335408) (lf 7315365933)) (node (lf 136902151184553) (lf 1135041812513980628) (lf 15033303136) (lf 136902151184553))) (node (node (lf 14161207443) (lf 7047028745) (lf 3440961) (lf 14161207443)) (node (lf 352291) (lf 53332287332377) (lf 133050571571216) (lf 352291)) (node (lf 62125695688721) (lf 1612345848116068390) (lf 16241279022) (lf 62125695688721)) (node (lf 103366643826858) (lf 207816020082746) (lf 16241279088) (lf 103366643826858))) (node (node (lf 819738705199775878) (lf 14027432139) (lf 3490127) (lf 819738705199775878)) (node (lf 30239724216359) (lf 14832787659) (lf 133051108442136) (lf 30239724216359)) (node (lf 1089971177395601554) (lf 129757540335786) (lf 13087752250) (lf 1089971177395601554)) (node (lf 106115557187741) (lf 1139544861982818492) (lf 106115557187741) (lf 106115557187741))))) (node (node (node (node (lf 1138823) (lf 139101174472877) (lf 3285391) (lf 1138823)) (node (lf 10330573028832560988180) (lf 15906611405) (lf 3440993) (lf 10330573028832560988180)) (node (lf 88858040197222780681601030) (lf 14765670554) (lf 100066027552796) (lf 88858040197222780681601030)) (node (lf 7852236853) (lf 16980484269) (lf 12483166266) (lf 7852236853))) (node (node (lf 13356032135) (lf 581699) (lf 3440927) (lf 13356032135)) (node (lf 33537051025421) (lf 62128917192721) (lf 3482023) (lf 33537051025421)) (node (lf 10994520700901422022666) (lf 14832803997) (lf 12483584058) (lf 10994520700901422022666)) (node (lf 66524279136281) (lf 133605831098546) (lf 1876163) (lf 66524279136281))) (node (node (lf 95117487743115) (lf 1876181) (lf 3506479) (lf 95117487743115)) (node (lf 15101075613) (lf 14832836821) (lf 83572547584016) (lf 15101075613)) (node (lf 1360113478899417126) (lf 1089996469384528034) (lf 16912769148) (lf 1360113478899417126)) (node (lf 1531963) (lf 1693419988130267192) (lf 917605) (lf 1531963))) (node (node (lf 1237015) (lf 15638077641) (lf 3178821) (lf 1237015)) (node (lf 1466531) (lf 16711885013) (lf 10200924184) (lf 1466531)) (node (lf 106114751733905) (lf 136904835670185) (lf 12214362166) (lf 106114751733905)) (node (lf 1548349) (lf 8389501021) (lf 138555109113976) (lf 1548349)))) (node (node (node (lf 1204363) (lf 1135011022429847708) (lf 3449251) (lf 1204363)) (node (lf 1946378259) (lf 22415016010) (lf 3539297) (lf 1946378259)) (node (lf 3825541159) (lf 1810525) (lf 123155772080156) (lf 3825541159)) (node (lf 1396146124410372118) (lf 1657386792527921200) (lf 12885450816) (lf 1396146124410372118))) (node (node (lf 92919001391241) (lf 1663171) (lf 3178789) (lf 92919001391241)) (node (lf 12684861595) (lf 114912656949392) (lf 3252619) (lf 12684861595)) (node (lf 12550758539) (lf 139103322218709) (lf 1335363) (lf 12550758539)) (node (lf 66524816023593) (lf 68727597867061) (lf 1597552) (lf 66524816023593))) (node (node (lf 1225023082331250696) (lf 6912794631) (lf 3424567) (lf 1225023082331250696)) (node (lf 15101075601) (lf 14497235142) (lf 100065222246416) (lf 15101075601)) (node (lf 1450033) (lf 958565) (lf 548910) (lf 1450033)) (node (lf 3959840811) (lf 136905574121688) (lf 16644874360) (lf 3959840811))) (node (node (lf 100615582834835) (lf 1486229663507824650) (lf 3162439) (lf 100615582834835)) (node (lf 1384611) (lf 15101272217) (lf 10201096216) (lf 1384611)) (node (lf 32439284424723) (lf 1941675) (lf 15369420854) (lf 32439284424723)) (node (lf 35738221977629) (lf 139104664527037) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1597587) (lf 175926223011896) (lf 3383707) (lf 1597587)) (node (lf 10537361555) (lf 6510223437) (lf 3506535) (lf 10537361555)) (node (lf 11342766217) (lf 53332555702301) (lf 133051376877596) (lf 11342766217)) (node (lf 101167352037526) (lf 7852679267) (lf 15369502784) (lf 101167352037526))) (node (node (lf 5033517067) (lf 11953940565911115726914) (lf 3326245) (lf 5033517067)) (node (lf 19193348118) (lf 16309182611) (lf 3506553) (lf 19193348118)) (node (lf 3020251149) (lf 1843297) (lf 835619) (lf 3020251149)) (node (lf 136902151184567) (lf 139104933028053) (lf 16913031292) (lf 136902151184567))) (node (node (lf 12013707411) (lf 1646665) (lf 3277117) (lf 12013707411)) (node (lf 123158188490896) (lf 14094483606) (lf 123154966773776) (lf 123158188490896)) (node (lf 62125695688745) (lf 2007269) (lf 1876014) (lf 62125695688745)) (node (lf 103916399648923) (lf 1024115) (lf 16241279078) (lf 103916399648923))) (node (node (lf 12282175639) (lf 6241755211) (lf 3359055) (lf 12282175639)) (node (lf 1876141) (lf 136904298930389) (lf 15369175064) (lf 1876141)) (node (lf 133602945163411) (lf 1859755) (lf 136351656640566) (lf 133602945163411)) (node (lf 68723839311901) (lf 139104597409980) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 10134610055) (lf 12953559217) (lf 3522833) (lf 10134610055)) (node (lf 12550627475) (lf 6510223377) (lf 3285391) (lf 12550627475)) (node (lf 15637881001) (lf 15101305037) (lf 1335342) (lf 15637881001)) (node (lf 31339772813337) (lf 134706483585203) (lf 136352327729216) (lf 31339772813337))) (node (node (lf 13624369291) (lf 1679561) (lf 3309867) (lf 13624369291)) (node (lf 10537345169) (lf 7852499029) (lf 3277179) (lf 10537345169)) (node (lf 11879686315) (lf 193520556769360) (lf 16241279011) (lf 11879686315)) (node (lf 136902151184537) (lf 1135043461982748884) (lf 133055940280416) (lf 136902151184537))) (node (node (lf 12013756563) (lf 14027399367) (lf 3473729) (lf 12013756563)) (node (lf 417827) (lf 66526963769417) (lf 138548129792016) (lf 417827)) (node (lf 62126769446957) (lf 1612345298024710182) (lf 16643981358) (lf 62126769446957)) (node (lf 103366643826842) (lf 2072701) (lf 16643981424) (lf 103366643826842))) (node (node (lf 1253401) (lf 14832738507) (lf 3539279) (lf 1253401)) (node (lf 56628003282983) (lf 14832787611) (lf 136349643374616) (lf 56628003282983)) (node (lf 1089973376418857106) (lf 1941613) (lf 123157785346106) (lf 1089973376418857106)) (node (lf 139101174472891) (lf 3162371) (lf 139101174472891) (lf 139101174472891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154a2f4c2b3059d 0xe0a2f5c4d702ba 0x58c2a645ed869a 0x56c26945ef82ba) (w 0xa322f7c5ef099a 0x131424945f1853a 0x109626284248927 0x17d605b85f388b6)) (q (w 0x17022fbc4b50885 0x13e22fcc5bb06c6 0x131422d45fb85c6 0x16f417184fa8bfb) (w 0x1640ef45ff8bbe 0x180e20a84628c03 0x17ee2ec85fb0b75 0x10ac10d841308c1))) (q (q (w 0x181e04681de8c0b 0x1174304c4b50965 0x128a306c3c70c17 0x922307c4b3096a) (w 0x1314220461185e6 0x12cc25a84868c27 0xf1230ac33f0967 0x1094242461786c6)) (q (w 0xcfc30dc0bb0c33 0x187e30c833e8c3b 0x17f42204621816e 0x188e15983048bfb) (w 0x2e4312c4150859 0x126e257849a8c4f 0x18a607683830862 0x8dc1c1849b08d1)))) (q (q (q (w 0x1076246841c8707 0x40c0a3449b8952 0x18b60ba81dc8c57 0x10a2317c15b0435) (w 0x1452318c445094e 0xa9c19f463383d2 0x18de03a82d48c6b 0x86c19f83c30725)) (q (w 0xf0e22d84850942 0x18e607381790031 0x18ee12f826505a9 0x18f61e5860f071d) (w 0x181a31fc6310171 0x10a410b80b903ce 0x111420b841108b6 0x1a405d44178882))) (q (q (w 0x1044222814a8883 0x2ec320c4290c0f 0x191617a83d48c87 0x2ea323c3b30749) (w 0x192610c85f38be6 0x192e2d081fd0b19 0x192c10482050af5 0x1936246848a8c97)) (q (w 0x129c23d464f88c2 0x11f6246847c8ca3 0xcf2207c40f089d 0x62329c0b50c32) (w 0x15f429380970136 0x16dc00c4655813a 0x14ac00c46578a8e 0x168c00c452b8b22))))) (q (q (q (q (w 0x149c00c45338a66 0xcbc12445278afa 0xba4308432f8662 0xcc6327821885d3) (w 0x117a308c4110889 0x5c05146078c0e 0x8c418246598026 0x1314226465b845e)) (q (w 0x197630583c8889b 0x114a32fc44d08b5 0x10ac0c684538826 0xd541ab83f48cc3) (w 0x199620784268cc7 0x199e1c984150955 0x114c0c7446388c6 0x148c00c44538856))) (q (q (w 0x105422445238ad2 0x19a61948248882b 0x1702209c4130855 0x10ae2b585930346) (w 0x10cc0b884070895 0x101e233823682e3 0x112e1aa835707ed 0x119e2e9854701f1)) (q (w 0x1036076840d086d 0x78221bc3b307a5 0x4fc0ee45478142 0xe8a335c1fb0446) (w 0x19be1a8866d86ae 0x1212338c1ff03bd 0xb4a339c14b0c26 0x39c0cc4675856a)))) (q (q (q (w 0x8c416b467781c6 0xecc1d14679845a 0x19f630382188cf7 0x121423bc4c508ed) (w 0x19fe33280b2898b 0x10a2340c3b3079d 0x190405946838ca2 0x113e2fb844e8167)) (q (w 0x111420884290175 0x11e625a8478888b 0x7ae0f581e90a35 0x17de2c281e90a25) (w 0x190628b81e90b11 0x2ea1aec36306b9 0x154400c46858c0a 0x19dc00c451f8a3e))) (q (q (w 0xd5c1d046778cf2 0x38c085468786a2 0xd4c1ab83d08217 0x1bc0b981948d13) (w 0x1a3620884a48d17 0x56410d468f8726 0x113e227814c8d23 0x1421784bb07fd)) (q (w 0xb8c1e4469381da 0x5242fe82188d2b 0x10041ff80048d2f 0x6840d184fe87ff) (w 0x1a660d1854c8803 0x1a5234dc1a70791 0x40c1af4695834e 0x3a41a8834686bf)))))) (q (q (q (q (q (w 0xa9c0ae8392868f 0x1a7e1b183ca8d3b 0x86c252841108bd 0xc9433444118722) (w 0xc32350c3050cd3 0xeea351c09f056a 0x197c0c546a58592 0x19fc0c5465f842e)) (q (w 0xb4233fc1a700d2 0x1a9e00b82e900e2 0xfd2354c09f060d 0xdfc1fd46ab8776) (w 0x1abe16583fa8d5b 0x1ac611782310619 0xfe2238c4bb08e1 0x56426d46b383fe))) (q (q (w 0x1ade0ad86b58ab6 0x167a35ac5ef0d69 0xacc18646b9834e 0x1af625a84948d77) (w 0x92235fc31f0611 0xc7c18246c1863e 0x7b60f6850a863f 0x1b0e011802705ad)) (q (w 0xc1a362c2c70491 0xbac12446c784fe 0x65c2b246c985ca 0xc1a365c19b034e) (w 0x922366c249058e 0x3cc0e246cf85f2 0x1b461de83ce838b 0xf52369c31d0d81)))) (q (q (q (w 0xda236ac19b06c2 0x1b5e1e783d3023e 0x52236cc2730619 0x199c22446db8c22) (w 0x199e08a810a8893 0x1b7e0cc86dd832a 0x139627884e50031 0x1a4a370c40f0315)) (q (w 0xefa0b6c16d02de 0x3bc00c416f87e2 0xf3c1ab86d081df 0x1b8e0ba81988da3) (w 0xf3a372c17503c9 0xcc419d46e786ce 0x1ba624684a88663 0xb4a375c6e30a91))) (q (q (w 0x9c418446ed8566 0xba431b46ef8652 0x1bc619083f88c6f 0x47e1e7811f07a5) (w 0x1bce16b826105a5 0x17720b8c17101d9 0xcea37ac3db0566 0x23418780b70c32)) (q (w 0x1bde15986bb060a 0x28a363c6c70619 0xe9a37cc05f03ae 0x199405d46fb82ea) (w 0x7dc10b46658316 0x1bfe1cf83ba8dfb 0x79232ec65d042d 0xbdc367470186f6))))) (q (q (q (q (w 0x187e30f80b885ef 0x24c05b46cf853e 0xb8c30a83ca8e07 0x1ba4245461586c6) (w 0xcfc262828c8dd3 0x1c1e0b5818a8e0b 0xcfa384c12f0dc9 0x6e40cb470b8536)) (q (w 0x1ba41c6470d8212 0x11b411b470f8676 0x123c30186fc88db 0x115623284548e23) (w 0x1c4e167802505a5 0xb3a388c7110675 0xcf238ac71304aa 0x186405c4717853a))) (q (q (w 0x1c6e14e83908e33 0x42a38ec2ed0681 0x1c7e0c981950046 0x1c8614382810609) (w 0xcfa391c2a70679 0xe3425284a70912 0x1c961b18358894b 0x8da393c05d0329)) (q (w 0x121419d446988d2 0x1cae1d983f48e53 0x95416b80670ded 0x1cb62a8871505b2) (w 0x1bdc03380690dd5 0x1cb41ec86c30a96 0x139c2a8871505b2 0x15842a8871505ea)))) (q (q (q (w 0x92413883050cd2 0x1c52375c5570aa2 0x1544375855305da 0xc7e138831e8dd7) (w 0x8da37bc11906d1 0x120c126823788d6 0x3b41a1843506b2 0xeb41d781110742)) (q (w 0x185c1e583930752 0x123425b84970952 0x1c3c19c83810916 0xc121acc29d06c6) (w 0xd64187838184e2 0x153c2a9871505b2 0x9d42ac85550a3a 0x156c2ab85510492))) (q (q (w 0xe8213ac6eb0abe 0x1b0c0cb4359877e 0x92418f8274875b 0x85a13ac5570aa2) (w 0x9c435043af8362 0x154412482750ac2 0x4ec1c142758aae 0xce425983c488d7)) (q (w 0xfec1fb830f0752 0xb4c03884e68917 0x2ea246c2d905c6 0x10b62328067085a) (w 0xa3c254c4c50679 0x1bae135829f096f 0x11ec25384290171 0x234396c29108f7))))))) (q (q (q (q (q (q (w 0x1cc616383048e5f 0xcf2399c0a10619 0x154438a4735861e 0x1ce613a82c90e6f) (w 0xe8439dc3750609 0x1cdc39c8275058e 0x1cde0d8861484eb 0x1c962ac87250ab5)) (q (w 0x17c423cc4790929 0x77a24ac55b0e4a 0xcbc1fa473983fa 0x1cfe13882488e7b) (w 0x86a3a0c2b304e9 0x6dc1e947438342 0xd1e11983468e8b 0x5fa02bc05700c9))) (q (q (w 0xd5c1dd406581ce 0xeee1ab83bc82ff 0x4c20bec0e702f9 0x8b412a413181ca) (w 0xee61ab83b884ab 0xefa0bdc0e702f5 0xd4c1b443bd86ae 0xe2e1aa838a86d3)) (q (w 0x1a921dfc2130d69 0xd5c37f46a586ae 0x5be165816e8d6b 0x9421a7c34f0761) (w 0x8a41374251844e 0x49e06e812684df 0xd12083c0db020d 0x1cc38640e181c2)))) (q (q (q (w 0xec60d886ca868b 0x12204c4090009 0x100c002440b8816 0x1620280048807) (w 0x3b2202c42f01d9 0x10cc076442f8862 0x3b621a80ec8863 0xf72219c4bf07b9)) (q (w 0x130c1ee44358982 0x108625a842087bb 0x107a20dc4a70835 0x12ec237441f88ca) (w 0x10e625d843888cb 0x100a21dc4bb0875 0x12bc0024403897a 0x10be257842e800b))) (q (q (w 0x1242234c4af08d1 0x127c218446f893e 0x102624184088863 0x102a11bc483046d) (w 0x38c00c440b88b2 0x3a6074801881c7 0x6206cc0d90031 0x39c00c40e581ca)) (q (w 0x3c6078801881cf 0x6222cc52f0031 0x14e400c44838a6a 0x127e2a080188923) (w 0x62253c53d0031 0x150c00c44af8a06 0x662658018896b 0x3e2005c00b01f1))))) (q (q (q (q (w 0x5407c40118022 0x3e629880f8802b 0x3861a4822b01c1 0x5ba1a4c2c50d69) (w 0x8cc074416f86ae 0x36629680d881d3 0x120a112c22508b1 0x169c07c44598b4a)) (q (w 0x120e2d5849081f3 0x129a248c5b3093d 0x1434257449f8b5e 0x12be2da84b4894f) (w 0x39a00cc4d50031 0x85a25ac0110016 0x17436f44bb83d2 0xb141d344bd8012))) (q (q (w 0x11ec14944bf8746 0x7d60fa840c8983 0xf2a261c68d0721 0x147a265c21b0c16) (w 0x135600880150016 0xfea23dc47b051d 0x44c0c9450383fe 0x14b6125828c8a1b)) (q (w 0x15442ab831d0491 0x155c0de84d4863b 0x14c616283f88a5f 0xb52296c52d059d) (w 0xdfc1c6453580ce 0x1c4c02c851e8a73 0xc1c01f853d85a6 0x150e1588541860a)))) (q (q (q (w 0xc742a885570492 0x16961eb855c863b 0x155c12482e50639 0x1d428f431d8aa2) (w 0x23418445a78d4e 0x1a9e1db83f48c17 0x12f2231c4630435 0x8416b44bd80c6)) (q (w 0x1b2e0bf83f48d6b 0xd3a26ac55709a9 0xd3e1e283cb030a 0x1bfe23484810635) (w 0x11aa386c29d067d 0xd8c1c6839304f6 0x153c2aa855b08d7 0xacc2a047478abe))) (q (q (w 0x1aec04d83348a83 0x85c327833a8e93 0x8fc12087488e97 0x1d26159827504e6) (w 0xb423a6c1410261 0x26c35d45a78b4e 0x1d4603b86ec8e9f 0x152c36cc0a10db1)) (q (w 0x9cc184475387b6 0x15c04547558142 0x1d6631280ba8eaf 0x2e23adc1ff03c1) (w 0x2740ef475d811a 0xe9419a816f0ebf 0x9d40ba823f0482 0x5be2b083d90a96)))))) (q (q (q (q (q (w 0xb5a3b0c3190675 0x18843b1c24b00ce 0xc14046826b0e0a 0xdfc2524765860e) (w 0x15641b1829d0d96 0x1d94158855f0ab6 0xf5c2b0855b053a 0x1d1c19e44a58aba)) (q (w 0x194423b84890942 0x1d4168824b051a 0x27c13585590a3e 0x156c14e8307060a) (w 0x5f40f2428d8eaa 0x1d9e12982d48e8f 0x155c2a883850492 0x147c16c83d70ac2))) (q (q (w 0x15741ed854b0eaa 0xac428f80750d56 0xb8c273828d056a 0x129416c82df05b6) (w 0xf6c2b0854b0eaa 0x157c2ab855d07ae 0x129614e855a851b 0xacc2a082d90eca)) (q (w 0x8d41a7428d851a 0x103424e84ad0bda 0xf2c09d8111030a 0x1a3430483930c2e) (w 0xce43878489090e 0x24c329418586c6 0x61416c82d300ce 0x1564282855b053a)))) (q (q (q (w 0x15742b082b3065a 0x14742aa83db07b2 0x1a640834235861e 0x1014245843903fe) (w 0x4ec1bf8111049e 0xe341e5872506b6 0xd8c1cb83ab0726 0x14742aa85590c2e)) (q (w 0x156c14e83d70ac2 0x121c249868d0c12 0x41e19c84850912 0x169a088c55b053a) (w 0x12a42f8413b8aae 0x147c04f830d04d6 0x139c09d824b04a6 0x1d4c08882d905c6))) (q (q (w 0x41a088c55b053a 0x156c14e855d061e 0x4ee22a8706820f 0xdf409786370a3d) (w 0xd1c1b1838d06fe 0x1a342ab85510ab2 0x93e187833d0912 0x4bc1b1853906f9)) (q (w 0x94c28f8559068e 0xcf4244868d049e 0xbf408382e309ce 0x156c14e8111056a) (w 0xf5c2b086690652 0xc3c2ab85510aba 0x157c14682350a96 0x94c31c81e4820f))))) (q (q (q (q (w 0x15240d3818a8223 0x18520c5c16b02ea 0xb3c17984e7034e 0x1aec13584950496) (w 0xd6419a8343013a 0x9d411f82410ab2 0x157c2ab816f0a92 0x156c14e82b3066e)) (q (w 0xea430b855882df 0x1154304818b074a 0xce4273848f090e 0xb5c16c82f300ce) (w 0x62e14e830f059e 0xa7428e85550309 0x1aea0c2c55b0ab2 0x147c050824f84e6))) (q (q (w 0x62c1298185091a 0x156c0b783df0cd2 0x152c08383950566 0x1544146830f046a) (w 0x782083c55f0aae 0x78204cc12f0132 0x15820b7c1fb0256 0x28429e41858b4a)) (q (w 0xd0c12587248317 0x155c1598359059e 0x109c35e82410abe 0xacc16980670176) (w 0x154c0c2874105d6 0xe143654185820e 0xc741228185046b 0x1bc2146c1070aa6)))) (q (q (q (w 0x8640f3833982fe 0x17bc1c884ab0c06 0x61408385530a9a 0xd3c0ff8338869f) (w 0x1b2c1bf83db0a96 0x156c14a82410aba 0x61417583410556 0xc840838553051a)) (q (w 0xa360838553030a 0xa3219cc1750325 0xa343a082eb0a82 0x61419081070aa6) (w 0x922083c1070aa6 0x88a0c2c32b064e 0x1940cc428d836e 0xd3e1f981e0864f))) (q (q (w 0xb9e17882e70491 0x14b21c6c03d0261 0xf4a1d5c26b05fa 0x6fc1ea44398776) (w 0x13c04180ba8913 0x122e10483fa8107 0x12361c3820307f5 0xe141fd81d906f9)) (q (w 0x5f224ac2710dde 0x12760ee81e100be 0x352254c36f07de 0x12a41fd84ad840a) (w 0xf5429781c10376 0x47c24a824906ce 0x154424684d50a86 0x152c1a381070aae)))))))) (q (q (q (q (q (q (q (w 0x15741eb856107b6 0x147e03380ba8a3b 0x352296c26305aa 0x4ac26a852f0382) (w 0xf3c1ea83ed06fa 0x189423b83ab0a5a 0x129419e848f090a 0x14741878669065a)) (q (w 0x154c2ab8551068e 0xf5c2b083db0a96 0x1252252c1070aba 0x154417384d5868e) (w 0x19a228ec1070aae 0x152c252851d05e2 0x15441eb83db0ac2 0x12962ae81070aae))) (q (q (w 0x14bc2a685ef0d09 0x18ec1ea80670336 0x135418e82670556 0xc8424683410ab6) (w 0xf5c1ed85610a96 0xbb425281070aba 0x66218ec107094a 0x82c1fd44a582e6)) (q (w 0x6ec1ea451d870e 0x150e13182ce8a5b 0x4ac0ee454984ea 0xacc2a4455382ea) (w 0x155615c83a68a93 0x2da2acc14507f1 0xca439545a580d2 0xacc39082e68b4f)))) (q (q (q (w 0x17c60ba81de8bdb 0x150415985430cd1 0x9d22a1c5570aa2 0xc7408382b305e2) (w 0xb9c2f685a68aaf 0xe9c1bd81108b4f 0xb3c29e86390d76 0xacc3a4871304ea)) (q (w 0xf642a585510a82 0x44618e85570ac2 0x155c1d98543079d 0x4460838111063a) (w 0x9d6297872f02dd 0x1c7a1bdc1fb0445 0x109405d452f82ea 0x1d0417c85488a7b))) (q (q (w 0x150e0838111063a 0x11dc1d5818b0d75 0x9d42a686fd08b6 0x17a4191824b0a0a) (w 0x1d0417c82b30a82 0xbe42a183d50336 0x152c083831d0e82 0x62e088856107b2)) (q (w 0x1094159851f05a5 0x14142a686fd08b6 0xd042668323019e 0x66c0c582950542) (w 0x1d0417c854307aa 0x15840838111063a 0xc841a0418b8ab6 0xecc1e7826704eb))))) (q (q (q (q (w 0x4443a082f90316 0xda2083c107063a 0xedc36b4111823a 0xe1c1fb418b8482) (w 0x19a43538248863b 0x133637483908757 0xcea11ac2350491 0x58420644b38966)) (q (w 0xacc1d0415f82be 0x150613f86c48a0b 0x1c222a1c32d07f1 0x1e416945498142) (w 0x1ba41c9454b856e 0x8d619782348a9b 0x88a2a8c0690cc9 0xb241dd4557829e))) (q (q (w 0x18d22b0c3d10ab7 0xcfa266c2a7099a 0x4bc0f045ed8a9a 0x1a6618c87108ccb) (w 0x158a353c1b10aed 0x7dc10c46ab87b2 0xb8c0d8874a8e0f 0x1c3e2fe81488e13)) (q (w 0x15bc00a80110a45 0x1c8604e81e08e23 0xe82388c00b0e21 0x1b02392c2c90582) (w 0x18418246c1858e 0x1314147472f8612 0x1c462b78710898b 0x132e0ad83630995)))) (q (q (q (w 0xf5c2bf81750b7d 0xbd4279474187b2 0x132215c1a10856 0x19a41834749883e) (w 0x1d9607d814a8ea7 0x1b5a3b4c0590619 0x11240a5476b8776 0x1b3636386cc8893)) (q (w 0xe9a3b6c05b01cd 0x98412a476f82f6 0xad43b8c2d705a6 0x1dd615983a68ee7) (w 0x1dba09ac1350d25 0x10ac2b547778566 0x45403281948857 0x13423bcc3270216))) (q (q (w 0x1a242e7477b82ba 0x1d0e0ad87428efb 0xb522fec5fd028d 0x1cc23bfc26904c6) (w 0x8740e1473186ea 0xeea3c0c3d3023e 0xa1c1be43f187e2 0xe2a3c1c2710612)) (q (w 0x79c34b4785828a 0xdfc14a83908f0f 0x1e2e08185ba8f13 0x90419285310ea5) (w 0x11434943258d62 0xf642f040438086 0xa8439640458b0e 0x1a4e1ec85a08a63)))))) (q (q (q (q (q (w 0xe4a222c4450299 0x1e2c2b5472d8542 0xa74262833e8f17 0x1e360ad8684898b) (w 0xa4a35fc2710d7d 0x24c28a478f8ca2 0xf642e147918b0e 0xa7414747938afe)) (q (w 0x1e5e3c281e08f2b 0x1734008800b0921 0x4400585268f33 0x5fa3cdc0150b06) (w 0xfec3cec3f70596 0x4400a852a8f3f 0xef23d0c5970016 0xf221d1c3a3097e))) (q (q (w 0x18c18643c98966 0xe1c3ce848c8967 0x80c24e44bf8406 0x1abe357817e8f3b) (w 0xee22acc55907e9 0xadc3b843b98d5e 0x1e8e0de800a8d5f 0x13323d2c6bf0d91)) (q (w 0x1c4c03e44cd85c6 0xaac12447a785a6 0x9a437b42a98552 0xf523d4c3d107a6) (w 0xeec16482410dee 0x26c18446f78f52 0xd8c1c747ab84e6 0x1c861028720871f)))) (q (q (q (w 0x28a3d6c1ff0445 0x19a41fc47af807e 0x1ece18783fa8f63 0xf523dac1b706f5) (w 0x18c03247b7836e 0x1a34396439f873e 0x90412282ae8f73 0xb3c13187148f77)) (q (w 0x64c02d80648f7b 0x98c1ea47bf832e 0xa742b947c1859e 0x1f1614e861e8f87) (w 0xfc2360c2eb0d81 0x8bc2a043f18596 0x12d600a84b48a83 0x1f02109c2130855))) (q (q (w 0x3431b442b85e2 0xd6634383588c6f 0xc920c5c2470315 0x1a243d44325848e) (w 0x1b3635886cc8f53 0x125225ac0f90969 0xca426a44958652 0x1e6e2c1879a89ab)) (q (w 0x28a35ac01f0d69 0x13aa3e0c0070012 0xbdc3a247c78196 0x194004810a8f93) (w 0x4407c80e28f97 0x176c1b185e68f9b 0xb0c15783408f9f 0x135a122c241048a))))) (q (q (q (q (w 0xd8c2f142af8542 0x5425744d78bae 0x1f462e7800b0022 0x1f23e9c2c505a5) (w 0x1dc0ca47d580b2 0x1f660ba83a28faf 0x1f6e29781130671 0x3a224dc49b009d)) (q (w 0xd440058011002a 0x1f7e09081dc8fbb 0x13723f0c01501c5 0x10c422b47e38542) (w 0x115e165876a8863 0x77a3b5c363078d 0x1c4a259c09f0966 0x27418447e58566))) (q (q (w 0x12d410081e08fcf 0xd1c1be420183ca 0x5940b384b48fd3 0x1fb602c81e48fd7) (w 0x6523f7c025032d 0x1fc60ba83390046 0x8c08484b50329 0xd2417f83f88047)) (q (w 0x19e413086c48fe7 0x12fa362c2d305ae 0x1fd60fd812b0c5a 0x1fde0b581e703b9) (w 0x6523fcc1750775 0x15843db47fb80f2 0xf442ad83d48ac3 0xf402086ba8ab7)))) (q (q (q (w 0x4400a84e48083 0x1ff627b800b09ee 0x1ffe00a800b01c9 0x6dc0d987dd0745) (w 0x65c03980d29003 0x20161ed879a9007 0x149a403c3b307a1 0x772404c49107b6)) (q (w 0x7fc1fb480b83fe 0x203e1ed85d6901b 0xf6c2ba48118b0a 0x2c29948138ac6) (w 0x13e240ac011002a 0x205240bc10300d2 0x543cc48158b72 0x206608186428f33))) (q (q (w 0x17662bb81030bb1 0xacc36386c5060d 0x98c13485e89037 0x97c13285e8903b) (w 0x207e30d871684cb 0x132a1cbc39706b5 0x80c2a948218362 0x20960ad82189047)) (q (w 0x64a413c1a1042d 0x1d40724829836e 0xf6c2df482b80e2 0x170c1eb85be905b) (w 0x20c60ac8684905f 0xd4e1ab8353079d 0x17be35b85ef0b35 0x8cc118823d06b1))))))) (q (q (q (q (q (q (w 0xdf424a838c8d6f 0x7c60f881f4871b 0x7d618a831108d9 0xcf2188c2df0e15) (w 0x117c346839107ce 0x151a385c4610c9a 0x9ec1c14547825e 0x20ce0b1872c8707)) (q (w 0x1eca41ac06d07fd 0x19341c8833d06fe 0x20de22f84610d1a 0x116c41cc4250171) (w 0x193438b483b8432 0x1b8241fc461107b 0x72605b84270392 0x1694212845b104d))) (q (q (w 0x210604980b88dc3 0x1852421c3b307f1 0xa5429c4615853a 0xb641d4834107ea) (w 0x14e638c833c87eb 0x1fa238cc1030299 0x1ac41a48458716 0x211e308814c906b)) (q (w 0x49408080fd02d9 0x53c0a540fd8246 0x496031817a8247 0x10dc40382690221) (w 0x5b60bb85548223 0x141a0bdc1a3042d 0x19c32445558346 0x21261eb84dc900f)))) (q (q (q (w 0x252100c09d0401 0x53204ac0050846 0x48422244238c62 0x212e1eb85e28c63) (w 0x7e2394c2d90e51 0xbc04541f98862 0x22e11b8434805f 0x10c6124836707a9)) (q (w 0xa7e14f829d09b5 0x10d632b83d70921 0x179a426c1450421 0x113c0c7484f9096) (w 0x100435384e8889f 0x100435c84ec8d4f 0x1ae61eb85008803 0x1404428c3d709f9))) (q (q (w 0x21561eb846690a7 0x1ffe07c80110ffd 0x3b21fbc35507ed 0x8640d781ab03e6) (w 0x1732076c15b0c5e 0x1a3438d48578d0e 0x21660ad821908be 0xc2a3ccc5cd0f31)) (q (w 0x77c1fd834906e6 0xcb4102809d07f2 0xd2626184288617 0x56c14e88370c5d) (w 0x1c6e0ad871a8987 0x1c5a42dc0e30325 0x1c5a374c71b0dd2 0x17822a6c29d0a9a))))) (q (q (q (q (w 0x18ba42ec51503ee 0x11b2327c7170c9e 0xf52189c3170626 0x72c36d485f8336) (w 0x74c41c41cb8852 0x1b6e10c869708b6 0x2e241cc61b0675 0x1b6c0e58861839a)) (q (w 0x18fe31f81488397 0x1b6e07d819b032d 0x2172431c14b0436 0x137a42ec2170c5e) (w 0xf642c348499092 0x216e073885a90cb 0x8623fcc7f907a5 0x155428c483f907e))) (q (q (w 0x82e105879a8aab 0x127a433c32d07f5 0x56008800b002a 0x63a218c18b0861) (w 0x15ea434c1dd02d6 0xf642bd486b87b6 0x21be09f87fe90db 0x16142c3876b0b15)) (q (w 0x21ce10387dc90e3 0x1f5a43ac2070fa1 0x161a3abc0770eae 0x40c423477b8ef6) (w 0xf6423348478852 0xf642f2479b8f36 0xf5c2c4487787b6 0x132243cc8770b1a)))) (q (q (q (w 0x1e440ae84d10126 0x8bc13980ee8993 0x562e4801490f7 0x21f62c383db0bb9) (w 0x20a43fc2e30b15 0x202a041c625083e 0x112c440c4b50ffe 0x140417185e69107)) (q (w 0x21fe43f84ea910b 0x13f2443c3d909a1 0x222e275888987b6 0x1e62446c75d02dd) (w 0xf642c5488f87ae 0x47419c85609123 0x17fa449c1b30226 0xcdc19d833d053a))) (q (q (w 0x21b643685a0912b 0x12d244bc067103d 0xa7c30e48998efa 0x19ee25a867a9137) (w 0xecc421855910e6 0x22761bb86fa8ab3 0x5940a1886701a5 0x7ec2a948678446)) (q (w 0x22863f5871e913f 0x1214019842b1129 0x2dc14a842500a2 0xec3b880670ca6) (w 0x28c3e08165008e 0x23418780b101a6 0xce19b830d060a 0x9cc078807b0759)))))) (q (q (q (q (q (w 0x1a1c25a8033045e 0x9c3b840338566 0x2252023c19705ae 0x23418780b70c32) (w 0xd62051c30d060a 0xb2c18243ad8e4a 0xe8c1d28375077a 0x61439d8724877b)) (q (w 0x1dc43e0825305f6 0x64440d82d705a6 0xacc34386b7077a 0x1c7c0bb8032877b) (w 0xcdc1de403380fe 0xce03f8033036e 0xc14046830f0a71 0x1ca42f443bd861a))) (q (q (w 0x10ac05b8255084a 0xc14051808d061e 0x1ec03c887b0d76 0x14e6159804700ce) (w 0x1fc01986198366 0x15f41ec85b68067 0x200430c852e8e53 0xcc30cc175113e)) (q (w 0x223c233403380fe 0x223e0db856088cf 0x22562f083d70bb9 0x12f419380270ef1) (w 0x229601988789147 0xdea30ec29d0c39 0x1f32453c4b50fd6 0x1f3645381930cd6)))) (q (q (q (w 0x7f420a81230445 0xa7c19f80d3091e 0x18944464123866e 0x225414e833f091e) (w 0x7f6452803308ce 0xda412082690871 0x211221cc1b70ac2 0x1ec2b0c78310f6)) (q (w 0x5cc422c34701e6 0x65c41481d503ae 0x3d444986f7051a 0x284422488d8366) (w 0x28c11880ef025e 0x19c03d807910f6 0x75c2b040ef911a 0x44c0b9822303aa))) (q (q (w 0x3bc0cb81950212 0x7f41a381b301e6 0x3be019807f114a 0x10e40fec84b1109) (w 0x3bc171803300fe 0x75c16283068873 0x88c1dd882907e2 0xb6444983d30dee)) (q (w 0x10e40fe81b301ea 0xcc45280ef05c6 0x2c36f403380fe 0xacc02340ef896a) (w 0x3e400587e083fb 0xfc3b640f98022 0x196c38f80a3060e 0x19c29c85590566))))) (q (q (q (q (w 0xeee187866300f6 0x2ec21284850676 0xdd4051443980ce 0xfea29cc2b30eea) (w 0x14e22acc87306d6 0x6dc0c8806700fe 0x10e6019807f0872 0x161a18ec2070639)) (q (w 0x10e40fe45398dea 0xb5c13082fa8ac3 0xecc3d442fb85a6 0x1f04334851c8deb) (w 0xb5c40d80ef04c2 0xacc343877105a6 0x6cc21c86878cf2 0x207a21cc5610066))) (q (q (w 0x10dc2ff83bb8776 0x158603382d9066e 0x1f4440f83870f65 0x6dc0d985ff10ea) (w 0x158603383370ac2 0x64c38f81130445 0x7f40d986868f53 0x10e417185610d0f)) (q (w 0x14221cc03300fe 0x21ec184803b0072 0x1c7c08b811301c6 0xa5432d80650326) (w 0x121419d833f061e 0x1e444d80bb084a 0x1922b0c06700f6 0x1ece0ca8047097a)))) (q (q (q (w 0xee418e45618ac2 0x1e621dcc207070e 0x6cc1dc87d1900a 0x1923f0c561036e) (w 0x464085871f0012 0x178a032c7b70f7e 0x212e43f884587b6 0xb8c42581b700c9)) (q (w 0xcc03f87e105b2 0x1f4c0bf40658872 0x1fc407244398d4a 0x1ffc11884bd0366) (w 0x112c44f83770df6 0x18b40ba81df007a 0xcc032837783fe 0x1fac07d81228fa7))) (q (q (w 0x1f32091c195032e 0x226c03d807902ce 0xa34091c12300ce 0x1f360ff844b036e) (w 0x1eb23f0c1671141 0x48e0ff844b0246 0x12fc09181b31101 0x1f363e681ff0896)) (q (w 0x34c24680b102dd 0x47438f87eb096a 0x112c0db828d0f6e 0xc3c3aa484b83fe) (w 0x1e440f84af10e7 0x12d243ac06700f6 0x1eb40ca81970226 0x3ba440c1ff0896))))))))) (q (q (q (q (q (q (q (q (w 0x12fc43a88810366 0xb64171884b0bfe 0x112c03f83370f9a 0x1f4c019806503fe) (w 0x13ac1ec85008067 0x5a22ffc03300cb 0x3242ff47cd8286 0x3ec264814a8fa7)) (q (w 0x105431281970172 0xcfc44d848f00ce 0x474107828c8993 0xd8c34e484b81e6) (w 0x9c03187788d3b 0x1f5c16a82d3032e 0x3042ff477980ee 0x21d414f84c890eb))) (q (q (w 0x65c3f2810a8993 0x65a446c2d900ee 0x83c111811300ee 0x21d42ff888d01e6) (w 0x1efa264c8790992 0x13222ffc71f0f96 0x6d403244c98fa6 0x522264c0330992)) (q (w 0x1f2e1048223029e 0x13240fe80670775 0x13ac444803309f6 0xc3c44b43bb8066) (w 0x13ec1c383fb0d0e 0xeec0d987fd040e 0x13ac44484c90066 0x1dc0fe43bb8066)))) (q (q (q (w 0x13261dd81b503fb 0x6d43bc82d90ac1 0x162a1ddc3bb0992 0x186442844c9908a) (w 0x15861dd80330a02 0x1f5a30cc54901c5 0xeec2b081b502ea 0x200c30887648d0f)) (q (w 0xfc05c885b0852 0x50c3f4808d045e 0x4ac0b788a7029e 0xcdc23380f706f6) (w 0x1a1c38f868b0182 0x5be1dd8561036a 0x75c1be87830715 0x65c089822303aa))) (q (q (w 0x21ec03b80f3032a 0x6d43458687068e 0x15840b783450776 0x18b433587fe82df) (w 0x75e0ff844b02ea 0x4fc28180b10eb5 0x34c3d681690f9a 0x1edc16c81228163)) (q (w 0x252091c3bb02de 0x2ec082803500aa 0x18940a587cb0172 0x13fc34e84ab082a) (w 0x47427d84f90246 0x34c26380a50162 0xcc19b84e309de 0x5bc3d6814f038e))))) (q (q (q (q (w 0xc043f440b18776 0x4fc281875b020b 0x1eb40eb81690f9a 0xef2091c3bb02de) (w 0xdb43ad829f0fe6 0x2243db879f06de 0x3cc0ff88810326 0x2c40898339023a)) (q (w 0x5bc1dd87ad0246 0x484046863e8113 0x1fac40581df0163 0x112c3d6814f0112) (w 0x2260b783bb03fe 0x6dc0d987f50ff9 0xcc0b78089036a 0x1cc439240338776))) (q (q (w 0x22615987e505f6 0x1802091c2050415 0xb04122413f80b6 0x5be1a6838282d3) (w 0x1bda07ec0df01f9 0xe141c641d78d12 0x12bc266849e8417 0x1dc200cc4e50032)) (q (w 0x3ba044c2b30112 0x1ecc0d9821d07ee 0xcc41740ef8872 0x9161ed857e845f) (w 0x1d042bf809d0e71 0x17ac321429f87b2 0x5fc3dd83408583 0xd3619086f10d4a)))) (q (q (q (w 0xdee26e83db09a1 0xc1c18281770f5d 0x5743dc4383874e 0xeee11883a0871b) (w 0x198a1dec11d111d 0x183c30b43f78642 0x5cc0734467871e 0x13c04083ca899b)) (q (w 0x107c04186090176 0x1cb425584a30c4a 0x137426b80818542 0x20426f44d789fa) (w 0x135c1eb85010f9e 0x135e1eb85e08103 0x213a2b0c3d70bcd 0x8bc06788950102))) (q (q (w 0x22540ae88488103 0xcc040882f019e 0xf1c04283c48103 0x128c20f8609009e) (w 0x216150872d0956 0x1362040c081020d 0x18621e2c5d502ba 0x20043f883390ff6)) (q (w 0x2040ba86b7113e 0x107e12585348103 0x5d4066822f020d 0x20604081b50fae) (w 0x8be3df81130bfd 0x11a251c08110f1 0x1cb415984ab085a 0x161c06784d10ef6)))))) (q (q (q (q (q (w 0xd8c08380330afe 0x128c1ec85870b0a 0xe34214442d8102 0x24c06780b909be) (w 0x41c019838d8b86 0x17843e7858d0a36 0x18f2216c081085a 0x21425583e10106)) (q (w 0x13443bd82a10e5a 0x13ac2bf8363019e 0x20e0cd83d90b0a 0xacc18f86c90e29) (w 0x10b40da8082810b 0x219404081070066 0xe3428d40838102 0x20c2f087cf0b1a))) (q (q (w 0x20e04081070066 0xa7e01980c7053d 0xabe40a8167055d 0xa7e041829f020d) (w 0xcc14f80c70b85 0x2242041c083020e 0x20604185e70102 0x34c04c80190a65)) (q (w 0x1f843cf837f069a 0x220403b807b00f2 0x7fc225814f0442 0x220a00cc0810772) (w 0xee400c87ad0366 0x2041bb808103fe 0x20e416857e8033 0x1f42110c221045d)))) (q (q (q (w 0xee411082230366 0x1e22110c0810032 0x1b2c0ae83410956 0x5a429c82cd0c4e) (w 0x21ec1848305011a 0x20c067837b0642 0x3bc2ff807b00f2 0x41c1dc8033043a)) (q (w 0x3be04082210032 0x1c7a0b4c3210705 0xacc0b442218a1a 0x10a4157868e82d3) (w 0x19c03b80bb10ce 0x16f42fc82b3008e 0x5a2117c14f0066 0x8bc06386f1073a))) (q (q (w 0x41c04082230442 0x222110c0ef0032 0x12e431280bb00ce 0x17e418e83a9078e) (w 0x8be2de85c1102a 0x31c190855902d1 0x66c0da81b3045e 0x6408380330442)) (q (w 0x1420dac08101de 0xec01c82650062 0x14cc43d86bb0d42 0x1dc03d807901a6) (w 0x168c40a82b3008e 0x1cec0b440318b72 0x87401882b30642 0x6d41048207043e))))) (q (q (q (q (w 0x3bc00c81070066 0xf6c2c240198102 0xe61ed85868063 0x1fea01dc3db0b15) (w 0x9cc051404782e6 0xb2417d40818566 0x152c0bb8079074a 0x1e433a40ef856e)) (q (w 0x127c41084e482d3 0x42a0dac4830a56 0xc3c40f410b822e 0x886326870c822f) (w 0x1b74371422f888e 0x1e0c3cb426582ea 0x284139812f0fd2 0x1e436f429f868e))) (q (q (w 0xa7c0da42af82e6 0x2144442431d820e 0x64157831d05c6 0xd362a481b4863b) (w 0xd34171854909c9 0xcdc18e80ef020e 0x19c051431d8032 0x3bc0da808904e6)) (q (w 0x21e400c83370566 0x2212044c31d020e 0xc74044887f07b2 0x1a2c33384a48113) (w 0xa7c21a406f80de 0xcc2051c08900de 0x1f62077c3e507c6 0x28c037854901d2)))) (q (q (q (w 0xa7e43c80a38112 0x119c1f483e70661 0x3be1ec80ef0b0a 0x176c265819b03f9) (w 0x41c436815b01de 0x28c044829f0032 0x1d42051c0a3008a 0x22414f80a305b2)) (q (w 0x78410180108113 0x19c439881e8147 0x1fa2077c0790a56 0x4bc3aa8273069e) (w 0x284077852b04ca 0xba077c2af0a56 0x4a4008402f8372 0x6407740118146))) (q (q (w 0x14f41e140a38112 0x19c077c15b053a 0x56c43983308253 0x7f40f3866483fb) (w 0x77a0fec0a3020e 0x7f40da8173095a 0x41c04483370032 0x28404f81b4853f)) (q (w 0x6d60838019053e 0xa7414884770785 0xb6416a824b02b6 0x28c08381b50252) (w 0x77c0908786836b 0x5cc072429f83ca 0x118218ec1e103be 0x79c10c82218442))))))) (q (q (q (q (q (q (w 0x56c0fe86b1063a 0x2840fec1070146 0xcec15f8236869b 0x116c242861701da) (w 0x109415182a50c12 0x3b605b8621084e 0x129c07680670ced 0x120c22c80d9044a)) (q (w 0x2341a6809f013a 0x36608380a303fa 0x1fa2017c02f01ad 0xbc008835504e6) (w 0x1c8416982b100ae 0x4a4132812f03ca 0x22408383370032 0x36416c81b50146))) (q (q (w 0x1dc1578676805f 0x19da017c1b5005e 0xbc0508077013e 0x21cc384402f836a) (w 0x13ec09781e103ce 0x15e01780190b36 0xac43ab86ef05d1 0x4c09787210ee2)) (q (w 0x440dc81970216 0x22402b80770b92 0x12f41834057805e 0x862051c709061e) (w 0x1bc27d40d78bfa 0x5c18e81e70146 0x642cd8057093e 0x27c24f4057805e)))) (q (q (q (w 0xbc02b806f8142 0x13b4171861c805f 0x41c00c80ef00ce 0x167202bc07700ce) (w 0x15ec40d80a387b6 0xa742f640d98b2e 0x228a076c36302b6 0x3be16982d50566)) (q (w 0x42e08380ed05b2 0xc3c19685f70661 0x6d613584c48253 0x7f60ad81290612) (w 0xb6416982b3101d 0x364085858503fa 0x41c044801900ae 0x1d442764057805e))) (q (q (w 0x16743e282d905c6 0x3662bd808d07b6 0x362085c2d905a5 0x64083802f01da) (w 0x17dc41d41fd80ae 0x26c0ad808d03fa 0x64083802f01b2 0x20444541fd80ae)) (q (w 0x3bc112c06700ee 0xbc0fe82d905c6 0x4a40da872e81df 0x41c0ad80ed0906) (w 0x16403b84e48253 0x1841598808836b 0x4a417181b50216 0xbc02b80d901de))))) (q (q (q (q (w 0x177202bc0190112 0xbc2c383db049e 0x14e43b8408980ae 0x109422d83af044a) (w 0x26c28a81e90172 0x642cd8089011a 0x22601780570b0e 0xae41d383750619)) (q (w 0x161c1ed85dd02ee 0x66c0ca409b893e 0x14541d481e90cba 0xf6c2ee8097074a) (w 0x17c02c80610216 0x166c044849f0136 0x15c01785870032 0x15e1968306805f))) (q (q (w 0x180c10c815b0abd 0x1d541878717091e 0x1322044c66503ce 0x1322044c089049e) (w 0x12bc03c82af1036 0x167c2ef85cf0112 0x12ba044c019005e 0x224017809f0142)) (q (w 0x19c03b80808137 0x1a84182823f0d8a 0x16d42e7803f0566 0x3660ad883a8103) (w 0x7a400c859f0abe 0x20425780970a32 0x162c26483d90bce 0x177c044808d0136)))) (q (q (q (w 0xbe00c802f0b3e 0x832040c0630e4d 0xc642854089814a 0x1841d340978b42) (w 0x2bc1fc406180be 0x3be13584c08137 0x4a609583890fd1 0x6d611f83850e79)) (q (w 0x7a6118822d059d 0x9520fec0790ee5 0x56c303422584c6 0xad4354422d8c5e) (w 0x93e22b86d6846f 0x95636482b3063d 0x98e1728663046a 0xa8e26788330ae5))) (q (q (w 0xa961d987811085 0x92212fc25f059d 0x1dba157c5c90b5e 0xafe1198231002e) (w 0x82e10581410fd1 0x159218ec4010ac9 0xb52198c5991032 0x34200fc021003e)) (q (w 0x684342402180ee 0x13440b1834d80d2 0x30c062857b09d6 0x1a440f4355818e) (w 0xe0e019810686ef 0x1d9a1c4c2530c6d 0x30403e438d80f6 0xcbe175832e873b)))))) (q (q (q (q (q (w 0x86a1d7c6330b35 0x12ac39643b98d4e 0x136408184ce8787 0xb0c1638714878f) (w 0x15cc38b856a8587 0x17540818572858f 0xf8e41e844687c3 0x2ea216c15b0291)) (q (w 0xa8422444358cc2 0x115e2cd84d30bde 0x40c22cc0690869 0x1a40d3843488cf) (w 0xab615680508947 0x19ea08dc11b0221 0xf431644a58fba 0x79c40344a78be2))) (q (q (w 0xeee11983ba895b 0x113a25cc0270fdd 0x196435844bd8206 0x107e20f82908993) (w 0x134e16e82e108d9 0xa44149829904dd 0x189428f819689cb 0x1cb422484ab01f6)) (q (w 0x143634187948a17 0x86a29ec77f06d1 0x43c09a454b906e 0x52402a80350036) (w 0x105405d80b90296 0x102a087c1830c4a 0x52402a801b006a 0x184c05d80b90296)))) (q (q (q (w 0x43c10c4135884a 0x52a087c6030436 0x105443141838db6 0x1edc00c42198c06) (w 0xa1614287e88817 0xb9a2acc6250881 0x13142ee455f84e2 0x1b242df826b05b2)) (q (w 0x165e2d985cd04e2 0x18ba2dac7e710f1 0x17740d882218442 0x16cc2e682e909fa) (w 0x165c3f345cf85b2 0x15d4034861c8bd7 0x177427e85bf0032 0xe1417486c905ce))) (q (q (w 0x16cc2e6820907f6 0x17b62cb85b505b2 0xb9c2df85cf0bc5 0x173e2d985cd0d92) (w 0x4c42e783850fd1 0x17b42ce851d0aba 0x1eac2cb85b50bd6 0xe1410583fa8b2f)) (q (w 0xc1418482b10492 0x82e2e685b30cd2 0xa5414e83410b7d 0x484305863e8b6b) (w 0x173e1bf826b0fd2 0x52405c81d307b9 0x128420a8625026a 0x16c42e783910956))))) (q (q (q (q (w 0x20922e7c28f0a7e 0x5740a445eb83ee 0x17de0b987ec8bdb 0x14221bc5a7086d) (w 0x7043ff401d803a 0xc76353831c8bfb 0x1d4c135808d08f5 0x2342604601860a)) (q (w 0xf6c2d9460784d6 0xf3438f460b8afa 0x183e0b18390879b 0x2e230cc0c7041d) (w 0x70c1ea46058c0a 0x56c387862e8387 0x18f6031817c8c67 0x15920f8c1f1042d))) (q (q (w 0x1a7c2b842a38546 0xf6c2b1465d8aee 0x98e17582628cc3 0x199618287af060d) (w 0x85a333c6d30e39 0x1ec24f45f58bea 0x68c2bd466b80f2 0x56c0a3467b8b16)) (q (w 0x1a1e1908878828f 0x1a1c32687170b7d 0x1a2e187882508c2 0x1e520e5c15b0395) (w 0x194c16e86ff04ee 0xf7c2e585b10c42 0x1a3e05b84290ca2 0x167234ec32d0fcd)))) (q (q (q (w 0x1a3c0e585bf018e 0xb5427e80670b6a 0x95c129855d0712 0x196c05282c50492) (w 0xc142cb85890b9a 0xe141968309011a 0xc2404d87e90bba 0x26e196872f0922)) (q (w 0x26c196851d0261 0xfec104859c8137 0xcb42ae836d0396 0x26e04d85dd0b12) (w 0x196c124838507f5 0x1952098c583065a 0xb1416483070e26 0xcb409883f9065a))) (q (q (w 0x15a098c09b07b6 0x82609880af0562 0x82412480af0ddd 0x160c196865b0262) (w 0x1912098c09b07b6 0x17ca0e0c3670382 0x161a104c82700d2 0xb6417c8083098a)) (q (w 0x222c10485630a5a 0xf6c36583670382 0x192c0f381310482 0xc24135812307be) (w 0x26c1ed832d015e 0x5fa091c32d07f6 0x158a0bfc1310482 0x196c17b852d06aa)))))))) (q (q (q (q (q (q (q (w 0xd9c11f8583065a 0x152c0ad8106858b 0xf540cd81bd0af6 0xa741b383db0b0e) (w 0x14743e882c50106 0x4c41f7817f065a 0x26c1ed81230b0e 0x150c098817f05e2)) (q (w 0x2bc1b683088137 0x26e091832d0136 0x56c38b810f091d 0x43c23f85ce8247) (w 0x4c62e585b10a7e 0x7720bfc1a10aa1 0x362058c29f0162 0xa7c058808d03ce))) (q (q (w 0xdc13740b182b6 0xa4c14c863308ea 0x116c23b8291026a 0xff206cc15b0436) (w 0x9a43fc41d583aa 0x5d42ad83690482 0x14cc40f849e83bb 0x196c2db830f0642)) (q (w 0x5d4033849107ae 0x5ce03d817301ce 0x1cca134c27d0509 0x151c0b9427d859a) (w 0x17840ad85a0850b 0xb9c13f827c8533 0x1a2400983f107a6 0x5d40b982850eaa)))) (q (q (q (w 0x1a0c14941738322 0x189c24c41918176 0x1634420851a84fb 0x16141ec85da84ff) (w 0x44c08d87be850b 0xa7e15082908237 0x1f22162c1150ffd 0x186411141b5836a)) (q (w 0x6ce0d980f30226 0x1ea43ed83bd03b9 0xfea0eec1b7051a 0x5cc0cb42cd8642) (w 0xdb60db882906ab 0x9601380250dc5 0x50416287dd0cd9 0x45608a81750dca))) (q (q (w 0x39407482310df5 0x2272162c62d027e 0x17c202ec5f700ba 0x5d40ca8199022a) (w 0x2402e8264822b 0xef61f7837c80bb 0xf32140c28107f5 0x183431743cd86ce)) (q (w 0x9041db87b087df 0xd561aa819287e3 0x124612082b10ea5 0x147612482e70719) (w 0x6ee08481bb06a9 0xe5e30b8363072d 0xac4124838901a9 0xd2405c45438e26))))) (q (q (q (q (w 0x129c162434982c6 0x41c1df867c858b 0x151e102875e894f 0x7f21d0c3b30741) (w 0x91c1f841fd8012 0xe2611f838887e3 0x1c52123c2470921 0x7a43de449183d2)) (q (w 0x90612082c283d3 0x93a161c2a10691 0x19a4300424f86a6 0xd4e11e83f08693) (w 0xe221f8c3c1005d 0x8f412042438486 0x98e17682628483 0x20ea1c4c2ef0fc9))) (q (q (w 0xbd43f2454b82b2 0x143628680ba8ab7 0x220a2cbc1a70791 0x6dc08d45b583fe) (w 0x3e40c9411b8032 0x6dc1e0877d1132 0xeec0da40f98032 0xf043be87bf0766)) (q (w 0x1efa0c9c019036e 0x6dc1e0877d086e 0x1efc1d983bb0032 0x6d600c836d036e) (w 0xf6418f85b705ed 0x47417bc3d1073e 0x6cc10788290446 0x6dc1e0877d01e6)))) (q (q (q (w 0x1c7a08ec019018e 0x1df408e836905ee 0x6417c81b70782 0x99c4258368823b) (w 0x6ce00c81b707aa 0x137c0ae82a10a15 0x640db83d9020e 0x6dc1ea8361019e)) (q (w 0x199a08ec11d0032 0x1d140d9839f079a 0x1df4176840b03d2 0x31c00c81b70782) (w 0x476022811d0afa 0x6ce00c87b501f1 0x77608e81dd0031 0x46608c82ed0a59))) (q (q (w 0xd540ee821f0366 0x47600c81b7023a 0xa34103811901f1 0x6dc08e87ad0326) (w 0x46c2ff41198032 0x44600c81b70222 0x44c07c81430599 0x464088835503fe)) (q (w 0x46600c811d036e 0x6d401986f50105 0x6dc3d68119020e 0x446088811b8032) (w 0x18b40a181050a05 0x44c43780f90eb6 0x46c088835503fe 0x640db83c10efa)))))) (q (q (q (q (q (w 0x6541ba876881f3 0x14cc0bb808102da 0x6dc07c810903ae 0x1c7a040c1190032) (w 0x640db80810e82 0x3e408380330b86 0x1d0441440818232 0xcc2e180190102)) (q (w 0xce07c8119020e 0x75a040c3830f25 0xd5401980f90a92 0x4640408019036e) (w 0x24c059401981f2 0x1ec03c80f08067 0x13ac0d8858a8103 0xadc0bc83a68167))) (q (q (w 0x41633d856281f3 0x15cc2cd81a30bbd 0x13b430a859a8223 0x44e2c985990b3e) (w 0x1caa08cc6330b79 0x185208dc843028a 0x7dc2c6411d834e 0xd720a1c1eb0a12)) (q (w 0x8320a2c29108f2 0x1f420b6c7d1037a 0x82a0c9c0f501ee 0xb9c178834704e2) (w 0x72c08341b38b66 0x64c0d98878836b 0xcb43d5809a8367 0xe14173409b90f2)))) (q (q (q (w 0x9cc184803d0fd2 0xfec3a687e8836f 0xb9a0e5c271070a 0x6cc1ed857d0326) (w 0xca40db81ca83bb 0x15f40c9887903ba 0x72a0d9c1b307b6 0x1fa419486ef007a)) (q (w 0xf61388879070a 0x1d6423f87950b0d 0xe1c0b683d2836f 0x9241d583b706a6) (w 0x1a1c1a082670397 0xf40d9819310f2 0x21e20eec09b0c16 0xf40d981930396))) (q (q (w 0x150a0e5c09b0c16 0xad41fd80f1040e 0x1fa413981e905fa 0xe1c04d860b0326) (w 0x204a0f5c8790fa2 0x204105c88b06ee 0x21f4305853d1056 0x5041fd830f025a)) (q (w 0xd9c3e8838703d6 0x21e40ee80830396 0x15ea040c03d0366 0x1904345412d8c9e) (w 0xf6c09641cb8b3a 0x20c187809b0396 0x82a096c8790642 0x66c09680190912))))) (q (q (q (q (w 0x20443e81b307aa 0x21e41908083061e 0xe1c0a083fb020e 0x11420a0c8790fa2) (w 0xb4c033818d0f1e 0x92c12980f1056a 0x182c01e83ab0366 0x1fa4139826b0326)) (q (w 0x41c08183870282 0x204440987d110f2 0x81c03a81c28397 0xbf415a83fb01e2) (w 0x6cc0e582d5059e 0x1fa413980810c16 0x21e43e883870282 0x28c2bd41c38336))) (q (q (w 0x5a41c680f08147 0xf41d581b30386 0x1fa413981930c16 0x21e43e883870282) (w 0x3c604081b307aa 0x21e41fd812d020d 0x21e42618106825b 0xdec0b184108283)) (q (w 0x20c1a082ab052a 0x21f41fd837f0282 0xd4c124819b0366 0x21e404d80f302da) (w 0x28c0c9860b007a 0x4b201ec0f1037a 0x21f40d983cf07da 0x5b40de819b0102)))) (q (q (q (w 0x21e404d80f101e6 0x6cc04083d5007a 0x2063558578807b 0xeec33483510a09) (w 0xbc4041c03d0766 0x28c40e86808147 0x137a041c03d0106 0x207401e40a3910e)) (q (w 0x4b614e859a81e3 0xf412582f10bd1 0x5b6139874e8283 0x3c607882f107a9) (w 0x1c5c247862504fd 0x174c0c283d9008a 0x3c418783d90b6e 0x206a0c9c0830f26))) (q (q (w 0x2e40d9c067011a 0x18942c1803d103e 0x6f63c98717091e 0x20c1878193008a) (w 0x6240e7814c8327 0x6404081070206 0x105422a84bb0b42 0xf6438b848f0c06)) (q (w 0x1e4c0c982850336 0xc3c0c286d30a36 0xf642e98729008a 0x218410b41898106) (w 0x123c31286030336 0xddc03241938e2e 0x168400c81bf0102 0x1e4c1ec80450326))))))) (q (q (q (q (q (q (w 0x20c0c480f1061e 0x6fe12585e88327 0x168403281430dc1 0x14c426f80cf0196) (w 0xc8c28d80450126 0x64c17c81bf07b2 0x62601e80830312 0x20400c81b50b41)) (q (w 0xf6404180450312 0x11418781bc8313 0x2ea0c9c0830312 0x160c01e80b90366) (w 0x50414f41b38312 0x1bf42bd80cf09a2 0x10a4212865108b6 0x14242c680450366))) (q (q (w 0x1b4c078819b0646 0x160c04187290326 0xa742c340838312 0x3d407b879a81e3) (w 0xf42af86228283 0x5060a087290106 0x1db402c80e9074d 0x1c4c13982d3060e)) (q (w 0x5040c4c6230566 0x50601e80830e52 0x64e28483d90a35 0xeec33182e7023d) (w 0x50439583850766 0x198c2528083007a 0xf404181410236 0xcfc14d81f4807b)))) (q (q (q (w 0x1fc413240838676 0x47e06584fa8237 0xe420a0c2a10c1d 0xc8424641b382b6) (w 0x6fe385821a837b 0xe4a0e1c0090d5d 0x72e12c825b0936 0x193439180a90099)) (q (w 0xcfa054c2a7083a 0xb8c2ac848f025a 0x77627685650b3e 0x5c421d8003024d) (w 0x16c408741eb880a 0x81e0ac810e83eb 0x82e2ed81f70a25 0x8360f381e10285))) (q (q (w 0x1242107c3ad0e25 0x106c026421f84be 0x67c21481010086 0x154405d8643034a) (w 0x33428b84fd00d2 0x172c2d8853f018e 0x1baa021c0190aea 0x16fc183830d061e)) (q (w 0x15740ae87e30086 0x18c02f805302d6 0x175a021c5dd09ba 0x103c0c7804d8206) (w 0x1a42208053884e 0x157402180c909fa 0x10e0b580190aea 0x17b431f80a9088d))))) (q (q (q (q (w 0x14c2d240a982ba 0x14e00c857500d2 0x10e00c804302f9 0x17740ae86730e45) (w 0x179418c85d70206 0x96600c857503fe 0x9642ee87df0151 0x145c26e80cd0b7e)) (q (w 0x10c2ae80c10192 0x55c0c081ea8087 0x11140c7818d02a6 0x103c2e5853f0c86) (w 0x1a402680bb084e 0x13f40e380190aea 0x10e2ae85dd0086 0x13740ae80690065))) (q (q (w 0xce00c8575019e 0x1c5c16d846b0bad 0xc442ee829d0e1a 0x10a4212868d090a) (w 0x26c2f185171082 0x172c2d883d9007a 0x14a026c0430b12 0x16c401985ed01fa)) (q (w 0x137400c85750b96 0x210421486110126 0x177406780c70a2e 0x1342df80cd09fa) (w 0xce02185890aba 0x16740d882210ab9 0x13f42ee82e30066 0x13620683dc8087)))) (q (q (q (w 0x6a437483e9027a 0x14fc3178825035a 0xcc2ce855d0b96 0xf40e386030bba) (w 0x123c38b85dc80a7 0x10c2f184fd00a6 0xc3c1f5813080a7 0x1574019859d02b6)) (q (w 0xf9c09c804c8183 0x3ec06080d710b2 0x66c0d681a906aa 0xf40e385cb0a7e) (w 0x1574019859d02b6 0xb64296404d853a 0x1934246870d0f32 0x118c23085e506c2))) (q (q (w 0x16740ad862f037e 0x13414e855d0066 0x1362ee803d061e 0x9ec16e82e10115) (w 0xa7438d870d037e 0x16740ad85cb0b62 0x1a34326855d0066 0x17743a1845f08c2)) (q (w 0x71c02685750342 0x10c2f18053007a 0xcc2ce84fd0aba 0xd8417683d48087) (w 0xd542ee80fb0892 0x14d2026c55d007a 0x2e4125808d0f4a 0x16c429f80bb01b2)))))) (q (q (q (q (q (w 0x116c21285b30b9a 0x16fc2ae85dd0c5e 0x14e019859d0086 0x75c14a83210e39) (w 0xd542ee815b009a 0x16fc0cd855d007a 0x15d40d885e30086 0x167427e80530342)) (q (w 0xa402540438066 0x106409380eb026e 0x2440028403087a 0x152c253801b00aa) (w 0x160ad85ed0c92 0x116c22f86130836 0x145c26e85eb03ee 0x1b4c19182570196))) (q (q (w 0x16cc2e685b10a7e 0x16742ee804300fe 0x21dc2f2855d0066 0x1412e804e8037) (w 0x116c22f86130836 0x12ac2f581f70726 0x30c14a81f50a2e 0x6c065834109ba)) (q (w 0x16c429f85e510ee 0x10c177807f0b96 0xcc2ce85dd02b6 0xa5409840058aba) (w 0x141ef83210682 0x16742ae85dd02b6 0x1602182ef0066 0x48c18783190261)))) (q (q (q (w 0x172c2d8853f053a 0x16740ad80050b7e 0x10a00dc55d0066 0x177400d8517017e) (w 0x9ac18784b68037 0xc12014c30d060e 0x109413584850e6a 0xa404680b908f6)) (q (w 0x1bfc09c80a88053 0xaf41f3827b02de 0x18d439181b30396 0x12ac2ee8159054e) (w 0x137429f8207091e 0x167400285bf0036 0x16c42e5855d0066 0x6e13c8628800b))) (q (q (w 0x9ba019c37307f5 0x11c4128828f0002 0x11ac203829108ca 0xcf418882db062e) (w 0x11dc346864d067e 0xa7422d845f08c2 0x1ec03c852a8003 0x13c412a40438032)) (q (w 0x8d4429404b89ee 0xbac02584f109ee 0xd22025c2ed05ca 0xc840c4404d8562) (w 0x222c02584f100ca 0x116c4128106809f 0x1bb403380b7084a 0x214c27684fb0096))))) (q (q (q (w 0x156135819080a7 0x1bb435d824b00ce 0x214c025808d0bd2 0xc8c270405380a6) (w 0x13b4280805303ee 0x13dc02640538642 0x13dc15482ab09e2 0x14c1a0829509e2)) (q (w 0x81c083404d8096 0x1e60b183910956 0xa5403c82050d59 0x1341a084c701a2) (w 0x13b427a84ef09c6 0x12c27d804f00a6 0x13c40c48852809b 0x12c029804d00f3))) (w 0xa840ae8448809b 0x13e4273810306c6 0x13ec026801909d2 0x5389fe)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,794794986386243217567349489693),(2,1982578),(5,125355869667463),(8,9335079424827686338699),(10,11544100976),(12,1581239),(13,307042076661072441721976324130),(14,62871485216815312027091079),(15,14496686215),(16,864791744239296656),(17,8412544060559849742471),(18,1094484123408851079),(20,14093656144),(23,136351723864161),(24,12483190886),(25,1139531665628430507),(28,12483190896),(29,136351925076083),(30,2039994),(32,16308854923),(33,100615448510528),(34,16912957552),(35,102816686727315),(37,123709621993496),(38,123707944271896),(39,123707541618712),(41,1117016412846751761),(42,13623672854),(43,139102315061402),(46,133603213631635),(48,133605830647955),(50,138550948593688),(55,102814740168816),(60,1135028066873180184),(64,138550948839478),(65,123323420671525002857349186),(66,1094500068877729986),(68,864795044787617821),(74,163425615864559321056148537350),(75,9298023790046486437952),(76,103366643654795),(77,16241868957),(81,138550948528144),(88,842270994436988975),(89,9150422813657874776121),(112,23757471843),(113,873790146729820294),(114,873792345753075846),(115,873796743799586950),(116,124804368777350),(118,36574175471427284732747823),(119,13623672858),(120,102261091606586),(124,133605830910099),(130,9150449853955188408377),(131,46),(133,14094090329),(135,130869909619371662828232738),(136,1116998272918880313),(137,9150593972439785930808),(138,1094477526070411414),(139,121503618965526),(140,8264573726323993075754),(141,1094477526137757846),(142,4464621029226963197977),(143,123704789827608),(146,116010960470195),(147,1342104577746755594),(148,1089983823323029677),(150,105559626489920),(154,15238852613418789494818),(157,1950157048700657686),(159,103366643605651),(160,1657386792527601681),(161,1135009371148263485),(162,4464621029225822470182),(163,11142342363015744405542),(175,123616834470152191827386402),(180,14497013907),(182,16308740235),(184,2312442300355490579888528234397714),(185,1121499123834839191),(189,1441218405574606903),(190,133053122240658),(191,35737819299865),(193,11142657661719575658543),(194,1026942224498704541),(196,133605428494530),(197,139104932790485),(200,4966629398),(201,138550948626460),(218,7583834171),(219,837722861971390486),(221,1121499123834757255),(222,139103321940141),(224,136902687924377),(225,16308682899),(226,1116998273120706712),(228,2250768520160596934678),(234,76473561164703736450670763),(238,9150449851754152206400),(244,15638134994),(246,7084252354570109820987),(248,1012731670813146649329471389730),(252,2515266397298923014271456770277404),(254,1499283),(256,1026923530787553437),(259,130869909619371662761017361),(260,35738154885145),(261,1134992874849968189),(262,9297924710858509262909),(263,9298276039463032995975),(265,8265118726203019632697),(268,15975704609032015052847),(271,14497235153),(274,15637995654),(278,508942495779250214),(279,166583595704408),(282,626472622208469602207538938050),(283,14765482131),(288,1810645),(289,13490135175),(290,123157785501792),(291,139102516691098),(295,9298280542512569057480),(305,1139534415548588226),(308,133054934393002),(311,181424519471114),(314,139103322177744),(318,2940954),(320,1139531665762771132),(332,1135012667535532079),(337,13577668429443907780662),(338,76473745663669672883962008),(340,8412728724089973784721),(342,554658800196141051985079140488),(343,116561924391024),(351,133603750527158),(352,67705159069671999739838486),(353,508966135883055121),(354,8965964399369407094918),(355,1585390226351292470),(371,1121521666105114818),(372,1026940025743884441),(381,9150593983438795243670),(389,1139547057717338269),(393,123314123386407213708361757),(398,1116998272919207993),(399,15101214925),(402,139102516641946),(403,8929061901822569136274),(407,9335079445721964552386),(408,7084369414624242950166),(412,1094477526137757862),(418,100616656593031),(419,1982691),(422,35737819283481),(423,9335119975917305544858),(428,9298276039463033012434),(430,13208413754460270542886),(431,13208332681418425950255),(443,508960090381279257),(448,14765670605),(452,133605763522695),(453,138554371571884),(454,118760746180743),(455,13577348635934797389872),(459,931039112868091517959456620582),(462,7121262953905865769094),(464,1139547611231699154),(465,1135043461848514738),(471,864776897878794299),(472,7084297404314104045593),(476,11807033199947460124720),(478,9335156007464110366890),(479,9664208945),(481,1945617168410738705),(482,79171682705455),(483,819734300173066256),(484,4464634536726975152184),(494,224308694499386),(496,100063074705447),(497,166583595704412),(503,36574286196931570010882095),(504,100614307520609),(506,911200341774156197037389709401),(507,16980418785),(511,14351864145614343323654),(512,1116998270905163831),(514,14315123789751604543522),(516,14942159955973048975366),(518,15089887040847405711394),(519,3449143),(521,3514655),(523,1364693503376367672),(527,183632938008599),(528,3449113),(529,157783073046566),(530,3383583),(533,136903292166328),(534,1360149214235320362),(535,14647165183078376472610),(536,626472923923361617059356541097),(537,219910647988282),(538,30790016876566),(540,136355885498518),(544,19193585689),(546,25841342136342),(548,4169432579003291918374),(549,16980418748),(550,3383607),(551,2029367053930761338902),(553,1292563332980850710),(555,7084198299829709168678),(556,30790016876569),(563,463901551636111385),(564,14647165200672710262850),(566,15052993570294320398402),(567,3285347),(571,3383631),(573,5369315354),(574,3514703),(577,80273610948710),(581,1139540462862344349),(582,139102986395821),(584,14497235144),(585,3383655),(586,139103389196475),(590,1089974476467519658),(591,80273610948720),(593,66524144779289),(596,9335156016262552182966),(598,103913982795824),(599,1116972981198831736),(601,111063292403859),(602,125356339462312),(604,109413756493959),(605,1441187618846343197),(606,3800277004654618165270),(607,1139547061408456877),(608,4966629402),(610,62128917250122),(612,13087752348),(613,36574175471422335386845231),(614,7158178974346951868550),(617,123314123386405014953541657),(618,139104462938299),(619,16912375920),(626,1504383702544203786),(641,1139540462862344379),(642,16376553698),(646,62128917135382),(654,75264044941183561890193543),(655,2343063),(657,819735405792378934),(659,837749804301860922),(661,864771402066083904),(662,1121523865061089449),(663,1094477526137757864),(665,1008886590141939808),(668,14161494128),(672,1026942225639629000),(675,139100771729565),(676,133603213631627),(678,508963939007823920),(681,1094478076094898349),(682,9150404801458388541468),(683,106115490054193),(685,136905506365575),(688,138555109081203),(715,36574286124867380446683161),(722,157233853972505),(723,9335174031210213744834),(730,1139516821147582632),(748,1116992771199459367),(756,16309223622),(758,1360149213027319825),(759,105562780344367),(760,1094478076094898330),(761,2629654),(762,292766964886224918),(764,1117015860474355808),(765,1117015863091576921),(766,9187505471138766872729),(769,3547457),(770,35737886392346),(771,13624369222),(772,3449209),(773,16241942714),(776,3481903),(777,3383599),(778,4464621029226963206169),(781,2891798),(782,62128917250070),(783,53332220182554),(784,436897547735482390),(785,16309256394),(786,3547423),(789,11142297321521979711530),(790,1094478076094898346),(791,1441214007528063023),(792,94011398602774),(793,508942495779250218),(795,1026932878515314823),(796,8965991420966902775942),(797,14027399318),(798,133055068422323),(799,26391433527322),(801,26391433494550),(803,1139547611231568050),(807,4169401060404111015983),(808,3481935),(809,436899746758737942),(811,1134987379708313724),(812,107214867234971),(813,1802435),(814,113648177448552962854420534),(815,2398346976349900914710),(816,102266796138550),(817,16980418780),(818,990907379225952402),(820,1139536064882999490),(821,100615448510576),(823,16309330098),(824,1139516821147631770),(826,14496743571),(827,824241204979908742),(828,1597590),(830,292766964349526054),(831,544965794837250073),(834,35737886392342),(835,133056008265914),(836,16711983288),(838,3481969),(840,1441187618644942865),(841,138551350526011),(842,13872496542762679066649),(843,292766964349526058),(844,4612122915974116999197),(845,13872496542762075086873),(846,139101778436253),(848,9335079437474352136386),(849,13557522579),(850,136355885498585),(851,1116992773347090489),(852,120960373448851),(856,1597594),(857,1139544860908855483),(858,14094033031),(859,138555110088899),(860,138548666589208),(861,16309108890),(862,3449191),(863,15101173914),(864,1026944424931434690),(865,14094229639),(866,1026942225169875094),(867,14094540954),(868,1026944424662892738),(870,1026940026146586778),(871,53332219740177),(872,9298280542513307254996),(873,1026944424931295426),(874,136903694032953),(876,14094393483),(879,100617260548230),(880,292766964819116057),(881,1094477526070509718),(882,1094477526070542490),(883,1121530462131003561),(886,16309223574),(887,16980222106),(889,14094508182),(892,851278746333962378),(894,1441220604597829661),(896,1022428728394137754),(897,157234122432534),(898,436897547735875654),(899,1441220604597764125),(900,4464548965583463874585),(902,193521630584920),(904,100067102228534),(905,14497235079),(907,193521630584924),(908,1360143716006092842),(910,136904298954960),(912,139100771664029),(914,133605831155925),(918,1657386792259026961),(923,36574175471427284195876889),(927,1026937276897755330),(931,8929066404872709161106),(932,1950102622337900556),(933,3579082729848245289016),(937,9335079437474217869466),(938,14765482123),(940,3547158),(941,1139516821147566234),(942,2343067),(944,1585335794821431325),(945,14093443095),(949,13872496542763753201720),(950,873796744135131270),(952,14094090374),(954,16309305522),(955,1094498966748709010),(957,837748699420827695),(959,15638012054),(961,124258572648602),(962,138554371571901),(965,1008906378531954727),(966,508942495779250198),(968,102265051283483),(969,138553499009120),(970,183626025934922),(974,9335142475223409205418),(975,1139547061408858300),(976,105564660367424),(977,9187505475537685807239),(979,972892980448002194),(982,1139516821147680944),(992,102265051635847),(993,100062068351030),(994,62128917250074),(995,1013412180471005208),(999,1135043453861634153),(1002,819740354534367366),(1010,16309223559),(1011,120959836577949),(1012,133056746307754),(1016,1094477526137757831),(1017,9335169510015715664027),(1019,102815746203699),(1023,125355869692072),(1026,102266125484147),(1029,1139516821147631786),(1030,1139544861982597307),(1035,684577383084515351),(1036,463901001410535446),(1037,133605964857494),(1039,62128917282838),(1041,1139544308938367149),(1042,1441214007528095791),(1048,292764765258956817),(1049,1657386792259166225),(1050,14351864157160289263626),(1052,53332488683542),(1055,4169401060404111048752),(1059,1292589721595535402),(1062,1135037411111706780),(1065,138554706690072),(1066,138550009200755),(1067,15369650290),(1070,11807051200046479900719),(1071,136904768684089),(1076,93698687838172068329078806),(1077,105565599457344),(1080,13873068538399537184824),(1084,16913416378),(1087,9150422813660022513722),(1090,9298275989428407902297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575554,get4 s2575554 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575554 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131a03fc0cf0099 0x12a2029c07f00a6 0x6428186b3054a 0x14c026804b0642) (w 0x4fa045c85300ff 0x1bb43d3842b043a 0x13c427b86d30566 0x13402980190096)) (q (w 0x107c05d404d8116 0x1fc026807880a7 0x12025c04f0096 0x103c434404d8eea) (w 0x2ec22284270242 0x57440c404f8206 0x12a03cc5e10bb6 0xc84183407f80d2))) (q (q (w 0x2a61d380048117 0x196a05fc3950f3d 0xbb424840c18642 0x1302068c2310472) (w 0x191c00240d78496 0x1a24173843081b3 0x3f60e1800481d7 0x37406f80db089d)) (q (w 0x48e159800481bf 0x12098c3a50009 0xe540be41378c72 0x5661d98004827f) (w 0x120b7c3b50009 0x5d4002417d8572 0x5e60bc800482eb 0x120bbc1770009)))) (q (q (q (w 0xe541a341818d76 0x6ce1ca86a4835b 0x120dfc3950da1 0x1b8c00241c386b2) (w 0x75e2f480048397 0x13520f5c5a70009 0x14bc00241f5872a 0x8761ca823483ef)) (q (w 0x12110c7250009 0xe5419342358eee 0x9561ca874684a3 0x1212bc395097d) (w 0x1f9400242598746 0x976282800484b7 0x1212fc7f10009 0xce400242658c5a))) (q (q (w 0x9e635b800484cf 0x12020c0410009 0x206c002427b8aa6 0xa161ca87e884ff) (w 0x10e2146c3950939 0xe5443c428f872a 0x2160428004853f 0x12094c3950251)) (q (w 0x188c002406180c2 0xa9e4118004854b 0x93a155c2bf0009 0x1b94002424f872a) (w 0xade1d080048567 0x1215cc3950d0d 0x45400242bf8be2 0xb161628004822b))))) (q (q (q (q (w 0x12134c39504d1 0x17400242cd8ab6 0xb76337800480bb 0x1e72012c0250009) (w 0x62400242e1872a 0x26e1ca809a8313 0x120b6c16d0009 0x46c00240f981f2)) (q (w 0xb8e1ca860a8237 0x1217bc3890009 0x1bb400242f98a92 0xc161ca863c85fb) (w 0x161a002c20f0009 0x22142e1420f875e 0xc5e22980bc8623 0x15e2193c0cd00fd))) (q (q (w 0xb9c194833987ae 0x41a194c56f0ad2 0xcfe2b2831d0c9e 0xd8c0cd85570a99) (w 0xcfc0ff85710cba 0x182433482f30ae6 0xb64187833b090e 0x15bc197856b0aee)) (q (w 0xca619483390ad2 0x6ce19c81b30d65 0x15bc2b481f505cd 0x87419c432f8672) (w 0x15a42b782eb05ca 0x3b42b942e5865e 0xb942b581b30aca 0x41c19785770ae2)))) (q (q (q (w 0x3b633082d90652 0x1b240d9c2710549 0xc8c07685690ade 0x109423b805285cb) (w 0xb941dc845b0653 0x31c2b281630186 0x31426785730542 0x86c36a82a28187)) (q (w 0xbb4194845b0942 0x31c2b281630186 0x31426785730542 0xd9407f84488187) (w 0x1d429940c782ae 0x18402d827e81ff 0x15ca030c235009a 0x15ac16c80670c3a))) (q (q (w 0x15a42b781b30d92 0x35c16b415784b6 0x234152826b02ae 0x1cfa0abc123060e) (w 0xbf409882610592 0x148c02c805f05ae 0xa94183803f02ae 0xfe091856f0ad2)) (q (w 0x1894180851f04fd 0x1b042b5833b091e 0xc3c16c85690ade 0x1d740c0405f807e) (w 0xcec247862500be 0x15a42b786c10ad6 0x17e01f830f05b2 0xf642bc8321058d)))))) (q (q (q (q (q (w 0x141c3818425090a 0x148c36c816d0ac6 0x96c01f830f00b2 0x48c02f82fd00ce) (w 0x55e1258190807f 0x60413581d700ce 0xfe02f82fd007e 0x17e0a181ed0b41)) (q (w 0x49a0d9c3f710a9 0x3d40d941398272 0xd441ab825d01ee 0xd4442a825c8367) (w 0x3dc07a81d786ae 0x79c187883e83db 0x3d43d0844b0cc6 0x56c0d985b901ee))) (q (q (w 0x3dc07a87a1020e 0x215a0d9c1ed0b92 0x16d440282dd024a 0x3d407b81b30032) (w 0x3d607b80f503ae 0x3de32c83230cb5 0x17e02f81430af5 0x1e00c80070739)) (q (w 0x49607a82e70f4d 0xba20a1c0f50491 0x3d433441b381ea 0x7b607a863683af) (w 0x2a11ac0f50d91 0x3d4173400b81ea 0x7ae07a81ea8493 0x8720c2c0f50309)))) (q (q (q (w 0x3d425a421d81ea 0xa8e07a86cc84c3 0x1d4a163c0f50d41 0x3d415442dd81ea) (w 0xb9607a85408553 0x8a173c0f50f45 0x3d4362402381ea 0x9fe07a827e85d3)) (q (w 0x212194c0f50ffd 0x3d4008408581ea 0xcbe07a85fc8023 0x1472100c0f50401) (w 0x3d4030433981ea 0x3d607a86c080c3 0x1a5219fc1a108b1 0x11f414943478752))) (q (q (w 0x89c1af4349892e 0x89c2d483490456 0x2a115c54f0452 0x19c0c8402d805a) (w 0x16b20c8c229044e 0xa4c23f821902b6 0x163c11482270a9e 0x64411585670032)) (q (w 0xb2419983fc8323 0x8a60dd800a844f 0x952057c0af04c9 0x952115c0a1025e) (w 0x996033829f0c62 0xb3c186824b00a9 0xb640338265056a 0x15e42ed81070206))))) (q (q (q (q (w 0xf8c0a6405587ae 0xc2409085c3061e 0x50c13887830d7e 0xb642db82d504a6) (w 0x40c08582b109ae 0x15e42ed81ad020e 0x42c15a865707ae 0x7202ac3d700aa)) (q (w 0x137c14582d5003e 0x53c0ae837d04d2 0x18440a6814b0242 0x6b416c80b90852) (w 0x761eb85db0206 0xb5415882530285 0xb642db801d05a6 0x7608383d709ae))) (q (q (w 0x9ac18180d705a1 0x7604682d9003a 0x10d41b0885f0f9d 0x109c1cd86bd06b6) (w 0x7403380bd062e 0x154046809f0cae 0xa7c26b81070206 0xf5c2bc85db05b2)) (q (w 0x1560508254803b 0xa7c00e800f0455 0x7843c2837c803b 0x2f609782730f06) (w 0x2c11481b90621 0x50c13886bf0252 0x1c4c16a82b10972 0x2f432b807b071a)))) (q (q (q (w 0xa7c0d683d70b6e 0x35e16c801d02d2 0x12e40cd82990c09 0x195c03d82d5020e) (w 0x168406b808d0142 0xb6400e801902d2 0x217200ec3d7053e 0x642d082990306)) (q (w 0x10a4212861108b6 0x195c03d81070172 0x23404e809f0142 0x158206bc3d7053e) (w 0x4bc0d881e502e6 0x1ec03b86570d72 0x35c1eb80190b42 0x42e14f819b008e))) (q (q (w 0x4bc095802301c9 0x83414c867c8253 0x4a407d80190b42 0x66c023810b032e) (w 0xa7c06b83d70b6e 0x195c0d680bc82bb 0x4a40ae82010212 0x66c023810b032e)) (q (w 0x35c14f83d70b6e 0x79c3a585c2808f 0x1d5404c830f0646 0x135a04cc0190b42) (w 0x9c419c85610996 0x195c2ed80190b42 0x74023809903fa 0x2f614f83d70b6e))))))) (q (q (q (q (q (q (w 0x7e42b081870791 0x54419c821702aa 0xcec24786030432 0xc3c19583230b86) (w 0x17442a285b707b6 0x1ec05280190b42 0x11c04c81fd0cae 0xac41eb829f003a)) (q (w 0xac412083068133 0xc3404c8308814b 0x26606b80a5017a 0xa7c0f0884d0509) (w 0x48431984d6817b 0x642d080bd0213 0x4242d0410b87ae 0x4261eb80470032))) (q (q (w 0xb540f6823501a9 0x116c23b82930496 0x9c4084820d042e 0x16dc03d810b04d6) (w 0x11c06b80190b42 0x195a023c3d70132 0x9cc05e410983fa 0x2640238109025e)) (q (w 0xf5c06b829f0032 0xba411b4047820e 0x79412a805b060a 0x2661388047053e) (w 0x8d42e184c509ad 0x9ac00e85b70e26 0xc0c32b83d704e2 0x9cc14f8099013e)))) (q (q (q (w 0x182434d409987ae 0x15205ec4270732 0xa7c04c86a3008e 0x8243fb817e80ab) (w 0xe2c0fd828c81af 0x90c35c80d70b42 0x195c38982b10286 0x11c2bc85b700aa)) (q (w 0x264351828507ae 0x2f433f4055853e 0x95405ec08d0b4a 0x6cc12486b90ac2) (w 0x15e400e85b700aa 0x26435183d7008e 0x1f142e14055853e 0xbbc1a040d7811a))) (q (q (w 0x1c742b080bd0a02 0xa1c26b830901ae 0x11c2bc801d04d2 0x15404c828507ae) (w 0x1ae405e826480ab 0x50c129824305aa 0x15e400e87130562 0x16dc0728107008e)) (q (w 0x15414f812f07ae 0x170c08e86b88133 0x16dc04c82350366 0x176c08184d70d46) (w 0x11c2bc829f020e 0x764027409987ae 0x6fc3bf806704ca 0x92438982b10286))))) (q (q (q (q (w 0x176c08180990ac2 0x39408380470af2 0x4bc1eb85b70d46 0x176a04cc055053e) (w 0x11c2bc80b9108e 0xf5c02a81070242 0x93a05ec309011a 0x26604c80bd047e)) (q (w 0x135c2ed822f0e31 0x7404c82ed0b86 0x41c09080470af2 0x135a04cc05507ae) (w 0x176c35e8609072e 0x2642b083d7003a 0x40c2ed401d8886 0x11c2bc801d0133))) (q (q (w 0x15e200ec3d7020e 0xf5c08380470132 0x41c090801d029a 0xde402a401d80aa) (w 0x7b406a401d803a 0xe141388284808f 0x2661a7828480ab 0x8ec014829d055d)) (q (w 0x2f611c8231047a 0x48c0c4831f0469 0x42606284da81af 0x42e03882f50ce9) (w 0x4ac1c383010509 0x4760dd800b091a 0x17d2094c37303a9 0x5b40d8820f0f22)))) (q (q (q (w 0x5762cd803d0bbe 0x9cc3aa812f0131 0x26626b80390142 0x6404c82f902b9) (w 0x1dc27d866b00ce 0x1b7c09186c282bb 0x5a60ae81750396 0x12040e280890635)) (q (w 0x79c23481970e12 0x1c141fe829b052e 0x88416484fb06e2 0x9c40a181b30576) (w 0x92c01385bd04d6 0xb640eb8085058e 0xbf437982d70ee2 0x11429c85df07b2))) (q (q (w 0x171c0b4803d0b0e 0x57400c859b0b5e 0x92c30340898322 0x1bcc16b82dd058e) (w 0x1c8406a41698b5e 0x90c175828f0252 0x9c40a18339071a 0x133426b815d0032)) (q (w 0x22401c80990b5e 0x1be408e87f28253 0x1334094869d0612 0x5a415880990b5e) (w 0x2240ae84d70072 0x75c12180d4823b 0x642d78321065a 0x133426b811d0253)))))) (q (q (q (q (q (w 0x22401c80990b5e 0x48402a8046823b 0xb541318417029a 0x166c2d780270252) (w 0x135c2a381070032 0x6540cd819901f6 0x5740448039023a 0x9c0fe80e2804f)) (q (w 0x22404c811d0332 0xe2013c5af02ba 0x16407e4047813e 0x16f2023c04700b3) (w 0xbc407a85df0b2e 0xb3a044c30f05b2 0x50c044809982ae 0x13ec09883a90596))) (q (q (w 0x9fc033807100b6 0xc3413586c7002e 0x15cc0be8047060e 0xc8401785bc80b7) (w 0xc1c004804501b2 0x5f402d8177008e 0x4dc38080a8808b 0xc3402280170012)) (q (w 0x116007804702fa 0x1b1c174405b8072 0x5c3b686a9008e 0x16c031800f0012) (w 0xc341bc81e480b7 0x11e15a805b008e 0x3c00b876d0ee1 0x32426d400f8012)))) (q (q (q (w 0x114023803880b7 0x11e03882d2808b 0x11a2031c1910811 0x64423640d98322) (w 0x4760c883fe81c7 0xc4a094c1911069 0x64404a41378322 0x43e0c8810e812b)) (q (w 0x4d20abc19109a5 0x64404141358322 0x5760c882068107 0xaca000c1910001) (w 0x11424f40af815e 0x1bc02081e482d3 0x33419a416d82d2 0x1b1c03e875b0482))) (q (q (w 0x48c0378041060e 0x5b40b48179000e 0x1bc13f40078032 0x16a003c00702d3) (w 0xb6417b85bd0d9e 0x5bc17d405b84b6 0xc3c0ff81eb07f2 0xcdc3b0833b0bc2)) (q (w 0x96c16c81230b5e 0x2142de416d800e 0x1694212848502da 0x16bc379805b09f6) (w 0x1c09180190ae6 0x5b6175808480b7 0x5be003825b0b5e 0x7ac1fc83470bbd))))) (q (q (q (q (w 0xcec2f0830f03fe 0x12140b785bd0ec2 0x13ec21384250c12 0x16c0338075016e) (w 0x16bc28a825b05b2 0x23400380190ae6 0x4ec098405b813a 0x22419d83a9091e)) (q (w 0x13ec2de85df034e 0xc3c17280f5024a 0x1b1c16c806700ea 0x96c186827f060e) (w 0x1c004805b0246 0x1e2d780190ae6 0xc1c033830f1071 0x96c16c812304fe))) (q (q (w 0x21c056833a80b7 0x109c2128421090a 0x68403486e10b4a 0x5d403d8198810f) (w 0x178413882c68113 0xb340d981110d32 0x145404384fb0486 0x16bc02d808d013a)) (q (w 0xb642de80070b36 0x1b0c044857304b6 0x6cc04c40078246 0x10413582b300fa) (w 0x127c18686c700ce 0x16bc003806f02d2 0x262003c0450246 0xc34183826b01ea)))) (q (q (q (w 0x10609180070b5e 0x104037816d04b5 0x10603380070b5e 0x1c020816d05f9) (w 0x3d413140078b5e 0x16e09183068083 0x1782037c0f900c1 0x642d081750162)) (q (w 0x1f60e381070b1a 0x5d412f82c50329 0x22608e8404810f 0x1ac204cc29d0051) (w 0x8c407480a903b6 0x2f429940a981ca 0xf5c32d85b70642 0x168a054c0a901ca))) (q (q (w 0x16dc15b802f0182 0x8c407482ab07b2 0x39405482e30a4e 0x2b607b86b08153) (w 0x2f632d832d0991 0x162c43f859709d5 0x3d603880fe81cb 0x96207bc04b09e5)) (q (w 0x50a07fc0e901ce 0x3f2088c6790de6 0x4fc0f1407180e2 0x3a404d806081fb) (w 0x460508010823b 0x532092c1dd0b25 0x38a098c0dd01b6 0xc5419e40e385b6)))))))) (q (q (q (q (q (q (q (w 0x55c041413b852e 0x4ec0d4840d0107 0x1c5c094861a82d3 0x4da055c0ab0122) (w 0x4de329862105be 0x187c13682df01c5 0x2ac09b812908f6 0x7bc0b0815f080a)) (q (w 0x2ae0bd821b03e6 0x13607380e90099 0x14ea036c06d0175 0x9e206dc0db028e) (w 0x47c1df40e3817a 0x942073c10702b6 0x1cc0ad844901f6 0xd8c1f881070012))) (q (q (w 0x161414e873709d6 0x41405540098b0e 0x142400080090ac6 0xec1ef829d0136) (w 0xf6c2c385250b02 0x6a004c29f048a 0x8541c78393027a 0x6e1b181ab035e)) (q (w 0xf6c05983ef020d 0xea4018803906c6 0x2ae14f82b907f2 0xb0c25580a70e91) (w 0x134415081630e5a 0xfec1bf80ab0196 0x26c28482b903ce 0xe41b183db053e)))) (q (q (q (w 0xfd41e5409b8062 0x117c304868d0ed6 0x29e1b1821708ba 0x39c268815d0785) (w 0x2cc0d880cb020e 0xe41b1809b014e 0xae414f85810a4a 0x2401d83db0062)) (q (w 0x15c287400990d6 0x1ec1f840318116 0x9ac0db857e8073 0x9fc0c0808b00ce) (w 0x242c6808d0246 0x15e01c827e8077 0x146404dc32d00b5 0x15a053c093011a))) (q (q (w 0x48c01840ab811a 0x24c04680a70156 0x29e0da85e08063 0xc601d80090062) (w 0x197c055c06704fd 0x47e2aa850701d3 0x179c04081a301d1 0x734018811f0136)) (q (w 0x23401d809303a2 0x32c26c40318012 0x17d201dc5bb09f2 0xc8406b40818392) (w 0xdc411381108127 0xb1c0f3866504e2 0x1bcc02c817b03ae 0xfc030827f05fa))))) (q (q (q (q (w 0x199202cc0bd0246 0x2642bf8321018a 0x10a4346883309a2 0x7f42c383630172) (w 0x26e2c2858b0246 0xc404d81b5004d 0x3bc152409b8012 0x1bcc16b81850496)) (q (w 0xfc402b80390f82 0x29c2c640578246 0x2642e0409b8136 0x2642c340a78bbe) (w 0x16403380810afe 0x109422d80a70346 0x16601f81230172 0x1c5c16c830f0311))) (q (q (w 0x24c02c40e98e1a 0x2404d8031017a 0x123c30184ba80b3 0xc3c195833b0326) (w 0x6cc2e18271054a 0x140417e82d905de 0x68c040806700d2 0x16342f385b70af2)) (q (w 0x24018809b00b2 0x1ec13985268063 0x23413f818103fa 0x162c071805680b3) (w 0x17c05985f480af 0xba4191806700ee 0x15c3c980d7063e 0x16407183df0246)))) (q (q (q (w 0xc41ec80090062 0x1d4038811c80af 0x3941f2870880b3 0x15fc19a805900ca) (w 0xc3c2b1858b07be 0x17c2f9817a80b3 0x9cc05280590646 0x60402d86c700ce)) (q (w 0xc41ef812304fe 0x15c2b1858b0012 0x18244384059811a 0x2dc2fa842707ca) (w 0x15c02c81050062 0xa94195850880b3 0x6cc2bf82710d32 0xbf427582d905de))) (q (q (w 0x2402c806700d2 0x4142b1857d0062 0xc601883d900ae 0x166c00481230131) (w 0x15e01885930062 0x2434985910125 0x2601880570af6 0x11dc247862500a5)) (q (w 0x93406c4031890a 0x9bc32884730522 0x14e05d850d0852 0x5640f581e9079d) (w 0x73c21140578246 0x122a02cc317016a 0x16ac074405f865a 0x1de04680aa80cb)))))) (q (q (q (q (q (w 0x10942ea848500c9 0x1dc0e880bb097a 0x16ea032c3db03a6 0x74c03b8065097a) (w 0x1402032c3db03a2 0xe041b881b300be 0x17e0918185054a 0x1bcc02f87c10ee1)) (q (w 0x2ac030812305fa 0x19c33c80690032 0xf8202fc3d907b6 0x12141ed805901d2) (w 0xf6c15580b7084a 0x1e2c02c4061820e 0x64032805f00c2 0x641ed803f020e))) (q (q (w 0x1124064877a80b3 0x161c1b1857f01e2 0x41c081803d0b16 0x158c03484eb0b0a) (w 0x14a02fc0590032 0x143415e8277006e 0x3c440f861d088a 0x161c2bf858100be)) (q (w 0x642b181070206 0xc9c01bc0590b0a 0x16600c856300a7 0x190c25187c70ef5) (w 0x162c02c81070206 0x642c28563007a 0x14c01f4059806e 0x1e405140538032)))) (q (q (q (w 0xf6404980cf020e 0x2b402c83db00a6 0xf6c00c803f006e 0xad4023403780b2) (w 0x14e0cf840c808f 0x124c0c6876306bd 0x2202cc103089a 0x3ac3d04009806e)) (q (w 0x2601e8008806f 0x20a01ec24b05a9 0xfc4299405f8276 0x1960e3800880c3) (w 0x2203bc30b0011 0x4bc00440798256 0x206050800880f7 0x22041c09f0011))) (q (q (w 0x784004409b813a 0x27e0f18008813b 0x22050c1df0011 0x79400440a3840a) (w 0x2ae0328126814b 0x22056c1ff0011 0x80c00440b383f6 0x2f63aa8008816b)) (q (w 0xf7206bc0650865 0x7dc00440d980ca 0x39624a800881c7 0x22077c7ad0011) (w 0x1c8400440f184ae 0x47636c8008820b 0x2208fc2670011 0x203400441278966))))) (q (q (q (q (w 0x4ae13d80088253 0x252097c80b0011 0x1f9c004409580ca 0x4ee1598008826f) (w 0x2209ec28d0011 0x5cc0044147857e 0x45608a800882b3 0x5c20aec2550011)) (q (w 0x2c4004415f80ca 0x5862da80088163 0x22012c0250011 0x6f4004416385c2) (w 0x3e607c800882db 0x2208dc11b0011 0xbe4004416f8ce2 0x5ce153800882e3))) (q (q (w 0x220bac25f0011 0x19409c404f809e 0x4e60fa800880cb 0x220bbc2290011) (w 0x1a8c00440af815e 0x5f634e800882f3 0x2202ec05d0011 0x1c004407d80fa)) (q (w 0x21e0438008800f 0x2207ec0fd0011 0xcb401940098022 0x3fa008c0a302fa) (w 0x16091806f000a 0x4440eb8281058d 0x18425740338de6 0x1be0f3809c80c3)))) (q (q (q (w 0x30c28387070af1 0xbb417e40a38aca 0x204241411180ce 0x1b4044417d8106) (w 0x166c0bd85de80db 0x58c13040898ae6 0xdcc093417b814a 0xc1400740bf817e)) (q (w 0x3e00e816f027e 0x462054c2430151 0x2a418e81250c9e 0xc2418781d702f2) (w 0x41c090807b06f2 0xc841bc83088153 0x184c0a640a98152 0x2a41f0808908b6))) (q (q (w 0x2a6090810703ce 0x2a405080bf027d 0xd72050c01d001e 0x13b435e81b3007a) (w 0x53403380690886 0x167c2b28103088a 0x29a01ec1070b32 0x68c04f83050116)) (q (w 0x116c412862f03ce 0x6a045c42d0c26 0x43c31986970956 0x14842b685710aee) (w 0xf40ad83df0116 0x284083800f00aa 0x79c22d80888037 0x1140a680fd0c26))))))) (q (q (q (q (q (q (w 0x41c007801b07c2 0xa740a2401b8142 0x6cc16a85930496 0x10d427680670196) (w 0x41c2b2810308b2 0x26418280a4807b 0xf418e80cb0b26 0x1594081836308ae)) (q (w 0x3c02a85990b3e 0x50202ac0a1020e 0x421f803b00ca 0x25434685c500c6) (w 0x40c080806b006a 0x8b4342860508be 0x3741ef81a30c5e 0x6083815b069a))) (q (q (w 0x176433e81e70279 0x284083815b0002 0x15aa000c0550036 0xe4c14a87c304ea) (w 0x15dc08783630956 0x42b6857101da 0x1540ad801b01ba 0x1140ae4001820e)) (q (w 0x600e80a10002 0x13b400dc32f01d5 0x1e43d0844500d2 0x40c37780010242) (w 0x41c00785650b32 0x2d40e087a08077 0x42c12380fd0286 0x1594377806909da)))) (q (q (q (w 0x27c05a803680ab 0x66c207818f02d6 0x15405d8435084e 0x16642b281030076) (w 0x1bbc000800f020e 0xee0cd80ea806f 0x18ac309845b0c5e 0x156083815b0dde)) (q (w 0x7cc047809100d9 0x104c34b863f033a 0x4422386330a26 0x15429b85c5085a) (w 0x48403c8329021a 0x41c01b815b0002 0x3f415a80328023 0x19f403381e7064a))) (q (q (w 0x41c0ad81070c86 0x13e4085815c8067 0x440198103069a 0x41c01b815b0002) (w 0x1c4401d86328023 0x1bbc000812100f2 0xce0088107006e 0x41c0ad806f0d2d)) (q (w 0x11d412584e48077 0x19c01a813505aa 0x18bc342860508b6 0x41c075819b02b6) (w 0x11fc01d817b0a42 0x15b40768033021e 0x1bbc00080110a42 0x46083803702b6))))) (q (q (q (q (w 0x5419f801b09f5 0xf842b9800100f2 0x41c377800f0b36 0x44022815d0022) (w 0x33c2fd4001803a 0x13e433f83990d36 0x4fc097400f8192 0x560a681210023)) (q (w 0x1c4c1b782ff07f5 0x6e0568249027a 0xf1431f81210279 0x5f400d85d9001e) (w 0x182430880150206 0x39405c84270852 0x2340d68107015a 0x7b4200400f8106))) (q (q (w 0x6e09f80b0802b 0x20c08385d50b32 0xce000801d001e 0xac121801f0559) (w 0xcfc27d80e70366 0x17bc0a7859b093e 0xef4373401f820e 0x50c09e800b0606)) (q (w 0x394124818b0e26 0x52015c163035a 0x167c1ae803d0496 0x7c0ad852b0056) (w 0x17bc09081630092 0xcc081814b029a 0x109c21486bd0c22 0x20400780e50172)))) (q (q (q (w 0x6b4083809b0106 0x3e00e8001011a 0x15da008c0830021 0xb9c274856b0c2a) (w 0x3bc06480cf0336 0x5242f6814f099e 0x1844008812100f2 0x41c04680b90852)) (q (w 0x4604080830a46 0x1594083801b0ae5 0x15c42b980830022 0x6000801d001e) (w 0x3e06e80db0a51 0x46139807b0509 0x1874286827702ad 0x4dc283401586ee))) (q (q (w 0x1c5c18c826b061e 0x6e247847f0f2a 0x41200fc30f0179 0x7c295402b80ee) (w 0xac401883390e2e 0x4b409c80290492 0x7f400c859b0b26 0x14b4004401f8002)) (q (w 0xb5419c82250cee 0x2c412481590316 0x41c0fe80270272 0x74000801f0013) (w 0x66c01183b0803f 0x50c121811309da 0xfc401c80990562 0x8e00c859f0b26)))))) (q (q (q (q (q (w 0x64030834501a9 0x272014c02b03fa 0x2f4040801107e6 0xa4130401180f6) (w 0x3c409c80230162 0x400f81070022 0x7e00e8001004e 0x6400480110a55)) (q (w 0x740b6817703fa 0xaa4010863a8013 0xd0410f82b1043a 0x6401580410642) (w 0x74000801f0012 0x5540b481f08003 0x116c242805f02a2 0x46062820a8013))) (q (q (w 0x7600c802f0b25 0x36200fc00100ad 0x41c0ad8001026a 0x18bc22d8613001e) (w 0xc741ef81070226 0x3e0008007003e 0x862b284670b31 0x3c011c0010125)) (q (w 0x8601084ec801f 0x74089819b02e9 0x484046813a803b 0x56c00086330c0a) (w 0x12b40434027820e 0x56c013819b0236 0x740038001020e 0x23408a401d8002)))) (q (q (q (w 0x405d80b900ce 0x4049801c804f 0x15e2007c01f001e 0x8b440b878b0036) (w 0x843c6862f0c06 0x40038107001e 0x25c04d805a8037 0x15942768377061e)) (q (w 0x7600080070b26 0x10943c5848501d1 0x408380bb0c86 0xbf404c8212803f) (w 0x400f80670246 0x4003810702b6 0x6e007801b003a 0x10f40af80030155))) (q (q (w 0x4cc207842f031e 0x40c1988427088a 0x69403f819f0882 0x159427685990042) (w 0x41c00085290b2a 0x30c37e85068007 0x441e3401d8af2 0x85c00e84350206)) (q (w 0x2ec418842508b6 0x4403f803e8023 0xc0078001020e 0x68402540118036) (w 0x28c0ad8572803b 0x2ec212845b003a 0x1a9c0008111020e 0x6c0018011001e))))) (q (q (q (q (w 0x14ac01282d68007 0x7f40b881230086 0x22008c0030002 0x26c28784e10a22) (w 0x85c10d81e7028e 0x4c4212845b0dfa 0x401384290c22 0x4840574009820e)) (q (w 0x3cc07d8211029a 0x4071811f010e 0x66c004401b820e 0x9c21486110036) (w 0xc008800100fa 0x42442e4009801e 0x6c0cd862f0d22 0x10a4212861108b6))) (q (q (w 0x3c0088107004e 0x16ea001c0030012 0xdac12e40098132 0x116427f400f8252) (w 0x40c02c84b10ed6 0x59c0b281608023 0xea4008819b0446 0x3840698009001e)) (q (w 0xac09180d708de 0x1c05683df020e 0xfc001800100ae 0x8c00080030032) (w 0x6041ba80f8801f 0xbf412d87a70faa 0x409180030032 0x2cc01680508023)))) (q (q (q (w 0x52c02786b5029e 0xcec30882c10a66 0x1d6405b848f0852 0x41c081800300d2) (w 0x7604c80f68037 0x234041830f0036 0xa8c1c082890506 0x4416c82f10492)) (q (w 0x1c091811d0012 0x54c029401b8002 0x116400a80df018e 0x1a4083829d003e) (w 0x6400d803e802b 0x17e200dc0010006 0x12641ad834b002a 0x41c08180690eb2))) (q (q (w 0x240028343003a 0x3c00c8123023a 0x6c0008003000e 0xc00c8001007e) (w 0x21417580108007 0x3d2001c0030002 0x474007c067022e 0x48c17e80070312)) (q (w 0x46000800305ea 0x48c085811d0099 0x560008003059a 0xc17e800f0311) (w 0x3e0008123023a 0xb5c125827d06bd 0x1407f834300ea 0x9c436382c7011a))))))))) (q (q (q (w 0x2400781b305e6 0x48c0038071023a 0x41c00880030002 0x1c5a002c001007e) (w 0x85c2c9859b012e 0x9a003c45b090a 0x4ac0f38007084a 0x454005809b02e6)) (q (w 0x5d403983450336 0x140b8805d00c2 0x1e00180010022 0x47407f40098046) (w 0xbdc1778123008e 0x1c00480030002 0x640024001802a 0xc00080cd0002))) (q (q (w 0x2001c2330003 0x8c40004005801a 0x2611e8000800f 0x2005c0130001) (w 0x2642d1400d802e 0x2c24f8001000e 0x70a002c00d000a 0x3042db83d701a2)) (q (w 0x2400180070002 0xa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h39 h55 h59 h61 h79 h80 h90 h95 h107 h109 h117 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2575554 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1534,Z3318,(R u1 Z8 1)⟩,⟨Z573,(R u98 Z1937 98),Z3745,Z573⟩,⟨Z934,(R u109 Z2311 109),Z3939,Z934⟩,⟨(R u18 Z1290 18),Z2768,Z4057,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u80 Z1649 80),Z3434,(R u65 Z127 65)⟩,⟨(R u109 Z664 109),(R u39 Z2021 39),Z3826,(R u109 Z664 109)⟩,⟨Z1023,(R u109 Z2358 109),Z3983,Z1023⟩,⟨Z1400,(R (R Z2959 u123 123) u125 125),Z4078,Z1400⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1736 98),Z3536,(R u65 Z239 65)⟩,⟨(R u80 Z815 80),(R u98 Z2145 98),Z3871,(R u80 Z815 80)⟩,⟨(R u82 Z1107 82),(R (R Z2482 u111 111) u128 128),Z4012,(R u82 Z1107 82)⟩,⟨Z1440,Z3071,Z4139,Z1440⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1827 98),Z3618,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2241,Z3918,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1200,Z2647,(R Z4033 u87 87),Z1200⟩,⟨(R (R Z1497 u95 95) u125 125),(R u61 Z3182 61),(R Z4164 u120 120),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1542,Z3325,(R u65 Z25 65)⟩,⟨(R u80 Z598 80),(R u98 Z1949 98),Z3761,(R u80 Z598 80)⟩,⟨Z951,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3945,Z951⟩,⟨(R (R Z1363 u31 31) u59 59),(R u117 Z2789 117),Z4062,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R Z165 u2 2),(R u34 (R u1 Z1666 1) 34),Z3464,(R Z165 u2 2)⟩,⟨Z680,Z2052,Z3831,Z680⟩,⟨Z1057,(R u109 Z2363 109),Z3987,Z1057⟩,⟨Z1406,Z2965,(R Z4091 u115 115),Z1406⟩⟩,⟨⟨(R Z298 u66 66),(R u98 (R Z1745 u66 66) 98),Z3543,(R Z298 u66 66)⟩,⟨(R u80 Z820 80),(R u98 Z2157 98),Z3896,(R u80 Z820 80)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R u34 (R u18 Z2551 18) 34),(R Z4017 u87 87),(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨(R u61 Z1454 61),(R (R Z3094 u59 59) u64 64),(R Z4146 u120 120),(R u61 Z1454 61)⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1839 98),Z3635,(R u15 Z518 15)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2253 107),Z3923,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z2696 u115 115) u120 120),Z4037,(R (R Z1231 u87 87) u120 120)⟩,⟨Z1503,(R u61 Z3186 61),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1552 u90 90),Z3335,(R u65 Z29 65)⟩,⟨(R u15 Z620 15),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3771,(R u15 Z620 15)⟩,⟨(R u18 Z981 18),Z2341,Z3953,(R u18 Z981 18)⟩,⟨Z1370,(R (R Z2883 u55 55) u64 64),Z4066,Z1370⟩⟩,⟨⟨Z186,(R u98 (R u65 Z1694 65) 98),Z3491,Z186⟩,⟨(R u80 Z701 80),(R u109 (R u107 Z2091 107) 109),Z3858,(R u80 Z701 80)⟩,⟨(R Z1070 u87 87),Z2369,Z3992,(R Z1070 u87 87)⟩,⟨Z1413,Z2990,Z4097,Z1413⟩⟩,⟨⟨Z402,(R Z1770 u43 43),Z3577,Z402⟩,⟨(R u80 (R Z824 u79 79) 80),(R (R u107 Z2218 107) u111 111),Z3902,(R u80 (R Z824 u79 79) 80)⟩,⟨Z1184,(R u98 (R u82 Z2577 82) 98),(R Z4021 u87 87),Z1184⟩,⟨(R u61 Z1466 61),(R (R Z3119 u123 123) u128 128),Z4151,(R u61 Z1466 61)⟩⟩,⟨⟨(R u107 Z542 107),(R u117 (R u109 Z1886 109) 117),Z3661,(R u107 Z542 107)⟩,⟨(R u82 Z902 82),(R u107 Z2257 107),Z3927,(R u82 Z902 82)⟩,⟨Z1260,(R u117 Z2732 117),(R Z4044 u115 115),Z1260⟩,⟨Z1513,Z3222,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1630 u16 16) u31 31) u64 64),Z3352,(R (R u65 Z34 65) u66 66)⟩,⟨Z652,(R u39 Z2014 39),Z3792,Z652⟩,⟨(R u82 Z1000 82),Z2345,Z3959,(R u82 Z1000 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u61 Z2919 61),(R Z4073 u115 115),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1730 98),Z3498,(R u65 Z225 65)⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u109 Z2109 109),Z3864,(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1083 18),(R (R Z2456 u47 47) u64 64),(R Z4006 u115 115),(R u18 Z1083 18)⟩,⟨Z1428,(R Z3013 u90 90),Z4134,Z1428⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1813 34),Z3613,(R u65 Z443 65)⟩,⟨Z830,Z2223,(R Z3912 u115 115),Z830⟩,⟨Z1190,(R (R Z2615 u55 55) u59 59),(R (R Z4028 u87 87) u115 115),Z1190⟩,⟨Z1481,(R u63 (R u61 Z3128 61) 63),(R Z4156 u115 115),Z1481⟩⟩,⟨⟨(R u107 Z554 107),(R u34 Z1917 34),Z3683,(R u107 Z554 107)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2266,(R Z3934 u115 115),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1280,(R u119 (R u117 Z2742 117) 119),Z4049,Z1280⟩,⟨Z1525,(R (R Z3226 u125 125) u128 128),Z1525,Z1525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1535,Z3319,(R u1 Z12 1)⟩,⟨Z574,(R u98 Z1942 98),Z3756,Z574⟩,⟨Z935,(R u109 Z2320 109),Z3942,Z935⟩,⟨(R u18 Z1299 18),(R Z2778 u53 53),Z4058,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1654 u95 95) u128 128),Z3445,(R u65 Z128 65)⟩,⟨(R Z665 u79 79),Z2025,Z3828,(R Z665 u79 79)⟩,⟨Z1025,(R u109 Z2359 109),Z3984,Z1025⟩,⟨Z1401,(R (R Z2960 u123 123) u125 125),Z4086,Z1401⟩⟩,⟨⟨Z249,(R u98 Z1737 98),Z3539,Z249⟩,⟨(R u80 Z816 80),(R u98 Z2148 98),Z3872,(R u80 Z816 80)⟩,⟨(R u82 Z1115 82),Z2488,Z4014,(R u82 Z1115 82)⟩,⟨(R Z1441 u90 90),Z3091,Z4140,(R Z1441 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1828 98),Z3619,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2242,Z3920,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1202,Z2652,Z4034,Z1202⟩,⟨(R Z1498 u125 125),(R u61 Z3183 61),Z4165,(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1546,Z3327,(R u65 Z26 65)⟩,⟨Z615,(R u98 Z1950 98),Z3762,Z615⟩,⟨(R (R Z966 u87 87) u115 115),(R (R u109 Z2327 109) u125 125),Z3946,(R (R Z966 u87 87) u115 115)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2805 u120 120),Z4063,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z172,(R u34 (R u1 Z1669 1) 34),Z3465,Z172⟩,⟨Z681,Z2055,Z3832,Z681⟩,⟨(R u117 Z1058 117),(R u109 Z2364 109),Z3988,(R u117 Z1058 117)⟩,⟨Z1407,Z2969,(R Z4092 u115 115),Z1407⟩⟩,⟨⟨(R (R Z374 u7 7) u16 16),Z1746,Z3559,(R (R Z374 u7 7) u16 16)⟩,⟨(R u80 Z821 80),(R u98 Z2160 98),Z3899,(R u80 Z821 80)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),(R Z4018 u87 87),(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨(R u61 Z1456 61),(R (R Z3096 u59 59) u64 64),Z4147,(R u61 Z1456 61)⟩⟩,⟨⟨(R u15 Z524 15),Z1852,Z3639,(R u15 Z524 15)⟩,⟨(R u18 Z890 18),(R u107 Z2254 107),Z3924,(R u18 Z890 18)⟩,⟨Z1235,(R u119 (R u117 Z2727 117) 119),Z4041,Z1235⟩,⟨Z1504,(R u61 Z3187 61),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1606,Z3337,(R u65 Z30 65)⟩,⟨(R u15 Z621 15),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3784,(R u15 Z621 15)⟩,⟨(R u82 Z997 82),Z2342,(R Z3955 u115 115),(R u82 Z997 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2884 u55 55) u64 64),Z4070,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 (R u65 Z1695 65) 98),Z3493,(R Z191 u66 66)⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u109 (R u107 Z2102 107) 109),Z3860,(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31)⟩,⟨(R u18 Z1077 18),Z2374,Z4000,(R u18 Z1077 18)⟩,⟨Z1425,Z2992,Z4098,Z1425⟩⟩,⟨⟨Z406,(R u107 Z1781 107),Z3578,Z406⟩,⟨(R u80 (R Z825 u79 79) 80),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3903,(R u80 (R Z825 u79 79) 80)⟩,⟨Z1186,(R u98 (R u82 Z2583 82) 98),(R Z4025 u87 87),Z1186⟩,⟨(R u61 Z1467 61),(R (R Z3120 u123 123) u128 128),Z4152,(R u61 Z1467 61)⟩⟩,⟨⟨Z546,(R u117 (R u109 Z1898 109) 117),Z3665,Z546⟩,⟨(R u82 Z906 82),(R u107 Z2258 107),Z3931,(R u82 Z906 82)⟩,⟨Z1273,(R u117 Z2736 117),(R Z4046 u120 120),Z1273⟩,⟨Z1514,Z3223,Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1631 u16 16) u31 31) u64 64),Z3395,(R u1 Z102 1)⟩,⟨(R u109 Z653 109),(R u39 Z2016 39),Z3813,(R u109 Z653 109)⟩,⟨(R u82 Z1007 82),(R Z2354 u45 45),Z3960,(R u82 Z1007 82)⟩,⟨Z1394,(R u61 Z2930 61),(R Z4075 u120 120),Z1394⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1731 98),Z3517,(R u65 Z231 65)⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),Z2117,Z3866,(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1089 18),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4009 u120 120),(R u18 Z1089 18)⟩,⟨Z1429,(R Z3015 u90 90),(R Z4135 u115 115),Z1429⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1814 34),Z3614,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2235,(R Z3914 u120 120),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1191,(R (R Z2616 u55 55) u59 59),(R (R Z4030 u87 87) u120 120),Z1191⟩,⟨Z1490,(R u63 (R u61 Z3137 61) 63),(R Z4157 u115 115),Z1490⟩⟩,⟨⟨(R u107 Z558 107),(R u34 Z1922 34),Z3684,(R u107 Z558 107)⟩,⟨Z917,Z2275,(R Z3936 u120 120),Z917⟩,⟨(R Z1282 u90 90),(R u117 Z2745 117),Z4050,(R Z1282 u90 90)⟩,⟨Z1528,(R (R Z3227 u125 125) u128 128),Z1528,Z1528⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1536,Z3321,(R (R u1 Z18 1) u2 2)⟩,⟨Z585,(R u98 Z1943 98),Z3758,Z585⟩,⟨Z936,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3943 u87 87),Z936⟩,⟨(R u18 Z1303 18),(R u117 Z2787 117),(R Z4059 u115 115),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1659,Z3460,(R u65 Z129 65)⟩,⟨Z671,Z2028,Z3829,Z671⟩,⟨Z1037,(R u109 Z2361 109),Z3985,Z1037⟩,⟨Z1402,(R (R Z2961 u123 123) u125 125),Z4089,Z1402⟩⟩,⟨⟨Z261,(R u98 Z1739 98),Z3540,Z261⟩,⟨(R u80 Z818 80),(R u98 Z2151 98),Z3881,(R u80 Z818 80)⟩,⟨(R u82 Z1120 82),(R Z2513 u53 53),Z4015,(R u82 Z1120 82)⟩,⟨(R Z1446 u90 90),(R (R Z3092 u59 59) u64 64),(R Z4141 u115 115),(R Z1446 u90 90)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z1836 98),Z3620,(R (R Z510 u66 66) u90 90)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2250 107),Z3921,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1222,Z2654,Z4035,Z1222⟩,⟨(R (R Z1499 u95 95) u125 125),(R u61 Z3184 61),Z4166,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1547 u90 90),Z3328,(R u65 Z27 65)⟩,⟨Z618,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3763,Z618⟩,⟨Z970,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3948,Z970⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2880 u55 55) u64 64),Z4064,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z173,(R u98 (R u65 Z1689 65) 98),Z3467,Z173⟩,⟨Z690,(R (R Z2058 u103 103) u120 120),Z3849,Z690⟩,⟨(R u117 Z1059 117),(R u109 Z2365 109),Z3990,(R u117 Z1059 117)⟩,⟨Z1411,Z2977,(R Z4095 u120 120),Z1411⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R u39 Z1752 39),Z3572,(R (R Z377 u7 7) u16 16)⟩,⟨(R u80 Z822 80),(R u107 Z2200 107),(R Z3900 u87 87),(R u80 Z822 80)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u34 (R u18 Z2560 18) 34),(R Z4019 u87 87),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R u61 Z1457 61),Z3112,Z4148,(R u61 Z1457 61)⟩⟩,⟨⟨(R u15 Z529 15),(R u39 Z1856 39),Z3641,(R u15 Z529 15)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z2255 107),Z3925,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1236,(R u119 (R u117 Z2729 117) 119),Z4042,Z1236⟩,⟨Z1510,Z3220,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1617,Z3339,(R u65 Z31 65)⟩,⟨(R Z643 u45 45),Z2011,Z3787,(R Z643 u45 45)⟩,⟨(R u82 Z998 82),Z2343,(R Z3957 u120 120),(R u82 Z998 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2912,Z4071,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1723 34),Z3495,(R u1 Z211 1)⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u109 (R u107 Z2103 107) 109),Z3861,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨(R u18 Z1081 18),Z2381,Z4003,(R u18 Z1081 18)⟩,⟨Z1426,Z2997,Z4100,Z1426⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1795 u103 103) u115 115),Z3579,(R u1 Z417 1)⟩,⟨(R u80 (R Z826 u79 79) 80),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3905,(R u80 (R Z826 u79 79) 80)⟩,⟨Z1187,(R u98 (R u82 Z2586 82) 98),(R Z4026 u87 87),Z1187⟩,⟨Z1478,(R (R Z3122 u123 123) u128 128),(R (R Z4154 u115 115) u120 120),Z1478⟩⟩,⟨⟨(R u107 Z547 107),Z1905,Z3670,(R u107 Z547 107)⟩,⟨(R u82 Z909 82),(R u107 Z2259 107),Z3932,(R u82 Z909 82)⟩,⟨Z1274,(R u119 (R u117 Z2738 117) 119),Z4047,Z1274⟩,⟨Z1515,(R (R Z3224 u125 125) u128 128),Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u80 Z1644 80),Z3397,(R u65 Z118 65)⟩,⟨(R u109 Z654 109),(R u39 Z2019 39),Z3817,(R u109 Z654 109)⟩,⟨(R u82 Z1009 82),(R u109 Z2356 109),(R Z3981 u87 87),(R u82 Z1009 82)⟩,⟨Z1395,Z2947,Z4076,Z1395⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1732 98),Z3521,(R u65 Z237 65)⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u34 Z2128 34),Z3868,(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z4010 u120 120),(R u18 Z1094 18)⟩,⟨Z1438,(R Z3016 u90 90),(R Z4137 u120 120),Z1438⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1815 34),Z3616,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2236,Z3915,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1192,(R (R Z2619 u55 55) u59 59),(R Z4031 u87 87),Z1192⟩,⟨(R (R Z1495 u95 95) u125 125),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R Z4162 u120 120),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z559 u79 79),(R u98 Z1932 98),Z3686,(R Z559 u79 79)⟩,⟨Z922,(R u109 Z2307 109),Z3937,Z922⟩,⟨(R Z1285 u90 90),(R (R u117 Z2751 117) u125 125),Z4052,(R Z1285 u90 90)⟩,⟨Z1529,(R Z3228 u125 125),Z1529,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1541,Z3324,(R u65 Z24 65)⟩,⟨(R Z588 u16 16),(R u98 Z1948 98),Z3760,(R Z588 u16 16)⟩,⟨Z938,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3944,Z938⟩,⟨(R u18 Z1306 18),(R u117 Z2788 117),(R Z4061 u120 120),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1663 1) 34),Z3463,(R u65 Z130 65)⟩,⟨Z679,Z2031,Z3830,Z679⟩,⟨(R Z1048 u53 53),(R u109 Z2362 109),Z3986,(R Z1048 u53 53)⟩,⟨Z1404,(R (R Z2964 u123 123) u125 125),Z4090,Z1404⟩⟩,⟨⟨Z276,(R u98 Z1742 98),Z3542,Z276⟩,⟨(R u80 Z819 80),(R u98 Z2154 98),Z3895,(R u80 Z819 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2538 u115 115),Z4016,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1447,(R (R Z3093 u59 59) u64 64),(R Z4145 u120 120),Z1447⟩⟩,⟨⟨Z512,(R u98 Z1837 98),Z3632,Z512⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2252 107),(R Z3922 u87 87),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1225,Z2693,Z4036,Z1225⟩,⟨Z1500,(R u61 Z3185 61),Z4167,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1551 u90 90),Z3333,(R u65 Z28 65)⟩,⟨(R u15 Z619 15),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3764,(R u15 Z619 15)⟩,⟨(R u18 Z972 18),Z2329,Z3952,(R u18 Z972 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2881 u55 55) u64 64),Z4065,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z184,(R u98 (R u65 Z1692 65) 98),Z3488,Z184⟩,⟨(R u80 Z700 80),(R (R Z2060 u103 103) u120 120),Z3854,(R u80 Z700 80)⟩,⟨(R u117 Z1069 117),Z2367,Z3991,(R u117 Z1069 117)⟩,⟨Z1412,Z2978,(R Z4096 u120 120),Z1412⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R u39 Z1765 39),Z3575,(R (R Z378 u7 7) u16 16)⟩,⟨(R u80 Z823 80),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3901,(R u80 Z823 80)⟩,⟨Z1182,(R u34 (R u18 Z2561 18) 34),(R Z4020 u87 87),Z1182⟩,⟨(R u61 Z1465 61),(R (R Z3118 u123 123) u128 128),Z4150,(R u61 Z1465 61)⟩⟩,⟨⟨Z541,(R (R Z1877 u45 45) u53 53),Z3642,Z541⟩,⟨(R u82 Z901 82),(R u107 Z2256 107),Z3926,(R u82 Z901 82)⟩,⟨Z1247,(R u119 (R u117 Z2730 117) 119),Z4043,Z1247⟩,⟨Z1512,Z3221,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z3341,(R u65 Z32 65)⟩,⟨(R u109 Z651 109),(R u39 Z2013 39),Z3791,(R u109 Z651 109)⟩,⟨(R u82 Z999 82),Z2344,Z3958,(R u82 Z999 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u61 Z2917 61),Z4072,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z213 1),(R u34 (R Z1729 u2 2) 34),Z3496,(R u1 Z213 1)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u107 Z2106 107),Z3863,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1082 18),Z2435,(R Z4005 u115 115),(R u18 Z1082 18)⟩,⟨Z1427,Z3003,Z4102,Z1427⟩⟩,⟨⟨(R u65 Z440 65),Z1799,Z3602,(R u65 Z440 65)⟩,⟨(R u80 (R Z827 u79 79) 80),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3909,(R u80 (R Z827 u79 79) 80)⟩,⟨Z1189,(R u98 (R u82 Z2587 82) 98),(R Z4027 u87 87),Z1189⟩,⟨Z1479,(R u63 (R u61 Z3125 61) 63),(R Z4155 u115 115),Z1479⟩⟩,⟨⟨(R u107 Z548 107),(R u34 Z1910 34),Z3680,(R u107 Z548 107)⟩,⟨(R u82 Z912 82),Z2261,Z3933,(R u82 Z912 82)⟩,⟨Z1277,(R u119 (R u117 Z2739 117) 119),Z4048,Z1277⟩,⟨Z1516,(R (R Z3225 u125 125) u128 128),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u80 Z1646 80),Z3399,(R u65 Z125 65)⟩,⟨(R u109 Z663 109),(R u39 Z2020 39),Z3823,(R u109 Z663 109)⟩,⟨(R u82 Z1011 82),(R u109 Z2357 109),(R Z3982 u87 87),(R u82 Z1011 82)⟩,⟨Z1397,Z2948,Z4077,Z1397⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1735 98),Z3524,(R u65 Z238 65)⟩,⟨(R u80 Z814 80),(R u34 Z2134 34),Z3870,(R u80 Z814 80)⟩,⟨(R u82 Z1103 82),(R (R (R Z2460 u16 16) u47 47) u64 64),Z4011,(R u82 Z1103 82)⟩,⟨Z1439,(R Z3017 u90 90),Z4138,Z1439⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1826 98),Z3617,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2240,Z3917,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1197,(R (R Z2620 u55 55) u59 59),(R Z4032 u87 87),Z1197⟩,⟨(R (R Z1496 u95 95) u125 125),Z3177,(R Z4163 u120 120),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z565,(R u98 Z1936 98),Z3688,Z565⟩,⟨Z924,(R u109 Z2309 109),Z3938,Z924⟩,⟨(R Z1286 u90 90),Z2753,Z4056,(R Z1286 u90 90)⟩,⟨Z1530,Z3317,Z1530,Z1530⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
