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
private def s2106619 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1531963) (lf 1876195) (lf 3309929)) (node (lf 1253401) (lf 127008023044231) (lf 9298240007367613317292) (lf 10469269532)) (node (lf 127004935774343) (lf 14430150867) (lf 136905574121656) (lf 105565599039546)) (node (lf 106114751733905) (lf 136904298930377) (lf 3309863) (lf 138553901154406))) (node (node (lf 92919001325703) (lf 35738222026781) (lf 8781695141208057757862) (lf 3375481)) (node (lf 1286173) (lf 15638012041) (lf 132506789224625) (lf 12214255651)) (node (lf 12416589993) (lf 6241820693) (lf 14020088509751603462204) (lf 12885729344)) (node (lf 133603213598867) (lf 122060556353690) (lf 3350935) (lf 133603213598867))) (node (node (lf 5570224147) (lf 175926223011896) (lf 136905372803241) (lf 1335440)) (node (lf 15100780689) (lf 13758980237) (lf 133605898215603) (lf 16241680498)) (node (lf 6862972516324592599178) (lf 119311441748167) (lf 3293443) (lf 16241279043)) (node (lf 101717107957927) (lf 14832803997) (lf 3342667) (lf 101717107957927))) (node (node (lf 47830433718291) (lf 1646787) (lf 130857723052202) (lf 10200834072)) (node (lf 434221) (lf 62128917192781) (lf 1135043461982863588) (lf 16241770610)) (node (lf 130853629149350) (lf 66526963769429) (lf 3440925) (lf 131956428636256)) (node (lf 66524279119897) (lf 193520556802136) (lf 3375457) (lf 66524279119897)))) (node (node (node (lf 1597575) (lf 11584825526706189451290) (lf 1892455) (lf 3375473)) (node (lf 1269787) (lf 5436416071) (lf 1958119) (lf 105563585773596)) (node (lf 127005875298439) (lf 14430134419) (lf 1024115) (lf 123157785346106)) (node (lf 1466419) (lf 8265118743802991411352) (lf 3309875) (lf 136355683172466))) (node (node (lf 13624254603) (lf 106115557187757) (lf 1908841) (lf 3506553)) (node (lf 10478164998020038606868) (lf 1663115) (lf 1085498367650955440) (lf 12885426211)) (node (lf 8560118009301034123400) (lf 16443416787) (lf 139104127525053) (lf 133053792796736)) (node (lf 1089973376418857106) (lf 1810525) (lf 3473729) (lf 1089973376418857106))) (node (node (lf 10403111059) (lf 106115490054320) (lf 9150634525732254580904) (lf 12886081600)) (node (lf 15101075609) (lf 14832738445) (lf 133605831098546) (lf 16912769148)) (node (lf 11879686315) (lf 999917878962176150) (lf 3482023) (lf 16912449603)) (node (lf 101167352135846) (lf 139103322218709) (lf 3457359) (lf 101167352135846))) (node (node (lf 3691175955) (lf 1876169) (lf 68727060930637) (lf 102264782405656)) (node (lf 1417385) (lf 132505178579089) (lf 2039929) (lf 105565330604086)) (node (lf 106114751783085) (lf 66526963769369) (lf 3473695) (lf 15435874405)) (node (lf 106115288719529) (lf 15101321437) (lf 3490145) (lf 106115288719529)))) (node (node (node (lf 1335443) (lf 102816351084699) (lf 1612345848116068390) (lf 3506545)) (node (lf 1270046982634954770) (lf 14027399367) (lf 62129722695761) (lf 10469810204)) (node (lf 1384489) (lf 1744981) (lf 2072701) (lf 131953878499386)) (node (lf 32439284424723) (lf 14832787659) (lf 3424567) (lf 32439284424723))) (node (node (lf 42334217805837) (lf 139100906021037) (lf 66528037642281) (lf 3309947)) (node (lf 12684861589) (lf 6241787981) (lf 7852679251) (lf 14362001443)) (node (lf 11745468587) (lf 16443416725) (lf 139104060407996) (lf 14362894422)) (node (lf 7852236853) (lf 53332555702301) (lf 3178821) (lf 7852236853))) (node (node (lf 14161240211) (lf 680003) (lf 16040960171) (lf 15033565280)) (node (lf 319523) (lf 614471) (lf 66528306159669) (lf 1425475)) (node (lf 12685025453) (lf 53332287348821) (lf 3178773) (lf 15369683030)) (node (lf 1515577) (lf 139103053652125) (lf 3342675) (lf 1515577))) (node (node (lf 118207768879251) (lf 1026937276964864194) (lf 16980517101) (lf 117657945423896)) (node (lf 1368103) (lf 132506252353681) (lf 1693419988130267192) (lf 123157516910646)) (node (lf 97318524493969) (lf 123709622509769) (lf 3195173) (lf 16242221170)) (node (lf 136901614297257) (lf 1859683) (lf 3228003) (lf 136901614297257)))) (node (node (node (lf 11208417415) (lf 102816283967642) (lf 131407143526567) (lf 3277173)) (node (lf 12550643867) (lf 14564335817) (lf 1657386792527724592) (lf 136349911810076)) (node (lf 7046832169) (lf 6241853525) (lf 8389501021) (lf 12885450816)) (node (lf 92487031319405306755432466) (lf 14967005339) (lf 3359035) (lf 92487031319405306755432466))) (node (node (lf 936845489248239752) (lf 139100905906333) (lf 132506789404841) (lf 3383707)) (node (lf 10537345169) (lf 100344827939109294114947084) (lf 13651113095330339110962) (lf 15436374118)) (node (lf 102816082649227) (lf 1540279456911474758) (lf 3162371) (lf 15435874371)) (node (lf 1396146674501828646) (lf 15101305037) (lf 3342661) (lf 1396146674501828646))) (node (node (lf 86321931657363) (lf 1728707) (lf 16040878283) (lf 16241524850)) (node (lf 1368227) (lf 7583965261) (lf 139104933028083) (lf 1425509)) (node (lf 1071953480082866342) (lf 66526963769431) (lf 3244315) (lf 136353804124246)) (node (lf 31339772715033) (lf 1827031) (lf 3490135) (lf 31339772715033))) (node (node (lf 118209782145171) (lf 6912925767) (lf 16980484269) (lf 131951596797976)) (node (lf 96218610196615) (lf 63227757764691) (lf 136905641238713) (lf 131953610063926)) (node (lf 132503030849681) (lf 136903762043033) (lf 3326245) (lf 16913309820)) (node (lf 136902151184537) (lf 827491) (lf 3424615) (lf 136902151184537))))) (node (node (node (node (lf 1138823) (lf 4094124083) (lf 1908965) (lf 3244397)) (node (lf 10330573028832560988180) (lf 963880284776317062) (lf 1974511) (lf 11678220316)) (node (lf 100617059360903) (lf 133605092925651) (lf 136905573990584) (lf 12482797626)) (node (lf 132504104607913) (lf 123709622395033) (lf 3326247) (lf 133057014022256))) (node (node (lf 110511187370119) (lf 68723839311931) (lf 1044962122311188646) (lf 3424633)) (node (lf 33537051025429) (lf 1663051) (lf 1085498367919587536) (lf 12215148598)) (node (lf 15637815465) (lf 7852433429) (lf 139104664527069) (lf 15369502784)) (node (lf 837769598262853778) (lf 122060556288154) (lf 3375425) (lf 837769598262853778))) (node (node (lf 5570256915) (lf 175926223011888) (lf 132506789159081) (lf 1425552)) (node (lf 15101075613) (lf 14832771277) (lf 134156727894226) (lf 16643981347)) (node (lf 3020251149) (lf 119311441649815) (lf 3326211) (lf 16241942642)) (node (lf 101717107957911) (lf 16980353229) (lf 3391821) (lf 101717107957911))) (node (node (lf 3691192343) (lf 1745091) (lf 129757540335786) (lf 10939990040)) (node (lf 10773348927599370633250) (lf 62128917192777) (lf 1117027414004498644) (lf 16644423800)) (node (lf 1450033) (lf 53332287332377) (lf 3359007) (lf 133055940280416)) (node (lf 35737953443865) (lf 193520556802128) (lf 3408225) (lf 35737953443865)))) (node (node (node (lf 1204363) (lf 103916399648939) (lf 57731273252903) (lf 3441009)) (node (lf 1946378259) (lf 5973352521) (lf 1958063) (lf 10469531676)) (node (lf 6715398561535624495238) (lf 133605092909203) (lf 1024059) (lf 12483076154)) (node (lf 32439284441139) (lf 14967087315) (lf 3326259) (lf 138554706460786))) (node (node (lf 11476885643) (lf 106115557187741) (lf 66528037642343) (lf 3539321)) (node (lf 10478164998020038606860) (lf 1679437) (lf 1085497268139327664) (lf 12886237248)) (node (lf 1400875) (lf 14832836821) (lf 139104597410012) (lf 136352327729216)) (node (lf 7852171315) (lf 68725987057749) (lf 3506497) (lf 7852171315))) (node (node (lf 12013723795) (lf 1597507) (lf 9150666052578913616040) (lf 1179715)) (node (lf 15101075601) (lf 15906480269) (lf 2007157) (lf 12215238710)) (node (lf 12684992683) (lf 999917878962077846) (lf 3514795) (lf 16913031292)) (node (lf 101167352135830) (lf 123709890928797) (lf 3490127) (lf 101167352135830))) (node (node (lf 5838659603) (lf 1745101) (lf 68727060930605) (lf 105563317338136)) (node (lf 1876137) (lf 132506252353737) (lf 66528306077753) (lf 12214362166)) (node (lf 97318524526737) (lf 123709622509781) (lf 3490079) (lf 15436914790)) (node (lf 106115288719513) (lf 123710025179345) (lf 3514795) (lf 106115288719513)))) (node (node (node (lf 1597587) (lf 103366643826858) (lf 1612345298024710182) (lf 3539313)) (node (lf 10537361555) (lf 14564270279) (lf 62129454063665) (lf 126454307012636)) (node (lf 7046766631) (lf 5973385299) (lf 8389566573) (lf 133053390143546)) (node (lf 63225878470707) (lf 14832787611) (lf 3473719) (lf 63225878470707))) (node (node (lf 112711552868493) (lf 139100906021021) (lf 108807751456828358694338600) (lf 3375485)) (node (lf 8117414155484147122316) (lf 7315529805) (lf 7852679219) (lf 14362632278)) (node (lf 102815948431499) (lf 9003002018649834406036) (lf 1139544861982818492) (lf 15033172035)) (node (lf 93091568025198314593337364) (lf 68725987057693) (lf 3227973) (lf 93091568025198314593337364))) (node (node (lf 14161436819) (lf 811075) (lf 15906660555) (lf 1876112)) (node (lf 352291) (lf 183623811153990) (lf 68727597867093) (lf 1597614)) (node (lf 15906250925) (lf 66526426882133) (lf 3424537) (lf 126458199326806)) (node (lf 35737953558581) (lf 9298167940976408625308) (lf 3359063) (lf 35737953558581))) (node (node (lf 100615582834823) (lf 1630279) (lf 16175177933) (lf 123155503644696)) (node (lf 1324087979945549858) (lf 1008921229187940496) (lf 1693419988130136120) (lf 12214640694)) (node (lf 132503030849705) (lf 136904298930391) (lf 3227941) (lf 16643981413)) (node (lf 136901614297241) (lf 13060808269526108487714) (lf 3309923) (lf 136901614297241)))) (node (node (node (lf 13355901063) (lf 1548349) (lf 127008828350631) (lf 3309941)) (node (lf 12550627475) (lf 15638077641) (lf 1657386792259289136) (lf 138548935098396)) (node (lf 11879653543) (lf 7852466261) (lf 8389500989) (lf 13087801408)) (node (lf 102816619585683) (lf 14966939803) (lf 3391803) (lf 102816619585683))) (node (node (lf 1204243) (lf 864795044787617948) (lf 136904835915977) (lf 10201727000)) (node (lf 12953297049) (lf 14027432139) (lf 134706483716307) (lf 16107044899)) (node (lf 12550791339) (lf 1540279456911474710) (lf 3187075) (lf 15436636262)) (node (lf 1396146674501828630) (lf 16980386013) (lf 3162443) (lf 1396146674501828630))) (node (node (lf 116558702747794) (lf 1859779) (lf 15235375275) (lf 16644178040)) (node (lf 1400995) (lf 6510223433) (lf 136905641320661) (lf 1876142)) (node (lf 1071953480082866342) (lf 53332287348761) (lf 3277083) (lf 138552827412566)) (node (lf 66524279136281) (lf 1843297) (lf 3539287) (lf 66524279136281))) (node (node (lf 118209782145159) (lf 127008023060679) (lf 15906480301) (lf 133051108442136)) (node (lf 127005338443943) (lf 47834460741651) (lf 136905641107641) (lf 133053121708086)) (node (lf 106114751766673) (lf 136904298930389) (lf 3162407) (lf 131956831289446)) (node (lf 136901614182553) (lf 860261) (lf 3457383) (lf 136901614182553))))) (node (node (node (node (lf 1204359) (lf 4094124059) (lf 1941733) (lf 3342701)) (node (lf 10330573028832560988168) (lf 1035937878814244998) (lf 16175194343) (lf 100066027552796)) (node (lf 127005875364007) (lf 16309199059) (lf 1121530463204868280) (lf 13087752250)) (node (lf 132503030800529) (lf 136904298930329) (lf 3309867) (lf 136355548954736))) (node (node (lf 92919001391241) (lf 68723839311901) (lf 1071984270166769830) (lf 3449251)) (node (lf 51131384569883) (lf 181424519471170) (lf 1085498367919587504) (lf 12482723875)) (node (lf 15637881001) (lf 14564368595) (lf 139104664527037) (lf 126456722931776)) (node (lf 1089973376620322978) (lf 120960373571738) (lf 3408193) (lf 1089973376620322978))) (node (node (lf 12013707411) (lf 175926222979120) (lf 136904835670185) (lf 12214992950)) (node (lf 12953264273) (lf 15906513101) (lf 134156727894194) (lf 16644333688)) (node (lf 4094042157) (lf 999917878962176198) (lf 3350935) (lf 16643981379)) (node (lf 101717107859607) (lf 14832738461) (lf 3359055) (lf 101717107859607))) (node (node (lf 5838675991) (lf 1679561) (lf 130857051963562) (lf 11678187544)) (node (lf 1384611) (lf 132506252353741) (lf 1135041812513980628) (lf 16912859260)) (node (lf 62126769446957) (lf 66526963769417) (lf 3408159) (lf 136354475212896)) (node (lf 66524816023593) (lf 193520556769360) (lf 3440993) (lf 66524816023593)))) (node (node (node (lf 1335435) (lf 103916399648923) (lf 1612345848116297798) (lf 3457393)) (node (lf 3959660571) (lf 5436416009) (lf 16040911023) (lf 117658213859356)) (node (lf 8486285992611741450374) (lf 16309182611) (lf 942139) (lf 15369453626)) (node (lf 30240126951443) (lf 14967087307) (lf 3424565) (lf 138555109113976))) (node (node (lf 13624369291) (lf 139101174472891) (lf 62129454243913) (lf 3187075)) (node (lf 10537361557) (lf 6241755211) (lf 1990771) (lf 1335363)) (node (lf 163830185680930) (lf 16443449557) (lf 139104597409980) (lf 138551351017536)) (node (lf 7852204085) (lf 53332555767837) (lf 3522881) (lf 7852204085))) (node (node (lf 14161207443) (lf 581699) (lf 16040960227) (lf 1597584)) (node (lf 123155772539024) (lf 8707854109071898132620) (lf 68727597867123) (lf 12483674170)) (node (lf 11611234445) (lf 999917328870719638) (lf 3547567) (lf 123159664394326)) (node (lf 101167352037526) (lf 139103322218701) (lf 3539279) (lf 101167352037526))) (node (node (lf 5838921751) (lf 1876173) (lf 62129722466349) (lf 10201096216)) (node (lf 1876141) (lf 123709085524113) (lf 66527500640313) (lf 13087719478)) (node (lf 132503030849709) (lf 136903762043093) (lf 3522847) (lf 16108003440)) (node (lf 136902151184567) (lf 15101305041) (lf 3539297) (lf 136902151184567)))) (node (node (node (lf 873787397950750854) (lf 103366643826842) (lf 128108608643271) (lf 3359091)) (node (lf 102814874558603) (lf 15638012103) (lf 1657386792527921232) (lf 131951865233436)) (node (lf 3825606697) (lf 6241820755) (lf 8389566557) (lf 136351925076026)) (node (lf 63225610002451) (lf 14832722075) (lf 3506487) (lf 63225610002451))) (node (node (lf 918828891648401546) (lf 139101174472877) (lf 136905372803303) (lf 3391869)) (node (lf 221207) (lf 7315628109) (lf 64329148424243) (lf 15033720928)) (node (lf 12550774955) (lf 1761367) (lf 1958111) (lf 15033983072)) (node (lf 1499191) (lf 12839492372788570325020) (lf 3260741) (lf 1499191))) (node (node (lf 46732801187861) (lf 1630403) (lf 15906660523) (lf 15436218470)) (node (lf 417827) (lf 1712209) (lf 68727597867061) (lf 14362722390)) (node (lf 15906349229) (lf 48934106603545) (lf 3490073) (lf 131955757547606)) (node (lf 35737953558553) (lf 1843423) (lf 3424599) (lf 35737953558553))) (node (node (lf 118207768879239) (lf 5839069255) (lf 16175177901) (lf 15369175064)) (node (lf 1324114368224616482) (lf 1080978823225868432) (lf 1693419987324829752) (lf 15369420854)) (node (lf 106114751783057) (lf 136903762043081) (lf 3260709) (lf 16644874360)) (node (lf 106115288604825) (lf 16309346531) (lf 3342691) (lf 106115288604825)))) (node (node (node (lf 13356032135) (lf 35738222026805) (lf 1071984270166999238) (lf 3342709)) (node (lf 12550627467) (lf 15638143177) (lf 132507057856721) (lf 1425443)) (node (lf 12416524455) (lf 5973385237) (lf 8389369917) (lf 117660629778496)) (node (lf 133603213631667) (lf 14161633435) (lf 3522875) (lf 133603213631667))) (node (node (lf 1812111379) (lf 1135012671898615964) (lf 136904835915945) (lf 10470162460)) (node (lf 15100780697) (lf 14832738507) (lf 134706483716275) (lf 16107462768)) (node (lf 11745452171) (lf 1540279456911376406) (lf 3227907) (lf 16107044931)) (node (lf 1396146674501730326) (lf 15101304989) (lf 3244363) (lf 1396146674501730326))) (node (node (lf 1237015) (lf 696397) (lf 130857723248842) (lf 16912613500)) (node (lf 1466531) (lf 7583965257) (lf 139104664576213) (lf 15436464230)) (node (lf 130853696299178) (lf 66526426882121) (lf 3326235) (lf 15369764960)) (node (lf 35737953542169) (lf 53332555800657) (lf 3244381) (lf 35737953542169))) (node (node (lf 963853893275631750) (lf 118210990497927) (lf 139104396091565) (lf 136349643374616)) (node (lf 100616656707719) (lf 63227757748243) (lf 136904835801273) (lf 136351656640566)) (node (lf 132504104607917) (lf 123709622493337) (lf 3211559) (lf 133056342933606)) (node (lf 864792845495894168) (lf 893029) (lf 3506535) (lf 864792845495894168))))) (node (node (node (node (lf 1335431) (lf 3959840795) (lf 2007269) (lf 3285391)) (node (lf 7969822186296669536392) (lf 1646665) (lf 16175194287) (lf 102265050841116)) (node (lf 127005338427527) (lf 16309215443) (lf 136904768684216) (lf 117660227125306)) (node (lf 132504104607889) (lf 136903761928345) (lf 3162419) (lf 138554572243056))) (node (node (lf 110512261243017) (lf 95509714816837451367415836) (lf 1071983720075411622) (lf 3473785)) (node (lf 10478020865789331144716) (lf 1679563) (lf 1085498367919390896) (lf 12483584058)) (node (lf 15637749897) (lf 14832804051) (lf 139104664395965) (lf 131954281152576)) (node (lf 1089971177395601554) (lf 122059885199514) (lf 3440961) (lf 1089971177395601554))) (node (node (lf 14161191059) (lf 106115557171377) (lf 8855486620552901755048) (lf 12483428410)) (node (lf 15100747921) (lf 15906611405) (lf 134156727763122) (lf 16912449571)) (node (lf 7315267629) (lf 8191327264458147414166) (lf 3449251) (lf 16644595832)) (node (lf 100617327796375) (lf 16980353181) (lf 3440975) (lf 100617327796375))) (node (node (lf 47832447000599) (lf 1745097) (lf 1941613) (lf 100065759117336)) (node (lf 1417379) (lf 123709085556881) (lf 1135043461982748884) (lf 102266795671606)) (node (lf 62126769446953) (lf 53332287234073) (lf 3440927) (lf 138553498501216)) (node (lf 66524816023577) (lf 1585320401323098192) (lf 3473761) (lf 66524816023577)))) (node (node (node (lf 1597579) (lf 103916399583387) (lf 1612345848116297766) (lf 3482023)) (node (lf 3959644179) (lf 7047159881) (lf 1974385) (lf 123155772080156)) (node (lf 8486322021408760414342) (lf 8929188018558074372242) (lf 207816020082746) (lf 126456320278586)) (node (lf 63225610018867) (lf 14967087259) (lf 3359031) (lf 63225610018867))) (node (node (lf 13624500363) (lf 103916399599773) (lf 62129454243881) (lf 3219847)) (node (lf 12684861595) (lf 7315497035) (lf 7852679267) (lf 1597603)) (node (lf 102816082665643) (lf 16443482325) (lf 139104597278908) (lf 14362001475)) (node (lf 4094074901) (lf 68725987057741) (lf 3547567) (lf 4094074901))) (node (node (lf 12013756563) (lf 614467) (lf 16040960203) (lf 14362476630)) (node (lf 123158188490904) (lf 663623) (lf 66528306159701) (lf 12886327360)) (node (lf 15906218155) (lf 1777753) (lf 3383707) (lf 14362124374)) (node (lf 100617260679318) (lf 139103053717661) (lf 3277139) (lf 100617260679318))) (node (node (lf 100615582834835) (lf 1876181) (lf 13429788191944442740780) (lf 13087473688)) (node (lf 125355869667490) (lf 132505178546321) (lf 1693419988130267224) (lf 117659958689846)) (node (lf 106114751783081) (lf 119311441764505) (lf 3178789) (lf 16241279077)) (node (lf 101717107875993) (lf 1013431976714764496) (lf 3162467) (lf 101717107875993)))) (node (node (node (lf 13355786375) (lf 103366643761306) (lf 128108608643239) (lf 3178869)) (node (lf 10537361547) (lf 13490512009) (lf 1657386792527921200) (lf 133051376877596)) (node (lf 3288670217) (lf 7852433491) (lf 8389566525) (lf 138550948364346)) (node (lf 92487031301390908245950482) (lf 14967005387) (lf 3522871) (lf 92487031301390908245950482))) (node (node (lf 918828892453707914) (lf 139101174472861) (lf 132506789404873) (lf 3416479)) (node (lf 19193348118) (lf 7315496973) (lf 7718199347) (lf 15435874339)) (node (lf 11611234443) (lf 48934106488855) (lf 1949918) (lf 1876163)) (node (lf 30239992635415) (lf 15101305045) (lf 3293509) (lf 30239992635415))) (node (node (lf 10182981059645284720658) (lf 1663171) (lf 15906463915) (lf 16107307120)) (node (lf 811043) (lf 6510223437) (lf 112434676543674628493180980) (lf 15033811040)) (node (lf 15906218125) (lf 53332287348809) (lf 3522841) (lf 133055269191766)) (node (lf 66524816023607) (lf 15101321431) (lf 3473751) (lf 66524816023607))) (node (node (lf 118209782161559) (lf 6912811079) (lf 16980484301) (lf 126454038577176)) (node (lf 100617059377319) (lf 1728595) (lf 136905641238745) (lf 126456051843126)) (node (lf 132504104607919) (lf 119311441666201) (lf 3309861) (lf 16912449637)) (node (lf 136902151184553) (lf 8929260084949279064226) (lf 3359079) (lf 136902151184553)))) (node (node (node (lf 110510650499207) (lf 35738222026797) (lf 1071984270166999206) (lf 3252619)) (node (lf 837755303000948874) (lf 14564270217) (lf 132507057856689) (lf 1425571)) (node (lf 15637749927) (lf 7852499029) (lf 68727329366109) (lf 123158187999296)) (node (lf 133602945163411) (lf 122060556353738) (lf 3277117) (lf 133602945163411))) (node (node (lf 3422724115) (lf 35738222010417) (lf 136905372803273) (lf 1179683)) (node (lf 12953297041) (lf 15906480331) (lf 134706483585203) (lf 16241279011)) (node (lf 12550758539) (lf 1540278906820018198) (lf 3260675) (lf 16107724912)) (node (lf 1396146124410372118) (lf 16980353237) (lf 3293515) (lf 1396146124410372118))) (node (node (lf 1677910035) (lf 11953940565911115726914) (lf 130857723248810) (lf 85772107743256)) (node (lf 1859747) (lf 7584096337) (lf 139104933028053) (lf 16107552880)) (node (lf 130853696299174) (lf 66526426882073) (lf 3391773) (lf 126458870415456)) (node (lf 66524816023605) (lf 1585320401323098192) (lf 3318163) (lf 66524816023605))) (node (node (lf 963870385950048390) (lf 127007083520135) (lf 132507057627309) (lf 138548666662936)) (node (lf 127005875314855) (lf 12470512450370236071954) (lf 136905574121688) (lf 138550679928886)) (node (lf 132503030833297) (lf 136903762026649) (lf 3227943) (lf 136354877866086)) (node (lf 1116998273120665752) (lf 958565) (lf 3539303) (lf 1116998273120665752))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ba3c7c3070689 0xb7c16943fd87fa 0x1e4e14c82708f23 0x158a3cac6390bed) (w 0x1e5e2d185638c72 0x10ac3b24799816e 0x18e42d1479b8ebe 0x1e7e02482148f3b)) (q (w 0x8522d6c54d0b59 0x189431147a18112 0x18aa3d2c5a70f47 0x1e9e2b684f30a9a) (w 0x9c23d4c3f50839 0x18942f247ab86ee 0xf943d7c6230f5b 0x13ba3d9c4f30f63))) (q (q (w 0x158c2f047b58856 0x1ee631c86208f6f 0x1eee2a3862309e5 0xf923dec6390bc1) (w 0x1e5431047bf8f6e 0x1f0621587b5081a 0x17ea2ccc6390b31 0x4740e547c38a92)) (q (w 0x1efc05b47c5839e 0x1f1e3dc858e8f7f 0x1f2612b825b08b9 0xe7a3e5c11f0895) (w 0xaec3c947cd860e 0x1f4631c86088f9f 0x1f4e037819f0395 0xf923eac7af09e5)))) (q (q (q (w 0x153e2a787d78bc2 0x180a3ecc54d0ad9 0x11bc2b986038c3e 0x180c2d947db81c6) (w 0x582237c25f08de 0x40c0e646038276 0x12ec22e47dd80e6 0x1f8604482168fbf)) (q (w 0x72a3f1c19d0425 0x1d41a547e580de 0xf94276849a8fcf 0x168c2f08609048a) (w 0x3740d0801489db 0x15bc31685868fd3 0x6e20cbc0e3032e 0x1f442fb41b983ae))) (q (q (w 0x86c3d04587892a 0x1fae23884a28f43 0x10d43f6c105083d 0xde428347ef890a) (w 0x1fce26c84c68fe3 0x1c5a3fac47108b9 0x1c023fbc72d0456 0x1fde3fb82370466)) (q (w 0x523fcc43f09fd 0x17a23fdc7310d66 0x1ffe2d587fd8bd6 0x200e121880187c6) (w 0x172a2e4c60f0b91 0x151c2c845cb8bd6 0x16463db83e28a8f 0x24e04980970029))))) (q (q (q (q (w 0x24a2cdc6370b35 0x24e04c87050d4e 0x1aae38d86ab0029 0x1ad635a87350029) (w 0x1a9e38286a70029 0xf261e683c904e1 0x90a1b7c36f0f55 0x4c04f43cd8ffe)) (q (w 0x9641cf47ab801e 0x18e42c7480584ae 0x20263d284f2900f 0x168a405c5ad0485) (w 0x152c2ca480d900e 0x1014203852a901f 0x204e31285d49023 0x205e19e88158ace))) (q (q (w 0x188440cc6390ba5 0x159a40ec33d1037 0x1a8c00a481f8a8e 0x204c2e346a38dda) (w 0x1bbc0eb87589043 0xf0c13848238e3a 0x1bbc1ac86fc904b 0x20642f048278de2)) (q (w 0xf8c415c33d1053 0x18d631b8634905b 0x3ba2a5c54b0ad5 0x1e742e9456b823e) (w 0x1c7c0eb87648f3b 0x1acc077482f8de2 0x16c412f46b38ea2 0x1014203852c9063)))) (q (q (q (w 0x1de436480ee9067 0x38c2a285788d93 0x15e626c85028a8b 0x8a412481490425) (w 0x141c203856a906b 0x13122b5c0d90a06 0x4ec0ac4837880e 0x95412c834c9073)) (q (w 0x20f609d84609077 0x5241fc4d90989 0xfd422f48418056 0x211631c85c49087) (w 0x10d43c348478bc2 0x136427f48498f02 0x21362e485689097 0x171a427c7c30bad))) (q (q (w 0x123421248518c4a 0x4140b04853820a 0x1a0c11286e490ab 0x95412d842690af) (w 0x14d409c816090b3 0x1a7c369801490b7 0x100420384c290bb 0x218609c815c90bf)) (q (w 0x1122086c0d90219 0x218e25384a50536 0x1a4e387808d0d25 0x219620184070a01) (w 0x219e037819b0395 0x21a614c829d0951 0x1b8a2a4c5490c19 0x1182435c6d506b2)))))) (q (q (q (q (q (w 0x1852436c14b02aa 0x1ebc1f346158c72 0x21be097815c87cf 0x15bc438c62d0a71) (w 0x13c2439c0e30002 0x133c27948758852 0x21de1b484f2899f 0x14e629d85390001)) (q (w 0x14ee0de87c709e9 0x21e60ea81d70cf9 0x1b2c43dc1d70d9d 0x15362a6859c90fb) (w 0x21da2cec1db09e5 0xda41f3887783b6 0x37c20083f687cf 0xac016846487ef))) (q (q (w 0x220621584f490ff 0x1712441c47108bd 0x86c29747d18fa2 0x11c429548858996) (w 0x20961df8824910f 0x20340dd4889873e 0x1c41a3480d8482 0x85a445c01306de)) (q (w 0x5440ae43938726 0x46c0ae488d8296 0x2246271852a911f 0x1082449c329061d) (w 0x5c401c442181f6 0x225e1978530912b 0x226612b8259074d 0x16ea44dc4290819)))) (q (q (q (w 0x76c39545bb8c5a 0x227e18383a6913b 0x9c2450c6250bf1 0xee41cf48a38772) (w 0x6400e834c914b 0x22a61958270914f 0xe823dcc7b90b89 0x48c22448ab857a)) (q (w 0x9c2224c4a3094e 0x9c214fc32d053e 0x8ea456c36b06e2 0xe0413848af82a2) (w 0x22ce1db88a29163 0x111a45ac35f09e5 0x22de27f8503024a 0x5245cc2a9074d))) (q (q (w 0x6ea331c66f0cc6 0x21c42d848bb8a8e 0x139a438c25f0002 0x39400a48bd8a4e) (w 0xbae175827081cb 0x86245fc19d039d 0xcb429548c1833a 0x2316192839e9187)) (q (w 0x231e36581d50cc9 0xf82464c2930505 0x17ac30843cd879a 0x233645f86ca9197) (w 0xe8a467c3070691 0x1f9a468c3c3054e 0xcbc26147e786de 0x235618283a111a7))))) (q (q (q (q (w 0x14ba46bc35b07c1 0xdd427f48d98776 0x49428148db888a 0x122442148dd89fe) (w 0x2dc40a833a9087 0x14ac22984c291bf 0x238e3db83e091c3 0xe7c04483a9016e)) (q (w 0x239618383d9113e 0x2da455c8ab074d 0x67426448e780ca 0x23ae1fa84c291d3) (w 0x902476c2250481 0x30417a48099012 0x23be135826707de 0x130c21484cb09dd))) (q (q (w 0x60c25248f1883a 0x23d621a84a891e7 0xcf447bc82907c9 0x103421780f291f3) (w 0x10a425448fb8826 0x79c12284f502c6 0x22c61bd88b091fb 0x2da172c2e505d5)) (q (w 0x1ec427a42eb811a 0x205a3d8c42b06d2 0x23fe473806506b6 0x1172447c88f02c1) (w 0x232c2f4490188ee 0x240e0ce84c49197 0x10b621682e30929 0x241628483070dc1)))) (q (q (q (w 0x136c07784750895 0x24261548464920f 0x68a485c3f50a6a 0xfd448584c9027e) (w 0xb4a486c00b0d3e 0x1762487c3e5108e 0x24460dd880f901e 0x2dc40fc81f0375)) (q (w 0x10342a785f69227 0x22dc23a80ee8a9f 0x7440dd491591ba 0x17f420684290a02) (w 0xcf42ec85eb0b2a 0x24660c486cb122f 0x24641bf80670cc9 0xd3c1b686d504f2))) (q (q (w 0x130c26383f1122a 0x1b2c36d869f09b6 0x1eb41f049198dba 0x1b419e87ad8baa) (w 0xea413c886b1237 0xf541d286d50dae 0x243436e891907b2 0xdb448a49198d96)) (q (w 0xb7c24a491d89b6 0x19940338916923f 0x62448a834f06fe 0x1b6c34f84db098e) (w 0x2da48bc6cb0dba 0x248e0368921902e 0x249636a886b0112 0x2494493c3d50dad))))))) (q (q (q (q (q (q (w 0xf6436a8279122e 0xac23283f10d96 0x243436e85351232 0x136c475891c921b) (w 0x246609f88c0922f 0x3fc48ec439083d 0x4dc26e80ef0902 0x1a7c1fa890b0986)) (q (w 0x249629a826b0db6 0x1b92494c2db07c9 0xe941df892b8a16 0x2464497c6cd125b) (w 0x1943df4931921a 0x1b5c47f86649267 0x136c48a88b106fe 0x9ac36986db0d3e))) (q (q (w 0x249436e82790112 0x103408980f2926b 0x17642f585fd0826 0x16042e882ff0672) (w 0x15042a185df0b42 0x1a74368806b0002 0x1b5413c80891242 0xc44256892710d6)) (q (w 0xac23283f1036a 0x24d449286dd0a6a 0x24341ec86d51262 0x115410c41138552) (w 0x1b4c49787e90992 0x249628586cc921b 0x131c26e86e50136 0x44c00a890d009e)))) (q (q (q (w 0x2492486c69f0da6 0x137437284c90fd2 0x243436984530986 0x22447f41138226) (w 0x9e436b83a5121b 0xdfc19586650daa 0x136c48b89151162 0x9ac36986db0d3e)) (q (w 0x7bc0e649158dba 0xe4321491781fa 0xf844658494925f 0x3ba49ac2df1263) (w 0x115407e821310da 0x22fe474819d117e 0x8f22dcc5b904bd 0x21b404c80ef03d2))) (q (q (w 0x84c10c84dd0392 0x22fc22a84c70032 0x24aa11ec8e9033a 0x2e432148bf89ba) (w 0x22404f88ff0cca 0x1b340028003125a 0x1b6c34f86cb047a 0x8f636a82790a6a)) (q (w 0xf82496c089016d 0x24b41d249378752 0x18942f08567126e 0xcf42e985d50c72) (w 0x9e4435823d00da 0x24541ec89270daa 0x1b3211ec6dd0226 0x22fe26188e9117e))))) (q (q (q (q (w 0x21f41d9822b0d05 0x188431984f30a42 0xcf410d85d30c72 0x1b2c0d1806d042e) (w 0x1b5c13c886b117e 0xf641ea839b0daa 0x136c26e86e30dca 0x115c26184c90996)) (q (w 0x1a7c36e823d08a6 0x8ae089800508ce 0x3bc24081011239 0x18ce00e841e847b) (w 0x8f40748907083a 0x9ac1fa84c309ba 0x1a7c29a81130456 0x79c36741138db6))) (q (q (w 0x8f603b86648457 0xf842c7c7bd0b1d 0x103245fc0630376 0x127427f45878b0e) (w 0x241e03388f8893b 0x245631c85e107c5 0x247621582df0b0d 0x1fa249cc5eb0bb1)) (q (w 0x31c17a493b827e 0x24fe24183ef127b 0x25060d1800b0281 0x250e2f685ad11d9) (w 0x165a4a2c2df121d 0x6c1a445978b5e 0x250c1f04947868a 0x130c22685369287)))) (q (q (q (w 0x1136089839f065e 0x14da4a4c19d1249 0x44c226894b889e 0xcf430785d68227) (w 0x25361088140889b 0x12524a7c06d0f7d 0x1f4616f87910fa2 0xd124a8c597037d)) (q (w 0xf8a4a9c947050a 0xdcc45b495585be 0x72c00c810c92af 0x11342fd49598392) (w 0x15ac02e8413069e 0x7c40e481cb01e2 0xac4a6444d81de 0x256e2648465129b))) (q (q (w 0x253a4aec0990d05 0x2524365494f8112 0x12f445b834f129e 0x252636a86d70db6) (w 0x141c2c3c4290b0d 0xd3c1ad866503f6 0x113407786cb129e 0xfc448e86e31292)) (q (w 0x1b5c13c82df12b6 0x14d41ec83d50daa 0x119c34f839f074a 0x1b7c23d82c7057e) (w 0x11cc36e84770dca 0x1b6c369811304e2 0x3fc49d89409293 0x10f420e841f003a)))))) (q (q (q (q (q (w 0x132423280ef09ce 0x25241fa84890986 0x9c415f847708f6 0x1b4c36d869f0226) (w 0x183c2f383e28227 0x250624a893b8c1a 0x183430785e707c9 0x23dc19c460d892a)) (q (w 0xfcc2c3494985be 0x177c0fd85f30a0e 0x199412f85b701de 0x253e1ab835b06a2) (w 0x23ec4adc06d016d 0x17ac2d785fd0ada 0xecc1f185e90bda 0x142c36680990d06))) (q (q (w 0x177c2f9858107e6 0xd5c1a8825f0b6e 0x1b4416f82791292 0xbdc25686d90d3a) (w 0xaac18386d50dba 0xe8c04484730dbe 0x11dc37282c7057e 0x1b4c089830504e2)) (q (w 0xfba2b6c6d70db6 0xdcc13882c7058a 0x22447348fb8606 0x18942b3895f8746) (w 0xca445b49618baa 0xce24b1c2711162 0xe14332827912c2 0xb1c16283ef069e)))) (q (q (q (w 0x1b5417b8963057e 0x1b4c089856d11f6 0xfba47dc6dd0db6 0x22c41948327093a) (w 0x1b6c47d847304e2 0x12762b681130da6 0x199247dc9050dc9 0x18b42d84961818e)) (q (w 0xfcc2d8c25f0bde 0x1ed420682dd09a6 0x182431085fd092a 0x174c2ec86390bd6) (w 0xb7613c842b0672 0xd7c33280c70c85 0x1b9448286d505ba 0x1a7436882ab08ee))) (q (q (w 0xbdc23384ad0db2 0x1b8c36f856d0226 0x9c216ec6dd093a 0x1b6c16e849d860a) (w 0x127216ec1130da6 0x1b6c16e856d88e6 0x23ea16ec1130da6 0x1b6c181827108ee)) (q (w 0x21aa181c1130da6 0x9e44a4834f129e 0x1b44155847b05be 0x1b6c36c869f0d3a) (w 0x44c17b8467095a 0xc0c36a86df0dba 0x44c36986db093a 0x23ee215840c8607))))) (q (q (q (q (w 0x249a482c1210399 0x1b4c2b682dd0606 0x141a16ec1130db6 0xc0e21e841f023a) (w 0xca4138847b01dd 0x259607f841e929f 0x40418688410745 0xafc163841f08ca)) (q (w 0xca44a78271087a 0x44c36986db0d3e 0x40616e848907ea 0x11ec232894d0745) (w 0xc1413882bf058e 0x1314420c48907ea 0x44c16e83f50202 0x40634f86db0da6))) (q (q (w 0xd442d9c5b304bd 0xf824a6c61f06ae 0x10f4077494f8bc2 0xbdc4a48273083a) (w 0x44c16e848907ea 0x3ba4b3c69f0db6 0x11ec4b3834f0606 0xf5436a82710dae)) (q (w 0x1a7c0808307060a 0xfd408986d30db6 0x40636f82dd0912 0x107420f801d0505) (w 0x10743e58426803b 0x1b5443589488f97 0x1b7c08982f7060e 0x122408087cb04e6)))) (q (q (q (w 0x252636d82dd07ea 0x210423b84e70989 0x1b5c18283d504e2 0x1b6c34f81011292) (w 0xb741fa81130da6 0x44c36986db0ada 0x44e42b82408203 0x118216ec4d90a55)) (q (w 0x174472456d8546 0x254c1a78285069a 0x23b436748418da6 0x17403188cc9293) (w 0x142c45386cd11ca 0x1b4c4a9834f1082 0x1b4c4a983790cca 0xa9c1cf88250dca))) (q (q (w 0x210636d86d304e2 0x210436b837312a5 0x24b2420c3d90da6 0xea416f806d0b22) (w 0x9c445582a7073e 0x1b5436f86db0da6 0xa9c45248cd8d96 0x2334472c6d7114b)) (q (w 0x210436d86d304e2 0x259e41282dc919b 0x47c22349698dca 0x7cc03981ca92d7) (w 0x67400a88ff0cca 0x142c366809d0136 0x22ac04486d50d3e 0x9e436d86d304e2)))))))) (q (q (q (q (q (q (q (w 0x233436e88410daa 0x1b6c369827111ca 0x40436d86d312d2 0x23960328664919b) (w 0x24542fb496d867a 0x7ec2838429081a 0xd3c1ad866501de 0x1b7436d869f105a)) (q (w 0xecc4ae83a4922b 0x1b3409a89150752 0x1b7c16f806d0a16 0x113248ac6dd04f2) (w 0x1b2c492819d026a 0x11841f88279122a 0xf5415386d708ba 0x1b6c36982710d3e))) (q (q (w 0x1b7408088410daa 0x4044b488cd0a6a 0x97a226c6db0da6 0x177c13b85b78b6e) (w 0x38c1f88577081a 0x134c26a81150986 0x1ed427a849b0996 0x17ac31485fd0c22)) (q (w 0x24c41ef846b0bd2 0xe7a26ac2df0856 0xd3c26a83a9054e 0x1a7436886d712a6) (w 0x9c415586dd0db2 0x1b8c36f86db0da6 0x139c2614841889a 0x9c44528840919b)))) (q (q (q (w 0x1352420c6db0da6 0xea41dc86d710d6 0x1b4442082a7073e 0xaac36e86d90d3a) (w 0x1b7c36d86d304e2 0x153a420c44d0dc6 0x1b7c16f86dd0856 0x25760f38240922b)) (q (w 0x210437282a71111 0x210636d86d304e2 0xd84237c14708dd 0x1f5c24a849b06ca) (w 0x10ac36c86d10c12 0x25a63d784ee8faf 0x14b41d484cb07be 0x147c1ef496f8a62))) (q (q (w 0x17dc31c85e10fae 0xb7c206891d0f82 0x117443583f104f2 0x1b541ea82a70dae) (w 0x10ac420853507b2 0x40436f844d0dc6 0x1b4c13882ab0dba 0xba4253444d8db6)) (q (w 0xd2403886648faf 0xf8a420c34f06d2 0x5240774847908e 0x1a7c25184a70882) (w 0xba432149718db6 0xa9c230897112e7 0x120c29b49718906 0x25c44b9844892eb))))) (q (q (q (q (w 0x1b6c138844d0906 0x1b3a226c1010da6 0xcac1cf49718486 0x25ce2418459116e) (w 0xb724bbc09d074d 0x8444924979877e 0x1b6c4b98536924b 0x25ce22684db0986)) (q (w 0x23e24bdc2350d9d 0x25fe332897d80ca 0x22dc16f834f06fe 0x1b7413c86db0dbe) (w 0x128c2fe889a9303 0x23e42ec82d50bd6 0xdfc3328065067a 0x1b40dd45d9869e))) (q (q (w 0x1b340ce86cb1137 0x183c2c981890a16 0x10a40e8840d0bf6 0x26042ec84ff0a06) (w 0x1b9436a86d704f2 0x14d44bc83d907aa 0x130c26383f112e6 0x113436e810109b6)) (q (w 0x1e443dc87b48b27 0x1ee616a890e8bb3 0x176436f84830892 0x254c36a886b04f2) (w 0x1b4c36d839f0546 0x1b742c986e30202 0x1134197832d0996 0x25e6369895292e7)))) (q (q (q (w 0xd7c032881d09dd 0x1b7c33282790856 0x1b5429b8483127e 0x9ac4b986d712f2) (w 0x132c36e85930dc6 0x2076226832f065a 0xe7a49fc4691261 0x14dc19584c308b2)) (q (w 0xf7a4b9c81d089a 0xedc36b886b05be 0x18e42f0839f0752 0x10ac13c840d0bee) (w 0x11644a986df0daa 0x113436e86d30906 0x130c1f885930dc6 0x14aa40ec973103a))) (q (q (w 0x207429b4973877e 0x1b7447d86de903b 0x135416f893e92f3 0x79c11e44d58856) (w 0x1f0211ec6cf10fa 0x9e426a891d0a3e 0x1e4442885f889ab 0x24522fcc6df12f2)) (q (w 0x1b7413c84c307e2 0x214629586e48f83 0x153a2fbc7bd0bed 0x153e36e84a50852) (w 0x153c0c2817f01dd 0x112416a82f30a9f 0xf5436b886b0f82 0x9ac36d869f04f2)))))) (q (q (q (q (q (w 0x1b5429a86e30dba 0x164c40e84c307e2 0x11723dec101089a 0x13542ec83f10546) (w 0xa8c48744d584f2 0x245629a87c188ba 0xbcc48a83f10a9d 0x135436f844905aa)) (q (w 0x1a7c34e86d104f2 0x14d436e86db0db2 0x1b941ea86d710d6 0x1b543de84cb09ba) (w 0x113413586e3103a 0x20741ec85930202 0x18a428987b4889b 0x24c41ef85e90bd6))) (q (q (w 0xf261e4852a89ab 0x502289c2790f21 0xe822a7c20b0296 0xcbc37283d5124a) (w 0x164e26184c909ba 0x164c2f4c2a704e1 0x122422e86d30db6 0x404226884307ea)) (q (w 0x21ac21484ee8b27 0x1ef637186d3003a 0xd244a3804b0029 0x18e431087bd07b2) (w 0x1b4c34f87910b8a 0x1f2c13986df0546 0x23522e2c02f0db6 0x137437284c9124a)))) (q (q (q (w 0xb541f2481d8986 0x5242f284a711ab 0x10e431180ef0c4a 0xf6400e886b0f7a) (w 0x1a7c36986db103a 0x1b5c19684db0b8a 0x210c26484c30996 0x122408083f508ba)) (q (w 0x1b6c2f48593089a 0xfd4244845d0da6 0x128a226c101089a 0xc142264593886a) (w 0x1b6c36988a30b8b 0xfbc17386428c47 0x175c19c834f0d3f 0x9e44bc85fb0c1e))) (q (q (w 0x9c431183070daa 0x14d436e82f70b8a 0x1b6c369844d07e2 0xee44af45c58906) (w 0xce42ea86250ace 0xe1436a866504f2 0x22dc4ab8963069e 0x12ec22c85c50dc6)) (q (w 0x113417b86d30db6 0x171624185350dba 0x20222fdc81b0671 0x24ac366460f83ce) (w 0x1b6c25f82110792 0x640e442118da6 0xee434f43c98396 0xe1447386648c47))))) (q (q (q (q (w 0x18842b387b50dc6 0x174c2ea86390c4a 0x132c311834f0672 0xe8c0448211098a) (w 0x9e415383b908c6 0xc1c18286d504e2 0xbdc08086d30db6 0x1b7c29a86dd089a)) (q (w 0xfda108c5c50906 0x11402d43f784b6 0x6a606e81a88b8b 0x138a085c0d90215) (w 0x101c27244e3880e 0xa0e12a828289cb 0x5020d3c0dd034d 0x964187414181b6))) (q (q (w 0x43e06c810e861f 0x1382142c2550509 0x3740d244e1880e 0x68e06e81a2834b) (w 0x1f3a273c40709cd 0x100c22345d384ae 0x112e201844a888f 0x227a240c4050901)) (q (w 0x101c14f45d587b2 0x188e12c8892853f 0x22f231cc2551191 0x3742a7469f865e) (w 0x34e069812c8a9f 0xa92096c3ff09ad 0xfec21942a5849e 0x66606a81988867)))) (q (q (q (w 0xbfa079c0d101e5 0x34407a42ff84a2 0x35e06b83f281a3 0x65a07ac073122d) (w 0xf2c47740d581aa 0xf2e1ad8906832f 0x21f9c5410001 0x14f400044d78a86)) (q (w 0x629f80008a7b 0x38a29fc56f01c5 0x15cc07145418ae2 0x15be2ba80e28a87) (w 0x6ca071c57701c5 0x16d412f41b38b1a 0xae62e182b884bf 0x157a287c6310a1d))) (q (q (w 0x18dc15c455f8c6e 0x154e31285528573 0x15520d9c6250365 0x16bc2ab45558bd6) (w 0x15c631685ee8aaf 0x15022b9c62d0af5 0x187c2f845418c5e 0x15de30f857e8aeb)) (q (w 0x150a29ec61f0a79 0x187c2d945438c3e 0x630380008af7 0x97a2b7c6070add) (w 0x177c2df425f8c0e 0xfce2ef83f28aff 0x15722c6c5df0b6d 0x16842c1455d8b42))))))) (q (q (q (q (q (q (w 0x162e2d0858a8b07 0x5226bc5a109ad 0x37c00a40d981b2 0x36e06d801481bf) (w 0x5206ec0dd0029 0x1ab400a40e781ce 0x16be35c80148b43 0x522d9c6c10029)) (q (w 0x1b1400a45b58d7a 0x5632080148b6f 0x3ba003c00701dd 0x44077400d801a) (w 0x3be35780ee8023 0x35e1fc825301ad 0x37a1fcc4070d3d 0x92c2d040df84b6))) (q (q (w 0x3be39b80ee8b43 0x16ca2d7c73b0b5d 0x1cfc2da45b38e86 0x16de3a385b68b6b) (w 0x127200ac64d0029 0x16fe22686db0da6 0xd4e1ae83530b19 0x14da1aec5fb0f69)) (q (w 0x84610885c387aa 0x1b6c36982a70939 0xfd422e849d889a 0x84424481010bbf) (w 0x3400380dc8423 0x17be11082408bd7 0xcea2f8c2c7094d 0x6ea2fdc4f31036)))) (q (q (q (w 0xc9c46946078b2e 0x131419484c8864f 0x189624285368c3f 0x13d2316c4d70be9) (w 0x58c21482450f4a 0x2172317c4a70946 0x18c60068011000e 0x217231bc0f10849)) (q (w 0x86c40446418212 0xbdc1d0469f8996 0x237a356c33b0112 0xa041a646af80ca) (w 0x1af613982d28d73 0x9c2089c5ad0225 0xede36986db076e 0x18c22fdc0670bf5))) (q (q (w 0x902360c6db03ee 0x119c22e46c58f2e 0x1e960c989128e6f 0x120235ec6bd0689) (w 0x1f3e23287bd829e 0x17ea40dc4670929 0x163430045fb83b6 0x90444284f28c03)) (q (w 0x176c40c85ad0c42 0x224e2448536903b 0x227e1af893d0cc9 0xd244a3804910b9) (w 0xe7c1d0802d116f 0x9c4464c301117b 0xedc1ea86d30db6 0x159c25887ba91a7))))) (q (q (q (q (w 0x44a3ddc8e70d5e 0xbdc19d85db103a 0x79c3dd80890742 0x31c367866500ca) (w 0x9c417a81970196 0x84437086d30db6 0xfbc46986d5113e 0x1b92089c3b707aa)) (q (w 0x44c37142f58a12 0x6ec25a84f28227 0xfbc1788642913f 0x234e1ea83b705e3) (w 0x1b32477c5090dc1 0x234c08949158a1a 0x236411689148227 0x1eea469c5090dca))) (q (q (w 0x1b3a48ac08903ce 0xf541d0891511a6 0xcb436a8665069e 0x44c1b5832506fa) (w 0xedc36986db04e2 0x44e10886e10dc6 0xdae445807510b9 0x237429584790c61)) (q (w 0xbd41bec6db09be 0x9c41db811306f6 0x84437086d30db6 0xbd626f852a8227) (w 0x21421bdc20f0281 0x190a1dbc4cb099a 0x10a425148518182 0x234e271852a9117)))) (q (q (q (w 0x24562d587fd07c9 0x544318c6db0c61 0x247612086ce922f 0xf3e1e783d104e1) (w 0x18c21e8c32b1185 0x24960c288c382fe 0x10c424d811509e1 0x24ae21b841c8863)) (q (w 0x24f614a82910945 0x24fe253829b0949 0x12a23d4c4890f51 0xfd44664957830e) (w 0x258e1fa845c92bf 0x6b409649818912 0xb4a4c1c4ef09ea 0xbca4c2c2b1055a))) (q (q (w 0x120c25184a5124a 0x10a4469826704d6 0x1b8c29584cb09de 0x26260c28630930f) (w 0xce419e804105fd 0xbfc26b85d09317 0x10619c833d0082 0x263608084370f51)) (q (w 0x9c421c893d0f51 0x52c26e82a70c62 0x14c4295884312c6 0x121436d86d308e2) (w 0x1134143825e931f 0xce44c582f70b9e 0x173e37086d10db2 0xc344c8c27f10b9)))))) (q (q (q (q (q (w 0x249432149938f52 0x1ff41f282d5094e 0x1b9423889870c52 0x249643583a907b6) (w 0x128a4cac4530749 0x147c27748d591aa 0x17741da451f892a 0xdbc45b43b58af6)) (q (w 0xe7c1d082a9054e 0x17761ec86db0da6 0x265e23982a708b9 0x221c469832d1191) (w 0xb4a4ccc3d908e2 0xb7c1f2499b854a 0x1fae24187ea933b 0x11ba35cc07b0d71))) (q (q (w 0xad624a849b056a 0xdec1d0446f8856 0x117c194814b0552 0x221c469853108ba) (w 0x11bc36f848308e2 0xea437186d10db2 0xdee20483f70dca 0x22f61ec83071179)) (q (w 0x1ea44c684370bbd 0xbdc3d683388bbf 0x25c1e947ad84e6 0x1ffc1f0499f8baa) (w 0x99c22647ff8482 0xd124d0c6db12be 0x113413d87a9053a 0x994133899e9347)))) (q (q (q (w 0x267e183844d0552 0xd1a4d2c14b0281 0x9ec412436b86d6 0x1b6c36983450bba) (w 0x25c2ea45dd87b2 0x6ec25b833a934f 0x1ac13a88709353 0xeb41d887bf121e)) (q (w 0xa8c04480990d06 0x1b641d4839f0742 0x19024d5c69d0da2 0x27445c464190ce) (w 0x26b628686cd1173 0x74421486410849 0x6e24d7c4f309de 0x13d425984290c6e))) (q (q (w 0x18de365887d09e6 0x26c604e82a90745 0x18de36784890c6d 0x1e8c19c84b10f69) (w 0x26ce2f085e51032 0x175c25787c312f1 0x26ac17b833906ba 0x1b7c16f89b307be)) (q (w 0x224c36e827912ea 0x1b3443586d50dc6 0x230a1aec6e10a1a 0x1fac25386430872) (w 0x230e238853505aa 0x1b8428485351249 0x26ae09a8630924b 0x24f423084250236))))) (q (q (q (q (w 0x20941c68437127e 0xf7c2f287a3130e 0x1b4c23888c3124a 0x1b9443583db0db6) (w 0x1b8428686cd0a12 0x4a2461c35d0a6a 0x190c0f780ff004a 0x1264318842902c6)) (q (w 0xedc2338479092a 0xe92012c5090dca 0x26ba094c09d0552 0xede28686cd004a) (w 0x14c41d28457042d 0x18dc036822d125a 0x142437283b70d96 0xede28686cd0252))) (q (q (w 0x266c492c4d70b81 0xce44c282fd130f 0x15243d183b704e6 0x1f642cb88451032) (w 0x17b42f085e70bca 0x1a7436883a907ca 0x19040e649b585be 0x12c436584f303a2)) (q (w 0x20b419c805d00da 0x1b3409483b704e6 0x17b42cb87d90a1a 0x179c2a485e11032) (w 0xede1ef85e50f46 0x85c21484550839 0x19062338529092a 0x17431881ef0395)))) (q (q (q (w 0x12c4296833b0a9e 0x142437289af0996 0x14343668135027e 0x8b4271852c8a9f) (w 0x1904230854f0c6e 0x1b3428486e50dc6 0x21a2a7c6e10a1a 0x13cc0e881cb0b8a)) (q (w 0x17403684b10d96 0xa4c14b882d0672 0xe341c7854f04e6 0xedc1df8825078e) (w 0x165c40c85490f46 0x17b42f085e70bca 0x1b6c36989b507be 0x1b9443586d50dc6))) (q (q (w 0xd7429a86e10a12 0xa5e46186df05be 0xec4018846d0571 0x156c0f080910a7e) (w 0x421884f31062 0x12c417e82f90a72 0x15243d1833b05a2 0x179c2f185e51032)) (q (w 0x1efc1f282750bc2 0xb7c286806511f2 0xfc40c484b88003 0x26bc09f84650432) (w 0x1b413986cb004a 0x15243d1833b0672 0x179c2f288190c2a 0xe5c1cc83e50bc2))))))))) (q (q (q (q (q (q (q (q (w 0x199414b82f70716 0x230c36f82df0002 0x1b8c34e86d10db2 0x1434366886b0daa) (w 0x61ae85350dc2 0x1174133838d11a5 0xb7c36f84710892 0xfdc29a86db05aa)) (q (w 0xc623887c0804b 0xc436f89b307c9 0x1b741fb8279004a 0x1b8c1ae85350002) (w 0x1424372886b0daa 0x160406840018dc2 0xc6258833a804b 0x1194080813f1321))) (q (q (w 0x34624483f512c6 0xa9c15489910b7d 0x142c18686cd01a2 0x177c4c786e51342) (w 0x145c12040d18912 0x53c132848083c3 0xfd44b184650202 0x9fc21342978912)) (q (w 0xb4621487a88573 0xae21aec8f70675 0x67c42e82b98212 0x23c21dbc48907ea) (w 0x21143d1879104e6 0xa8c1f285e10bca 0xb7c244804f074a 0xe92218c3f50992)))) (q (q (q (w 0xedc48582a90056 0x113426484310346 0x9cc16843b787ea 0x20642a48339092a) (w 0x119c1f285e10bce 0xb4617b839712c6 0xb7c2448893076e 0x18ac0788950876f)) (q (w 0x9fc03688f1084e 0x4a40c487e90d96 0x1b4c22684c911d2 0x224c168848907ea) (w 0x1b7c16f8489076e 0x21ac36a86e301a2 0x263414b40d18002 0x26841c887ad12c6))) (q (q (w 0xea4244886b0daa 0x109c14a841e84ff 0x258c1c6853685a3 0xfd424484c30a46) (w 0x10a449a86de876f 0x258c3d485df08ce 0x9fc1db83910f5a 0x1b5424480d10752)) (q (w 0x2da068c00110d6 0x207213fc05d0fb2 0xf7a218c6cf10fa 0x72416f81d10faa) (w 0x131c20c86df0996 0x14dc0ce88e90c4a 0x131c29382148833 0x238426585d88893))))) (q (q (q (q (w 0xa8c29b84830dbe 0xe7a25cc6dd08db 0x245a236c6dd08da 0x1fac298893f0886) (w 0xb5416f86df08e2 0x170412e82a48887 0x1ac40c84d70082 0x243c1f288f90bc2)) (q (w 0x11b429a854f8886 0x1b3428586e5089a 0x9e4256869d0da2 0x99c273446d8dba) (w 0x674263844d0972 0x248c36544b98dc6 0xe841cf80890972 0x34423686dd04f2))) (q (q (w 0x1b8c36a886b0002 0x99c2a784e68973 0x1b440ce84c7089a 0x1b7413c84ad0d3a) (w 0x21ac00080d108da 0x12e429a86e30daa 0x114c445840c8a9f 0x113413388cd07e2)) (q (w 0x11c4298455b8db6 0x156c218822d0b03 0x144c16986df05aa 0x1f0c49683a50546) (w 0x176c2eb87d90b92 0x153c365806d067a 0x1b8c23684b90a6a 0x1b7413c800110d6)))) (q (q (q (w 0xf32218c6d501a2 0xc5c3da446d8442 0x20643d180410672 0xb7c1ef85e10bca) (w 0x26410a44b984f2 0x99c26383d307f2 0x1b34226819d04ca 0x1b7a2a7c6e50a16)) (q (w 0x1b741d484b912ea 0x1b5443584ad01a2 0x4368869d0dc6 0x60c31845c58862) (w 0x58c23686cf02fa 0x11b62418471127e 0xf6c2a7891b0d95 0x17661d4886b0daa))) (q (q (w 0x2064365806d0679 0xf8422485e1033a 0xf1c341846d0d9a 0x17141c785d9104a) (w 0x10c41d484b90dbe 0x1a7436886db0da6 0x4256886b0dc6 0x1b5406886dd04f2)) (q (w 0x116c27384c48863 0x11260ce83a30432 0x1a0c2e2c3b307c1 0x78427945d98132) (w 0x176c2d686cf10fa 0xda0f0c8190c42 0x24fc01c8475017e 0x190c00f81e1030e)))))) (q (q (q (q (q (w 0x16fc36f82d50906 0xa8c153851305a6 0x26c442e83a30892 0x418683050dc6) (w 0x1b342ec85d70b92 0x204c2f286e50a16 0x9e421882f70672 0x21ac36a80d10dba)) (q (w 0x103421488d4803f 0x13141f8845512f2 0x1b8c0ce84e70432 0x255a0f0c5350dba) (w 0x13bc321887d0852 0xf9428a82d509e6 0x188440985e507c2 0x112629a86e31032))) (q (q (w 0xb7c215851f0971 0x7c0f084490dbe 0x1b9428586cd0bb2 0x12b4371869d0da2) (w 0x15243e18001060a 0x188440985e50bae 0x10c417b83391032 0x34436e827910d6)) (q (w 0x120c221401f8daa 0x16fc28982d30dbe 0x9e41d188d10546 0x11c43ef888683c3) (w 0x15fc4cd44438906 0x12e406b89850be6 0x110c36f897905be 0x1a7436881e1073a)))) (q (q (q (w 0x175c3e185c9095a 0x1b7413c82f70672 0xfc439b849483c3 0x1b7c4bc82df0856) (w 0x14d41cb86dd0886 0x4371801f03c2 0xce42eb85490f86 0x9e4435843105ee)) (q (w 0x24dc36a80d10dba 0xbdc19c88130bca 0x34436e82790862 0xd32000c86b0daa) (w 0x243c3df827300ba 0xe841cf80890546 0x119c306401f87b2 0x1b7421582df11a6))) (q (q (w 0xc0444986e30dbe 0x266436f82df003e 0x1b8428486e507b2 0xdec1f140d18002) (w 0x172442285e70c12 0x1d41a3827305a6 0x26c15186dd10ba 0xb7c1d0839f0bba)) (q (w 0xf644d889990dbe 0xa041a541e18dca 0x9c413e834a868f 0x1b9436d86d308ee) (w 0x26c442e834f0a12 0x1b841ec850d0d9a 0xc0442e80751122 0xda433281e10612))))) (q (q (q (q (w 0x3441a7836506c2 0x143437286cd1362 0x1b8c36d86e10a12 0x1efa03ac00107b2) (w 0x1fac02e86df05be 0xa4c14c829d069a 0xd3c28586e5089a 0x17842ec40d18112)) (q (w 0x1fac05b86e50ac6 0xb7c1a686df00ba 0x7c1498299053a 0x22445e834f089a) (w 0x1b341ec83070742 0xc1c45e83a101a2 0x7e00083d900ea 0xd3c03ac93d0689))) (q (q (w 0x1b94241846d08e2 0x9744c140d18a16 0x1514302861d07fa 0x13d40a38115035a) (w 0x15243d1849b0f6a 0xf7c49885e70bca 0x164405b41ad8856 0xd2402e808d03c3)) (q (w 0x1b7c16f81ad069e 0xf1c36e868301a2 0x1b9418383b7104a 0x1b4c286850b0dc2) (w 0xf6434e86d90db6 0xa743f540d18752 0xf6429b434b8532 0x41cec48306f7)))) (q (q (q (w 0x8b443d80f2876f 0x45429f896f0ae6 0x13d4207814708ce 0x12bc268849b092a) (w 0x224c36e87b50856 0x1424372869d0db2 0x15243d186df05be 0x17842f385e50f2a)) (q (w 0x1b7c16f811587be 0xdae36d836a828f 0xe9c15188470f21 0x9cc13e885d0136) (w 0xd3c1b4866506d6 0xb7c1ec89ad028e 0xea408a41478dbe 0x45636f82df0dc2))) (q (q (w 0x118c09f87e710b9 0xfdc215849508ce 0x1b6c36988930dba 0xea41f185e70a92) (w 0x10ac40d846286d7 0x217436e83f7027e 0x15241b5827d04f6 0xda433283e30bce)) (q (w 0x51c1848391022a 0xf0c1db86df05be 0x1b8428486e5104a 0xea41ec86db0da6) (w 0x400f80d10d9a 0x1fa410c41158dc6 0xa74251414784fa 0x114c0a383450532))))))) (q (q (q (q (q (q (w 0xf4c04c85d508b6 0x267c1328267119a 0x1b6c369844d0906 0xdae18383d907b6) (w 0x120c238834b00e9 0x1b2c0ed81ba80eb 0x20921dbc189033a 0x1b6c369836b00ea)) (q (w 0x1ec21b5c30707b2 0xd141bb866503b6 0x175415185f904e6 0x23341e983f10132) (w 0x268c13282670dba 0x1b6c2a786cb089a 0xc1c1ec83db0dc6 0x1b2a1fec6df05be))) (q (q (w 0x1ed41f386dd0832 0x1e8c1db84c70996 0x19942f685e50b2e 0xd3c1bb805d07be) (w 0xb7c1d48345069a 0x1a7436c81ac86ef 0x6b636f86dd05be 0x217404e82a90ba9)) (q (w 0x9f413d81ad1082 0xff4288882506ee 0x12b4183836b0dbe 0xea406886cd022a) (w 0x1b6c36983d9003e 0xc3a000c0010dc6 0x229400fc3a300a2 0xf5413583b9054e)))) (q (q (q (w 0xd3c1c1896c81a3 0x6b613c8338822b 0x25721b5c2f70671 0x190c4b0837790ae) (w 0x1ea436e43b78d9e 0xff6176864287cf 0x21441db44198422 0x42e186d6876f)) (q (w 0xe444af44318906 0xdda224c6db052e 0x13d4332862b0b5a 0x257a1bbc34f0706) (w 0x11b613386db1326 0x18841d0881906d5 0x79c1bb84f50132 0xf541a783830cca))) (q (q (w 0xdde09a821686d7 0xa741f744b98452 0x8441ea846d0832 0x13461fe83ee88db) (w 0x1b7413c842b06d6 0x1b8410886d508da 0x10c436f86cf0a12 0x1b5c1ea89b10dc6)) (q (w 0x1b9428586cd0002 0xb64234849486d7 0x173c26987b488db 0x35c2f9846d06a6) (w 0x1b7413c842b12f2 0x1e8c2a4836b0892 0x169c2d488190f2a 0x1b4436c83b70b46))))) (q (q (q (q (w 0x84413386d50dc6 0x1b5c37285090dc2 0xd4e21886df0002 0xd4c1b5c0cb0c85) (w 0x1b921a9c0010dae 0xdc445e443191de 0x1b5c1a984310422 0x27445b44498002)) (q (w 0x142c2ea86cd09a7 0x168c24187950ab6 0x9ec11e88ed0dba 0xd141a4868304e6) (w 0x1b943718307077a 0x8441b886cf07ae 0x11241f683530862 0x25e211ec0010dae))) (q (q (w 0xd141f8827304f6 0x1b8c36d8307119a 0xedc2d1879504ce 0x10c41088371047a) (w 0x1b5c1a983d70dc6 0x436b836b0002 0x8f423b88d2847b 0x436b811304d6)) (q (w 0x8b427188d886a7 0x426886d6876f 0x1ab43dd43ed86a6 0x1b3c0f3881d00ca) (w 0xd4c1c18665047a 0xfb41a780010dae 0x1b341db86e10dc6 0x436b823d0a1a)))) (q (q (q (w 0x1b541a982670dc2 0xedc1b884d0876f 0xeec00086d706a6 0xf5400086d7047a) (w 0x7221a9c0010dae 0x10dc3f543b7833a 0x10c6000892687db 0xbc2224c8850481)) (q (w 0x84411e84310696 0xbc600086d706a6 0x436b841906a5 0x436b83d507de) (w 0x13d4065822a8833 0x45440c86210c86 0x1b7c1a7842b04f2 0xdc436a86e305e2))) (q (q (w 0x84420c83830cca 0xf9c00086d706a6 0x84420c8293053a 0xeec00086d706a6) (w 0x600086d7047a 0x4561e283c104e1 0x117423282c70f79 0x23cc0b189708457)) (q (w 0x9c4318843f127e 0x137c10d82a70296 0x221c298845d08be 0x1b6c36984710906) (w 0xbc62dd8830847b 0x9e415683539336 0xc6416f851306ae 0x1b7c21f87ea8783)))))) (q (q (q (q (q (w 0x10ca1e2c2d505be 0xd3c1f244198c02 0xbf4035833e8863 0x10ce21f827085fb) (w 0xbe416d82d710e1 0x9e417e833905a6 0xdd41b6827085f3 0x147e015814086db)) (q (w 0x153e22e846508f6 0x217413d83090689 0x1b4c15382a904e2 0xd441ef455b8db6) (w 0xa4c00e45918756 0xdfc13845bb883a 0x24ca2eec3870bb3 0xdfc1d286650112))) (q (q (w 0x21c21bfc34f064a 0x9e417e82f906a2 0x1e4a17cc2d705b6 0x1af22efc32b0586) (w 0x18c22fcc2a30722 0x141c0a886018242 0x11c421a8531094a 0x7c1cf46058912)) (q (w 0x10ec00c8424803f 0x156c13883470502 0x122436d86d3054e 0x11e44368530868f) (w 0x141c0fd86308ab7 0xd5c33282b50852 0xf8c1f2831906b6 0xad628886d10db2)))) (q (q (q (w 0x23cc2f6880b0d9d 0x54416a863107ca 0x1294251821b02c6 0x122423884350a62) (w 0x7e42834615869e 0x1ab611182408c6f 0x126414781190831 0xbe41694119892a)) (q (w 0xa3e13c89390b96 0x14c217cc2a71201 0x217220cc4790462 0xa044d883a30136) (w 0xf2c36a83d9068e 0x1994365842504e6 0x141c0fd81f1023a 0xb7c20c8631087a))) (q (q (w 0x12241be86050dbe 0x1b2c1ad88be868f 0x18c40fd81f10cca 0x118410a81350312) (w 0x744449838d071e 0x181600084890752 0x1b5435ec3d91125 0x13fc29185270c0a)) (q (w 0xd1c412843b0a0e 0xd1e00086db0da6 0x11742d582a3051d 0x1b642388483047a) (w 0x8f6000869d0da2 0x172430885e70569 0x1b4436c8513051e 0x1b2a147c2df0d3a))))) (q (q (q (q (w 0x7ec0f886650796 0x9c429a82f8856b 0x141c1518445003e 0x1b6c369837d051e) (w 0x9e416f82b50dc2 0xfdc11e86df0daa 0x1b541a386dd0dc2 0x436b84190c62)) (q (w 0x118a147c6e50d9a 0x234423b8531041e 0x13c0d3437d854e 0x14940d3c213042e) (w 0x8cc06743cb88a2 0x7c41bd83cb0a62 0x111428386c103f6 0x232446e837d04e2))) (q (q (w 0x1064318828f07b2 0xfdc00086db0da6 0x1b9428686cd068e 0xa3e36b86e10a12) (w 0x10a421f84950dbd 0xad615a86308797 0x141c2918463026a 0x266c15783cb09fe)) (q (w 0xbf415184d70b82 0x1a74368827905a6 0x206442283470dba 0xf8c2f385490bc2) (w 0x1b4c36d8825078a 0x24ba302c3a90002 0x58c09a813f006e 0x1b7c233849b08c6)))) (q (q (q (w 0x10fc150829b0796 0x33a1e5c0010852 0x4d431886c103f6 0x13fc283852308c6) (w 0x1b541ec85f90796 0x179c42285490c0a 0xf1c1e283e30bc2 0xa3c1d488250786)) (q (w 0x1b6c369834707ee 0x1b9428686cd0dae 0xa3e00086e10a12 0x14043df85250fc1) (w 0x1094332811d00ca 0xdfc1388293070e 0x1b4c23b845308aa 0x10f4244834f0db6))) (q (q (w 0xe21a3c4190c62 0xaa42e9829f006e 0x72c3654037854e 0xc3c19d804d00da) (w 0x83c10583a505ee 0x58c321803708c2 0x17842d688190486 0x8cc36783e50bda)) (q (w 0xf4427d821b045a 0xb7c1a3852b0a62 0x185421e86df0b76 0xd3c36d86d30912) (w 0x1b5400084190c62 0xbe429a837c806f 0x19941c385d9053f 0x8f436f82df12fa)))))))) (q (q (q (q (q (q (w 0xdc36e83f704f2 0x1b8436d86d30daa 0xfda01bc34f0002 0xa7c29b823d8912) (w 0xdc1ec836d068f 0xde00086db0da6 0x18c41c6813508c1 0x1b2c07f88930c82)) (q (w 0x122421280f1037e 0x9e449684b70dba 0x165c40c85490676 0x179c032897d0fb2) (w 0x199436a85ed0bc2 0xa741ba83df0dbe 0xf141a58293070e 0xd3c01b83a9104a))) (q (q (w 0x143437286cd051e 0x1b6c36986d70a12 0x261a01bc6e10002 0x44a147c27905fa) (w 0xeec1f7834707fa 0x142428686e50d9a 0xbf601b83d50dc2 0xbf4458837301a1)) (q (w 0x436d86d3006e 0x11e411c8530806f 0xd1e0f8850685fb 0x110425281210a0d) (w 0x44a1bec4710906 0x1b2a089c26704d6 0x7c40fd866500ce 0xf2e00d863886ff)))) (q (q (q (w 0xa4c2dd83410899 0x1b4c3d483f50912 0x148e14a83448683 0x4d410945d9889a) (w 0x176230ac19d0c0b 0xa5a2ecc30707b2 0x132224ec43b093a 0x4044b34641861a)) (q (w 0x14ba360c6db0da6 0x18c05b46e382aa 0xb1c15f839e8e6f 0x1eb60ce82148f27) (w 0xc1c1ec85231049 0x148e36d86d3117a 0x418383750899 0xb7c4cd47bb806e))) (q (q (w 0x17cc241857f0dbe 0x10341f880d708ba 0xce42eb85c90f86 0xa9c4c086dd04f2) (w 0x4042df82f70556 0x10a414e84ad089a 0x1b5401b834f0dae 0xe1c4bf47bd8f76)) (q (w 0xbc23e0c34f089a 0xab428c899b085a 0x179428983df0b22 0x175c40985c90a92) (w 0xb7c3e082f70672 0xd3c36b86d10db2 0x1ef41a086dd04f2 0x1eec36a80370002))))) (q (q (q (q (w 0x11341c388e485e3 0xd3c19c833d05ee 0x190c23a89888f83 0x10c416a84a30952) (w 0x120c3e088130bca 0x1b7413c82f10dbe 0xdc36b80010682 0xbc63de87bb0daa)) (q (w 0x1b92218c5910081 0xdd436042f185e2 0x164601b82f10002 0x1042e0825d1335) (w 0x184422881909ae 0x1861ef882d0bc2 0xea416e84790569 0xd0436e827900c2))) (q (q (w 0xa741e286650a02 0x164436a86c1070e 0x1b5c256869d0da2 0xbc400084d9069e) (w 0x9e41f34061806e 0xd5c2bd42b584e6 0xad44cd85cf0b7a 0xbc625686d10db2)) (q (w 0xad417883dd0b9d 0xbec49242f1895a 0x20642e7899b0672 0x24c42f08469108a) (w 0xb7c34e86d107be 0xd4c49d846c8683 0x11b42d880d6878b 0x21144508609081a)))) (q (q (q (w 0xd5c1a883c50b8e 0x127436e82790682 0x1b4436c848f05be 0x1b5421486e5095a) (w 0x26ac23043418bb2 0x120c2df8101054e 0x10c2080c441087e 0x211440c87fd0782)) (q (w 0x9e424a86090c22 0xb7c1a086dd0a32 0x1b5408086df093a 0x1b4436c84290bb2) (w 0x142c36684ad0d3a 0x116c0a341018dca 0x22dc3f485d50992 0x267c4a3844d068a))) (q (q (w 0x1b4c45e830707b2 0xbec49282a4828f 0x1e44020833904ba 0xf7c2f088451032) (w 0x2e442b434185be 0x141c0fc86cf0c86 0x18d427f84cb0a42 0x11a41f186e50bc6)) (q (w 0xd5c16f86d906a6 0xd041ad866506a2 0x1b4434e84ad056a 0x142c36681470daa) (w 0x18436b81010dca 0xb7c4238001006e 0x4d42b643418dae 0x211431882d308ea)))))) (q (q (q (q (q (w 0xf7c41685e106fe 0x11d430043518906 0xdfe24184a30952 0x129425e81510425) (w 0x18c423a813508be 0xd441ad866503f6 0x13fc283837f05aa 0xad41a086df0906)) (q (w 0x142c36681470daa 0x1b5c03081010dca 0x1b720a3c001006e 0xd4c151842d052e) (w 0x1b642e485490f22 0xa5e16f848f0da2 0x7440e983b70d95 0x59412080f10a8a))) (q (q (w 0x35c367842f0826 0x18dc24a84990232 0x199445086090be6 0x171c42285b90b1a) (w 0x173c178835706b6 0xb7c14b85a90bae 0x13a434e86d10db2 0x147428586cd095a)) (q (w 0xad41d783ab0a32 0x51c1d488bd0daa 0x1b5c03081010dca 0x173a08cc0370002) (w 0x16b448e41d391ee 0xd4c33285cd0c6e 0xb540e9835706b6 0x1b7c28381d106fe)))) (q (q (q (w 0x22f436a82b50232 0xea428e83ab075e 0x1b643728101028e 0x401b84ad0da2) (w 0x2502080c0610dae 0x25ec318411988ce 0x16b4296821b0482 0xf7c49885ed08ce)) (q (w 0x2004120414783a2 0x14b20e9c1d10436 0x7e436781d30232 0x1b540a3835b0cca) (w 0x237436b82df0a46 0x136427f84290a06 0x4080803700c2 0x51e23e852c8233))) (q (q (w 0x136427f843f0d81 0x4080803700c2 0x18c208cc1190dbe 0xea416e852f02aa) (w 0x40426c88dd0232 0x186000803700c2 0xa8c1f889ab08c5 0x21143ca82d3081a)) (q (w 0x4042a4881a8203 0x1b3c47685a30b52 0xe0428181d106d6 0x403080370422) (w 0xa8c1f884628203 0x21143ca82d3081a 0x74e11482488233 0x231a14bc19d12b1))))) (q (q (q (q (w 0x1b3c32188ed018e 0x182424d816303a6 0xbc634186e50b46 0x4640a98157125d) (w 0x18c409a829705e2 0x10a4372810109f2 0x1b5413c84450542 0x1a0c21d86dd0bb2)) (q (w 0xa6c1ea83ef077a 0x401b82110702 0xd54438410180c2 0x2064473833d0116) (w 0x231a08cc0650ac6 0x168c47681d1052e 0x31c36786650232 0x40416c86430196))) (q (q (w 0x1b541de82790d06 0x1b341ea85d907de 0x111414d86dd0a16 0x1a7436886d90876) (w 0xdc1088381050e 0x406372800100c2 0x21142fc84d30ba9 0xdac36788ed0b46)) (q (w 0xc1c45e83bd0d06 0xf540e882110702 0x1540c681b2852f 0x10bc2a180f309ae) (w 0x15dc06b840d0826 0xd4c2de85c10aea 0x1484234846b1336 0x23b42d285a70c6a)))) (q (q (w 0x1a0c1b586cf10ae 0x1b4436c83ef077a 0x132c14384ad0d3a 0x224c36e81d109fe) (w 0xad4422879507aa 0x142c36682970daa 0x18410883810a0e 0xdc08086e50002)) (w 0xdc030821107fa 0xab 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2031790),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,80274013634694),(14,71939646596776410226426050),(15,8929224051753341321418),(18,222108194242599),(24,12618099930801560543254),(27,1982638),(32,846785444504077941287128940578),(42,15238145607655282671696),(48,1835182),(58,9335137990867450216649),(73,86322065752122),(104,133056008208589),(105,19998801963),(106,282280554095039643588122443794),(107,23757471843),(108,873790146729820294),(109,873792345753075846),(110,873796743799586950),(111,124804368777350),(113,14905419600110310195234),(114,873791246241448070),(115,873793445264703622),(119,13087637672),(121,161631833489447),(122,100616656593031),(128,138554102890609),(133,819750800968704134),(134,1035923583082487942),(135,1035927981128999046),(137,15101239470),(138,1026942224498704541),(140,68623423738781186188576714873125445657),(148,120960373448843),(150,13724936101522781667380),(160,837765199746654346),(163,1139544862318100653),(203,8855450587357031080093),(204,11289920815357093109778),(209,102266796662930),(210,133053390700723),(211,1089974476467519658),(212,133053390676114),(214,1540287703315832914),(220,11437526296992653131814),(233,869297544769175725),(240,436899746758737942),(264,133605763907758),(277,9298240007917235052746),(286,16242303203),(303,14794739153262386675778),(319,29059375130),(321,117661167575174),(322,126457260597382),(327,6937411063155531654070518642393122),(335,1139534965304303803),(338,22146547787),(346,1094502264477507655),(348,8781690634857973473415),(360,1071983720075436198),(366,1139547611231781084),(370,8892357587952331268290),(373,157234122432534),(378,1139547610761887957),(380,139104194674893),(382,139102986281117),(383,1522279351851835410),(385,9187550532427432263849),(391,1089988771796639890),(403,133605831188693),(419,1121523865061089449),(421,139104395927753),(430,3579064714901121007638),(437,15101075630),(438,9187505488733838868674),(439,8412692696941886718105),(443,103366643785882),(445,1949911),(446,1139547611097399465),(447,1085495067505270958),(457,995411528743608490),(462,1974487),(474,307039356319737415769300418588),(475,1094477526137757862),(484,101167352135815),(485,119311374540951),(486,3579082729848245289008),(487,9335079443521531822237),(488,139104060383445),(502,1139543212379734217),(505,222655534088210),(507,16242229475),(508,136355885326525),(510,123709085524142),(524,139102986395821),(528,71939646596776409152479401),(537,75264524651118265860980930),(545,9335147008512400974026),(547,1080992019110232232),(548,11807055738833969094712),(549,1117024664621220008),(567,500916249596007452038377671161135122415682),(576,1135039063399170220),(604,106115422855322),(615,13872496542212319518776),(616,8302034753247350694062),(618,2535600816101957655824631878844496),(619,224854557343762),(624,138555110105330),(625,136355885498580),(626,138554908754132),(627,138555110105300),(630,124523824041332732282282032),(647,222109671243834),(649,12322934004627232448586),(655,837765199746654363),(668,213859441066002),(669,36573843362457421347078166),(670,218257487577106),(671,14315123789751604543522),(672,14499591230488700059682),(674,15089887040847405711394),(675,3449143),(676,3481969),(677,3514655),(678,3547451),(679,71939425118740739381379227),(681,3449113),(682,3514649),(683,3547417),(685,1139541562374045869),(686,3350811),(687,3416349),(689,3383583),(693,1121515066820493479),(695,14794739135668052885538),(696,3187043),(697,3186983),(700,1139547611231617208),(703,3318091),(704,139104395952316),(705,3350823),(707,70424098443158198967468102),(709,3350835),(710,14942313105852063088706),(711,2892087),(713,9187564047075276284112),(715,3547447),(716,3383611),(717,3416379),(718,13872496542762075086873),(720,80273610948675),(726,3547457),(727,1035908187906162790),(729,1089951383434608754),(730,1080944184179867760),(731,1116972981198831736),(732,15052993570294320398402),(733,71939646596776410427867330),(737,1949921),(738,1585335794821431325),(740,3481935),(741,3514703),(745,1026940026280878283),(746,133605092835482),(750,9187505488733100589209),(751,1026942225639678146),(756,1026937276897755330),(757,8412589094357100200082),(759,1441187618846343197),(760,8892402621749313249456),(763,2941281),(765,36574286084332234618626073),(769,130854434496678),(770,103366643826861),(771,1950089428668399638),(774,4169450606599229603920),(775,4464634531777360658457),(778,1094478076094898349),(783,133605831123122),(785,1103514963975757970),(786,16175128798),(790,195167743393810),(791,596759038729620380977033912376),(792,11678351528),(793,8781695141208057766023),(794,3416445),(796,119311374540934),(800,133605830836371),(817,684627416971264024),(841,1035930179346415643),(847,9039755842973612908600),(849,819735405792378934),(851,837749804301860922),(853,864771402066083904),(854,1441220604597854264),(855,396364601467551769),(857,117659288272982),(858,1008886590141939808),(860,8523395679382683443335),(862,1892567),(866,157784281153592),(868,138550009200764),(881,1139544862049927341),(923,157233853972505),(967,1094496769738989766),(968,1504264404458881094),(969,130307027779789),(970,3383655),(971,2629919),(972,21542158358),(973,9150621011627119288416),(974,2810177),(975,846779546229465235),(976,102816283074587),(977,3449209),(978,4243016880121228509206),(979,1292599621294161976),(980,133606233923782),(981,107214867234971),(982,1094478076094898330),(983,3088737),(984,36574175471427284195803161),(985,4464634536726706651192),(986,13872496542763753201752),(987,2892063),(988,941305654340567110),(991,436897547735482390),(993,3481959),(994,100617260703894),(995,3088695),(996,15973843139),(997,614090803816416130059610947782),(998,1094496770007425226),(999,76171182144864037201608906),(1000,4169450606599229489222),(1001,1094475876802961555),(1003,8892402629995448893585),(1004,3547423),(1005,307042076661049923723839471650),(1006,828762948495417479),(1009,1094478076094898346),(1010,828762948696744083),(1011,564567761230140812156959137927),(1012,8965991420966902775942),(1013,139104396050640),(1014,8781695141208057634991),(1015,9187564043226314105007),(1016,1121523864993988761),(1017,1139547611231568050),(1018,1139543212849643722),(1019,851266649557827642),(1020,1121530463808848073),(1021,963850593868234838),(1022,3514721),(1023,3579082729848245289016),(1025,3579082725450198777904),(1026,14899970243),(1027,3383607),(1028,4464634531777360658488),(1030,2398346976349900914710),(1031,2810167),(1032,16980418780),(1033,3449175),(1034,2810143),(1035,1292581477405999126),(1036,3383639),(1038,103674724075314193145274424),(1039,1292563883072307222),(1040,2810191),(1041,9150548936445525671993),(1042,1139536064882999490),(1043,9150593984536427307062),(1044,2892119),(1045,1589819052812451862),(1047,9150593972441799458873),(1049,16980418748),(1050,869297544769192109),(1051,133606032556210),(1052,1071959527463968934),(1053,122060220686486),(1054,1071986467243778223),(1055,1139547611231699122),(1057,133606502359210),(1058,3383631),(1060,9298280537558256320614),(1061,1139547611231748312),(1062,2744607),(1063,2941271),(1065,1044962120432017583),(1066,1071983717189542058),(1067,1135002774078496829),(1068,130857387450534),(1069,1004405532986228875),(1071,16309330130),(1072,1071959527463968907),(1073,614091106047893552814687125672),(1074,16711983288),(1075,842274297670213779),(1076,1085498366644265136),(1078,130855441244333),(1079,1071959527463968941),(1080,30226244885683271100547090),(1081,30225580694794831592177682),(1082,1693481561117065272),(1083,13872496542762679066649),(1084,1116976274834137143),(1087,130857051578507),(1088,13872496541113814548536),(1089,1139543212849643690),(1091,139104597450972),(1092,76472970805837486410498242),(1094,130854568714413),(1095,130853629149353),(1097,1892574),(1098,7674633757516427788424),(1099,1139545411738575036),(1100,14899765402),(1101,1396163716999209010),(1102,9150449786876590481433),(1103,7626953570371634206016490371997718),(1104,3449191),(1105,8412728729037977485506),(1106,123709958013133),(1107,999917328870465671),(1108,8412710712439907877058),(1109,122059885224090),(1110,8412728726839155589314),(1111,864795044787658908),(1112,9187505493132019597506),(1113,1026944424931295426),(1114,13872496542762007986201),(1116,122059885076619),(1117,1896046233139953686),(1120,1094477526070542490),(1122,999920078119674058),(1125,3023201),(1126,76171477315282266889027794),(1127,1094496769738989718),(1128,139103120760986),(1129,9335169527061367455956),(1131,1585320401323089945),(1133,1121530462063894697),(1134,136905573990569),(1135,396364601467551766),(1137,157786428899416),(1139,157236001456153),(1140,1094498968359362743),(1141,134156727935186),(1142,1441220604597829661),(1146,9187564047074940551344),(1147,188572754444368),(1148,3579064714900986707990),(1149,13208413754460270772294),(1150,7626978365444732941555844298317849),(1151,436896997308579865),(1153,1099011914909311159),(1154,824256049930616982),(1155,29319698144468883112124441),(1156,130857051701387),(1158,698111274395418649),(1159,436897547735875654),(1160,1544765462205054998),(1161,252231819058167830),(1162,176478126538832),(1164,1094477526070411403),(1167,1657386792527921249),(1168,396364600662245398),(1169,396364600662482970),(1172,193520556769353),(1173,8892402627248079315142),(1180,3514711),(1182,1085498367919333575),(1183,1085498367919333552),(1185,37782510945687009954824221),(1186,508960090112999494),(1187,999917878962176135),(1188,11806780993968468852765),(1189,15906619595),(1190,119989577382464785461379138),(1191,226505905635416),(1193,69521425955105635693035714),(1194,193521630584924),(1195,8892402627796627103889),(1197,157236001693722),(1198,1441218405574606873),(1201,1094505567174320330),(1202,8781695141208057634985),(1203,76473745663678469782438082),(1204,1589837196700745816),(1205,8855486620552901755047),(1209,139104597410005),(1210,1974494),(1211,999914579554689163),(1214,3579064714900986707993),(1216,133606502359242),(1218,183624683593798),(1219,100948257759185388632817682),(1221,103375628089503363965288518),(1226,1067477921022230682),(1227,132507124908237),(1229,1504383700329660486),(1230,193521630584920),(1234,851282595832750218),(1235,1094492920508293259),(1236,846844682865367743344960528406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2106619,get4 s2106619 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2106619 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef4341836b1291 0xff41ea81d107de 0x40428380550b46 0x401b82110702) (w 0x18b202ac0610dca 0x103405b80d70116 0x1e3c1a4827300ba 0x4620c6c4ad060e)) (q (w 0x12440c686d5056a 0x158c3ca86350a42 0x215c47685a30b4a 0x32c34186650d9e) (w 0xfbc32183bd018e 0x1b7402a82d505b2 0x132c0e883d51126 0x1b6408084ff0a0e))) (q (q (w 0xe04143869d0da2 0x403080370422 0xdfc28340558dca 0x15436f82e5087e) (w 0xe0408986db0da6 0x403080370422 0xea41ea84d080ab 0x184108838100aa)) (q (w 0x14fa02ac001006e 0xfba065c0d70ae2 0x13fc14d81018776 0x8441c0805509b2) (w 0x6000803700c2 0x600083d500c1 0x9c201bc123088d 0x53c0a0405588e6)))) (q (q (q (w 0x44e194827080c3 0x46623a817f094d 0x63641282f504e1 0x15120d9c7af07c1) (w 0x6ea108c16502ce 0xc1c2614297896a 0xad615e88a88543 0x1092172c3c70a5d)) (q (w 0x27448c42f18852 0xd0626d84c285eb 0xd46186809b074d 0x11c41a583d104e1) (w 0xd561ac83e486a7 0x141a1b5c96907c9 0x13fa1bfc43d03f6 0x128a1c0c52b0bbe))) (q (q (w 0x141a1d3c271058e 0xcb427243af83ee 0xf161fa84c48783 0x1f2a1e8c2c10069) (w 0x4e410b43dd87ea 0xff61d9894287cf 0x862216c1e70df9 0xfd4232442f8276)) (q (w 0x113628586e68863 0x11a61b481e70ffd 0x77610e81dd0481 0x1bd4008800d0d45) (w 0x11b604c821688d7 0x130a235c00708d5 0x85a248c32d064a 0xfd4248449d8276))))) (q (q (q (q (w 0x13460b6815c896b 0xe7a269c32b1145 0x107a28cc3a300a2 0x1bd4235452181f6) (w 0x135621584d488d7 0x148e4b183f50f9d 0x12d42dd829d04e1 0x19022a1c3f50912)) (q (w 0x151637686a30fd2 0x84a2b6c0fb02b1 0x4b22bac217009e 0x162430d81990a16) (w 0xabc24a45778356 0x17f42e582d905a6 0x14ea157c7950c12 0x1074213842901e2))) (q (q (w 0x3a40b688628af7 0xaee15d82f28b13 0x3722c8c1d51019 0x68c26445b18096) (w 0xd2414982848b7f 0x173e1848285869a 0x16fa2ecc3070991 0x4140e645e3860e)) (q (w 0x36c06c81608bf3 0x109c08f810a8c03 0xb1c240410b883a 0x1194030845c8c23) (w 0x186e1e3868c80c3 0x1dd213dc27b04e1 0x149c272462d90ca 0x18de21a841e8c6b)))) (q (q (q (w 0x118a02ac86900a9 0x14ac29683910416 0xe4e29483928723 0x190e23285350745) (w 0x199622783970a6d 0xe4c297820d0c85 0x14dc1c5852e8727 0x19941c984510416)) (q (w 0x130c02981a30722 0x11921c8c4d9098a 0x1e1a15fc45f057e 0x21c9c7110a16) (w 0xb7c30644518276 0x190e036833a8c1b 0x2112c2250d1d 0x23434a46658916))) (q (q (w 0x142c3b346838e22 0x11d422f469d8e12 0xfcc2c246c18906 0x3400385b28d9b) (w 0x5a400346d38ee2 0x1c35346d782de 0x56236cc70d001a 0x3400380db01b2)) (q (w 0x4436c46db81de 0x1b6e00886da8db3 0x1b76296832f09c5 0x4435546df8a62) (w 0x1b963918007001a 0x73a268c48709a1 0x139a3d7c10300e6 0x5623ddc4c50c3e)))))) (q (q (q (q (q (w 0x6cc27947bd890e 0x8640a582148367 0x1f3e16882828f83 0x1c723eac3f5084d) (w 0x107a3efc72504f2 0x4740ac47e187ea 0x1b7420c47ff8242 0x138a36ec23108f2)) (q (w 0x1b8c2954801912e 0x202e09881608dc7 0x11f42c4c4870b11 0x20b623c845e9037) (w 0x85a418c48b0262 0x1382420c12f111a 0x11d443144e19002 0x122c29b480181da))) (q (q (w 0x214623884a4908f 0x73a185c30b0509 0x122421248578206 0x21ae099821690bb) (w 0x180a43dc4d90a59 0x4ec23246038916 0x221609d87fe90fb 0x57a445c10702bd)) (q (w 0xbb4138489181f2 0x640af42e785ce 0x7340e485b10a6a 0x225e412853085db) (w 0xfdc451c1310d81 0x25aa45bc19f0022 0x22f62808503053a 0xcb4133896b0a0d)))) (q (q (q (w 0xe8a45fc8bd09ca 0xb4a04bc2a9012e 0x11b2410c3391042 0x8b4124446d8466) (w 0x10d424284a49187 0x2326241893e918f 0x14b204fc02d013d 0xbbc13848d588e2)) (q (w 0x238604c83a091b3 0x239614e82930f51 0x17ea477c43d083d 0xea429845fb86be) (w 0xf3c11c853291e3 0xd641af8672879f 0x19f41ad87648a67 0xda433848f38a66))) (q (q (w 0x14c0d449018e9a 0x24043ac44bf897e 0xa544a948f391e6 0xd6c3b1490b868a) (w 0x8d412449178cf6 0x12c0d4491982d2 0x5720d4c1cd0392 0xb2c01a491b827a)) (q (w 0x14041968054806b 0x47c0af40558a0e 0xa54283491d8246 0xe2427f4925868a) (w 0x9a4203826f0806 0x5ec0c0846a84df 0x606110880282f7 0x18d21b8c37109a5))))) (q (q (q (q (w 0xa41e844d3865e 0xf461ec878e8053 0x20f231ac483132d 0x12142c9478f8916) (w 0x14ce29989008b27 0x25ca15ac2570569 0x442f5480389ba 0x15de25985768bd7)) (q (w 0x206a2b6c48d0ad9 0x120c428481b81da 0x1ee03d8856907b 0x2492428c48b1235) (w 0x243f3485786ea 0x233642f88cc8fcf 0x22f2480c35b12f9 0x3b41e748bd90ca))) (q (q (w 0x22961ea88a4879f 0xa7a2f5c0ef0bd5 0x1224291429f8786 0x162607685888a47) (w 0x1b621eec48907b9 0x123442a46d98e1a 0xfd4319828290ab 0x3c40af46338f52)) (q (w 0x24960f486309237 0x249e20184050949 0x218a496c2790f01 0x24be243810501ee) (w 0x24c620f82d10895 0x1e32429c27310a5 0x502499c7810856 0x24d622f845d005e)))) (q (q (q (w 0xafe22f82bf0901 0x24de3be842b0f11 0x3449dc0110c01 0x5a40b780ef0dae) (w 0x3400885b68daf 0x109a3bac775000e 0x4c43de47cf8f9e 0x250e03b81ca9283)) (q (w 0x14c24a4c19d0f75 0x13840a3495188fa 0x53c109414788fa 0x3400880de89c3) (w 0x3624acc401000e 0x5a40e9495f8022 0x15be2b7859e92c3 0x5722cfc16f0491))) (q (q (w 0x251a4b1c13b0916 0x22c26b4969860e 0x17ac11782168117 0x121c0bc815c92d7) (w 0x25ae4b5821892db 0x8f6230823d08c5 0x72c4b7c0490431 0xedc00c81ca92e3)) (q (w 0x17ac0e54973833a 0x22a24bcc01901fa 0xd241a6883b0526 0xa6c14c85069077) (w 0x25c60cd89709153 0x117a4bdc48b08c9 0x24c24bec2bf02a6 0x4140e4497f8246))))))) (q (q (q (q (q (q (w 0x73407f85ea9307 0x3fc3e749898396 0x263e22d83a4931b 0x141a020c2790081) (w 0x14ea4c8c5010782 0x14ee0ed835f00ce 0x25624c9c1930375 0x7c44ac49978ffe)) (q (w 0x267e1ec82829333 0xbe015802f0ba9 0x19d400680110cc5 0x73233ac675000e) (w 0x36a4d0c1ef01ee 0x3bc4d1c011000e 0x26ae0e781cb023a 0x14024d6c1830491))) (q (q (w 0x26be124852d093e 0x3400380db1105 0x101c4ac80ef0022 0x9240be89ad135e) (w 0x143436c49ad8906 0x20fc369822d135f 0x18b400889590bd6 0x26b64d6823509d2)) (q (w 0x20f24d8c4d90a01 0x26b64d681830882 0x220a4d9c22d0425 0x8b429648838906) (w 0x121c49386da936b 0x26b40fb863102ee 0x14b427c883c8c63 0x18c411a817d135a)))) (q (q (q (w 0x14343be417d88e2 0x18c33846318e1e 0x1c35a49ad80da 0x1c1a4dbc00d0022) (w 0x1bba4dcc66900ca 0x26b64d6866700ca 0x26da00ac00d0029 0x1c2d749b78eba)) (q (w 0x1dae3b5800d0022 0xe82369c0110da5 0xf6418388ab1076 0xa5414e83d09377) (w 0xf4420a890a852b 0xa5413882b5064e 0xe8445588990baa 0x1cda14ac30707b2))) (q (q (w 0x23439b44158f4e 0x20b609a882c8f4f 0x1d8a4dec1d50481 0x162c30e49bf8a1a) (w 0x101c20184fe8b17 0x84c0e081589383 0x96413188cc9387 0x122c28f49c584b6)) (q (w 0x118e22e8463053e 0x129a28fc19d098d 0x61e2418471030e 0x1e9637789ad0f49) (w 0x32a4e3c50b0e0d 0xf8a065c50d043e 0x16e44e4c2e108de 0x16324e5c36106ca))))) (q (q (q (q (w 0x12bc06b85f31392 0x13d4278836106ca 0x16ac3d185490ffa 0x10ac12085a70b52) (w 0x1872257c1df043a 0x6c409689c98422 0x90427a84f106c2 0x5ac0b886b286c3)) (q (w 0xd961b28928939b 0x24a608480730399 0x1fb63f6810512fd 0x107e20f891d1261) (w 0x103a4bfc9c70eb5 0x272a079c42b01e6 0x1ff407984f50b06 0x16ac3ca87a30a92))) (q (q (w 0x10ac2d185a70b52 0x1e542b980f28b07 0xd8410e86210a7e 0x59c0b285830482) (w 0x272c1f243618856 0x17f43ca87fd0c12 0x84429f857301e6 0x59c0b2836103be)) (q (w 0x14fe286875686c3 0x10d4280457387ea 0x182607d88ee8b07 0x1acc477c48b07ea) (w 0x5cc0b686b29397 0x11cc1538460939f 0x274e07881be93a3 0x1bbc33889ad0b21)))) (q (q (q (w 0x275611c86b28b23 0x23c24ebc1730d65 0x1ff424c83e308ce 0x23c62d485ab0a92) (w 0x193a43ac4cb10e9 0xf143a949d98172 0x237423b85dc878b 0x3ec1fa82d093b7)) (q (w 0x152448f42d18ea6 0xb4421584f10c4e 0x1cc43a8847704e2 0x193a168c74d08ce) (w 0x54c359862782e2 0xc7443849dd8a62 0xb841e6806905c6 0x1cbc3a682eb11e2))) (q (q (w 0x168c2b186b10e9e 0x16942af808d0152 0xea41dd82210486 0x22bc4e7875513ba) (w 0x1c744e3875b0dde 0x58c38389d90d1a 0x271c443875a879b 0x2776446823a915f)) (q (w 0x14a44efc93f1049 0x27860aa823a8a53 0x27720c0c2df0301 0x193a4eec9d90916) (w 0x11c44ef49e3818e 0x1cc43a884870b02 0xb4423c86b293bf 0x13743ac88230916)))))) (q (q (q (q (q (w 0x14bc29884cb09b2 0x27961c584c685a3 0x25524f3c2d10a6e 0x208c12085ab0ffa) (w 0xea43a689e709b2 0x1c74346822105a2 0x278c4ef87550916 0x27644e3875b13ba)) (q (w 0x27521e6c3cd0e0e 0x1d52313c75b0c4e 0x181a168c58105a2 0x1d6443b862b0406) (w 0x19c437784cb09b2 0x81c05b45818e9a 0x168c2c889d98ac6 0x19c40ea89ad0482))) (q (q (w 0x80c45d49dd8dde 0x277410280b70ace 0x19c44d686ef03aa 0xf36383871d079a) (w 0x1cdc2b185a31379 0x277629f87069177 0x14fa4efc47d0d65 0xb424f1c707079a)) (q (w 0x14fc05e875b0c4e 0x29c190805685a3 0x34c07081430156 0x14e41f985510b0a) (w 0x23410482eb00d2 0x16642af82d10d1a 0x90c2d185a50ac6 0x1c7437786b10e5e)))) (q (q (q (w 0x15e0c481630102 0x201c0dc848b1235 0x1d6441182410b46 0x2060c4871d0dde) (w 0xb7429789db13a9 0x1d444ee808109b2 0x278c02b875b0e62 0x56a040c707138e)) (q (w 0x824078812b0916 0x168c40385990372 0x1bbc3ac88230482 0x14ba053c08d0e3a) (w 0x29c26c82dd13c2 0x1d6c040868d0a7e 0x271c4f180570312 0x55c01a40578e0e))) (q (q (w 0x11405980b9006b 0x12fc2df800b009e 0x6942978531097a 0x15c10d82210d1a) (w 0x271c3ad870713c6 0xf343ab40578e3a 0x1bbc38381890326 0x160406080348103)) (q (w 0x2c02780450166 0x14c425e84bf0b7e 0x26b43ad83cd0a5e 0x86c377867103aa) (w 0x1c742c882210d1a 0x1c1c4e3808100ae 0x15e1ea83a0806b 0xd638380350a7d))))) (q (q (q (q (w 0xbac06980690d99 0x157c10480ab0286 0x168c2d285630b32 0xf0c2ee4069811a) (w 0x1cc43a884d90a06 0x9040e888230a7e 0xf1c34680690e3a 0xea437786b10e5e)) (q (w 0x1a4110861a80d3 0x88440640698e3a 0x26b40ea83c70d1a 0x20401a80690ce2) (w 0x271c3ad86ef0e0e 0x121c29b40358e3a 0x20626c852e80d3 0x29e0b4816f0d65))) (q (q (w 0x193a069c1251079 0x277a070c035017e 0xb7c3d8414381a6 0x1f643d3861a8327) (w 0x19c447983e10bda 0x6e63a683a90dde 0x193a168c93f112d 0x6241e243cd818a)) (q (w 0x13d40dd87550856 0x132c3d18547115e 0x1e9420a85670eae 0x23cc4d681db0f4e) (w 0x1a3404683cd0ce2 0x1c1c01a86ef01c2 0x38642383d50eb2 0xd407083cd0371)))) (q (q (q (w 0xfa438389c70eb6 0x562070c84701c2 0x13644778455117a 0x14343ab839105ba) (w 0x1acc0fb88470a6a 0x384053817d046a 0xd438389c70eb6 0x6e4040853e8373)) (q (w 0x271c3ad80e10e0e 0x26c414e88248373 0x7dc28687570af2 0x1cc43a882350d66) (w 0x1d6c01a80e10372 0x7821e2c707138e 0xf1c346808d05be 0xf1412481f9135a))) (q (q (w 0x1d54383874d014e 0xea401a80e102fa 0xeec4e3875b0372 0xd60dc89c70eb6) (w 0x9c2053c43b0a0d 0x3862538869058e 0xe4201ac0350da9 0x14c0d1417d87ea)) (q (w 0x11c424184a68373 0x38619580e083c3 0x1aca1e2c3f50f9d 0x4c423043cd83e2) (w 0x5240a9846087d3 0x12a423f8432882b 0xba446c4433894e 0x57a219c43305d3)))))))) (q (q (q (q (q (q (q (w 0x2144176447f820a 0x5cc0694539925e 0x4c449787bc81a7 0x11c4359855182da) (w 0x34e01a80d30ea2 0x11c429c855113ad 0xd4398875112ea 0x34e4bf875501a6)) (q (w 0x1ff41f183a90dc5 0x1a3411082410b56 0x24fc27c82d5079e 0x273c0a184a5094e) (w 0x1c1c39881d1079a 0x18d40c64143806a 0x1efc1a7857907ee 0x22dc04681cb00ba))) (q (q (w 0x40c4ea87fb0d1a 0xb5422082ed112e 0x78441e8851127e 0x25d423889cf08fe) (w 0xd438387310ea2 0x1d3406987550286 0x572069c97f0e3a 0x1bc3fd41438262)) (q (w 0x32c2be80f285db 0x7940ef821f0a82 0x184c2d682450486 0xb7c276849b0f2a) (w 0x6d438386b10e9e 0x842065c42b006a 0xd8406b85f5095e 0x1d4c065850d05be)))) (q (q (q (w 0x1c1c358874f0e5e 0x32e3ac8035036a 0x32c23f85730fd9 0xd436a874d0e0e) (w 0x25fc38e8511091e 0xb72065c6d501a6 0x11e40988461071a 0x91416f88f081e7)) (q (w 0x4140ac816302a2 0x4c422f80f307ee 0x14dc0e883cd08f2 0xa7401b4361806a) (w 0x1c1c29f85791362 0x4c43594037891e 0xdc0af815d01ee 0x272a01bc361006a))) (q (q (w 0x4140d4853701e6 0xd43a68361006e 0x1c7436a80d30196 0x4944b2403792fe) (w 0x34e0a581468197 0x4b2079c0f10821 0x49627884f50636 0xd8621b82ef0951)) (q (w 0x7cc21d83870a0d 0xf8e24586d4879f 0x67c3204037806e 0x14dc1ea8036895f) (w 0x13b607b81a8806f 0x129201bc3e3006d 0x75c120405580aa 0x13e628a880887c7))))) (q (q (q (q (w 0x1c00680d9039d 0x14562f580ef0022 0x180a29cc09912d5 0x21043ba454181e2) (w 0x14f42ac80908aa3 0x156604e82188a7b 0x5542afc14f042d 0x2442ae85d08ae7)) (q (w 0xcfa021c04305fe 0x2048c24d04a2 0x58c078855d82be 0x160630180008afb) (w 0xdda2c2c4510431 0x114410b4591845e 0x89a2d2c21b0b33 0x2e432e42278ade))) (q (q (w 0x184e0b685ea8adf 0x118230dc1590001 0x110402a462788f6 0x19060aa845e80ab) (w 0x2242358c135042e 0xb6c47c46cd82e2 0x196a13ac27506ae 0x60c02a435786b2)) (q (w 0x1bbe16f865680ab 0x6ea3a7c43d0849 0x19c406458f8b1e 0xa741c4475183aa) (w 0x1e9628185010656 0x5723d8c1850951 0x10b433347bd82d6 0x2274335442d90f2)))) (q (q (q (w 0x4d436047ed90f2 0x208e284867e8d83 0x57a071c1e301c5 0x21e60b881e381ee) (w 0x227607b890502bd 0x268a457c5090d91 0x21a45bc0ef001a 0x8c44db48bd83f6)) (q (w 0x5fc0c285ea91b3 0x7be0f78514830b 0x72a270c23109c1 0x217c3b841ef83de) (w 0x1b8c1c78216920b 0xdda371c231029e 0xe3c10a43778462 0x279416e49658a62))) (q (q (w 0x1dc4369496b89b2 0x256445b845e8da7 0x8c42af497f8a6a 0x85c0a482d08abf) (w 0xb4629a82310abe 0x157e1c7823112a1 0x254632d81d70c89 0x14d44d1c2a908c1)) (q (w 0x272e06c81c8938f 0x247a4e7c007001a 0x862465c9551196 0x16e248fc5eb116e) (w 0x7ba4eac3b1075a 0xfec27741ef8bd6 0x10d428343fb87fe 0x84c27088b687ff)))))) (q (q (q (q (q (w 0x96c12a841c89c3 0x7840bf897e93af 0x147427c49db88e2 0x147629a86b089f3) (w 0x52117c22f10d5 0x247a00ac0070022 0x110428346b18462 0x1f9602787e490d7)) (q (w 0x272a48fc5eb139d 0x14d408c49cb81ba 0x14d41fa898c8233 0x21ae0fd886a931b) (w 0x1f5e29a84730fad 0x13d2020c8190081 0x1b624e7c1d706b2 0xf1c29842398472))) (q (q (w 0x1c00885b493bf 0x6e426249e1801a 0xbdc1d241b98986 0x27961c6853093c7) (w 0x1c024f3c39b0431 0x142c38049e98a1a 0x27b60a488b693d7 0x27be0c1823512b1)) (q (w 0x25924f8c2350ee9 0x247a270c83309c2 0x1b2248fc0ef0022 0x1e2a36cc6d90a16) (w 0x1c4a4b2c50d0a16 0x25964b287170a12 0x7241e4806f01b1 0xaa407243c98396)))) (q (q (q (w 0x1fc04349f384ae 0x27d63d2852e80ff 0x3fc21e89b10351 0x27863b689e08353) (w 0x1c524fbc2790ef5 0x22dc4d949f986d2 0x524d9c8330bd6 0x53c4c040158ca6)) (q (w 0x27e433446538862 0x27ee03282ea93f3 0x1e1a1d9c3b30d31 0x142c32341198232) (w 0x19a4286867a93fb 0x19fc1ad875a93ff 0xece1d9878c9403 0x1c52501c5090da5))) (q (q (w 0x17ac41f4a058a16 0x12442228388907f 0x24d2503c9b10af2 0x1d2a49ac48308e2) (w 0x1b22504c7050a16 0x14243ad4a0b9406 0x283e09f8464941b 0x34077800712bd)) (q (w 0x26be4d786d292bf 0x17aa508c50d0f11 0x230c0e581cd0236 0x197a08dc22d1066) (w 0x142c33f48c3817e 0xd0c31c4a138cd2 0x230c31d401b8036 0x18e61e382fc8687))))) (q (q (q (q (w 0x1c1a461ca110e29 0x25a2508c66906b6 0x100c14a496987b2 0x10c62448430852b) (w 0x194a04ac095045d 0x8cc11c422f8912 0x8e624283608467 0x18ca1b0c5351139)) (q (w 0x12c3cf46338912 0x1e7e24589968ca7 0x218a23fc48d08fd 0x52c4d54863924e) (w 0xb4607682d0913b 0x10ca0d4c1f10351 0xe5410b443381da 0x22fe43288be932f))) (q (q (w 0x10ca070c92701c1 0x11dc231417f82fe 0x15607580548867 0x1c22231c14f116d) (w 0x9e438749ab8a1a 0x285e2868646942b 0x14343344a198cb2 0x287612c84c29437)) (q (w 0x1cba50fc41d0e1d 0x3643e74a218122 0x3bc003800d0022 0x28961dd88109447) (w 0x20e607b848b1071 0x1c22513c19b01b9 0x2383c70706b2 0x122c22f4a29908e)))) (q (q (q (w 0x1d9c1ac875a9457 0x28be2848786945b 0xc1c45288ad12a5 0x26fe4df87089463) (w 0x1acc3ba8359136d 0x28d6286870e9467 0x1d8251bc50d0e21 0x28e63c2875506b2)) (q (w 0x1c1a51dc50d0e29 0x26fc46183590a7e 0x28f609788b68a7f 0x198a15fc0db057d) (w 0x32355c6ab03ce 0x156251fc2170462 0x4cc00645598272 0x66c06d4a3f947e))) (q (q (w 0xbb210ac217042a 0x26c2da407780ee 0x2906286872885db 0x49222cc4590a6d) (w 0x4f448445379392 0x8624e4c48b1213 0xe82521c13b0336 0xf1c34c4a45878e)) (q (w 0x119412b80dc948f 0x290e521813b0432 0x220a524c17303c5 0x1962069c93501a6) (w 0x3dc0ac4a4b92da 0x293e2438173149b 0x8522c4c4750b11 0x142c50a421587ce))))))) (q (q (q (q (q (q (w 0x14426443e7925a 0x48451e4051809e 0xd1251ec15f02c2 0x128a528c25904aa) (w 0x173a529c403080a 0x1a7c298407980f2 0x37c07382be8b9f 0xf44528827a857f)) (q (w 0xd16148834484f7 0x96c12c80130b7d 0x10cc0a5823c8d3f 0x1fb63f686e88867) (w 0x15ea52ac0c10c8d 0xb0c2f84a5783b6 0x1f9a2f8c2bd082a 0xb0c25147e784fa))) (q (q (w 0x296e0bc815e94b3 0x232211cc1790471 0x1b1417548c988e2 0x276430342218442) (w 0x1b162f685e10c0f 0x1d3e24680fb0e9d 0x32304c48d0c11 0x17844ce4095812a)) (q (w 0x297e091815894bb 0x1bc2530c16302b9 0x17c2531c6f912aa 0x298412245f18906) (w 0x20fe4ac883e94c3 0x299624184410945 0x299e3d6802b0fc5 0x6f40b180f102b5)))) (q (q (q (w 0x29a62d68597048a 0x145407b87ff0399 0x57400045158a6a 0xebe22083ae94d7) (w 0x196250ec25b1439 0xd9c2dc4a6d8172 0x11fc000436386c6 0x5621b3c24302c6)) (q (w 0x29be246816b0262 0x141c281843f0225 0x55e0ab80b28227 0x1e2478c8f10489) (w 0x484276407987b2 0xc005807c89db 0xc8401e887094e3 0x23d624288f48643))) (q (q (w 0x231a2c9c59302a6 0xf405b4a7388ea 0x1b4a01ec05f0106 0x4ec447405f83ea) (w 0x223e00081f58916 0x1e8c2d184491169 0x11260f385670ac6 0x1b8253ac2a706d9)) (q (w 0x10cc2984a77908e 0xe8c180827108ee 0x1d0c41283d9073e 0xfbc3b144338ee2) (w 0x66253cc2d505be 0x9020ccc12d0b16 0x2fc394458b8f3a 0x29ee1ec87568f3b))))) (q (q (q (q (w 0xcf413c88550ef9 0x20e253ec5e11032 0xb7c29c878302e6 0x29fe2e283e50d2e) (w 0x19ec48b806514fa 0x2a0609d87630ee2 0x259409d877114fd 0xcbc0944a7f8a22)) (q (w 0x219c31185b309ca 0x1e240f985030fba 0xf643ab834f06b2 0x16cc1fb89088253) (w 0x14d43ee88670bf2 0x7ac4768728865f 0x14e434b832f03a2 0x29f42d6805d1342))) (q (q (w 0x2a040948a7f0bda 0x25941ec813b0eae 0x4a61ed87710a22 0x7cc3ff86dd0da5) (w 0xfda197c13b0a6a 0x219c2d9890910aa 0x4ec29a832f0fba 0xec41d6858c865f)) (q (w 0x19453e827511ae 0x1a5c197867b122e 0xf64236850f0eae 0x1e2c1ed87410ede) (w 0x4a609d82010252 0x1d8a197c38f06ed 0x78a094c3d50252 0xeb636981e38a6a)))) (q (q (q (w 0x564515810507ed 0x14d41d6813108f2 0x27921d6c12912ca 0x14d423c841502a2) (w 0xeb427686d30763 0x25ba094c12912ca 0x41421343ad8336 0x12940b9800088db)) (q (w 0x21aa272c5350882 0x21344ad44ed8bba 0xa8c04482d30a1f 0x24ea29cc39f0742) (w 0x1342311c00d000e 0x22da426c6230262 0x29c1fb486b83f6 0x1fb621687ec814f))) (q (q (w 0x72484c4830f91 0x14343a1491793ae 0x1f2444b493b8e0a 0x5b4437489788e2) (w 0xa4420e496f890e 0x19419d401d803a 0x14d420f429186be 0x1ef609887bc883b)) (q (w 0x1f6412087a111cd 0x4c432047a18b5a 0x7a42cf46418a6a 0x7341e585068b3f) (w 0x279620b81588797 0x121425444a18942 0x124c1f24a7d8872 0x168c2f084f5048a)))))) (q (q (q (q (q (w 0x124e2b385630f46 0x29fe097816902b9 0x582540c1531085 0x258a541c0fb091a) (w 0x27343274a8582a6 0x4ec29a815c939b 0x4ec4e6815c950f 0x15e201ac535006a)) (q (w 0xd442345798bba 0x122c53040358daa 0xa9c3c746d58276 0x29c0c6478f88ee) (w 0x4ec44140a79456 0x121c07d815e939b 0x160c1e083fe94c3 0x1bf444086f68783))) (q (q (w 0x168c31088fc8b07 0xc5c258898a9103 0xf9247ec5d10672 0x1434373498b86b6) (w 0x97417d89869513 0x211440c80410672 0xbee13c83e50bc2 0x45c0a281af10e5)) (q (w 0x214122803d0106 0xe7c04f83a0822f 0x51604e85b4813f 0x40c39f82150aea) (w 0x6bc09c82ec835f 0xbb611889e0835f 0x22322bac0f713c1 0x8522bac5750916)))) (q (q (q (w 0x8562ba81030e7e 0x40c10a8575035d 0x278210ac1cd035f 0x122c0ac87ff02a2) (w 0x1cfe24581608aeb 0x1db410a81af1479 0x45c12041af8916 0x27840908838822f)) (q (w 0x1e663cc8240842b 0x85409785750425 0x7240d781c50386 0x70c08181448387) (w 0x5160d783ad0432 0x6bc0a281c70e7d 0x11f443141458276 0x14d436d41af81d2))) (q (q (w 0x4bc11489c28387 0x4be29a896102d2 0xcf419f831305fd 0x8560468696838b) (w 0x25b210cc445135d 0x221c0cb43138276 0x8c04341978652 0xeb613c85388047)) (q (w 0x14e60f081230fd5 0x28640008171135d 0x15d61e3853108f2 0x201413884770a61) (w 0x56a39fc70d078e 0x113c000887381f2 0x22244d7809308ae 0xf1c40283290742))))) (q (q (q (q (w 0x277c29784790e1a 0x14341e3873f0aea 0x1f2c387409394ee 0xb7c410827304f2) (w 0x23744ee853f137e 0x65c1518453089e 0xe8c17b83250602 0x1c4438683c7148a)) (q (w 0x8cc29280af08e2 0x2914194852a832f 0x24c1e38197015e 0x23420cbca770a1a) (w 0x24c0cb8271015e 0x143438683c7100a 0x22ec4ff409394ee 0x22ec37341978dce))) (q (q (w 0x1f9c03d81968603 0x9943868005061e 0x21e4180407b84ce 0x3dc0f881cc832f) (w 0x22f2180c8bb0dce 0xc044ff80270bba 0x403d80e5009a 0x2c429588d3097e)) (q (w 0x99c132870d100a 0x14443fb821b0126 0xf1c0578a450466 0x21a03dca770a1a) (w 0x1fc4187804d008e 0x99401385dd03f6 0x14f2013c44504ce 0x18c0ea880d032a)))) (q (q (q (w 0xec29e40478a1a 0x1b9c1a38375061e 0x111401389ff008e 0x1a94381870d11a6) (w 0x2572026c2670a1a 0x230c4ff89f9122a 0x1a9c3f3830e810f 0x2c613382650e1a)) (q (w 0x2014050804d00f5 0x14443fb821b0126 0xf1c0578a450466 0xf1c2988a770a1a) (w 0x24c13384e2809b 0x151c0c781ba80f7 0x2dc45d8567044e 0x1a9a0c7c0630a1a))) (q (q (w 0xe8c184845710e6 0x122c0c78089148a 0x1c0447881650002 0x141c0e881f70242) (w 0x1c2c1e385110142 0x44423887110d4a 0x44628683470dce 0x113c13c83030e1d)) (q (w 0x277400f890108a6 0xb7c4ff84450222 0xbf44d78a55137e 0x149403d83c704ce) (w 0x13423887110126 0x287a088ca770a1a 0x2404229844f04f2 0xdd414989dd003e))))))))) (q (q (q (q (q (q (q (q (w 0x26fc22282df0222 0x99c17e89af14aa 0x11c4388807b078e 0x29dc2868093009a) (w 0xeb44ee411193fe 0xd1c42b870f0dce 0x9c2ee81fb06fe 0x29544df82df0222)) (q (w 0x201403d89af088a 0x24c17e82650e1a 0x1342388711078e 0xb9403dca770a1a) (w 0x9cc210870e8223 0x183448784290856 0xc24058418f85be 0x230c000818f0a7e))) (q (q (w 0x9c1518453089e 0x26fc0578a450746 0x20140888233017a 0x119c049870d078e) (w 0x143402684710e22 0xac41da402794ee 0x27e42348087099e 0x1e8c28687030e16)) (q (w 0x230c0f382410b4e 0x30450c408793fe 0x28446d8087137e 0x11c3734087850e) (w 0x42b1887911ce 0x1a9438182430b46 0x14f40cb40478a1a 0x39401d86a50e06)))) (q (q (q (w 0x11c0b1800110e6 0x7c22b844f1432 0x1fdc119808713ba 0x201428880a10436) (w 0x1340498267078e 0x27fc03d8a770a1a 0x1ec1e3852f004e 0x11e0398076804f)) (q (w 0x22d2026c9370935 0x132c0d940318062 0x12cc25b85fa80ef 0x21e3db80b680f7) (w 0x21f2049c5df01c1 0x2f600080b18916 0x18da070c1c70b01 0x89438f4111890a))) (q (q (w 0x6563778650831f 0x65e0e683c10219 0x71e0f884411321 0x33a112c0ed1415) (w 0x7b4112809507aa 0xc0e3819703e6 0xbca04ac19d01c2 0x9b44e08a5307d6)) (q (w 0x14520cbc53504d2 0x4e44b6819709a2 0x282a04ac0e1012a 0x3840ce81cd03e2) (w 0x21944c488be8273 0x3840ce81390382 0x2742b989c68273 0x25604a81390266))))) (q (q (q (q (w 0x4ce43281f304dd 0x46a09cc12f0001 0x20cc2f581e901c2 0x5208dc139045a) (w 0x4e4000817502de 0x5bc52641978492 0x40ce85351416 0x46c09c81970416)) (q (w 0x70609d8a2a832f 0x6740cb81e91415 0x247a08dc11b0272 0x72441a800101ee) (w 0x240c50141398236 0x1de407588350802 0x4e42038405136a 0x26d450541398236))) (q (q (w 0x101c07684051206 0x65e09c81e90802 0x70c45b82470425 0x1812097c1e9025e) (w 0x65c09789250452 0x247a08dc1390236 0x14d41bd412f9232 0x4bc0e880768273)) (q (w 0x4bc0f5813911e6 0x167c29685310752 0xe2c26140779066 0x65e0b781e2825f) (w 0x8d4293812f12b2 0x1b6c123891e8387 0x70c4d741c78a6a 0x65c11a81c71022)))) (q (q (q (w 0x71a03bc11b00ee 0x70e2028235032e 0x14d436d81750029 0x1dc0e1859f080a) (w 0x291a03bc07708f2 0x17b43ec875913f6 0x19f408d871507c2 0x4e447980770752)) (q (w 0x7ac11a84790a62 0x65c4f841399232 0x70c2cf87748387 0x50a03bc0770272) (w 0x223209cc1690a6a 0x65c4db41c38a6a 0x142c3c041c78272 0x4cc48f41e98e1e))) (q (q (w 0x1b62099c13903da 0x4e408d8077032e 0x65c0994077838e 0x1de00083d900ee) (w 0x202a08dc11d116d 0xcf2099c105091a 0x65e1ad813980ce 0x7320e3c3d51451)) (q (w 0x256441b40e181c2 0x674460814b0236 0x964474411b823a 0x194c0f5c0db01be) (w 0x46c3d641ed8fc6 0x46e0ce81cb039e 0x1c72112c09d01cd 0x8a113c66b0d5e)))))) (q (q (q (q (q (w 0x572011c1f30bba 0xd643da420f841e 0x8d624384a88467 0x12a2123c35907c1) (w 0x3840e4426d82f2 0x8d6220823481c3 0x3f607e81f101c1 0x118a0f6ca6703d9)) (q (w 0xc1c03e4287880a 0x1c0c29e42e5861a 0x20c10280a30d4a 0x1f642ab8241007a) (w 0x237c19d85db0b5a 0xe0c1f740a380ca 0x260c000429b8536 0xc062438a4885e7))) (q (q (w 0x130a184c3d90f99 0x12243f0430f89b2 0x1e60028078864b 0x2742194c48d1115) (w 0x123429043838906 0xed607584ec875b 0x24a1e0ca850381 0x29444a94093924e)) (q (w 0x10864eb85ba87d7 0x152227ca511215 0x14e44ed405583ee 0x12de2458a4288c7) (w 0x188a00ec9d70039 0x96408944bf81de 0x96624284a08227 0x2982250c4831099)))) (q (q (q (w 0x98401144cf82e6 0xf5e1eb8a308047 0x734211801b068d 0x6e21e80ff03e2) (w 0x8a13dc3d904f5 0xde44b4402380e6 0x108e1fc84c680e7 0x6ac191803f0331)) (q (w 0x76c2ce80830376 0x165c2ab835f00ce 0x66640c86210bb6 0xfe01f858d0aed) (w 0x28a191c3590365 0x8c44ac40a386be 0x2b6056805a89a3 0x28a2271c16302bd))) (q (q (w 0x203bc1c700ee 0x8b44d944ed8286 0x1e541f3840c8a43 0x14ae1ad890e8a4f) (w 0x15b2297c97d02b9 0x1e121d6c3ad0246 0x15b637c872703ae 0x556040815505b9)) (q (w 0x14d4276816b0c8d 0x5c429a88908ae7 0x20e409083b68aeb 0x76c0c943b781ee) (w 0x16ee0b986128b3f 0xa1e22e828708c9 0x17ee0df880f067d 0x181607580ed135d))))) (q (q (q (q (w 0x26fc4ff82df120d 0x2972309c8b10bba 0x181430946239032 0x23e2309c743069e) (w 0x3444df82df00da 0x34619a834f0c26 0x42ad874f135d 0x12244b282a70786)) (q (w 0xfcc0ec80248c27 0x23c2cb889b037e 0x26743df85ed040e 0xb7c30985dd13fe) (w 0x224c1ea89bf00da 0x34413982790efa 0x1d043a1834f0c0a 0x10ca012c7130d7e))) (q (q (w 0xdb41ba83f7054e 0x3463a183d91126 0x409884e5135d 0x25d41a984710706) (w 0x7664b286050e86 0x7c219c1290001 0x7e13582a70786 0x10cc44982fb0c61)) (q (w 0x7c45889bf05be 0x27743c180250df6 0x1d0435f80d103b2 0xd3c30289650e86) (w 0xf1c04b8026803f 0x269411e402592ca 0x9e15384770a62 0x43a78573097d)))) (q (q (q (w 0x240413982790e1e 0x177438889ff05be 0x1c14302896506a6 0x277400f850d0a6a) (w 0x28a41ea89bf07b2 0xa0c2ba8a18803f 0x156c1fb89af0c26 0xa9c1e182f90002)) (q (w 0x14d41ec801f04ca 0x9a00fc9651452 0xf0c468802b108e 0xa9c4b28477047a) (w 0xc0af8140804f 0x474090885d0506 0xbe41fb843d0a0e 0x26bc013853507b2))) (q (q (w 0xf0c298823d0296 0x259413282a708ee 0x4840af4027803e 0x9c42228507023a) (w 0x4c44d788dd09be 0x9c00f860512ca 0x9c2068c5351276 0x29c26f84790432)) (q (w 0x18144b285070a06 0x7e49d8027003e 0x1ffc4d783b109d9 0x25940008535003e) (w 0x200fc00101a2 0x290438040278262 0x7e00f8a28814f 0x98400f83531095))))))) (q (q (q (q (q (q (w 0x34621f826904ca 0x1b620ecc44d0dfd 0x9840bf82ef0f62 0x5fe241843f04ce) (w 0x1b6407682b50829 0x287428080930242 0xe9a049c01f0906 0x24c203832b0bbe)) (q (w 0xb1c52c40938906 0x22cc08a84db07a6 0x7c04989c109fe 0x17c436c40938906) (w 0x100c00f84db04e2 0xd2049c0930882 0xa8201bc03700ee 0x8ea10cc8250802))) (q (q (w 0x9bc419862d03f2 0xf1c412821901da 0x136450e84e90776 0x8664ac830e83f3) (w 0x9ae13481fb107d 0x1972137c2df05f5 0x142c385428393fa 0x10340f442ef8eee)) (q (w 0x1c9a187c3f107ea 0xdd41e843a785be 0x9cc3d483e7006e 0xaa44d34433803e) (w 0x90c28d8498889b 0x8ac1f884130afa 0x1e542a487910546 0x17842f385ad108a)))) (q (q (q (w 0x1c0416f89550bda 0x12661d487170e22 0xda26fc2df0725 0x146e13983e707a2) (w 0x7a428d80bf0931 0xe3429a817f0a46 0x99413383d30c8e 0x7c51483d50d3a)) (q (w 0x156e41588d68933 0x239450989b907ce 0xea424c834f070e 0x1a7400f83d9006e) (w 0x76224cca2907aa 0x3c402e806d039a 0xf9c4358413067a 0x260409883f103d2))) (q (q (w 0x20643ca846108ba 0xf8413885e1058e 0xd3c19583890002 0xf6401b85350752) (w 0x1c1424c838d003e 0x28a41ea869d0e1a 0x12f625e8286858f 0x7cc0e589a10a06)) (q (w 0x1b44dc81d90002 0xf6401b853500ba 0x17dc4aa4573803e 0x10a4388822b061e) (w 0x7c28185070126 0x12641c685350752 0x28a41ea869d0e0a 0x10540ae457d858e))))) (q (q (q (q (w 0x17de36c81310be3 0x184e29a800103f6 0xdc5098a110ab5 0xf641d4857d0c26) (w 0xb1c2b983d50d3a 0x8aa163ca29071a 0xf9c31983f5086a 0x14d41c68499058e)) (q (w 0x7c51483d9006e 0x13641fa812e858f 0x126600f8a29058e 0x156e23c886d10f5) (w 0xf6401b84991429 0x156c13544999452 0xb7c48086690af2 0x7e438480d10e22))) (q (q (w 0x14d424c83bb0786 0x1c1451483d9006e 0xe3400f82c70e1a 0x237410c40d19452) (w 0x7dc06741f989b2 0x7e42ee87a50432 0x28741ec85350ab6 0xeec26c812f0802)) (q (w 0xe2c1c683c3078e 0x1e1a0fcc01f1452 0x240432e82df02fe 0x3442858a130712) (w 0x23ac1f383d50d3a 0x7c1ec80370716 0x8661958a2903f2 0x10a4135c527129d)))) (q (q (q (w 0xd3c10c86130a02 0xe341ec80370752 0x4bc1f883d50d3a 0xe2c00f88eb03d2) (w 0x9aa10cc1f91452 0x13fc30984291402 0xfc40f482190a06 0xdc1d4812f11d6)) (q (w 0x344285801f07b2 0xf5434e838d0716 0x1ea210cc1f91452 0x9cc1f381150876) (w 0x2064175833d0d36 0xf842f685e10fb2 0xea45098a0100ca 0x282400f83d9006e))) (q (q (w 0x1a74068850b0ef2 0x4560fc8a2907aa 0x9ae1fa8303050d 0x7e4504843f0125) (w 0x25342de42c78432 0x17842e5899b07be 0xc3c29385fd055e 0xe4c11582df07e2)) (q (w 0x184c2838429058e 0xea413581e907ce 0xbbc1ec80370a6a 0xe34068850b0e92) (w 0x7e451483d50d3a 0x7a2115c115003e 0x24c319839304de 0x8ac1c3834f09ee)))))) (q (q (q (q (q (w 0xf5434e8219022a 0x7e450487490d8e 0xf6401b80d10a16 0x24e00f84ad1452) (w 0x7640e589a10979 0xdc29a805d00da 0x23e400f800107b2 0x101c27d85dd054e)) (q (w 0x2404509834f1412 0x1a741ec803705be 0x217c2ee40d187aa 0x140430982a7072e) (w 0xb7c4808a1301a2 0xf5401b83e70d3a 0x346504801f07b2 0x45607580ed0db1))) (q (q (w 0x178440c83e70671 0xe0c0ca41f987ca 0xb541668033029a 0xbdc0fc847b054e) (w 0xdc1a78093073e 0x8bc1c2869d06f2 0x28242ee82a7003e 0x4c43134033822a)) (q (w 0xa9c01985350002 0xce08a8a090bba 0x7620a6c5750505 0xe9404487e51246) (w 0xf9c0fd8093061a 0x7e636c801f11de 0xe4c06882df0b0d 0xfc4230838308ce)))) (q (q (q (w 0x7e407289c9027a 0x23bc0f483e7029a 0xd3c00f85350002 0xe1434e8379006e) (w 0x45450485dd054e 0x6b20a6c0330db2 0xbdc0f4869d11ee 0x23bc04982a7073e)) (q (w 0x5cc11a41f9803e 0xb5416f83930433 0x1b6434e803703f2 0x8ae31181ac83f3) (w 0xcc0a681f90001 0x17741c28379069e 0x18d2019c1151412 0x5362148447061e))) (q (q (w 0xb7c1c98a650941 0xe94229890105aa 0xd0434e8a13121a 0xe2425a83e7060a) (w 0x4540198335038e 0x400f80931412 0x239406888468067 0x4019801f053a)) (q (w 0x12a40b686d881a3 0x122c06883930432 0xcc14e82990002 0xdc53a83088067) (w 0x2824049801f0066 0x37c2644033822a 0xd241d085b10092 0xc2418389470552))))) (q (q (q (q (w 0x14ac50940d187b2 0x1a740bf84de838f 0xb4c16a83ef0506 0x7e615180330126) (w 0x71e34e82a3038d 0xe4a011c0ad0045 0x2b616f828302fe 0x34401b869d038e)) (q (w 0x7c0498a090066 0x17343ec88e682ff 0xcc068803703f2 0x22400f80931412) (w 0x10ec21941c79426 0xcc068803707ce 0x8d600f80931412 0x9c406e8023038e))) (q (q (w 0x11641a084c90b7e 0xa9c00f8a09022a 0x8e04983a10552 0xfbc0e3c2e70505) (w 0x45450988ff0d3a 0x22450480d1006e 0x146c02784c709b6 0xe84011805107ea)) (q (w 0x9be00f80330126 0x8c13781f30fa5 0x143c0fc426f803e 0x1441fa851b0112) (w 0x13c26384db04e2 0x9bc0ec8115054e 0x34401b83a10046 0x7c0498a090066)))) (q (q (q (w 0x204c032833e8047 0x34401b81f90b8e 0x8d417b80930066 0x7c011830504e2) (w 0x284c08a82a71412 0x3ce21480f284df 0xf3c28381cd03d2 0x76214cc03303e6)) (q (w 0xcfc02e829900da 0x7e42e388131142 0xc14138823504de 0xdc08a802305ee) (w 0x24c504803301a2 0x5fa011c2a7003e 0x5fe011823507aa 0x1b64276816b0505))) (q (q (w 0x14d4000817f03f6 0x5fe01180330a0e 0x451581310db1 0x171c23388a1061e) (w 0x11141c987910fa2 0x8d40bf8429087e 0xf5434e82a3003e 0xd6c19e417f8046)) (q (w 0x17f4509893900ca 0x10a40d1840d03e6 0x13fc02281e90a36 0xfc41fa84c70a06) (w 0x9c41a084db0666 0xf541cb869d02fe 0xdc08a82a70046 0x24c504803301a2)))))))) (q (q (q (q (q (q (q (w 0x5341384023803e 0x1f0c2208435060a 0x2242eb8393074a 0x240447f833d05be) (w 0xd6c011811500ca 0x282401980d1006e 0x284c34e801f0126 0xe4c16f8900808b)) (q (w 0xdc34e8045087e 0x24c504803301a2 0x2402022ca13003e 0xcc0688037015a) (w 0x2b600f80931412 0x13fc23984db04e1 0xb7c1c984830946 0x454504801f05aa))) (q (q (w 0x11405689010066 0xcc06880370d3a 0x284c00f80931412 0xe7c18281c6808b) (w 0x45402283d507de 0x7c0498a090066 0x41c06d40458046 0x148c43f854f084e)) (q (w 0xfd43d484350862 0xe8c28c851b0912 0xcc02282730046 0x2b600f80931412) (w 0x2b429a826b07cd 0xcc0688037008a 0x8c00f80931412 0x18430486d8808b)))) (q (q (q (w 0x12241fa822f10fe 0x24c01183a3003e 0x21ac0898480815b 0x22541414113829e) (w 0xb1416586d90042 0x1174030814f0226 0x11401981150cca 0x860498023073e)) (q (w 0xe7c25d80330a05 0x18600f80930046 0x84030802710d5 0x17c2010c045022a) (w 0x8c36c80010916 0xcc00f84bb11ba 0x9e0498023073e 0x9c089c97b0001))) (q (q (w 0x1b62010c0230042 0x282401080e501ce 0x8604980230a32 0xe8c010802b0225) (w 0x56a013c0230126 0x43c000848b082a 0x34013806103e6 0xc0568045022a)) (q (w 0x24c1d180210056 0x72403f400d8046 0x1304282811f024e 0x16c08981fb0976) (w 0xc04b802b001a 0xe7c28c83050042 0x282401980d10746 0x114011801f0126))))) (q (q (q (q (w 0x7ec48e8506801b 0x429a80330043 0x42fb800d008a 0x36011800d0a6a) (w 0x281c011c4550c35 0x14d427e8123023e 0x11dc45885dd07b2 0x55441f88dd05ba)) (q (w 0x136450e80931022 0xe42013c01f001a 0x48408e81f10046 0x14d416e80271362) (w 0x24c4088155107e 0x89a011c01f001a 0x22417b833b0b16 0x114c1d1839f135a))) (q (q (w 0x7440fb81f10722 0xd3c01180810436 0x23741b680370bba 0x136450e82dd08ee) (w 0x340498811003e 0x114c4628270804f 0x9c4d88a07053a 0x23742ee836d1162)) (q (w 0x8c26c8a1d1022 0x7c00682dd08ee 0x554408883f0126 0x3600f8093001a) (w 0x29aa00fc4d911b9 0xd7c44040238a6a 0xae07d841c804f 0x2019c18314f9)))) (q (q (q (w 0x116374864910f2 0x1dd202dc0ff01c1 0x1741b0865b0f7a 0x1a6438a808d016e) (w 0xf6401b40618a6a 0x23403086fd12b6 0x18600086990e2a 0x1fe00283d90615)) (q (w 0xcea040c9a103dd 0x24e40c8807052e 0x7e00f89c1107d 0x24c204bc3f500a1) (w 0x1e9c34b40ad8196 0x39e2a087008197 0x2dc01e89930a79 0x18ac3ec85570b2e))) (q (q (w 0x1cb426685c509e6 0x1c641f282d50fd6 0x43e03183690d52 0x165c0de899301cd) (w 0x43c1d340e780c6 0x18ac1f284f50852 0x1cac1b480e70bda 0x39e33587ed0dd2)) (q (w 0x2087c28d0641 0x12243ea40e781ce 0x4863f4842e8227 0x9c200fc155003d) (w 0xce2093c4b511ca 0x14cc307414d86b2 0x56e40c8338829f 0x107a0bfc273032d)))))) (q (q (q (q (q (w 0x2b40e641c7820e 0x68c21140ad8212 0x257c4ac81108393 0x7de1a283ea83df) (w 0x258a0fcc48d08d9 0x9220fdc48b0dae 0x25f44b1405f80be 0x1712113c13b0916)) (q (w 0x76c40f423586b2 0x1d5a124c0630e6e 0xb8401f426b80da 0xf94041831f05c6) (w 0x76c1b4887707c2 0x11c42e78886807f 0x9be1d484f90f16 0xa3613c83590679))) (q (q (w 0x14da14bc49d0e25 0x8fe3b786bf047e 0x126c0f282b30fb5 0x87411f8245092e) (w 0x7963b786bf043e 0x180a10ec48714b5 0x76c0de40198032 0x4e61af8138847f)) (q (w 0x16ca14cc529110d 0x1bec06a81030076 0x1534120820903ae 0x35c20785ff0b5a) (w 0x8440b281670bea 0x3c4370876f0d7e 0x596464889681ab 0x59e37084871239)))) (q (q (q (w 0x1b4c418814b04b1 0x7840b2816710c6 0x1b842438771107a 0x1b4a0b3c00d08e2) (w 0x1b840b3816d02e6 0x59e285878b0402 0xf1c3b181810d2d 0x142c3c583a90776)) (q (w 0x60639481670f06 0x1b4c0a881530a62 0x9660b1850b0f16 0xa7637d812914ed) (w 0x96437081710cb1 0x5bc0b486d284b3 0x1e2212cc6e104b2 0xf5442342b3801a))) (q (q (w 0xb1e0f981ca858b 0x30c06480cb0cf5 0x326100800c8187 0x122c2cf85c30ec5) (w 0x1e0c3be80c90f12 0x1962065c6e102ce 0xdec3ab42cb818e 0xb36370848b12b6)) (q (w 0x79410d805f0e51 0x1e8c2a485a30412 0x159c2b485630b36 0x32c33d82cd0aca) (w 0x1e24418893704b2 0x1b840b387830192 0xa741fb850b0f16 0x3540af405f8dc2))))) (q (q (q (q (w 0x9642f7824303be 0x3243c489370efa 0x17c10181670f06 0x1ca41fb89c90916) (w 0x4a4012869700ee 0x32e10086e10df6 0x1d8c06ac53f1339 0x79c33d82cb1286)) (q (w 0x1dc394878903a2 0x60453c804c83bf 0x6ac096861d0422 0x13d4278834f0636) (w 0x1e8c2a487fd03be 0x32c2d385a90b56 0x1bec03b81290e52 0x24dc100876f0d7e))) (q (q (w 0x59c3c180c90f12 0x1b84285805f0312 0xb64144825e8197 0x84406b804d11f6) (w 0x185c30c861d0ae2 0x13d427881250636 0x16a43ca87a30a92 0x75c12085a30b4e)) (q (w 0x1df43b787410d7e 0x103a026c789126e 0x185c2b880d71236 0x122c3d188a1024a) (w 0xadc055412d8dc2 0x9424a846f0d2e 0x1d5c2c683d905b2 0x1dbc3a0827904ee)))) (q (q (q (w 0x266a055c5610c16 0x23ec157825f0516 0x15fc2b880d70156 0xc6c2bb86170c32) (w 0x1dbc3a084f1024a 0x6dc05b41258b8e 0x6dc17541818822 0x2ac2f980d7081e)) (q (w 0x1a5c28582030f12 0x9e43ab83d9004a 0x24dc02f85670302 0x1df40b387830192) (w 0xc7405440ab8402 0x9434b80ab0632 0x60413c875707b2 0x158409286210f2a))) (q (q (w 0x142c100812d0ace 0x24dc3c4877d04b2 0x80c0b387830192 0x9602f81910316) (w 0x1ff44ce80c30ec5 0x13d431586290fb2 0x1ca43c48937004a 0x17c101818b009a)) (q (w 0x142c0b387830192 0x19ec0628658804b 0x134394802503b6 0x59c3c1850b0316) (w 0x17c10180c90f12 0x9ac37d40258196 0x136370812907b2 0x1bec0af81050049))))))) (q (q (q (q (q (w 0x9612c86e112b6 0x158c2f0800d01a9 0x1d8c29a8335004a 0x1c4c0b3878307aa) (w 0x1b84095813b14f6 0x1b8444681a6804b 0x2a0c369405f8a6a 0x1ffc36940a98dc2)) (q (w 0x1e0a055c5350dc2 0x144c2838023093e 0x1e2449182a3069e 0xa3413c84650382) (w 0x2ac054877d07ee 0x15a440985c900be 0x13437d80b70ace 0x1d8c29a86e10252))) (q (q (w 0x17e53d802507aa 0x2a64ce83590565 0x2da055ca4b0dc1 0x30e2f687d9009a) (w 0x30c05580a90f05 0x9402f83d90eae 0x1b82012c3d50ec6 0x94046871312c6)) (q (w 0x1b4a02fca6d0d2e 0x2a6370865902e2 0x81414b405f80be 0x2ae10d80890dc2) (w 0x1962061c2150e25 0x81c34b87510f3a 0x1d5c24e8713011a 0x1b8409483d90df6)))) (q (q (q (w 0x17c33d80250112 0x10ba055c0250156 0x754406800d0312 0x1b840f186fb00c6) (w 0x17c33d80250112 0x6ea054c6d30152 0x1ff43c186fb007e 0x13440387a30aa6)) (q (w 0x169c2d5826f0252 0x11a40f383690b46 0x1d04054878912ba 0xf543b186e10ede) (w 0x2ac10d805f0cf6 0x8b411b80c2807f 0x94055803f0e52 0xfe369888f12ca))) (q (q (w 0xfa026c49d12c9 0x13202fc6e10386 0x1c4c04686970c72 0x22429a86e110de) (w 0x13602f803f004a 0x1c4c28583b10f15 0x17c0268149042e 0x960128089007e)) (q (w 0xfe2c984350039 0x55a012c02514ed 0x17440e2404d8662 0x2a6082860280bf) (w 0x48c4f68a810dc9 0x1dc391832508fe 0x1b3c05480a7020a 0x16ec23f40a780ee))))) (q (q (q (q (w 0x12241e240ab9306 0x32e29e80b68187 0x150a06ac20d0a61 0x9206bc3f50c6a) (w 0xe4401241138226 0x4962ec80248247 0x258c0b781690a41 0x96c12b80b08253)) (q (w 0x4b609480008257 0x15a0a4c4070bd5 0x132401240578776 0x59e25686de82af) (w 0x920b4c9d70e75 0x7d42a8416f8fe6 0x1fc01241818916 0x22c13a89d480ff))) (q (q (w 0xe9c17d408b816a 0x12b402e83610942 0x1c8c38d87190d52 0x1c0205ac3d90e3a) (w 0x23432483a70626 0x1f7c05a892111f2 0xf6438f871d0d12 0x2d605387250002)) (q (w 0x19243de80210dc9 0x1cac33580010a6a 0x861a7835906b6 0x248413987a90fbd) (w 0x24740fa8701011a 0x62e1ec871d0a6a 0x14d437287bd0c91 0x1ba403680010316)))) (q (q (q (w 0xf6438e8689016a 0xf6438e871f0042 0x21bc000402187aa 0x2564268852d02a6) (w 0x14d42ae40b58a6a 0x5c40b584be82a7 0x5b44a0416b8a6a 0x64642180248317)) (q (w 0x920d5c3070049 0x130c01241b7898a 0x71626380248387 0x920efc3f50049) (w 0x136401241e58fd2 0x82626e80248407 0x9210ac3050049 0x6740124217861a))) (q (q (w 0x69625681a4833b 0x9211bc4db0049 0x67c01241a18342 0x9662ea8024833f) (w 0x9212fc4ad07ed 0x2334012426b91d2 0x9d63d4802484df 0x9213bc3270049)) (q (w 0x200c01242898c3e 0xa5e1e880248517 0x9214ec4430049 0xf7401242b386a2) (w 0xb2e2488024856f 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(3,125355869667463),(6,2039994),(8,125355869667475),(10,11544101008),(12,102816082485383),(13,1121523315976364201),(14,8781695141208057888977),(15,1139547611231650008),(16,1094497317883707456),(17,14966718634),(18,1982578),(19,1020135438933372122259186524185),(20,111611974123661),(21,74962256293718163119792297),(23,133605092581515),(24,7627032798534148470356282938957846),(25,1085494517749522601),(26,14362787926),(27,14362820694),(30,10552798666439797186579),(31,75264524673637914204881069),(32,1022572930636008767783925465122),(33,4206235996808101986331),(34,1071962275772366902),(35,824242854582894678),(38,606662256222175263997708968090),(40,133605830647955),(42,9187564047072457400489),(43,139103322128538),(45,1040434330609311913),(47,123323051687096784127180818),(48,10552654625477481431160),(52,16175055023),(57,1121529912307687559),(58,9335137990867450216649),(59,1581239),(60,126458267099283),(61,4464630027627306311705),(63,1035946121862733938),(64,8412539552562175746198),(67,23689642006),(69,247617327739687956901034958875),(72,188022327369750),(73,1022573837773095336522956595222),(74,76171514118675878886400139),(75,133606166192275),(79,8191345276106266869906),(81,56219515116004346255835161),(83,15503646784),(84,127006143865007),(85,8892371100398601560239),(86,614090803816416128957213229191),(88,124258371461295),(90,9335151504415648080040),(94,15168258235),(97,1094501717406695558),(100,2039867),(101,86440631333891187616694290),(104,1094495670227361986),(105,76473708765689471380701358),(106,9335115471767922434203),(107,73451135912689123179806914),(108,873790146729820294),(109,873792345753075846),(110,873796743799586950),(111,124804368777350),(112,102816686727334),(113,1000285777286411091199117246489),(114,873791246241448070),(115,74960485185570016083058752),(119,13087637672),(121,1612416770911297606),(122,100616656593031),(126,1121499123834757255),(128,1139534415682797776),(133,71939609680754869359984774),(134,1035923583082487942),(135,2028471241696026172677569921589257),(136,1121528813870399654),(137,127006881923186),(138,16913309882),(139,435608955238972847604703897879614408826902),(140,76170554820422352447176816),(141,1094477526070411414),(144,73449401720558669591036038),(145,1139547610090487922),(146,124259243802738),(147,8966158076695654531266),(148,139101174456495),(149,13087760559),(150,16980123835),(151,1099011914909606109),(153,127005875364013),(156,12618117929805699014681),(160,837765199746654346),(161,130853696299181),(162,1080966727188471920),(163,9335169527061702738093),(164,134702188298408),(166,12618117935304398225478),(167,554661820739554943554306932761),(169,14966718630),(170,1139547611231649965),(171,124258908258418),(173,1860035030454779974),(178,9335137999664415473840),(179,1139547061005811827),(180,130857454559334),(181,1026943322466672785),(183,1139547609016713330),(189,869294795520090166),(190,1139547611231740086),(191,12618469216075332902937),(192,1116995523670392952),(194,1085492866535792785),(195,1139543210836107409),(197,132502896615590),(198,76473745632148872733720770),(199,8265006121920630620221),(200,129757875617906),(201,4464621029226963206169),(202,131956428898385),(203,12618009843414642122777),(204,849264348114804446113095409689),(206,102816619585650),(207,100617327632498),(208,102816350888050),(209,102266796662930),(210,102266796662899),(211,1089974476467519658),(212,9335174024610325127337),(213,14430134386),(214,1540287703315832914),(215,76473708761184222754242733),(217,4464634536726975152184),(219,134155586650226),(220,1099011914909302966),(224,129757540212911),(225,134155586912370),(226,134154512908402),(227,74962256325246109491781767),(228,614091709883496945490031198354),(233,869297544769175725),(236,138550948839478),(238,1441187618846318617),(239,15504007282),(240,139104395854000),(241,1004403334030155945),(242,7158178972145177116786),(244,138553901662310),(245,73449143448125039587704966),(246,8965964399369407094918),(247,9187564043226448232616),(250,12550791337),(251,8486502191785355919569),(252,1040455772025577647),(253,125357279109295),(257,139104933027954),(260,139104664330354),(263,8781501462231469383835),(264,123616834470152191827386402),(266,14295916658),(267,14161174642),(268,1121528812326477993),(270,132502896558225),(272,292766415130435606),(274,7158178968847783182470),(275,1135039062660833455),(277,4169428084752198066258),(279,133606166577325),(281,113643491678320666228826199),(282,12987070844371909402653),(283,136905641074802),(284,1085494517279613073),(286,133056746307754),(287,11437526291493953937430),(291,1585333595798208599),(292,544965794837250073),(300,118211057238130),(303,15436898419),(309,1017928977057505394),(310,8892402627796626956433),(311,9298276030116244635762),(314,127558852591730),(315,124259646742642),(317,73450766964290252902662348),(319,29059375130),(321,16912957584),(322,8486502191235264069766),(323,130857051963560),(324,124259109585010),(325,139104060350578),(326,12618117938603604238358),(327,6937411063155531654070518642393122),(328,1540297598853333017),(330,133606300901530),(331,118761685827698),(332,626471413245801537075278225584),(333,8597196170325365694617),(334,9335137989767670087794),(335,139103389196475),(336,134156727894231),(338,22146547787),(343,1616854395612930118),(345,999910180501217394),(346,1026942225639629000),(347,74962256293719261088104562),(348,8781690634857973473415),(349,1008921229120831632),(351,76171182144840392332361862),(354,1843375),(355,1121496924475826326),(357,124259378307186),(360,76473450425678205386334362),(370,1094490718129545350),(372,8892357580805304238225),(373,157234122432534),(374,9335133469124001595504),(375,16912957541),(376,1071983718196101225),(377,127005942538418),(378,133603213631627),(380,139104194674893),(381,282281462375986494279235682338),(382,139102986281117),(383,1522279351851835410),(384,132503433502889),(385,9187550532427432263849),(388,133605428486346),(401,4464634536726975143992),(402,133606233923750),(404,127005405601927),(407,1139533316103823533),(417,106113072857112),(419,1121523865061089449),(421,139104395927753),(425,9335137994166119268546),(426,1585333595798167632),(427,1116971878935371863),(430,3579064714901121007638),(433,123314123386405014953541657),(434,193522167455817),(435,1441278886633021500),(437,4464634540575601393744),(438,9187505488733838868674),(439,8412692696941886718105),(440,8412728729038313152706),(443,139100771688602),(446,1139547611097399465),(447,1121523315305160857),(448,626472924513747514806054297794),(449,16174915754),(457,138554572750960),(462,1974487),(467,1080969470195408960),(470,1040455770481967273),(471,1121528812863496361),(472,139103187640493),(473,9298275991627162722397),(474,9187564028380759531673),(475,1094477526070583465),(480,124257364730029),(484,7158165463548002771082),(485,75264192524140601371189414),(486,9187442420744721891414),(491,73450730070807053285785794),(497,1441218405574606903),(499,1135033562417520711),(500,1071986467243679917),(502,1139543212379734217),(505,222655534088210),(508,136355885326525),(509,206716307021912),(510,4612122915974116999197),(511,1121528813870317752),(522,130855441146029),(524,139102986395821),(526,74962256293718163119792294),(528,8781695141208057913558),(534,1116992773347090489),(535,102816284008602),(536,133606166577322),(548,86749762600709384632279065),(549,1117024664621220008),(550,133605092466827),(551,8597218688323234226386),(552,1532075),(561,9335137994166521954449),(564,4464548965583463874585),(565,100067102228534),(585,86744892178375571109584952),(590,103366643802266),(599,133605830877331),(603,68311208714765065155330182),(604,106115422855322),(607,1071982067385204904),(615,132506654728361),(617,134706416558269),(618,309521583996816496009782427728),(619,224854557343762),(624,9335056907380580565160),(625,130853629116465),(626,1121528814205919401),(627,138555110105300),(636,4612231005115496538168),(650,68916999790145688038621334),(654,1017936123883004058),(655,1099011913835569335),(657,9298253519815964197066),(663,9298240007917234675882),(668,139104395853993),(669,4464580488031405129753),(670,2435231445201625243666),(671,9150675054829426393177),(674,73450582312183234219262006),(675,3449143),(676,3481969),(677,3514655),(682,3514649),(683,3547417),(684,102816284008587),(687,9335137991415326679195),(689,3383583),(693,1121515066820493479),(694,9150666030035837517881),(695,138549002444924),(698,1004398935513636999),(701,4827785482278861670450123736801302),(704,1532070),(705,931005871429744064899861381174),(706,12550815898),(708,1117025214175502509),(711,1589801458478759958),(712,102815948316826),(715,3547447),(716,12617998490),(718,13872496542762075086873),(720,80273610948675),(722,12550619197),(726,3547457),(727,1035908187906162790),(728,873796744135131270),(730,1080944184179867760),(731,1116972981198831736),(732,15052993570294320398402),(733,1085492866535792815),(735,8966135548799832473746),(738,1585335794821431325),(740,3481935),(741,3514703),(745,1026940026280878283),(750,9187505488733100589209),(751,1026942225639678146),(753,8966135551548611543186),(756,1026937276897755330),(757,125356339462312),(764,1040432681274695830),(765,26297162157928486757777430),(768,8781523973630522900614),(769,12550791334),(770,16242221242),(771,15976740386917927280662),(774,508966138500882520),(776,1135039063399309484),(778,1094478076094898349),(786,16175128798),(791,596759038729620380977033912376),(793,1094502268303753416),(794,16175087821),(800,1017936124017238189),(801,1540279456911474743),(817,684627416971264024),(818,239),(826,94569275523096),(833,1080966175620202523),(841,1035930179346415643),(846,138553499009120),(847,133603750527158),(849,819735405792378934),(851,837749804301860922),(853,58034047809302028981575737),(854,1441220604597854264),(856,9335079425928473149594),(857,117659288272982),(858,1008886590141939808),(860,8523395679382683443335),(862,1892567),(864,132506319282349),(866,1589803107813351446),(868,138550009200764),(870,1071952929924194439),(874,1441254696840339512),(876,138550948757672),(877,8781677096569555746984),(878,1139547061408456877),(881,9335151509913206218925),(899,8265105217604838694970),(949,126455381295206),(967,139101979762863),(968,1504264404458881094),(969,130307027779789),(970,3383655),(971,2629919),(972,292766964886224918),(973,9150621011627119288416),(975,1022418831984132266),(976,130873119857255742324539417),(977,3449209),(981,107214867234971),(983,824256600088977543),(985,4464634536726706651192),(986,13872496542763753201752),(988,941305654340567110),(989,1135043461848514738),(990,130853629173905),(991,436897547735482390),(992,102816283992218),(993,3481959),(994,100617260703894),(995,3088695),(996,15973843139),(999,8781690634858845749382),(1003,1085490119501545617),(1004,3547423),(1006,828762948495417479),(1007,1035945574924869696),(1009,1094478076094898346),(1013,139104396050640),(1014,1116998272919207993),(1015,9187564043226314105007),(1018,1139543212849643722),(1020,1121530463808848073),(1021,963850593868234838),(1022,3514721),(1024,74962293218733703799611560),(1026,14899970243),(1027,3383607),(1028,4464634531777360658488),(1033,3449175),(1034,2810143),(1035,1292581477405999126),(1036,3383639),(1037,9335169526511208620205),(1038,103674724075314193145274424),(1040,3247018815225808371782),(1041,138548666589208),(1042,1139536064882999490),(1043,9150593984536427307062),(1044,2892119),(1046,1139541562776576173),(1047,9150593972441799458873),(1048,139103388950701),(1053,68916963067816319242567830),(1054,139104396050608),(1056,1071959527396843674),(1058,3383631),(1059,1818799),(1060,9298280537558256320614),(1063,2941271),(1064,11812593803),(1065,1044962119425318983),(1066,127005875364010),(1068,130857387450534),(1069,1004405532986228875),(1072,1071959527463968907),(1073,74962293218737005958398120),(1075,842274297670213779),(1076,1085498366644265136),(1078,130855441244333),(1080,30226244885683271100547090),(1082,1693488165703065656),(1084,1071957328373555345),(1085,1139547611231781052),(1089,139104396001450),(1090,1071959528067948713),(1091,139104597450972),(1095,1532073),(1097,1892574),(1100,14899765402),(1101,1396163716999209010),(1102,68915745411550324989280394),(1103,7626953570371634206016490371997718),(1104,3449191),(1105,132506319184045),(1106,15101214925),(1107,999917328870465671),(1108,136903225057464),(1109,122059885224090),(1110,8412728726839155589314),(1111,138550009200755),(1114,13872496542762007986201),(1115,125355869692072),(1116,122059885076619),(1120,1094477526070542490),(1123,1121528814205984944),(1124,139104395796656),(1125,508966138500882524),(1127,1094496769738989718),(1130,139104597450940),(1132,9335061411529963667552),(1136,999920077649698973),(1137,157786428899416),(1139,157236001456153),(1141,134156727935186),(1142,1441220604597829661),(1145,1117015867252736089),(1146,1121528813870252208),(1148,3579064714900986707990),(1149,13208413754460270772294),(1150,15054083459546891345990),(1151,436896997308579865),(1152,436896997980028953),(1154,15369650290),(1156,16175169731),(1159,436897547735875654),(1160,1544765462205054998),(1161,252231819058167830),(1163,8781695141208057888968),(1166,130857521504425),(1167,1026921882392559784),(1168,396364600662245398),(1169,396364600662482970),(1172,1040432681274515591),(1173,8892402627248079315142),(1174,1135033558256771143),(1175,614091105974070521880817033383),(1176,74962256325246109491724454),(1177,9298276032309361516649),(1178,9335137993064527020204),(1180,3514711),(1181,16241942714),(1182,1085498367919333575),(1183,1085498367919333552),(1186,508960090112999494),(1188,9298276039463032807607),(1189,15906619595),(1192,1116992772810219577),(1194,193521630584924),(1195,8892402627796627103889),(1196,15235121320),(1197,157236001693722),(1199,125355869667495),(1201,12550799535),(1202,16913416378),(1203,76473745663678469782438082),(1204,133605160050823),(1205,9335174031210750664882),(1207,132503701938349),(1208,842274297670353043),(1209,1094477526137757831),(1210,1974494),(1211,999914579554689163),(1212,8412544060559849742471),(1215,1062974871351689384),(1217,1040432681274720431),(1218,183624683593798),(1220,8523422683936205406358),(1221,1585320400987488281),(1222,73450766941771153106346118),(1223,1022438075786420378),(1226,1067477921022230682),(1227,995407130697097386),(1228,1121521114201645228),(1230,193521630584920),(1231,122608969900166),(1232,824254950418882710),(1233,130857722790027),(1236,846844682865367743344960528406),(1237,123157785501792),(1238,117659959230487),(1242,1139544861982597307),(1243,123156846411872),(1245,1094500068206264470),(1246,1441187618913443865),(1250,138555110088899),(1252,15168037003),(1253,7158165463545855164550),(1254,1139543212044017839),(1255,113643491624268673533354039),(1257,1396207697397170198),(1260,227053110976534),(1264,131952939434096),(1265,120959836307539),(1266,71939683490265104851001514),(1267,1004414329884655786),(1268,105565599457344),(1269,105565599539264),(1271,9335137993614752719025),(1273,111611772813446),(1274,626472924513693461712236642456),(1275,1080990361923018823),(1280,9298122867041077305433),(1282,136351925117048),(1284,16913031354),(1286,138552827338838),(1287,1071980969685639307),(1289,138550948593688),(1291,12483428467),(1293,102264782872600),(1294,16376553667),(1296,188030850195478),(1297,71939609689777463924981928),(1298,16980418785),(1299,7158178974346951868550),(1300,222),(1302,9298167937122211668057),(1303,138554572169328),(1305,9150593984535756865625),(1306,126456320385126),(1307,131953878524016),(1308,9150666047630171045977),(1309,136351925076083),(1311,9335079424827686338699),(1319,1085468127255675049),(1323,4827785482278861670450123669446678),(1325,1085498363825406097),(1326,226506979418200),(1327,8781699614017601216678),(1329,12987588814959610134582),(1332,1072128011564532461971419095062),(1335,1040427732801208465),(1336,117657945956491),(1337,1121528813869990061),(1342,1085494517749383337),(1343,1071962826737049773),(1345,127005338452137),(1347,122608097296559),(1348,102266796138550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2106619 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92166c5e30049 0x151401242d98a46 0xb8625684d285bb 0x92171c4ad0db9) (w 0x252401242e78f76 0xc1e3198024860b 0x92185c9690049 0x12b40a342a18542)) (q (w 0xc364b98024828f 0x92187c7e30049 0x2714012431390f6 0xc6e28f80248633) (w 0x9218ec5bf0049 0x259c012402f805e 0xc8630a8024863f 0x9214ac2950049))) (q (q (w 0x12b411e43279376 0x5f60be8024847b 0x92198c4310049 0x12b40d3433392d6) (w 0x6e60dc8024834f 0x9219ac98d0049 0x23ac012422f845e 0xd062568964867f)) (q (w 0x921a2c3d70049 0x12b40694349895e 0xd46256853e81a7 0x92028c0510049) (w 0x9ec01243098612 0xd7e34f802484f7 0x921b0c8c10049 0xc940124379943a)))) (q (q (q (w 0x4be0978024864b 0x920f5c1eb0049 0x7b4012411b8236 0x1ce039802483db) (w 0x92172c2e50049 0x344012415582aa 0xdee226802481a3 0x24ea1c2c4ad0c09)) (q (w 0xedc0124387895a 0x25e04b80248717 0x92093c1270049 0x7c01241c98392) (w 0x4860908024803f 0x9217ac2f50049 0x30c0124391919e 0x35e06b80248187))) (q (q (w 0x1922010c0210049 0x120c0b2402592a2 0x1ba43f6811682cb 0x1ba43f686ac873f) (w 0x30606086448747 0x21dbc1df044d 0x120c49f83c582da 0x2424076882508fa)) (q (w 0x120c0d743cf88fa 0x11f41e7853102a2 0xf3c298814b0322 0xe0425541af88fa) (w 0xde40a8818d087e 0x55410183130786 0x55623e80ed035e 0x55412f86c10019))))) (q (q (q (q (w 0x6bc1e288c6835f 0x2244f141af88fa 0x97c40d80d28627 0x5540d781470462) (w 0x52c4f2845e81a7 0x34c242847d094a 0x5540d7814702a2 0x24f449540d38002)) (q (w 0x23544f78934828f 0x132c150414b907a 0x1bdc47d87b507e2 0x1bd414b827b04e6) (w 0x14b402581c882ab 0x132c23381c5136a 0x1fb421587b50c1a 0x49c1b786f70b06))) (q (q (w 0x20ec03a86f902aa 0x20941df83c30356 0x17843ca86ed0dea 0xea41f085e50f46) (w 0xc5c0d640758dfa 0xc9a020c8190082 0xb3409280510096 0x19140c280388097)) (q (w 0x55637a82df0df2 0xee43c980d51155 0xf641b988ad04de 0x35616581250356) (w 0x834184894b0a61 0x1bd402583a1024a 0x17120c2c1ab07b2 0x2240c286ff010e)))) (q (q (q (w 0x17447083a10d0a 0xd3c0d583d9069a 0x12c14b80d50de2 0x1a8a043c6ed0dea) (w 0x22ac1b6830b1172 0x6840d583d90dda 0x61637a804b024a 0x191401c817b019d)) (q (w 0x2dc02e834d002e 0xd3c1f085e10ac6 0xb0c164830b00e6 0x26404e83d305ba) (w 0xf6413781850112 0xf6c37a804b0356 0x20ea01cc2770752 0xf841e185ed04fe))) (q (q (w 0xd3c06a86f10072 0x1bb404e82dd0616 0x1bd402581ab07b2 0xd3c03a40398752) (w 0xeec37883d90616 0x6ac13b818504de 0x1a8c017899680e7 0x9640c283f900e6)) (q (w 0x12c09281a10542 0x22401c40738dea 0x554487403980e6 0x174c13886f10582) (w 0x5c1a782cb01aa 0x9cc16e830b04fa 0xe8404382a3013a 0x49402580390612)))))) (q (q (q (q (q (w 0x6ac1ec86f50dda 0x229c30186ca802f 0x1ce1ec81ab0073 0x21e37c835303b1) (w 0xa9c378890f05be 0x9cc13e8281068a 0xf6437a86ed069a 0xd3c18482a30356)) (q (w 0x21a067c0730616 0x1bd437682a7133a 0x1bc4185834f0612 0x1784002809f0182) (w 0x17403980b70ac6 0x6ac1d08089019e 0xcb42f4407387b2 0xd341c881c50526))) (q (q (w 0x1cc3518049009e 0x1bb418483a1005a 0xb60d583d90dea 0xacc04e803901bd) (w 0x209415a825903b2 0xb400b81ab07b2 0xf4a01cc6ed0dea 0x1bc419580a100ea)) (q (w 0xdd41a786ed06e2 0xf64016803904ca 0x135437b40738dea 0x1a141e386ff024e) (w 0x1bc416f83a900e6 0x9941a786ed06e2 0xdd437e86f5005a 0x76201cc6f90072)))) (q (q (q (w 0x2dc02e883b0786 0x1f640d583d90112 0xdc437883e10bda 0xea41a786ed0dea) (w 0xe8c37f4073805a 0x1a1432283c712ae 0x1741b6836f05d6 0x1cc14a83271156)) (q (w 0x177c0d583d90dce 0xf842f687d90b5a 0x1bb437a83710de2 0x120c01683a9069e) (w 0x255c1cf40738072 0xdbc02e86670c8a 0xaf414a832706da 0x1bac35086f3072a))) (q (q (w 0x155c3ec85ad0bbe 0xdc437883e10bda 0xea41a786ed0dea 0x1d601c8483005a) (w 0x229c3228a5b0d95 0x1d4159897701be 0xf6401c848300e6 0x298a01cc0170356)) (q (w 0x142c37f83bb0fd6 0x1a1417585630bc2 0x1a8c45c837b0dce 0xc2c01683a90092) (w 0x7dc227839100ba 0xf6401c801703be 0x135c1b140738356 0x178416983e105ae))))) (q (q (q (q (w 0x1d62b485630b92 0xbac34283c703b1 0x1d436581210dce 0xea437586a10de6) (w 0xa5c02e8273005a 0x1c4333803b0546 0x964154801701be 0xf641c886ed00e6)) (q (w 0x76200bc0390616 0x1bc41dd86cb0242 0x1cc12c82a9002e 0xe4185802d0dda) (w 0xb60638644802f 0x1b2a01cc00d104d 0xe417d40718916 0x5c01a86eb0d42))) (q (q (w 0x56a039c2df07b6 0x255409185e1104e 0x97415682d905fe 0x17042e882a50556) (w 0x1a843c884d70546 0xf6c00b80350dd6 0x267203ac1df091e 0x1d442285e10072)) (q (w 0xf6c00b80730dee 0xffc08e846a8073 0x21c201fc111007e 0xfb437f407380d6) (w 0x1cc18883ab04e2 0xd941f282b105aa 0x1bac35086f3048e 0x5c01a86f50dda)))) (q (q (q (w 0x9c2039c1df0c6a 0x18d4238828b028e 0x99c183407583be 0x1d4277826f0852) (w 0xce417b833f0996 0x17842f288190f46 0xfc37e882700e6 0x1bd437681df01ae)) (q (w 0xfe1ed8017006a 0xc7c101834b0ff1 0x5e4365407388e2 0xbec16a81e10c8a) (w 0x1bdc0ec8073104e 0xf6c01c86f9007e 0x1bd437686eb0d42 0x5c01a806b00e2))) (q (q (w 0xe401686f08073 0xa6a016c017135a 0x68a01cc3d50776 0x132c19f81b7042e) (w 0xe437882df06d6 0x7640be86fd056e 0xcdc4d686f50df2 0x1bdc13a842903be)) (q (w 0x9cc00b803504f2 0x228c0854039805a 0xcfc18e8149000a 0x10dc13882150512) (w 0x9d408f80390c6a 0x9e437b81df0226 0x1bd4376802d04e6 0x5e00b8071006a))))))) (q (q (q (q (q (q (w 0xb61348403122d 0x14d4130844b02d1 0x212413687868073 0x180201fc2d50cba) (w 0xb2038c859027a 0x5b40f7402d8802 0x2664511408782e6 0x6da016c02d03e2)) (q (w 0x289408a409f8312 0x10040e080008143 0x28605080c1880a 0xbdc183822b0ed5) (w 0xa8448286b31466 0x1004060800d070a 0x3ac201840704d2 0x1db4050875d01da))) (q (q (w 0x221c1c689748143 0x10044578483050e 0x306076840701d6 0x120c143839712e9) (w 0x100405080c1120a 0xef440240a181d6 0x28b43c640c18f56 0x106c04f85fa819f)) (q (w 0x9c204fc0f104e6 0x28445640d58142 0x46050801081d7 0x632003c0a1000d) (w 0x2841a940ed8142 0x44e05085dc8223 0x1b6a08ac0a10bd5 0x28449741218142)))) (q (q (q (w 0x49605089788247 0x26220a3c0a11139 0x2844bf41558142 0x5a605086b082b7) (w 0x22da0b6c0a108c5 0x28448f417b8142 0x6360508a3e830b 0x14520d0c0a105d1)) (q (w 0x28425f41a38142 0x706050895e835f 0x16ea040c0a10101 0x28409341c98142) (w 0x7be05081fa824f 0x5aa0fbc0a10531 0x2840b2416b8142 0x2ae05080aa82cb))) (q (q (w 0x12a06bc0a101ad 0x28403a404b8142 0x1ce050807280eb 0x8fa043c0a1010d) (w 0x1b411040a180ce 0x20c087808483f7 0xf6442340838562 0x1cbc0368a20810b)) (q (w 0x83605f864a821f 0x206410ac3d91441 0x88603189bd0b46 0x86c11181650e91) (w 0x5e44b187030442 0x83610687190c96 0x192a110c3d90e5d 0x836106866d0172))))) (q (q (q (q (w 0x5e417589630e05 0x2442ed864b0fb2 0x834345822100da 0x86c0b240918da2) (w 0x75c12283e302c6 0x2460488892841b 0x58c0bb82450e31 0x13d416a84290952)) (q (w 0x16b42f0862107ca 0xd6419c85db1032 0x192a110c251049a 0x103416a842904da) (w 0x175c2e487c305a6 0x93c126806d1442 0x24439c872f04a6 0x1c0c28587488123))) (q (q (w 0xb5421486030fd6 0xb4c209840d01e2 0x9342eb85c90f86 0x242111c253049e) (w 0xf6403440918906 0x343a240698122 0x1a603486d08123 0x192c39980c70cd9)) (q (w 0x944126814c847f 0x23ec427810e829b 0x94c126800d0e8a 0x342123c0690e7a) (w 0x1ccc45283bb01d6 0x17f40d585cb0f22 0x1d143a488fb048e 0x1c0c286800d0a16)))) (q (q (q (w 0x94c125824f049a 0x346034873d0e72 0xf64075c8470da1 0x91c49c810e848f) (w 0x34430186d0848f 0x91c2fe841301e2 0x34639c824d04a6 0x17240ea8791047d)) (q (w 0x1b42ed85d714d2 0x1cbc0948719021e 0x1a439e824f049a 0x1af436880d1091a) (w 0x4ec284874901a2 0x4a6368850d0e06 0x20b41d681c11261 0x12341db813b02fa))) (q (q (w 0xf54080417d83be 0x1e44169873305aa 0x175c2e4824f049a 0x12c17c810f024e) (w 0x5f4381850b0e92 0x1cf40da824b03be 0x4a4368848d00d2 0xb14368404b81a2)) (q (w 0x1d1402e82c680d3 0xd6c1ac8a210cda 0xb7c2e388211026 0x944127824d0f22) (w 0x674397804b0dd6 0x1a4399804b0dd6 0x20841ac809081a3 0x944127824d05be)))))) (q (q (q (q (q (w 0x1cbc034873301a2 0xaa414340918e7a 0x77c1a4801b0b42 0x6ac1ec86b90912) (w 0x1a2a00dc04b0dd6 0xbd41bd870305d6 0xf6414285a100ba 0x12c37580790356)) (q (w 0xc2c1a7894481a3 0x1a4399824f049a 0x242080c73d0122 0x1e442e687d901a2) (w 0x1cf412780690e66 0x24400d8101049a 0xbc15483308037 0x1ae40ef83490b42))) (q (q (w 0x6c3a288fb0e72 0x9343c885c71142 0x12c3758253049e 0xf6439e80690e66) (w 0xe7400dc0910356 0x2464ba801a805f 0x2562068c47507d1 0x4060688465149e)) (q (w 0x4040bd817303c5 0x14d402586eb01a2 0x4060ef87ee81a3 0xb1c3ee819f0b41) (w 0xd6c02e866d03e6 0xaa411183391442 0x93408080d10e72 0x1bac04886d104a2)))) (q (q (q (w 0x6c03487330096 0x882048c02f0e5e 0x88c39c40d1890e 0x6c06881d10156) (w 0x1ccc017872f029a 0x1b4402586eb00d2 0x6c04887448037 0xbe3cf83048037)) (q (w 0x1ce41ec82231441 0x171c40982148123 0x934048873d0f22 0x68a048c733049e) (w 0x1434381813b0782 0x17400d804b0dd6 0x1b4400d825f0122 0x138c122409181d6))) (q (q (w 0x2a404840ab8b5a 0x1bac00d850d0e06 0x6e03486d10096 0x4ac25b809b01b1) (w 0x26aa025c1031392 0x239c16f8669018e 0x14343528089051e 0x172c2ff87d9055e)) (q (w 0x104450b85fd1272 0x28ec21580f104f2 0xa42034c01b001a 0x31c02b866905ee) (w 0x3451d83410a1a 0x8cc26b88fc80af 0x1a402b89ab06a2 0x1e5449c8621142e))))) (q (q (q (q (w 0x10ac13c84110bfa 0xec03c8a3b006e 0x12c35286a7001a 0x272428680f10206) (w 0x15e00d840904be 0x1a611584b106d5 0x10ac4d5835105be 0x1e601b800d1476)) (q (w 0x1a616f842b00d1 0x180c04282c500f1 0x1224085405780ae 0x17e26b805e80f3) (w 0x23e43248a5b074d 0x5ac01140858fbe 0x2460d084a68047 0xc3a063c0fd000d))) (q (q (w 0x51438840d1815e 0x1434054864681d7 0x40402b8a348203 0x12e02586028207) (w 0x3ac080825f0206 0x15c07541018a1a 0x57a081ca350a1a 0x5e450b410b8246)) (q (w 0xd0408184710216 0x122c12f804b001a 0x1894267815a8217 0x43e082818b08e2) (w 0x122c449816b02bd 0xd040878101020a 0x406000810b0152 0x6cc1f084b30b1d)))) (q (q (q (w 0x1602085c1db00c6 0xda4085412381b2 0x11dc153823c8217 0x7d442081ae824f) (w 0x14d444241298916 0x1740e689ac828b 0x3fc1e58424829b 0x57e21e853503e2)) (q (w 0x21a402a82630711 0x15629a8183075e 0x141a0b5c1df0605 0x51409d856b14be) (w 0x10920c1c0e90a6a 0x206419e8273123a 0x1b407d85350bc2 0x68e0ef82e68317))) (q (q (w 0x77c1928875036d 0x6ec0de818901e2 0x220a0d5c5470f46 0x1274006413f827e) (w 0x50c20a81510736 0x6ba0dbc0010a6a 0x340c1c5350306 0x6ee1a78001036e)) (q (w 0x14d4238807510c5 0x78e1ea8650839b 0x52409888310a5d 0x36410b81c302ae) (w 0x71c01c89c91262 0xe629a840903be 0x195431f835905f5 0xf6401b801b0cb6)))))))) (q (q (q (q (q (q (q (w 0xe20a4c3d5032a 0x40a481df0056 0xa0a015ca1703c6 0x193429a8a1700ea) (w 0x11c440d815a8073 0x191402e89a10506 0x195413c89231242 0x18f4323808d0072)) (q (w 0xf6401b865b06b2 0xae01581e30002 0xf540668039801a 0x87c1f980e2819b) (w 0xd9c04781dd022e 0x1a1403287bf014e 0xdc34886870d02 0x155c3ec85ad07b2))) (q (q (w 0x23e00d83e50bda 0x7c41a3811f01c1 0x47e044812881c7 0xe6c198414992b6) (w 0xe5411e41dd9126 0x1c20c813508f2 0x5d439340fd81fa 0x78e4fb88fe82eb)) (q (w 0x28da0fac0c50199 0x1ef432b42158136 0x72c0e7811d0382 0x13c02480010916) (w 0x1fe024807e809f 0x159c40989f700bd 0x1fc3aa806d12b6 0x1be404486bb0076)))) (q (q (q (w 0x25c00d8215009e 0x161401dc09b146e 0x1400581e5009f 0xfe44c7405f8026) (w 0x19e405d81f480ff 0x1be43c2856d03b6 0x226c3e384f2812f 0x6240cf86f9012e)) (q (w 0x3451c87850eaa 0x132c51483d507b2 0x2ec2b6409780be 0x167427986950cf2) (w 0x20643ec862105d6 0x6d4036828d0bb6 0xf2433c411d8f0a 0x2c00981d103ce))) (q (q (w 0x14c20e7c0770e4e 0xc8c10d83a9132a 0x1dc39381cf1012 0x77c3bd811d0df2) (w 0xec265809702ae 0x1c443b08755042e 0x3451c87850726 0x28a41ea83d900be)) (q (w 0x226c275840c812f 0x176c2eb85970f86 0x1be4036811d051a 0x67c1f8877b13ee) (w 0x7140e1833f0312 0x343c28a39012e 0x1d543b0805f0e22 0x85c51483d907aa))))) (q (q (q (q (w 0x25e0968a2e80bf 0x17c2b681a500be 0x12c4279411d836a 0x201c49c86210c86) (w 0x28e408e889b0b2a 0xf540c4805f0f0a 0x262a08ec3d90eaa 0x19e40cb81a5859e)) (q (w 0x28da0e1c7fd1272 0x9140b1800112c6 0x226c40385a300be 0x195a0e7c3d90eaa) (w 0x73c39381c3018a 0xf543b0889b0b2a 0x28da0e1c3d90eaa 0x4ec0934097812e))) (q (q (w 0x28dc02f8001145e 0x1c9c0ea86790226 0x70c0e88503012e 0x62402f8013023a) (w 0x1be45138a36812f 0x2c009805f012e 0x166204bca29000a 0x44c33c41cf8076)) (q (w 0x1c9c22281d50a0e 0x8b4176852501da 0x70c0e88a2f024e 0xb8437c83a1023a) (w 0x14c04b8a270416 0x140e7804f0312 0x17c01d800b0026 0x135a005c05f146e)))) (q (q (q (w 0x6c2dc403b8036 0x14e00d853c809f 0xbea02fc01b022d 0x6c06540978036) (w 0x22e00d808a8197 0x20a020c01b0081 0x3441b0401b8036 0x34624587bc8107)) (q (w 0xcd2076c48b0285 0x12340e3411787b2 0x1ce03981cc823b 0xb5416f81190db1) (w 0x248402e80971342 0x1a6c015808d0a1a 0xdc1ea87670d8e 0x15bc000820107b2))) (q (q (w 0x13a40f38a2d0cfe 0xf641ea80770e5a 0x2064167833c8057 0xb54032878d004e) (w 0xb7c3c3800d004f 0x280403b872d0a6a 0x1e3208cc0370cfe 0x155c02f81e7001a)) (q (w 0xf942f685ad0fb2 0x19fc50080650232 0x80401b86c70eee 0x156208cc0770e5a) (w 0x38443380d9012a 0x49e00081f30fba 0x1d2c09380c90e2d 0x262c0c586c88193)))))) (q (q (q (q (q (w 0x14d43c3803f12de 0x1f640a4403f8812 0xfc4ce85ed024f 0x9cc178849a807f) (w 0x179c48081630a92 0x14d44ce82df02a6 0x24b408f88fe8287 0x19fc500803f02a7)) (q (w 0x49c2ed403f8eb6 0x6ec093c06d067a 0x22ba0c5c6ff125a 0x744283841714de) (w 0xdfc062872d0daa 0xedc2b185a30cba 0x401f82270292 0x70e3b3875b0dfe))) (q (q (w 0xdfc0e1896f0d91 0x1d9c37f8001007e 0x71e4ce87868387 0x4ec2b183830bc2) (w 0x1d9c1ec875b0292 0x70c1a7811307aa 0x34000803f0316 0xf643ad874b0dfe)) (q (w 0x71a01fc3d50ece 0xb4055896f0bda 0x1cb408280e103a2 0x1d6c29a815300ee) (w 0x280408c87170002 0xf6401f80c90cfe 0x2aa01fc3d50ece 0x262c49685ed020a)))) (q (q (q (w 0x32603b872d1202 0x32416f802701d5 0x14d433f811903ce 0x1dc396878d0eb6) (w 0x24cc42988fc804f 0x13d40d882110852 0x1ddc3d98241048a 0x1dc396878d0d8e)) (q (w 0x216c10287168193 0xbcc02e85b10f7e 0x1d2c08283670bf2 0x1e8c06481d10fba) (w 0x16b42f088190bca 0x1d6c16f899d0bda 0x1dc3968001004e 0xf543b3803f019e))) (q (q (w 0x1a402040c987b2 0x1e8c06487810466 0x1b1c4ce85e10bca 0xfc067878d0eb6) (w 0x3261ea876707b2 0x67436c81c91001 0xbdc26584b1038a 0x1c5c4b781148233)) (q (w 0x1e340e8802b0396 0x24b43c080c90f0e 0x33c01389a10eb6 0xf5401f80010ece) (w 0xec027415387b2 0x1ecc4c2831505b6 0x268408c81530646 0xa340d6805d00d6))))) (q (q (q (q (w 0x1b1c3bb88451032 0x4013878d0a6a 0xf543b3803f019e 0x24b43c080c90f0e) (w 0x272a01dc3d90eb6 0x1f7438b806f10c2 0x13d40e8802b02a6 0x19740bc84a90852)) (q (w 0x178431083e505aa 0x9c3c685350e96 0x1d9c01f80cf0002 0x1e04064878707aa) (w 0xec1ec875b125a 0x41452d865c804f 0x40648787004e 0x2ac31540278a6a))) (q (q (w 0x10a42bd89cf082e 0x8e419484a9133e 0x14d416a865d02f2 0xf643ad806d019e) (w 0x1bfc0eb83d50ece 0xae01f878d004e 0x17842f280930355 0xac01dc3e50f66)) (q (w 0x33c3c6876703ae 0x1bfc03683d5007e 0xae1ec875b004e 0x1d6c37f806d0075) (w 0x13e062865c8077 0x10a429d80f10439 0xec16a865d0952 0x5dc027867f03b6)))) (q (q (q (w 0x1d6c29a802b0e5a 0xfc067878d0ece 0x9c37f83d507b2 0x1cb4027867e8057) (w 0xb7c01d81d703b6 0x1d9c000802b0f0e 0xf6401f80cf0f1a 0xae1ea80270dfe)) (q (w 0x5e410e80f30951 0xb7c3e187870002 0x23e42eb865d05aa 0xac3c0892d051a) (w 0x33c01386ff00da 0x1d6c3b3803f0f1a 0x9e29a83d907aa 0x2015c1db0035))) (q (q (w 0x544107403b92c6 0x4ec109842f005e 0x1c5c0ce80010916 0xc840a8803a805f) (w 0xc340f681ca8077 0x58c4b1403f833a 0x2dc2b185a30486 0x4ec10d83610112)) (q (w 0x6740e5803f00ba 0x13e00080770e5a 0xbc0f8803b0d91 0x227a017c201009e) (w 0x642fc403b83ae 0x152c01e80ca8033 0x18c44d85950aaa 0xf601e8052809f))))))) (q (q (q (q (q (q (w 0xa1a029c17902e9 0x4ec03c406392b2 0x1e61af80da80d7 0x502049c38701b5) (w 0x24c03c81f9045e 0x36c12b825501be 0x3ba049c13500f3 0x954244842701fe)) (q (w 0x24e04980db01be 0x36c06f825500d5 0x2035c0790126 0x226203cc0db0256) (w 0x1fea049c3d50182 0x18341d483590612 0x119c2da842b1196 0x1f243fa87470d6a))) (q (q (w 0xe1c504800d0126 0x36c12b80df00f2 0x1ae03585af0cca 0x1e633c89f70271) (w 0x16a049c13d1345 0x48202dc1a903e2 0x52060c53514fa 0x56060817902e6)) (q (w 0x262a060c1790001 0x1712062c2d50ffa 0x106400640c98bc2 0xf6400688f28197) (w 0x2d605a812e819f 0xc8204ac095144d 0x36e3e0839b10da 0x23ca079c19d0a6a)))) (q (q (q (w 0x164207fc3d9036e 0x3fc33a41198132 0x4be53f800081ff 0x3fc07481830001) (w 0xf64479834f019e 0x4f62af82d081ff 0xdda0a0c09d0319 0x5043fd80fd81fa)) (q (w 0x280411884e10336 0xd401b80e30d66 0xf6447980ff06b6 0x26c1124151869e) (w 0x54204ac0950f82 0x3f406e41518a12 0x50406ec4e10336 0x1cd406789b711b2))) (q (q (w 0x3f60a883d911e6 0x3f40a9c509004d 0x26dc09a81a681fb 0x34284876711b2) (w 0xf640a888f301fa 0x3f4447800c81fb 0x2d207ec3d911e6 0x3cc35940b58406)) (q (w 0xd6c01a803701c6 0x3fc1ec88f3069e 0x2d400f40f381fa 0x7440c78798803f) (w 0x1f0418680890132 0x1dc0ce80950e3e 0x52205ac0270e6a 0x23b42d180010ac6))))) (q (q (q (q (w 0x4bc38f415183aa 0x1bc408c868f02a2 0x7c4db8027016a 0x1d3407f80650a6a) (w 0x23cc07e80cf01e6 0x5aa00fc34f07b2 0x223c00f40b58a6a 0x11a200fc3d5019e)) (q (w 0x33e1d4838f0b4a 0x193c079c13b0045 0x3f61ec80370002 0x60207fc1450001) (w 0x4be47380010112 0xc63d188130061 0x169c0a2c6d50001 0xc600f81e70062))) (q (q (w 0x1dfc0978279102d 0x204c4d441518e2a 0x4b42b387ed0a8e 0xd438a86fd025e) (w 0x9220b1c50d135a 0x42c0ed804f0116 0x2a24352870b00f6 0x1c7a03dc50d1356)) (q (w 0x1ec096803101ce 0x26b4284802702c6 0xf6400f8101006a 0x1f642ab805e8063) (w 0x17e4c585ed0b5a 0x16aa00dc01b07c1 0x11c4106862f018a 0x624027407b8a6a)))) (q (q (q (w 0x11e409b8190809f 0xf6406181170382 0xbdc18d40038006 0x18ac14888b50996) (w 0x79c0ce87a10bb6 0x31608e80008117 0xc03a83490b6e 0x39e3a3853503be)) (q (w 0x21e43c2817900e5 0x240432d800105be 0x14d4073877f04f2 0x1ce1ec87590e8e) (w 0x142c01340e78062 0x20a073c71501ce 0x17841f083b308a2 0xf643ac812f0ac6))) (q (q (w 0xc400f80e700e6 0x814052804280e7 0x18ac18a87d911ce 0x132c279814f0366) (w 0x79c05182f7067e 0x7c1ec80a70087 0x132c1e388868107 0xb540d087b3019a)) (q (w 0x11c4484828b0c5e 0x1adc02f40a58a6a 0x79c0c982df0ed2 0xf1c40e40e780ca) (w 0x27dc0f18683067a 0x39c080c06503ce 0x79c052808301cf 0x7c018807301fa)))))) (q (q (q (q (q (w 0x21402281c08217 0x41e382fd00ca 0xf6429a810b0042 0x20c03b81b5003e) (w 0x116018807301fa 0x13e423485170645 0x9c4f5808383ce 0x1cc03b801f008a)) (q (w 0x264094404581fa 0x22c042c0210002 0x1cc03b8031008a 0xae406a404581fa) (w 0xd2417c82090d6a 0x14d40ef8003067e 0xf1c34740738e6a 0xcf4490881d011a))) (q (q (w 0x1d7a06ac3d90e9a 0xbdc06a827900e6 0x22c384869d0146 0x1d34018801f00ca) (w 0x1c7c3b281e707b2 0x2442022c077008a 0x9cc4ad8197040e 0x77c0d58a570ace)) (q (w 0x1ce0ed80670a6a 0x22e31586070c41 0x28e06981770295 0xf82069c1df0af5) (w 0x20642ab85e10056 0x65c49189010bb6 0x34e29a80d28057 0x9cc0c48911032d)))) (q (q (q (w 0x19c0ef80d305ce 0xb7c080406783b6 0x76402f8043014a 0xd4018801f085a) (w 0x1bcc35083d9135a 0x191207ec0450dfa 0x1efc046808f017e 0x14d403a86f905be)) (q (w 0x1be2046c6e706be 0x191416a82df030e 0x1bda047c2791202 0x3f4374808f011a) (w 0xd44d681d90062 0x23600f804507b2 0x9c32d816d0f09 0x17c28582d505be))) (q (q (w 0x17e3b986c30e2a 0x1ec1ec804301cd 0x17c00f8083004e 0xd4018801f085a) (w 0x23402283d9135a 0x165c4ec81be8087 0x50c2f685e101e2 0x14d403a8785133a)) (q (w 0x1e1202fc50b004e 0x196c16a82df030e 0x17c3bf82791202 0x1cac38a850b004e) (w 0x34c0cc817e80bf 0xaa039c1db00e6 0x23e35487210fbe 0x2fe0cc828d0e1d))))) (q (q (q (q (w 0x28e46a80a303ed 0xae4fb86bb0055 0x28c01586c51339 0xfec27a84cb0852) (w 0x23c05f808b0b3a 0x76c1ec853500e6 0x155c01e402b8a22 0x65c49182350bb6)) (q (w 0x6ac13985670bca 0xf628581db01a6 0x20642ab85e10035 0x65c49189010bb6) (w 0x142c352803d07ce 0x76c015802705de 0xd400f804300be 0xc41af83d9135a))) (q (q (w 0x127200dc08d008a 0xae044800102d2 0x9c22488e7111e 0xd400f80cf0106) (w 0xca01ec6fd07b2 0x1b042358439003a 0x2019c3d90a6a 0x4b40ef8033076e)) (q (w 0xb7c02989628067 0x9e448086450002 0xf437480330dee 0x11401a801b0062) (w 0x29743c2403387b2 0x1d1c09780750ac6 0xf629a851100e6 0x68c1fe86c3009d)))) (q (q (q (w 0x80401e802700ce 0x10e0a48000807b 0x66403d80790926 0xf40a88083004e) (w 0xd4018801f085a 0x80402283d9135a 0x27da019c0330036 0x7bc000403d933a)) (q (w 0x6c0188033010a 0xc9417b809e8037 0x1c7a019c0d3067e 0x9e43b080d50146) (w 0x10a4019875f0f36 0x22c2ce84f50996 0x1cd429a87090d3a 0x1d7a019c76503b6))) (q (q (w 0x13d405081390816 0x1e8c2a388130356 0x10c019404f83b6 0x1bc43b2804f0ace) (w 0xc400f89ad0036 0xf541ec8045006a 0x260c00c85b08037 0xf640aa8a710002)) (q (w 0x5b200cca1b0cde 0x19e447c863b05aa 0x7c33b806904f2 0x6c1ec86710cfa) (w 0x4ec3cf841c8063 0x4171810f020a 0xb8c01880190067 0x6c1ea86731436))))))))) (q (q (q (q (q (q (q (w 0x204c01d833a8033 0x159c018c7a30a8e 0x208a01dca1b0086 0x7c01d86670032) (w 0x6c33e83d90ce2 0x19e406081e08033 0x23e431d82d505be 0x314331403b84f2)) (q (w 0x77c03a80030692 0x7c29a803b0cee 0x19cc1ec86710cde 0x25c2022c01b07aa) (w 0x9ac18d804900fe 0xfc0e582e50cc6 0xbd40ce801b061a 0xf84414828c807f))) (q (q (w 0x7440d184f90cee 0x9c509819d007e 0x19c433e801f008a 0x6c1ea867307b2) (w 0x267433c40458032 0x19dc0d580750bca 0x10a024c66f0076 0x9c50984f911c6)) (q (w 0x11433387ed0092 0x19f400f85350032 0xf5433983d90ce2 0x283a00cc01b0cd6) (w 0x66c12f8a2713e6 0x72c0aa8125022a 0x26b402e8535029a 0xcc4d6404587b2)))) (q (q (q (w 0x286c171804507b2 0xce00d866f0032 0x4fc0b3820b028d 0x1a433c84711106) (w 0x286c019867704be 0x19cc33e8671003e 0x26b402e801b07aa 0x1aaa019c3d90032)) (q (w 0x19e2024c0030212 0xb5416f863b02da 0x67c0248677012e 0x7c0e8814d0396) (w 0x19cc33e86710cc2 0x26b402e801b07aa 0x12601983d90032 0xc1a480ad0cc5))) (q (q (w 0x19bc29a81df00ea 0x1f140ff40038036 0x7c052819d007e 0x19ac1ea86730cfa) (w 0x644d6805d0036 0x13e024803307b2 0xb7c2f080410f65 0x19dc0278679133a)) (q (w 0x7c01980490006 0x19cc338867d0cc2 0x26b402e801b07aa 0x208a001c3d90032) (w 0xfc50940338036 0xf644d6803303a2 0x26408d403f8036 0xfc1fe865f1426))))) (q (q (q (q (w 0x26b400180270066 0xf54339801900ba 0x6c33583d9003e 0x27644e9841c8007) (w 0x17b42f080010b2e 0x77c03a8679133a 0x26b401d86771436 0x19c4337801f0a6a)) (q (w 0xf5433980770cce 0xf64001812d0cd2 0x8d41a140198036 0x284c02185630bc2) (w 0x19fc03b86670cfa 0xf6433883d50ce6 0xe00d80190006 0x1cc401b813d0d65))) (q (q (w 0x661ec803502be 0x1d5416f802b0f7d 0x57c01b801f0032 0xf543a680350006) (w 0xf340aa401987b2 0xff4346401b806a 0x38c086402b83a2 0x38414f89cd0222)) (q (w 0xc09e83cd018e 0xf643988037006a 0x15c000403384be 0x643a980330eaa) (w 0x37200cc3d9006a 0x16c00d81410462 0x1cc401b80350006 0xf34022401b87b2)))) (q (q (q (w 0x17400d825f105a 0xd400185350032 0x28341ec8731006e 0x34001401987b2) (w 0x14d401681848037 0x32a016c05b07b2 0xf419e4033865e 0x159c2b188130bc2)) (q (w 0x239c08f80008077 0x17840d2833c807b 0xf42b385631026 0x26da01fc065003e) (w 0xc019803f111e 0x54c00c83d50036 0x46c063807c8033 0xccc1cc82170dc6))) (q (q (w 0x674001820302de 0xfe1ec8035006e 0x72c03e845112e1 0x67400183cd018e) (w 0x1061ec8035006e 0x1f0418680990055 0xfc0178041012a 0xc00f83d50e9a)) (q (w 0xd401b819d0e62 0x641ec871d07b2 0x3bc00881228057 0xc00682f5018e) (w 0x341c580008023 0x4600c80030022 0x6c017c19d01b5 0x4600c85350022)))))) (q (q (q (q (q (w 0xf64101823113e9 0x279c143401b8006 0x14d44ac811502f6 0x77c21080b4807f) (w 0x1061ec8535087a 0xe2445482190001 0x11042808507046e 0xf2022c00307b2)) (q (w 0x11401dc0650076 0xc02083d5003e 0xc006803f01fe 0x49a022c0190056) (w 0x1bc43af800104f2 0x6401f8041008a 0xac00883d5001a 0x1a12022c01f0006))) (q (q (w 0xf408c85630192 0x7540a24049803e 0x4642b180210b46 0x9c024803d807a) (w 0x11407481fd0036 0xac00883d5001a 0x1bc200dc0190006 0x34022801b007a)) (q (w 0x64015801107aa 0x3c40de40118006 0x3dc0c2401b8156 0xcc013402b81c2) (w 0x4b400640338a12 0x77428e403d8006 0x1040ef803f026a 0x660018019001a)))) (q (q (q (w 0x116284812d004d 0xd400f80550075 0x34008807707b2 0x744489403b8006) (w 0x84c20a818903a6 0x8a409a80890736 0xec01f84b90092 0x26b4001800d0a6a)) (q (w 0x9c1ec8077006a 0xee0088019007a 0x9e400681270001 0x6401d86f10ebe) (w 0x1dc01a8003003e 0x461ea83d90022 0xcc23884e50ce9 0xc008800d1046))) (q (q (w 0x1f6402186668033 0x208c2f68033005a 0x6433c899d001a 0x19c43398003003e) (w 0x56a00cc01107b2 0x18d4238811106fa 0x4441180030cde 0x251415180bc805b)) (q (w 0x34019802d0cf2 0x6433b825f04f2 0xf643388003003e 0x147200cc0110ce6) (w 0x77c14386750736 0xc29a800d0082 0x2016c0190022 0x19d40f8800d0056))))) (q (q (q (q (w 0x32015c0110006 0xc29a802b005e 0x1f6402140198032 0x26b419e800d0bb6) (w 0x19dc13c80190cce 0x19c4001801f005a 0xe1ea801107b2 0x24a42fc806f00e1)) (q (w 0x14d405581d110aa 0xd2008c1050006 0x41ec83510152 0x7e05480008033) (w 0x26c04e810701b1 0xae09581810c06 0x158c2d1882f0da9 0x7c413802d8292))) (q (q (w 0x1c7c1ec83510002 0xd4400c802b06b2 0xda00cc00107b2 0xae1ec8035003e) (w 0x26ac4ce80110bd9 0x29c087801f01d6 0x1424013850d0002 0x8344ce87108023)) (q (w 0x27a401885a70bca 0x7e2868a891476 0x15b400ac2d50029 0x178436a899d07ca) (w 0x8c322402f8b46 0xe9a011c13b0086 0x178401783e5002a 0x7c17180230ac6)))) (q (q (q (w 0x11aa00ac509004e 0x2a2409d82e31506 0x1424013801500da 0x1b401885a6802b) (w 0x20bc37887090daa 0x4400a87650e3e 0xac28680190002 0x21c00e88f48023)) (q (w 0x561ec8535086a 0x21c00a8a7312b1 0x6ba00ac00306fe 0x9c3c7811306fe) (w 0x34284812b0066 0xc00085350022 0x8c3cb86d48023 0xd7200cc3d9006a))) (q (q (w 0x20200ec7bf0626 0xf6401a8003008e 0x2c41cd8128803f 0xbe12f86470057) (w 0x4c12b806b08c9 0x143401780008027 0xa8c3dc402f8022 0x9e41a087f503c2)) (q (w 0x14d438787150e0e 0xf644e48589003e 0x2a1a00fc00104be 0x7c384403182f2) (w 0x440bc80310a1a 0x40a00fc02f0002 0xbe12f80010096 0x1c5438380690e21))))))) (q (q (q (q (q (q (w 0x97c000802b0e1e 0x4400f802f006a 0xb4378403187b2 0xd4018871f0e12) (w 0x4400083d9005e 0xaa00fc50d003e 0xed4090402b84be 0xb600180010a6a)) (q (w 0x2629a80090025 0x400f802b0019 0x1b342da40118022 0x2e29a800b13c2) (w 0xa008c3d50021 0x1f3a009c01103ea 0xa003c0070382 0x14d4003401f8176))) (q (q (w 0x2ec009400787b2 0x4402280030022 0x20bc0fd868e8023 0x165c00d40138de2) (w 0x5e4048401b8a6a 0x344003402b8a6a 0xe4000801103be 0xa2c015402f8006)) (q (w 0xc64ac80068057 0xf6407d85750185 0xe401780010022 0x134273402f8006) (w 0x20c422f839b071a 0x4c409981b90c82 0x4429a81df050e 0x3401780310002)))) (q (q (q (w 0x77c267841c805f 0xc600080fb0022 0x55a017c00d005e 0x256408a8063072e) (w 0x344019c0110a6a 0xe600180010072 0xe41e382fd0065 0x214403581588077)) (q (w 0xf6000853502e2 0x760ca83570039 0xf406683c70ca2 0x3dc02e806f13e6) (w 0xec4d080f50602 0xf6401b80030002 0xe405c82830077 0x184400e40398006))) (q (q (w 0x27cc01e80930d3a 0x3dc02e806f057e 0x3a44d080f50602 0x14d401d83190072) (w 0xdc00180010022 0x2bc1d2403987b2 0x23240b282bb053a 0xcc00081730a72)) (q (w 0x4406683c705fa 0x5e03680168077 0x196a012c0250481 0xf62d587fd06aa) (w 0x86c01e80250c91 0x27cc01480590166 0xc00b801d0736 0xe41ec80370022))))) (q (q (q (q (w 0x582012c195019a 0x3e41cb831d08b6 0x5c012801d000a 0xf6401b80010a6a) (w 0xf1c17e80330072 0x194401d8011019a 0x44238802a800b 0xec4076401d8002)) (q (w 0xa601980258002 0x2dc030828d0d25 0xf6401b8011002e 0x178440c85ed0fb2) (w 0x115402883a48057 0x574008821708ae 0xac4aa83a90a62 0x39400e800b0a6a))) (q (q (w 0x15d41af817110a2 0x8ec0088001000a 0xbc01c80250052 0x2c00987088017) (w 0xf6401b80110042 0xc00280b90072 0x176c14681e8800b 0x450281d70036)) (q (w 0x27ac01383d9006e 0xdc008801703b2 0x9c01c802f07b2 0x16002869d000a) (w 0x2612d800f0011 0x5e407687d70059 0x12004c0090002 0xe641b04005801a)))) (q (q (q (w 0x4406f81eb04d6 0x1bc04d811a8017 0x6742ac87af0016 0x2e00180010022) (w 0x77c01883c1000d 0x1e00280010022 0x4ac0be80d70029 0x2c000801107b2)) (q (w 0x8a003c005000e 0xd4000828d102a 0x2006c3d90016 0x14005864501e6) (w 0x196c0068654801f 0x1b4003800101e6 0x140058035001e 0x20bc00c400d87b2))) (q (q (w 0x2c000800d0e3e 0x2432a400d800a 0xcf44ce82790ef6 0x158c40985e10376) (w 0x1c00081490ace 0xd4007806d001a 0x261ec80050016 0xd3c0c180d10ca1)) (q (w 0x1d7c3788279024e 0x4003800d0012 0xf64002800b006a 0xc0fa801f000b) (w 0x7bc0024003800a 0x211c1ea80030002 0x2 0x0)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h7 h15 h39 h55 h59 h61 h79 h80 h90 h95 h109 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2106619 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1447,(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨Z565,Z1792,Z2805,Z3941⟩,⟨Z953,(R u109 Z2091 109),(R (R Z3119 u123 123) u128 128),Z4050⟩,⟨Z1225,Z2266,Z3505,Z4157⟩⟩,⟨⟨Z175,Z1503,Z2643,Z3858⟩,⟨Z671,(R u98 Z1841 98),Z2904,Z3983⟩,⟨(R u82 Z1007 82),(R u34 Z2135 34),(R Z3203 u64 64),Z4071⟩,⟨Z1280,(R (R u109 Z2325 109) u125 125),Z3613,Z1280⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2691,(R Z3899 u8 8)⟩,⟨(R u80 Z818 80),(R u98 Z1938 98),Z2958,Z4012⟩,⟨Z1070,Z2198,Z3325,Z4097⟩,⟨Z1369,(R u109 Z2362 109),Z3670,Z1369⟩⟩,⟨⟨Z516,(R u98 Z1730 98),(R (R u117 Z2750 117) u125 125),Z3920⟩,⟨(R u18 Z894 18),Z2025,(R Z3013 u90 90),(R Z4031 u23 23)⟩,⟨(R (R Z1181 u71 71) u95 95),Z2235,Z3454,Z4137⟩,⟨Z1410,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3758,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1468 u31 31),Z2594,Z3826⟩,⟨Z618,(R u34 Z1800 34),(R u127 (R u117 Z2843 117) 127),Z3946⟩,⟨Z963,(R u109 Z2103 109),(R u63 (R u61 Z3125 61) 63),Z4056⟩,⟨Z1235,Z2271,Z3560,Z4165⟩⟩,⟨⟨(R u65 Z227 65),Z1528,Z2647,Z3863⟩,⟨(R Z694 u16 16),(R u117 (R u109 Z1898 109) 117),(R Z2910 u128 128),Z3987⟩,⟨Z1021,(R u98 Z2151 98),Z3223,Z4076⟩,⟨(R Z1286 u90 90),Z2329,Z3617,(R Z1286 u90 90)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1654 u95 95) u128 128),Z2697,(R Z3903 u8 8)⟩,⟨(R u80 Z822 80),(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125),Z4016⟩,⟨(R u82 Z1103 82),(R Z2219 u123 123),Z3335,Z4101⟩,⟨(R (R Z1389 u95 95) u123 123),Z2367,Z3684,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z524 15),(R u98 Z1737 98),Z2767,Z3924⟩,⟨(R u82 Z906 82),Z2053,Z3071,Z4035⟩,⟨Z1210,Z2242,Z3464,Z4141⟩,⟨Z1425,(R u80 Z2465 80),Z3762,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1490,(R (R Z2619 u55 55) u59 59),Z3831⟩,⟨(R (R Z643 u5 5) u45 45),(R u98 Z1826 98),Z2871,Z3953⟩,⟨Z970,Z2117,Z3177,Z4061⟩,⟨Z1247,(R u109 Z2307 109),Z3575,Z1247⟩⟩,⟨⟨Z267,Z1535,Z2665,Z3871⟩,⟨(R u80 Z709 80),(R u34 Z1916 34),(R u61 Z2918 61),Z3995⟩,⟨(R u117 Z1053 117),(R u98 Z2163 98),(R (R Z3227 u125 125) u128 128),Z4082⟩,⟨(R u18 Z1306 18),Z2344,Z3632,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),(R u117 Z2730 117),(R Z3909 u8 8)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 (R u7 Z1971 7) 39),Z2969,(R Z4020 u23 23)⟩,⟨(R u82 Z1113 82),Z2224,Z3412,Z4117⟩,⟨Z1394,Z2375,Z3706,Z1394⟩⟩,⟨⟨Z542,(R u98 (R Z1745 u66 66) 98),(R u117 Z2781 117),Z3929⟩,⟨Z917,Z2057,(R (R Z3093 u59 59) u64 64),Z4041⟩,⟨Z1214,Z2254,Z3489,Z4148⟩,⟨Z1429,Z2488,Z3769,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1499 u95 95) u125 125),Z2633,Z3847⟩,⟨(R u109 Z654 109),(R u98 Z1836 98),(R (R Z2883 u55 55) u64 64),Z3959⟩,⟨(R u18 Z983 18),(R u34 Z2128 34),(R u61 Z3185 61),Z4065⟩,⟨Z1260,(R u109 Z2315 109),Z3589,Z1260⟩⟩,⟨⟨(R Z402 u71 71),Z1546,Z2680,Z3881⟩,⟨(R u80 Z814 80),Z1929,(R Z2936 u59 59),Z4006⟩,⟨Z1063,(R (R Z2191 u47 47) u59 59),Z3317,Z4091⟩,⟨(R (R Z1363 u31 31) u59 59),(R u109 Z2357 109),Z3641,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z486,(R u98 (R u65 Z1694 65) 98),(R u117 Z2738 117),(R Z3915 u8 8)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z2014 39),Z2992,(R Z4026 u23 23)⟩,⟨(R Z1177 u95 95),Z2229,Z3445,Z4122⟩,⟨Z1402,(R u127 (R u109 Z2420 109) 127),Z3722,Z1402⟩⟩,⟨⟨Z554,(R u39 Z1763 39),(R u117 Z2788 117),Z3936⟩,⟨Z949,Z2067,Z3112,Z4046⟩,⟨Z1218,Z2259,Z3496,Z4152⟩,⟨Z1439,(R u34 (R u18 Z2551 18) 34),Z3787,Z1439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u61 Z1454 61),(R u98 (R u82 Z2583 82) 98),Z3813⟩,⟨(R Z588 u16 16),(R Z1794 u103 103),(R u127 (R u117 Z2834 117) 127),(R Z3943 u23 23)⟩,⟨Z960,Z2093,(R (R Z3120 u123 123) u128 128),Z4051⟩,⟨Z1226,Z2267,Z3506,Z4162⟩⟩,⟨⟨Z176,Z1504,(R Z2644 u123 123),Z3860⟩,⟨Z677,Z1852,(R Z2906 u128 128),Z3984⟩,⟨(R u82 Z1009 82),(R u34 Z2137 34),Z3220,Z4072⟩,⟨(R Z1282 u90 90),(R (R u109 Z2326 109) u125 125),Z3614,(R Z1282 u90 90)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2692,(R (R Z3900 u8 8) u23 23)⟩,⟨(R u80 Z819 80),(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125),Z4013⟩,⟨(R u18 Z1082 18),Z2205,Z3327,Z4098⟩,⟨Z1370,(R u109 Z2363 109),Z3672,Z1370⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1732 98),(R (R u117 Z2751 117) u125 125),Z3921⟩,⟨(R u18 (R Z900 u2 2) 18),Z2028,(R Z3015 u90 90),(R Z4032 u23 23)⟩,⟨Z1182,Z2236,Z3460,Z4138⟩,⟨Z1411,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3759,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1478,Z2604,Z3828⟩,⟨(R u15 Z619 15),(R u34 Z1810 34),(R u127 (R u117 Z2847 117) 127),Z3947⟩,⟨Z964,Z2106,(R u63 (R u61 Z3128 61) 63),Z4057⟩,⟨Z1236,(R u109 Z2303 109),Z3561,Z4166⟩⟩,⟨⟨(R u65 Z237 65),Z1529,Z2652,Z3864⟩,⟨(R Z695 u16 16),Z1905,(R Z2911 u128 128),Z3988⟩,⟨Z1023,(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128),Z4077⟩,⟨(R u18 Z1297 18),Z2341,Z3618,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z446 65),Z1659,Z2699,(R Z3904 u8 8)⟩,⟨(R u80 Z823 80),(R u98 Z1950 98),Z2965,(R Z4017 u23 23)⟩,⟨(R u82 Z1107 82),(R Z2221 u123 123),Z3337,Z4102⟩,⟨(R (R Z1390 u95 95) u123 123),Z2368,Z3686,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z525 15),(R u98 Z1739 98),Z2768,Z3925⟩,⟨(R u82 Z909 82),Z2054,Z3086,Z4036⟩,⟨Z1211,Z2250,Z3465,Z4142⟩,⟨Z1426,Z2466,Z3763,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1495 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3832⟩,⟨(R u109 Z651 109),(R u98 Z1827 98),Z2878,Z3955⟩,⟨(R u18 Z974 18),(R u34 Z2119 34),(R u61 Z3182 61),Z4062⟩,⟨Z1248,(R u109 Z2309 109),Z3577,Z1248⟩⟩,⟨⟨Z289,Z1536,Z2671,Z3873⟩,⟨Z722,(R u34 Z1917 34),(R u61 Z2919 61),Z3996⟩,⟨Z1057,Z2166,(R Z3229 u128 128),Z4085⟩,⟨Z1311,Z2345,Z3635,Z1311⟩⟩,⟨⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),(R u117 Z2732 117),(R Z3911 u8 8)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2977,(R Z4021 u23 23)⟩,⟨(R u82 Z1115 82),Z2226,Z3434,Z4118⟩,⟨Z1395,Z2381,Z3716,Z1395⟩⟩,⟨⟨Z546,Z1746,(R u117 Z2782 117),Z3931⟩,⟨(R (R Z938 u3 3) u23 23),(R Z2059 u103 103),(R (R Z3094 u59 59) u64 64),Z4042⟩,⟨Z1215,Z2255,Z3491,Z4149⟩,⟨Z1430,(R Z2513 u53 53),Z3773,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1500,Z2636,Z3848⟩,⟨(R u109 Z663 109),(R u98 Z1837 98),(R (R Z2884 u55 55) u64 64),Z3960⟩,⟨(R u82 Z997 82),(R u34 Z2131 34),(R u61 Z3186 61),Z4066⟩,⟨Z1273,(R u109 Z2317 109),Z3591,Z1273⟩⟩,⟨⟨Z406,(R Z1547 u90 90),Z2681,(R Z3895 u8 8)⟩,⟨(R u80 Z815 80),(R u98 Z1932 98),Z2946,Z4009⟩,⟨(R u117 Z1064 117),(R (R Z2193 u47 47) u59 59),Z3318,Z4092⟩,⟨(R (R Z1364 u31 31) u59 59),(R u109 Z2358 109),Z3661,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 (R u65 Z1695 65) 98),(R u117 Z2745 117),(R Z3916 u8 8)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2016 39),Z2994,(R Z4027 u23 23)⟩,⟨(R Z1178 u71 71),Z2230,Z3446,Z4123⟩,⟨Z1404,Z2435,Z3724,Z1404⟩⟩,⟨⟨Z558,Z1780,(R u117 Z2789 117),Z3937⟩,⟨Z950,Z2068,Z3113,Z4047⟩,⟨Z1222,Z2261,Z3498,Z4154⟩,⟨Z1440,(R u34 (R u18 Z2557 18) 34),Z3789,Z1440⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 Z1457 61),(R u98 (R u82 Z2586 82) 98),Z3817⟩,⟨(R Z590 u16 16),(R Z1795 u103 103),(R u127 Z2837 127),Z3944⟩,⟨Z961,(R u109 Z2096 109),(R Z3121 u123 123),Z4052⟩,⟨Z1227,Z2268,Z3524,Z4163⟩⟩,⟨⟨Z184,Z1516,(R Z2645 u123 123),Z3861⟩,⟨Z681,(R (R (R Z1877 u5 5) u45 45) u53 53),(R Z2907 u128 128),Z3985⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3221,Z4073⟩,⟨(R Z1283 u90 90),(R (R u109 Z2327 109) u125 125),Z3615,(R Z1283 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2693,(R Z3901 u8 8)⟩,⟨(R u80 Z820 80),(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125),Z4014⟩,⟨(R u18 Z1087 18),(R Z2217 u123 123),Z3328,Z4099⟩,⟨Z1375,(R u109 Z2364 109),Z3680,Z1375⟩⟩,⟨⟨(R u15 Z519 15),(R u98 Z1735 98),(R (R u117 Z2752 117) u125 125),(R Z3922 u23 23)⟩,⟨(R u82 Z901 82),Z2051,(R Z3016 u90 90),(R Z4033 u23 23)⟩,⟨Z1197,Z2240,Z3462,Z4139⟩,⟨Z1412,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3760,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1479,(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨(R u15 Z621 15),(R u34 Z1812 34),(R u127 Z2850 127),Z3950⟩,⟨Z966,(R u109 Z2109 109),(R u63 (R u61 Z3137 61) 63),Z4058⟩,⟨Z1238,(R u109 Z2304 109),Z3566,Z4167⟩⟩,⟨⟨(R u65 Z238 65),Z1530,Z2653,Z3866⟩,⟨(R u80 Z698 80),(R u34 Z1910 34),Z2912,Z3991⟩,⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128),Z4078⟩,⟨(R u18 Z1303 18),Z2342,Z3619,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),(R u117 Z2727 117),(R Z3905 u8 8)⟩,⟨(R u80 (R Z825 u79 79) 80),Z1955,Z2966,(R Z4018 u23 23)⟩,⟨(R u82 Z1108 82),(R Z2222 u123 123),Z3339,Z4115⟩,⟨(R (R Z1392 u95 95) u123 123),Z2369,Z3688,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z531 15),(R u98 Z1740 98),Z2769,Z3926⟩,⟨(R u82 Z912 82),Z2055,Z3091,Z4037⟩,⟨Z1212,Z2252,Z3467,Z4146⟩,⟨Z1427,(R u80 Z2476 80),Z3764,Z1427⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1496 u95 95) u125 125),Z2623,Z3833⟩,⟨Z652,(R u98 Z1828 98),(R (R Z2880 u55 55) u64 64),Z3957⟩,⟨(R u18 Z981 18),(R u34 Z2122 34),(R u61 Z3183 61),Z4063⟩,⟨Z1251,(R u109 Z2311 109),Z3578,Z1251⟩⟩,⟨⟨(R Z296 u66 66),Z1541,Z2678,Z3874⟩,⟨(R u15 (R u7 Z735 7) 15),(R u34 Z1922 34),Z2922,Z4000⟩,⟨(R u117 Z1058 117),Z2170,(R u127 Z3260 127),Z4086⟩,⟨Z1341,(R Z2354 u45 45),Z3637,Z1341⟩⟩,⟨⟨Z478,(R u98 (R u65 Z1689 65) 98),(R u117 Z2733 117),(R Z3912 u8 8)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,Z2978,(R Z4023 u23 23)⟩,⟨(R u82 Z1120 82),Z2227,Z3437,Z4120⟩,⟨Z1400,(R u127 (R u109 Z2411 109) 127),Z3719,Z1400⟩⟩,⟨⟨Z547,(R u39 Z1751 39),(R u117 Z2783 117),Z3933⟩,⟨(R (R Z940 u3 3) u23 23),(R Z2060 u103 103),(R (R Z3096 u59 59) u64 64),Z4043⟩,⟨Z1216,Z2257,Z3493,Z4150⟩,⟨Z1437,(R u117 Z2525 117),Z3774,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1501,(R Z2641 u123 123),Z3849⟩,⟨(R u109 Z664 109),(R u98 Z1839 98),Z2897,(R Z3981 u23 23)⟩,⟨(R u82 Z998 82),(R u34 Z2132 34),(R u61 Z3187 61),Z4068⟩,⟨Z1274,(R u109 Z2320 109),Z3596,Z1274⟩⟩,⟨⟨(R u1 Z411 1),(R Z1552 u90 90),Z2682,(R Z3896 u8 8)⟩,⟨(R u80 Z816 80),(R u98 Z1936 98),Z2947,Z4010⟩,⟨(R u117 Z1065 117),(R (R Z2195 u47 47) u59 59),Z3321,Z4095⟩,⟨(R (R Z1366 u31 31) u59 59),(R u109 Z2359 109),Z3665,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z512,(R u34 Z1723 34),(R (R u117 Z2747 117) u125 125),(R Z3917 u8 8)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2017 39),Z2997,(R Z4028 u23 23)⟩,⟨(R (R Z1179 u71 71) u95 95),Z2231,Z3449,Z4134⟩,⟨Z1406,Z2446,Z3745,Z1406⟩⟩,⟨⟨(R Z560 u79 79),Z1781,Z2794,Z3938⟩,⟨Z951,Z2080,Z3117,Z4048⟩,⟨Z1223,Z2262,Z3500,Z4155⟩,⟨(R Z1441 u90 90),(R u34 (R u18 Z2560 18) 34),Z3791,(R Z1441 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u61 Z1466 61),(R u98 (R u82 Z2587 82) 98),Z3823⟩,⟨Z615,Z1799,(R u127 Z2841 127),Z3945⟩,⟨Z962,(R u109 Z2102 109),(R (R Z3122 u123 123) u128 128),Z4054⟩,⟨Z1228,Z2269,Z3553,Z4164⟩⟩,⟨⟨Z187,Z1525,(R Z2646 u123 123),Z3862⟩,⟨(R Z692 u16 16),(R u117 (R u109 Z1886 109) 117),(R Z2909 u128 128),Z3986⟩,⟨(R u82 Z1012 82),(R u98 Z2148 98),Z3222,Z4075⟩,⟨(R Z1285 u90 90),(R (R u109 Z2328 109) u125 125),Z3616,(R Z1285 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),Z1643,Z2696,(R Z3902 u8 8)⟩,⟨(R u80 Z821 80),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125),Z4015⟩,⟨(R u18 Z1089 18),Z2218,Z3333,Z4100⟩,⟨Z1381,(R u109 Z2365 109),Z3683,Z1381⟩⟩,⟨⟨Z522,(R u98 Z1736 98),Z2753,Z3923⟩,⟨(R u82 Z902 82),Z2052,(R Z3017 u90 90),Z4034⟩,⟨Z1200,Z2241,Z3463,Z4140⟩,⟨Z1413,(R (R Z2461 u16 16) u64 64),Z3761,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1481,(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R u15 Z630 15),(R u34 Z1813 34),Z2859,Z3952⟩,⟨Z967,Z2114,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4059⟩,⟨Z1239,(R u109 Z2306 109),Z3572,Z1239⟩⟩,⟨⟨(R u65 Z239 65),Z1534,Z2654,Z3868⟩,⟨(R u80 Z700 80),(R u34 Z1911 34),(R u61 Z2917 61),Z3992⟩,⟨Z1051,(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128),Z4081⟩,⟨(R u18 Z1305 18),Z2343,Z3620,(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),(R u117 Z2729 117),(R Z3907 u8 8)⟩,⟨(R u80 (R Z826 u79 79) 80),(R u39 (R u7 Z1965 7) 39),Z2968,(R Z4019 u23 23)⟩,⟨(R u82 Z1109 82),Z2223,Z3341,Z4116⟩,⟨(R (R Z1393 u95 95) u123 123),Z2374,Z3703,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z541,(R u98 Z1742 98),(R Z2778 u53 53),Z3927⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2056,(R (R Z3092 u59 59) u64 64),Z4039⟩,⟨Z1213,Z2253,Z3488,Z4147⟩,⟨Z1428,(R Z2482 u128 128),Z3765,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1497 u95 95) u125 125),Z2624,Z3842⟩,⟨(R u109 Z653 109),(R u98 Z1829 98),(R (R Z2881 u55 55) u64 64),Z3958⟩,⟨(R u18 Z982 18),(R u34 Z2125 34),(R u61 Z3184 61),Z4064⟩,⟨Z1259,(R u109 Z2313 109),Z3579,Z1259⟩⟩,⟨⟨(R Z298 u66 66),Z1542,Z2679,Z3875⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1924 34),(R u61 Z2931 61),Z4005⟩,⟨(R u117 Z1059 117),Z2179,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4090⟩,⟨Z1355,(R u109 Z2356 109),Z3639,Z1355⟩⟩,⟨⟨(R Z483 u2 2),(R u98 (R u65 Z1692 65) 98),(R u117 Z2736 117),(R Z3914 u8 8)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2013 39),Z2990,(R Z4025 u23 23)⟩,⟨(R u82 Z1121 82),Z2228,Z3439,Z4121⟩,⟨Z1401,(R u127 Z2414 127),Z3721,Z1401⟩⟩,⟨⟨Z548,(R u39 Z1752 39),(R u117 Z2787 117),Z3934⟩,⟨Z948,Z2064,Z3111,Z4044⟩,⟨Z1217,Z2258,Z3495,Z4151⟩,⟨Z1438,Z2538,Z3784,Z1438⟩⟩⟩,⟨⟨⟨Z174,Z1502,(R Z2642 u123 123),Z3854⟩,⟨(R Z665 u79 79),(R u98 Z1840 98),Z2898,(R Z3982 u23 23)⟩,⟨(R u82 Z1000 82),(R u34 Z2134 34),Z3194,Z4070⟩,⟨Z1277,(R (R u109 Z2323 109) u125 125),Z3602,Z1277⟩⟩,⟨⟨(R u1 Z414 1),Z1617,Z2690,(R Z3898 u8 8)⟩,⟨(R u80 Z817 80),(R u98 Z1937 98),Z2948,Z4011⟩,⟨(R u117 Z1069 117),(R (R Z2196 u47 47) u59 59),Z3323,Z4096⟩,⟨(R (R Z1367 u31 31) u59 59),(R u109 Z2361 109),Z3668,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z513 15),(R u34 (R Z1729 u2 2) 34),(R (R u117 Z2748 117) u125 125),Z3918⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2019 39),Z3003,(R Z4030 u23 23)⟩,⟨(R (R Z1180 u71 71) u95 95),Z2233,Z3452,Z4135⟩,⟨Z1407,(R (R Z2456 u47 47) u64 64),Z3756,Z1407⟩⟩,⟨⟨(R Z564 u79 79),Z1782,Z2795,Z3939⟩,⟨Z952,(R Z2089 u45 45),(R (R Z3118 u123 123) u128 128),Z4049⟩,⟨Z1224,Z2265,Z3501,Z4156⟩,⟨(R Z1446 u90 90),(R u34 (R u18 Z2561 18) 34),Z3792,(R Z1446 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
