import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (lf 58827831861259) (lf 120410416439435) (lf 8389501035)) (node (node (lf 11745239183) (lf 11678277678) (lf 11745239183) (lf 11745239183)) (lf 63225610002451) (lf 63228026183699) (lf 66528306077753)) (node (node (lf 972878684850651272) (lf 15435874371) (lf 972878684850651272) (lf 972878684850651272)) (lf 136901614182553) (lf 136903762026649) (lf 3260709)) (node (lf 88521223381137) (lf 11953940565911115726914) (lf 106994141370980030466244642) (lf 3342675))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (lf 3288703019) (lf 14832738507) (lf 1892527)) (node (node (lf 6493974569610265067656) (lf 15704342563) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825639475) (lf 6241820755) (lf 1121530463204868280)) (node (node (lf 120409073885339) (lf 15369683030) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 120410684874907) (lf 3277107)) (node (lf 1482921) (lf 56630687883271) (lf 57731273252903) (lf 3408225))) (node (node (node (lf 900812294652559497) (lf 10200834072) (lf 900812294652559497) (lf 900812294652559497)) (lf 1360113478899417126) (lf 12322848423588720590862) (lf 1666395641519816754)) (node (node (lf 12013707411) (lf 126455514972206) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 48934106587207) (lf 3129438)) (node (node (lf 86322065875085) (lf 15705350250) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860077) (lf 105181121517887267174711324) (lf 3277117)) (node (lf 88859811120682653817520134) (lf 5973286983) (lf 7047274569) (lf 3342697))) (node (node (node (lf 86321394720907) (lf 10940022812) (lf 86321394720907) (lf 86321394720907)) (lf 3288702993) (lf 5436465169) (lf 68727597867061)) (node (node (lf 47832446984211) (lf 138550679928886) (lf 47832446984211) (lf 47832446984211)) (lf 3825655833) (lf 5973401673) (lf 3244301)) (node (node (lf 10738679950) (lf 138555109113976) (lf 10738679950) (lf 10738679950)) (lf 1135011022429847708) (lf 6376087639) (lf 3211591)) (node (lf 12416524455) (lf 50033081294923) (lf 59930564976683) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 981897982156300426) (lf 8389501005)) (node (node (lf 113811198697611) (lf 12483584058) (lf 113811198697611) (lf 113811198697611)) (lf 92487031319405306755432466) (lf 133605092925651) (lf 1693419988130267192)) (node (node (lf 50031738724379) (lf 16912449603) (lf 50031738724379) (lf 50031738724379)) (lf 1116994424628641944) (lf 1117012018828214424) (lf 3309863)) (node (lf 352291) (lf 1745101) (lf 1089999767986790562) (lf 3473751))) (node (node (node (lf 13355835527) (lf 9664225296) (lf 13355835527) (lf 13355835527)) (lf 3288702989) (lf 15906513101) (lf 7315726385)) (node (node (lf 7674638256168252850312) (lf 16643981347) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3825639445) (lf 5973385237) (lf 68726792364093)) (node (node (lf 14698111115) (lf 136353804124246) (lf 14698111115) (lf 14698111115)) (lf 103366643826842) (lf 120410617757850) (lf 3424567)) (node (lf 1876149) (lf 118211393167559) (lf 1612345848116068390) (lf 3514795))) (node (node (node (lf 2885902347) (lf 102264782405656) (lf 2885902347) (lf 2885902347)) (lf 97318524510351) (lf 13893198023) (lf 133605898215603)) (node (node (lf 14161436819) (lf 138550143057966) (lf 14161436819) (lf 14161436819)) (lf 1396146674501730326) (lf 12617996333166656897094) (lf 3227907)) (node (node (lf 103914654638229) (lf 16644874360) (lf 103914654638229) (lf 103914654638229)) (lf 4094009373) (lf 121510733389981) (lf 3440961)) (node (lf 127005875314855) (lf 7047159881) (lf 8121032777) (lf 3506539))) (node (node (node (lf 918828891648401546) (lf 10469531676) (lf 918828891648401546) (lf 918828891648401546)) (lf 401425) (lf 663569) (lf 139104933028083)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 3825639449) (lf 66526426882073) (lf 3293455)) (node (lf 1261710) (lf 4094042145) (lf 6241853473) (lf 3244363)) (node (lf 15637815465) (lf 50033081278475) (lf 1630362445917274154) (lf 3506547)))) (node (node (node (node (lf 89070240874630) (lf 3408255) (lf 89070240874630) (lf 89070240874630)) (lf 129205167055019) (lf 5436448843) (lf 139104127639725)) (node (node (lf 7600842263877932630150) (lf 14362001443) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 133603213615283) (lf 120410953375891) (lf 136905641238713)) (node (node (lf 10537361555) (lf 15369617486) (lf 10537361555) (lf 10537361555)) (lf 33539064422427) (lf 50033349713947) (lf 3309867)) (node (lf 1400995) (lf 1630279) (lf 893029) (lf 3359067))) (node (node (node (lf 84122371432583) (lf 9664503824) (lf 84122371432583) (lf 84122371432583)) (lf 12684992683) (lf 15906480269) (lf 202317388120112)) (node (node (lf 5570207763) (lf 100067235512366) (lf 5570207763) (lf 5570207763)) (lf 12685058227) (lf 16443416787) (lf 1711436585126035516)) (node (node (lf 8043618171440365453450) (lf 126458467762266) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1548349) (lf 8389369947) (lf 3211577)) (node (lf 56628003282983) (lf 127008023109831) (lf 15638257863) (lf 3342691))) (node (node (node (lf 11476787339) (lf 119856968712216) (lf 11476787339) (lf 11476787339)) (lf 11745452175) (lf 936862535504150670) (lf 133605831098546)) (node (node (lf 99516339658901) (lf 117659958689846) (lf 99516339658901) (lf 99516339658901)) (lf 101167352135846) (lf 119311441748167) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 133056342933606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021045) (lf 1135028616763703500) (lf 3547567)) (node (lf 8486322024707362447522) (lf 13490512009) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 43433863536647) (lf 10469810204) (lf 43433863536647) (lf 43433863536647)) (lf 97318457409680) (lf 1728595) (lf 139104664576181)) (node (node (lf 88520954912905) (lf 128655343566906) (lf 88520954912905) (lf 88520954912905)) (lf 8120639513) (lf 5973286937) (lf 3162391)) (node (lf 2214830097) (lf 175925887369248) (lf 1585318752055656480) (lf 3408207)) (node (lf 8560118009301034123400) (lf 99740291233316286277107722) (lf 15906726059) (lf 3342709)))) (node (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (lf 8633859947400709554314) (lf 7315529805) (lf 1925351)) (node (node (lf 82209907429036952849072136) (lf 1876003) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133603213598867) (lf 981902380739747986) (lf 136905574121656)) (node (node (lf 102814874558611) (lf 136353267253326) (lf 102814874558611) (lf 102814874558611)) (lf 1414163272302936090) (lf 12765570287405265141786) (lf 3457327)) (node (lf 1384611) (lf 56629748359175) (lf 1941733) (lf 3244381))) (node (node (node (lf 92919001391241) (lf 133050571571216) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 44535523139599) (lf 64329148555315)) (node (node (lf 3422773267) (lf 117659421818926) (lf 3422773267) (lf 3422773267)) (lf 12416622741) (lf 16443482325) (lf 139104597409980)) (node (node (lf 85837127663781805736280076) (lf 138553095848026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8389107771) (lf 6241820701) (lf 3440955)) (node (lf 56628003266567) (lf 1035941177416278150) (lf 15503777959) (lf 3457383))) (node (node (node (lf 13624500363) (lf 128653061865496) (lf 13624500363) (lf 13624500363)) (lf 3288719401) (lf 5436465225) (lf 66528306159669)) (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 12282380454) (lf 14430126278) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 136355146301546) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971869) (lf 1135028616360984732) (lf 3260741)) (node (lf 3825541159) (lf 14564270217) (lf 1117020815994978472) (lf 3457393))) (node (node (node (lf 113809185431691) (lf 133051376877596) (lf 113809185431691) (lf 113809185431691)) (lf 63225610018867) (lf 63228026200147) (lf 9298262528114529304756)) (node (node (lf 119309428007049) (lf 13825065027) (lf 119309428007049) (lf 119309428007049)) (lf 101717107875993) (lf 119311441764505) (lf 3522845)) (node (lf 270353) (lf 680003) (lf 1859683) (lf 3539279)) (node (lf 58827831877675) (lf 129207314784459) (lf 15772442827) (lf 3424633))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3375485) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90067113590792198824411146) (lf 129206509461643) (lf 7315742797)) (node (node (lf 13892722831) (lf 12214255651) (lf 13892722831) (lf 13892722831)) (lf 63225878437907) (lf 102157552558725185994768402) (lf 66528305946681)) (node (node (lf 972878685320454280) (lf 15704342595) (lf 972878685320454280) (lf 972878685320454280)) (lf 833265998702641304) (lf 136903761928345) (lf 3309861)) (node (lf 88521156264080) (lf 1679561) (lf 133606435250403) (lf 3359063))) (node (node (node (lf 11208302727) (lf 95667175669776) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 15906480331) (lf 1695919)) (node (node (lf 7674566190327676371080) (lf 15704809578) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074931) (lf 7852433491) (lf 2072701)) (node (node (lf 12550627475) (lf 126458199326806) (lf 12550627475) (lf 12550627475)) (lf 102816351084699) (lf 120960977617098) (lf 3309875)) (node (lf 1876137) (lf 98530627489893313900199942) (lf 56631493189671) (lf 3440993))) (node (node (node (lf 1812062219) (lf 10939990040) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 12322848423038629232654) (lf 1666395641519685682)) (node (node (lf 14161191059) (lf 128654538260526) (lf 14161191059) (lf 14161191059)) (lf 31339772796967) (lf 48934106587159) (lf 3162371)) (node (node (lf 121506572230805) (lf 16241279077) (lf 121506572230805) (lf 121506572230805)) (lf 68723570860061) (lf 139103053766869) (lf 3350935)) (node (lf 100617059377319) (lf 7047028807) (lf 7047274537) (lf 3359083))) (node (node (node (lf 95118293082253) (lf 95667980976156) (lf 95118293082253) (lf 95118293082253)) (lf 401453) (lf 663629) (lf 112434528969722038816768052)) (node (node (lf 47832446984199) (lf 12482797626) (lf 47832446984199) (lf 47832446984199)) (lf 8120639543) (lf 8120901719) (lf 3162383)) (node (lf 1310874) (lf 1135011022027194524) (lf 6376087631) (lf 3293511)) (node (lf 11342766217) (lf 58829174317131) (lf 58830516477995) (lf 3391859)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 1053955576194228362) (lf 8389500973)) (node (node (lf 11745222791) (lf 1335363) (lf 11745222791) (lf 11745222791)) (lf 102816619602099) (lf 118211795902611) (lf 1693419988130136120)) (node (node (lf 50031738707987) (lf 117661569302606) (lf 50031738707987) (lf 50031738707987)) (lf 1116994424494424216) (lf 1794139) (lf 3162411)) (node (lf 417827) (lf 1876173) (lf 1876069) (lf 3490135))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 14027432077) (lf 7315529777)) (node (node (lf 7674638256168252833928) (lf 16644333688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852204085) (lf 7852499029) (lf 1711436585663037532)) (node (node (lf 14698373275) (lf 138552827412566) (lf 14698373275) (lf 14698373275)) (lf 103366643761306) (lf 1810525) (lf 3473719)) (node (lf 1026919682631073954) (lf 113812943986823) (lf 1612345298024710182) (lf 3539297))) (node (node (node (lf 5033385995) (lf 10201096216) (lf 5033385995) (lf 5033385995)) (lf 11879702699) (lf 113813078204559) (lf 134156727894226)) (node (node (lf 945853788618653843) (lf 102266795671606) (lf 945853788618653843) (lf 945853788618653843)) (lf 1396146124410372118) (lf 12617996333166656897046) (lf 3260675)) (node (node (lf 121506840682645) (lf 16912449637) (lf 121506840682645) (lf 121506840682645)) (lf 8389107757) (lf 139103053766813) (lf 3473729)) (node (lf 100617059360903) (lf 14027399367) (lf 8121032745) (lf 3178861))) (node (node (node (lf 1171471) (lf 113260167282716) (lf 1171471) (lf 1171471)) (lf 97318524526737) (lf 114912858316945) (lf 136905641320661)) (node (node (lf 31338296188951) (lf 12483076154) (lf 31338296188951) (lf 31338296188951)) (lf 8120639541) (lf 8120901717) (lf 3490065)) (node (lf 1318945) (lf 3825606689) (lf 6241787937) (lf 3293515)) (node (lf 12416524425) (lf 58829174300683) (lf 1630361895557480490) (lf 3539315)))) (node (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 129205167022219) (lf 6241755211) (lf 130307900154029)) (node (node (lf 1187857) (lf 14362632278) (lf 1187857) (lf 1187857)) (lf 102816619585683) (lf 133605092909203) (lf 136905641107641)) (node (node (lf 10537361547) (lf 126457662455886) (lf 10537361547) (lf 10537361547)) (lf 32439015923739) (lf 12765570287955625001034) (lf 3359023)) (node (lf 1466531) (lf 47834058006599) (lf 958565) (lf 3391835))) (node (node (node (lf 92918464454791) (lf 15369109520) (lf 92918464454791) (lf 92918464454791)) (lf 11611234445) (lf 8707854109071898132620) (lf 202317387923504)) (node (node (lf 1812127763) (lf 102266258800686) (lf 1812127763) (lf 1812127763)) (lf 12148170901) (lf 14295916693) (lf 139104664395965)) (node (node (lf 1286173) (lf 128657491050586) (lf 1286173) (lf 1286173)) (lf 4094124085) (lf 6241869853) (lf 3326265)) (node (lf 56628540153895) (lf 118211393151111) (lf 15638257831) (lf 3359079))) (node (node (node (lf 13624270987) (lf 10201374744) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 1712209) (lf 2007157)) (node (node (lf 117108525703317) (lf 119858981978166) (lf 117108525703317) (lf 117108525703317)) (lf 12349530290) (lf 118761685926086) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 136354877866086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399599773) (lf 995415378645057692) (lf 3178821)) (node (lf 8486285992611741450374) (lf 14564335817) (lf 136904835670185) (lf 3375473))) (node (node (node (lf 9961593089371192508422) (lf 15369207836) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97318457376912) (lf 50033618231379) (lf 139104933028053)) (node (node (lf 119307817394325) (lf 133053390143546) (lf 119307817394325) (lf 119307817394325)) (lf 94300641405253634983526424) (lf 8120901657) (lf 3293463)) (node (lf 270365) (lf 175925618933792) (lf 1585318752055590944) (lf 3440975)) (node (lf 1400875) (lf 120410416455883) (lf 130307900334283) (lf 3252619)))) (node (node (node (node (lf 2617434119) (lf 83572547584016) (lf 2617434119) (lf 2617434119)) (lf 8633913990596238000266) (lf 5436448781) (lf 1925327)) (node (node (lf 79724190736521) (lf 1335397) (lf 79724190736521) (lf 79724190736521)) (lf 6863008549520194945170) (lf 1089988771796639890) (lf 136905573990584)) (node (node (lf 120407060603027) (lf 138552290541646) (lf 120407060603027) (lf 120407060603027)) (lf 1414162721943142426) (lf 121510733439179) (lf 3506479)) (node (lf 1417379) (lf 56630687948871) (lf 2007269) (lf 3342685))) (node (node (node (lf 110511187435657) (lf 136349106503696) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 43435743043599) (lf 64329148424243)) (node (node (lf 5570256915) (lf 119858445107246) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 14832803989) (lf 139104597278908)) (node (node (lf 88521223397525) (lf 15435874405) (lf 88521223397525) (lf 88521223397525)) (lf 33539064504349) (lf 8389369933) (lf 3473723)) (node (lf 56628540137479) (lf 1035945575462789254) (lf 1044962122311188646) (lf 3506535))) (node (node (node (lf 7453250302387237781643) (lf 133051108442136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288719377) (lf 5436465225) (lf 68727329415253)) (node (node (lf 47830433718291) (lf 128655075131446) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 1777753) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 138554169589866) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905906333) (lf 778331) (lf 3293509)) (node (lf 3825606697) (lf 15638012041) (lf 1925227) (lf 3482023))) (node (node (node (lf 9731956871) (lf 136349911810076) (lf 9731956871) (lf 9731956871)) (lf 63225878454323) (lf 63228026216531) (lf 9298276040562678857908)) (node (node (lf 828750302635262088) (lf 14362001475) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614297257) (lf 136903762043081) (lf 3178789)) (node (lf 10805813401) (lf 811075) (lf 63229100089443) (lf 3162451)) (node (lf 32438747488267) (lf 120410282221707) (lf 15772442795) (lf 3449251))))) (node (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 129207314768011) (lf 7315742765)) (node (node (lf 11745222795) (lf 12215148598) (lf 11745222795) (lf 11745222795)) (lf 92484965266054652776169490) (lf 102158438020455122562727954) (lf 66527500640313)) (node (node (lf 7969822190145161560200) (lf 16241279043) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116994424628740264) (lf 1117012018962530504) (lf 3326245)) (node (lf 1335331) (lf 1745097) (lf 1053968771944571042) (lf 3408215))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 13758980237) (lf 128658297176238)) (node (node (lf 7674638247921714299016) (lf 16241279011) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171315) (lf 6241853525) (lf 68727329366109)) (node (node (lf 14698111123) (lf 128657222615126) (lf 14698111123) (lf 14698111123)) (lf 846779546229620890) (lf 120960977617050) (lf 3359031)) (node (lf 1482925) (lf 98531217785703672605851654) (lf 1612345848116297798) (lf 3473761))) (node (node (node (lf 2885804043) (lf 95667712540696) (lf 2885804043) (lf 2885804043)) (lf 1360113478899384334) (lf 14027448523) (lf 1666395090623021106)) (node (node (lf 12013756563) (lf 133052584837166) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828646) (lf 48934106488855) (lf 3187075)) (node (node (lf 103914386186381) (lf 16242221170) (lf 103914386186381) (lf 103914386186381)) (lf 4094074909) (lf 121510733455517) (lf 3375425)) (node (lf 96218610196615) (lf 5973352521) (lf 66527500755017) (lf 3391851))) (node (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 3288670225) (lf 663625) (lf 112434676543674628493180980)) (node (node (lf 10256632912558071889926) (lf 113262180548666) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 31339772715033) (lf 5973401625) (lf 3211535)) (node (lf 10738679950) (lf 4094107697) (lf 6376054863) (lf 3342663)) (node (lf 15637749927) (lf 58829979623499) (lf 1630362445917470794) (lf 3424627)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 1053962173263995018) (lf 110016824868412175078228012)) (node (node (lf 13892706439) (lf 13825064995) (lf 13892706439) (lf 13892706439)) (lf 100617462112403) (lf 133605361361107) (lf 1693419987324829752)) (node (node (lf 50031738707979) (lf 119860592590926) (lf 50031738707979) (lf 50031738707979)) (lf 1531963) (lf 51133398278219) (lf 3195179)) (node (lf 811043) (lf 1876181) (lf 827491) (lf 3539287))) (node (node (node (lf 891803995215036551) (lf 117657408552976) (lf 891803995215036551) (lf 891803995215036551)) (lf 7315365933) (lf 15906611405) (lf 7047094321)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 7852236853) (lf 14564368595) (lf 1711436585663037500)) (node (node (lf 120409073868947) (lf 14630559834) (lf 120409073868947) (lf 120409073868947)) (lf 846779546229620890) (lf 6241869909) (lf 3506487)) (node (lf 1368103) (lf 127008023060679) (lf 15638257891) (lf 3162467))) (node (node (node (lf 5033517067) (lf 113259898847256) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 13893197967) (lf 134156727894194)) (node (node (lf 10182981059645284720658) (lf 12214362166) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101717107957927) (lf 12617996333166656798742) (lf 3285391)) (node (node (lf 121508719763613) (lf 16913309820) (lf 121508719763613) (lf 121508719763613)) (lf 8389107741) (lf 139103053717661) (lf 3506497)) (node (lf 127005875364007) (lf 14564270279) (lf 108807751456828358694338600) (lf 3244397))) (node (node (node (lf 43433863553039) (lf 117658213859356) (lf 43433863553039) (lf 43433863553039)) (lf 97318524493969) (lf 114912858284177) (lf 136905641320629)) (node (node (lf 48932092846101) (lf 15369453626) (lf 48932092846101) (lf 48932092846101)) (lf 3825541145) (lf 5973385241) (lf 3522833)) (node (lf 2214830105) (lf 175925887434800) (lf 5973352481) (lf 3342667)) (node (lf 15637881001) (lf 58829979607051) (lf 15906726115) (lf 3277173)))) (node (node (node (node (lf 1543626759) (lf 3473791) (lf 1543626759) (lf 1543626759)) (lf 6862972516324592599178) (lf 7315497035) (lf 139104127393965)) (node (node (lf 26940249612303) (lf 14630469667) (lf 26940249612303) (lf 26940249612303)) (lf 133603213631667) (lf 133605361344659) (lf 136904835801273)) (node (node (lf 12550643867) (lf 128656685744206) (lf 12550643867) (lf 12550643867)) (lf 1414163272303001642) (lf 12765570287955625000986) (lf 3408175)) (node (lf 1859747) (lf 56630151028807) (lf 1876195) (lf 3473755))) (node (node (node (lf 92919001325703) (lf 126453501706256) (lf 92919001325703) (lf 92919001325703)) (lf 15906218155) (lf 1695823) (lf 202317119488048)) (node (node (lf 3422740499) (lf 11677491246) (lf 3422740499) (lf 3422740499)) (lf 16443154611) (lf 14832836821) (lf 139104127525053)) (node (node (lf 51131384569869) (lf 133055537627226) (lf 51131384569869) (lf 51131384569869)) (lf 4094124077) (lf 68725718605853) (lf 3359035)) (node (lf 30239724199943) (lf 127007486173319) (lf 15504007367) (lf 3408231))) (node (node (node (lf 11476885643) (lf 15369175064) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 5436465229) (lf 68727597867123)) (node (node (lf 954862087250813074) (lf 12214640694) (lf 954862087250813074) (lf 954862087250813074)) (lf 101167352135846) (lf 14497276114) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 1135028616763703452) (lf 3195205)) (node (lf 1384489) (lf 15638077641) (lf 1117020816129425608) (lf 3408241))) (node (node (node (lf 9731956875) (lf 126454307012636) (lf 9731956875) (lf 9731956875)) (lf 1466419) (lf 63227757764691) (lf 139104933028021)) (node (node (lf 119309428007061) (lf 136351925076026) (lf 119309428007061) (lf 119309428007061)) (lf 101717107974297) (lf 103972048106303450790821912) (lf 3277083)) (node (lf 2214797329) (lf 581699) (lf 1585318751787155488) (lf 3457359)) (node (lf 32438747504683) (lf 129206509478091) (lf 130307900334251) (lf 3375481)))) (node (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (lf 8633913991695749628042) (lf 7315628109) (lf 1925295)) (node (node (lf 114908697059469) (lf 15435874339) (lf 114908697059469) (lf 114908697059469)) (lf 8929043885775664726162) (lf 1089990970819895442) (lf 1121530463204868280)) (node (node (lf 102814874558603) (lf 119861129461846) (lf 102814874558603) (lf 102814874558603)) (lf 103916399648939) (lf 121510733439131) (lf 3522863)) (node (lf 1482915) (lf 47834057990151) (lf 1892455) (lf 3318163))) (node (node (node (lf 900803498022609030) (lf 138548129792016) (lf 900803498022609030) (lf 900803498022609030)) (lf 1433647) (lf 12322848423588720623686) (lf 63228563054643)) (node (node (lf 5570453523) (lf 11677769774) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 16443416725) (lf 139104060407996)) (node (node (lf 103914654638235) (lf 15436914790) (lf 103914654638235) (lf 103914654638235)) (lf 68723570860085) (lf 6241755165) (lf 3506491)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 1908841) (lf 3539303))) (node (node (node (lf 1155085) (lf 136349643374616) (lf 1155085) (lf 1155085)) (lf 401455) (lf 663631) (lf 68727329415221)) (node (node (lf 30238247673863) (lf 133053121708086) (lf 30238247673863) (lf 30238247673863)) (lf 3825655861) (lf 5973401685) (lf 3547567)) (node (node (lf 10805797007) (lf 136355683172466) (lf 10805797007) (lf 10805797007)) (lf 851282596235411612) (lf 778327) (lf 3342661)) (node (lf 7046832169) (lf 8560262142083443769480) (lf 59930565173323) (lf 3506545))) (node (node (node (lf 96216999387271) (lf 138548935098396) (lf 96216999387271) (lf 96216999387271)) (lf 32439284424723) (lf 50033618214931) (lf 2039929)) (node (node (lf 972865490711117960) (lf 14630469699) (lf 972865490711117960) (lf 972865490711117960)) (lf 136901614297241) (lf 119311441666201) (lf 3195173)) (node (lf 10805813393) (lf 630857) (lf 106993846205060452603936802) (lf 3277139)) (node (lf 58827831894059) (lf 129206375243915) (lf 1062978719843958954) (lf 3506553))))) (node (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 90068884532266470469812234) (lf 1053962173398221003) (lf 68726792478765)) (node (node (lf 13892706443) (lf 12482723875) (lf 13892706443) (lf 13892706443)) (lf 92487031301390908245950482) (lf 120410953392339) (lf 1693419988130267224)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 1116994424628740248) (lf 977398781112287384) (lf 3162407)) (node (lf 319523) (lf 1876169) (lf 1089997568963535010) (lf 3424599))) (node (node (node (lf 11208351879) (lf 102264245534736) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 14832771277) (lf 7315726417)) (node (node (lf 7674638256168252850316) (lf 16241680498) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094107701) (lf 7852466261) (lf 68727329366077)) (node (node (lf 12550627467) (lf 133055269191766) (lf 12550627467) (lf 12550627467)) (lf 103366643826858) (lf 120960977551514) (lf 3408183)) (node (lf 1876141) (lf 98531217821732469624815622) (lf 1612345848116297766) (lf 3490145))) (node (node (node (lf 5033287691) (lf 100065759117336) (lf 5033287691) (lf 5033287691)) (lf 1360112928808026126) (lf 114912858300559) (lf 134706483585203)) (node (node (lf 14161240211) (lf 136351119769646) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828630) (lf 47834326425623) (lf 3195139)) (node (node (lf 121508719730843) (lf 16643981413) (lf 121508719730843) (lf 121508719730843)) (lf 8389107765) (lf 139103053766861) (lf 3408193)) (node (lf 100616656707719) (lf 7047094345) (lf 66527500754985) (lf 3457387))) (node (node (node (lf 112711552868493) (lf 102265050841116) (lf 112711552868493) (lf 112711552868493)) (lf 401449) (lf 5436416017) (lf 112434676557187076642734132)) (node (node (lf 10256777027746147745798) (lf 117660227125306) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 66524279136281) (lf 66526426882121) (lf 3244303)) (node (lf 1310862) (lf 4094107681) (lf 6241853521) (lf 3162443)) (node (lf 12416589993) (lf 58829979639883) (lf 1630362445917470762) (lf 3473779)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 1679437) (lf 139104127639757)) (node (node (lf 13892968591) (lf 13825761358) (lf 13892968591) (lf 13892968591)) (lf 133602945179827) (lf 133605361377491) (lf 136905641238745)) (node (node (lf 10404368996933625331722) (lf 13825253454) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 33539064487979) (lf 51133398212635) (lf 3244331)) (node (lf 1368227) (lf 125358554317000) (lf 860261) (lf 3211609))) (node (node (node (lf 1122313) (lf 119856431841296) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 14832738445) (lf 202317388120144)) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (lf 12416622771) (lf 14832804051) (lf 1711436585662906428)) (node (node (lf 120409073868939) (lf 15369715802) (lf 120409073868939) (lf 120409073868939)) (lf 102816283967642) (lf 6241869901) (lf 3522871)) (node (lf 30239724216359) (lf 118210990497927) (lf 128108608643271) (lf 3309923))) (node (node (node (lf 10403045515) (lf 117657945423896) (lf 10403045515) (lf 10403045515)) (lf 11745452199) (lf 13893165199) (lf 134156727763122)) (node (node (lf 86321931657363) (lf 113261912113206) (lf 86321931657363) (lf 86321931657363)) (lf 101167352135846) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 121506572181645) (lf 128658296356966) (lf 121506572181645) (lf 121506572181645)) (lf 95509714816837451367415836) (lf 139103053652125) (lf 3522881)) (node (lf 127005875298439) (lf 15638012103) (lf 136904835915977) (lf 3342701))) (node (node (node (lf 43433863536651) (lf 119857237147676) (lf 43433863536651) (lf 43433863536651)) (lf 97318457409704) (lf 114912656949392) (lf 139104664576213)) (node (node (lf 48932092846089) (lf 126456320278586) (lf 48932092846089) (lf 48932092846089)) (lf 8120639529) (lf 8120901705) (lf 3277077)) (node (lf 2214830097) (lf 175925887434784) (lf 1585318752055656528) (lf 3359055)) (node (lf 15637749897) (lf 99739700883462732043010058) (lf 15906726091) (lf 3309941)))) (node (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (lf 8633913991695816810658) (lf 6241787981) (lf 1067481769849749676)) (node (node (lf 82209907429036952849072140) (lf 14631067738) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133602945163411) (lf 1089990970954121427) (lf 136905574121688)) (node (node (lf 14698127515) (lf 133054732320846) (lf 14698127515) (lf 14698127515)) (lf 1414163272303001626) (lf 12765570287955624935450) (lf 3440943)) (node (lf 10773348927599370633250) (lf 56630687899719) (lf 1908965) (lf 3490139))) (node (node (node (lf 110511187370119) (lf 128652524994576) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 44535523139655) (lf 1990771)) (node (node (lf 5570224147) (lf 113261375242286) (lf 5570224147) (lf 5570224147)) (lf 12685090997) (lf 16443449557) (lf 139104597410012)) (node (node (lf 85837127663781805736280084) (lf 136354072559706) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094124061) (lf 8389369941) (lf 3391803)) (node (lf 56628540203047) (lf 127008023044231) (lf 15504007335) (lf 3424615))) (node (node (node (lf 13624369291) (lf 126454038577176) (lf 13624369291) (lf 13624369291)) (lf 3288719405) (lf 5436465229) (lf 66528306159701)) (node (node (lf 954862087519248530) (lf 15369420854) (lf 954862087519248530) (lf 954862087519248530)) (lf 12349530278) (lf 14497276102) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 133056611369066) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 1135028616763637916) (lf 3227973)) (node (lf 3288670247) (lf 15638143177) (lf 1049465172316979368) (lf 3441009))) (node (node (node (lf 96216999387275) (lf 128653330300956) (lf 96216999387275) (lf 96216999387275)) (lf 32439284441139) (lf 47834460741651) (lf 9150688575524852891828)) (node (node (lf 119309428072601) (lf 138550948364346) (lf 119309428072601) (lf 119309428072601)) (lf 136901614297269) (lf 136903762043093) (lf 3490077)) (node (lf 270361) (lf 614467) (lf 1585317652275527712) (lf 3490127)) (node (lf 58827026571307) (lf 113813212455051) (lf 130307900137643) (lf 3408249)))) (node (node (node (node (lf 4765048839) (lf 9663963152) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 14027432139) (lf 1892559)) (node (node (lf 114909770817673) (lf 15436374118) (lf 114909770817673) (lf 114909770817673)) (lf 8929061900174174208146) (lf 5973385299) (lf 136904768684216)) (node (node (lf 120407060603019) (lf 14362124374) (lf 120407060603019) (lf 120407060603019)) (lf 103916399648923) (lf 121510733373595) (lf 3162419)) (node (lf 1417385) (lf 56630151012359) (lf 57731273482279) (lf 3375457))) (node (node (node (lf 900812294115631238) (lf 85772107743256) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189349415) (lf 12322848423588720623630) (lf 1666395641519816786)) (node (node (lf 10403094675) (lf 15369355310) (lf 10403094675) (lf 10403094675)) (lf 16443154581) (lf 1761367) (lf 1139544861982818492)) (node (node (lf 121506840682651) (lf 15704342629) (lf 121506840682651) (lf 121506840682651)) (lf 33539064438813) (lf 8389369885) (lf 3522875)) (node (lf 88859811084653856798556166) (lf 5436416071) (lf 8121032807) (lf 3309929))) (node (node (node (lf 9887797121270329483274) (lf 138548666662936) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3288719377) (lf 5436465169) (lf 68727597867093)) (node (node (lf 47832447000599) (lf 136351656640566) (lf 47832447000599) (lf 47832447000599)) (lf 3825655849) (lf 66526426882133) (lf 3383707)) (node (node (lf 10738679950) (lf 138554706460786) (lf 10738679950) (lf 10738679950)) (lf 1135011022429913244) (lf 778319) (lf 3162439)) (node (lf 7046897705) (lf 1663051) (lf 59930565173291) (lf 3539313))) (node (node (node (lf 113809185431687) (lf 11677319203) (lf 113809185431687) (lf 113809185431687)) (lf 63225878470707) (lf 63227757748243) (lf 66528306077785)) (node (node (lf 972878685320454292) (lf 1876035) (lf 972878685320454292) (lf 972878685320454292)) (lf 136901614280857) (lf 136903762043033) (lf 3227941)) (node (lf 10805780625) (lf 696397) (lf 106994141352965631956762658) (lf 3293523)) (node (lf 58827026554891) (lf 129207314800843) (lf 1941613) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18324b1c48f09a5 0x97441149658b22 0x157c21e496784d2 0x16924b5c45d12d3) (w 0x169a4b6c37506f6 0xe3a4b7c187031a 0x203c3d9497187a6 0x25d63fd871692e7)) (q (w 0x16fc4bbc4f310ad 0x25ee407874492f3 0x254a3a7c6dd0e9d 0x1fec3fc497792ee) (w 0x1f5a4bfc74912fb 0x260631a87f90ff6 0x1c4a4c1c4fd071d 0x1fec3d14985901e))) (q (q (w 0x261e2ba87f98ff2 0x1b024c4c5bf0d0d 0x263636d898b902e 0x263e36f880d0d81) (w 0x203c3fa49918fea 0x1e7c407880c9327 0x265e2ba89958d82 0x20d24ccc80f0e69)) (q (w 0x1e74381499b88d2 0xe044cec1970eb6 0x26864c8868a933f 0x16ac4d1c6d90f71) (w 0x269e0f082d2934b 0x1c4a4d4c9911311 0x264c392471392f6 0x26b61ff85229357)))) (q (q (q (w 0x148a4d7c2db05a5 0x203c3e949b1891e 0x18d44dac80d1367 0xe3a4dbc5bf0d82) (w 0x14924dcc46b08da 0x4a429349bb824a 0x1fcc3e649bd8802 0x65c30686ff137f)) (q (w 0x18344df87569383 0x1ea4375460d8702 0x26fe0db82408dd7 0x9a423489811311) (w 0xa5419349818b7e 0x271612e83729387 0x271e36086dd1031 0x15d24e4c55d0d81))) (q (q (w 0x24724e5c46902ea 0x90a4e6c55b0aba 0x1a1431a49cf83fa 0x1f4c1b9857513a3) (w 0x424e9c7450f3e 0x1c7a4eac1930532 0x65c14386fb0ffe 0x275e17182c48e3f)) (q (w 0x19ea4ecc33906d9 0xcf435649db8576 0xf4c26b49dd8cc2 0x26cc3d943cb8796) (w 0xabc14d49df8c5e 0x8c411a86b893c3 0x27964cc874493c7 0x193a4f3c4ff0d3d))))) (q (q (q (q (w 0x201c3d049e98cd2 0x23c0b249eb900a 0x27be449801093db 0x27c6458808f119d) (w 0x3f24f9c6df1005 0x1ea43d349f589fa 0x15cc4fcc74d13ef 0x27f63ed877493f7)) (q (w 0x1c6c3bbc7a90eed 0x280636b872893ff 0xdc440288070e8d 0x281640787909407) (w 0x1b6c39e4a078f3e 0x282e40387369413 0x42504ca090f2d 0x27ec1b84897912e))) (q (q (w 0x283e4578010941b 0x44c444c8890021 0x1f443804a118222 0x33606681970dde) (w 0x1cba377c8130d81 0xfcc29349c7938e 0x13e44c14a138a8e 0x22ec047890c9307)) (q (w 0x158c2b2891c942b 0x225c043890c942f 0x286e36c87189433 0x4250ec74b048a) (w 0x1574449890b010e 0x157445c4a1f8abe 0x49409480109443 0x28962ad892e9447)))) (q (q (q (w 0x1c92513c55b1271 0xb243a28725901e 0x1b6e36d872c9453 0x28ae2cc859b0d6d) (w 0x1e0a516c7fb0f0d 0x1b743ef4a2f901e 0x22140084a318c6a 0x28d63ed88149467)) (q (w 0x91438cc6c10e32 0x28e636e871c946f 0x24a251dca2d0ee5 0xb6251ec8d105c6) (w 0x151c1c74a3f839a 0x234427188de9483 0x2916517879e9487 0x1bf2523c8071009))) (q (q (w 0x1cc60cb87311002 0x592524c2fd05a5 0x49c0084a4b810e 0xa243668720949b) (w 0x224c0d542898e02 0x1d4c1c046cd9242 0x16642cd86b8949f 0x253445781aa94a3)) (q (w 0x65c3698704915f 0xe04154899c8da7 0x267604281648e0b 0x1a6a529c12302c5) (w 0x224c5264a558cd2 0x29362cd864c9127 0x1541934a578b2a 0x1441974a598652)))))) (q (q (q (q (q (w 0x29762ad889694b7 0x232c4428a530021 0x297e4fc8370910b 0x239a530c12b02d1) (w 0x124426a4a638aba 0x63c0c982d894cb 0x49c091889694cf 0x2140b44a698256)) (q (w 0x5a2536c12714d7 0x3140084a6f811e 0x29ce4f5857694e3 0x58a53ac6690c99) (w 0x15742b94a77824a 0x29ee407876e94f3 0x201c3c94a7d8f3e 0x29fe33486968f27))) (q (q (w 0x148a4bac9750e51 0x11ec4984a818802 0xcdc43e4a8392a2 0x25ec4064a858672) (w 0xd344bdc6c106e2 0x23bc19b8874950f 0x21e419b88f29513 0x218c1a688c89517)) (q (w 0x21dc1a6895a951b 0x2a462df85a8951f 0x1cc64a3873105e5 0x42549c8810021) (w 0x223c0084a6794ce 0xace15980d6911f 0x2a562ca859b0c95 0x205a0e9c18f03a5)))) (q (q (q (w 0x166c34c4a978f52 0xa4c1694a998b2e 0x2a7636c87d89537 0x2a7e45c84e3118d) (w 0x11be1c2838908dd 0x1f0a550c6550d15 0x7f418c47c3901e 0x6841834aa38686)) (q (w 0x96c1b943078612 0x96c50e83728613 0xf7c2388528943b 0x1f963fd87e4954b) (w 0x203c3f04aa78e72 0x2aae0bd81629553 0x2ab60cf81a50609 0x149429484210815))) (q (q (w 0x2ac61498328955f 0x20ba559c1e103a1 0x285404181b7143a 0x1ac2af855b121a) (w 0x234c0db8930942b 0x1f8c4038726956b 0x1f864f987e0956f 0x1a324f9c11102c5)) (q (w 0xadc1944ab98fea 0x1d141b74abb855e 0x2afe4f28316957b 0x25d41624ac186de) (w 0x25d613f81fd048e 0x1bec561c7ff0d85 0x7fc562c1970006 0x195c34541f783ee))))) (q (q (q (q (w 0x23940418826958f 0x29a403d882e9593 0x13cc3454acb8256 0x2b3e40387e2959b) (w 0x1fd24d5c9ab0589 0xf6401f4ad19552 0x2b56171895895a7 0x1c4e121871306e1)) (q (w 0xb3a56bc25b0672 0xa56cc1ad04ea 0x1ed2361c6c50d86 0x291c3ea46c59416) (w 0x2b6e32a86428f6b 0x1c5256eca1b0481 0x2b8639b8adf900e 0x1562571c14d0ab1))) (q (q (w 0xb8c42e4ae5895e 0x279418c4ae785c2 0x2ba619c836f13cb 0x231a0e8c18f03a1) (w 0x22c2575c8f503fa 0x157c48b4aed85c6 0x2bc62af88ce95df 0x246a579c55f1231)) (q (w 0x4ac2924af58abe 0x156c2af890c95ef 0x2bee13f831a95f3 0x1cfa57ec1b7048d) (w 0x195435746dd8dba 0xb9e1738acc8e7f 0x161a566c1b70b55 0x200a2c3c1950b2a)))) (q (q (q (w 0x2340b34aff9332 0x2c0e36c872a9603 0x190a582c59f0589 0x242a55bc2c5156e) (w 0x27341ff8b078aba 0xb8c1b94b098abe 0x2ae62df8ab89617 0x2c36234825f0c69)) (q (w 0x1dba587c5bf0d19 0x1d2a4d9c6351366 0x194c35b4b118db2 0x2b0619b8ac09627) (w 0x1aea588cb110fb1 0x2b0258ac6530662 0x150c5204b1784fe 0x2c1a58cc5231483))) (q (q (w 0x12dc33b4b078abe 0x25d60db89749637 0x2c4a3f1cadf0fc5 0xcaa56fc63f0bfe) (w 0x4b42924b138a3a 0x2c7e3ed87c6963b 0x16ac1628b030f71 0x1adc15e86769607)) (q (w 0x1b1457d4b218d7a 0x6dc0fe8b238b56 0x9fc18b4b258af6 0x2ca60fe85e8964f) (w 0x223a3e2c8070f89 0x1cdc18c4b2b8abe 0x1af2596c6d50662 0x1b7418a4b2f8bfe))))))) (q (q (q (q (q (q (w 0x1b5c39482c49663 0x1ca62af88e48daf 0x10d4046855b1431 0x6dc1624a1995f2) (w 0x2cd62ad88e89667 0x24c259bc1250246 0x156c4994b398ab6 0x2cf62af89129677)) (q (w 0x1dea59fc2e315e5 0x1ffc3b3477b8ffe 0xe041f787530ecf 0x2d0e32a891a9683) (w 0x2d16046808f1525 0x1f4a5a3c6010d61 0xf341dc4b49945e 0x2d3626c84d51697))) (q (q (w 0x18ca5a7c48f0a51 0x1fec3db4b518c02 0x269e4d381d296a7 0xe3a5aac02b09b1) (w 0xac2284b57896a 0xac26b4b59804e 0x1f8e3f1864496b7 0x1dba5aec3cd09a9)) (q (w 0x108429249939326 0x2d86092816896bf 0xb625b1c3b309b1 0x67c1854b6584ea) (w 0x1a2c568864296cf 0x18642c34ad18caa 0x19e25b5c5fd16d3 0x2db634b869f0576)))) (q (q (q (w 0x18c4120859f0bcd 0x1b643e987150f8e 0x1cdc39d86df0daa 0xd0c30083190e6a) (w 0xac41ae46d583fa 0x9cc0cf82708db3 0x9ce56f85e484e3 0x1a7a39ac6530d2d)) (q (w 0x2b7e16d87c78b7a 0x1a5c34d81ed0bad 0x1c76518871c96df 0x314518c9a705b1) (w 0x425b9c16316e3 0x200c35848439086 0x2b0c3a946df8dbe 0x16123a9c3810006))) (q (q (w 0x2b12561c6210c3a 0x19ea5bac27704fa 0x425bbc6b3057a 0x166c5b641998332) (w 0x1d40b24b798d2e 0x2df62bc864c96f7 0x242a5bfc29505b1 0x285e50b890d0ac2)) (q (w 0xcba5c0c5bd0d31 0xcc435e4b83852a 0x2e1e25b86b6970b 0x2e2645b85651171) (w 0x2e2e48e810910d9 0x2e3645c85611175 0x24522c2c5950b09 0x157c45b4b8f8abe))))) (q (q (q (q (w 0x297e52f85709723 0x15562aa83890aad 0x1ada2abc4690ae9 0x1ea43ee4b938c8e) (w 0x2e5e24784d4972b 0x2e662a383f90a4d 0x192a5cdc98309ad 0x2afc1b84b9d8972)) (q (w 0x174c27d8696957f 0x1a5c0f6869a973f 0x2d765ae84d89743 0x65a5d1c6bb1191) (w 0x10bc05242898512 0x2d7c2944ba5884e 0x2e9e14a865096bf 0x2682146c28d05a5))) (q (q (w 0x26542b84ba98caa 0x2eb63c988109757 0x1d4a5d7c6c10a26 0x102a5d8c3e107d2) (w 0x2ece292852300ae 0x19da5dac34d06dd 0x19125dbc2b50c8e 0x1e425dcc5eb0626)) (q (w 0x179236fc5130dbe 0x29142ba4bbb8c02 0x11cc3a94bbd899a 0x170c0de4bbf88fa) (w 0xc9a5e0c5ab0b4a 0x1a325e1c2b5057a 0x261e2df84f3130e 0x2f161c784870811)))) (q (q (q (w 0x2f1e23a8279133d 0x145a5e4c3b109b1 0x20443604bcb8a62 0x14545038570979b) (w 0x26364c68796940f 0x20c5e7c17f02cd 0x2e565ca87a697a3 0x170c5e9c2670c61)) (q (w 0x1d6c3ce8703032e 0x129c156834b0702 0x1f4c40186ab0d62 0x2f5e14a864c97ab) (w 0x2f661a382ab06dd 0x2f6e2b983690d61 0xd1c5eccbd90d59 0x1704232862e97bb))) (q (q (w 0x5f408a816497bf 0x172c5e94be18106 0x2f8e08b816497a7 0x271c1634be582fa) (w 0x1d40bf815e97cf 0x15d453e843c82bf 0x1b6e36d878a97d3 0x5e44114beb858e)) (q (w 0x2fbe40a86c097db 0xcaa5f8c7750fb6 0x11743174bf38662 0x2fde0b9886297eb) (w 0x15d25fcc2131705 0x13cc2b84bfb88b2 0x1e7c22e857497fb 0x2ffe360880d101e)))))) (q (q (q (q (q (w 0x1692600c52b1755 0x1e2a601c7af0b02 0x2eaa54bc6c1152e 0xd5c4314c058a7e) (w 0x301e29885331192 0x21125d1c5311746 0x201c5e64c0981fe 0x1aac606c8051817)) (q (w 0x71c17c82d6981f 0x304e2988baa9823 0x20425d1c52b1745 0xe02408c805100e) (w 0x5ac604475d8eba 0x15c426682db01d6 0x1fdc3d087850d16 0x14c43558805100e))) (q (q (w 0x12dc33784bd1192 0x194c4d440eb8ca6 0x1b0451a87b88f0b 0x5a23dcc5bf0b4a) (w 0x277c2d24a35810e 0x30260bb8bfe93bf 0x13e44228c158ac6 0x2ef260bc4d309b6)) (q (w 0x58a60cc0df02ee 0x2f6c3194c1b82d6 0x30762f6864a97b7 0x11744ef4c1f8cd6) (w 0x1ea43c54c218b7e 0x1b0440886b08f17 0x192c2bc8c209023 0x17fc2b1839b01d6)))) (q (q (q (w 0x308e10989d49843 0x231c45c8a9f1841 0x22dc1dc8c17183e 0x305e46088bb0c36) (w 0x1b0418d86dd1031 0xc5c57f86b0983f 0x22045114c258686 0x305e60b8529184f)) (q (w 0x3ac2d084c70595 0xa5c34385131162 0x443fb87270f22 0x200c2018807101e) (w 0x308435588b7100a 0xf7c2ff88810a62 0x231c32882750ca6 0x192c33788c90cd6))) (q (q (w 0x2a7c45d88c10be6 0x17cc325866b171a 0x29c429244039172 0x12e426a8403080a) (w 0x22043258651096e 0x2ed2201cc170be6 0x5ac0b245a18e9e 0x1cbe3a8872e8f23)) (q (w 0x22da3fbc16b02cd 0x13e44228b63182a 0x201626a84db09aa 0x3084403c61b116d) (w 0x29c6460866b118e 0x307260ac1771755 0x100c40288b914e2 0x22fc5b74a719176))))) (q (q (q (q (w 0x100c4028a9f0cd6 0x100e45d8a7109b6 0x1e9c3d488090d61 0x148c25c8c1c900b) (w 0x2a7c3c24a718806 0x2e24460866b118e 0xffc32584b709aa 0x100e2018a710be6)) (q (w 0x17ce3178b950add 0x100a3c2c3271165 0x29c41144038c32 0x1ac04a816b04aa) (w 0x192c3298c0e812b 0x20c4114a719192 0x15bc5ef8bd4982f 0x2034407879f0fa6))) (q (q (w 0x22f443f88b50d82 0x2f5645b845d1182 0x156c2ff85ed14e1 0xe3c30788c90a62) (w 0x18ca538c8bf0806 0x16f44ef4c1d88ba 0x29c429188ba93bf 0x100c1c7842d0846)) (q (w 0x186c5ea4403917e 0x183c46485310bfe 0x2dba538c55b081e 0x29c41c784ad0962) (w 0x306a538c403117e 0x14542b98bd5820e 0x1f643ed87950f4a 0x186c45b845d0c5e)))) (q (q (q (w 0x183c46485310ab6 0x16fc20184710bfe 0x1f664608a71118e 0xe6c3178b490991) (w 0x2a7c5a4c80708ba 0x1f641c784891172 0x22fc53888c70b7e 0x230420184710bfe)) (q (w 0x25422047d98ab6 0x1f4c3b985750c66 0x1e1c40787fb0f3e 0x11742ae84c90f06) (w 0x1a7c2c089de812b 0x6ac3ce83010f5e 0x21141c0866d0eb6 0x138427284dd16de))) (q (q (w 0x11741cd809509b6 0x21fc45a861b116e 0x18dc45f88bd1102 0x100c23885ff0bb6) (w 0x45c43140959182 0x184c218809493bf 0x12341c78429081e 0x22ec24788b9117e)) (q (w 0x2d2204ac4030fb2 0x2544638a9f0b7e 0x22ec24788b90aba 0x100c23885ff0fb2) (w 0x2a5c26440959182 0x1f664da86c08807 0xe024dac5bf0b49 0x186404a47578eae)))))))) (q (q (q (q (q (q (q (w 0x1cde6058736812b 0xaf41944a718632 0x302e4ca856e9693 0x302a610c55b0a62) (w 0x232433486b70a56 0x136c2ad80951842 0x186c45b845d09aa 0x30a633486b69843)) (q (w 0x30ae431816d1755 0x1ea440b8b910d81 0x117426d856f0f4e 0x186c45b8b9109aa) (w 0x22ec1fc85230a56 0x205e45f838f1842 0x2efc5d880e1099d 0x1ebc2c085ab0376))) (q (q (w 0xfa41c0875b0f3a 0x15bc4b584e109ba 0x1e7c3c387b70eea 0x205440787fb0fb6) (w 0xe6c2ae880d1026 0x1e1e45b86c108ba 0x22f443f88b50c36 0x22fc1c7840f0bb6)) (q (w 0x22e42ae88b11182 0xc40514c218a62 0x21144118a23185b 0x13940b5817100d6) (w 0x1dd42b78a790882 0x205440787db0f3e 0x1b042ae8881101a 0x186c45b839b08ba)))) (q (q (q (w 0x1524217842710c6 0x2d7c1fc85230a56 0xe3c2ae8c211176 0x18dc46088b9117e) (w 0x2e343c34a23902e 0x14ac520861b1176 0x22c451188c91852 0x18dc45e887f116a)) (q (w 0x22fc1c7840f0bb6 0x230404a88171172 0x2f0400b85aa8f0f 0x1e743d787090b02) (w 0x138426e83810eb6 0x1edc3ba856f0882 0x203c3fd87db0f3e 0x22d44068813102a))) (q (q (w 0xe6c2ae88bd10fe 0x1e74601470988ba 0xc5df86cf0b82 0x13341f4847d002a) (w 0x1e0c4b584410992 0x1ea440787bb0ede 0x15742b787a70f3e 0x175a3bac45d0736)) (q (w 0x1c24360478383ca 0x176c31b861b116e 0x157416088c1081e 0x22e23edc5311172) (w 0x186c45b87091392 0x22ec1fc85230a56 0x103c2ed86370fb6 0x205c45c88bf071e))))) (q (q (q (q (w 0x1c263c382c11182 0x186c45d8775116d 0x2dbc2958a4109b6 0x1c2446486691852) (w 0x18dc45e887f116a 0xe3c20788c10bb6 0x25440b88b9117e 0x1334522856e8e13)) (q (w 0x1d6e3ad83808f0f 0x1c0c2d2879d072a 0x76c32581970af2 0x18d4329865f0cc2) (w 0x1eec3ee89890d1a 0x182c3d387a90ffa 0x11742df85f30ade 0x1eee1fc85228f4f))) (q (q (w 0x1e9c29585311176 0x22dc5c884d509b6 0x22f443f88b50c36 0x22fc1c7840f1182) (w 0x192a3edc709118e 0x169432987fd8af2 0x1fec3fa87b71312 0x16fc4068813101e)) (q (w 0x194415a867a8f6f 0x1e9c40347fb8c96 0x21fc45a8a9f0a62 0x2304463840f117a) (w 0x1c241c788b90ac2 0x1e9a406c7db117e 0x186c45b8b89153e 0x22ec1fc85230a56)))) (q (q (q (w 0x21fc45a87db101a 0xe3c20788c1117a 0x1f6e38488c7117e 0x156c46087b70d81) (w 0x1edc1c884d88f6f 0x1c2446384d509b6 0x204e1fc8b18901b 0x186c45b839b0f6d)) (q (w 0x22ec46388c1153e 0x22fc46488131172 0x232440988bb101a 0x1c2445f838f0fb6) (w 0x1f6e115860c8e13 0x136c27f8c151089 0x204e0bc8c16901b 0x59c088807b0021))) (q (q (w 0x58c43188230226 0x22040b5817302f2 0x205e27b84d4902b 0xf84407876f12d5) (w 0x14c42b787750f3e 0x136c25a8c291192 0x22dc5b7839b08ba 0x22f443f88b50c36)) (q (w 0x2542ed8637117e 0x1a6a3b7c66b1182 0x1ea43cb48818a02 0x142c5c6876e8f2f) (w 0x1dbe38488171172 0x17e45b784b50a45 0x192c45f876f1176 0x1dd23b7c7090cd6)))))) (q (q (q (q (q (w 0xe6c07585310c12 0x22e454f861b116e 0x22f443f88b509aa 0x1dbc46385db0c6e) (w 0x19bc46484b71182 0x1ee446040eb8e12 0x1ee64d488c08eeb 0xe6c4b589931311)) (q (w 0x22dc26a88b9153e 0x22ec29183df07fe 0x23043b788c701d6 0x1c2425c84b70ca6) (w 0x2e344d68b8881d7 0x12dc25c80eb09aa 0x18242f940eb8e12 0x16fc45d85310f4e))) (q (q (w 0x22d42fc852308ba 0x186c45b88bd10fe 0x192c460876f118e 0x12d435b88c909b6) (w 0x1c2604a80eb0e12 0xe6c4638a9f0f6d 0x230430d88b71172 0x2a7c22e856e8f4f)) (q (w 0x1e9c45d85230a56 0x16943d9880f0f3e 0x135445c85bf0736 0x230430d85f9116e) (w 0x192c2bc876f118e 0xc5a075c70901d6 0x186c5c847098e6e 0x1adc46440eb81d6)))) (q (q (q (w 0x15ca39bc52b0a62 0x2eb428a476f932a 0xe6c21e47a78d82 0x1ede1cd896a8f67) (w 0x3aa407caff0d5d 0x41c0b140eb8c32 0x264e0278166902f 0x2440b4499582c6)) (q (w 0x288e1c884409393 0xaca522c2e106e5 0x6542c242b38182 0xa7e0c9829e8b0b) (w 0x19e233bc59b0ced 0x6542c446798b36 0xa760c9829c8b13 0x85a10ac1910429))) (q (q (w 0x64410d42178322 0x8660c882188437 0x276a14dc1930535 0x166c33d49db8b36) (w 0x8760c8821c8cf7 0x175230bc5990c2d 0x165c2eb45d58b2e 0x17662cb85d88baf)) (q (w 0x2d124f0c19313c1 0x63c5594b19810e 0x2c6e2cd8b1a9567 0x2eda561c1951585) (w 0x12e45bb4b458b36 0x8160c4820496ef 0xe9a332c5930cc9 0xddc1f843a786ea))))) (q (q (q (q (w 0xfbe1bb83ee87e3 0x1732103c189040d 0x164c33345cd8b1e 0x198e2c986628ccf) (w 0xa12143c18b050d 0x61c0de42858316 0x12161bc8484837b 0x80a241c3790905)) (q (w 0x61c0e042038312 0x6fe0c381be8383 0xe8a1d2c3750749 0x6342bf43a386ea) (w 0x15f60c6857c8aff 0x2f2a2c0c18d0b01 0x62c38f4b898ab6 0x1cc645487308e3f))) (q (q (w 0x2ef20fbc18903ed 0xddc5d84b8d8aba 0x2ec62af8be8975b 0x2efa5dbc55b1825) (w 0x15743c34bbd86f2 0x281e2ad8a068f0f 0x2f1a5dfc4e51831 0x1b3c0014bc186f2)) (q (w 0x1b4636880028d9f 0xa363c6c70005 0x1b2c00146c98d92 0x1b2e37d81968007) (w 0x65a37dc6fd032d 0x1c040cb46fd8dfe 0x65e38181968dff 0xe02380c7550701)))) (q (q (q (w 0x206436043818eb2 0x1bde3d486f68d83 0x1be2376c7510dd9 0x1ffc3d646f98ea2) (w 0x1d463ff875e8e07 0x1bc2371c7ff0dc5 0x1ffc38346f18ffe 0x1c2e3ff870a8e0f)) (q (w 0x1b1a386c8010e19 0x200437d46c79002 0x1c0640087008df7 0x1bf2364c7f30d91) (w 0x1fcc3ab46fd8fe6 0xe3e880028eab 0xe0237fc7d10dfd 0x1e7437443818fa2))) (q (q (w 0x1bce3ce86f28dd3 0x1daa3abc79d0ec5 0x1e743bf47598f3a 0x1b3e3ce86ce8ebf) (w 0x1cca3adc79d0eb5 0x1d0c36847338e86 0x63e0c780108da3 0x420cec19d0021)) (q (w 0x6140084195832a 0x6460c88010830b 0x420c9c1930021 0x222c008419b8336) (w 0x1d8e44d80108e87 0x423b5c89f0021 0x2184008477f914e 0x1ea645580108f3b))))))) (q (q (q (q (q (q (w 0x423d6c8a30021 0x240d540119042 0x3600681aa8013 0x15fa007c00f0355) (w 0xdec2be41ab86f6 0x15fe1bd85808afb 0x15f20d5c58d0355 0x16342bf457d8b1a)) (q (w 0x16062ca85888aff 0x2d122c4c5951585 0x166c5bb47d18962 0x1ffe0c58bc08fe7) (w 0x137e27384df0eb5 0x1a22273c3e70f65 0x1fd431886ad06ca 0x2f344c78a9d148e))) (q (q (w 0x240c947b397de 0xcdc1b74801801a 0x1264064864c9033 0x21861e2899e9043) (w 0x17162e285c7133d 0x28c22e3c0550431 0x8c410c488b800e 0x227e19783291137)) (q (w 0x1d12451c00b018e 0x1f6431948a7931e 0x2b0e58886329157 0x149a5a2c1ad05ad) (w 0x12bc5ce4b7787f6 0x19342588650973b 0x2f1e13486329783 0x2fba5e5c61f116d)))) (q (q (q (w 0x2fa64618bbb163e 0x1aec601c2370c2d 0x305e08a83289827 0x18ba60cc34b0da5) (w 0x11c43fe47d98fb2 0x308645383728ffb 0x862617c5790ca1 0x2fc421f4a5994b2)) (q (w 0x30c6028821897e3 0x1b4a561cac306e1 0x1ed43564c3383ba 0xdcc4bf868c986b) (w 0x3c0048a9292ff 0x11c43274c37801a 0x171a61dc2751873 0x171e19483270c2a))) (q (q (w 0x30ba61ec0070261 0x267a617c27508e2 0x9d45be4c3f83f2 0x230c300881096fb) (w 0x1ac457f83189023 0x310e14b82d29883 0xfba455c6011155 0x124c26c4c45809a)) (q (w 0x31261db84d8988f 0xdba625c3910879 0x30343574c4d8e9e 0x18041f386de989f) (w 0x3146453836e8dbf 0x25ea629c63b0d5d 0xd5c35d4c558662 0x143462584d298af))))) (q (q (q (q (w 0x37c2654c4b88e2 0x1adc2ff862e98b3 0x3176329863e98b7 0x59a62fc75b0f7d) (w 0x4ac2934c6180f6 0x319624384d498c7 0x319e3058609133d 0x1ada634c6010c5d)) (q (w 0x31b63398c6b9826 0x1a6a637c47109a9 0x2ed435782db0ca6 0x31ce19c897a98e3) (w 0x31d61b98b110c69 0x19da445c0c91115 0xa426c4677857a 0x2ebe1f38bae98ef))) (q (q (w 0x19de35b86770d79 0x10fa63cc6191185 0x259c1f380a700d6 0x10a431988c304aa) (w 0x1cdc2ff84310c1e 0x1ddc4fb87d30ade 0x29e22e898b131e 0xe4439bc47109a5)) (q (w 0x30da63ec51318f7 0x301c35e4c37917e 0x10dc2b74c078a56 0x1e4c4fb84c90a26) (w 0x1bbc5e6898b145a 0x31fe00c83a6886f 0x1174640c43f12d6 0x32164fb856e9907)))) (q (q (q (w 0x10da643c45d1815 0x1b443b24c8988f6 0x320c24080430032 0x144c28b896b087e) (w 0x31bc31f476588ba 0x15342a7838e9907 0x323603581609917 0x1174647c8150ae5)) (q (w 0x324e1c884d69923 0xf9c63c4c958eea 0x2e1e25a8b86992f 0x31fa5dccbb90a31) (w 0x1c0421f843d0ec2 0xdba63fc4ef0ace 0x18043554c9982ee 0x1ec0888a929937))) (q (q (w 0x208c0b38163009e 0xdba64ec57502f2 0x196417586430546 0x274c1318267032e) (w 0x13bc2b48c4b0eb6 0x218c64e84db153e 0x3244297852d0a66 0x27dc3bb898f08ba)) (q (w 0x1f94360874f1316 0x22d443f88c70dde 0x259c4e94c4b917a 0x13cc43188450302) (w 0x5ac2b985750a66 0x31f663e896a993b 0x27dc4c78c9d1895 0x312e463845d1316)))))) (q (q (q (q (q (w 0x15cc22f817f1045 0x11c428a4c9d82d6 0x324264fc4d5020e 0x135a648c98b13ee) (w 0x20545d54ca1876e 0x145c02184429947 0x16ac00d8bad0d86 0x293c3d7857f099a)) (q (w 0x27dc2b784550eb6 0x28b45a987930eee 0x11f43778bcd1316 0x23041cd843708e6) (w 0x133400a8442994b 0xe6c0d5439d873a 0x31fa653c4430bd6 0x18bc2df88c1192e))) (q (q (w 0x262c5f78777153a 0x22d445e856709c6 0x32a62ff852d0a5e 0xa1a655c17b02c1) (w 0x88418c83150216 0xdc417582e3032e 0x1b043a786dd06de 0xd644598c3703aa)) (q (w 0x1af4603833106b6 0x218c295887f1952 0x15a429888c90a66 0xe04390875b1896) (w 0x22d445e88c709de 0xa1e648852d0a5e 0x1c8634682ab0cc9 0x262c4fb88150ae9)))) (q (q (q (w 0xa1e143881588ba 0x19be33784890c95 0x25aa390c7210d0d 0x1932625c4c90a1a) (w 0x104c21e4ca98ce2 0x543684cad882e 0x32be220843d008e 0x1212658c2ef032d)) (q (w 0x32ce26484cd016e 0x1324266847f195d 0x1e643cd87550726 0x32bc3c0479b8a82) (w 0x132426680b7090a 0x32d6211840a890b 0x32de22c83930909 0x11c465cc1170a49))) (q (q (w 0x5ac0358be29977 0x3ac1de8380997b 0x132465984710efa 0x1df646288b5117a) (w 0x32ce31786a50d0d 0x2ea265fc6191181 0x27741014cc186d6 0x179c1f58221032e)) (q (w 0x18cc66081ab17d2 0x22f465f88c30c02 0x2f3452387c510fe 0x16fc3d78bef153a) (w 0x17243aa875b0e1e 0x14ec29b8cb30b96 0x1bbc4be88b5117a 0x27dc2ba8bef153a))))) (q (q (q (q (w 0x1e6a4eec45d1316 0x21fc45a88bd02e6 0x32ce1ac8c368f37 0x104c4318cbd087d) (w 0x22ec3cd8cc18a7a 0x15d43bb86ef145a 0x1e6e22e898b13ee 0x15063aa87990a81)) (q (w 0x1e6645a88bd02e6 0x1e62661c4710c95 0x22d43cd8cb71982 0x1ddc3778a2d10fe) (w 0x11744c589f70aea 0x231c45c8a9f13ba 0x149a3ccc2871176 0xb5c57681cf184e))) (q (q (w 0x10fc1ef82db15da 0x218c3dc89a1197a 0x15d43cc85390956 0x11744c5877713ee) (w 0xa1c45d88c7153e 0x2f424147998a56 0x13523cdc6410c7e 0x148c1fc89dd9306)) (q (w 0x47c5494aed917e 0x32f629185270922 0x110421e804707e1 0x14ac2478cb89983) (w 0x32f265cc53f10c6 0x230463f83df1942 0x13ac25f88b5117a 0x330265ec52b09b6)))) (q (q (q (w 0x159c65e857b1926 0x22d445e87550ed2 0x22ec26d84ef09d6 0x1e6c29f88630a76) (w 0x1bbc4c587e50eee 0x14ec32a8a4f0ef6 0x13bc25f88b5117a 0x41d34cbd89d6)) (q (w 0x1d843b483f11982 0x13bc380875518fe 0x2e6a000c56709d6 0x42078cad0722) (w 0x22d445e88bf0bb6 0x62798845097e 0x149c26b83b7184d 0x22d445e8c7f07be))) (q (q (w 0x13ac26d84bf0a56 0xe9e460898b0eee 0x1c340cb827b0405 0x1d5c02282210c86) (w 0x11c433f85cb0ec2 0x18cc21f8c810bd2 0x10742098bb30c5e 0x446183a7081e)) (q (w 0x12fc21a887f117a 0x1bbc3f2856709de 0x262c3bb8bcd0f8a 0x231c40a8bef153a) (w 0xa1c45d852b0f32 0x18d420e87da8003 0xe9e2df82038c5e 0x231c45a88bd0bb6))))))))) (q (q (q (q (q (q (q (q (w 0x1d5e198836e8e1b 0x1e6c32986830d76 0x22d445e8a4f0ef6 0x104c2f247db8af6) (w 0x1f6c4634c7f883a 0x1f94360874f097e 0x15ec63f88c30dde 0x2a74000870d1186)) (q (w 0x23245e68bef0f8a 0xa1c3cc852b197a 0x159c2b484eb09de 0x2e5c46288c7102a) (w 0x22ec3cc881509b6 0x1b4c3e04001850e 0x1c364f58570850f 0x27e42b847998d5e))) (q (q (w 0x205611882148fb7 0x32424f5cc930b49 0x195464d40018002 0x326e20285269903) (w 0x1ec0b04cbd825e 0x218c4118117198b 0x331e0b5817302f2 0x332619783550431)) (q (w 0x332e19582b10539 0x4741954ccd865e 0x126a668c213199f 0xb4a669c527018e) (w 0xbbc4ec4cd5818a 0xe6c2644cd784ce 0x336e23884c899b3 0x228a66ec6830d5d)))) (q (q (q (w 0x98c0cb4cdf8192 0xbbc133836c99c3 0x1abc330865f18ce 0x18243174ce38d62) (w 0x339e238864299cb 0xb42674c40b0a4d 0xd5461b4ceb852a 0x268458a836e99db)) (q (w 0x2e165c2837099df 0x29e2678c6d30fe1 0x277c0b04a7993ee 0x11042b9806b0a7e) (w 0x2fbc4c589fd13ee 0x32ec43149df8736 0x2eac516853f0992 0x173265dc39b0dde))) (q (q (w 0x1a94317863303ba 0x14942be84710c7e 0x45c38187bf13be 0x218c527875b02f6) (w 0x138429f853b108a 0x15d42b984e509ba 0x262c3f28a9d13ee 0x22f422e86ef17de)) (q (w 0x176c000867d116a 0x10fa4efc8c51192 0x45c29383df191a 0x27f40b5817310c6) (w 0x277c679c45d17de 0x33d616d836e93bf 0x29e622e8a791315 0x15162a48545071d))))) (q (q (q (q (w 0x218c67bc11702c5 0x29e467cc16b02e6 0x8124efc9df0a56 0x135a387c6fd0e1e) (w 0x2f145498a79875e 0x12441fc8cfb880a 0x218c08b85250a4e 0x15cc2ba853f09b6)) (q (w 0x22fc22e898b13ee 0x2db267ec8c9086a 0xfe42028bc5079e 0x2bb42938c6509ae) (w 0x331c4228c2709fe 0x10d467e88bf02ee 0x11743b74aed8002 0x22e4576852b178b))) (q (q (w 0x147426a4c6593be 0x319464384db1836 0x277c45c8aed0a56 0x33043b38a4e93bf) (w 0x13841cd841315db 0x3196252845d0f6e 0x149c5cc849119f5 0x190a663c8bf0a4a)) (q (w 0x1da432986c90506 0x11046608b6f008e 0x11c41c883af12d6 0x135429e88b309ae) (w 0x45c00988630256 0x319445c8cc7184e 0x11742b9857509b6 0x262c3f289fd13ee)))) (q (q (q (w 0x186446086ef17de 0x21fc45a88bd117e 0x176c45d88c5086a 0x319645d8cf30002) (w 0x27dc22e81730ae5 0x152c4318cc79316 0x277c6328cfb8a56 0x317c2e649df9176)) (q (w 0xf2429b853b18bf 0x18cc2b9857503ba 0x262c54e89f70c5e 0x167422e860117de) (w 0x433e88b5117a 0x1792632c8c91186 0x1e6c1ef8cfd8d4a 0x32ec08b877b0a4e))) (q (q (w 0x14dc2b38863149e 0x22ec45a88bd0a7e 0x1f1437787e50af6 0x32ee22a8459179a) (w 0x45c67fc17d02c5 0x23245468c709a03 0x1b043a78bcd148e 0x2eac26d8d0110c6)) (q (w 0x22ec22f88231976 0x18fa546c0011192 0x149c23883df19fa 0x14fc43181170a4a) (w 0x31c4546857298e3 0x262c3f287c513ee 0x23042bd86ef179a 0x232446188bb18ca)))))) (q (q (q (q (q (w 0xd0c4028572951b 0x2a3446248058a7e 0x2a3645d8cf913be 0x149c23883df04e5) (w 0x1ac0b442738a4a 0x149c1ef843f18cb 0xabc14f4c719176 0x73c65dc2d905ae)) (q (w 0x7741e4899e99fb 0x1af42ff862f0c66 0xc5c198833f0676 0x14f467e88b104fe) (w 0x49408b88b310c6 0x31c4083812b184e 0x27dc2b98575094a 0x262c50589fd153a))) (q (q (w 0x22d445e8bcd17de 0xcee45d88c510fe 0x16ac26b839b1171 0x22c416c81ad0056) (w 0x190219fc27504fe 0x22cc19f8317162a 0x41c0958c2709b6 0x1f144fb82730aea)) (q (w 0x262c5a987e51416 0x23042bd86ef179a 0x230c462845d0676 0x22ec5468cf31176) (w 0x18045ed433b93be 0x262c5238a9d13ee 0x11744618bcd17de 0x306a19fc8c90a56)))) (q (q (q (w 0x13ec26b4a8d822e 0xb6c1b94bdb875a 0x33ce22e857298e3 0x277c19d8cfb067d) (w 0x1ac511433b9176 0xe3a19fc16909ae 0x8524efc4fb09ee 0x13742b74a2380aa)) (q (w 0x9fc4594cfb8a6e 0x140c280838e9a07 0x170c13186d29a0b 0x2f7431786330eba) (w 0x21fc45a88bd17be 0x12d4213897097bb 0x334e669852292e3 0x30da683c2b7186d))) (q (q (w 0x1a5c34f86750602 0x138442282030b7a 0x15cc2ba84a509ca 0x342635188b5117a) (w 0x317a685c33906dd 0x18cc1e48d0d83ba 0x46c2924d0f8c5e 0x344e19c83709a23)) (q (w 0x316e2de868f18b5 0x345633a82f70d31 0x135a68bc4a10eb9 0xd5435e4d19875a) (w 0xd4435d4d1b8c22 0x2efc4584d1d8cea 0x2efe18082fb108a 0x183c35e83210bf9))))) (q (q (q (q (w 0xa7268fc3f91732 0x3486193832b018a 0x30da691c5bd0c5d 0x2da468f4bbf977e) (w 0x34961ef8cd296d3 0x1db2693c62b0d61 0x1f9431f4d298da2 0x205c28a4d2b8dde)) (q (w 0x1e7c3cb8c9d1a5b 0x211423d898f1316 0xcec2988c8909ca 0x306a644c8c9118a) (w 0x1e5c22e8573193e 0x14c44c7898b0f3e 0x22e4464833b193b 0xa4c16c4c899912))) (q (q (w 0x34be17b869a993f 0x1af2698c2bd0cf1 0x32ca699c61106b6 0x30da659c6bb1742) (w 0x16f434f8d1505f6 0x34d62ff86110c5e 0x190269bc2fb0d3d 0xdbc0cb82a3160a)) (q (w 0xc04422817704c6 0x1d6c2de869f05b6 0x2f7c319862f1162 0x22d445e85ff1a6a) (w 0xc62582c1d510fe 0xfa4287870b040a 0xe544b2896b0f96 0x1a7c2de82030c5e)))) (q (q (q (w 0xdbc1b882db04c6 0x14b429788b5117a 0xe4081420388ba 0x5e442288230602) (w 0xcc4101816b02ee 0x2c1460386bd1166 0x194c33a8c3708ba 0x14cc4318d331966)) (q (w 0x176c295852f0a5a 0x1d1464480010d46 0x262c3bb898f0fa6 0x282c37787e51402) (w 0x2304462833b179a 0x1e7c64742038c32 0x80e4c7820308ba 0x19e2102ca090a29))) (q (q (w 0x22c21f4c5d70342 0x17f23e5c84501be 0xc043e54a0987be 0x5ac3ab47cb85f6) (w 0x11ec26a88b88eaf 0x230c4628baf08e2 0xd641ad8c36960b 0x14cc43186bd191f)) (q (w 0xf043b24cb38a56 0x32cc5d78c8708f6 0x11744b5862f0bfe 0x21fc45a859d0ba2) (w 0x16f464483e70002 0x1e5c3bb898f0fa6 0xcec10188c31316 0x12043684765918a))))))) (q (q (q (q (q (q (w 0x1d744598bb90402 0x22f4297852d180e 0x17fc2f5887f116a 0x1cdc5d74bb98bca) (w 0xe7c1ca88b91772 0x15ec2d283910736 0x1f943e287651182 0x1bbc5e6879716a6)) (q (w 0x230c1f388c51316 0x16f4644833b0406 0x18bc1e18d0c873f 0x17fc22e896b0c66) (w 0x167433e88b5117a 0x32cc0f085ba8ecb 0x1a7c3b2896b0722 0x21123b2c52d0a5e))) (q (q (w 0x22c417e8cb39932 0xb6c320830f04fe 0x22cc34b869f0ca6 0x17942f585ff180e) (w 0x1f143b288c10af6 0x1d143e987770fca 0x263c4c586ef179a 0x230c1f38581118a)) (q (w 0x4644833b0406 0x80c582439f873e 0x2eda101c39f0676 0x13fc422839f82ee) (w 0x14cc69988628ecb 0x306c2ba4b058a56 0x11ec28c810708ba 0x1e7c10184db1172)))) (q (q (q (w 0xcec4c58797131e 0x5dc2ba4c07918a 0x13fc422845d1913 0x136c4c7879f180e) (w 0xcec64b80010406 0x325e23d8cd8980f 0x22e427f8c091089 0x23044c5878b192e)) (q (w 0x231419d84db180e 0x325a101c2030002 0x19b4697433b952e 0xa541068326952f) (w 0x302624a8650980f 0x25464bca411851 0x18042f94095917e 0x323c43145f388ba))) (q (q (w 0x336629585330d76 0x31f653d8a0518f9 0x2fda697c5ff0d71 0x108c2914bf7991e) (w 0x151c6144d35885a 0x123c69a89de9a73 0x5cc4fb85749a77 0x117462d88630fba)) (q (w 0x1f7626d85d1191e 0xbf442284e51911 0x322614a832898b7 0x13fc42284db073d) (w 0x136c3b28000873f 0x18641de8ca48ecb 0x22d445e85db01d6 0x11c4101863710fe))))) (q (q (q (q (w 0x329a075c4db086e 0x1d6c02480430f5e 0x2e2422c8455177a 0x1e5c3e2856f073a) (w 0x2f343cf87770f16 0x230c1f3898f1316 0x22e421b847301d6 0x22d445e85310eca)) (q (w 0x136c101863710fe 0x211465c8c14873b 0x22ec26d800109fe 0x31a221bc203073a) (w 0x336c325476588ba 0x2ef646085850736 0x1ddc3c585370909 0x11741cd898b190e))) (q (q (w 0x18dc43f88b518d3 0x1864460839d09b6 0x329621b88b90406 0x329e33682910c9d) (w 0x18cc29d8cb71a19 0x1d946348c8719f6 0x1f4c3cf845d0c02 0x262c3c58777131e)) (q (w 0x22e465288c318d3 0x22f4464839d086e 0x18dc33e887f116a 0xe7626d80010406) (w 0x30a4295854f1855 0x277c27f860f108a 0xe7400084db117e 0x1e2c62544378406)))) (q (q (q (w 0x136c4c580eb0eee 0x22e430c88c10736 0xdfc66040eb886e 0x28bc65784850eda) (w 0x1e1c3cf80db14f6 0xadc5df40db8ade 0x14ac61486bb0c22 0x1864460839b01b6)) (q (w 0xf5c22e88450d32 0x3ac45d80950a06 0x22d42ed84371172 0x19a426d863710fe) (w 0x256101839d0002 0x136c2e88cd9190d 0x80c1ce80010cd2 0x3ae26d8c8681b7))) (q (q (w 0x14ac35d8757014d 0x36c34c82db01d6 0xe74000866909b6 0x18944c787450406) (w 0x421a88bf13be 0xcc465940a7812a 0x14ac66c86bb0602 0x36c34c82db01d6)) (q (w 0x80c1ce80010cd2 0x22e45de898f0e8a 0x136c4c5878b014e 0x80c1ce80010cd2) (w 0x34ec69c40a7812a 0x30ec26540db93be 0x1d143928a2f058e 0x2114458817706de)))))) (q (q (q (q (q (w 0x30dc18087cb05f6 0x1f7434c82db056e 0x30a435d8331046e 0x19a426d80eb0a56) (w 0x29c45d80db1172 0x22fc0008203073a 0x192c238840281d7 0x3ac46085850736)) (q (w 0x29c45d80db1172 0x136c1ce8669012a 0x2560008203117e 0x263c3e9876518f1) (w 0xda42b940a78b7a 0x194c357845d0c6a 0x22e404a8c9c81d7 0xf843ad439d9192))) (q (q (w 0x132428984e109ba 0x15fc32587af08e2 0x100e2bc86370bb6 0x115402180170ea5) (w 0x110c239847d08b2 0xf9c5d784e71712 0x262c3cb87770a62 0x3ac20144378736)) (q (w 0x16942d484371186 0x1e2c3cb8b530736 0x23043cf87d31006 0x29c4c7898b0dde) (w 0x21fc45a88bd0b7a 0x2053c5310406 0x319a075c0950d2e 0x15fc2d283470b86)))) (q (q (q (w 0x33ec270875b0f5e 0x22f422e8c870c12 0x1e7c31b887f116a 0x176c35786ef16a6) (w 0x80c30c88c10736 0x29c07586530d56 0x100e298898f1006 0x100c21bc6011185)) (q (w 0x200c07586530d56 0xe740538531131e 0xe6c65f40a79192 0x117467c857281d7) (w 0x263c3cf80a71176 0x1da42708754873b 0x176c0758cc10efa 0x3ae31b88b5117a))) (q (q (w 0x31a4687856917b9 0x117407588c30c02 0x19f443f88b5117a 0x200c3e987450c6e) (w 0x262c3c58777131e 0x22e4464853b0a6e 0x22ec000839d172e 0x29e04a8203014e)) (q (w 0xdfc23b8d2907e1 0x12142648047002a 0x29ec517896b0882 0x11742b787870f3e) (w 0x218c090816481d7 0x34ba1bfc16b02e6 0x1f4c2b9862f17ee 0xd5c2a9439d8f3e))))) (q (q (q (q (w 0xfc63348c290d72 0x341a201c2b719d9 0x14ac61486bb046e 0x19a45d0869b1922) (w 0x41018095014e 0x256410864a8003 0xb4a053c0b30d9d 0x44034203852a)) (q (w 0x20c0be816488e7 0x41c084886308ef 0x121608a886288fb 0x34b20f4c1e90bad) (w 0x262c392c16b0f2e 0xe7c45c847b176e 0x1345a0439f89b6 0x1aac2f3865b009b))) (q (q (w 0x11942318be90eab 0x187c460857b0c02 0x1e7c40187c50ade 0x22f41cf898f179a) (w 0x136c00088b7116a 0x232423988c3118a 0x211426d8c14873f 0x262c3928baa8eaf)) (q (w 0x203445c872588f6 0x334a3bec4db118a 0x29041c7878787e6 0x20343ab85030a02) (w 0x22dc45f877d1176 0x267a1cfc39f0002 0x88c32d865d03ae 0x18c45ef862f0822)))) (q (q (q (w 0x2fa42d385e70d56 0x2304408857b0c02 0x1f1430d861f1186 0x2f343e9880316a6) (w 0x22d445e898f0dde 0x231400088b710fe 0x10da3abc8c90b7a 0x263c40186ab0c36)) (q (w 0x194c4648001116e 0x2dba21bc7570d2e 0xdca3abc3850ce6 0x1f2e2b9877d8c5a) (w 0x1e3c65184f502ee 0x18fc16d84790e02 0x170420786530d3e 0x16941c78b6f0b7a))) (q (q (w 0x1d5c26b83910752 0x187c46188c10af6 0x1e7c5a987e50c36 0x22fc4c786ef0e8a) (w 0x445b88b5117a 0x10dc25f88c50cfa 0x1e45494437873e 0xe842d247dd80fe)) (q (w 0x2e434b86c30b7a 0x15ec31f86450ca6 0x19141528666900f 0x201c527480d8c7e) (w 0x187c46188c107ca 0x144c28a804b0c36 0x13743cb8b530fca 0x1c944c586ef09c2)))))))) (q (q (q (q (q (q (q (w 0x22dc43f88b5117a 0xf96462847b0002 0x1c960b5881302c9 0x9fc0b984851165) (w 0x194c34d8c5b1162 0x121631f86450e4a 0x542392c6110d71 0x22e2403c18100c6)) (q (w 0xf961cf843707ca 0x26b221bc0011795 0x3162410c4b90962 0x31b41c74b4189ca) (w 0x1e1e1c487869713 0x320a4f5c9eb1171 0x2ef62de86970ca6 0x1d524f5c8b913d6))) (q (q (w 0x22d445e8be90c02 0x1f144c788030002 0x27aa3aac8c3179a 0x15ec3778b530fca) (w 0x445b861b1186 0x2fdc1b849eb918a 0xe7435c862b0662 0x348a5dfc5ff0e8a)) (q (w 0x194c3aa86970822 0x2fa430086ab17be 0x263c40187d30af6 0x15ca3aac8c31182) (w 0x20c411846902e2 0x334c228854b10c6 0x1e7c25f8001116e 0x2efa5e5c391131e)))) (q (q (q (w 0x6cc3ff4bbf931e 0x190413a82d11162 0x2efc32986910c7e 0xe3c30186050ba6) (w 0x2f2c1ef83f30bca 0x16942d38397035a 0x22dc45e88bf0b7a 0x1f945a9857b0002)) (q (w 0x23145e687c50dde 0x1e7c3a287ca8d23 0x218c0b982db131e 0x334c5e5854b0b4a) (w 0x1f2e3778b53097e 0x2eac1008bf70f09 0x22d41d084c10d86 0x22c23c2c1f310fe))) (q (q (w 0x170c31387ff18b6 0x7ac52787850b4a 0xf743018605077a 0x11242f285eb071e) (w 0x9d43e583df07e6 0x18fc320847508fe 0x1a4434b869f0ca6 0x22fc3aa88c90eae)) (q (w 0x1e7c2bd88b5117a 0x1bbc3f28b53131e 0x186c4618bcd0f8a 0x22dc45d88c113d6) (w 0x340a224c8c50002 0x1904458881306fe 0x1a5c34f865318b6 0x121426085a50b7a))))) (q (q (q (q (w 0x112422985730ade 0x1bbc3cf8b530fca 0x186c461857b131e 0x22ec21b88c113d6) (w 0x231400088b707ca 0xb6c34e437f873e 0xe921f2c653073f 0xe9626584c9003a)) (q (w 0xe8a224c7f90ae1 0x169c380801f0ec2 0x16fc23284630cae 0x22d445e87750f72) (w 0x1bbc5a988c10002 0x263c3cf857b0ade 0x121625f88c71182 0x2314460857b1929))) (q (q (w 0x2314463848509b6 0x18c411085e6890b 0x1d6c0ec81970c0a 0x195c32c868d0b4e) (w 0x1ee42df846508c6 0x15ec43f88b5117a 0x2d4c4c787f50fa6 0x23045e687c50dde)) (q (w 0x121454f856f0d23 0x230c463898f0f3e 0x1c043b04485918a 0x11cc21b84848eab) (w 0xe142a9437f86fe 0x98c13386d2890b 0x1f2e150871e8f0b 0x1fe63ad87ef0cc5)))) (q (q (q (w 0x30a23ffc42116ad 0x19a41f9851b1826 0x27ae04187f69027 0x2d5e15684a70ff1) (w 0x192a5dfc49309a9 0x1aaa5e5c4890cd6 0x1bfa5abc6b116ae 0x18cc3f685c3044e)) (q (w 0xab423186630c5e 0x2f7c3558b57094e 0x263c40887d31006 0x230423988c30c02) (w 0x22d445e88c9086e 0x328c1bf863710fe 0x204c28988ba9023 0x208c3ee845107be))) (q (q (w 0x262c1ce879708d2 0x19a400088b7131e 0x192c32680c908e2 0x2dbc2c283cf07aa) (w 0x2e842de8473086e 0x231c40886690d2e 0x328c26d837f117e 0x20461d884d6873b)) (q (w 0x22dc26d867d153e 0x7c1d148138002 0x17743ba8bdd8b4e 0x1d8426a84710a26) (w 0x22f431786030e02 0x1f4c46085bf116a 0x2d4c4c58797131e 0x5a22eec0010dde)))))) (q (q (q (q (q (w 0x124c28a87dd020e 0x11a441184d508e2 0x11cc46184e30bba 0x262c3cb84ef09d6) (w 0x22dc26d867d153e 0x2e5c45d88130002 0x136c1ce867d153e 0x14121bfc37f1946)) (q (w 0xa6a1cec3830712 0x264434645058562 0x1f762e786968bbb 0x1932409c75b0fdd) (w 0x2e542ba499184ea 0x132609c62f17ef 0x1f1454e85e717be 0x15ec5e68bef17d2))) (q (q (w 0x180400088b5117a 0x187c460404d9186 0x445b8473009a 0xdfc298853b0a6e) (w 0x17aa026c8c9118a 0x32e40264be98402 0xdfc46485311176 0x30de24a8d109857)) (q (w 0x218c2ab8d011045 0x22ec4c7879f0a7e 0x30ee464837f0a62 0x18cc1ee846d12cd) (w 0x263c30087d31a46 0x2a4c1c783ab006e 0x10041f9848d1186 0x22fc293852507fe)))) (q (q (q (w 0x45c00088b71192 0x136c2b384e5108a 0x30ac45c8c371876 0x14fc45d8863009a) (w 0xdfc29588c90a62 0x11b6256849c809b 0x1692246c0c71791 0x2ee431385a7003e)) (q (w 0x1a44406850d0bca 0x1e5c46086a30af6 0x2f3456787c51316 0x1d6c3f786ef16a6) (w 0x14b445a88bd08ca 0x230a549c37f0a5e 0x1e7c2ba8a9308e6 0x231421b804d131e))) (q (q (w 0x13bc1d34a939176 0x2ef44634bb98ace 0x15ec26d87750b4a 0x1bbc5a98bcd159e) (w 0x1cdc4064bbd9182 0xe8c00f85a70b7e 0x293c3ad87510fde 0x22f45de83910782)) (q (w 0x14bc02686a3116a 0x445c837f0a5a 0x2f34567857b09b6 0x187c46086ef16a6) (w 0x22dc54984731186 0x2ef645d88c50002 0xdc428c847d12cd 0x263c4c587450f2e))))) (q (q (q (q (w 0xdc223ec001116e 0x194c3214c2b8662 0x1744180869e9877 0x1e7c3e98d089897) (w 0x1342ed8b05131e 0x2b3c4064b0586fe 0x2c14461857b179a 0x1d6c3f784371182)) (q (w 0x159c2718a9f09c2 0x12fc23d8a9309b6 0x22ec297852d177a 0x1a8c1bf88b5117a) (w 0x2c62549c8c5009a 0x18ac5c24b05824a 0x148c1ef85e50bfe 0x2e162bd852b08e2))) (q (q (w 0x12ac5dec8131019 0x1a442328b850c7e 0x1f14567857518fe 0x263c5e687450f3e) (w 0x22f430d88c30af6 0x134351837f116a 0x230400088b71526 0x1692348c8c5086e)) (q (w 0x2dbc4634b8597ba 0x194c1c883a90eea 0x11c4290863f08a2 0x445b88bf09aa) (w 0x18a4638869e8eeb 0x179426085a50b7a 0x334c3f783df101a 0x138c27087570eb6)))) (q (q (q (w 0x22f445f88b9153e 0x15ec26d86a3116a 0x300a260c8c1118a 0x194c35d86b70852) (w 0x13543ba84710c7e 0x31fc1398b050982 0x1d143e28acf16a6 0x15ec4c78bcd0dde)) (q (w 0x136c252861b1186 0x2a4c21b88c10d22 0x14ac00088b7118a 0x1a62139c04d06fe) (w 0x231a260c5d105f6 0x1a4632986690f72 0x15fc3e989731709 0x16fc27784e31772))) (q (q (w 0x1a2417586d28eeb 0x1adc647865303aa 0x18bc2ff86050d7a 0x1bbc4c7897d0fa6) (w 0x443f85bf0eea 0x9cc31b86a30a56 0x159c2998863009a 0x1d4438188c10eba)) (q (w 0x22f445a84ef149e 0x1d461bf852f0a5a 0x11f4505850f062d 0x22cc2388275179a) (w 0x2e8c325864d0662 0x134139852b0d76 0x231a23ec58506fe 0x13433486910ea2))))))) (q (q (q (q (q (w 0x186c30f847d04e6 0x11f645d8001116e 0x1d142ba877d0d19 0x1bbc4c789f712fa) (w 0xea426c450f9316 0x2f242c2866f0a12 0x148c4d683f31306 0x22fc5cb848f01b6)) (q (w 0x134139837f0a56 0x1d4600088b708fa 0x155c3bacb950c69 0x8dc1ae477d88d2) (w 0x1aec64782ff0806 0x30a45d0869b108a 0x136c54f84e50cd2 0x1c2445944039172))) (q (q (w 0x185c5098107063e 0x1934198823704ea 0x445b86b70d76 0x100c23985850d22) (w 0x9cc23e8751086e 0x1361bf852b009a 0x582139c47b0995 0x11ec264437f8222)) (q (w 0x5dc5e888448807 0x2fb400088b7009a 0x27541944001809a 0x10de4c78ab8809b) (w 0x1ada239c6750d35 0x20c0b3447d8d1e 0x198432f8c668d23 0x1ee608485148ea3)))) (q (q (q (w 0x81a422c3b309ad 0x1492385c6cb0e16 0xd5c432487f9802 0x22f6298853311c2) (w 0x3324d6c20f0655 0x3b425482a90162 0x4dc28a81db0452 0x28141b783710272)) (q (w 0x1eac3cf874f0df2 0x12a438240b1866e 0x4dc0ed82290836 0x27cc51940cd8272) (w 0x59c076c07500f6 0x5e40b9882510ca 0x444519422982d6 0x12a64c789d28553))) (q (q (w 0x14a2382c33712f5 0x284e24884d90896 0x65a549c2f111bd 0x2a7e11682ef054e) (w 0x27ee29889fb1a25 0xaa255cc8a713b1 0x84c19742a98226 0x2e165888b50960b)) (q (w 0xdba5d1c4f31755 0x1b2a5dcc2eb068e 0x344a5e4c25704b2 0xdba5eec33913ca) (w 0x65a5f6c33305d2 0xcba12bc25704b2 0x28ca600c32b0562 0x300e46b800f001a))))) (q (q (q (q (w 0x1b4a62cc45f1049 0x4841954c5b85de 0x300e0048c0298d3 0x31b625b84ad0c95) (w 0x27ea63cc3570655 0x1262641c17904b6 0xac435d4c8f895a 0x149c06385229923)) (q (w 0x49c0918a32992b 0x328e53e843e993b 0x300a390c8130e41 0xa64194481391ae) (w 0x9742df897e9807 0xa44336864c92ff 0x32ce33f86aa994b 0x59c65bc02909ad))) (q (q (w 0x1ff63fe8bba9973 0x22c44f8808118b1 0x112c22383dc93e3 0x29042a385290816) (w 0x2bfc5a343dd8a4a 0x1492205c3431546 0x112e1c78447896a 0x29ce2348a73168d)) (q (w 0xfa65b683e916dd 0x1a7257fc5ff0bcd 0x1bf43b44b6d8ca6 0x31422384d48ed3) (w 0x2cb659686bc888f 0x91262cca390485 0x27941b8471d8e3a 0x28a6514837293cb)))) (q (q (q (w 0x1ab265fc46d09ad 0x29dc5954cd98c0e 0x2be40b380850116 0x33b62488b4c99b7) (w 0x1884042808b1656 0x33e63118b0715f2 0x123c32582b50ca1 0x341e1118ac49a07)) (q (w 0x136435d83af1481 0x191432084710ca6 0xa6c3284d098af6 0xc5a681c48f1a06) (w 0x19143f586dd066e 0xb6c5604d0d88e2 0x2b0616c82d704ea 0x1a4c1d780f70a11))) (q (q (w 0x192c26c84d5096e 0xb6416b829f091e 0x34243008af49a1f 0x1ce458f87e50bce) (w 0x15ec13f8afb0e76 0x2e3c10d8aef0462 0x188430e8d03167a 0x1416089110b12)) (w 0x4ac4728107000e 0x22c2ae890b02d2 0x34260f9855f15f2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(38,8965964399367460831366),(74,9003105606939157643476),(83,122406174359336165880971270),(88,480495319349086733075527955512539163631642),(102,212523165492200682788326650029407069528578917757329434),(109,76473745663674071132086487),(117,155186373493666400389178286396790379397154),(118,6715335505092050804790),(175,84672664182923),(194,80273610948643),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(213,194621209362531),(222,10846928735012546469894),(223,10847144907794660253702),(224,10847144912192706764806),(232,1035927981531660455),(233,1035923583082487942),(244,128108541313201),(251,2170465435547780508135207559380998),(257,133603213639863),(258,11621872155385632800794),(259,10994736881380184383498),(266,837765199746654346),(267,1053944579064430763),(268,1053937981860438154),(269,1053944578930204810),(270,1053944579064422538),(276,12214255649),(299,14905419600110645796898),(312,11879694480),(313,103367400751576146292432918),(322,11289668611578937106450),(323,13318999609771288756258),(324,2312442300355490579888528234397714),(326,101167352160403),(333,837769598330101906),(334,1089971177462849682),(335,1089973376486105234),(340,819741454247182390),(345,116560246309013),(371,1693419988129865753),(387,136351858475160),(388,1441182670238515217),(413,34760417766588171598618703),(415,100953275899619967203147855),(447,87971467518094),(448,14794739153262386675778),(462,136354006221005),(463,1121530463204868153),(465,12027664488512367419398),(466,6937391252185562137352696987500616),(467,500916249595990120877827675837286534676546),(485,14430118089),(494,344404639948950028715977774019962511376520),(498,1121523865060548665),(500,623997044361362754163825082568),(503,12175256455500821782538),(504,626472924476854018960980017339),(513,103367400751576146292432966),(517,37782879880552540019073050),(539,544992186069614648),(547,8080642295316750950547),(548,1697908742739918880),(549,68916852369334729294020762),(566,1089990971155439762),(567,14295900304),(569,1139547609419415733),(571,113809990828177),(574,9335174027362258616537),(577,12470404365078758055954),(578,995415378108162204),(582,1040449725315375251),(596,544987237327437856),(608,1121530463137489065),(623,122408203798455938494070850),(627,826976288808761382545797021775),(642,851282596369686674),(647,544987237864374304),(672,2515266406971510306941989988876316),(674,1026942225773822109),(682,138553297944732),(683,1585318751786762257),(702,194620672491619),(703,194621209395299),(704,16242262243),(706,15705358563),(707,16242229475),(708,1859759),(720,1950127361886519325),(738,20106703344301110340738612848971055138),(739,626469297367214153663883133102),(742,13282196222757367775272),(746,136355080093896),(747,128108541313192),(748,136355079848104),(750,544992735825428536),(761,37782879934614980021387343),(774,2515288693821595292415957181939756),(779,130307833036972),(817,13724918087124272185396),(818,13724936101522781667380),(819,13724936103172250435636),(823,1139544311555875029),(827,9335169527061367455956),(828,1135041812513849524),(829,1135043461982617780),(840,13892845713),(864,3539038),(865,14351864145614343323654),(866,2941243),(867,14499438098204019736582),(868,14647012050793696149510),(869,14315123789751604543522),(870,963869287847886934),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,309517352387314778008820359194),(875,1896046233139953702),(876,851282596168302748),(877,2810167),(878,3547451),(879,309517352055422027111600873532),(881,3186959),(884,3318031),(885,3514641),(886,3547409),(887,3440734),(888,3186967),(889,3318039),(891,3514653),(892,3547421),(893,14499591230488700059682),(894,14647165183078376472610),(895,14794739135668052885538),(896,14499591248083033849922),(897,3187043),(898,423370803787333661),(899,3186983),(900,423371354281492506),(901,2150183023526277184971203076702218),(902,1715923141249400864),(903,2150183021712667094620374800023562),(905,2213825487468602064910),(908,2482270),(910,3837283081693209870350),(911,282280554095039643588122443794),(912,511805285337479959051515661745160391819330),(914,1139544861915447469),(916,113262180687930),(919,3547447),(920,614054529363309102598229131288),(921,3350841),(922,136904768684149),(923,118761685827667),(927,14020088512500852293692),(929,80273610948675),(935,3547457),(936,2535600817311067929355453626384418),(937,2028448957264014187361744988487686),(938,12064621030353373036610),(939,9335174024063388156117),(940,3318091),(941,14942313105852063088706),(942,15052993570294320398402),(943,3318099),(945,80273610948709),(946,1657393389530579023),(947,3187019),(948,12212194965348715659298),(949,1035908187906162790),(951,51683221176352),(954,194070782279728),(955,3514703),(957,3187027),(958,3837346154078292672529),(959,1089951383434608754),(961,1049465172316979367),(962,1842027226665984034),(963,8929215044004330725581),(965,3514711),(968,10335928353),(969,3416411),(971,3514715),(972,37783211930971210739318816),(973,916177787583101432530488442964),(974,702641815480746012),(979,423388948615282714),(980,1116972981198831736),(982,1053922586415644778),(985,4612231017761222754398),(986,3121521),(987,1504258906229694538),(988,104575551798932480008347677),(989,1058466873409683661),(993,3383659),(994,3416427),(995,136903694680169),(997,282280554205729115229634494482),(1000,136355885244595),(1004,59380607991888),(1005,1445707163607171104),(1006,1121530463137759433),(1008,3121523),(1009,1364653915589197874),(1010,3449203),(1017,136355885326525),(1019,1163297),(1020,2434178864865468816033824912195636),(1021,76171477315282266889027794),(1022,109416789780675346681192522),(1023,1026942225639629000),(1024,8412526043962317013138),(1026,37782916783059432370339869),(1027,56825896802486888877424785),(1030,921139219441970303187357958226),(1031,1418702609883824188),(1032,127008090284239),(1033,819754099772031030),(1034,851282595832750218),(1035,1310747),(1036,1441184320109936669),(1040,1103511116020621519),(1057,684627416971264024),(1058,118761685901447),(1072,16617155289764583561958767352223170594),(1087,8080619744875235704864),(1088,1121530461929537689),(1090,6715335494645951447094),(1092,837749804301860922),(1093,1035943925054292115),(1095,927821796849270862),(1097,7896048721899956518998),(1099,981864992377716826),(1101,1053946228331864202),(1103,8633918497494601515146),(1105,8634026588833729331347),(1107,2629726),(1109,563008783602286640),(1111,1135006073687965820),(1118,6973711533054328791094),(1201,1094495120471548102),(1202,13429788191944845393964),(1203,11678122033),(1204,1504246261309063238),(1205,183623744045126),(1206,196819561537603),(1207,196819561537571),(1208,125359158403281),(1209,3383655),(1210,284758551601607176909421404174),(1211,1117019161626460249),(1212,1035911485299957849),(1213,51681073430560),(1214,3449209),(1215,4464575984981600755744),(1216,544999333499174929),(1217,1026940026482163865),(1218,3383599),(1219,36573806496004065898790937),(1220,1693419988130259032),(1221,3506270),(1222,2842718),(1223,3383390),(1224,134156727894067),(1225,10738688139),(1226,1310859),(1227,51682952740896),(1228,3383611),(1229,126453501706321),(1230,96218006110347),(1231,2028448957264014187371642338213922),(1232,544999332895195192),(1233,3481959),(1234,1914086473058533414),(1235,8486326530506415726726),(1236,544999333499224152),(1237,1697887849535651878),(1238,846779546028163211),(1239,12282380345),(1240,1094495670428688586),(1241,184175177629744),(1242,1612355193965133894),(1243,544992186069549104),(1244,1026937277300465809),(1245,120960977617043),(1246,120960977592459),(1247,11142297321521979711530),(1248,2515288693821595256373964144181282),(1249,1094478076094898346),(1250,175925618925600),(1251,2547806),(1252,7600842269375557877894),(1253,1585318751786704913),(1254,14631485535),(1255,11142315338119512449038),(1256,13577348622738778431536),(1257,15200662103973997969440),(1258,1094477525801844870),(1259,1396182408629731366),(1260,1441220604195176496),(1261,1135043461982617785),(1262,1026938926634991769),(1263,1121521666105204940),(1264,837771247731761298),(1265,139104596893867),(1266,2213875027614258954266),(1267,1121523864993988761),(1268,1139547611231568050),(1269,13892722721),(1270,113811198836890),(1271,963850593868234838),(1272,819733752699076654),(1273,10738704531),(1274,7933005263191407755400),(1275,3514721),(1276,2892097),(1277,37782400260714569620914208),(1278,3481935),(1279,2744623),(1280,3449143),(1281,209460992016416),(1282,3383643),(1283,3394610785512663023642),(1284,1062978719843696715),(1285,3416379),(1286,3468402261007605825568),(1287,1134987379708313724),(1288,837755852756664378),(1289,8080642292014457708687),(1290,65891733401725363133276192),(1291,119861130412127),(1292,119856566493279),(1293,3481903),(1294,2066247026330824744974),(1295,963850594203779167),(1296,117659421892654),(1297,837765199746654363),(1298,15369715807),(1299,138553095848031),(1300,2066283060625804623894),(1301,16980418780),(1302,3449175),(1303,3383639),(1304,1035928531555958918),(1305,819735405792378934),(1306,13892796555),(1307,423364756406321166),(1308,3547439),(1309,2810191),(1310,1117010367546572857),(1311,127005875388591),(1312,1139536064883155144),(1313,1117010367546597430),(1314,1441182120549810201),(1315,3416445),(1316,136901480038553),(1317,113810192154763),(1318,133606032556210),(1319,14315123807345938333762),(1320,16980418748),(1321,12550668435),(1322,1139547611231617208),(1323,16309330098),(1324,70729097265498520043225259),(1325,842270997189091467),(1326,981864992377716831),(1327,3468402265405652336672),(1328,14698373262),(1329,117660227199034),(1330,120411020517523),(1331,100615112966278),(1332,102814740168794),(1333,11745312907),(1334,12550791307),(1335,13892968602),(1336,423371354281426970),(1337,37782879880568483810115601),(1338,1139547611231699122),(1339,14698152083),(1340,118761685852295),(1341,3383631),(1342,2892111),(1343,1139547611231748312),(1344,990912328639307915),(1345,8929260079443331440723),(1346,138548934582331),(1347,563001633689305117),(1348,1035930179346415677),(1349,1089973374874959933),(1350,14698127393),(1351,1135035759427665981),(1352,1612355193964904486),(1353,1116992766971658265),(1354,16309330130),(1355,1121529912375042229),(1356,16711983288),(1357,102816686727315),(1358,3481969),(1359,122105972384090723415695394),(1360,13872514559911175847992),(1361,94905289007684416478355482),(1362,120406858686539),(1363,3039547),(1364,3383667),(1365,10537353369),(1366,136351858475181),(1367,8634062630277010899082),(1368,846779546565034131),(1369,1035929631336022183),(1370,8486484158686758821927),(1371,35063091889287158724706342),(1372,563001634427699248),(1373,102816753819802),(1374,226503422312480),(1375,2213875028714173235226),(1376,6752255960953580134426),(1377,486432744248049696),(1378,2028404384168011861222355525255174),(1379,13872496542212319518776),(1380,837748151007264784),(1381,842258352066740240),(1382,13208332681418425950255),(1383,3416435),(1384,37783396492985340583673906),(1385,977373487780929670),(1386,1117021357562339383),(1387,37781108790450133814878222),(1388,101167351095335),(1389,13651153631026661179442),(1390,1914056233065988134),(1391,136903694032953),(1392,2580783),(1393,9298154425229187195041),(1394,1135028616293875868),(1395,136349642858551),(1396,4611951761594547175450),(1397,9150422825756194070571),(1398,3724368744495445259213762556098501381221564482),(1399,133054732320863),(1400,113261912252470),(1401,136353267253343),(1402,138552290541663),(1403,120960977617083),(1404,14631419999),(1405,11585073224686030372890),(1406,11142297321521912561678),(1407,1630433364417462314),(1408,13892845703),(1409,31133455732197912253710374),(1410,1058448728715903115),(1411,14362984543),(1412,129206979223647),(1413,1441218404903419936),(1414,202317119217681),(1415,1693419987257720888),(1416,3023169),(1417,8154447284909110681770),(1418,139102985822269),(1419,34758794281953104350126106),(1420,113809252540462),(1421,1117027414004408500),(1422,990912328639144083),(1423,3481963),(1424,76473708765686722736128212),(1425,2332732149689300277561914638516250),(1426,284758551601656718154589921306),(1427,11585073225236054728730),(1428,13355929156954310008879),(1429,927821796849270879),(1430,126039851810296850794496026),(1431,139102986403949),(1432,1950091627960090666),(1433,11437445227251558137903),(1434,119859250454586),(1435,85222016933946),(1436,126458467762271),(1437,128657491050591),(1438,126457662455903),(1439,1117005963661353015),(1440,12617996332616565317657),(1441,9298086821201158496334),(1442,12349530151),(1443,1711436585058926652),(1444,1103484725191131290),(1445,1035947225132884102),(1446,1035946125889749126),(1447,1094495120404332698),(1448,1657393389530382384),(1449,3449191),(1450,118211594215559),(1451,517249969341432039186687935647780430217282),(1452,936862535503896711),(1453,118761685573767),(1454,14430126281),(1455,120410617782426),(1456,14698045582),(1457,118211594543239),(1458,12282282035),(1459,1116994424494465176),(1460,76473487373223844132790459),(1461,1090000867967975594),(1462,1121523865061097589),(1463,9187577553475574890696),(1464,8486326528306117238918),(1465,8486326528306452783238),(1466,16616688732438838669006218255830958086),(1467,990912328303329419),(1468,9298280542513307254996),(1469,87971266175115),(1470,134156726853683),(1471,133603213631654),(1472,136905573728361),(1473,1094477526070542490),(1474,1445724207043969072),(1475,139104060383445),(1476,76473745623141674552754376),(1477,8043744272225300602907),(1478,3247018814125625311254),(1479,128656685744223),(1480,113261375381550),(1481,9335147005763621904563),(1482,3023201),(1483,133605361385687),(1484,1139539913039519898),(1485,1026938926232289433),(1486,133605831188693),(1487,1121530462063894697),(1488,136905573990569),(1489,544987238132613145),(1490,8154384215269987958920),(1491,1094498968359362743),(1492,4612231017210527285304),(1493,51683221241888),(1494,2028466290842674116885172300431366),(1495,3948026620722459328591),(1496,3246987288378746650656),(1497,8634067138824709456076),(1498,1441220603993653277),(1499,68725584363552),(1500,1441220608355901472),(1501,1630371791766306890),(1502,503638508511097500995821946896978467684418),(1503,133605160050835),(1504,133605831123122),(1505,134702725243050),(1506,51683221168160),(1507,202317387923473),(1508,14315123789751940145186),(1509,1121529913046393045),(1510,3407966),(1511,10268844174),(1512,13892788369),(1513,202318260568105),(1514,270363),(1515,1099011914909311159),(1516,114859759342606276786298912),(1517,136904701567177),(1518,4611951757196500664346),(1519,202317388111945),(1520,113812004118673),(1521,120407261945998),(1522,120407060521102),(1523,423369154989801494),(1524,13355924648406880313355),(1525,1544765462205054998),(1526,1441184319908610073),(1527,3473502),(1528,423382350740144142),(1529,102815746965565),(1530,202317388120143),(1531,1661879945452453920),(1532,8966176068551893532811),(1533,12986931214640310984736),(1534,12987052815129656950809),(1535,51682952732704),(1536,102816485294234),(1537,1094478076094660755),(1538,563001636373659677),(1539,8966176069101918019757),(1540,1094498968963268755),(1541,51683221241936),(1542,3121246),(1543,563013732344250460),(1544,100616656593031),(1545,3984965145965462421536),(1546,51683221241881),(1547,103366643826845),(1548,123617277192007761833295906),(1549,1261601),(1550,202317387915312),(1551,423370803921633306),(1552,51680804995104),(1553,8966176068551625236614),(1554,37782916774040687639502874),(1555,986383986308726830),(1556,1139547611231781084),(1557,175934544412704),(1558,62870046267194771252543623),(1559,133597307232307),(1560,1053937981860438159),(1561,123616539322239865447612450),(1562,1661896989761962044),(1563,1094495670428213395),(1564,134156727500883),(1565,1666466560019677234),(1566,8043618171440365387911),(1567,145657470096019569166547312004427082432546),(1568,37782916774041237999403034),(1569,133603012305043),(1570,12175256455500821782571),(1571,133605092802707),(1572,127008023134343),(1573,1121523315305160857),(1574,238048294404128),(1575,563013731404709948),(1576,51681073496096),(1577,114852565067372739238002739),(1578,103910157451296),(1579,1139544860908806301),(1580,1950085030084952078),(1581,123617129618052973133660194),(1582,1666466560019808338),(1583,2434149150677748508063339809095720),(1584,10738606215),(1585,120960977551547),(1586,1261583),(1587,2535571101611267883558907536539682),(1588,986391685037899933),(1589,1139544861848600780),(1590,133605831155925),(1591,14497275987),(1592,175934275977248),(1593,563001634427633696),(1594,468418345470132256),(1595,118211594018951),(1596,1139513521471725722),(1597,118761684885575),(1598,1022603762376506637685833195594),(1599,1630361895557636173),(1600,14020088512500852416604),(1601,37782400260714569620906001),(1602,1932095923363184720),(1603,51683221241935),(1604,1094478076094898330),(1605,1139536064882999453),(1606,10738679823),(1607,981904030141407378),(1608,1139544860908757171),(1609,14497275975),(1610,120960977551507),(1611,76473745663678469782593736),(1612,175925887434777),(1613,1058466873409224843),(1614,842273196279382070),(1615,102816619479187),(1616,127008090284167),(1617,13023824698389683585038),(1618,1121529913046163637),(1619,1121529911972421813),(1620,1139544311555596466),(1621,86321998798990),(1622,12322848430735546228806),(1623,67963555842068352477073370509482319890),(1624,122105972343534686665277474),(1625,114852565094403134571905113),(1626,1067481768373346442),(1627,118761685377159),(1628,118761685516423),(1629,1089973376687325330),(1630,1058466873409495179),(1631,8929206034605851328658),(1632,6775141880085588885621298107613254),(1633,134156727894099),(1634,87971266175111),(1635,51683221168157),(1636,626468389012561405766419038346),(1637,73146911988722182323912850),(1638,8929066404872709161106),(1639,846779545692643467),(1640,1058449279075721355),(1641,8929215044004330766538),(1642,101167351947411),(1643,1441220608355950633),(1644,14020088509751536091181),(1645,113261443022943),(1646,114852565094394337404878905),(1647,1053958323832209555),(1648,14905419600110645739554),(1649,63144820480378256014618095235520495650),(1650,1657393389329055821),(1651,1666447868389384242),(1652,70730278001249820706291850),(1653,1094477526137757862),(1654,8486488680436113498246),(1655,792358097817846380900806754336),(1656,13761721467540317995042),(1657,1585318752055582752),(1658,175934276075552),(1659,14698152093),(1660,11745222751),(1661,12987070829527831322704),(1662,8929264565456209068167),(1663,10537353361),(1664,14698127505),(1665,73450582456316567458594962),(1666,1121521666105114777),(1667,16616688737389691836617105506075492358),(1668,7600846782320429752375),(1669,1441220604195176480),(1670,63775080177193844593631258),(1671,37555133260997511821000062545092034695),(1673,1441220604195110944),(1674,1139547610493149365),(1675,123314123368387317909225538),(1676,127008090284233),(1677,1139539913106481325),(1678,1139547609687875765),(1679,76473229078274415552733371),(1680,8929070911221921120426),(1682,8929215044004330766411),(1683,14020088496555651727409),(1685,522480785271013458),(1688,1135041812513849533),(1689,1139539913106366621),(1690,130306826453197),(1691,1121523865061089449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x343613f8d0d16a9 0x21ac095833711c9 0x2be40458169022e 0x94c12a8abf0abe) (w 0x2bbc2bd827f1a1a 0x34246818b3d171e 0x21ac2c486210c3a 0x41c095811711ca)) (q (w 0x242c003808b02d2 0x5ac57c855d0abe 0x5a255fc2c119b6 0x33e45b0888f0252) (w 0x2afe2af8af9157e 0x112a684c20f1999 0x136426a8b5f079a 0x4a40928b2a9a1b))) (q (q (w 0x2d7c2254d1195f2 0x9a45c28d128897 0x2bcc59f8aa0970b 0xb5c1578d0e9543) (w 0x4ac68881cb05b2 0x162467c8b6102d2 0x2afc5788cdb15f2 0x2afe2ae855f1216)) (q (w 0x24d266dc1cd05ad 0xb845144cf98ca2 0x2afe3118abe9453 0x2862687c61f15f1) (w 0x13fc0b384d5018e 0xb8c428893702c6 0x59a691c9cd05c2 0x1a444174a15942a)))) (q (q (q (w 0x214250aca1502f2 0x348c50a4d2982ee 0x28566878b3915f2 0x58c50c808d16e1) (w 0x343c57c8abf02ce 0x343e0fe824096e3 0x156c5b88a1511a5 0x2d8c25684d6942b)) (q (w 0x97456e4b718766 0x95c0fd86ce9a47 0x1d3c36e836d0632 0x2c0c3de827d04ee) (w 0x2bc212bc1b70b56 0x2c0e13a827f05b2 0x2bbc3a28999062e 0x2b8657083149a5b))) (q (q (w 0xcdc3894d2f8486 0x45c444879d03fa 0x1eb40bc81630256 0x1ac50a8b190022) (w 0x29dc0468083010e 0x2afc041861b12ce 0x123c6964d39942a 0xcdc4b384d906e2)) (q (w 0x1ec013802902e6 0x45c68888e510d6 0x242c0b181070256 0x157450a8abf1a72) (w 0x152c4364a158abe 0x2b5c389892b066e 0x14941ff892503fa 0x2cf256bc25b0a52))))) (q (q (q (q (w 0x15e41c883b704ae 0x2bbc2478d0309b2 0xcdc5788013162e 0x285650a816684af) (w 0xe3a58bc12902c9 0x15ec5914d2d875a 0x6dc30d87ad03fa 0x34e623886449647)) (q (w 0xe4439c84d90fca 0x7f42bd8b2315f6 0x186c30f87ad0ed6 0x1dfc5338a3304fe) (w 0x6544448a671a06 0x4ac0948125184e 0x14fc6124b23820e 0x78414f82d2984b))) (q (q (w 0x309e65d81d30342 0x2c941c88cbf09b1 0x24cc59c8c2711a6 0x41c31b861b0c3e) (w 0x49c2ad88e91176 0x34ee55f8b2314ba 0x1b5438a8b2d144d 0x11ac417825f0482)) (q (w 0x25c41e5838f0852 0x136426b84510912 0x22ec0fe8a25020e 0xcdc18c4b2d957e) (w 0x156c45d81fd1a7b 0x9741204d3f957e 0x34fc691873a9a83 0x24cc59c81fd036e)))) (q (q (q (w 0x22ec083861b0c3e 0x44c4378abf0ab6 0x2afc591855b11d2 0x5ac5604d23824e) (w 0x16a26a1c1071583 0x350c0d68d3f0d8a 0x2dba362c107142a 0x24dc334864b09a2)) (q (w 0xe441d486c50b7e 0x97436a8a27144a 0x156c45d8b39020e 0x10a45c943a9957e) (w 0xf2c0d6838f05b2 0x135c2288b2d12e2 0x289c1d4866f09b2 0x161459c825d0daa))) (q (q (w 0x234c30d861f1266 0x23a469d89351a46 0x41c2ad88bb10de 0x49c02b8113144a) (w 0xea655f8b2314ba 0x1b160dc81b11589 0x28962ad861b1265 0x176c592858519f1)) (q (w 0x156c45d88d3144a 0x2ce451884d90722 0x123459b80c5018e 0x41c55f8b230752) (w 0x2d445ca85768753 0xd345018b46891b 0x2f72501c16b0a7e 0x21bc08a88e903fa)))))) (q (q (q (q (q (w 0x974083816b1406 0x260449b4a038ab6 0x20bc35d86530cd2 0x156c0be813d027e) (w 0x193414a88d2827b 0x26044bf865305c6 0x24c0c184ff126e 0x22ec26d8a1502d6)) (q (w 0x154a4c0cabf0ab6 0x289635d86b9085a 0x25fa52ec64d063e 0x5fc4288ac585e2) (w 0x28540b58981105e 0x2afc2ad88bb09b6 0x4c452e8669126e 0x2ce45018a27027a))) (q (q (w 0x186c30f89330b0a 0x1455f849d1176 0x136c5b18b71000e 0x28541d483b309ae) (w 0x18fc479413d8ab6 0x18fa4c0c1fd0bbe 0x232c46e8319154e 0x280e12081b70b3e)) (q (w 0x15dc1d185390ea9 0x1fa40db89f70b56 0x260447188cb10ce 0x268c50181fd0bbe) (w 0x18fa2efc58f1436 0xc643f4c8f30af6 0x177c39d87e71302 0x97c58686330b82)))) (q (q (q (w 0x9040db88ca8bbf 0x260636e8a390632 0x2aa44c081fd0fd1 0x97c2ef87df0fa6) (w 0xc5c55386428bbf 0x236c478895704fe 0x18fc55383168fd3 0x22cc4c0c57b04fe)) (q (w 0x2092501c8b1118a 0x177c41c88271302 0xa7c16987e91406 0xcc415e86530d26) (w 0x10a435e86b71642 0x28ac1c7840f08d6 0x114c30d84db086a 0x253455188728bbf))) (q (q (w 0x1d141c789991282 0x60c542836f08d6 0x5ac16982db01ee 0x255a3f4c3cb142a) (w 0xc5c0fe88db04fe 0xdc43a289990632 0x102a4c0ca8504ba 0x207441e840b8a7e)) (q (w 0x1b544394a03906e 0xe3c12e8941129a 0x266418b46d588d6 0xdc43f4874504ea) (w 0x28540b58a851302 0x186c36a8a0304be 0x148422883cb0bbe 0x4ac08b848f0a3a))))) (q (q (q (q (w 0x135c5b18471027a 0x1c0098b710766 0x5ac25f81070752 0x209a36acabf142a) (w 0x14fc235848d04be 0x219c47b88f1071e 0x186c26d86d511da 0x11441e585df08a6)) (q (w 0x45c247851d0a42 0x2d8c238813d0256 0x4c5b883b309ae 0x12fc08383a9000e) (w 0x123655f8a1502d6 0xe3c539846b1045 0x22cc46183430a7e 0x123443188c9117e))) (q (q (w 0x12fc0b58abf0bbe 0x2dc40098007020e 0x4ac26b84db08e2 0x186c28e848f022e) (w 0x4f429084510796 0x28541d483b316c6 0x123613f864288d7 0x1ce416987e511b2)) (q (w 0xaf43498319053e 0x1adc59083310ca6 0x10a420589550d7a 0x253c43a838f03fa) (w 0x230449e895111de 0x1c0838abf08d6 0x4ac23884d716e2 0x186c28e848f022e)))) (q (q (q (w 0x148422883cb0c3e 0xea41d98b63027a 0x194c61a8630827b 0xea634f869b0b7a) (w 0xe8a1d9ca991291 0x1a5a1d1c3750eaa 0x2b3c321440b89b6 0x177e51c824088d7)) (q (w 0x22ea36ac55b105d 0x9fc16247398ab6 0x1fa612e8a448eab 0x1ce2411c55b11a5) (w 0x156c49a4739957e 0x4f609e816890c7 0x135a459c55f1221 0x21aa45fc3d7079e))) (q (q (w 0xdc419b884d02f6 0x230e12e816b0fd2 0x6dc01683b71679 0x2afc09e8b91035a) (w 0x260659f82569193 0x2bca501cac11429 0x28540b582f712fe 0x289e16d8abf1722)) (q (w 0x7f419b825d13c9 0x2e4450a816b171e 0xb6c5744a45957e 0x1af414f8af505a6) (w 0x8542f88231034a 0x29ce50a816b157e 0x2a8e29f83431881 0x289c16987d11921))))))) (q (q (q (q (q (q (w 0x1844307800913be 0x17fc551891b144f 0x71c4598a730bfa 0xac26b84db167a) (w 0x2d542478587148a 0x157c4728a03039e 0x22cc5134a7395f2 0x1b8402f4a2789b6)) (q (w 0x106c05784690d92 0x4e409b83170aee 0x202437c86dd13ee 0x14fc1a186b11016) (w 0x17f42ff8a2715ea 0x29cc0f981f503f6 0x2e4450a816b148a 0x223447c8013157e))) (q (q (w 0x135c26d8b3d038e 0x2d5424785870056 0x157c4728a03039e 0x2d54290851d15f2) (w 0x4a468881071406 0x157c435812b11ca 0x4f457c8169022e 0x2cfc4d58b0e80bf)) (q (w 0x97c56e40af95e6 0x2e9457d882b0e76 0x148c0f98215045e 0x277c69a83f90bfa) (w 0x2bbc2c3827f015e 0x22cc55f8b9115f2 0x4f459e84db11ca 0x1ef43a788c2826f)))) (q (q (q (w 0x4dc68185790b56 0x9459e8a451192 0x136426a8391076e 0x4a455f8b91142a) (w 0x17c4728af110d6 0x344457c812b022e 0x4f42af8169020e 0x19e430785fc826f)) (q (w 0x6840cf8699042a 0x161c55981d10f06 0x183c6128af48273 0x27c02041d18bfe) (w 0x854119819f0866 0x4e401681d10bfa 0x13444ef84ff09f6 0x4a44598a15157e))) (q (q (w 0x9fc243851d0a42 0x17c5788a4515de 0x239408b886b1a22 0x5a4083812b0abe) (w 0x2be409b848f0b0e 0x20542fe4041827a 0xe3c1f481d10d7a 0x22cc02084d7075e)) (q (w 0x2bbc13f84870a3a 0x3444522848f0b0e 0x1484083811710d6 0x239402f8af1026e) (w 0x5a409581290abe 0x260455f813d15f2 0x2e4450a816b0b3a 0x223447c890f157e))))) (q (q (q (q (w 0x41c688811710d6 0x5a4095855f11ca 0x4f402f8af115f2 0x28540b589808083) (w 0x23e44878abf1722 0x41c08b886b111a 0x2be4095855f11ca 0x5a4688805f15e2)) (q (w 0xb8412b409f827a 0x2e4457c8a1502d6 0x13fc4268af1157e 0x10459e8ca1013e) (w 0x2234472886b00be 0x45c2af890f11f2 0x5a40838d110256 0x2be45b0813d15f2))) (q (q (w 0x157c4264041827a 0x27e3598d3080bf 0x2c7c09bc6010bcd 0x2e440fe83150e76) (w 0x28c209cc339157e 0x4e413a8b03004e 0x2cf42bd8041157e 0x2bf413f8ae08273)) (q (w 0x7f419c813915e2 0x2afc5c8804100d6 0x2a943224139967a 0x1c543e28acf0bd6) (w 0x2b8a09ec57b15fa 0x124458e844716be 0xcbc19582b1053a 0x1ac578813d03e6)))) (q (q (q (w 0x2e4450a804102ba 0x74657c8aef157e 0x136426a80291695 0x95e27f8182842b) (w 0xe0c57983b909ae 0x14ac0a685590e7e 0x2cac03a80530a4e 0x285410a848702ba)) (q (w 0xcc457c8af50082 0x9c67a82d687d3 0xcac149833107d2 0x7440ae816b065e) (w 0x1d3c57a81390e52 0x191455488030fd6 0x10450a821508e2 0x7465778b3d0af6))) (q (q (w 0x2c7c0e881f3026d 0x85423886450fce 0x2bbc59e857b0082 0x14444d413795ea) (w 0x4dc13a832f0652 0x2afc57781390e52 0x2bd450a804102ba 0x1fa402f41378bb6)) (q (w 0x25f43a28aa109fe 0x136c57e8717130a 0xa416c84d715e2 0x7cc0288b2b004e) (w 0x1ac0b58275065e 0x2cf455f8b9102ba 0x123c57a8aef0922 0x2be40208a15042a)))))) (q (q (q (q (q (w 0x16a41df85768273 0x14ac3588c670b82 0xfe402f852705ca 0x196c32e89df09fe) (w 0xb140c6837b0b1a 0x27dc32286431542 0x291c4be8a0116a6 0x1c5438b871b159e)) (q (w 0xcc457881b715fa 0x1ac0b5832905b2 0x22cc55f8b9102ba 0x2bd45778471167a) (w 0x4e42478137171e 0x135c26d802703e6 0x12440288b2b0052 0x28540208af9042a))) (q (q (w 0x13ec2eb869880bf 0xad438b897d1542 0xa7457e81a1055e 0x2afc5c8806b15e2) (w 0x2bd45778491167a 0x2be40208215091e 0x2b4457941d189b6 0xa2c16d800905f6)) (q (w 0x136c02f81d105ae 0x2cac013802909ae 0x22cc0f98051041a 0x2bd4577849108e2) (w 0x8542478137171e 0x17e09c8af90082 0xa426b84db1311 0x1cfc2958cbd1656)))) (q (q (q (w 0x190c55487f51006 0x12442388b3d0caa 0xcc409c8af515de 0x4dc5c7805f0656) (w 0x57457c8215091e 0x17f209cca150082 0x7461fc8527085a 0xe3c4ef88bf16f1)) (q (w 0x4e457982e583a2 0x121c459815d00be 0x123c09b8b8f0b0e 0x2be40208a15042a) (w 0x4dc1728b8e80bf 0x22cc0ae848f0b0e 0x10457c8215090e 0x2cfc55b4137942a))) (q (q (w 0x2afc5c881b704fe 0x309c0138cba8273 0x2bcc32a813885cb 0x7cc57082468273) (w 0x6dc13f8139026e 0x1ca419c82e515e2 0x2e440358af500be 0x12442388b3d157e)) (q (w 0x10410a848f15de 0x136c649405f95f2 0x268c2df80af0b52 0x2bcc59f82c50e56) (w 0x9fc5c88b3d036e 0x2afc24882e515e2 0x10410a848f15de 0x1cd2057c72915f2))))) (q (q (q (q (w 0xe3c4ef8643117e 0x2e3c3938b99159e 0x5740358975058a 0x6dc24384711166) (w 0x2bc413f8b91167a 0x2bbc55f849105ca 0x10450a8215091e 0x17c057872915f2)) (q (w 0x277c45f869e826f 0x7f409e4139871e 0x4e45cc8b8f027b 0x9fc057813705b6) (w 0x1ac39482e515e2 0x22cc55f8b9102ba 0x2bbc2488487167a 0x10450a8215091e))) (q (q (w 0xcaa057caf900be 0x14c0288527013e 0x135c34b80291656 0x5741c789df117e) (w 0x123c24884871166 0x2be40208a15042a 0x2e64312409f815e 0x28540ae8abf013e)) (q (w 0x27e57c805f0082 0x3dc59f82d715e1 0x135c26d850912fe 0x14c59580270052) (w 0x5ac1c185470a4e 0x2cf455f8b9102ba 0x285410a8491090e 0x2bcc57c805f0082)))) (q (q (q (w 0x2afc3124137813e 0x17c43e886b88273 0x267a1f4c32b0652 0x89420c86570cb2) (w 0x18d432181b10b22 0x9d4122896d0c62 0x26144b98aa9153a 0x7cc3a2874b065e)) (q (w 0x97438983710312 0x16fc09c83e90662 0x2e440ae806b02d6 0x2bbc2388b3d157e) (w 0x2bcc057805f091e 0x4dc1c783bd013e 0x2be410a84871166 0x1a2202fca150082))) (q (q (w 0x157c415409f8caa 0x4de1958728815f 0x136426a83ad0895 0xeb45cd81828273) (w 0x22cc52085470a96 0x14c02f852700ea 0x28540208af902ba 0x7f41988136875b)) (q (w 0x28e45238243168e 0x2bd45a887df0faa 0x14ac30c8b8f075a 0x28540ae806b0a4e) (w 0x144029805f15f2 0x11a455f8b9104be 0x4de0208075015e 0x34bc0fe8619171d)))))))) (q (q (q (q (q (q (q (w 0x2bbc03583391606 0x2bc12f8027091e 0x4e42488b2b00f6 0x28540ae88b300be) (w 0x2e44020813715f2 0x30ac19543ad957e 0x1d3c51c824303e6 0x16ec2de86310fbe)) (q (w 0x18645c785810c02 0x5ac57a83ad0e52 0xa4013848f00d6 0x2cac03d80af04be) (w 0x22cc02f81390922 0x4dc57c8a1502ba 0x2be55f8b910082 0x149c211847d0ced))) (q (q (w 0x16ec45f838f1482 0x328401480270b02 0x124459580af0c32 0x4dc09c848f090e) (w 0x57457c88b300be 0x1c4a02fca150082 0x1752057c1f30662 0x1f8c1224137917e)) (q (w 0x208c59a81b704fe 0x218c51888a30af6 0x2ce424980c904be 0x1ce450c86d51676) (w 0x234041806b157e 0x113c26c84710c3e 0x4f209cc04100be 0xcbc444413d84fe)))) (q (q (q (w 0x28cc3d6876b027a 0x299c0c981911632 0x4e45a78a130efe 0x1ac30d861f089a) (w 0x2340438a1502ba 0xca2020c04100be 0x288209cc32f015e 0x24921d6c041157e)) (q (w 0x5ac5c283e98c36 0x15740208b07142a 0xafc06a441b88d2 0x1afc0ac84b10186) (w 0x152c2ff805d15ae 0x17a404b811702f6 0xcdc3e286eb10da 0x1c4c38a871b0662))) (q (q (w 0xffc49281fd0486 0x149a02ec16b07be 0xfa2223c1170a96 0xcdc38983e983fa) (w 0x174223886d0897 0x5ac531841b1256 0x1044e68b07142a 0x11a41d6825f0aba)) (q (w 0x113630f89228837 0x16a227c245036e 0x298420d447d83e6 0x287220dc041139a) (w 0xb4c16c82db035a 0x196e0b585290192 0x7f416c829311cd 0x19de1228243035a))))) (q (q (q (q (w 0xdc447383311561 0x1f4c5a8892b00ba 0x249433b89850e8a 0x97c0b5865b07fe) (w 0x3324194405d82ba 0x14ac26d85768cb7 0x196c064852507ba 0x2d4401785bd1256)) (q (w 0x27dc3e98099161a 0x248438d89850dd6 0x1574492846904be 0xbe12f855d089e) (w 0x2c2429480c90271 0x21c0ae816b005e 0x287c12f805d11a2 0xeb4234841b011a))) (q (q (w 0x2afc50a8b07139a 0x2c1a017c0410aba 0x113209cc0410c36 0x234424a8927027a) (w 0x298c09c8ad7124a 0x23450f805d005e 0x5ac234841b02ba 0x1044e68b07142a)) (q (w 0x112a017c55d075a 0x1045838a1502d6 0x239a02ec3ad04ba 0x5f4436805d14c2) (w 0x2854017882d0106 0x157402089cd160e 0x17630f8584805f 0x27340958c65005d)))) (q (q (q (w 0xfa418c41398082 0xcdc1b887451332 0x5ac083811710da 0x4e453189cd160e) (w 0x28541d6855d04ba 0xbc03581690082 0x106257849a805f 0x1a6209cc1ad0481)) (q (w 0xcf418a413d896e 0x6b45b2433d84ee 0xeee1e683ba875b 0x2f5a1eec57b0c81) (w 0xc7414d43e98cd2 0x1ae421082b10bfa 0x17f220dc60f0d6e 0x1adc35c851b063a))) (q (q (w 0x112e35a8b12863b 0x112c35d831f0a4d 0x278418e85ef0be2 0x277c1eb80950d32) (w 0x192c064841b071e 0x112e63686690c9a 0x166414d831d07e1 0x106c636844b0352)) (q (w 0x19a4326864b0192 0x18441aa86b8863b 0x278415785971002 0xc7434d8ba10d2e) (w 0x19a4326864b0192 0x246c5db890c863b 0x106e1cd844087e3 0x112e234845d1055)))))) (q (q (q (q (q (w 0x118431a444d8c6a 0x146e38c8246889f 0x90c4c287d30899 0x1ec03585bd12ce) (w 0xbc000457782d2 0x308c30d85770bdf 0xa6c0f982110646 0x3241eb85d70342)) (q (w 0x304a108c64d0c96 0x54c1b1457788ba 0x17c62bb83f086c7 0x10b4218836302d6) (w 0x2a7422646778bfe 0xcc44b383710e96 0x328c2ba46b380f6 0x1acc01646d588ba))) (q (q (w 0xff41b1819302d6 0x19dc2fe8421084a 0x13fc268805f01aa 0xc740e8832b012a) (w 0x67c3c185bd09b6 0x175c0d0829b03de 0x186c30e864d0192 0x192c63683d7071e)) (q (w 0x49c0cc405f8b2e 0x254268815d005a 0x3240d0829b18da 0xa6c095864d0c96) (w 0x193432580c90342 0xa6c095809483a3 0x17c32680c90342 0x192c63685d70422)))) (q (q (q (w 0x17fc2f8436387ae 0xfc436a83df0bfa 0xd8c247816700d6 0x16f426d831d03a2) (w 0x17c30d81ef0f06 0x192c1eb82110bae 0x14c428a41d18b2e 0x6dc498895506c7)) (q (w 0x1f4c51c8a05048a 0xd8c47043f18fbe 0x1f4c1f88a0511a6 0x1ec4b3844d020e) (w 0x59c027819300d6 0x192c0648471063a 0x4ac0b580010c9a 0x17c30d85bd03a2))) (q (q (w 0x193406481a10536 0xf5c108861d0bae 0x17f202fc02f0c96 0xc044008613041a) (w 0xe0c1c583f90a0e 0x14ac07541d1855e 0xc8c48885270736 0x142c2ed85fd0c36)) (q (w 0x84647f88990b32 0x2484108852102c5 0x141c1c780f7127a 0x3244f081d109b6) (w 0x110c035802c83a3 0xe6c264878913fa 0x1ac3c8421189b6 0x27f44fb843f0aea))))) (q (q (q (q (w 0x1174162872b0e5a 0x84446888b9036e 0x2d02108c2db09b6 0x215c1b1c0df17d6) (w 0x2d021f8c92311b2 0x21340db82c50db6 0x84445b88cf1216 0x64c30e8ab307e2)) (q (w 0xf7c290840507fe 0x32416d847104ea 0x186c1b1884c8423 0x21b1c8cf1216) (w 0x14ec57643fd9666 0x238422e80eb19f6 0xff444188cd11aa 0x28bc39789fd0f3e))) (q (q (w 0xe6c264878d0f12 0x14ac63140eb89b6 0x117439689f70ade 0xd8c07588d107fa) (w 0x84430e861b07e2 0xef41e6850307b2 0x176c285848f03a2 0x11c413a831d0c6e)) (q (w 0xbc16d8c6d09b6 0x32402f869913c2 0x59a075c64d0c96 0x21444e581631596) (w 0x4540b141d182d6 0x14c4299887d0423 0x15bc2ba816b03a2 0x271c1fe41d188ba)))) (q (q (q (w 0x9740bb837286c7 0x211c0e887ab0e9e 0x278416d88cf1162 0xfc60bb87e887b3) (w 0x215c0e887ab0e9e 0xf641b189131182 0x25427f861b0c3a 0xb6c4f0802f01d6)) (q (w 0x9d418e805f0d32 0x136c326864b0192 0x14fc2b8405f98da 0x17e30c805e81d7) (w 0x165c30c88bf16dd 0x10fa0e8c05f0d2e 0x16843ef436388ba 0xd8c226891b10d6))) (q (q (w 0x31343bc43d992ce 0x1ec0b5802f07b2 0xacc01680fd00d6 0x64c181833106a6) (w 0xf7c29084050656 0x200410685bd05b6 0x3244f08597055e 0x97431842b39566)) (q (w 0xff6095832a87b3 0x25415985fd046e 0xe141e783db03a2 0x187430d861916de) (w 0xabc2cb8801041a 0x1a6c5d0869713c2 0x192c064831d00be 0x2cc4360405f8c9a))))))) (q (q (q (q (q (q (w 0x2222159c33903a3 0x1136476800d0012 0x59a290c12b065d 0x3c22645a18116) (w 0x17c6093832a889b 0x184e28e84af0939 0xb6233bc7030afd 0x2f044ed46b38396)) (q (w 0x48c0b446d58c9a 0x1b8606282d88db7 0x1354375c0f702cd 0x1c4e15b83268df3) (w 0x318238ac0c70c9d 0x12bc24c471782fe 0x1ae421686168e4f 0x1cae4f187298d76))) (q (q (w 0x12e435e82350c2d 0x5a230bc72b0712 0x18642c0472b8116 0xabc38945bb8b76) (w 0x1cb631188ce8e27 0x1cd60f381e104a5 0x1ce6298853310f9 0xac01386eb09ad)) (q (w 0x48c191819105b2 0x123c098473b80aa 0x22c14f817b0df2 0xbd400386b30b42) (w 0x1e362c4864c8f13 0x1e4643d84f3107d 0x1ef649b84f310a1 0x1f5626a86930c95)))) (q (q (q (w 0x6aa3f1c6211699 0x10f23f3c6d30f62 0xf9c21f47eb87ce 0x20562498b4c9017) (w 0x22c04080850021 0x2d540158cbe9047 0x226e064832e90c7 0x228e03a807b14cd)) (q (w 0x1ce4437853f1271 0x22ce5a189168e73 0x20e2460c65512ad 0x1ae2461c83d0caa) (w 0x15ec46c48c98cd2 0x25d6125871292e7 0x25aa4bfc351064d 0x194c61c498193fa))) (q (q (w 0x1c5638a8c029357 0x9b40e2807d04a5 0x1a6c1eb878280fb 0x1e0c34f426d8d32) (w 0x9b433c84b7070a 0xa9c20b88608cf3 0x1aac317822703b6 0x1272430c6310d5a)) (q (w 0x16fc31849c78cd2 0x3f24e6c25d1397 0x28ec21e49e18076 0xd5c634443d8992) (w 0x158c1f38bf09407 0x19d41a886b89427 0x28660178c14942b 0x145a50ec17718a1))))) (q (q (q (q (w 0x4842924a1f87ce 0x135c00383b89443 0x18043ec4a27893a 0x28ee1ac86ba8fb3) (w 0x1762522c9df191d 0x7b634a81ed07ae 0x9122ecc1fd0bcd 0x14ac35e469593fe)) (q (w 0xd7c0d2836094c7 0xd8630f85d686bf 0x29ce0bb82e11841 0x26962bd89a517dd) (w 0x13a642184e90f51 0x2a8627184e510b9 0x58a551c4f3109d 0x32414f46e18dc2))) (q (q (w 0x24a2552c2b50c8e 0x256a550caa11546 0x13944854aa387ce 0x1f4c3174aa7909a) (w 0x1f863f086ac9563 0x216a559c4e510b1 0x16143284ab789ca 0x2b060918a66957f)) (q (w 0x2b460b48acb824e 0x2b5e26983cf0d3d 0x1a5a56ec39b1719 0x166c1c685970a0e) (w 0xe4c62f4ae1870e 0x18ca1c9c58f06ea 0x1f4c571c52b165e 0x2bbe22e88ce95d3)))) (q (q (q (w 0x2bc61c183890a0d 0x1e0a309c0c70c25 0x3c40047838b2e 0x9ce2b082729003) (w 0x33ea273c56309cd 0x157c2bb4af38aba 0x2b5e27d8ad68aef 0x1d5a3fdca950ff5)) (q (w 0x1c67e4757871a 0x1fe62c987f895eb 0x9b219dc5630675 0x156c641426d9532) (w 0xe4e1cd839295f3 0x319a2f9c55f0be5 0x156c4fd4afb8b22 0x1d462c8875093f7))) (q (q (w 0x1712362c1870d89 0x159421e45c58b1e 0x100e2b08402887b 0x1f8a1b1c55f06c5) (w 0x157c67947e38c46 0x1c5614c871495fb 0x3422581c5471a3d 0x157c6434b078016)) (q (w 0x2c362b18bae9613 0x1e22587c54716d1 0x4240584789800a 0x117c03684408163) (w 0x10322aec55d0736 0x113228fc0570a3e 0x19ec326444d91da 0x72c65d4b139782)))))) (q (q (q (q (q (w 0x2c8e29585249633 0x169a592c22d133d 0x1461e4b2b8af6 0x15c2598c169165b) (w 0x7c0de4b3393ee 0x246c22f883c837b 0x207422f886a966b 0x2ce61cd85a8966f)) (q (w 0x2cee43688051255 0x74a59ec0c5053d 0x255259fc29f000e 0x135a5a0c91b0736) (w 0x7341364b438772 0x2d2e0638650839b 0x5a416982b51679 0x7360e682d6967b))) (q (q (w 0x2d964aa85bf12c1 0x17325b4ccd502c5 0x63c16b4287850e 0xb5c0e5818e96f3) (w 0xaf615e8698971b 0x2e3e4a885bf12b9 0x2e464a785bf12b1 0x24006800f0f51)) (q (w 0xf9c2f54b939292 0x2b7622f8adc975f 0x1b52224c4490d19 0x11ec31f46d5852a) (w 0x94c166832697bb 0x34007819497d7 0x20025f8c5950012 0x3c0c74c138516)))) (q (q (q (w 0x1d0637f87409847 0x1a22612c65511bd 0x123c3254c2b8b7e 0x30e60908526986b) (w 0x30f660983530655 0x1ed65a387b516a1 0xb4a61ecc3d065d 0x1d72620c1c71826)) (q (w 0x9c16b4c4d8f0a 0xf541e9869e98a3 0xeae1d5845087a7 0x1cfa62fc4711645) (w 0x26ac357473f981a 0x1e5c40189ab8a2a 0xb1a632c98b131e 0x1f843204c6784fe))) (q (q (w 0xbdc17d8bf08fc3 0xce413f87e098d3 0x320e1a883288fc3 0x1a6a5a4cb4917ad) (w 0x337c3274c878606 0x3c00481909947 0x34004888e997b 0x233a664c911001e)) (q (w 0x1a62679c913036e 0x7f446d4cf58cd2 0x2e8c4244cf99196 0x14cc44b4ba3805e) (w 0x5c40084cfb8f3a 0x5b440d4cfd8f3a 0x202c467417182e2 0x34008480b91b6))))) (q (q (q (q (w 0x3c004876a9a13 0x10fa49ec93d001a 0x1b024ffc24313fe 0x6dc4a945df8bbe) (w 0x123c6864d1191be 0x9040228d069a1b 0x194c5be4d07848a 0x2d4c34489d70b4e)) (q (w 0x32a25bec97d1402 0x9741b84d1f8522 0x34be13e82ca9a47 0x11ec2464d318166) (w 0x21b42a586ba891b 0x1a5a69dc92b123a 0x253a69fc59b0b2e 0x110421f839b07ce))) (q (q (w 0x9be0f3826e9a87 0x288a610c2e31841 0x288e2fe8b030c3a 0x2d9a581c2950c9d) (w 0xbc4c74b67834a 0x351e29b875a9a8b 0x1aba6a4c2f11931 0xd1c60c4d4b8ad2)) (q (w 0x353608989ee9833 0x2040b34d4f82ca 0x354e6a287449aa3 0x33926aac16b0421) (w 0x13bc3ad4ce588c6 0x1e143f84d5789d6 0x13ac15686651ab3 0x356e1b7868d0d12)))) (q (q (q (w 0x18bc4cb86031aad 0x1dba6abcbef153a 0x14dc3ae4d279a4e 0x35643314d5d8a76) (w 0x194c4c84d598556 0x2fee2778bfa9323 0x275a6a3c53b1a8d 0x73c16b4d5f835e)) (q (w 0x195433087e69ac3 0x358e51e836e8fcf 0x90412180170381 0x35966a983728383) (w 0x316a00dc01b037d 0xdc44e283350666 0x32cc2b741bf84ba 0x32ce08a832a98b7))) (q (q (w 0x359e36587070381 0x2eac0e084ab1311 0x1b2c51c84eb0e0e 0x6fc19a86c10eba) (w 0xbbc175837103fa 0xbbc57d41bf938a 0x35a604081648383 0x16fc4da81bd0b4d)) (q (w 0x183620e860c837b 0x179a6b5c5330edd 0x14c42b94d6d963e 0x35c638b89ee9adf) (w 0x263c4018cdd1755 0x35ce0898b7a99bb 0x2af64c78cdd1579 0x33763008d6d17dd))))))))) (q (q (q (q (q (q (q (q (w 0xc5c6bac10714dd 0x113a6bbc27f1332 0x27cc436444f84d2 0x21441689ef02de) (w 0x5be0b580810116 0x1ab46bccd451005 0x24943298d7b8c02 0x239c19c861d0f1a)) (q (w 0x19445e084989afb 0x2abc2bd8d389783 0x5a4042861d124a 0x35dc18b8a17020e) (w 0x1d144cc8aa9131e 0x249c13f833906de 0x15da50bc92311a2 0x1a6c34c84db0b7a))) (q (q (w 0x18042bd87e10ca6 0x188c30e890b124a 0x249c50b82db147a 0x15de49188e711a2) (w 0x5be0b5816f02cd 0x15de6be86210aee 0x1f8652387931355 0x24924d5c4691add)) (q (w 0x285e30e8469170a 0x1c22554c17f105a 0xce413a8d39902e 0x2872554caa9005e) (w 0xbc554884f05c2 0x239c2bb833911a2 0xd6c366416f82de 0x17fc531457786b2)))) (q (q (q (w 0x2a744fb86330ae6 0x313250ec74b0e9a 0x19a46b14a6388c6 0xbc36086bb0e9e) (w 0x358e29987b89553 0x1b2a6b7c4a30ccd 0x188449147078e0e 0x8dc36c4d778af6)) (q (w 0x339e3298ce68db3 0x19a43c64d7d8a4a 0x360601786c09aff 0xb846c1cd5306dd) (w 0x34e26c3c84f1b0b 0x16846a74d39805e 0x4444f74d4f86fe 0x16846a78163010a))) (q (q (w 0x35926c4c17b1a9f 0x9a45394d8b84aa 0x36360be802f105a 0x353a6c7c10d183d) (w 0x23446c4884f1b1a 0x363623486329a9f 0x353c43682690e09 0x5fc416802f11ce)) (q (w 0x35fc36c8c289b23 0x23446c88d868db3 0x239c6a7886d066e 0x1b6451e8d829aff) (w 0x21b419b816f1256 0x1c226c3c8e71a9e 0x9fc69c4d91805e 0x23446bf8d87124e))))) (q (q (q (q (w 0x239c6a7886d066e 0x5bc554892a9a73 0x239c6a7886d066e 0x35f435d4aa99a72) (w 0x1bbc0838b8b0fca 0x249c13f802f0e12 0x24ac4688d391552 0x353c436833702de)) (q (w 0x19a435d416f91ce 0x21b40b9816e9553 0x9fc384416f9a9e 0x188c5e2890a9717) (w 0x353e01781731a73 0xbc42781771a71 0x34e60b7852b1b12 0x21b40b7852b1a9d))) (q (q (w 0x2e0431a416f9a72 0x34e612e8c729703 0x11dc38b81111a99 0x5e4436884f105a) (w 0x15fa6a6c17302ee 0x7412385ab03fa 0x1c0c37880e7002a 0x1d5413b827d1792)) (q (w 0x91e0db82c50592 0xbc495825d1571 0x239c0b788b9147a 0x9f408587089a9f) (w 0x1b2c5f186c3123a 0x7ec0fa806b00e2 0x90412282df05ba 0x224448f88fb1572)))) (q (q (q (w 0x1b0451c81b70672 0x35f41b582469afb 0x5ac0b9817710da 0x1cbc51c8891123e) (w 0x34e43778b530d82 0x35f6491861b1216 0x35fe49281fd1a81 0x1b0451c81b71afa)) (q (w 0x34c43844d7d9246 0x9f6360872f04fa 0x3302698cd391255 0x1db41e1856f0a62) (w 0x1a7c369828709b6 0x18cc2de860b0c12 0xb7c16e845d0c6a 0x224448f8ab905b6))) (q (q (w 0x27dc3bb859d0cfa 0x176c4c787d31316 0x34c46a6890b04ba 0x902698c92b1afa) (w 0x1b0451c8ab90586 0x24940fe825d0566 0xbc6a7892b1a62 0x5bc45c88d111ce)) (q (w 0x353630086309a63 0x15ba6a7c57f0b4d 0x7f40e84d7d89de 0x3524123836c83a3) (w 0x1d3c51c872f16a6 0xdb26c3c6c10dde 0x28f46c34d8984ba 0xbc448891f1252)))))) (q (q (q (q (q (w 0x32641234d8791a2 0x9d40e84d9386da 0x365618e8a75124a 0x1a642de85a70af2) (w 0x1bbc5a981b70cd2 0x9741224d9791a2 0x65c36780151b33 0xc5416581fb03ea)) (q (w 0xb746cb892704fe 0x2d4c6c982db05be 0x282c3a78a390e5e 0x2f3436086ef04fa) (w 0xbc448891f11f6 0x33d213ec8d1036e 0x361a6c9c5bd05b6 0x5bc45c88e704fa))) (q (q (w 0x1864492427d9a62 0x1b043a78d889b0f 0x365e0b788b9005e 0x365a6cdc23f06d9) (w 0x160c6bf4d9d947a 0x248c3608a391b2a 0xb0c0e88d869aff 0x248c6bf88d11b2e)) (q (w 0x5bc45c8d31005e 0x35bc3224d7f91ce 0x1fc42be8d6f8c82 0x361e36586d30e06) (w 0xb126cac2df05ba 0xc540fa8d951b36 0x282c567874f0e5e 0x9fc0e88bcd0d82)))) (q (q (q (w 0x224448f8d7f124e 0x5bc45c88d111ce 0x19f40178d310d46 0x365e2c1831c9aff) (w 0x9f613e8d7f1b39 0xb9c60a84ab0cc9 0x1b4c3f8824709e6 0x1d54187824104b2)) (q (w 0x1cbc4be8b5313ae 0x6dc36086ef1472 0x3502123c333066a 0x273a173c9d7061e) (w 0x24942f5804704ba 0x23ec1878b750c32 0x35fe4488335123e 0x17ac60f804b014d))) (q (q (w 0x2f9c30c892503fa 0x1b2c38181ab1afe 0xb9c0da81af032e 0x1b043e28a390e5e) (w 0xccc19a8637179a 0x24a451e82471246 0x34c4351802f04fa 0x239c468816f1172)) (q (w 0x29e47d891f1122 0x120c36781fb1b1d 0x19043228657016e 0xb9e3af8bcd159e) (w 0x307c05983f101cd 0x1c0c173857d03fa 0x6d40cb86cb0de6 0x1d3c39787551abe))))) (q (q (q (q (w 0x249c13f86c117ce 0x247c47d8247014e 0x5bc45c88d11122 0xcd40178d310d46) (w 0x24a4473827d0666 0x29cc42740a7947a 0x16f434b825d1a0a 0x152c04a85790b4e)) (q (w 0x19a4554854d0a9e 0x2ce0db802f1242 0x34ec25384ab140d 0x2dc32186530cce) (w 0x7ec18880150d9e 0x1b4c12082450fe2 0xb7c1b38365032e 0x249c13f87550596))) (q (q (w 0x28e43978b530166 0x2f3436086ef159e 0x224448f88fb036e 0xcd4198802f0d46) (w 0x19f419b886d0666 0x5dc59987c88167 0x3414492884f0bb2 0x1a5c2bc858309b6)) (q (w 0x153c2a585cf012a 0x17fc295854d1916 0x248433488c91552 0x3652073c923005e) (w 0xcd416283651a1e 0x152c597424784fe 0x434025891d0bd2 0x2ec61d8d3a85cf)))) (q (q (q (w 0x307c17386cf0216 0x1fc46b7857d03fa 0x65c36586d30e06 0x1cbc12381b5035e) (w 0x1b043e28acf1472 0x39c493827f179a 0x224448f88fb0166 0xcd4198802f0d46)) (q (w 0x19f419b886d0666 0x2344473827d014e 0x29e698816f1172 0x65c2be86590c81) (w 0x2e745c440b38f5e 0x902073c3850712 0x32414d416f83ea 0x9f61e385cc848f))) (q (q (w 0x24942df87d30ec9 0x1874491898f1216 0x24a401786210c46 0x44c0888a668537) (w 0x5cc38b816310da 0xdbc416884f02d6 0x2ae43a2825b1a92 0x239c19c802f131e)) (q (w 0xa6c45c8929014e 0x45c555429b9256 0x14fc48e886d05cf 0x13c53343f18a62) (w 0x58c0b3882d00f6 0xfc455e816b02f2 0x29c4738339005e 0xb6c49580a71886))))))) (q (q (q (q (q (q (w 0x24a414d82f1109e 0x249c1f8873e8a9b 0xa6c178884f0a9a 0x24ac19c802f1252) (w 0x16f4205429b91ce 0x1ab45fa85750ca6 0x1d345238a9d13ee 0xfc622e87470e96)) (q (w 0x102e380878f09e9 0x31ca27ac1fd0629 0x9d4169454d805e 0xc5405c87ca8de7) (w 0x34e445c40b98632 0x5940898b8c8e03 0xdbc0be89f305b6 0x180404083f11676))) (q (q (w 0x242c492882d08ba 0xbc311861d142e 0xa6c473892b0672 0x24ac0178701014e) (w 0xad433c43f191ce 0x2da46b8470184da 0x213c41682fd132a 0xfc40b5817702f2)) (q (w 0x1ae214dc0a70536 0x19121f8c2bb056e 0x356c1b9475f8af6 0x1ebe3a287f50f1f) (w 0x98c19987070379 0xdcc1b7857b04ce 0x1bbc3a287af16a6 0x247c49185bf131e)))) (q (q (q (w 0x24a405382c11122 0xf5c0f441bd91ce 0x322a0f4ca5519ea 0x295467a8aa907ae) (w 0x175c1eb869a8f5f 0x345a3e5cd150cea 0x1b4c4cb8bab08c6 0x34ac34f827b09b6)) (q (w 0x17042e1821f0c82 0x169c36686530b7a 0xb5c0d681c304da 0x29c448891f11f6) (w 0x2d4c5e68acf124e 0x281e47389230dde 0xb52453c8a71389 0x129c3324a17835a))) (q (q (w 0x6fa55cc6890d1a 0x6fe4e9846308ca 0x6fa55ec25d12f5 0x9744c787450fea) (w 0xa0c3f88d6e837f 0x76402386c50da6 0xdcc2f589cf0482 0x1d143e28acf1436)) (q (w 0x15ec4c78bcd17de 0x224448f88fb124e 0x152c04a4b3b83fa 0x39e33480e71552) (w 0xcdc199886d1676 0x248c2c2897b066a 0x97433e86a31242 0x19d43944b3b924a))))) (q (q (q (q (w 0x1c5c02789ee9877 0x343e4f9816302ce 0x15ec5e687c50bd5 0x213c687882c9a2b) (w 0x5cc0bb817910da 0x2ba43b74d0f82d6 0x11744bd8331131e 0x186c45c890b04ba)) (q (w 0x355c6704ae98c3a 0x16fc4bd82ef05d6 0x248c48581bd08ba 0x23ec45c86210c46) (w 0x33864948891123e 0x224448f88fb037d 0x24a40dfc0a70582 0x274a670cce111ce))) (q (q (w 0x6f422e898f06ca 0x22e431086231216 0x6fa0decce11252 0x6f44738929005e) (w 0xbc57489250d46 0x281c33a8b80837b 0x249c4c78d770fa6 0xcdc16d886d0f5e)) (q (w 0x315450e837106e6 0x6fe22e88e71242 0x2e0617d81c305ad 0x281a2bbc0a70aee) (w 0x1a6c503cd770cea 0xdbc36c82db124e 0x265c3a2852b09b6 0x1884492898f0ede)))) (q (q (q (w 0x242c2bb833108ba 0xbc57481bd0c46 0x281c49345778536 0xdbc55486bb05b6) (w 0x263c3b787450a56 0x39e49080e68db3 0x1e142ff8bdf0eb9 0x12941998c7f0d7a)) (q (w 0x1b643e987c50a56 0x35dc5e6876f132e 0x247c47d8927131e 0x1b6649188e71122) (w 0x2a741b78d9317e9 0xcdc3d587a50e9e 0x17fc295886d15fa 0x1b644648aa901ce))) (q (q (w 0x242c22e81bf0aee 0x239c2c486210c46 0x6f40178ae9124a 0x2af445c40e78536) (w 0x6fe198802f01ce 0xb5a2bbcb3b11cd 0x97409cc7190272 0x117450e89c505b6)) (q (w 0x15dc30f890b04ba 0x39c45c81fd037e 0x239c5748925037a 0x343c14d802f014e) (w 0x6f61f38b2881cf 0x6fe43c865510f9 0x24da14dc2e310c9 0x333a2bbc9610a62)))))) (q (q (q (q (q (w 0x136c52f46d9841e 0xd3e3a0834e8e33 0x21aa3a0c4db0201 0xe6c5664a07869a) (w 0x191c324805e943b 0x2ba61ed803e80bf 0xc264c787450611 0x141a594c45f1219)) (q (w 0x1a6c34c84b507ae 0x313e2988c4e9677 0x2a4e5738a93108d 0x1a6a62ac00d1979) (w 0x25265ec67505fe 0x6dc51b4ccf8cd2 0x33865888630946f 0xbbc1758349032d))) (q (q (w 0x345e12e89c506e2 0xc9a54aca951289 0xb8c4124a5994b2 0x17dc65a4d319076) (w 0x97460e45f780b2 0x30745ca8afc983b 0x2bf45ca8bf4996b 0x2fc25e80d6972b)) (q (w 0x11743ba8afc897b 0x20f4298882e9a77 0x2bf44fc89c49aaf 0x14f429c875c9ab7) (w 0x35fe1a2836e9ae3 0xde447e8b0d1205 0x6dc34a841a9b1f 0x364e13a87088d2b)))) (q (q (q (w 0x3656486810910d5 0x366e2c9858f0d0d 0x36760d682db05ad 0x145a6cfc24506e6) (w 0x2f343b787930822 0x18c0ab4da18a5e 0x346098c8280c7 0x1c6e599871a9b47)) (q (w 0x3422599cc191ab9 0x2002684c009001e 0x2edc4704da5856a 0x18e1ad80629b4f) (w 0x5526d4c0d101f5 0x267a6d5c0d106b2 0x2bac4ac4dad8a5e 0x36be00283b895d7))) (q (q (w 0x36c6308835b1191 0x30823fcc3c70ff1 0x11744554db384ba 0x36de0b98a869b6b) (w 0x36e60b981791039 0x4e26ddc1ad0bbd 0x73c0ca413983e6 0x11646be4dbd8b0a)) (q (w 0xbfc336869a9afb 0x2ce60db8b388cdb 0x36fe17184e30d19 0x24526e0c39b0b55) (w 0xa6c43d4dc38c02 0x233c17189188537 0x204c1718b929b8b 0x372616e86d29b8f))))) (q (q (q (q (w 0x372e18085d10d31 0x37361ad83590899 0x1c126e7c11302bd 0x152c35e4dd182e6) (w 0x138422c89969ba7 0x375e0b9886a9bab 0x24b444a88fd133d 0x256c29889329bb3)) (q (w 0x42c08686ce9bb7 0x37761aa8800821b 0x1cda3a9c4750ea5 0x6dc595473789b6) (w 0x253c61589589bbf 0x23d40fe89589bc3 0x37964008bc09bc7 0x2d1a6f3c1ad03e1))) (q (q (w 0x2cec35d4de99006 0x3c5f88de49bd7 0x213427989189bcb 0x37be27988f49bdb) (w 0x3422239c2f708e5 0x5d440e4d099066 0x25820b8c171107e 0x21226f8c85f09e6)) (q (w 0x14fc43d4def9bde 0x21ac29f891a9be7 0x37de20683aa9beb 0x37e642f84e51255) (w 0x37b26f9cdf312c1 0x37ee2b8857308ba 0x20ba6fec4e510ad 0x217a6ffc90d00da)))) (q (q (q (w 0x355c0ba88510a62 0x302e550844b1816 0x370e48d8dc30d61 0x5440ab84bb01a9) (w 0x55e4008a7482a3 0x141a25dc3d706c1 0x33d452a8c6d0ba6 0x1c8625587208ba7)) (q (w 0xb5c26c802b1699 0x276e41089da9c03 0x142233dc8210cf5 0x11746fa48218712) (w 0x21d2701c5710aea 0x256a0dfc1bf1312 0x1d72702c8f703fa 0x381e231846509da))) (q (q (w 0x222c65d802b184d 0x266c46189889c13 0x2461148c39076 0x14cc435400d801a) (w 0xf342844c23921a 0x2ac21e6c4d509b2 0x26a4584898f0d4a 0x1c82352c45d0b7e)) (q (w 0x26a43fa846308ca 0x16fc4c789971756 0x2ac66dd82d08e43 0x36ee54c867905ad) (w 0xb5a705c02b03a5 0x230259fc2d3167e 0x11a45a848c18c02 0x383e12f877c9c1b)))))))) (q (q (q (q (q (q (w 0x380e4c7879f1c05 0x20ea607c601181d 0x10045bc4d8d9b1a 0x384e55989249c23) (w 0x302e2258c0b132d 0x239a525c1131495 0x20f270ac84909ca 0x31445bc4e0f9c1e)) (q (w 0x58c0b381131c2f 0x383e5b28e0e9c33 0x2c5a70ccc431c31 0x35845bc4e1b80ea) (w 0x387e32a89a89c3b 0x1ea2710c8a302cd 0x2462711c76b086e 0x147a712c83b00da))) (q (q (w 0xafc25e451f8842 0x12f62cb8d0c857f 0x106a6e6c3571b99 0x158c3f5441b8aca) (w 0x1fae2ad8d628acb 0x35ca6b1c17b06fd 0xa2c5a44d7382fa 0x2fee2af8bfa9693)) (q (w 0xa1a4d5c55b1355 0x6343f342878b1e 0x328e14c8ca28fcf 0x350a306c5910c19) (w 0x62c5ba45618ac2 0x19e654c867896eb 0x35f2380ca990e01 0x158c50f455f8abe)))) (q (q (q (w 0x1f9e2c987e68ac7 0x288a2adc55b189d 0x117c21f4a1f8c1e 0x313e22f841a9447) (w 0x22ce48988b31311 0x33a2461c4691185 0x2abc24d84af0712 0x4ac4318ad09313)) (q (w 0xa465f486382ba 0x14cc40e402998ee 0x16fc3be4cbf905e 0x23bc47a882704be) (w 0x33a6708852684bf 0x8622f6c5ed0b09 0x2cc45a6422f845e 0x2da470b4b31842a))) (q (q (w 0x350e0b18167009e 0x38726bec9fd0835 0x13a47114e1196d2 0x17745d48b6489d3) (w 0x388e1cd89309c2f 0x64a713c4cd04e6 0x138c4734e298526 0x177470b8b8e91cf)) (q (w 0x38ae271892a9c2f 0x23d2716c72112a9 0x7c1d144498892 0x17044cf401f8b4e) (w 0x136c63743a38b86 0x38be5ce87fa98df 0x2e4e36684e31725 0x24da718c8e711e9))))) (q (q (q (q (w 0x6b45484e338a66 0xeb42d54e358722 0x135c23883910c8a 0xf9c4ff43ad89aa) (w 0x25643008d8c93ff 0x230c4cb4d8d92c2 0xeb2461c6ef12fa 0x387c47943ad8af6)) (q (w 0x27a71bc8f711de 0x37c43fa885b0b7e 0x385c4c784f312ee 0x193c25b83cc813f) (w 0x12de2498bbf052e 0x210a71cc45d0835 0x210a71dc76b158a 0x26f439c4e3d85e2))) (q (q (w 0x2eac2958d731c06 0x38fe69c885e937b 0x217c42b8e1f10b5 0x2a84720ce1705e2) (w 0x39160bc88229c87 0x59409381771085 0x5ac529816b1c8a 0x39260bb88489c8f)) (q (w 0x2c4c675824f1785 0xa542c4878d0daa 0x16145a48b129787 0x2dfa589c29517f2) (w 0x2f0c4d3c295134e 0x23925e1ce431693 0x31cc12f4bf98c46 0x26f40008e0f04ba)))) (q (q (q (w 0x2edc69c88e884bf 0x33ae4848e2c937b 0x263c3fa8d9b137a 0x2a845e1825e937b) (w 0x21fe24a887e84bf 0x19ec16a81a103a5 0x21fc08d8e0313b6 0x125432786510b0a)) (q (w 0x26f412f8e3b052e 0x390c5e186370002 0xce46a441d39542 0x188c472891b109a) (w 0xb5671e84e884bf 0x263c3a28bff04bd 0x2a840e98bc304bf 0x13a672389a683a7))) (q (q (w 0x2a8403a80871815 0x2dcc16a467b82ce 0x13a4073816b132a 0x19ea43fc1d31c86) (w 0x5c233dc085162e 0xb544f981670102 0x13a4073887f0cf6 0x74e72181d302d6)) (q (w 0x70216ac2931461 0x2af404f87b3054e 0x2104425885b0caa 0x13ac2778df112f2) (w 0x7060008e4109e6 0x214c42c860110c1 0x25dc6f8896d12de 0x1a1434184f309d6)))))) (q (q (q (q (q (w 0x39043e9880316a6 0x13a64c786ef013e 0x5ac33dc99514cd 0x13a430e82d50382) (w 0xce46a541c19692 0x37c440186831c7e 0x263c04f84f31bde 0x13a430e8e410002)) (q (w 0x148c02b8e3a813f 0x14ac24784b70a4a 0x27c31b8bab137a 0x27e0e0800103a6) (w 0x27c0b58b730cf5 0x39140638214813f 0x5ac0b38163011e 0x7040e9809f04be))) (q (q (w 0x31cc5dc8784813f 0x3394671875d0ad2 0x263c54e87451006 0x21044258bef0672) (w 0x37bc6f8897910a6 0x27c27984eb09de 0x39140b3409f8382 0x387c50741c182d6)) (q (w 0x230a0e9c77f0ed6 0x49c60d812702be 0x57e04f82d503a6 0x294a12fc909133d) (w 0x188c45944b782fe 0x57c4c78bff0fea 0x5ac52981c089d3 0x57e0af84e90cf7)))) (q (q (q (w 0x13a6450890315f5 0x13a430d8cd110d5 0x97a429cdb7181e 0x8b4429825f915a) (w 0x1a0c17786310b22 0x159c22e84630d0a 0x274c4e28331054e 0x13bc275825d157a)) (q (w 0x263c3e987450002 0x1d72429c2d514ce 0x1cfc44e89011832 0x16fc5b285cb0c12) (w 0x18d4319858f171e 0x214c2b4856d04ba 0x1f4c00084ef09d6 0x272a39fc15f131e))) (q (q (w 0x22944828951189a 0x19fc32a88c119ca 0x19fe27784eb0b26 0x16fc3d9c6010f65) (w 0x255a429c923124a 0x32023d9cb8f0f66 0xdcc6f087851aba 0x163413a82d305b6)) (q (w 0x18fc321818d06f6 0x214c26a84710f66 0x138c26d8bb90cfe 0x1fd43e9874509de) (w 0x2f34567898f1006 0x38ac1d6895a8cff 0x187433f895512be 0x2d4c5e68acf09b6))))) (q (q (q (q (w 0x57c39f867b0dde 0x195c3ad415f9692 0x119419a81971352 0x24244aa895f08c6) (w 0x34e44cb8abd115a 0x59c02781d2875b 0xeb40b589f302c6 0xbac12e8dd1037e)) (q (w 0x38dc70b8d9b05de 0x57c4c787f50002 0x238c4438afa83a7 0x1644116825f0672) (w 0xbac4e9863108c6 0x271455e868505de 0x13ac4c787d30e8a 0x135212fc25d09de))) (q (q (w 0x138c07384d71c12 0x74e0af81d309b6 0x1ab21d6c081179d 0xce463986550c56) (w 0x25ea342c95512a2 0x1d740cb8785066a 0x25bc4d484ab0eb6 0x366c34285bf12da)) (q (w 0xbbc175846308ca 0x2eac3fa880316a6 0x263c3778e17132e 0x6fc4f981c08d0b) (w 0x1a143fa816b02e6 0x57c0e98e37131e 0x19fe30e867e837f 0x1a1616c80c91975)))) (q (q (w 0x19fc19c86551a95 0x2a444aa88ef12a2 0x263c377880316a6 0x1a140d684d70722) (w 0x138c07384db09aa 0x6fe0e9815f037e 0x34e435489cd11dd 0x1f4c3fa8d9b19d6)) (w 0x18dc4c78abd1756 0x3a7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073959),(7,1026919682631073939),(8,657604719695413264),(13,10847144907794660253719),(15,487301631484064890391735115939970007236679),(20,8929206034601488801927),(23,95),(32,1089992620221554834),(38,8965964399367460831366),(46,15705333967),(47,9187573052623585460403),(49,76472675437228434505547921),(62,788223404620783751),(74,9003105606939157643476),(79,623996741686974281768070226014),(83,117660227911766),(87,6973639401789924311054),(88,58654213787730314096133783631901753373),(89,549957784193497929607120731413282958934050),(92,52174511276858908223245567086349860904),(102,212523165492200682788326650029407069528578917757329434),(109,76473745663674071132086487),(115,14362820694),(117,12987070829527897997341),(118,6715335505092050804790),(134,122407096840672632358789126),(155,136355080093911),(156,6789226071871476596783),(158,1121523865128444088),(168,465519862336850895076083253388),(171,626472924476817994559859818664),(175,623996741686992313209009938526),(183,11142099159290017587238),(184,85772108693537),(194,80273610948643),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(213,194621209362531),(222,109411771653779054783848495),(223,623996742129907825762016108638),(224,11745247265),(230,1121530459983372463),(232,3948026603128125538351),(233,5111768928499411003272143661555744),(244,9335174031210347692209),(246,15638143161),(251,2170465435547780508135207559380998),(257,133603213639863),(258,11621872155385632800794),(259,10994736881380184383498),(264,12550668445),(266,1035946125889749135),(267,1053944579064430763),(268,1053937981860438154),(269,1053944578930204810),(270,1053944579064422538),(276,12214255649),(279,1053939631262097546),(291,950361788171845811),(299,9187455948034801893520),(303,76169189369504295891099680),(310,1121530463070388391),(311,101716705263788),(312,11879694480),(313,12618090910408166268950),(318,13282196222757367849000),(322,11289668611578937106450),(323,297137347494716228791800496162),(324,2312442300355490579888528234397714),(326,101167352160403),(333,1116992773615460380),(334,1089971177462849682),(335,1089973376486105234),(340,819741454247182390),(345,563001634427650090),(350,1121523863249158325),(351,134700644655253),(362,8486344547653704114310),(370,73148498426729119146459279),(371,14698127513),(387,136351858475160),(388,423369154452783121),(398,9335174031210683580598),(413,4243215057748501389391),(414,11585118260682304167978),(415,100953275899619967203147855),(423,2515266397298923014271456770277404),(431,138551150198940),(432,128106997809320),(433,183623744045070),(447,87971467518094),(448,14794739153262386675778),(457,297137346941367964621597106216),(462,136354006221005),(463,1121530463204868153),(465,2129908054257763068531062230843426),(466,6937391252185562137352696987500616),(467,500916249595990120877827675837286534676546),(468,75263602093181566812913712),(469,7674777890850203615367),(470,11745304721),(473,15369437304),(477,1035947225669755014),(485,14430118089),(486,1117010919316668568),(489,136903225057464),(492,202317388120111),(494,13651113095330943262770),(498,1121523865060548665),(500,9335174031210079281335),(503,12175256455500821782538),(504,139104060121269),(510,120409141239978),(513,12618090910408166268998),(517,2434136767347830231678982132613144),(525,12322888959833724805134),(539,544992186069614648),(542,26599578134329822517215302),(547,139102919409821),(548,5030498126835768138846944853688352),(549,13825605713),(550,837768498281513018),(551,202317119479825),(565,1878064824006098994),(566,1089990971155439762),(567,14295900304),(569,1139547609419407541),(571,113809990828177),(574,7453178238195995861035),(577,12470404365078758055954),(578,995415378108162204),(582,111829918476942290041921591),(596,544987237327437856),(603,102814606057617),(605,128107668955304),(606,1094502817254269082),(608,1121530463137489065),(623,122408203798455938494070850),(627,100949254004974105169363023),(628,579393721339288561628003860520),(634,11585037196439035723823),(642,851282596369686674),(647,544987237864374304),(653,423364206314962958),(655,128657693171867),(656,120409074057386),(672,2515266406971510306941989988876316),(674,1026942225773822109),(678,68723436552224),(682,138553297944732),(683,1585318751786762257),(685,68727262109756),(686,12322888959833657434129),(687,1585333595462557769),(688,827014676888993628745944915982),(689,12765628834750780792858),(690,12322906976431257542726),(699,1135043460169924701),(702,194620672491619),(703,194621209395299),(704,16242262243),(706,15705358563),(707,16242229475),(708,1859759),(720,11745362055),(733,1089998668676251814),(738,2454431560583041301546289728946210),(739,626469297367214153663883133102),(742,13282196222757367775272),(745,626472924476808980763803721880),(746,136355080093896),(747,128108541313192),(748,13355929156955920621615),(750,544992735825428536),(751,423364756406353958),(758,15906685155),(759,1425454),(760,103366643761291),(761,4612167960768295927887),(763,130305953980587),(774,307042076882487431396084695084),(777,133055739748507),(779,1139539362880913579),(813,76473192009122789901680778),(817,13724918087124272185396),(818,13724936101522781667380),(819,13724936103172250435636),(822,1121529912375025817),(823,1139544311555875029),(827,213862662881379),(828,76171514204267911373553831),(829,12550791201),(834,1089987120784138406),(840,13892845713),(842,2089320948200596116642836349575182),(850,4612231010613457518671),(857,100617260753031),(864,3539038),(865,14351864145614343323654),(866,2089335797133173826439968242941962),(867,14499438098204019736582),(868,14647012050793696149510),(869,14315123789751604543522),(870,963869287847886934),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,76171477315281164759933111),(875,1896046233139953702),(876,846779546028187787),(877,12550561934),(878,3547451),(879,309517352055422027111600873532),(880,100616455323795),(881,3186959),(884,3318031),(885,119309428007054),(886,3547409),(887,3440734),(888,3186967),(889,12349530163),(891,3514653),(892,968389381021966478),(893,14499591230488700059682),(894,14647165183078376472610),(895,14794739135668052885538),(896,76171514204267911373545639),(897,3187043),(898,423370803787333661),(899,10884029392041627942946),(900,423371354281492506),(901,2150183023526277184971203076702218),(902,1715923141249400864),(903,2150183021712667094620374800023562),(905,102816753819818),(906,1099011912359174291),(907,10268844167),(908,8006310316936480030752),(909,1364642370314502176),(910,3837283081693209870350),(911,282280554095039643588122443794),(912,2515318406800500533303746083962912),(914,1139544861915447469),(915,995415378779332754),(916,1139544861848338604),(917,11745312903),(918,100067302817846),(919,3547447),(920,614054529363309102598229131288),(921,3350841),(922,833262149740863630),(923,118210788270163),(924,138553096110173),(925,64986662719836433367130265),(928,828746454008922201),(929,80273610948675),(935,3547457),(936,309521584144417456451582492706),(937,156546505898354161178027518096747805097990),(938,11437499272096421175334),(939,1139547610359202005),(940,3318091),(941,14942313105852063088706),(942,15052993570294320398402),(943,13651108587333000773682),(945,80273610948709),(946,1657393389530579023),(947,3187019),(948,12212194965348715659298),(949,1035908187906162790),(951,51683221176352),(954,194070782279728),(955,3514703),(957,3187027),(958,3837346154078292672529),(959,1089951383434608754),(961,128108541313191),(962,1842027226665984034),(963,8929215044004330725581),(964,532370438769445160685260710023),(965,3514711),(966,134156727500975),(967,62480206480009918516158323807469453344),(968,1116978479696125980),(969,3416411),(971,3514715),(972,37783211930971210739318816),(973,916177787583101432530488442964),(974,702641815480746012),(979,423388948615282714),(980,1116972981198831736),(982,1053922586415644778),(983,76473745663674069051441309),(986,4612167954170420625456),(987,1504258906229694538),(988,104575551798932480008347677),(989,1058466873409683661),(990,1117012564556595289),(993,3383659),(994,3416427),(995,136903694680169),(997,76473745605103084304244904),(1000,136355885244595),(1002,9187573047676051800249),(1004,563008784273490000),(1005,1445707163607171104),(1006,1121530463137759433),(1008,8458366497383650343857979038072858),(1009,118211594281094),(1010,3449203),(1011,37783396502000237560561704),(1012,1441182120482701337),(1013,1558295504352665629),(1017,136355885326525),(1019,1163297),(1020,2434178864865653283477311055216692),(1021,9298276039463033012434),(1022,109416789780675346681192522),(1023,1026942225639629000),(1024,1026919683100868776),(1026,37782916783059432370339869),(1027,56825896802486888877424785),(1029,6774904225824438227951665614864398),(1030,921139219441970303187357958226),(1031,1418702609883824188),(1032,127008090284239),(1033,819754099772031030),(1034,8966153565948462915718),(1035,1310747),(1036,1441184320109936669),(1040,1117012018358452376),(1041,96217066496016),(1057,684627416971264024),(1058,118761685901447),(1073,599227965676834873488524402834),(1088,1121530461929537689),(1090,6715335494645951447094),(1092,837749804301860922),(1093,1035943925054292115),(1095,927821796849270862),(1097,7896048721899956518998),(1099,981864992377716826),(1101,950362337122140307),(1103,8633918497494601515146),(1105,100615113023631),(1107,51680804986912),(1109,563008783602286640),(1111,1135006073687965820),(1118,6973711533054328791094),(1119,15638126793),(1124,1139547611231781052),(1139,963872582959571002),(1182,1035926881885814886),(1201,1094495120471548102),(1202,13429788191944845393964),(1203,11678122033),(1204,1504246261309063238),(1205,183623744045126),(1206,196819561537603),(1207,196819561537571),(1208,125359158403281),(1209,8486321992267675230262),(1210,842274847292006575),(1211,1117019161626460249),(1213,51681073430560),(1214,3449209),(1215,1139513522210095274),(1216,233651523108934),(1217,1026940026482163865),(1218,3383599),(1219,36573806496004065898790937),(1220,599233709255209296722970951818),(1221,3506270),(1222,2842718),(1223,3383390),(1224,133605830336563),(1225,10738688139),(1226,1310859),(1227,51682952740896),(1228,3383611),(1229,126453501706321),(1230,96218006110347),(1232,544999332895195192),(1233,3481959),(1234,4243233078744483151910),(1235,8966153550553756844166),(1236,544999333499224152),(1237,1585335794418319377),(1238,846779546028163211),(1239,12282380345),(1240,1094495670428688586),(1241,184175177629744),(1242,1612355193965133894),(1243,544992186069549104),(1244,1026937277300465809),(1245,120960977617043),(1247,11142297321521979711530),(1248,2515288693821595256373964144181282),(1249,1094478076094898346),(1250,175925618925600),(1251,76473745672675772358877330),(1252,7600842269375557877894),(1253,1657391190574424112),(1254,1657391190574424111),(1255,11142315338119512449038),(1256,13577348622738778431536),(1257,15200662103973997969440),(1258,1094477525801844870),(1259,1396182408629731366),(1260,1441220604195176496),(1262,1026938926634991769),(1263,1121521666105204940),(1264,7969898751338826858641),(1265,139104596893867),(1266,2213875027614258954266),(1267,1121523864993988761),(1268,1139547611231568050),(1269,13892722721),(1270,113811198836890),(1271,963850593868234838),(1272,819733752699076654),(1273,10738704531),(1274,7933005263191407755400),(1275,3514721),(1276,2892097),(1277,4612095889977903546400),(1278,3481935),(1279,2170450587824128617949406171578382),(1280,3449143),(1281,1139531114798727325),(1282,3383643),(1283,927827293534535741),(1284,1062978719843696715),(1285,3416379),(1286,3468402261007605825568),(1287,1134987379708313724),(1288,837755852756664378),(1289,481935193277063182),(1290,1139547610761617589),(1291,101167352135719),(1292,6174736409),(1293,3481903),(1294,108202661326189092844003375),(1295,626468692609219500911581560987),(1296,990912328639144093),(1297,12322848423038628798478),(1298,9335151499467107565724),(1299,4908912642396202648349303235002568),(1300,2029358041783033077782),(1301,16980418780),(1302,3449175),(1303,3383639),(1304,1035928531555958918),(1305,819735405792378934),(1306,13892796555),(1307,3800452647788931833870),(1308,3547439),(1309,1139544860908757149),(1310,1117010367546572857),(1311,127005875388591),(1312,1139536064883155144),(1313,1117010367546597430),(1314,75264044968212307621019794),(1315,3416445),(1316,136901480038553),(1317,113810192179339),(1318,133606032556210),(1319,14315123807345938333762),(1320,16980418748),(1321,12550668435),(1322,1139547611231617208),(1323,16309330098),(1324,8633923006042299809964),(1325,842270997189091467),(1326,5132053817913626334644123978662043),(1327,3468402265405652336672),(1328,14698373262),(1329,247613398287984797593985490978),(1330,120411020517523),(1331,100615112966278),(1332,102814740168794),(1333,11745312907),(1334,12550791307),(1335,13892968602),(1336,423371354281426970),(1337,51680737886233),(1338,1139547611231699122),(1339,14698152083),(1340,118761685852295),(1341,3383631),(1342,2892111),(1343,1139547611231748312),(1344,990912328639307915),(1345,8929260079443331440723),(1346,138548934582331),(1347,563001633689305117),(1348,1035930179346415677),(1349,1089973374874959933),(1350,14698127393),(1351,1135035759427665981),(1352,1612355193964904486),(1353,136351656902713),(1354,15369650290),(1355,1121529912375042229),(1356,16711983288),(1357,102816686727315),(1358,3481969),(1359,122105972384090723415695394),(1360,136353804386393),(1361,9298212923638247186507),(1362,134704335896755),(1363,963883580156223566),(1364,1139547611231649980),(1365,10537353369),(1366,136351858475181),(1367,8634062630277010899082),(1368,55617340012296333672439850),(1369,1053925882802675799),(1370,8486484158686758821927),(1371,1089954680358510679),(1372,931043344219167655751412285492),(1373,102816753819802),(1374,51681073422368),(1375,1094503367748239538),(1376,842273746035228806),(1377,486432744248049696),(1378,4464575984980996653081),(1379,13872496542212319518776),(1380,837748151007264784),(1381,102816619389062),(1382,13208332681418425950255),(1383,3416435),(1384,102816619282566),(1385,977373487780929670),(1386,1117021357562339383),(1387,1121514518809747640),(1388,101167351095335),(1389,13651153631026661179442),(1390,31133086873890274567962641),(1391,136903694032953),(1392,136904567341208),(1393,13577943152316289515568),(1394,1135028616293875868),(1395,136349642858551),(1396,1049431081818857606),(1397,9150639005139001606187),(1398,3724368744495445259213762556098501381221564482),(1399,113261912137782),(1400,119311374590104),(1401,1585335794150318160),(1402,1089998115900416135),(1403,120960977617083),(1404,4612095889977903538193),(1405,309517956149306867213540851746),(1406,193520221151264),(1407,1630433364417462314),(1408,13892845703),(1409,1099011913835569335),(1410,1058448728715903115),(1411,8929066404873044705419),(1412,6174736463),(1413,1441218404903419936),(1414,481935743771099215),(1415,9335142501614171562171),(1416,3023169),(1417,623996742166801316111747072139),(1418,139102985822269),(1420,8929061901823173083271),(1421,1117027414004408500),(1422,990912328639144083),(1423,3481963),(1424,76473708765686722736128212),(1425,120410617364573),(1426,18112759891526742782501747786997104674),(1427,11585073225236054728730),(1428,981897974504890385),(1429,13208386729564038815782),(1430,981886983818403975),(1431,139102986403949),(1432,69521278376646697341632668),(1433,309515236398254127625273671714),(1434,1135020365459718225),(1435,927827294809628700),(1436,108202698242195238399959087),(1437,9187577548526832779416),(1438,9039994569494434865294),(1439,599232499111769452597506064552),(1440,9298194954321929101383),(1441,8486475169637231820934),(1442,12349530151),(1443,1711436585058926652),(1445,1094498966211616915),(1446,1035946125889749126),(1447,1094495120404332698),(1448,1657393389530382384),(1449,3449191),(1450,118211594215559),(1451,517249969341432039186687935647780430217282),(1452,936862535503896711),(1453,118761685573767),(1454,14430126281),(1455,120410617782426),(1456,14698045582),(1457,118211594543239),(1458,1135043460975263849),(1459,136351858401432),(1460,101167351988371),(1461,1090000867967975594),(1462,1121523865061097589),(1463,9187577553475574890696),(1464,118211795869831),(1465,8486326528306452783238),(1466,2028404386284037923462673126735878),(1467,990912328303329419),(1468,828762946549137542),(1469,87971266175115),(1470,1042418959786412277014991396902),(1471,133603213631654),(1472,136901480013993),(1473,1094477526070542490),(1474,4612167947571941343249),(1475,139104060383445),(1476,76473745623141674552754376),(1477,4243174508307478405146),(1478,828762948495360138),(1479,1117025763930816617),(1480,1117021365884239977),(1481,9150548929847785488473),(1482,486445940535320608),(1483,133605361385687),(1484,1139539913039519898),(1485,1026938926232289433),(1486,133605831188693),(1487,1121530462063894697),(1488,136905573990569),(1489,6862873409089941487648),(1490,8154384215269987958920),(1491,1094498968359362743),(1492,4612231017210527285304),(1493,51683221241888),(1494,2028466290842674116885172300431366),(1495,13355924648408021327914),(1496,3246987288378746650656),(1497,8634067138824709456076),(1498,1441220603993653277),(1499,68725584363552),(1500,1441220608355901472),(1501,1630371791766306890),(1502,503638508511097500995821946896978467684418),(1503,133605160050835),(1504,8966135553199758000274),(1506,51683221168160),(1507,202317387923473),(1508,14315123789751940145186),(1509,1121529913046393045),(1510,3407966),(1511,10268844174),(1512,13892788369),(1513,202318260568105),(1514,270363),(1515,1099011914909311159),(1516,114859759342606276786298912),(1517,136904701567177),(1518,13651113095330339184727),(1519,202317388111945),(1520,113812004118673),(1521,120407261945998),(1522,120407060521102),(1523,423369154989801494),(1524,13355924648406880313355),(1525,465521978879489530049099808910),(1526,1441184319908610073),(1527,3473502),(1528,124806650757288),(1529,102815746965565),(1530,202317388120143),(1531,1661879945452453920),(1532,102266326073402),(1533,1585333594590093344),(1534,12987052815129656950809),(1535,51682952732704),(1536,102816485294234),(1537,1094478076094660755),(1538,563001636373659677),(1539,8966176069101918019757),(1540,1094498968963268755),(1542,3121246),(1543,563013732277141596),(1544,100616656593031),(1545,8412557571359201657000),(1546,51683221241881),(1547,103366643826845),(1548,15089999657227509891106),(1549,1261601),(1550,202317387915311),(1551,423370803921633306),(1552,544987235649716256),(1553,981897978934173774),(1554,9150404784419448447030),(1555,73148498426729119146459270),(1556,1139547611231781084),(1557,1693419988130259000),(1558,62870046267194771252543623),(1559,133597307232307),(1560,1053937981860438159),(1561,123616539322239865447612450),(1562,1099011914909573335),(1563,1094495670428213395),(1564,990912328102273181),(1565,9335174026259726770348),(1566,68915671624569631903293594),(1567,145657470096019569166547312004427082432546),(1568,68915671629080378624761991),(1569,133603012305043),(1570,12175256455500821782571),(1571,133605092802707),(1572,127008023134343),(1573,1121523315305160857),(1574,247613398103517356856889974818),(1575,12322888959833657188366),(1576,101167351849095),(1577,114852565067372739238002739),(1578,1026919682631098536),(1579,1139544860908806301),(1580,1950085030084952078),(1581,7708187196958688130282974318657616),(1582,1666466560019808338),(1583,120406858768467),(1584,10738606215),(1585,120960977551547),(1586,601692660903777071975251804186),(1587,11437499272096421175318),(1588,1121521114201645228),(1589,1139544861848600780),(1590,133605831155925),(1591,14429134931),(1592,175934275977248),(1593,563001634427633696),(1594,468418345470132256),(1595,118211594018951),(1596,1139513521471725722),(1597,118761684885575),(1598,1022603762376506637685833195594),(1599,1630361895557636173),(1601,1139513522210095258),(1602,1932095923363184720),(1603,75264635254996223537774744),(1604,1094478076094898330),(1605,1139536064882999453),(1606,10738679823),(1607,981904030141407378),(1608,1139544860908757171),(1609,14497275975),(1610,120960977551507),(1611,76473745663678469782593736),(1612,175925887434777),(1613,1058466873409224843),(1614,842273196279382070),(1615,102816619479187),(1616,127008090284167),(1617,9003105611335123452051),(1618,1121529913046163637),(1619,1121529911972421813),(1620,1139544311555596466),(1621,86321998798990),(1622,12322848430735546228806),(1623,67963555842068352477073370509482319890),(1624,122105972343534686665277474),(1625,103366643761309),(1626,486439342592876576),(1627,118761685377159),(1628,118761685516423),(1629,1089973376687325330),(1630,1139547609419391129),(1631,981870490338172944),(1632,6775141880085588885621298107613254),(1633,134156727894099),(1634,87971266175111),(1635,51683221168157),(1636,927840490828922958),(1637,73146911988722182323912850),(1638,8929066404872709161106),(1639,76473745663672971553325268),(1640,1058449279075721355),(1641,8929215044004330766538),(1642,101167351947411),(1643,1441220608355950633),(1644,14020088509751536091181),(1645,127005942538415),(1646,563008783870836778),(1647,1053958323832209555),(1648,176478864867376),(1649,63144820480378256014618095235520495650),(1650,202318528970829),(1651,1666466566462398514),(1652,544759813611972031365770264710),(1654,8486488680436113498246),(1655,792358097817846380900806754336),(1656,13761721467540317995042),(1657,8486430115490425069607),(1658,1139547611231748280),(1659,14698152093),(1660,8633913996085943459883),(1661,8043483057952845250653),(1662,5756041755717075517473),(1663,10537353361),(1664,14698127505),(1665,73450582456316567458594962),(1666,1121521666105114777),(1667,3367548648892260790728930442054176270729756678),(1668,810742502202146832),(1669,1441220604195176480),(1670,1094500068475199642),(1671,14362001441),(1672,9150620988537844391975),(1673,1441220604195110944),(1674,4243233078744483184682),(1675,1000352270272718884093722624029),(1676,127008090284233),(1677,1139539913106481325),(1678,1139547609687875765),(1679,1139544311555645621),(1680,8929070911221921120426),(1681,175925887361056),(1682,8929215044004330766411),(1683,114852564972797145519628320),(1684,119856968712225),(1685,522480785271013458),(1686,8523422700980582056135),(1687,11437247068317056942099),(1688,1116992772810154000),(1689,1139539913106366621),(1690,130306826453197),(1691,1121523865061089449),(1692,563001634427625504),(1693,468424944083402784),(1694,1414162721406165018),(1695,16711983320),(1696,166029410254886),(1697,12349530272),(1698,413),(1699,14942425704639981224002),(1702,1657393389530578992),(1703,108211921663782136115421222),(1704,11745362065),(1705,321),(1706,12550643745),(1707,1135026962529230864),(1708,297140974715023048830978760738),(1709,414374600185864224),(1710,15053106169082238533698),(1711,11437526291494759424041),(1712,127005942538375),(1713,86321931640974),(1714,3758489632),(1715,411078048925814595148352666896638757109794),(1716,96218006110353),(1717,423388398120861725),(1718,1914089222441812010),(1719,921139219441970303187357696050),(1720,15052993575241854238749),(1721,10537279627),(1722,13892968475),(1723,7895994656711577985110),(1724,381),(1725,68727262240828),(1726,15680196381248863199246),(1727,1441182670641168413),(1728,432),(1729,4026990624),(1730,32989040082969),(1731,4125806661722910743014263376384913609589063714),(1732,175925887434799),(1733,11878727712),(1734,111230473680580393799974960),(1735,1053962165746786371),(1736,32989308665882),(1737,806196014372839450),(1738,8043708243427744768027),(1739,9335174031210683621558),(1740,166029410222094),(1741,206716307021912),(1742,12281389095),(1743,96725208226775977787916302),(1744,423388397919535130),(1745,626466575550026989830371754123),(1746,1103507265045233832),(1747,9297978718315480530976),(1748,6789217058629136621704),(1749,76472675473257231524511897),(1750,16617236436735065265426545372020670498),(1751,1035941177416278155),(1752,9335174031210683146397),(1753,544987235649708064),(1754,563008783602278448),(1755,68725785362461),(1756,10470162465),(1757,76171514204267911373578420),(1758,8634098644228005576842),(1759,1693419987324821559),(1760,13208332681419566997542),(1761,114857251076358489888112700),(1762,1117005969499996217),(1763,9150404814659709632569),(1764,123616354661145993307029538),(1765,1121530463137374361),(1766,1139514620849135674),(1767,86321931624587),(1768,51681006321693),(1769,1139540462795194525),(1770,423386199030833184),(1771,113260167282721),(1772,539769061058762446553242501160),(1773,1135035763588415581),(1774,76472970657206052846985384),(1775,108203104088588605979025455),(1776,113648177682804466787369016),(1777,9150639005135377129515),(1778,73450656238788712510881960),(1779,8560118009301033877543),(1780,1855551773134782524),(1781,76473745668169972097417368),(1782,1117005967486820430),(1783,1116994972370542650),(1785,1135043456009175133),(1786,1135020366264770638),(1787,4746623651983399795855580090941575),(1788,1135024764043100249),(1789,106394622638973019742765088),(1790,1035911484024758359),(1791,8043708236831480209423),(1792,8486470663288825249975),(1794,9298212957725321977899),(1795,15052993573043434962969),(1797,1035937327380496551),(1798,1657393389530120209),(1800,1040432681274572938),(1801,1053959970750283865),(1802,963872585039945786),(1803,623996742129907791674471022648),(1804,1094475876803018909),(1805,120407261847691),(1806,1040432681274458250),(1808,100616052555921),(1809,8486484108109022879815),(1810,9150512881256066572303),(1811,6937153602757642903437406078885910),(1812,842273747645841542),(1813,1135024762164027481),(1814,41875347128479393835793141425611751456),(1815,9298276039463033086162),(1816,1117010367815032890),(1817,1117012562409136157),(1818,1612398079213772903),(1820,1504258906229694478),(1826,96217066496033),(1828,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272c31a84650ea1 0x16fc4b6896f1352 0x1bbc5a9898f0fa6 0x2dcc6b9876a8cff) (w 0x20f239fc875106a 0x117433f891b0d22 0x1f4c21b863505de 0x1cfc33fc5bf131e)) (q (w 0x74c0b5817302f2 0x57c0df800104ba 0x23bc3528bf883a7 0x1b4c47c8d5c8d4b) (w 0x366c05c81890c46 0x99c1318bb906de 0x1d143fa86dd08ca 0x2ffc5d5899718e6))) (q (q (w 0x18dc160898f0d82 0x19fa352c6a50672 0x5e40b5843706d6 0x19fc1d688348cff) (w 0x252c716467f82f2 0x74c33f86a51212 0x27c0af81bf0c6e 0x74e1d6844a813f)) (q (w 0x5cc0bc89b70e7d 0x15b612e816b0ada 0x57c04f800104be 0xb5c3c28c7084bf) (w 0x33942c681ad0eba 0x25b44b785a51522 0x2d1a33fcbb90b7e 0x24c44a783390a62)))) (q (q (q (w 0x70433f46a591de 0x1f4c4018b530d4a 0x13ac4c786ef0e8a 0x136c26b839109de) (w 0x159233fc4e301ce 0x1ddc311891b08ba 0x19fc4ad89391316 0xe445df825f0c3a)) (q (w 0x39c26a848f09ae 0x6fc04f84db09c6 0xd546d1409f82be 0x2040c1415f8656) (w 0x57c1058da2837f 0x27342ff86be82bf 0x1f4c329852b0662 0x263c4d48bab12f6))) (q (q (w 0xcc455e425f84ba 0x14463c81828cff 0x1460b4816300ea 0x64209cc1390655) (w 0x1a9619583290526 0x97409c82db114d 0x4e656580010cfe 0x4543ce467f9836)) (q (w 0x1d46093873f8246 0x4e609c81730cfe 0x18d233fca891579 0x164459247b397ee) (w 0x25b44b782ef05d6 0x2d4c4e289cd08c6 0x2af43a287d313a6 0x16fc12e898f0dde))))) (q (q (q (q (w 0x97c27584ef10a7 0x218612e84a884bf 0x218212fc25f0001 0x195c4d4487f88ba) (w 0x214c2c884eb0e42 0x2d4c23289cd12da 0x263c37789b70fa6 0x12a2429c5bf04ba)) (q (w 0x19fc12e8cff1336 0x409c809f04be 0x5541ac800e84bf 0xe401d8c8b00c6) (w 0x306c12f400f819e 0x138c26a80e684bf 0x32c44e244a989b6 0xccc29684650eb6))) (q (q (w 0x265c6d08745066a 0x229e4c78abd1756 0x240444e81071262 0x97c42988ef1276) (w 0x4e404f86a30002 0x22cc08f867e9167 0x409c825f10a6 0x24c208fc09f0d46)) (q (w 0x1f4461a831b040a 0x28c461381fd04ea 0x11c430d8585129e 0x11742b384d51226) (w 0x136c271886101ce 0x1a8c42988ef023e 0x4e412f81070002 0x229a08fc00b013e)))) (q (q (q (w 0x23bc49d8901113a 0x816351800110a6 0x814498811b0cfd 0x214c3b580c70952) (w 0x4e412f81070d46 0x46e08f8001013e 0x46a08fc12514cd 0x81612f804f0fee)) (q (w 0xc5a2b3c56d0001 0x1b74564824515b2 0xb6c1b3845d1472 0x97421b89b70d82) (w 0x21d22b6c06b02f2 0x59c2b6876b0222 0x8140b9816b020e 0x97c08d80010ace))) (q (q (w 0x14c0b4411b8272 0x244a029c52b0a4e 0x29ac08d41398c46 0x2ffc6118baa840b) (w 0x159e2998afc84bf 0x15b6485891d10da 0x272a12fc62304bd 0x1e14369897b045a)) (q (w 0xbbc17584ab0eba 0x25b44b784371352 0x1bbc5a987d30b7e 0x19fe4c787f51b36) (w 0xb5c31b82db0f1d 0x26d40d6858d1976 0x2d4c2df896f1522 0x263c37787450fea)))))) (q (q (q (q (q (w 0x266c05885728f1f 0x21d4498817f0a66 0x227449d88ef12ee 0x59c26b83910f1e) (w 0x97c26d84e301ce 0x2c09381130252 0x119433f40b1809e 0x97e4cb8bab08c6)) (q (w 0x46c04f86a30161 0x2a6c5bc409f840a 0x1a94198836f05b6 0x1a12058c98f0e8a) (w 0x2efc25484d71c6a 0x136c27180e714ce 0x8163778b5304be 0x20d209ccbff0271))) (q (q (w 0x21d41348331100e 0x1fac1b9836f127a 0x1d143cb82db05ea 0x262c0e182d31262) (w 0x30c0648491131e 0x2efc254868508e2 0x136c271897701ce 0x8143b588ef0272)) (q (w 0x2c604f811b0162 0x64c12fc191065d 0x2c404f8ac08cff 0x31c25481388f1f) (w 0x1e3c10280b114ce 0x149204fc11b013e 0x306c04f40b18a96 0x5cc0bb883e8273)))) (q (q (q (w 0x12a600581c0840b 0x3ea0e0c1c10235 0x2040b880ff15a6 0x27cc16781670386) (w 0xb6c0e080c5017e 0x4e40b584e3086e 0x2cc205fc11b013e 0x59c06389f3011e)) (q (w 0x7060738a67023e 0x1dac0b989f310e9 0x5ac33d81c1017e 0x46c04f81390952) (w 0x1e41ef847c817f 0x15ec48c8bbb0bce 0x256403086011b6a 0xcc443d8cd11b1a))) (q (q (w 0x2af46db87d30f8a 0x2c4c4ae898f179a 0x18612e895312c2 0x179c6b7860519e1) (w 0x84c4ae89590af6 0xa9c13a829503e6 0xcc44e283290656 0x2af43a287c5159e)) (q (w 0x251c454898f179a 0x184351815f03aa 0x18646389531292 0xc9416d81f31561) (w 0x2af43a28331138a 0x1843d48293131e 0x2582030c8c704ba 0x17046d6411b9a72))))) (q (q (q (q (w 0x18d43b784a50b86 0x1f4c3cf84690aae 0x5f45bd4139931e 0x22a449b81391076) (w 0xccc19a8947120e 0x23d46e8887b157a 0x177a0e0c8c704ba 0x2bac4b585eb0b46)) (q (w 0x1004202891912b2 0x7042a5852707be 0x37443bb87c510f6 0x231c12e898b179a) (w 0x231c4a9811b11ea 0x46e05f806111ea 0x22a409c8cff1075 0xccc19a8947120e))) (q (q (w 0x23d46e8887b157a 0x345209cc8c704ba 0x24641ff895915d6 0x12444ae89290f6e) (w 0x32542928c3707be 0x258409c89370a96 0x374469c877710f6 0x23d4463825d1316)) (q (w 0x254c030811b0f52 0x188c48c4061817e 0x57c61e8df28237 0x1dc57e82530386) (w 0x9a4311883b1232 0x263c4bd879f04aa 0x2fc4a4832b0662 0x2a6a03bc061041e)))) (q (q (q (w 0x1a94198836f05b6 0x1dc3d4898f0e8a 0xa846264077817e 0x36843848465093e) (w 0x35ac3f5836f1756 0xcdc2998dd10212 0x262c3cb898f0e8a 0xce42988d268273)) (q (w 0x7064c7880318e6 0x226030808902d1 0x18d4297852d0745 0x22448c845d15fa) (w 0x22a44bd83350666 0x1f4c3cf8947120e 0x1dc47a8953131e 0x20ea044c0bf126e))) (q (q (w 0x21ec04482691ae6 0x241c45489370272 0x2fc03b88f5128e 0x226311806080ef) (w 0x22448c805315f9 0x2fc4c7879f00ee 0x1de19a86d280a7 0x14345d68015099d)) (q (w 0x106c3db8afd09ba 0x11745ff8dd50736 0x22a449b80891232 0x14c3d480ad128e) (w 0x1ddc4c7879f1252 0x2fc4a9898b0f16 0xb3e14b8c088387 0x117420d806b16c1))))))) (q (q (q (q (q (q (w 0x1ddc0e180891232 0x1ea44a989291316 0xcfa029c0bf00a6 0x246422e8bff09b6) (w 0x14c4c5877714de 0x49c029c0bf00c2 0x4e4089887a80c3 0x251c48388a9126e)) (q (w 0x14c030812911ea 0x48c3d44061817e 0x22602980bf00c2 0x22a409c811110f5) (w 0x24dc47a8947120e 0x22402980610f52 0x1843d48125017e 0x1ea2029c053017e))) (q (q (w 0x1ea2030c123024e 0x21ec41d89f31ae6 0x14c0b5817302f2 0x12b45a14053817e) (w 0x1912044c49d070a 0x1d7a05fc18b031a 0x2245a6418b88f6 0xa5c44586508113)) (q (w 0xc9617a82d28387 0xcfe4c7874519dd 0x196a1d1c9ad0d49 0xf441dc43ff8326) (w 0x127e15a8c9088fb 0x20ba08fc129023d 0x3145a544a99652 0x5e40bb881a8b47)))) (q (q (q (w 0x49c0b9873e8cf7 0x1c260b589928d4b 0x45c39fc1730f39 0x1d40b447098e12) (w 0x1e3e16d8a168ebf 0x80a3a9c47f0ea5 0x12745b146d58daa 0xa23cec00716e2)) (q (w 0x4a451a4029800e 0xa5c24986508fa3 0x214e39a830a900f 0x4b4149c2930cb5) (w 0xfee1fd852290c3 0x652453c12916ed 0x2c722c0c581188e 0xfec5d944918922))) (q (q (w 0xa540938a5a87f7 0xd345a348b395a2 0x13a630084e89183 0x26ea461c12b02c5) (w 0x4a464d48c7892a 0x258e696896292db 0x2a621d4c6010751 0x25be0d481a30606)) (q (w 0x21b449288c11255 0x16c62d884d69183 0x5a206ac0c301a9 0xae406b4977811a) (w 0x27fa4bcc0fd0206 0x246c49c8e0500da 0x264e017895b107a 0x24ca4cdc421080d))))) (q (q (q (q (w 0x11c4586499f968e 0x26ee65b83b8935b 0x15ca4dec16909ae 0x15ca4edc02f02d6) (w 0x20aa4ffc02f02f2 0xce45a34a1782f2 0x29be0bc882e94b7 0x2632548c179106d)) (q (w 0xc445a3498d805e 0x1e5c40185e90ac6 0x2fbc4c5898f163e 0x2162188c02f0c02) (w 0xce44cf4ab182ee 0x11746428808933f 0x2222560c02f133e 0x2b266e787170222))) (q (q (w 0x39240bc882702c6 0x364c6324acb82d6 0x2b660848ad3805e 0x2bae1c183850aa1) (w 0x13d42f58c2f0a25 0x28144cc83e703fa 0x242589c02f0f86 0x58c0b38113196e)) (q (w 0x96c4c94b1782d6 0x264e1868b35107a 0x20f24d6c9ad09a9 0x146a4ffcb3513fe) (w 0x38ba28dc02f036e 0xce46e14b1d8af2 0x2ca619c8ad2964b 0xc4643b83e70621)))) (q (q (q (w 0x1b7a598c269106d 0x264435746df805e 0x30344cf4991862e 0x1dbc52d8a90966b) (w 0xbc5e68a470896 0x25642af8ce294b7 0x26b435885911142 0x27dc5928d8f0672)) (q (w 0x2f344c5874f148e 0x15922afc02f0d82 0x4fc65c49ad8722 0x14ac2af413f8772) (w 0x157e017852b166a 0x58256cc34315b1 0x26ee08384d71376 0xce40e08ad302d6))) (q (q (w 0x14ac5758619005e 0xe5466041c18abe 0x18640cb89310eb2 0xdf422d860b0cc2) (w 0x335c67186b10d5e 0x262c3a78a470eee 0x176c29586c1179a 0x243444a892d11fa)) (q (w 0x182e49b802f0672 0x1eb20e0c55f0382 0x32840b0855f80ea 0x1ac45df817d0c02) (w 0xbc5e68a470672 0x291c592831114b6 0x2ca45e68ad9020e 0xc4630c802f0a56)))))) (q (q (q (q (q (w 0x291c357865316dd 0xe2c19c802f179a 0x14ac26a84af0aa2 0x7060e0831115d6) (w 0x4fe4de813f09ad 0x192a188cd3f16dd 0x22d7c6970b5e 0x16bc26946618c42)) (q (w 0x32846e788968b5f 0x20bc57e8d29177e 0x1ed4404826913ee 0x186422e899f1266) (w 0xce4486852b0aaa 0xbc3b748098382 0xee465b8c2c912b 0x5ac5378d2909ae))) (q (q (w 0x1544213842f112a 0x202429584d5095e 0x704486845d15d6 0x264c53580008383) (w 0x2026017811302fa 0x27fa4c9c02f18f9 0x20244c9879f16f6 0x2efc6508a0f0226)) (q (w 0x155430c895b07ce 0x70449c891b0a56 0x5ac4dd85149013 0x14ac5e6876f0f26) (w 0x135422e8471005e 0x70448d893915d6 0x205c59441c19012 0x267e295880982f6)))) (q (q (q (w 0x2bac25a85090aaa 0x2b0448649bb8382 0x70426d852b1376 0x5dc38649bb8c32) (w 0x1c36017884d164a 0x27ea4ffcb131bd1 0x216422e825d02ee 0x32624ffc33913fe)) (q (w 0x198252dc74f05c2 0x13fc3868ac113fe 0x136c29586191376 0x64a4ddc02f0382) (w 0x584326807500f6 0x264435781070ca6 0x282c523816b14de 0x202419c8bcd1756))) (q (q (w 0x136c2c287fb0926 0x1422357c02f0a12 0x1abc30584b5133e 0x12d457585550a56) (w 0x2c32305c9bb0382 0x216432986af9986 0xce40178c150ab6 0x13fc4dd870d0b0a)) (q (w 0x14ac0e084db0c16 0x136c295870d1582 0x156e0e0860b09fe 0xb4c0f986490bf9) (w 0x8ac46780b91c02 0x1ac416d82e105da 0x1d3c36e8a471932 0x15c452f87ab0f42))))) (q (q (q (q (w 0x243c426833902ee 0x388205cc02f0c6e 0x14ac584470d93e6 0x13fc05c87a189b6) (w 0x182c2ad852b09b6 0x154421684211376 0x243205cc1c1096a 0xf9c5dd455b88ba)) (q (w 0x7043d0891a8c17 0x1ee443b40b98172 0x2f343c9802f161a 0xebc5cd41c1805e) (w 0x4c46d784d68f43 0x2ff442c47b9937a 0x262c58689f712b2 0x30544264809805e))) (q (q (w 0x267e29588089323 0xbc42887bd1829 0x267c5868ab09377 0x20da4cfc52b1376) (w 0x117c1d781610abe 0x14542b98c8b020e 0x2c343c989f71282 0xbc2958bcd1316)) (q (w 0x5841d7855e937b 0x25040838c8b1522 0xbc2958b0d0a2a 0x21ac0b981388abf) (w 0x243c47c888d121a 0x27dc6fd49ff805e 0x702560c02f1316 0x27fa0e0c4d508e2)))) (q (q (q (w 0x21ba569c02f178a 0x2b4c0e08ad982e6 0x1fac43541c193fe 0x14ac0e047eb921a) (w 0xbc5558dfa8383 0xebc03a888e93ff 0x5dc4268b9b02c2 0x41c4ff816b142e)) (q (w 0x262c3c989f70a2a 0x14ac4888c8b179a 0x157a4ffc02f0a9e 0xbc5e689bd0f26) (w 0x27fc4cf817b09ae 0x11c40e08bbf0172 0x1d4051455f89aa 0x27d444b8a6f029e))) (q (q (w 0xf2c1e883af0ede 0x322c5cd845d02f6 0x157c497890d1376 0x14ac5df81c10a9e) (w 0x3f20e0c02f0172 0xe0c24243cb819e 0xc345df87b8890b 0x157e0e08619090a)) (q (w 0x53c556826f0155 0x38844fa861d0206 0x37ec225817b0076 0x1dbc4c5845313ee) (w 0x4fc0178bbf0a56 0xee2af81c10c32 0x210a09fc619027d 0xf441d7814301fa)))))))) (q (q (q (q (q (q (q (w 0x2c5c6b984d702c6 0x2efc0bb861d02d6 0x70401d855f027e 0x19a42d886968077) (w 0xc342428bbf0f72 0x322a09fc0b90076 0x1a5c69f813f117e 0xee05c803b0cd2)) (q (w 0x375a09fca191099 0x14ac0178bab1612 0x26420a1c03b09b6 0x53e01784db1612) (w 0x53c4c18b091221 0x153c01d852b09b6 0xdca01dc0b90286 0xbc4bd40b99526))) (q (q (w 0x53e503891a8287 0x2c343e286530ff9 0x7061f38bcd181e 0x157e5bf8b5b134d) (w 0x38ba0e0c02f0381 0x2142269c4d30b6a 0x22cc53345b185c2 0x20d40db88248f73)) (q (w 0x25ee042805a8ffb 0x264614882091001 0x4fa026c6d90099 0x2644194413f9bda) (w 0x31bc58649918656 0x239447889bb9756 0x275444f49bd805e 0x27fe0e78b7e93eb)))) (q (q (q (w 0x322402a81190321 0x2c344784a079386 0x267c09f4aad91ca 0x267e238852b1556) (w 0x1f9a569c1151555 0x200c30586ab17a6 0x1e545028a9d163e 0xf9c36f85130696)) (q (w 0x1d92289c02f0c02 0x27dc3e9880318b6 0x117430087c90f86 0x2c7430546df805e) (w 0x23d428984710dbe 0x14ac47288f111ee 0x30c40b245138b3a 0x51c1a9814d065e))) (q (q (w 0x18842698649182e 0x134e01d85550a26 0x12d436fcad30a11 0x15542898aeb09a6) (w 0x35cc42144d38076 0x4fc404867b02ee 0x124c36f8ad31942 0x134c5ce87fb08e2)) (q (w 0xec295851315d6 0xda45a844d38aaa 0x1f0c4fb87d315fa 0x25ea1b4c45d0f92) (w 0x6441934513822a 0x1b6402689d50232 0x11741b487b4809b 0x23dc000860b04ba))))) (q (q (q (q (w 0xda601788e511e2 0x21340bb87db0fd1 0x2162305c02f119e 0x1f0c5d788db0fd2) (w 0x15c43d5879f0e9e 0xcac0a881f302d6 0x136c2bc8195023a 0x464601411d805e)) (q (w 0x281c000860b023a 0x13fc26d8ca70a56 0xbc2ca89df085e 0x15e41b484d51892) (w 0xec2aa84d30c42 0x192460b41198a56 0x18842bc83690232 0x466295803b0aaa))) (q (q (w 0xa5463481c905a1 0x5340a38162823b 0x4662aa811905a3 0x1f4c72484ff1325) (w 0x11743008b51196a 0x23dc00083e704ba 0xda601788e511e2 0xdcc12082db1bcd)) (q (w 0x276c3d5874f1472 0x82c62a85d10896 0x97401e89d503e6 0xca4195816b04e2) (w 0x454569816302fa 0x34ea01ec02f0002 0x329401e420b84ba 0xe2c2958369007b)))) (q (q (q (w 0xbc50646499942 0x35cc12e844b0cf6 0x594618832f13aa 0xcc4017800115a6) (w 0x51c0a68ca106a6 0x192629583690c92 0x7cc035871b0485 0x5ac195825d02d2)) (q (w 0x408a8151005e 0xe2c295803d000e 0x13fc26d8ca5085e 0x5340b1403d805e) (w 0x1924168803c82a3 0x4645ce855106d2 0x14ac2698aeb0c42 0x34a201ec5550076))) (q (q (w 0x188445d8cb515a6 0x24e447489330c02 0xec295803d121a 0x14ac556403d8aaa) (w 0xb4608a81688233 0x267a1b4c1150e55 0x4641b4804d028e 0xec2aa87fb08e2)) (q (w 0x189401e8585173a 0x2b4c3de4119807a 0x24dc49885bf0be6 0x243449c88e91266) (w 0x155401d852b0232 0x14ac0e04119807a 0x51e47b88e511e2 0x6420e0c9d5065d)))))) (q (q (q (q (q (w 0x83c28944d3841e 0x2754529825e8a27 0xda40268513029a 0x1544217899b022a) (w 0xec0a38585173a 0xf43128555007a 0x291c2e08b56828f 0x23f45e68b090fb2)) (q (w 0xbc22e8601125a 0x18dc2958551081e 0x24c4486867d173a 0x4640a389331272) (w 0x2e8a01ec03d0b0a 0x12d426a41199c92 0xb8c5be4147895e 0x12bc25c8b02829b))) (q (q (w 0x14ac5658afc84bf 0xec4c7879f11ca 0xcaa289c02f0aaa 0x90a0a8c11502a2) (w 0x7cc168806b04ba 0x1b0451c800102a2 0x144c30e8555005e 0x2e84643403d807a)) (q (w 0x54625784b9194e 0x2772168c1731379 0x11c416888670a9e 0x14ac47a8b0d0232) (w 0x46647288f111da 0xb4647885850d5d 0x21243d5833114b5 0x12d427f8571144a)))) (q (q (q (w 0x219c0b9852b09b6 0x356c33044b9805e 0x5cc25c8a5505b6 0x19a4465852b10ce) (w 0x277c3ee4513805e 0xb44289854f1916 0xf429581190cd2 0xec47288e911da)) (q (w 0x18d40a687d68233 0x6dc22e85bf04ba 0x23d4472861d0002 0xbc01d861911de) (w 0xb4601d81191196 0x19a424284b90621 0x17fc7248b948973 0x1a5c1f882ff0b7a))) (q (q (w 0x277c5cf8bf114aa 0x12e42a78c8b1b62 0x19a446588ed0a56 0x4641688d97063a) (w 0x46601e803b11ca 0x3082168c02f0ddd 0x74c45b43f1805e 0x4fc6eb8db30ede)) (q (w 0x356a25cc02f1232 0x14ac330851385c6 0x205c2b14555805e 0xbc2958bcd0f26) (w 0x19260b988768be7 0x15542f9c16b0be6 0xbc663887a8aab 0x356c31088ba8d5f))))) (q (q (q (q (w 0xb8c2aa886f02e6 0x14ac25c852b0d5e 0x1abe66388648aab 0xbc2958555119e) (w 0x1b0601789ba8aab 0x20da25cc4b9119d 0x261c1348859075a 0x144c22e8d3b0002)) (q (w 0x25644a785bf05c6 0x376236cc02f0d82 0x1a341a284ef09d6 0x99c3a7897d06de) (w 0x34ec3d587a304c6 0x24c42df82e315fa 0x1b6636c886f126e 0x103c36c85f315b1))) (q (q (w 0xf42c2866f0aa6 0x1abc29585550972 0x12e6017852b0972 0x33cc4e2814d0e91) (w 0x371448985bf119e 0x2f3c712414d9232 0x1eac51c824500d6 0x34446ad8afd15ce)) (q (w 0x534295825d0a26 0x82e2df820a8a27 0x53428988df11b2 0x1864295861d0002) (w 0x2192289c02f0972 0x16fc035871d036e 0x21ec43a883f179e 0x5cc0bb8db908ba)))) (q (q (q (w 0x18740008dd704ba 0xbc25c86190a26 0xbc6d989188973 0x1884000852b178a) (w 0x21fc46f4513805e 0x18840008513119e 0x1e840264513805e 0x2f140a6813f116e)) (q (w 0x2944645854f0a56 0xf425c811906ae 0x4646aa802f0a26 0xbc3d3404d8972) (w 0x58c0df8168827f 0x6fe0f381e8829b 0x297418884ff0299 0x46431085850cde))) (q (q (w 0xf402684850cd2 0x54625a815083d3 0x1d425ac07b0331 0x33d413781eb014a) (w 0x12d2137c5ad17e2 0x2974400816900a2 0x25bc0c1826f14ea 0x19a4512835506a2)) (q (w 0x9740b88a5e80a3 0x1a5c0b8c4db005e 0x433485ad04de 0x58a137c02f0c4a) (w 0x1894028826f14ba 0xcc40f4852b1946 0x19a4512835506a2 0x5442a9842f084e))))))) (q (q (q (q (q (q (w 0x14601e804d0232 0x51c53a8ddd1449 0x13433481190b0a 0x2fc40ab4151807a) (w 0x12bc512835502af 0x2e8417f81510b5e 0x14427f8d3f14aa 0xf402686690232)) (q (w 0x57403d81c080a3 0x5460558ba500ea 0x109c29581ef02e2 0x5c400041c1885e) (w 0x7ac0a8802f0662 0x6fc2fd81c119ea 0xcc430e80010a56 0x13fc2a9842f084e))) (q (q (w 0xd441aa8bf11742 0x46430c8147144a 0xf43348051063a 0x1a5a028c02f009a) (w 0x29440a8c9df117e 0x322c2a7866906ae 0x134028835714a2 0x2392026c03d0232)) (q (w 0x219c29581730d82 0x14601d88f111d2 0xbc53c8d1900a5 0x356c33088ee8233) (w 0x212472482f1130e 0x23d422e811909fa 0x23940288c8b005e 0xf401d852b11da)))) (q (q (q (w 0x1544e14119809a 0x27fc3dc40559912 0x299a0b8c04d0232 0x2f5c35987f300aa) (w 0xa540b885850c4a 0x2d3208cc04d0232 0x124c40385810b6a 0x13408c80070016)) (q (w 0x5cc10588ee8233 0x14ac30e80010c32 0x219c47a88e50232 0x11220b8c02f0076) (w 0x212472482f10b7e 0x23bc53c87a109b6 0x153c645861900a6 0x13401e852b02e2))) (q (q (w 0xec47a88ed0232 0x1bac2844171805e 0x269c2af82d3004e 0x301a0dfc29516fe) (w 0x18740df41c186aa 0x46412f84850c32 0x322208cc04d02e2 0x5c408c8357022a)) (q (w 0x322a08cc03d009a 0x19a4028854f02a2 0xec476803d0232 0xc4412e871880a3) (w 0x5cc0a38a250662 0x14ac43384850c32 0x1874000803b0cd2 0xbc01e811900a2))))) (q (q (q (q (w 0x2e7c54b844c8003 0x153c6d88c8b13be 0x14400088ed0cd2 0xf408c804d0076) (w 0xd5408e8bf08003 0x27fc0ca805506a2 0x19a4581849307d2 0x70463482d28077)) (q (w 0xfa414a803b0b0a 0xf402681190002 0xee01784c88003 0x15c201ec02f0ae9) (w 0xbc28b404d805e 0x156017851480a3 0x15ba08cc02f0ae5 0xbc266411d805e))) (q (q (w 0x54601784ce828f 0x14620b8c02f0995 0xbc4e941bf805e 0x82e017843e83d3) (w 0x110a12fc02f0881 0xbc543426f805e 0x11060178baa887f 0x155a221c02f14bd)) (q (w 0xbc5d44449805e 0x12d60178be6890b 0x2f3225cc02f1341 0xbc4c544c9805e) (w 0x13360178bee8997 0x307a267c02f195d 0xbc6564513805e 0x145e01788048a2b)))) (q (q (q (w 0xe9228cc02f15d9 0xbc4cb43a5805e 0xace01782b28aab 0x26922abc02f0fb1) (w 0xbc695455f805e 0x15c60178a728adf 0x26a22b9c02f0e09 0xbc4054575805e)) (q (w 0x16be017877c8b03 0x7422dac02f19b9 0xbc45541d1805e 0x19860178d388be7) (w 0x35aa337c02f0fc1 0xbc68a46af805e 0x177e01785de8d83 0x1a5236cc02f146d))) (q (q (w 0xbc6d04695805e 0x1bae0178a708dbf 0x36ca377c02f1ba1 0xbc55e4705805e) (w 0x1c6e0178b8a8e33 0x385a38ec02f0e41 0xbc21b4721805e 0x1d260178c0e886f)) (q (w 0x288a3b7c02f1c4d 0xbc075477d805e 0x177601785dc81d7 0x1eca3cac02f1809) (w 0xbc02947a7805e 0xc26017830880a7 0x27a3ccc02f0f31 0xbc5ff409f805e)))))) (q (q (q (q (q (w 0x143e017850e8f67 0x4e23dac02f136d 0xbc19f4139805e 0xcfe08381be805f) (w 0x24923dcc02b05ad 0xa1a2b0c3e70ac2 0x1ef631a8633045a 0x1f0e27684f10eb9)) (q (w 0x348c3e4c6210bdd 0x46420e86328faf 0x1f66231879f0fa6 0x4623e3c7c70c61) (w 0x175a22ac4550a5e 0x27dc01e47db917e 0x1f860ec82408fbb 0x35743698c1917b1))) (q (q (w 0x1fce53e81188fcf 0x1fee003888b1699 0x2592402c11519fd 0xa1a403c1fd1a26) (w 0x1af44af480983be 0x14ac19885ff0d52 0x1f863f08d669017 0x21fe3a78a391b3d)) (q (w 0x1a7c1e7878305ad 0xf3e27f82fd09ae 0x1e0e0b181110efd 0xdb2445cdcf0e2e) (w 0x1b3c0cb82dd0666 0x6bc0da81f503f6 0x1d3c51c82450486 0x1ec03a877e9157)))) (q (q (q (w 0x22ee6a2879e916f 0x21e40bc888b1071 0x5ac0bb885b02e6 0x54c4b881049117) (w 0x22fe0938b04820b 0x144a4b8cd5306d9 0xd34691497b83fa 0x4e60b98138930f)) (q (w 0xdcc1b781d71831 0x218e10188629317 0x263e228861b0a3d 0x218e091886305ad) (w 0x6fa4c9c47b027d 0x3474366499788f6 0x1084204499b81ce 0xc0417f8c548843))) (q (q (w 0x267e1aa832a85ff 0x2b5a4d0c61b0b09 0x289c24b49a585b6 0x3140b449a98ce6) (w 0x2c00380911462 0x57e093815e936f 0x5424ddc47b00a9 0x27e408c49bd88f6)) (q (w 0x276e0038cba93a7 0x1f4a4eec7e505a1 0x21324ffc6351a8a 0x97463a4a0785e2) (w 0xe5e1cb85a4941b 0x2742511c78b0995 0x27462668d65153a 0x19ba4eec9dd0c89))))) (q (q (q (q (w 0x1e2c0a8466f8a6a 0x28de12e8d64944f 0x13222b0c5610415 0x27f4266446b88d6) (w 0x297e12d814294b7 0x1c5c6b984b713dd 0x2aac08a80e694e3 0x29e6298804c94e7)) (q (w 0x2a1e34982bb0609 0x54a54bc4db0aa9 0x343c44a4153819e 0x29c653880a6955b) (w 0x232215ec2b70579 0x17fc300892b06aa 0x2af46708372957b 0x1a6c36685bd05b6))) (q (q (w 0x2b2e6878ba10d2e 0x2af44958a150d99 0xc0a50ac5ff0c02 0x2c7c2664abd9a0a) (w 0xc9c0f985e715af 0x249450a85790522 0x29c0d08ca50b06 0x2b9c2d682bc95cf)) (q (w 0x1c62573c0a7194a 0xcc431088b91a1e 0x18041a587e695d7 0x136c01e844108ca) (w 0xb6c67a869f1256 0x35943a7879f1006 0x249438c8d811a8a 0x224448f825d0c32)))) (q (q (q (w 0x17440ea8d0f11f6 0x1f0413e41d58f92 0x2a7416f86d30c62 0x1c642668d65068e) (w 0x2cea13ec25d0be6 0x24843e0ca551a0a 0x2af45654aed8cd2 0x2aa4464842d15da)) (q (w 0x285413e892b0cd2 0x22e412e8619124a 0x343c448891f014e 0x19f42ce892111a2) (w 0x754366821f15d6 0x360a0eac62115ce 0x1c1445c427d8662 0x24a44688d0f0c42))) (q (q (w 0x268c26641d583aa 0x2af612e8570942b 0x14cc3738d5b00e5 0x21b448e80930d92) (w 0x4540958183008a 0x26140b481670482 0x28a43a280dd01b2 0x224442787e905c2)) (q (w 0x9740358d0f11f6 0x1c5c44981648127 0x2ab206cc6db02fe 0x298448e40dd8a66) (w 0x364416846901ba 0x6dc0498a7310da 0x29c03588b911a2 0x3666828a548127))))))))) (q (q (q (q (q (q (q (q (w 0x1b6206ece070231 0x22e4468824184ba 0xcc438c40938126 0x230c30f856c8d93) (w 0x343c6a2879f0422 0x15b604980a71246 0x1bb409a806d012d 0x360438c88951216)) (q (w 0x21b441684690c3e 0x2af4427817b02fe 0x15b445c825d1a1e 0x24e049892311a2) (w 0x46204bc0c90539 0x2d4144413588d2 0xdbc16282c90546 0x99c131874f0e5e))) (q (q (w 0xb6c144cd651b02 0x23446878891123e 0xa222b6c0a7061a 0xc346878891123e) (w 0x1b9e22e803c8513 0x1d92449cd0f09b6 0x295434f892b0b7a 0x35143cf87d31126)) (q (w 0x188c30e890b124a 0x249c2b68289147a 0xa26053809311a2 0x1f1a2b6c61d0125) (w 0x1a6c32986ad06ca 0xb6c2b689250c02 0x351440187d3147a 0xfcc61c47c79256)))) (q (q (q (w 0x13448e886d0a56 0x224c4858a7901d6 0x24ac3e384db1a0a 0x28f44908d0f014e) (w 0x1e7c46882e1109e 0x188c48540eb9a8a 0x224e04988930f8f 0x248a45cc6230125)) (q (w 0x25944cd855f1896 0x1e1435e87cf06aa 0x2fd431a85ff0456 0xf420583c90782) (w 0x14f445c890b08ba 0x247c053852b0a72 0xb8c68788fb1122 0x224c35187d305ba))) (q (q (w 0xa246a2879f01d6 0x28f446882e1109e 0x3ac57e87c681d7 0x35143cf80931a1e) (w 0x16f422740eb90da 0x20b4311869f1216 0x1f4c44980eb14e2 0xb844278d450f3e)) (q (w 0x24c46882db147a 0xb4415186d681d7 0xdcc1138267069e 0x4cc6a2874506de) (w 0xc346878891123e 0x11e43ad422b8d46 0x1b7c08c805508ca 0x247426487930a66))))) (q (q (q (q (w 0x9d419481070256 0x65c1688a01058a 0xcc4113834504ce 0x1d143cf836f06e6) (w 0x343c47d8891123e 0xa24075822b10da 0x1566a280a711a2 0x9a443688051059)) (q (w 0x35143a28d65176a 0x343c07580551256 0x14fc4604055814e 0x35ba075c86d1256) (w 0x312c49389230af6 0xd4444986cd14aa 0x29c407586a306aa 0x1e14427882d0fe2))) (q (q (w 0xb8c16e82c304d2 0xdc416d8a3d05c2 0x247c053833106de 0x1544688d0f1122) (w 0x200c3cf87450bb6 0xf72113c2d10fca 0x312c39489230ca6 0x249a0cfc5db033e)) (q (w 0x18ac08c422b9aee 0x1af4161852b1aca 0x179c36685ff033e 0x343c69081f30412) (w 0x2c7c02a809311a2 0x29c16887e5099a 0x30ea0cfc9271126 0x8ac0cf4289834a)))) (q (q (q (w 0x67e2ed82890126 0x1c5424c851d1321 0x161432587570602 0x75452a8aa90cd2) (w 0x24c4908893033e 0x22520cfc0a70bb6 0x1b4c3ad8d7108c6 0x13ac2778345032e)) (q (w 0x143c1b7826704c6 0x247c4948a3d07e2 0x234468788fb1122 0x37606e8a1883ab) (w 0x8ae23284f10079 0xd1436980dd1ae2 0x15c41b7826704c6 0x7540cf884f05c2))) (q (q (w 0x343c47d8891123e 0x89c3cf874511a2 0x7560be8d68833f 0x24c0cf886d022a) (w 0x2b8c09a4093814e 0x24c416826908d2 0x89c3e9879f1a1e 0x29e1348e0c8127)) (q (w 0x98c06e822b0fcd 0xb842b8898b04ce 0x29c4168a71109e 0x24c49580eb0c02) (w 0x343c47d8891123e 0x1d142ed805511a2 0x351440187d30f3e 0x24e198814280ab)))))) (q (q (q (q (q (w 0x15602a856d1249 0x12bc28e80c70931 0x3ae26d879481bb 0x236c23d83e7037d) (w 0x1ac20cfc8d3119e 0x10441f742279af2 0x1374270875c8457 0xd1652d84e68603)) (q (w 0x113e22d84570eb9 0x289222bca0b0991 0x14fc44a445b88de 0x89e19c822688df) (w 0x17aa24cc62100a5 0xb8c47a44af95ae 0x22fc1098cca89cf 0x15b60fe84ae8a7b))) (q (q (w 0x240a358c27f0a25 0x1b5e1bb837b0bca 0x89c35684ab0cc5 0x1c566a288030672) (w 0x177a3e3cb111839 0x1f9e479895703fa 0x2c0968cdf155d 0x1f1e3e38d22825b)) (q (w 0x2782427c0370201 0xd5c65948918302 0x22e61ab8c169127 0x246a2f8c2130be1) (w 0x2b9429448c186c6 0x11742f948d18a4e 0x244c0c5890a9243 0x262e4868917122a)))) (q (q (q (w 0x5c24c8c4ad0d35 0xb44516844118be 0x278612e8b509337 0x8624dec39b1379) (w 0x24ca10cc0a50466 0x10fa119c93507ba 0x11ec11943dd84b6 0x1dbc48642338c86)) (q (w 0x28a6258849c8edf 0x28f6002812f19d1 0x216442f825d1a99 0x2a6417e8ae094e3) (w 0xc96147832494e7 0x202253cc45d154d 0x2aec62a4aad878e 0x2d6416b4abb83c2))) (q (q (w 0x33d425d8a54957b 0xea25dc61f167e 0xec46234acb88e2 0x2b5e0b58c608763) (w 0x2dfa570c16b1601 0x9c5bf4ae38056 0x2aec5f88a4c95cb 0x78414a8b830462)) (q (w 0xb4c16c8c89056e 0x16dc4d34231852a 0xb6411885a30b12 0x24324d3c295000e) (w 0x246c435866f0256 0xdb40e083530e8e 0x1c4c12e833117e2 0x161430d85fb1386))))) (q (q (q (q (w 0xb6c2c485b70bde 0xa5416c82d303c2 0x2f021a9c231020e 0x1a4c26b85b78256) (w 0x8c44d383550daa 0xaec2cd800915c6 0xb6416981e10c9a 0xa542db466f852a)) (q (w 0x1a4c39d830a8b6f 0x301c31285b7108a 0x73c004866f1386 0xb640f08231134e) (w 0xb4c32682bb0b36 0x49c0c745b7852a 0x8c44d385b70cdf 0xd4e14a835305b2))) (q (q (w 0x8c41a981cb0cdd 0xd4e4d3829505b2 0x16de17e8d05109d 0x132337c5470f0d) (w 0x28f45bc46d589c6 0x1cee00588608e27 0x1caa427c39b1595 0xbec16b48618256)) (q (w 0x19a432549a7838e 0xa3617a828c8c97 0x33fa16ac00705a9 0x1c67649c38222) (w 0xfee54083fa947b 0x1e82459c0051165 0x2c14947a18706 0xfe61fc8a1e8527)))) (q (q (q (w 0x1c3a50fc00716e5 0xde43a9470f8312 0x14f6005853c8ea7 0x26a2403c225100d) (w 0x19f402949a98d1e 0xe1e1c387a0949b 0x1f2a3d0c8631a85 0x19f404f47cb85ee)) (q (w 0x218e33489a8813f 0x2e5a390c67d0e41 0x17442c249a989fe 0xd541a88bf09503) (w 0x35e09d80d69577 0x336209dcabb0d75 0x435b43418682 0x2b2e2cd8599128a))) (q (q (w 0x158412f8e231239 0x117430085168ac3 0x2b9e552826c8a2f 0x101a575cd7d0999) (w 0x1f7439e4407883e 0x20dc57c8932883f 0x110a39ec4f512b6 0x209c474825b0a62)) (q (w 0x107e20f873d11ee 0x11ac56782331505 0x37e429888508467 0x12fc01e811909ca) (w 0x212417888f48e7b 0x20f44fd882e8fbb 0x2a8c49c4837904e 0x230648d88c11507))))))) (q (q (q (q (q (q (w 0x2aa461482371001 0x9a44e8480194ea 0x139e27388ca9547 0x30a2576c7b31231) (w 0x342a11bcaa9046e 0x112c41b4af985c6 0xf2e4c183ca906f 0x213448c8ded1589)) (q (w 0x14c448d4b039226 0x219c1a688f6960b 0x19c451d4a85950a 0x28ee582890c8ce3) (w 0x3182582c39b0075 0xbb41b94b1182fa 0x1d6c3ae81970f0a 0x1042944b138816))) (q (q (w 0x1ac28d40418a4e 0x5d60ba8554962f 0x40a58ec0df10ad 0x16dc17e803701ae) (w 0x35e1ed8100806f 0x2c96018817f01f9 0x25a420983770a31 0x124110870e9653)) (q (w 0x332110c317062a 0x288c13940cd878a 0x124c1d88abe84e7 0x26cc20d43b1852e) (w 0x2c2c4ac49b38b7e 0xae407e4abf91b6 0x19a45d042b98206 0x2cd619b886a9617)))) (q (q (q (w 0x1baa5a1c1fd1229 0x2c542464b4983fa 0x12365678a0b164e 0x2f1a58acb0b02ad) (w 0x9743194b4b88c2 0x7e00f85a496b3 0x25adc2fd1ac1 0x5e441d4b6f969e)) (q (w 0x2056003881496e3 0x155459b85330951 0x5f441d44a98882 0x5bc3654b3790f6) (w 0x5be16e82df1792 0x146e0fd806f0a35 0x17925b9c0e11a5d 0x169a208c4110832))) (q (q (w 0x55a0ecc1df03b2 0x29545858d3f056e 0x160c2d142b79552 0x122427c84d48b07) (w 0x1d1416189d896ef 0x7f46a281d10bbe 0x5cc41f4b7b8672 0x23c42bd88ee96fb)) (q (w 0x25ce4b988da9707 0x26fa5c5c4e30aa9 0x203c18c4b9583fa 0x203e2478c768633) (w 0x1f0215bc237056d 0x7bc57447c18cd2 0x2ba617e82d683df 0x25da0bac45f02e9))))) (q (q (q (q (w 0x10d41a94b9d8256 0x8b43b483ee973f 0xc2a20ac591082a 0xb5c01881eb0516) (w 0x862145c02d05b2 0x2fcc38c4219845e 0x21d2117c5ef0432 0x259a3b4c955069a)) (q (w 0x2b8416d8d650c46 0xe0c1ea8df69743 0x269c2eb43d5800a 0x186c62883d50baa) (w 0x250c5ee891e8bab 0x175e2c9858d125a 0x2e745d0861f0ba9 0x21b41ee892a8bab))) (q (q (w 0x10fc43743dd905a 0x359221fc9971272 0x247e16d825d15c2 0x247c496c6230bdd) (w 0x8ce11984c8923f 0xf740fb8aff0d71 0x25dc08a86530902 0xcc415386410c8a)) (q (w 0xc2438c857b03b2 0x343c47d891d124a 0x17bc009882d1246 0x175c2668b1f1346) (w 0x187c31184c9159e 0x4e21a8353173a 0x1aec28f845b1579 0x4540b587190662)))) (q (q (q (w 0x2582184cb0112ee 0x18cc3da86a70d32 0x1da41ef8abd08a6 0x5ac0838719087e) (w 0xc245808977022a 0x175400982330ca6 0x1e5c4b385ef123e 0x188c6a287d30996)) (q (w 0x10d41a98b9d0c3e 0x1a7c26d84488027 0x345c30184de87bb 0xf744ae89cd0aea) (w 0x261c4af83090ca6 0x255c4bb811510f2 0x25444458839124e 0x175400988a5120a))) (q (q (w 0x132c4fb85ef123e 0x35143e98d810e9e 0x188c2648acf0bae 0x2e7421a83530c3e) (w 0x4e30d891f0de6 0x21ea184c9671ac9 0x2b1449b85331622 0xf765ce84410026)) (q (w 0x143c232875b153d 0x212c2968719139a 0xf74428885d1082 0x1f4c2aa8441082e) (w 0x132456785d71a8a 0xf765508ae1173a 0x254c42b82f10a1d 0x17bc5708aa107ba)))))) (q (q (q (q (q (w 0xf760098717173e 0xf740e783b50515 0xa2e311801300fe 0x10344c784230d79) (w 0x2b844dc8451045e 0x1c0413683550ce6 0x4c03f80050c36 0x8c1018b9d0f72)) (q (w 0xa2c16982d71882 0x8e51b85ee8027 0x187c00982db15c2 0x4c539828a8027) (w 0x381428940138c46 0x16dc0a58102845f 0xbf41c7855907b6 0xcc420f414b9a0a))) (q (q (w 0x1a7c291823b09b6 0x9c4213842b0852 0x26e41c7836115c2 0x17bc229844507a6) (w 0x1430d821d1532 0xd7c0bd8b008517 0x1410e82710476 0x109421187170026)) (q (w 0x19ac1458abd0c36 0x12ec54c800d0cf2 0x73c1368aa5056a 0x2ba40e382d304ea) (w 0x87617e86230026 0x1a7c01b814b0a49 0x874682838f081a 0x19e4335828b157a)))) (q (q (q (w 0x2a9415a84bb001a 0xb4c54c826d04ea 0x2ba40e781c70c36 0x4c002800705fa) (w 0x45c54240378c46 0x23c412e83a88297 0x23da10ec457062e 0x41c0a5821d045e)) (q (w 0x29c42728a18843b 0x14942958d450fa6 0xad41ea84bb043a 0x1a6c2de8361154a) (w 0x17bc00980e70d3e 0x9d462880370c36 0x1c6210ec62305a6 0x103455285250296))) (q (q (w 0xf4c1eb83ab0d32 0xd8409e422f800a 0xe0c117413d8a0e 0xad425d84410a56) (w 0x136c09e83d70d32 0x4c62882d3043a 0x2b8430d86230bde 0xb6c0114037806e)) (q (w 0x269c5708623006e 0xde0f68e1c8047 0x28da09ec0071631 0x2b9c16941ed85b6) (w 0x8c30f8b6305ae 0x8760f68a988047 0x18541aa85470d79 0x1e74620870113be))))) (q (q (q (q (w 0x80c16b82d3108a 0x874011861f0026 0x2b8431185ef03da 0x87617a8da88047) (w 0xd6c0ad82390d7d 0x8e612e87a6845f 0x2e9c5e080c70461 0x18ac113423b852a)) (q (w 0x1552138c54d112a 0x10da145c25d13a2 0x129435542b589c6 0x30643ae865f0972) (w 0x3514401874506da 0x35143e986310b92 0x27144fc86e685eb 0xd7e43f8d8086b7))) (q (q (w 0xd8627b848909a9 0x192c32684930a09 0x9a441e43a98cd2 0xea61d48aa88757) (w 0x1a821dac661141d 0x1dd408c41ef83de 0xf563f8871487a7 0x179c15987850c72)) (q (w 0x133458f8601067a 0xce46bd8d810dba 0xf563c283d487af 0xf5c31c87f90c61) (w 0x2a7419e85e70566 0x360436e84cd163e 0x105c19c8d7b0956 0x30fa19ec601044e)))) (q (q (q (w 0xb7c20b833d078e 0x2a744ec85f30c62 0x12ac6c0874f099a 0x180411383391af6) (w 0x25a430f8918867b 0x51a1edc7770bc6 0x120c367825f002a 0x2eec28680bb07de)) (q (w 0x17044a983db0c8a 0x22a43ae83c30792 0x1e2c3bb8947120e 0x2b3c2668b1f0996) (w 0xce46bd84ab0992 0x23d41008601044e 0xa1a1e1c7810eda 0xf0c1be8c7f0af6))) (q (q (w 0x89c2668b1f0c5a 0x23d430083d50f0a 0x99c4548263032e 0x113c08d4287928e) (w 0x9fc59382870aae 0xf5c3c283d50bde 0x241c454833d04ba 0x12ac6c086dd128e)) (q (w 0x180411383391af6 0x364208dc8f512b2 0xb7413b8d0b17aa 0xce46c0874f0236) (w 0x49c3bf411b91ea 0x294c45b871702ca 0xa1e53b877e844f 0xbc40bb8a371189)))))))) (q (q (q (q (q (q (q (w 0x48467f433d90b6 0x10042a58c3886fb 0x1dfc43c88f312be 0x29941a483350696) (w 0x249c58989170046 0x1d143ec845d11ba 0x136c2768ab709e2 0x351444a857105d2)) (q (w 0x97451b87190882 0x23144a18905114a 0xcf44ae885b02ee 0x1f9c6ce88dc8787) (w 0x1d3c0bb857106e6 0xf5e18688c51b02 0x245c0118a9b0e25 0x2a74295880b183a))) (q (q (w 0x245a1edc8c5099a 0x1b4c3e187b30c36 0xf6c47983d7066a 0xb6c17682e911ba) (w 0x1c646a285710fb2 0x2414452825d146e 0x216c0bb88c51286 0xcf61e1833d12ba)) (q (w 0x5dc46282e1146d 0x2d146a043c390b6 0x1d7436983d78446 0x14b42978a1b08ca) (w 0x155416d82ed05d2 0x28dc38c8441099a 0x23144a18905114a 0x2c4a1edc93502ee)))) (q (q (q (w 0x286c3a287d907ae 0x13346a282db05d2 0x229412e8a370e32 0x5dc4628943120a) (w 0x2adc27984f109da 0x237419e885b07b6 0x11643ae433d8786 0x1f0c22085550a5a)) (q (w 0xf0e26589f708aa 0xbb612c82ed1ac9 0x1c5c0bf8d730f05 0x386c14343d7867a) (w 0xa1e19e817f0e2e 0xd344798ad310f1 0x20e21edc33d0672 0x23141eb83dd94be))) (q (q (w 0xf6c0a1440d9116 0xf6c206441f9116 0x231414383dc881b 0x332143c3db1116) (w 0x1e542378d830dee 0x23cc084853f0996 0x96c41c817f044e 0x21e41438935083e)) (q (w 0x241445283db081a 0xcf444588c51286 0x23144458718819b 0x334597895e8213) (w 0x33629581090662 0x5fc1eb82271515 0x2d62084c109067a 0x351444a87d3019a))))) (q (q (q (q (w 0x222c084883908d2 0x42630e80cd918a 0x1af2113c4191381 0x44c4ce42878bee) (w 0x5ec2d08783067b 0x188c06643d7819a 0xf7622e846e87b7 0x18d2206c3d710b5)) (q (w 0xf0c49a441f971e 0x20e40be808117c6 0xb846b282690f0a 0x3344a18905114a) (w 0x2a2c206830d1516 0xf6e18683db122e 0x1c7c0be80ad1c41 0x250c13482671072))) (q (q (w 0x3592206c8dd0546 0xcd4545840d135e 0xc3415183db11ba 0xa8e28986eb04ea) (w 0x97a1edc50d12d1 0x5cc357440d898a 0x245c4d684d68847 0x2adc49380cd0c46)) (q (w 0x21e4084895707ae 0x136c26689fd0a66 0xf5e4458555112a 0xa8c01581f304a5) (w 0x318c09488f30efe 0x149c083888b019a 0x97c1ef806b192a 0x13344fe839112d6)))) (q (q (q (w 0x24d444588950a56 0x136c49384d707ae 0x33431189170aaa 0x34943db42a39116) (w 0x1d5c48b82a3097e 0x334310862312a2 0x155426d84cd13fa 0x24d444588950a56)) (q (w 0x121c59042a387ae 0x17fc4a283df0a46 0x1094649896a884b 0x35143e98b8f17ea) (w 0x14ac26d84cd13fa 0x249c1eb8935112a 0x222c2aa895d09c6 0x109615180cd0c42))) (q (q (w 0x15040cb82eb1afd 0x98c13386030eb6 0x187c20f8b8f0c5e 0x25742778425122e) (w 0x250c48288a50546 0x12946a287d30e8a 0xf5c4458555112a 0x360a151c6a312ae)) (q (w 0x1e1460c8d7b0556 0x15541e48d5d07af 0x155c0ee8905112a 0x257c6a287d316a2) (w 0x250c44589570546 0x2932084c109114a 0x135c66d82d70056 0xfc46b288dd05b6)))))) (q (q (q (q (q (w 0x42412a84db019a 0x222c2aa84e3124e 0x16f431a41dd92ba 0x359416d82550d3e) (w 0x136c084825503ba 0x35143e9888b0aaa 0x117431189168213 0x1592066c109019a)) (q (w 0x1a046c1410994b6 0x2cac31485de83bb 0x2032151c4cd1346 0x26342b1441f8fde) (w 0x4761ed811c884b 0x2b5c6b989f31085 0xf6e0b5867b16fa 0x332213ca1f1c41))) (q (q (w 0x8fc18a431d863a 0x97a11fc27f0eaa 0x8540b4442b8ef2 0x10fe2cd8da4842b) (w 0xc52222c6510199 0x18f4222444f96ea 0x123222bc4710af2 0x27a406644598a56)) (q (w 0x12060008c2888b7 0x24da1fcc3f91731 0x2752241c9591426 0x121e1978a6d0e56) (w 0x62c49486230429 0x254c39587a90192 0xb443f28487019a 0x2abc49b418b84ea)))) (q (q (q (w 0x1ea406489590316 0x62e30e86230e56 0x62c3958499160d 0x1820c5c32f090e) (w 0x32429044878116 0x117c241448d955e 0x121c0358251091a 0x1ea430e808f1232)) (q (w 0x20441d80850116 0x121e40a80cc8907 0x364409f880318a5 0x53c6e1448d9a8a) (w 0x12ee06f83da8933 0x239226fc17707b5 0x13b647b88f11242 0x76c13f82dd0441))) (q (q (w 0x1ff40368cf283b7 0x123e24780cc8443 0x33214fc637053d 0xa44066428f851e) (w 0x13c632680cc8523 0x33227bc64f0199 0x18dc14e450593aa 0x127631b849c853b)) (q (w 0x33228fc6690199 0x18dc24b44898912 0x126e31b849a892f 0x33224ac4950199) (w 0x191c06644938926 0xa5614a80cc8a4f 0x3322acc66b0199 0xa5c06642998532))))) (q (q (q (q (w 0x15d65a780cc852f 0x2c6a2c3c6370b0d 0x30a406645b78c6e 0x175e5bf80cc8bab) (w 0x3322f1cc430199 0x18dc57a45f79796 0x36e06d80cc8c2b 0x2c3a316c63719a5)) (q (w 0x254066462f8c6e 0x18e663680cc812b 0x32ea31ecd030199 0xfa406646478c6e) (w 0x193631b8b0687d3 0xb92327ca5d0199 0x1f5406642e58c6e 0x184e31b86128ca3))) (q (q (w 0x33232fcc030199 0x1e34066466994ea 0x19e65cb80cc8cd7 0x332101c2030199) (w 0x18dc59e46a19192 0x1aae65480cc8d4f 0x332357ccf50199 0x325c06646f3994e)) (q (w 0x1c0660380cc8def 0x33225ec4bd0199 0x347c06647139a1a 0x1c7e65180cc8e2b) (w 0x3323b4c63716d5 0x2954066476d9552 0x1dfe3d780cc8eeb 0x3323c0cbc10199)))) (q (q (q (w 0x18dc69047839b2e 0x1c8631b87208f1b 0x2cfa3d7c6371b75 0x386406647c38c6e) (w 0x174e2e980cc8fab 0x3320e1c1c30199 0x18dc01442cf859e 0x1a1631b86848053)) (q (w 0x2223cec6370f39 0x22cc06640898c6e 0x168e2d180cc8fcf 0x332000c0010199) (w 0x36c406647f99362 0x7060e080cc9017 0x33240ac9630199 0x27d4066405f80be))) (q (q (w 0x210e46380cc9073 0x16ea42dc63713b5 0x18dc4c445bb8c6e 0x21e66f280cc90bb) (w 0x332445cccf0199 0x29fc066464b8c96 0x36606c80cc914b 0x1e1a29ec6370a79)) (q (w 0xd4c06647878c6e 0x22ce31b898a86a7 0x19ba118c2310199 0x18dc666466f8c6e) (w 0x11b631b846c916f 0x332462c9a90199 0x295c06648c795ca 0x237631b8a289193))))))) (q (q (q (q (w 0x102479cae30199 0x8dc06640418c6e 0x55e0ab80cc846f 0x332482cb150199) (w 0x19c4066491796de 0x200640080cc8ce3 0x33248fcb0b0199 0xea406643b18762)) (q (w 0x1f063e080cc8753 0x8ca2c1c5830199 0x18dc09e42338c6e 0xade15b80cc827b) (w 0x25a493cb770199 0xd8406640978c6e 0x8ee11d80cc86c3 0x33231bc80f0199))) (q (q (w 0x19b406644818902 0x33619280cc8cdb 0x65c2e68225137d 0x10741e4875b0f7e) (w 0x2a7450d8b590c6a 0x9744a389071152 0xc962d9869e844b 0x4040f1817f007d)) (q (w 0xb34060800701fe 0xfc06080d6807f 0xbf4239869f053e 0x341aa8326807f) (w 0x1c543278acb0a4e 0x122412786230b12 0x35c39c844081af 0x22c0b3816b06d2)))) (w 0x2d5423684db038a 0x135c395812b000e 0xd78056 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073959),(7,5132014178744612506526785484234889),(8,657604719695413264),(9,963884132261617799),(13,10847144907794660253719),(15,59485062437019639940397353020015870024),(17,136903090692231),(20,981902925864427635),(23,9335043359741414146080),(27,8597223189171867369610),(29,1540279456911474758),(30,193519952724000),(31,5132066189152294008878099034480755),(32,8080637785666051260531),(38,193520221224992),(40,1558296054712582170),(41,136354878382214),(42,14362787926),(46,15705333967),(47,9187537010630480781426),(48,1116995522328051832),(49,76472675437228434505547921),(59,123616354679162591376637986),(62,788223404620783751),(68,69521278376644494291419251),(73,12683968544),(74,9003029041347177382002),(75,950359589014364275),(79,1035928528602734624),(83,202318528995345),(87,6973639401789924311054),(88,1139531116342124698),(89,549957784193497929607120731413282958934050),(92,11807033199947459985440),(95,203417369329699),(102,100617461899378),(106,954879131560116373),(107,968376735967273095),(108,76473745596106880232661106),(109,76473745596115128784969842),(110,121510397894811),(115,14362820694),(117,119305400483869),(118,6715335505092050804790),(130,37887237359087562859652910133361606792),(132,481935193277063238),(134,122407096840672632358789126),(140,193520221159456),(141,9150639005135713271863),(142,871610736320549318882520326214),(143,120408805433478),(150,8634062628076712738963),(154,193520220766225),(155,136355080093911),(156,3689758678595844456477),(157,9335151504415446753448),(158,837770147750010995),(159,50583642456090),(161,4026925088),(163,1540279456911376406),(165,1135027515104124989),(166,96217737674904),(167,1135020366264647741),(168,1540278906820018198),(169,66496823744058005826723980),(171,76473745596093685287944306),(175,9335079424828693086347),(183,7870322672225898957079418149060642),(184,1540279456911474710),(186,48383813427217),(194,80273610948643),(197,74961887160650264221007992),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(207,7018293144695921571928420030791706),(213,194621209362531),(222,109411771653779054783848495),(223,1558295504352788506),(224,9335110950026084720754),(225,8486520188039171563634),(230,1121530459983372463),(232,481918149437308975),(233,113261442965585),(234,96217804783761),(236,1612345298024603689),(237,52174531574135881641439197620817240110),(238,544999883388977184),(244,1855549572299227168),(246,12415524896),(247,75264635254997320633229446),(251,2170465435547780508135207559380998),(257,102816686727282),(258,10470228001),(259,10994736881380184383498),(261,1504246261309063182),(264,12550668445),(266,1035946125889749146),(267,1053944579064430763),(268,579418808948415062281202778248),(269,1053944578930204810),(270,6752323570481717518472),(272,69520835506133846053937167),(274,578521232267584156467003282005768632918056),(275,2515288693821595278891962281033762),(276,12214255649),(277,12175256457150223441930),(279,76473561092620302077370516),(280,102816619380850),(281,70730646931578211273465906),(283,1139547609687761010),(284,468422745127247904),(285,8338910223695779127410),(287,6369444173129812637842476311650351),(288,56628540203022),(291,950361788171845811),(299,9187455948034801893520),(303,1504246261309030414),(310,1121530463070388391),(311,1504245711217672206),(312,68725651234848),(313,517963990832963606),(318,12684034080),(322,11289668611578937106450),(323,9335043406478376927403),(324,1139547610627408053),(325,66525822574624),(326,100617461899411),(327,100617462112370),(328,102816485367922),(329,76473192009125538680750227),(330,102816619585650),(331,100617327632498),(332,102816350888050),(333,1116992773615460380),(334,819754100241612915),(335,837768498751094899),(337,34760639186070445586989094),(340,819741454247182390),(345,68723436568618),(346,66527366406200),(347,1139547609688113266),(348,972877036053012616),(350,136904768463029),(351,134700644655253),(359,1017933924591100018),(360,420),(362,1035930730914758803),(370,69520097640890996618289267),(371,14698127513),(374,25841274978329),(378,20771641873126626801578155610669908002),(383,9187505471138766872729),(384,15052993573043837698114),(387,136351858475160),(388,95667175751712),(392,1121530463070650568),(396,37783211921946417352228890),(398,9335174026812032729202),(402,1121523315305283751),(413,4243215057748501389391),(414,96218006134923),(415,1558330689328922698),(416,14020088509751536082989),(418,3948067152569081397327),(423,2515266397298923014271456770277404),(425,102816619053134),(429,396360201676382240),(431,824185123242246158),(432,136903627808882),(433,183623744045070),(436,102816082534535),(446,120409073885329),(447,87971467518094),(448,14794739153262386675778),(451,118210990121095),(457,297137346941367964621597106216),(459,13208337187768711700553),(462,136354006221005),(463,1121530463204868153),(465,6936818045462168944774),(466,846849518089030855946956030024),(467,500916249595990120877827675837286534676546),(468,626472923849592661209804882034),(469,138548129792049),(470,11745304721),(472,8634044614227690414194),(473,15369437304),(474,76167713706561581011558432),(477,1035947225669755014),(481,123314123359377918959812633),(485,564565645203929936007949082760),(486,1117010919316668568),(487,1121522765482352793),(489,468424944150511648),(490,2535598340524258100388636762972194),(491,1012672735015357640706493792288),(492,202317388120111),(493,10200817688),(494,68724778598429),(498,1121523865060548665),(500,9335174021861613166706),(503,12175256455500821782538),(504,66524144861216),(508,9335110971468977643692),(509,1053963273782313099),(510,120409141239978),(511,626468388938715869480406302854),(513,12618090910408166268998),(515,1053962173599563979),(517,2434136767347830231678982132613144),(518,100948589850123809736286222),(520,1630361895557537869),(522,2211005499581924213504224828604426),(525,12322888959833724805134),(527,1000367381956234640780901908562),(528,995415378242396298),(529,6107562013),(530,481935743771074586),(531,1035928531287408785),(533,1945599024791339022),(539,66527366414392),(542,26599578134329822517215302),(543,134702188298408),(544,6174736416),(545,414379548256632864),(546,124258908258418),(547,139102919409821),(548,193519952330769),(549,13825605713),(550,837768498281513018),(551,427411269541433626037819477481425268195334),(554,1585317101915709472),(555,97863179329587),(556,8458391237142673787398800298926106),(557,1139547609016713330),(565,63779392602162),(566,981904029939548275),(567,68724845707293),(571,113809990828177),(574,1035941177348661382),(576,76473745632143375913828466),(577,1116995523670302840),(578,563016481593032760),(579,1035946125620830322),(580,118211795902578),(582,37783175028475312430604314),(583,120410953375858),(584,990912328974688403),(585,118211661160562),(586,120410684416114),(587,981902380739747955),(588,114857251076358494183194702),(589,963886882650996851),(590,981901281160478835),(591,139102986346675),(596,8043708243432174190624),(599,58830449360938),(602,30790016974870),(603,102814606057617),(604,66528238829624),(605,684594975807381527),(606,1049459124130234482),(608,1121530463137489065),(612,416),(613,428),(614,424),(615,8296332496021207130562548075782162),(617,842269349062525062),(623,1245217),(627,1116994974383554617),(628,70726772624412777812230184),(630,9298212968724599095344),(632,134155586650226),(634,11585037196439035723823),(635,134154512908402),(642,842271545871089778),(647,66526359519264),(649,32438948806682),(650,1504253408134668358),(651,4612167947022185529373),(652,454634856505781752285016908601761049657410),(653,3800385095994014294027),(655,139104933027954),(656,120409074057386),(659,134704335839346),(670,8670811987839701573747),(672,2515266406971510306941989988876316),(674,1026942225773822109),(678,68723436552224),(682,5906235424),(683,68726658236496),(684,136905641074802),(685,119860592590929),(686,12322888959833657434129),(687,517972787932479526),(688,827014676889565655717609332750),(689,12765628834750780792858),(690,12322906976431257542726),(691,1585317101915340829),(694,481939041164943407),(695,63779392733266),(696,3691380761),(697,32438814507037),(698,986406529451376754),(699,1135043460169924701),(702,194620672491619),(703,194621209395299),(704,827014676003959742973000204302),(705,1058472916428152946),(706,15705358563),(707,15436898419),(708,1859759),(720,11745362055),(721,124255217016946),(727,468422742979641361),(728,981868287690743863),(730,68726658187306),(731,1117027412326383731),(733,1044962120431878259),(738,2454431560583041301546289728946210),(739,626469297367214153663883133102),(745,626472923849565622568469332082),(746,1139547610761887858),(747,102816619479154),(748,13355929156955920621615),(750,66527433523256),(751,26391433527334),(753,101167351881842),(758,15906685155),(759,1425454),(760,129205234262155),(761,68726658039856),(763,1121520566459342962),(773,62266395009593959575568431),(774,307042076882487431396084695084),(777,121510196109427),(778,1040433780785995891),(779,1139539362880913579),(790,8117553798412569755763),(791,9335110967619747274867),(795,986406525491798130),(796,124259378307186),(798,68312389450507019835555954),(803,837770147146121331),(804,128653330300961),(805,1139547610090717298),(806,6899902034917157068915),(808,9187496480434736799858),(813,76473192009122789901680778),(815,846779544618819698),(816,68723436544032),(817,13724918087124272185396),(818,13724936101522781667380),(819,13724936103172250435636),(820,1139547610090455154),(821,134152365400178),(822,1121515066619011186),(823,9335038907277064642675),(824,1139531664151781490),(827,213862662881379),(828,120411020517490),(829,10201727009),(831,842257802512646278),(834,950361788238839923),(840,13892845713),(842,255041945181199821217651351566),(848,1139547610761625714),(850,102814740168737),(851,9039742366815723044979),(853,1139534962686836850),(855,1139547610493157490),(856,517946396431958042),(857,100617260753031),(864,517972787932512298),(865,14351864145614343323654),(866,2089335797133173826439968242941962),(867,14499438098204019736582),(868,12683960352),(869,14315123789751604543522),(870,963869287847886934),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,1585333595462623264),(875,199027308986435),(876,463901001410535438),(877,12550561934),(878,3547451),(879,50032946708506),(880,100616455323795),(881,3186959),(883,193519952715808),(884,3318031),(885,32989308600346),(886,3547409),(887,3959816221),(888,3186967),(889,1121511768487010418),(891,76473745632148873740353650),(892,968389381021966478),(893,14499591230488700059682),(894,14647165183078376472610),(895,14794739135668052885538),(896,8670816494190054449266),(897,3187043),(898,66524144853024),(899,10884029392041627942946),(900,986373540344283169),(901,2150183023526277184971203076702218),(902,100616052646033),(903,262473513392659557448776220682),(905,1026941125993382002),(906,1139534963089514610),(907,10268844167),(908,4026916896),(909,517946946456313882),(910,307045703955139225256402108448),(911,9003065053099081228402),(912,9298194907592080949304),(914,1139544861915447469),(915,995415378779332754),(916,1139544861848338604),(917,11745312903),(918,100067302817846),(919,3547447),(920,614054529363309102598229131288),(921,3350841),(922,833262149740863630),(923,118210788270163),(924,138553096110173),(925,76473192153242926384005267),(926,106394770266968804477763616),(927,702641815480746017),(928,828746454008922201),(929,80273610948675),(932,68727262240860),(935,3547457),(936,102814740168732),(937,2332724718724998253256490438705158),(938,11437499272096421175334),(939,1139547610359202005),(940,3318091),(941,14942313105852063088706),(942,15052993570294320398402),(943,10335953035),(945,80273610948709),(946,1657393389530579023),(947,3187019),(948,1062978718233084019),(949,1035908187906162790),(950,1139547609687883890),(951,6937153602761000305435512970862614),(954,1139547609419415666),(955,3514703),(957,3187027),(958,1504245711217238030),(959,76473745596098084139671666),(960,8338910223695174844530),(961,9335174026812368273522),(962,1842027226665984034),(963,8117553798412234236019),(964,532370438769445160685260710023),(965,3514711),(966,6936818044912748806259),(967,100617259786279),(968,1116978479696125980),(969,3416411),(970,68725382578205),(971,3514715),(972,4612208486567603830816),(973,916177787583101432530488442964),(974,981902930159394931),(976,968376736571383963),(979,468422745127256096),(980,1116972981198831736),(982,1053922586415644778),(983,76171514150199427010560115),(985,5906227232),(986,66527366348848),(987,1504258906229694538),(988,109413756493959),(989,1058466873409683661),(990,61146921947822517541241761887934545954),(992,626472923923384140555722621042),(993,569508639911113083534869594227),(994,3416427),(995,486432194492227616),(996,1892398),(997,9335174024060367970472),(1000,14698537099),(1002,828762947488817266),(1003,175937363083296),(1004,226504563097632),(1005,128108541436072),(1006,1116994972370288697),(1008,411078048925822023393198867443441444667426),(1009,118211594281094),(1010,3449203),(1011,102816619257970),(1012,1441182120482701337),(1013,104580127104908851625443387),(1017,184174372323360),(1019,1163297),(1020,990912328974811250),(1021,8486470661088258408595),(1022,8486322008206566809616),(1023,1026942225639629000),(1024,626472923923406661850783613042),(1026,12550643857),(1027,7383589410300383433029353218596896),(1028,297137347494716231541116469282),(1029,9335174026808475754610),(1030,921139219441970303187357958226),(1032,127008090284239),(1033,819754099772031030),(1034,571997215002210520882378014834),(1035,1310747),(1036,1441184320109936669),(1040,1117012018358452376),(1041,96217066496016),(1051,623987673857896962906264961040),(1052,70729060313450380912541810),(1057,120960977100914),(1058,118761685901447),(1063,12618523262569463603279),(1065,74960226922158432969752718),(1069,837770147146031219),(1070,579422134970316159343226077299),(1072,120409074032775),(1073,5132066197918740406717715165331656),(1084,68916815462319288170643570),(1087,15975704552955713945614),(1088,1121530461929537689),(1090,6715335494645951447094),(1092,837749804301860922),(1093,76473745587107379573063794),(1095,927821796849270862),(1096,7969898749689559416977),(1097,139100771664029),(1098,6174670880),(1099,981864992377716826),(1101,950362337122140307),(1103,8633918497494601515146),(1105,100615113023631),(1106,1139547610493419634),(1107,120960977576075),(1109,71946493676244855658828510660783128590),(1111,1135006073687965820),(1113,7505070978810781986970028349177906),(1115,6899902032168378056819),(1116,139100771729565),(1117,353),(1118,6973711533054328791094),(1119,129205167079563),(1120,100954604150796859099545614),(1121,14698373280),(1122,1121516718168154226),(1123,842273745229897842),(1124,15369388146),(1128,9298145413631751454874),(1134,1103501769634365555),(1139,963872582959571002),(1145,896319142465953906),(1154,76473745596113477034147954),(1163,8154429267762761384050),(1167,1139547609419292786),(1168,68726658031664),(1171,118211795427442),(1174,1695790),(1182,1035926881885814886),(1202,13429788191944845393964),(1204,1504246261309063238),(1205,183623744045126),(1206,129207382007947),(1207,136904567079064),(1208,4026990640),(1209,8634112154473641828406),(1210,842274847292006575),(1211,13892796551),(1212,65289816399338940839116936),(1213,481917599077490714),(1214,3449209),(1215,1139513522210095274),(1216,233651523108934),(1217,1026940026482163865),(1218,3383599),(1219,1441220603389673501),(1222,347),(1223,8154397743114857177230),(1224,1121530461929758904),(1225,517964540790104090),(1226,1310859),(1228,3383611),(1229,8080367507011749019670),(1231,1139513521673158810),(1232,15436898511),(1234,1121514518809747513),(1235,136901479964807),(1237,1585335794418319377),(1239,12282380345),(1241,36573806464478870050832398),(1242,1612355193965133894),(1243,8486430116046624153744),(1244,1026937277300465809),(1245,12765664863547799822362),(1246,103367400792108542871592982),(1247,11142297321521979711530),(1249,10537296017),(1250,175925618925600),(1251,76473745672675772358877330),(1252,7600842269375557877894),(1253,1657391190574424112),(1255,11142315338119512449038),(1257,176477790928928),(1259,1396182408629731366),(1260,1441220604195176496),(1262,63228495937586),(1263,1121521666105204940),(1264,1657393389530382383),(1265,139104596893867),(1266,2213875027614258954266),(1267,1121523864993988761),(1269,13892722721),(1270,113811198836890),(1271,963850593868234838),(1272,819733752699076654),(1273,10738704531),(1275,3514721),(1277,4612095889977903546400),(1278,3481935),(1279,6979977264),(1280,3449143),(1281,1139531114798727325),(1282,3383643),(1283,927825094242844729),(1284,1062978719843696715),(1285,3416379),(1286,468418345470124064),(1287,1134987379708313724),(1288,837755852756664378),(1290,359),(1291,113259361976353),(1293,3481903),(1294,108202661326189092844003375),(1295,1035928531287408787),(1296,990912328639144093),(1297,343),(1298,9335151499467107565724),(1299,1932092074401251350),(1301,16980418780),(1302,3449175),(1303,3383639),(1304,1035928531555958918),(1305,819735405792378934),(1306,13892796555),(1307,3758481440),(1308,3547439),(1309,1135026966689980494),(1310,1035948325248549011),(1311,127005875388591),(1312,1139536064883155144),(1313,1117010367546597430),(1314,75264044968212307621019794),(1315,3416445),(1316,136901480038553),(1317,113810192179339),(1318,126456119214201),(1319,14315123807345938333762),(1320,16980418748),(1321,12550668435),(1324,8633923006042299809964),(1325,335),(1328,14698373262),(1329,247613398287984797593985490978),(1330,120411020517523),(1331,100615112966278),(1332,102814740168794),(1333,11745312907),(1334,12550791307),(1335,119856431841313),(1339,14698152083),(1340,963883580156223569),(1341,3383631),(1342,2892111),(1344,1121524965713928361),(1345,9298212975317508284491),(1346,138550948626493),(1347,1103501218134016168),(1348,1035930179346415677),(1350,14698127393),(1351,1135035759427665981),(1352,128652524994593),(1353,136351656902713),(1354,15369650290),(1355,14563278880),(1356,16711983288),(1357,102816686727315),(1358,3481969),(1360,136353804386393),(1361,544984488548237329),(1363,963883580156223566),(1365,10537353369),(1366,297137347494756763937762803746),(1367,8634062630277010899082),(1368,128653061865505),(1369,1053925882802675799),(1370,8486484158686758821927),(1372,931043344219167655751412285492),(1373,1139535512979595432),(1375,96723216208173269390852128),(1376,1117005967486844960),(1377,486432744248049696),(1379,13872496542212319518776),(1380,6862895945783870365754),(1381,9335083945472898482290),(1382,13208332681418425950255),(1384,102816619282566),(1385,12550643865),(1386,1117021357562339383),(1388,119857237147681),(1389,13651153631026661179442),(1390,31133086873890274567962641),(1391,136903694032953),(1397,463918595744325646),(1398,1117005965339328544),(1399,113261912137782),(1400,119311374590104),(1401,1585335794150318160),(1403,120960977617083),(1404,11806479223651947700256),(1405,309517956149306867213540851746),(1406,193520221151264),(1408,13892845703),(1409,74961887246206006582435872),(1410,12618036865563303231567),(1412,6174736463),(1414,481935743771099215),(1419,644071375254183978),(1422,8486186877130685997079),(1423,3481963),(1425,120410617364573),(1426,972861642084851847),(1428,55497419007054343473973257905663180870),(1429,13208386729564038815782),(1430,981886983818403975),(1432,128652524994609),(1433,309515236398254127625273671714),(1434,927827290380279867),(1435,1116981226327212048),(1436,108202698242195238399959087),(1437,9187577548526832779416),(1440,9298194954321929101383),(1441,8634004010904221769771),(1443,1711436585058926652),(1444,481918149437284378),(1445,202317387915281),(1446,1035946125889749126),(1448,1657393389530382384),(1449,3449191),(1450,118211594215559),(1451,517249969341432039186687935647780430217282),(1452,202317387923503),(1453,1121523313090437255),(1454,14430126281),(1455,120410617782426),(1456,14698045582),(1457,118211594543239),(1458,1135043460975263849),(1459,136351858401432),(1460,101167351988371),(1462,1121523865061097589),(1464,136349106503713),(1465,11437373171306787553299),(1466,2028404386284037923462673126735878),(1468,828762946549137542),(1469,4612167936026800947247),(1472,136901480013993),(1473,8634112156672665083962),(1474,4612167947571941343249),(1475,139104060383445),(1476,76473745623141674552754376),(1477,66526292607008),(1478,828762948495360138),(1480,1117021365884239977),(1481,9150548929847785488473),(1482,91277847448039477437923375),(1484,1139539913039519898),(1485,1026938926232289433),(1495,13355924648408021327914),(1496,3246987288378746650656),(1499,68725584363552),(1501,1630371791766306890),(1502,503638508511097500995821946896978467684418),(1512,13892788369),(1514,270363),(1517,136904701567177),(1519,202317388111945),(1520,113812004118673),(1521,120407261945998),(1522,120407060521102),(1524,13355924648406880313355),(1525,465521978879489530049099808910),(1526,1441184319908610073),(1530,202317388120143),(1533,1585333594590093344),(1536,102816485294234),(1544,100616656593031),(1545,8412557571359201657000),(1548,15089999657227509891106),(1549,1261601),(1550,202317387915311),(1554,9150404784419448447030),(1557,1693419988130259000),(1561,123616539322239865447612450),(1564,990912328102273181),(1568,68915671629080378624761991),(1570,12175256455500821782571),(1572,127008023134343),(1573,1121523315305160857),(1575,12322888959833657188366),(1578,1026919682631098536),(1579,1139544860908806301),(1580,1950085030084952078),(1582,1666466560019808338),(1583,120406858768467),(1584,10738606215),(1585,120960977551547),(1587,11437499272096421175318),(1588,1121521114201645228),(1589,1139544861848600780),(1595,118211594018951),(1597,118761684885575),(1599,1630361895557636173),(1601,1139513522210095258),(1605,1139536064882999453),(1606,10738679823),(1607,981904030141407378),(1614,842273196279382070),(1615,102816619479187),(1616,127008090284167),(1621,86321998798990),(1626,486439342592876576),(1627,118761685377159),(1630,1139547609419391129),(1631,981870490338172944),(1634,87971266175111),(1636,927840490828922958),(1642,101167351947411),(1645,127005942538415),(1647,1053958323832209555),(1651,1666466566462398514),(1657,8486430115490425069607),(1659,14698152093),(1660,8633913996085943459883),(1661,8043483057952845250653),(1662,5756041755717075517473),(1664,14698127505),(1666,1121521666105114777),(1667,3367548648892260790728930442054176270729756678),(1668,810742502202146832),(1669,1441220604195176480),(1671,14362001441),(1672,9150620988537844391975),(1673,1441220604195110944),(1677,1139539913106481325),(1678,1139547609687875765),(1681,175925887361056),(1688,1116992772810154000),(1689,1139539913106366621),(1690,130306826453197),(1691,1121523865061089449),(1694,1414162721406165018),(1695,16711983320),(1696,166029410254886),(1698,413),(1699,14942425704639981224002),(1703,108211921663782136115421222),(1704,11745362065),(1707,1135026962529230864),(1708,297140974715023048830978760738),(1709,414374600185864224),(1710,15053106169082238533698),(1711,11437526291494759424041),(1713,86321931640974),(1714,3758489632),(1715,411078048925814595148352666896638757109794),(1716,96218006110353),(1718,1914089222441812010),(1719,921139219441970303187357696050),(1720,15052993575241854238749),(1721,10537279627),(1722,13892968475),(1724,381),(1725,68727262240828),(1728,432),(1729,4026990624),(1730,32989040082969),(1731,4125806661722910743014263376384913609589063714),(1732,175925887434799),(1733,11878727712),(1736,32989308665882),(1738,8043708243427744768027),(1740,166029410222094),(1741,206716307021912),(1747,9297978718315480530976),(1749,76472675473257231524511897),(1756,10470162465),(1758,8634098644228005576842),(1759,1693419987324821559),(1760,13208332681419566997542),(1762,1117005969499996217),(1763,9150404814659709632569),(1764,123616354661145993307029538),(1765,1121530463137374361),(1766,1139514620849135674),(1769,1139540462795194525),(1771,113260167282721),(1773,1135035763588415581),(1775,108203104088588605979025455),(1776,113648177682804466787369016),(1777,9150639005135377129515),(1781,76473745668169972097417368),(1783,1116994972370542650),(1786,1135020366264770638),(1788,1135024764043100249),(1790,1035911484024758359),(1791,8043708236831480209423),(1792,8486470663288825249975),(1794,9298212957725321977899),(1797,1035937327380496551),(1800,1040432681274572938),(1801,1053959970750283865),(1802,963872585039945786),(1805,120407261847691),(1806,1040432681274458250),(1810,9150512881256066572303),(1812,842273747645841542),(1813,1135024762164027481),(1816,1117010367815032890),(1817,1117012562409136157),(1820,1504258906229694478),(1826,96217066496033),(1828,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7162b28269105d 0x35946c18a8f029e 0xb6c0f1c4cb0eee 0xe4401282bf0202) (w 0x13fc1c384d70622 0xda4225816b0306 0x1874310808b02ce 0x93e311872b0256)) (q (w 0xe1c3ab89c70621 0xda4003818309fe 0x22c0b3872b0256 0x1352127c24f0c42) (w 0x59c1b4824f04ae 0x7146b2424f8116 0x9408082db1bc2 0xafc25484db09ae))) (q (q (w 0x35143fa844b0ca6 0x19aa0e2c4cb0eee 0x31ac18f8389093a 0x246212bc61d0d76) (w 0x7144898dc51856 0x12a426d84d70722 0x188c00382570ca6 0x18743108d450fea)) (q (w 0x13520e2c7390a56 0x188c22581c5152e 0x716311844b112a 0x135c12b839103c5) (w 0xb6c07b861311ba 0x71416b85d70df2 0x1c225824f0306 0x22c0b3816b06d2)))) (q (q (q (w 0x1cac095861d0c46 0xc8c42941c581ae 0x78e16b86b3055e 0xc8c127cd8b04a5) (w 0xf3424e871484af 0x1c52886170012 0xb3439c8ac0859b 0xb3401981f0859b)) (q (w 0x93c12582090642 0x4dc0f183071526 0x18842c4816b06d2 0x1cac095861d0c46) (w 0x59c0e283ad01ae 0x218c26a41378116 0x1a4c26a41e38d1e 0x19a40f188dd03e2))) (q (q (w 0x4fa0f1c0070e52 0x136c2ad84d508e2 0x188c39c8441112a 0xcc1d781e2849f) (w 0xa2446e800909b2 0xc8412787290cd2 0x41c003824b0412 0x188c310861d0b12)) (q (w 0x1f6c15e80088067 0x94c193807d04d6 0x1cac09583690066 0x25bc06b862102d6) (w 0xeb409b808b02ce 0x25d434c4033838a 0x9ac3ed843f0012 0xcc191825300fa))))) (q (q (q (q (w 0x35c310872b12de 0x4dc04581c5075a 0x1acc16d82568067 0x1cac06b803305ae) (w 0xce045816702d6 0x1f632f84d30655 0x6fa06bc5350849 0x41c2228471131a)) (q (w 0x1eb4534888f07ce 0x64c0ca86230c3a 0x4de09181270066 0x4dc09586230111) (w 0x4de31080330246 0x1f8a0e2c0330cfe 0xb0419780970066 0x60a0f1c1371802))) (q (q (w 0x32c0a484d501e6 0x5a412881e281e7 0x124c0794149826e 0x294c0a482990cbe) (w 0x4dc0e281690102 0x2a0c3be883c81e7 0x226c3f141499236 0x299c51941c584a2)) (q (w 0x5a401981c483c7 0xcc07981e3026e 0x29ac0c7403394da 0x2a4c6b240f38e56) (w 0x13342bd8d6c826f 0x7162718936831f 0x92e43b855f10e9 0x93e478855f11dd)))) (q (q (q (w 0x9ec27a82ad08d5 0x2caa129cd810dba 0x2ab431842578b7e 0x6843e5426b8c66) (w 0x23bc6ef88ca857b 0x119453142cd91e2 0xc7e2958440860f 0x2ec2191c7ed1add)) (q (w 0x1ecc472436988ba 0xf363d988ce870f 0x121220ec27f12f5 0x18742f744259526) (w 0x5cc26d831e887f 0x3ac432431f90ca 0xa742e386bc81d7 0x277c3178d1d0922))) (q (q (w 0x11ce2f786c911ae 0x11cc46985330881 0x5b4019831f09b6 0x124643284ff108e) (w 0x5b4248879511c1 0x136c43284ff108e 0x124630f88ce82db 0x5cc249c4db0f66)) (q (w 0x2a4c017453590ca 0x237c26d88d71306 0x11745e888ce8b67 0x16fc2d787a7104a) (w 0xe0c1c4850904ba 0x5cc07588e10b66 0x5b446f853511b2 0x136c18f80330bde)))))) (q (q (q (q (q (w 0x14e418340eb90ca 0x1bbc220855505d6 0x220c46a88df1b06 0x232c19b84db119a) (w 0xc1a0b6c86502e6 0x360c377855505d2 0x136c466888311aa 0x232c29c8173066e)) (q (w 0x5b427f884710ca 0x136c0b9844101d6 0x5cc3ca40eb90ca 0x20820b6c86509b6) (w 0x24c35e42e98706 0xf7c2f285ff0c56 0xe1430f862d12e6 0x236c3c388d71712))) (q (q (w 0x50a18fc4cd163e 0xbac18386d30692 0xc7c46f850f05de 0x11944678d710c36) (w 0x220c46a803d0dce 0x14ac07584db119a 0x219429988d30a72 0x3ae43281731176)) (q (w 0x136c43281730881 0x5b447040eb81d6 0x109446f40eb81d6 0x1dc1b8416d89b6) (w 0x1de23283070eba 0x1d7419a8c331ac9 0x195c32c81dd0d02 0xaa40a98a3283bb)))) (q (q (q (w 0x59404e807500f6 0x27438b82a8813b 0x1aec0f38a86813b 0x5040a28b2501f6) (w 0x2a405181610552 0x204a04ec0ed013a 0xe415480631b56 0x13da04ec09d0062)) (q (w 0x358c51940a984ea 0x506298889481db 0x1a520a2c1df1665 0x5cc43d431f84b6) (w 0x109608981628693 0x254a284c17310cd 0x21ea29ac8f5172a 0x14e644a8b8b1c66))) (q (q (w 0x6e163801b0589 0x21d22d7c61b0001 0x168c38945b382e6 0x235c09585a38c7a) (w 0x171c46b87128b8f 0xe441b488ce8b8f 0x123c11484d916c6 0x19e426d87f907be)) (q (w 0x17340928a328b9b 0x123c3fc852500ae 0xc5c32980a880af 0x8a446583430f32) (w 0x245c083812b11c2 0x151452087ff10ca 0x1eac36e852b091e 0x233c46b80570dce))))) (q (q (q (q (w 0x2b02054c22909b6 0x13f427d852b0452 0x268202bc0570152 0x19e42e380570c3e) (w 0x22c4114866080af 0x152461c88cb11c2 0xfba054c3f301d6 0x25cc0c785e50402)) (q (w 0x2884465861f11b2 0x142c075838f095a 0x235c30d88db0c02 0x1d9c26487c50a56) (w 0x105c29b8465149e 0x136c11485550882 0x49646688d5086a 0x25cc0c78c450bc9))) (q (q (w 0x1d9c30088db11b2 0x23541de861f149e 0x49446d88cf119a 0x155420b88cf0c36) (w 0x110429b84c90f8a 0x8a426d8bb711a6 0x136c114855508ba 0x8061148492824b)) (q (w 0x155422e861b119d 0x15ba1a1c22909b6 0x107a1f7c4750956 0xfbc2a0875b08f6) (w 0x2354232834312e6 0x105c0758133119a 0x136c11485550882 0x15433e82d10fca)))) (q (q (q (w 0x80409288d713be 0xd0e1e38396824b 0x11fc2e283410509 0x15bc32086870542) (w 0x1d6c61284850e46 0x25cc1f783430a82 0x233444188d511b2 0x110420b80eb0266)) (q (w 0x25f426d82290aaa 0x291c16887e516a6 0xa1646d88df0992 0xa8626d82290f65) (w 0x22e435d849f0b6d 0xd0629580eb117a 0x235417782eb00ed 0x14b42aa88cd1106))) (q (q (w 0x237c6a287450a5e 0x2edc47083411196 0x8a426d8441024a 0xf1c0ee407791a6) (w 0x235403b85dd0972 0x14bc2aa88cd1106 0x23841a088cb11be 0x136c2208125176e)) (q (w 0x150203bc8d30452 0x2a4c56385dd078e 0x4cc46688d502da 0x105c168897d01d6) (w 0x8a426d84410aaa 0x186c142416d91be 0x1dc28584350922 0x213c29241dd824a))))))) (q (q (q (q (q (q (w 0x774467820111b2 0x14ac46b898300aa 0x28b411484db0882 0x1dc075811705a2) (w 0x1dc285812502da 0x77c153834e80ef 0x27146918239045a 0x1eac3a7845d183a)) (q (w 0x49637387a5153a 0xe0c2838ad301d5 0x199a0b6c0770712 0x42c3218d91055a) (w 0x1fbc37880e50506 0x741df875b149e 0x9cc23d84030a5a 0x1f9451685550882))) (q (q (w 0xa84467401d85a2 0x232c00e88d30cde 0x141c33e80e902da 0x235426d8055073a) (w 0xe241c18229119a 0x7603b88e1081e 0xfe2072c20112e5 0x18fc2bc80e51a66)) (q (w 0x23542a084ab0942 0x153c2078133119a 0x2384285807701d6 0x1f9411484db0882) (w 0x136c2aa846505a2 0x60404e40e58452 0x1dc17480eb0a9e 0x2742348824813b)))) (q (q (q (w 0x8a426d809d8aaa 0x1f942868bbc81d3 0xb4425784670a5a 0x23544b985550882) (w 0x42e46d8229119a 0x1b401e8a7d0b01 0x42c30f88cf08be 0x42e458822919f2)) (q (w 0xdc43a689f70891 0x183c35e833104b6 0x103c085854f0452 0x42e33e88e11162) (w 0x33e41008973095d 0x1dc1ef83f511b6 0x33e40c7416d9162 0x23642ff860f11b6))) (q (q (w 0x233c0b6861f0866 0x2094032845308ba 0x234c07484db0216 0x2384075854f01ca) (w 0x136c2aa80771162 0x235409240e58452 0x3a618682291106 0x1f142b7850d0bc9)) (q (w 0x11cc46984410992 0x236c2ff86530452 0x3a4467861f12e6 0x136c09988b118ae) (w 0xd5c35e860f003a 0x2384075854f01ca 0x136c470809d00ee 0x2a41e6401d8452))))) (q (q (q (q (w 0x2edc46986a300ee 0x7626d8229003a 0x2aac0bd85a10551 0x5d4412409d85d2) (w 0x188c0b388cf02fa 0x13fc42384db0116 0x3ac03b801d013a 0x20940ba872c8153)) (q (w 0x13fc42384db02fa 0x3ac03b801d013a 0xcf44f981e2813b 0x7407580a9013a) (w 0x16844f880ec813b 0x141c0bd8555067a 0x3ac11484db013a 0x8f403b83890706))) (q (q (w 0x5e46ab401d803a 0x27611483cc80ef 0x42054c1270c99 0xcd46c3401182f2) (w 0x3a6036887e81cb 0x132a075c2e306dd 0x35e45a340ed944e 0x49629586be8217)) (q (w 0x1f0c3a282db1b11 0x187430c8d450bde 0x2502099c1a90346 0x2b4c439416d887e) (w 0xb6c1d9417590aa 0x23241238a948303 0x2aac42a41dd8352 0x806439810702ee)))) (q (q (q (w 0x17bc3778b490286 0x16bc0e889408473 0xcc41ae854b012a 0x6a42f786b714a2) (w 0xe340d3859b0b2a 0x232413a88ed0b32 0x152c5658094850b 0x188c35b8a5106ba)) (q (w 0x69c2cd85950352 0x2561428599071a 0xa1617184e30a1d 0x21cc68481171ad1) (w 0x68c0b5817302f2 0x14a150c1a70352 0x3422154c621027a 0x68c0bc84df075a))) (q (q (w 0x2bf2174c1a70352 0x2a646e343418a56 0x25c44a082db0266 0x68c2f7825d0472) (w 0x25447681a70352 0x225204aca510662 0x188c488845d05d2 0x256515852b012a)) (q (w 0x123409c820104e1 0x23fc44c858b0a62 0x23b404a88af0672 0x4ce0d481a3034e) (w 0x17bc16d87af0551 0x25445786611a16 0x69c4768d450e8a 0x3422100c1a90346)))))) (q (q (q (q (q (w 0x5ac0bc82a1084e 0x69c0d481a30402 0x902100c133125e 0xa840b085ef00d6) (w 0x3ac0c042a982d6 0x1c6c08382a91a16 0x4cc497820111ae 0x1d1404a88af0672)) (q (w 0x69c49e88ed1a8a 0x3572099c1a90346 0x162c30083d717be 0x60613388ff1132) (w 0x17bc0c0861d1281 0x23b413886611a26 0x69c0d18095115e 0x186409941818352))) (q (q (w 0x4ce31081328403 0x4cc2f7825d0471 0x22bc19c82011282 0x69c0d481a3012a) (w 0x39145f1413391da 0x188449e818102d6 0xb3c13a81d10bde 0x24bc43981dd1192)) (q (w 0x14c429f87450fa6 0xce42ca810b1a8a 0x6a40d18095115e 0x60609988ed034e) (w 0x18742f78c1b0cc1 0x232413a8d91020e 0xce409981811282 0x6a40d18095115e)))) (q (q (q (w 0x5d204ac8ed034e 0x4ce04a817702e6 0x5d629886011969 0x27a0c0c0330129) (w 0x187c4a48dc7108a 0x2bf426d89110d3a 0xb6c2cb859b0882 0x69c0d481a3146e)) (q (w 0x17bc6a2879f0266 0x11940a2409f8302 0x162c3548b590c62 0x1c6412e88ff1132) (w 0x35143e98133146e 0x51604f81810bde 0x14ac0a286bf1299 0x17bc38c8331013e))) (q (q (w 0x16642cd81330302 0x1e141808554813f 0x360c0a182ab060e 0x1b3447f88990b16) (w 0x22bc29d8537013e 0x28ac0d481a70346 0x25046bd82a10a56 0x22bc298892f0c3a)) (q (w 0x69c0d1852b1456 0x2a3438c41338352 0x14c449781330bde 0x28ac457853f10e6) (w 0x6a40d381a30a56 0x1a406a81588267 0x2bdc631817b00b2 0x6a446183fd06fa))))) (q (q (q (q (w 0x4841c6838b034e 0x24bc43981330662 0x28ac45785310a7e 0x6a40d380950a56) (w 0x34fc5c940698346 0x68c0d480d589b6 0x1a4220809f034e 0x5cc67b88728243)) (q (w 0x2c22090c12102d6 0x69c04f891101aa 0x27e03481a30352 0xd34085871902d9) (w 0x154c0b98a2b115e 0x68c1c6838b10e6 0x48403481a70352 0x5e4234889481ab))) (q (q (w 0x27c06a8be11066 0x1142034c09500d2 0x1e603480791372 0x46204ace2b12c1) (w 0x14cc09a409f9aae 0x35641288d310ca 0x2090c17b0679 0x195404a4133893a)) (q (w 0x31620a2c6890d1a 0x5b62ef8d810442 0x260a0c0c069071d 0x1a452041a380d2) (w 0x6a60348b9a834f 0x277a004c0690011 0x1a45c441dd80d2 0x36e03480da8403)))) (q (q (q (w 0x322a110c0691a09 0x1a4522423980d2 0xaa603487fe8543 0x3102167c0691825) (w 0x1a437b42e980d2 0xd0e0348712867b 0x31521aec0690efd 0x1a440a436f80d2)) (q (w 0xbfe03482fe86fb 0x4121c5c06910f1 0x1a40af410580d2 0x36603480d882bf) (w 0x321c6c0691371 0x1a40ab400d80d2 0xe3e034890482af 0x1f021cbc0691001))) (q (q (w 0x1a4007439d80d2 0xece03483ca801f 0x3562034c0690b45 0x42c6c181430956) (w 0x11c422d43bf9af6 0x12d43c5827502e2 0xada1e3c0df0996 0xb5a1e5c4db0a56)) (q (w 0x6960d282f705d2 0xa8620083f70541 0x17ba174c4d10775 0x238c1bd83770ada) (w 0x342c0ed8d128777 0x288c01d41db8672 0xddc6ba81be8077 0x28542d543cd86f2)))))))) (q (q (q (q (q (q (q (w 0xdec1ba81b707e7 0xfde111870a87eb 0x23e41fcc9810999 0xdd41fa89010c3e) (w 0xfe21fac8b506ee 0x23e21fcc37706ea 0x186c48144038c36 0x188c1fa440f8776)) (q (w 0x132c3cb83cc882f 0x189c30e86d6879b 0x27f458f85a512d2 0xdd416884cd16a6) (w 0x24041fa837b06ee 0x1fca20bc41711f2 0x21a44b5845d02e6 0xddc1ba852b0a96))) (q (q (w 0x105c31083f4883f 0x105e13a89dc87eb 0xee1bc83750075 0x138c4258a49120d) (w 0xdd422e843d09ca 0xfd4466837906ee 0x233414a835311f6 0x188c1dd442787ea)) (q (w 0xfe447c861b1206 0x150c10043bb884e 0x212c0bb8368884f 0xdd433c88c509b6) (w 0x14921b4c3bb06ee 0x2eec484841f023e 0x31243b887c51206 0xda448389b51202)))) (q (q (q (w 0xddc4b5877316a6 0xfd4466837b06ea 0x240430c83bb091e 0x2d4c1b48907136a) (w 0xddc1ba896b0ee6 0x100e201836986f6 0x1d0c200811f0ae9 0x23e420183b116c6)) (q (w 0x23341dd848f06d2 0xcfc118436987ea 0xde41bb84c90f26 0xda447e83f5119a) (w 0xcfc1e6840e867f 0xfe447c836911fa 0x2640778372867f 0x1de4376874f04d2))) (q (q (w 0x2ec41bb837504de 0x5ac0be882908be 0x2aac0b1806b1096 0x2661bb837502d2) (w 0x2d54015846d09ad 0x44c08886470e86 0x233419f8117022a 0x26604c802b87ea)) (q (w 0x23c45a825b06bd 0x5a4035809911f2 0x58c0be882902d6 0xae1fa88cd0056) (w 0xee015803b11f5 0x241c42584171491 0xdec01d84e309ca 0x23ec1fa88cd06f2))))) (q (q (q (q (w 0x2772015c33f0056 0x9d419f837906f6 0xdec1ba83f28077 0x28fc51b88b4811f) (w 0xb6c0d6808f1202 0x5cc01d82d305b2 0xfd4466802b10d2 0x6944d3836e8057)) (q (w 0x23e0be81668077 0x2204cca3b0c15 0x1ec0b440ef934e 0x1c321afc12b067f) (w 0x2a04357436982fa 0x270c4e443758ba6 0xdde088800b000e 0x11042aa85330ab5))) (q (q (w 0xdee6e28a3686f3 0x237c46c845d0f69 0x129411243bb84ba 0xb7c576845d15fa) (w 0x28dc15383bb0e0a 0x1c6426589f7099a 0x1bc361422586f6 0xdfa1ddc02b00e2)) (q (w 0x18742c2437f82fa 0x3be0d280ee879b 0x22720d2c65309e1 0xfce0c3818d1b82) (w 0xf21facdfd1245 0x2e2c48c43f989c6 0xf6272803c8803 0xb3e00482cf12fd)))) (q (q (q (w 0x2aa201c225087d 0xec2207c45304aa 0x5ac4f943b18c36 0x19a4355830a882f) (w 0x7de01581f6883f 0x1b3a001c02b0005 0xac36844338056 0xe9e01583a6887b)) (q (w 0xe02233c02b0a81 0xac3ad43818056 0x11d60158a4e88e7 0x1b0a23fc02b0eb9) (w 0xac36344858056 0x124601584ce891b 0x1462249c02b16ad 0xac57d449f8056))) (q (q (w 0x12b601586c48943 0x341a267c02b1a8d 0xac6ae44d18056 0x14360158b748a0f) (w 0x43228cc02b0c19 0xac38e410d8056 0x4e601581388a77 0x102a2a0c02b1155)) (q (w 0xac180440b8056 0xc1e01583068603 0xbd21e1c02b0785 0xac59942f58056) (w 0xae015844e8a87 0x1c9a227c0330bdd 0xcc3c441338266 0xa0e141897a8067)))))) (q (q (q (q (q (w 0x232c4708b851049 0x4d4412454591b6 0x23c457c89588a93 0x14922adc95b11b6) (w 0xebc5074525891e 0xebe06980c30302 0x96e12d806d0485 0x37c4958df915b9)) (q (w 0xc7a2b6c92b10be 0x1ac0b3431f80da 0x117c52d841b0b03 0x108c49c458b9256) (w 0x165622f817b10fa 0x10bc50784d300b5 0x4ac631872b11a2 0x3724180442f96c2))) (q (q (w 0x360c2aa826104ca 0x252c4ad857307c6 0x98647b845f115a 0x137424f84131129) (w 0xe6c4b4894b09c2 0x9842ed85551256 0x1654285842f150a 0x21f41cd896907be)) (q (w 0x162c18f85ef02f6 0x296c495845f0ada 0x9840358aea84c3 0x2e32130c92b08be) (w 0x5a417e8b610252 0x2e2c2aa89611bf2 0x1ac30e892b1506 0x157420d89690bde)))) (q (q (q (w 0x24ac1cd845f14b6 0xc02130c26111c2 0x38426284910a2a 0x77c19987bc84cb) (w 0x27fc6b281430fa6 0x18ec163431f9a8a 0x20f2163c2e30d16 0xec42434135826a)) (q (w 0x104e1f58be88763 0x106e18a8049062d 0x27dc0b88c5f0099 0x1363a2874d145e) (w 0x10be452891f0fb5 0xc5224fc4850d95 0x280436e8c6706ce 0x131613f82d11b02))) (q (q (w 0x3592151c2a3031d 0xf24404455d85b6 0xdcc37382a70adb 0x162e3a2879f06e2) (w 0xba2cac59f0c81 0x8b42c5402f8a56 0x9122cbc6350c66 0xabc27b4599835a)) (q (w 0x7ec28642af8576 0x1b7418b86eb03ea 0x15a425c43179b02 0x133e267819689ef) (w 0x65409f84710889 0x166e0bc883c8ad3 0x11c45378077027d 0x5ac0b1810718ee))))) (q (q (q (q (w 0x1de03d8db905ce 0x5e454886190ff9 0x31dc23881bf07ce 0x1e5c537806b048a) (w 0x285c6c08a390996 0x8ba0dfc5ef04ba 0x2429384890266 0x31dc42d8cb701ea)) (q (w 0x6fc16b8c1105b2 0x36e41738ad300ee 0x9c03d85a1000e 0x5ac0b18107011a) (w 0x56c21886be804f 0xd6411c80fb150e 0x36e403b80d1043a 0x68415c84fd0346))) (q (q (w 0x8403d816b004e 0x135c23684d88043 0x1de0bc8834804f 0x860b5802102cd) (w 0x843fb807b0cf5 0x58403a873e8043 0x29dc0108a8d1b72 0x5ac53b870902d6)) (q (w 0x6d44eb40d18042 0x357c2ce80b30866 0x13fc1a48d9b169a 0x35143fa802109b6) (w 0xb443f28d810e5e 0x6240fa81fb0bde 0x41c358827f083a 0x34409880c7015a)))) (q (q (q (w 0x103c12240ad8bde 0x36043bb8a3904be 0xe4400680670996 0x13640d681c901f2) (w 0xa343708b69143e 0x14240b580ad0452 0x375c03583ad0bde 0x31c04184d50346)) (q (w 0x8146dc80d10262 0x9bc1f38648801b 0x13641c884cb0eee 0x375c00684870b06) (w 0x31c6dc806b0106 0x360688ad90262 0x59a033ca850e35 0x5ac0b1816b001a))) (q (q (w 0x3403a8166801b 0x249a006c16b1b72 0x1eb41ed85ef083a 0x41c50881771c8a) (w 0x5ac0b1816713e6 0x341b482290042 0x16f43e983d88107 0xc142ff86971a8a)) (q (w 0x6540c8819d0bfa 0x135401c848b0962 0x34c07e80ff0bde 0x840b583ad09f2) (w 0x137c1c4840906d2 0x35cc00680d10106 0x20e0b58691001a 0x15a2056c11102a5))))))) (q (q (q (q (q (q (w 0x2ce3d48dc709ee 0xc6430c81fd0f59 0x283c1dc85310672 0x2cc27f866909ae) (w 0xeb42f78021032a 0x225c1c18369034a 0x66c0c9819d032a 0x5ac03280ad0332)) (q (w 0x1eb2059c0211ae6 0x2cc044841d0c32 0x22241b4822901a2 0x35cc0b58065015a) (w 0xeb42f789eb0042 0x1eb2059c16b102e 0x17f413f833903a2 0x6540c88889141e))) (q (q (w 0x42a7842d13e6 0xeb42f780b30842 0x8a4010816b09be 0x3444f58d7306d2) (w 0x2b472440b3801a 0x60207ac16b1112 0x34424e80f996ba 0x3f619c8d8881f7)) (q (w 0x35143a28397075e 0x40c44882db060a 0x6740cc81a307a2 0x3ec0d480f90302) (w 0x65426f83ad0bde 0xda4010816b082e 0x26c1d940ff9ae6 0x222472480f506fe)))) (q (q (q (w 0x35cc010816b01fe 0x26e059800d0106 0x3ec088800f0765 0x26c000855109be) (w 0x3440b589eb0166 0x42007c083001a 0x5ac2128021082e 0x2582006c00d001e)) (q (w 0x31c24e400f8236 0x26e27f82b68107 0x79c1c680d30209 0xe405180a1080e) (w 0x5ac35281628073 0x1daa006c00d0042 0x864f985810482 0x1ecc18f83c104bd))) (q (q (w 0x1ddc382825d08ba 0x1674047806b0996 0x28cc00685ef0042 0x1a4444781851112) (w 0x5f463089f31ae6 0x20140be8d5106d2 0x136c3d9884c8043 0xb6c006869f13ce)) (q (w 0x28630785d4811f 0x58c08981110f59 0xb0c18a40a38e2e 0xeec365816f03ea) (w 0xb7c16e83670a82 0x21da059ca3906d6 0x2ac454881730146 0xa9425a40a382d6))))) (q (q (q (q (w 0x34623987ef0cca 0x5e00b80190abd 0x126024804b095d 0xfd2025c2090bdd) (w 0x173c0d340d38736 0x115a07dc2b7114a 0x6dc50e82cb04ea 0x234c19d88d881ff)) (q (w 0xbc2204103919e 0x41619a87e0805f 0x5c2088c33506e1 0x25f45008a2d058e) (w 0x4c619c87d68237 0x37c51682730edd 0x37aa081c10305a2 0x4bc0c541338cea))) (q (q (w 0x244a0a9c7a9041e 0xf9c3db415b8f66 0x138c0e2891912b2 0x5f6232855482e3) (w 0x282c6a2874503b5 0x62e33081858992 0x3b20d1ca430139 0x14ec46f41a58ea6)) (q (w 0xefa0d4c8d911aa 0x11741a241bf8672 0x246449b895312b2 0x2c141cd811c838b) (w 0x246449b895308ba 0x76e17e8cda823b 0x12bc6b28ad511b5 0x219428b88da83f7)))) (q (q (q (w 0x2462104c8cf1196 0xcf2107cafd0daa 0x87628182210c1e 0x1ec200dc7070035) (w 0x251a117c57f087a 0x10e402842419b36 0x11a40f44051912a 0x139c28741e984d2)) (q (w 0x162c31a426f91ea 0x31ec2b2427388ba 0x163c2c88630851b 0xb1e21987108573) (w 0x9ca16cc3f111e9 0x99c00d43058fa6 0xc1218cc3350666 0x2792088c7450222))) (q (q (w 0x16445fa431f820e 0xc64075433d8b1e 0xc660c38d4081d7 0x3a1acc6611235) (w 0x13bc1d3437f85c6 0xe9a1d7c7d309d6 0x1ecc57e8bfb09d6 0x3aa1d3c33d08ba)) (q (w 0x9fc1f882e30e0a 0x1d1449d889d11b2 0x3ae1688a011a8a 0x179a1d9c2611079) (w 0x2520fcc1f90c0e 0xb204ac4db09ae 0x246c42f807f0062 0x25434687b305e2)))))) (q (q (q (q (q (w 0xb65b28961149a 0x191428787370289 0xb4470827f05c6 0x26d441e81ad0722) (w 0x15ec5b281e904ae 0x1fd44aa896112b6 0xb443f28b531a8a 0x18d41168226805b)) (q (w 0xbac17783651396 0xf0423f40318b7e 0x1c640188a3680ff 0x1e5c2998050812b) (w 0x1fc455c40518996 0xfec0c941458da6 0x136c33c4227888a 0x1ab2178c6e705d7))) (q (q (w 0x22521e0c5930b22 0xebe6a287b3075e 0xf464a989bd126d 0x23921b9c26706e5) (w 0x404d43e788ba 0xdce16f83728137 0x35ec68585bd07c9 0xada1f2c3390aae)) (q (w 0xe5a1fdc0a103ba 0x36c07d44079702 0xe1427d837c8813 0xf34325437d8706) (w 0xbae17587b28707 0x36e24780db09a9 0xb6c198835d1669 0x256a1e6ca370e32)))) (q (q (q (w 0x25520c2c93f030a 0x165c0a1440f8566 0x317220bcd450fa6 0xc4626a831108e2) (w 0x169c17085bd011d 0x61c0c6889d0eaa 0x10961688b531402 0x11c46358d350d6d)) (q (w 0x10ce32086450ca6 0x63445085b51159 0x156444044398312 0x11164e780a2887b) (w 0x16ea22bc65308d5 0x16d4470446d8722 0x121e4b988db19f2 0x8ba244c4630925))) (q (q (w 0x13bc0be422f831a 0xa8c1d081f682fb 0x93c2e1828104f2 0x23ac0db82cd0596) (w 0x280447888cb11de 0x1b9213cc2d116a6 0x54151c073091a 0x1ff44d589548917)) (q (w 0x26ac47b448d836e 0xc6a24ec8e9104e 0x1b7413d82530a22 0x43414142539b02) (w 0xfb41298197095a 0x25cc0c785eb0c0a 0x13243e2888311aa 0x63e46c81b90362))))) (q (q (q (q (w 0x74e56081d31129 0x2bf41cd833d1651 0x94e27084dd08ba 0x2c09484050081) (w 0x15dc27187b28083 0x7a094c20f1476 0x16fc297852d02fa 0x243c48689190af6)) (q (w 0x7e1688b531226 0x11c42de85571019 0xa0e33e84d50d2e 0x194c2b7828d0f35) (w 0xe043bd87ed0506 0x31fc18883bd08ea 0xf9c57e84db094a 0x1ddc4758b83070e))) (q (q (w 0xb443f284cb13ee 0xa0e25f84c90f8a 0x14541f580170349 0x38e457e84e104ca) (w 0xe1c1f3839b0f6e 0x27dc3bb88eb11de 0xb445a983f30996 0x38c07f80ec834b)) (q (w 0x287428d8b73045e 0x1cbc2ed81b70736 0xa361688b531b02 0x132c4fb873915f9) (w 0x1ecc1e588948637 0x19a4123864a870f 0x239422f846e848f 0xf2e47b882710ce)))) (q (q (q (w 0x19543aa85950d11 0x11644c943eb84fe 0x11662ff8a0887db 0x17ba0e5c1cb0bdd) (w 0x8f4048408b8116 0x85e11e82168123 0x17ba042c0850bdd 0x9442f740818102)) (q (w 0x93612685ee84a3 0x1892124c2490bdd 0x16242f744ad847a 0x13be11e8cde89bb) (w 0x17ba27bc23d1461 0x8f432d44f98c9a 0xb9611e82e489f7 0x17ba27ec5a10bdd))) (q (q (w 0x1cd42f740338066 0x144635985ee8a1f 0x17ba28bc8230bdd 0x7342f7451b971a) (w 0x149e11e871e839b 0x17ba297c23d0f85 0x8f40e1454197d6 0xb5611e82d48387)) (q (w 0xffa1d1c3a30bdd 0x29b42f743ff847a 0x5360a685ee8aa3 0x20e22afc23d113d) (w 0x8f47054565847a 0x15de11e87fa8ad3 0xa4a2bfc23d136d 0x27b42f74293847a))))))))) (q (q (q (q (q (q (q (q (w 0x162611e8a588b07 0x17ba096c23d0259 0x21842f743ad875a 0x165639585ee8b17) (w 0xc222cbc23d0e75 0x8f410c4309847a 0x120e24185ee8433 0x17ba269c4d30bdd)) (q (w 0x3cc2f741218242 0x1f603e85ee81e7 0x17ba054c0a90bdd 0x8f41bb459f9c8a) (w 0x7560ea85ee847b 0x17ba0edc1db0bdd 0x74c2f7415382a6 0xdde5c085ee83a7))) (q (q (w 0x17ba203c4070bdd 0x4f42f743838706 0x16860068d0e827b 0x386c53b87170ed5) (w 0x23942c08e388b47 0x13f467e458191de 0x11c24545a582d6 0x16be070849e8b4f)) (q (w 0xebe15a85a1075d 0x23922dac2b511dd 0x23ac47783e7075e 0xb0420143af85c6) (w 0xeb453b80108807 0x16ca2dbc16b09fa 0x1042db81b7151a 0x100c00685a10976)))) (q (q (q (w 0x1cbc4eb82e3096a 0xfb2020c27f1b02 0x10fc60d8ab5020e 0x275c02084030b42) (w 0x9fc6c084c90e5e 0x1a8c2ed82c1075e 0x38424840418c36 0x4741e883e10602)) (q (w 0xe6c1ef8447126e 0x100c2d083490f6e 0x132c3cf87770f16 0x24644a98d4508ba) (w 0x186c02088a9128e 0x4761d688268083 0x16840f48def0e0a 0x23bc2da8d45086e))) (q (q (w 0xebe16084e711ea 0x99c13183330289 0x35141f88d830fea 0x128c1d2414585c6) (w 0x1bec3f687610cca 0xcd419983a58dfe 0x17242e58d89113a 0xf462c784e3056a)) (q (w 0xbc6178825300a9 0x186c1f0c2c10449 0x12ac28c43ed887e 0xf4419a8c1d1612) (w 0x1f4c27185c91b12 0x177425c878b0e8a 0xb8c1d784cb1a8a 0x1684351840389c6))))) (q (q (q (q (w 0x176c020843f07da 0x2dcc1178a1c87db 0x3604168872f16a6 0x168434a807100de) (w 0x344422e825d07c2 0xfb447a891912a6 0x176c160861b087e 0xe9c4aa40418082)) (q (w 0xce43cf87d31236 0xb8c1d78d831a8a 0x1c602085db0c36 0x1c8421f80fd0805) (w 0xb8c2d085db09c6 0x1d141d7804100e2 0x198421f40719a8a 0x2dcc05940fd92c2))) (q (q (w 0x246421f81b71b12 0x1b7407e85a10c36 0x360419c87450e5e 0x251c4b089531a8a) (w 0x10403888f51152 0xc4c58b81608083 0x36e2038c317020e 0x96403840fd93e6)) (q (w 0xb244b882c501c6 0x1352038cd810e5e 0xe3a0b0c69b19ce 0x2117c80b0cda) (w 0x28212cc3fb01b6 0xc4e11782210a9e 0x2dcc0c480e309a1 0xc5e0db89bf0596)))) (q (q (q (w 0x1b644df804507ed 0x361a1f0c88711de 0x9fc19a8317113a 0xdcc51b82a707c2) (w 0x35143a2825d0e32 0x1f946c0872f1472 0xd74512431785a2 0x1c6451b833105b6)) (q (w 0xe743b643ed8a3e 0x1c6451b833105b6 0x164c2c68640873b 0x1f3421286fc87ef) (w 0x8b420c896507c2 0x16f44ff86310b22 0x35143e986a3011e 0xa9c12e8d811472))) (q (q (w 0x24ec59c890e811f 0x23c02a83170b1e 0x1fa438c8373146e 0x1d14351867d0582) (w 0x23e1688b531a8a 0x1a82116c0e30909 0x1c641ce83310c1e 0x176c30d808f04b2)) (q (w 0xb1a047c041087e 0x6241118207016a 0xb141648045002a 0x6dc36c89bf0eaa) (w 0xccc0d78d86840f 0x227413f83350eaa 0x9746c4820711de 0xc540fa8d86858f)))))) (q (q (q (q (q (w 0xb6c1e383da873b 0x229435784db0442 0x81c6c443c78b42 0x11643db420784ba) (w 0x1b2a1fdc8e5183a 0x7d41fb82cb045a 0xb741fd827f16e6 0x6240f9820705be)) (q (w 0x6dc36c89bf008a 0x8b612e85870bb6 0xd9c16f82dd0739 0x227449d827f058e) (w 0x19f42ed822d11de 0x1d142d086a30082 0x1cbc51c8d450fa6 0x132c3bb8d810dba))) (q (q (w 0x23c21f82d10fca 0x5e4151422d8c36 0x22341d0804516e6 0x2b3436c89bf11ca) (w 0x1cbc51c81b7143a 0x16841688b531b02 0x17542818238808b 0x30741ed85ff045e)) (q (w 0x1142d9891302ee 0x15e46a287d304ba 0x8b402082c1063a 0x23e21f808f0c36) (w 0x1c641b982dd07c1 0x1d144758a3704ba 0x8b66c08a391a8a 0x2dcc16580150909)))) (q (q (q (w 0x361c36581b70db2 0x106c18a818903ea 0xb1c1b382df05ba 0x9fc1fb85a104ba) (w 0x11ac2de8b6c802b 0x13541c884710b52 0x13fc1688b5309ae 0x217c0db81f580aa)) (q (w 0x1fa416d8955062e 0x19f41608a370cc2 0x1f941fb8d450e8a 0x8b4117c27f05a2) (w 0x23c02085db087e 0xe762388522862b 0x13f44138a1103a9 0xe860b5850902f2))) (q (q (w 0x307457985c10941 0x186c47283e71672 0x23dc10382df05ba 0x23c2ed888711de) (w 0x1e7c3a283150b42 0x1cbc51c8d450fa6 0x10fc1688b531b02 0x35143a2801487c3)) (q (w 0x360436e872f1472 0x1c6a1fdc2d10fca 0xf841fd833917aa 0x19f42ed8315087e) (w 0x106c24243158082 0x5bc1658b7301c6 0x246c17887b287c3 0x1f4c3cf85db12aa))))) (q (q (q (q (w 0x142c26587771a8a 0xb04047861b0cc2 0x176c21f822d062a 0x1540108d5685e3) (w 0xa3457e887d00da 0x246c49c81390db2 0x22b44a5895504ba 0x19846a2879f0582)) (q (w 0x10fc11682f10c36 0x8b618a808f0bb6 0x132c3bb816b0b01 0xbc611685a10c36) (w 0xfee4aa828d1235 0xdac0b786770089 0x6dc1468071111a 0x360451c816b0bb6))) (q (q (w 0xbc41fd83390782 0x8b42d0843f0c36 0x3514401808f062a 0x3841e48146808b) (w 0xb7405984a10726 0x2bcc31a860905be 0x97422e8c1d1b12 0xf04022889d1226)) (q (w 0x186c17883fb0672 0x168418a808f0cfa 0x1f4c3cf8745045a 0x360436e8d451006) (w 0x10fc02084cb0f16 0xb9c1d683ca8083 0xcd40d986d2808b 0xb846c28bed0eaa)))) (q (q (q (w 0x1cbc6a287450786 0xb443f283f71b02 0x27cc3b5407184fe 0x217a047c17b09fa) (w 0x1bd2059c54d0ae2 0x384071810f0006 0x1b7425a8d910836 0x186402040039b02)) (q (w 0x75c0c3801a8083 0x35943aa83350666 0xfdc6c0872f1b06 0x6e13f82d10fca) (w 0x48427e89f3141d 0x8fc4ec410f82f6 0xce43a7872f0dba 0x38c0da82ca828f))) (q (q (w 0x6ce1ad88e482df 0x105a0ebc2211979 0x221c47283e704ba 0xdcc16e80e4845b) (w 0x11b2072ca370e32 0xe14213423f835a 0xb2e5ef84ce851b 0x23940d2828300a9)) (q (w 0x24b402088f10582 0xe9c4a741a5875e 0x1f4c3cf8959122a 0x9fc21942839a8a) (w 0x254a178c2d10fca 0x14ac0e9431581d6 0xa0c18a857b05e2 0x69449686a30582))))))) (q (q (q (q (q (q (w 0x340443b43858082 0xb6c6b288191662 0x136c129805502c2 0x1d1448a894f0dce) (w 0x1ddc6a287d30f3e 0x142c16887e50996 0x130c1558c6682c3 0x13543f780551ade)) (q (w 0x10441e284db08e6 0x128c29588950882 0x191432082f108e2 0x1f146c0872f0582) (w 0x1f9413f83f70992 0xaae33e86a305a2 0x215c41a817f0b45 0x244c08882e104d2))) (q (q (w 0xaac0c6857b0036 0xe140b0867d1a8a 0x24b4020827f0582 0xccc24f4161834a) (w 0x61c0dd80b704c6 0x1d546338d651b06 0x9fc1fb8d810e5e 0x1d141b982d10fca)) (q (w 0xe5408440b79a8a 0x1a0c17089370816 0x1b9c22e8413016e 0xfdc6a2879f003e) (w 0x1f9432086450946 0x1f1463f827f05a2 0xb0418a857b0992 0x7c14281c4803f)))) (q (q (q (w 0x1eb200fc28303a6 0x4840bd84fd13e6 0x1c409c885910ee 0x228448a894f1266) (w 0xb443f2827f07ee 0x1554010844a830f 0x135409c84db10d6 0xfdc459888d121a)) (q (w 0x1fba0c6c2d10fca 0x1546b784e108e6 0x31fc05b84d505ba 0x1b9c57e841309b6) (w 0x190423884a3031a 0x1e7c160857b0c8a 0xfdc26487c51a8a 0x19f416887e504fe))) (q (q (w 0x424296807e816f 0x117457e878508aa 0x244c088893105ba 0x2dc44e801b02b6) (w 0x9fc1fb8d450f3e 0x61c33e82d10fca 0x1a8c4968161003e 0x19a00fc1a50082)) (q (w 0x3a033c107022e 0xdfc016831507d6 0x1cbc6a287f50582 0x10416887e51b02) (w 0x1e7c5918afc805b 0x15ec32284711a8a 0x1fe13f82d10fca 0x1804138865d0595))))) (q (q (q (q (w 0x190403f891b03f2 0x13243e287d30af6 0xb443f2827f07ee 0x1fe6a2874506e6) (w 0xb743b282630ad9 0x56c48989550222 0x1f4c21c807f0036 0xb433e81851a8a)) (q (w 0x10400f8067125a 0x43c42f401b834a 0x246c49c831b00e2 0x41c0ea402d92aa) (w 0x9c46ab871b0e72 0x10e401680a70672 0x24b40c28d450fa6 0x694020801f0036))) (q (q (w 0x29dc2cf81668037 0x112c2b0401f82d6 0x1fdc0358081005b 0x1f9426587771166) (w 0x7c13f800d05a2 0x10400d83a1125a 0x1bfc14083228037 0x3504111801703ee)) (q (w 0x170c69182dd1b32 0x23c451b81b70b7e 0x23ac4778b83059a 0x35143a282c1110e) (w 0x1f945a98d811472 0x5e00d804105a2 0xc5c0db82db03e9 0xb044a782c710b2)))) (q (q (q (w 0xfdc3978d450e8a 0x6c00b87e504fe 0x1046c08a3905a2 0x1c143f489590cfa) (w 0x10400d8d450e8a 0x2e541b28754803f 0x19e13f81d1036e 0x17fc0868dd31569)) (q (w 0x35041358197036a 0x2a2412e8a3706e6 0xccc19a806701d6 0x10740e883190662) (w 0x9fc1fb801f03fa 0x1f4c3a282c1002e 0x36043978a391a8a 0x1a8c00d82d10fca))) (q (q (w 0x1914152856e802f 0x3846a084c703ee 0x6dc56685c301c6 0x2e0c16688f104f2) (w 0x28e416088eb11de 0xb443f28b531b02 0x81a00fc01b0082 0x1d144a7801505c6)) (q (w 0x1b743978a391a8a 0x10416887e51b02 0x168400f86a30036 0x2f5420e4015802e) (w 0x5c2d0801f002a 0x114447240158036 0xf7c21d845300d6 0x2eec4f08d990722)))))) (q (q (q (q (q (w 0x23c447b81b7159a 0x35143e988ef1706 0xb445a98d811472 0x6c02084c90f8a) (w 0x8bc2ad4017802a 0x1046a287450582 0x7e00b80150036 0x9fc0fe8067081d)) (q (w 0x6dc1f085a080cf 0x253c00f81470672 0xfdc03388a112b6 0x6c00a801704fe) (w 0x28e439786dd0fca 0x560208d8105a2 0x3f42cf40178f92 0x1fdc00dc08102d6))) (q (q (w 0x19e0c48318803f 0x1c62ce861f0459 0x1fe300834b04d5 0x5c00a870500e1) (w 0x2de12e8abe80e3 0x2e414d806b1955 0x1d1412e89c5139e 0xcdc6c08a391a8a)) (q (w 0x107408382c10e32 0x35143a282c1016e 0x35143a280e48173 0xb443f2827f07ee) (w 0x3966c08a3900ce 0x121405d84570d71 0x9ac0da80430bfe 0x27146a089cf0d96)))) (q (q (q (w 0x1f4c3a2825d06e6 0xb443f283f71a8a 0x7f46c08a3900ce 0xcd41998331083a) (w 0x19f4072827f03a2 0x54351859d0172 0x2ee0388041002e 0x9fc1fb818b12b5)) (q (w 0x246a072c2d10fca 0x2e433e82730c3e 0x35143e980150b3a 0x97403381d1066a) (w 0x39413f81fd0566 0x360451c80710176 0x126a038c0170082 0x2c40aa84b3019e))) (q (q (w 0x30742d340b98a96 0x7dc30282430bd2 0x196407180e1069e 0x3624345811b0b96) (w 0x23d42738e311b7e 0x1f4c3a282d10582 0x360451c8d450fea 0x23c447584c90f8a)) (q (w 0xe205dc25d0082 0x126c03a805b0162 0x2b407a844d042e 0x153c0328dab00c6) (w 0x3314284800d0712 0x239201cc16b1c92 0x14ac23d8b0d0c3e 0x113405c806311d2))))) (q (q (q (q (w 0x75c1108c4b1b9a 0x209c05d8ac90072 0x3924284817302f2 0x1a8c2d0800d02d6) (w 0x1c400a804111e2 0x5c6c08a3900ce 0x3840d7849e8073 0x13146a08333066a)) (q (w 0x7f420e81d10086 0xfdc51c80a3088a 0x9fc0b782d10fca 0x16840208d810e5e) (w 0x19c01c805b84ba 0x1c400b8d811472 0x18e30f84ec8073 0x5c01c825d002a))) (q (q (w 0x16c03840158082 0x5c6c08a3900ce 0x4746f74015802a 0x351447a826f03d2) (w 0x91c1588288802f 0x10416080398cd2 0x19626e805b802a 0x198a038c2c1002e)) (q (w 0x2b63a48441094e 0x11942aa83c90aad 0x30643f880ad0a86 0x5c33e83bf068e) (w 0x1d141b988eb110e 0x23dc00a82c11a8a 0x5e02088f100e2 0x1c600b825d05b1)))) (q (q (q (w 0x1db421e85471449 0xcc4424835d01b2 0x28dc38c857105b6 0x1752056c51f04ba) (w 0x1d342ff89f70682 0x32d2058cd230f8e 0x1db4350852b0bfe 0x1c2058c0b10662)) (q (w 0x1c600b8015015a 0x200c2a184930881 0x3514232846305be 0x9742f98a370e32) (w 0x23dc056c6010e0a 0x23ac443801500e2 0x5e00b804111e2 0x2d424540718742))) (q (q (w 0x42c1b382c9058a 0x7fc4f089210ad6 0x1b642ef805b1c0a 0x161447781b7075e) (w 0x5e4038825d110e 0x36043978d450fa6 0x2d600b804111e2 0x1a8c1a7821f0e51)) (q (w 0x118c17a40b98662 0x2e447b86010be6 0x12e42e58653055a 0x139c7188dbf12e2) (w 0x23ac44382c111ea 0x5cc038825d001a 0x1044788d450fea 0xf1a05cc0170b42)))))))) (q (q (q (q (q (q (w 0x1db411c854f0b9e 0x18c28f8dcb1b9a 0x392428480b50172 0x97400b8041002a) (w 0x1784105401780e2 0x96c5a5806d08c2 0x1c623b882680c7 0x256205ac5bf0289)) (q (w 0x24fc4508b91028a 0x20c440f80b48173 0x2d61f88269106a 0x21d43c888710a75) (w 0x206405a83ad0042 0x2d66a2874505c6 0x20ec20582690ae1 0x21ec0848021072a))) (q (q (w 0x4e422e84550a5a 0x2bb449b891903a6 0x2d44a389531152 0x1e7c02a8069125a) (w 0xb042c280b91a8a 0x10400a80170d46 0xf7c1ce80ec816b 0xe6c3db852b04ca)) (q (w 0x24640b881d308ba 0x251c4a988a915da 0x1ddc05a892d050a 0x14d205ac0410996) (w 0x5438280b904ba 0x360451c86a3002e 0x7c05ac0b50082 0x2c242ff81248173)))) (q (q (q (w 0x194c1e88331183a 0x138c17184b91b12 0x5412e85351b7e 0x1fd43e987450d46) (w 0x1e2c6c08a391a8a 0x5c05c85a10996 0x2d602080b50146 0x43420a40b98f92)) (q (w 0x6ac4bd81fb0092 0x65c3d881b50586 0x1b4c0888d4104d6 0x251c6f182dd066a) (w 0x28dc38c80b706e6 0x28e4033825d0e0a 0x35146c087450fa6 0x5402082c10172))) (q (q (w 0x12605a859d002e 0x6f42f483e308cd 0x3841dd40b783fa 0x18a40688475139e) (w 0x172425580b70c06 0x360451c85dd0972 0xe9205bc4c90f8a 0x36fc12084b90b92)) (q (w 0x1e2c6a287f509c6 0x35040d782e30996 0xccc6c08a3903fa 0x1d141718d89066a) (w 0x2dc58440bb9a8a 0x35143e984e3067a 0x362419b80b78176 0x1674351806705c6))))) (q (q (q (q (w 0x28e46a287450b42 0x24da05dc0a31b02 0x11c2238073175e 0x1b8c0d585eb07be) (w 0xcd436986cb0f62 0x33e45489470666 0x33c6c482c309e9 0x5e44e781af036a)) (q (w 0x2ec1a4825d1a82 0x1b743e280b903fa 0x360426487451472 0x2d42ce80171a8a) (w 0x10402480a3002a 0x2042032c0650093 0x17402d40b589fe 0xf3202ec0410092))) (q (q (w 0x5c02e80b98162 0x1760328049002a 0x9741b682c30bbd 0x17fc350833109ea) (w 0x1d1436e87c50bb2 0x7f46a28d810992 0x15e4032805d0146 0x54020804900b6)) (q (w 0x2d940a24049802e 0xdfc0078d0b1296 0x35143a28439002a 0x1f2402480170082) (w 0x16c1bf8a3680b7 0x7c02dc0410092 0x9745bd895480bb 0x5c020800f056a)))) (q (q (q (w 0x28c2d0804106fe 0x104024805d00b6 0x9745bd80b680cb 0x19c1bf85a1001e) (w 0x16740b98d811472 0x104051805d00ca 0x16c00a80170092 0x6ec1cc85a8801f)) (q (w 0xac2748629129e 0xf540df85370e1e 0x1b7421c827104c6 0x15341688b531b02) (w 0xb7440183390782 0x35143a28d0b05be 0x20f4134837080b7 0x1760bd817f150a))) (q (q (w 0x43c01083ab0165 0x5416080690636 0x246c0208585002e 0x89a032c049125a) (w 0x2a0c38b847114ee 0x99441e805d01da 0x9846fc8b410f6e 0x2bf4295806500aa)) (q (w 0x24b448d87b308ba 0xb044aa88ad1296 0x1e7c3a28585002a 0x12426587771a8a) (w 0xb0c6a7405d8082 0x106c31487b1129e 0x16c1ea8785037e 0x2d4c6c086dd0872)))))) (q (w 0xce41e0854d05a2 0x1d1468582dd1006 0x5c00a805d1a8a 0x3c33e80410092) (w 0x2e544aa405b8f92 0x28e412e866112b6 0x16c02480171b02 0x5d8082)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(1,1825632284031550256575039469273116),(4,98967590600839),(6,1761313),(7,16644522039),(8,657604719695413281),(9,963884132261617799),(10,12483190839),(11,12482723895),(13,9596944417),(14,119309226369078),(15,376865),(16,14429692049),(17,136903090692231),(19,981902929555505267),(20,981902925864427635),(21,52174227224088951577941800193437548550),(22,6774904233079321851707929249046542),(23,1139477232084254752),(24,7464233779847474707332663710523426),(25,64986588923837544903270446),(27,8597223189171867369610),(28,76473745623140572759244914),(29,9187320822454533054599),(30,1585314902959194137),(31,5132066189152294008878099034480755),(32,15772106807),(34,623987976089351871512032165920),(36,16980066359),(37,102815948431406),(38,97024377391581003019190294),(40,3357663223379833077775),(41,136354878382214),(42,14362787926),(43,986406528108871734),(45,102258272747552),(46,126456319893536),(47,9187537010630480781426),(48,1116995522328051832),(49,111233499189733038693408785),(51,20267261987),(56,7637789802368443301904),(59,126453501706273),(60,7822351843439678726283),(62,6936818029516498550830),(63,61147023404444538569954617439109382178),(64,9731956782),(65,981901281160552563),(66,9597706286),(68,69521278376644494291419251),(69,9597673518),(71,8486209423169792294958),(72,7600707155339020124207),(73,12683968544),(74,7464233779847474707332662770810912),(75,950359589014364275),(76,623987673857878952908486721583),(77,76473745551076932749303922),(78,113261912195126),(79,106394770266964405961097232),(80,9335174026811630264434),(81,15704342561),(83,202318528995345),(84,842273195205484590),(86,309519468155257707632565436448),(87,6973639401789924311054),(88,9335173960281713139744),(89,9297843592732258730016),(90,1121523315238363289),(92,76473745496978202017783840),(95,203417369329699),(102,100617461899378),(105,69521130518900802700566599),(106,106393515726244408491163680),(107,4612167953620597448730),(109,1139547609620996210),(110,121510397894811),(115,14362820694),(116,130872971837425347853549585),(118,47834259308566),(119,1121499123834781831),(121,91819556880430),(124,118211728785612),(125,9335174024612539990130),(127,7261870192064704909931283600498710),(129,569518312129322200471960215577),(130,3367551376800415157656411500290138221190660130),(133,68726658138172),(134,14942272559708702466054),(135,1134993428028817454),(136,1020098863909233393238244868128),(140,193520221159456),(143,120408805433478),(144,86321931575342),(148,106394770402113085168607264),(150,8634062628076712517679),(152,1441278882740658208),(153,76473745533047689356681368),(154,12987642814170781155360),(155,1116992773346951200),(157,9335151504415446753448),(158,837770145065492526),(159,50583642456090),(160,68725584298016),(161,4026925088),(164,827020117203327869744820748302),(165,1135027515104124989),(166,85772242976814),(167,1135020366264647741),(168,1540278906820018198),(169,614087780800692615215955509294),(171,9335173996571838972018),(173,1035941170838700064),(175,1139513522344231051),(182,69520835506133846121111594),(186,4612167953620597596192),(190,8120770592),(192,14228750536),(199,318542514434560524548827519485558183510055),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,95117554827398),(206,99515601338502),(207,7018293144695921571928420030791706),(209,1117010369157972022),(211,139103053766856),(212,614087779435349809389650755616),(213,194621209362531),(217,62266542295297479254859808),(223,309521281802273096545469743136),(224,9335110950026084720754),(225,8486520188037359353903),(226,74962034928281279789989975),(229,100616522227758),(230,1121530459983372334),(236,1612345298024603689),(237,1121523313090437166),(238,136903762043084),(241,80273610948662),(244,226507515756561),(246,12415524896),(247,75264635254997320633229446),(256,9335174026261874442440),(257,102816686727282),(258,10470228001),(260,579418204928276658377718153248),(263,12987624833854984609824),(264,12550668445),(266,1035946125889749146),(268,579418808837617502599097942063),(269,1053944578930204810),(270,76473745627640326176055410),(272,136903761952921),(274,9150621001736144674848),(276,12214255649),(277,12175256457150223441930),(278,62266542439436856720744480),(280,102816619380850),(281,70730646931578211273465906),(283,1139547609687761010),(284,139103053611165),(285,8338910223695779127410),(286,113260234956847),(287,1044962114861064231),(292,97318255845422),(293,70730646652354481600380956),(294,94019452526638),(295,70730646787462470421659686),(296,11476787246),(297,61151628041262602118852817595830755360),(299,13208413755560050876454),(300,9335174026811294728306),(301,1360130521329647633),(303,1504246261309030414),(304,76170222400688169639215121),(310,1121530463070388391),(312,68725651234848),(318,12684034080),(322,66526292402208),(323,9335043406478376927403),(324,1139547610627408053),(325,66525822574624),(326,9335174026261807407308),(327,100617462112370),(328,102816485367922),(329,76473192009125537338515503),(330,102816619585650),(331,100617327632498),(332,102816350888050),(333,1116992773615460380),(334,819754100241612915),(335,837768498751094899),(336,75263639108311990523805835),(337,23575307942155871548686342),(340,121510599155912),(343,115461137539186),(347,1139547609688113266),(348,24696889392),(350,1139547610358931637),(351,134700644655253),(359,76471457997162163891142791),(360,420),(362,1035930730914537519),(370,69520097640875603253944367),(371,14698127513),(372,1035947225468428422),(373,986406523545182240),(374,25841274978329),(383,1121498023584948377),(384,1837523629521952844),(386,1020098863909233387190662479904),(387,3689727161644320432162),(388,79168595681312),(392,916150893189927583728305856610),(393,9335174026807401980018),(398,9335174026812032729202),(399,5718760911266417819680),(402,1121523315305283751),(413,4243215057748501389391),(414,24696889423),(415,10335953031),(417,120410952908914),(418,3948067152569081397327),(425,102816619053134),(428,9298086797557765627936),(429,396360201676382240),(431,120409073787015),(432,136903627808882),(433,183623744045070),(436,12282208401),(439,98967590625448),(442,626472924144713527747822157938),(443,136901479964718),(444,981897974370271261),(445,9150512902143968927776),(446,9187519000632232583282),(448,1805998431794724936),(449,9335174024062179360814),(451,9335173960281780510752),(453,8043744285425212391538),(454,116562259992721),(455,9335174016363585175666),(459,76473745587108476802629746),(463,1121530463204868153),(465,6936818045460759494702),(468,626472923849592661209804882034),(470,10268844078),(472,1035946124077326450),(473,76170222490771708669714464),(474,76167713706561581011558432),(479,309521281802273096545536852000),(480,208915598712892),(487,1121522765482352793),(489,468424944150511648),(490,2535598340524258100388636762972194),(491,1012672735015357640706493792288),(492,202317388120111),(493,10200817688),(494,68724778598429),(498,792356888744470835226753851424),(499,113262180573242),(500,9335174021861613166706),(502,76473745551075277306978336),(503,517967839459205205),(505,1612415116274950179),(506,1035945572240769113),(508,1585333595127021600),(510,120409141239978),(511,626468388938625793089275478063),(512,9150512849917301080096),(515,626472923849592643617215627310),(516,9335174024612539981938),(517,297135835857889432578000748568),(518,100948589850123809736286222),(523,36271538084561316110155808),(527,76472896852210410891444338),(528,995415378242396298),(529,6107562013),(533,1945599024791339022),(535,9335174024062582841458),(540,16913350691),(543,1925166),(544,6174736416),(545,414379548256632864),(546,91282532722869768208785422),(547,139102919409821),(548,193519952330769),(549,13825605713),(551,14429937710),(557,1139547609016713330),(565,63779392602162),(567,68724845707293),(569,1824012830304206920),(571,113809990828177),(574,1035941177348661382),(575,1837523629186318408),(576,76473745632143375913828466),(577,1116995521522630702),(579,623992510446619157856239665199),(580,63140865398124028221031242144504488008),(582,58491143551263848137853888474871291936),(583,120410953375858),(585,63140865398124028221031242144504447048),(586,120410684416114),(587,981902380739747955),(588,114857251076358494183194702),(590,106394770266987500000460832),(596,8043708243432174190624),(598,128658297176111),(599,58830449360938),(602,30790016974870),(603,102814606057617),(606,1049459124130234482),(608,1121530463137489065),(612,416),(613,428),(614,424),(617,842267148361449518),(622,1859630),(623,1245217),(631,1053958323831988271),(632,134155586650226),(635,1035928531555631151),(636,6899902023371278147630),(637,76473192009122788559372335),(638,10738524206),(642,842271545871089778),(643,1837537374155546696),(646,247605841542286926641138581510),(647,833259400894464046),(648,100617260425262),(649,32438948806682),(650,1504253408134668358),(651,80273945772048),(653,828762946549137454),(655,139104933027954),(656,120409074057386),(658,990912328974418034),(659,9003065053097269018671),(663,569508639911113083534466506799),(668,9150566931046450462752),(670,8670811987839701573747),(672,465521978879489530048764035118),(674,623992508823287644078219903008),(676,12987327562194717425696),(678,68723436552224),(680,12550496302),(682,5906235424),(684,136905641074802),(686,12415533088),(687,8633918497493259206703),(689,12765628834750780792858),(690,70729060223369592003510319),(691,1585317101915340829),(692,1035937326977835055),(695,63779392733266),(696,3691380761),(697,32438814507037),(698,986406529451376754),(699,8486470661088258187311),(702,194620672491619),(703,8486430116044812189743),(705,113810192154670),(706,15705358563),(708,8633923006042299793455),(709,120409073705006),(714,10335871022),(715,76473192153242926383783983),(716,1360178899908419598),(717,138548129792033),(719,80273945772065),(720,704545),(722,5756041755717074796577),(727,16617114653136088087164933247317655558),(728,981868287690743863),(729,126454307012641),(733,1044962120431878259),(746,1139547610761887858),(747,102816619479154),(751,26391433527334),(753,101167351881842),(758,15906685155),(760,129205234262155),(761,68726658039856),(763,1121520566459342962),(778,1040433780785995891),(790,8117553798412569755763),(795,986406525491798130),(796,124259378307186),(805,1139547610090717298),(808,9187496480434736799858),(816,68723436544032),(820,1139547610090455154),(822,1121515066619011186),(824,1139531664151781490),(828,120411020517490),(829,10201727009),(834,950361788238839923),(840,13892845713),(842,255041945181199821217651351566),(848,1139547610761625714),(850,102814740168737),(851,9039742366815723044979),(855,1139547610493157490),(864,517972787932512298),(868,12683960352),(869,14315123789751604543522),(873,15089887040847405711394),(877,12550561934),(878,3547451),(879,50032946708506),(880,100616455323795),(883,193519952715808),(884,3318031),(889,1121511768487010418),(892,968389381021966478),(896,8670816494190054449266),(897,3187043),(898,66524144853024),(907,10268844167),(908,4026916896),(914,1139544861915447469),(915,995415378779332754),(916,1139544861848338604),(919,3547447),(920,614054529363309102598229131288),(921,3350841),(924,138553096110173),(926,106394770266968804477763616),(928,828746454008922201),(935,3547457),(936,102814740168732),(939,1139547610359202005),(940,3318091),(943,10335953035),(945,80273610948709),(948,1062978718233084019),(949,1035908187906162790),(954,1139547609419415666),(955,3514703),(960,8338910223695174844530),(961,9335174026812368273522),(962,1842027226665984034),(966,6936818044912748806259),(967,100617259786279),(971,3514715),(974,981902930159394931),(976,968376736571383963),(980,1116972981198831736),(982,1053922586415644778),(985,5906227232),(987,1504258906229694538),(988,109413756493959),(989,1058466873409683661),(994,3416427),(996,1892398),(1000,14698537099),(1002,828762947488817266),(1004,226504563097632),(1005,128108541436072),(1006,1116994972370288697),(1008,411078048925822023393198867443441444667426),(1010,3449203),(1011,102816619257970),(1012,1441182120482701337),(1013,104580127104908851625443387),(1026,12550643857),(1027,7383589410300383433029353218596896),(1030,921139219441970303187357958226),(1051,623987673857896962906264961040),(1057,120960977100914),(1070,579422134970316159343226077299),(1087,15975704552955713945614),(1090,6715335494645951447094),(1092,837749804301860922),(1093,76473745587107379573063794),(1095,927821796849270862),(1097,139100771664029),(1098,6174670880),(1105,100615113023631),(1106,1139547610493419634),(1107,120960977576075),(1113,7505070978810781986970028349177906),(1115,6899902032168378056819),(1116,139100771729565),(1119,129205167079563),(1120,100954604150796859099545614),(1123,842273745229897842),(1139,963872582959571002),(1145,896319142465953906),(1167,1139547609419292786),(1168,68726658031664),(1174,1695790),(1205,183623744045126),(1206,129207382007947),(1209,8634112154473641828406),(1211,13892796551),(1212,65289816399338940839116936),(1213,481917599077490714),(1218,3383599),(1219,1441220603389673501),(1223,8154397743114857177230),(1224,1121530461929758904),(1225,517964540790104090),(1226,1310859),(1228,3383611),(1229,8080367507011749019670),(1231,1139513521673158810),(1234,1121514518809747513),(1239,12282380345),(1241,36573806464478870050832398),(1245,12765664863547799822362),(1250,175925618925600),(1255,11142315338119512449038),(1257,176477790928928),(1264,1657393389530382383),(1265,139104596893867),(1266,2213875027614258954266),(1267,1121523864993988761),(1271,963850593868234838),(1273,10738704531),(1275,3514721),(1277,4612095889977903546400),(1278,3481935),(1279,6979977264),(1280,3449143),(1281,1139531114798727325),(1282,3383643),(1283,927825094242844729),(1286,468418345470124064),(1287,1134987379708313724),(1288,837755852756664378),(1291,113259361976353),(1293,3481903),(1298,9335151499467107565724),(1302,3449175),(1306,13892796555),(1307,3758481440),(1308,3547439),(1309,1135026966689980494),(1310,1035948325248549011),(1313,1117010367546597430),(1315,3416445),(1316,136901480038553),(1317,113810192179339),(1318,126456119214201),(1321,12550668435),(1328,14698373262),(1330,120411020517523),(1331,100615112966278),(1332,102814740168794),(1339,14698152083),(1340,963883580156223569),(1341,3383631),(1345,9298212975317508284491),(1346,138550948626493),(1351,1135035759427665981),(1353,136351656902713),(1355,14563278880),(1357,102816686727315),(1358,3481969),(1360,136353804386393),(1361,544984488548237329),(1363,963883580156223566),(1365,10537353369),(1367,8634062630277010899082),(1369,1053925882802675799),(1370,8486484158686758821927),(1373,1139535512979595432),(1377,486432744248049696),(1384,102816619282566),(1385,12550643865),(1388,119857237147681),(1389,13651153631026661179442),(1391,136903694032953),(1398,1117005965339328544),(1399,113261912137782),(1400,119311374590104),(1406,193520221151264),(1408,13892845703),(1409,74961887246206006582435872),(1422,8486186877130685997079),(1430,981886983818403975),(1434,927827290380279867),(1435,1116981226327212048),(1437,9187577548526832779416),(1441,8634004010904221769771),(1446,1035946125889749126),(1448,1657393389530382384),(1449,3449191),(1453,1121523313090437255),(1455,120410617782426),(1456,14698045582),(1459,136351858401432),(1460,101167351988371),(1464,136349106503713),(1468,828762946549137542),(1473,8634112156672665083962),(1475,139104060383445),(1477,66526292607008),(1482,91277847448039477437923375),(1484,1139539913039519898),(1499,68725584363552),(1512,13892788369),(1517,136904701567177),(1519,202317388111945),(1522,120407060521102),(1526,1441184319908610073),(1536,102816485294234),(1548,15089999657227509891106),(1549,1261601),(1550,202317387915311),(1572,127008023134343),(1575,12322888959833657188366),(1584,10738606215),(1585,120960977551547),(1588,1121521114201645228),(1589,1139544861848600780),(1599,1630361895557636173),(1601,1139513522210095258),(1606,10738679823),(1607,981904030141407378),(1614,842273196279382070),(1615,102816619479187),(1616,127008090284167),(1631,981870490338172944),(1636,927840490828922958),(1642,101167351947411),(1657,8486430115490425069607),(1660,8633913996085943459883),(1661,8043483057952845250653),(1677,1139539913106481325),(1678,1139547609687875765),(1681,175925887361056),(1688,1116992772810154000),(1691,1121523865061089449),(1694,1414162721406165018),(1696,166029410254886),(1698,413),(1707,1135026962529230864),(1709,414374600185864224),(1714,3758489632),(1715,411078048925814595148352666896638757109794),(1725,68727262240828),(1728,432),(1729,4026990624),(1738,8043708243427744768027),(1740,166029410222094),(1747,9297978718315480530976),(1756,10470162465),(1758,8634098644228005576842),(1765,1121530463137374361),(1771,113260167282721),(1773,1135035763588415581),(1777,9150639005135377129515),(1781,76473745668169972097417368),(1786,1135020366264770638),(1788,1135024764043100249),(1790,1035911484024758359),(1791,8043708236831480209423),(1792,8486470663288825249975),(1794,9298212957725321977899),(1800,1040432681274572938),(1801,1053959970750283865),(1802,963872585039945786),(1806,1040432681274458250),(1810,9150512881256066572303),(1812,842273747645841542),(1816,1117010367815032890),(1817,1117012562409136157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c086822b0aa9 0x6ac28983010bd6 0x1c0c0da82c300aa 0x1b4c6a080b50eb2) (w 0x273c48d81970d96 0xb7c4ad894b1c0a 0x1f140888333066a 0x198405987d91472)) (q (w 0x132421c8719146e 0x541608d451b02 0x3c33e8049002e 0x97402e859d0082) (w 0x43c43e404380b6 0xf5413b800280b7 0x15ac29885f306d6 0x5cc21c86010216))) (q (q (w 0x351440183390782 0xf6c02d80038b42 0x16e051817702e6 0xd9c19985af0969) (w 0x1bc302802b0a1a 0x255430f891b183a 0x11145ca81af036a 0x7f44a5825d1a82)) (q (w 0x1b746a287d30146 0x16846c08a3900ce 0x124007867d00b6 0x10c0208015002e) (w 0x3c33e80a30006 0x1040248015002e 0x19844ad40038086 0x256c031883c801f)))) (q (q (q (w 0x5e271802e802b 0x9c2015c121011d 0x1222017c95b1bb6 0x14c40a08bb717be) (w 0x23bc47b88e90c02 0x200c3e988eb11e2 0x29c41740419a8a 0xe2414640439266)) (q (w 0x209423485448093 0x198404a405b8006 0x11c36081a880bb 0x7a423f807309d6) (w 0x273c30186e902fa 0x28e41ec86d3032e 0x6c419983350fa6 0x35146c085bf0372))) (q (q (w 0x1c64330825d0bbe 0x33e446f88d911b6 0x232c44188d50452 0x186c49684350006) (w 0x23c402e894e808f 0x19c6a287d3127e 0x11a02ecd811472 0x1e3c6a0406580a6)) (q (w 0x25ec13a8069946e 0x9d44bd406f83fa 0x1ce0b484f7020e 0x209a02ec05d12b1) (w 0x28dc0f487dd0e2e 0x28e40378d4511ea 0x25dc083805d1b02 0x11c30d892d00ca))))) (q (q (q (q (w 0x5ac5808064808f 0x10644034047808e 0x190434083d913fe 0xc3c3d887cf0afa) (w 0x28e43f28d670da6 0xcd417787450fa6 0x35146c082d10666 0x17612e8719146e)) (q (w 0x28dc51c83330209 0x19612e8d810e32 0x36e2023c61f008d 0x2382037c16b0d22) (w 0x26441f6408f8cc2 0x28dc28f864b05b6 0x11c33e892d0082 0x18e43ab40958b0a))) (q (q (w 0xba415080788167 0x8c32580b3085e 0x1fe153807e80f3 0x2d66478727056d) (w 0x2de14b849508b5 0x2dc0ca819309e1 0x2de28f80230fa2 0x2ce05b80b31115)) (q (w 0x190422480bd0545 0x136c0ff80190c7e 0x35046cc85ab0ca6 0x6b40f2826d1a6e) (w 0x10d415e82d70a5e 0x360451c84cb13ee 0x11c16887e516a6 0x28440384019925a)))) (q (q (q (w 0x6447b8a85014e 0x1f4c30d88f11706 0x97416d8d450286 0x232c4778a370046) (w 0x24b40238003110e 0xf7c22388d28033 0x177c2578865031e 0x33e446d825d0ae6)) (q (w 0x24b40018973090e 0x366403586a680e3 0xb6c16b81ad04da 0x360451c8071146e) (w 0x6430d8047125a 0xc04788ca8033 0x198401c88e080e3 0x11c49680031196))) (q (q (w 0xe630d85850032 0x1e427f81130305 0x78c2178a35132a 0x24b400180b30386) (w 0x222203cc0470046 0x11c01180950fa2 0x23e30d80390032 0xed4007808700e5)) (q (w 0x24b40238023011e 0x186c2c2803900f2 0x28dc16d85e30032 0x3e00c8039125a) (w 0xb6c0358cd502d1 0x3a00cca3710fe 0x646c0400f8c3e 0x1a44008401984ba)))))) (q (q (q (q (q (w 0x2c0403789f31496 0x3e007801182d6 0xe6122823f04bd 0x13cc41283ad108d) (w 0x237c6a2809d03d2 0x14a023c00f0006 0x11e02387c9027a 0x1be470814111a5)) (q (w 0x20346b284711349 0xe045f687ed0f0a 0xc441de840b08fe 0x220c33e897318fe) (w 0x12fc46d801d11aa 0x232c6a28745094a 0x13243e282d10fca 0x1d141f287c90006))) (q (q (w 0x11c04e8d45112a 0x10fc46d801d1196 0x1ce001800f15de 0x238402d80210411) (w 0x18b202dc00f0006 0x1edc469807987be 0x7446c8757068a 0x14ac1f288e10f92)) (q (w 0x132c44a87450eee 0x236c03980e71a8a 0x744678aef087e 0x11c00780031196) (w 0x28ec1738df480e7 0xeb441e4087954e 0x23e4aa885f04c2 0x94c43a802b1bf9)))) (q (q (q (w 0x21c047814108de 0x1e7c2aa8895007a 0x132c3bb8d450fa6 0x28ec5f28df48057) (w 0x112c48d82710102 0x256007845d07ce 0x76c6fc81311c29 0x1d1404a85550056)) (q (w 0x29e073800f1a8a 0x11fc1b485151055 0xcdc13487850496 0x93c1de858d04f6) (w 0x15bc2358d831aca 0x194c16d83910772 0x2fc34b869f09ae 0x1ddc3f284db094a))) (q (q (w 0x132c1688555112a 0x2ce0078b4d08e2 0x2de51e811f01e5 0x5a4040844b0165) (w 0x6b405b8089018e 0xddc5a687db0d0a 0x4f4007843f008e 0xb5a044c7c900e6)) (q (w 0xfe17e8a49007e 0x225426d8aa7010e 0x65a059c00f0aaa 0xc1c2398d6503b2) (w 0x21342208bed07de 0x332410f83ad154e 0x11942318095057a 0x244c2bd80b30896))))) (q (q (q (q (w 0x239448a888d121e 0x1d1403987c906ee 0x39c1688b531a8a 0x11c007843f0112) (w 0x1edc03c88508167 0xfc70983f5068a 0x132c3bb87c90eae 0xfe26d845d01ce)) (q (w 0x2484283826707ad 0x14ac01f802b011e 0x2bf419e803d09c2 0x2cc22e83f30f66) (w 0xb443cf87d316a6 0x22407387c91a8a 0x1cc023800f087e 0x28dc56f89fe807f))) (q (q (w 0x237c00e804784ba 0x3c01f8aef0516 0x95c018401d8006 0x136c576815b15b6) (w 0x38042b4847109ae 0xb443f28b530e32 0x1f4c15c89af04ea 0x28e4033825d1a8a)) (q (w 0xb6c16b81ad1b02 0x16e40134031946e 0x6840188615023e 0x1ac0b48cd5053e) (w 0xb6c4d7887f05ae 0x740078a371b02 0x9a018c03f04ba 0x6842b482bd0296)))) (q (q (q (w 0xc140898b3480e7 0x1cc2ce8e1d045a 0x3146a0829f0446 0xb5c1698169035a) (w 0x21fc03382db00d6 0x28e412e8a370e32 0x3c01f8d451b02 0xc6018867d003a)) (q (w 0x1ce0078b4311c9 0x36540398b3513c9 0x10aa03cc00f11ca 0x1fac472408990fe) (w 0x27dc26a8afd08e2 0x1d143a684db140a 0x1ce45428d230886 0x112a059c25d001e))) (q (q (w 0x2de2008b030e2e 0xc4073800f007e 0x1cc205dc01d00a6 0xa9c71884e5066a) (w 0x1ecc14589ff03be 0x2ec22e8a370e32 0x97401880e70006 0x7f402e40bb807e)) (q (w 0x2464446890f00ca 0x176007800311ca 0x97414588a9082d 0x167402e80bd88ba) (w 0xb4a02ec03f0176 0x2cd415e823d053e 0xb6c00788e506b2 0x2ee01f8719146e))))))) (q (q (q (q (q (q (w 0xc042e1873305e5 0x1ecc4ff803d082e 0x1c6415387d908ba 0x35143e982b9146e) (w 0x1cc3f040bf84ba 0x2ec19a859d0c32 0xae403380bf11ca 0x27dc3e98a39054e)) (q (w 0x35146c08a370e32 0x97402e867d0996 0xfc001803101ce 0x21fa00ec01d001e) (w 0x2092018c06b04ba 0x108c55188650042 0x234c0078aef013a 0x237c001801d00ae))) (q (q (w 0x16141d4403f8006 0xc02b800104b2 0x10fc02d87c9001e 0x143a01fc01d007e) (w 0xcc5b3830b0436 0x10fc288851b051e 0x14c002808b0b2a 0x1272019c7c90762)) (q (w 0xbac1c3873906d2 0x7447283e715fa 0x1760078d450f3e 0x36c33c8095152d) (w 0x27600e803f0066 0x10fc15e8585080d 0x10fc2a68a828177 0xe446ab896b04d2)))) (q (q (q (w 0x28ec39c84d706d2 0x2542aa889509b6 0x17404e80010176 0x3c01984cb0eee) (w 0xce3e4801d007e 0x220c0df838711c1 0x236c5c588df11aa 0x232c4678aef087e)) (q (w 0x39c00e800f0006 0x45c43d403f8066 0x360c47a81c5066e 0x4a200bc00f002e) (w 0x5c3cf8a85022e 0xb6c21f8d451b06 0x1c045851b02d2 0x39c0078053000a))) (q (q (w 0x281a00bc03f0066 0x2766b28aed0f66 0x53200bc7c9002d 0xbec1cb854b0a3a) (w 0x2d428f81cd05fa 0xe0c2c284f10192 0x2ee21f851f057a 0x5c05d85db014d)) (q (w 0x29e00e8033007e 0x23c1f280451091 0xac01e84db010e 0x1d143cf8555112a) (w 0x3c0738d45012a 0xcc01f80170176 0xf94047402b803a 0x225401e84db010e))))) (q (q (q (q (w 0xbc3a2879f0aaa 0x39c6a280950082 0x5c05d800f0cfa 0x29c00e8033007e) (w 0x238200bc7c90056 0x234c11289fb0162 0x233c577805704ba 0xae00780031196)) (q (w 0x136c16d835b1605 0x19e431b8e010df2 0x272017c053091e 0x2cb426b817b09b6) (w 0xb6c0b481670f72 0x3c6c08a370062 0x14c017801704ba 0x3c00b801d0056))) (q (q (w 0x2a142958442805f 0x136c08b85850f76 0xd0c700865101f2 0xd8406d848f0cf2) (w 0x9642564033801e 0x36040748358807f 0x2cc1b4883700ba 0xbc019800f007e)) (q (w 0x5c12e801d0056 0x1c40588a428057 0xc4678aef0aaa 0xac00b801d001e) (w 0x2a8438b8e24805f 0xe6c044855509c6 0x2dc05e845d04ba 0x39c007801700a6)))) (q (q (q (w 0xd62017c02f0056 0x7400788e50172 0x28e403380be8067 0xc2658d8113ee) (w 0xbc019c67d0066 0xae00b802b01ce 0x123c1a18c49023d 0x2bbc14588de805f)) (q (w 0xd0a01fc00f0006 0xda403c8b35063e 0x2464039828b0896 0x186412e800f11ca) (w 0xac00e8017007e 0xac2ce8017017a 0x1864058805a8083 0x1040078003119e))) (q (q (w 0x11600e80170056 0x8dc33884c102ad 0x1e4330891b0a3e 0x15e12e800f11ca) (w 0x230424e89fb0085 0x21fc3bc87ab0fbe 0x2cc1b4883700da 0x402b845d0162)) (q (w 0x974022802f0c32 0xac00780170082 0xfc00b401d803a 0xc0398064805f) (w 0x3c487888d11ca 0x209a01fc59d0c32 0x1ac036816702fe 0x1f741fc87ab10fe)))))) (q (q (q (q (q (w 0x3c47a88e70366 0xfc22e825d01ce 0x5c015801d005e 0x2cdc0838d3c805f) (w 0x96c035816702d2 0x4444c28999139e 0x2e2c4548de312b2 0xbc30c845d04ba)) (q (w 0x7401f80e70b3a 0x39c01980170056 0x23c200bc017003a 0x3c472882700c6) (w 0x5ac6308052803b 0xae00180170452 0x1ac00d825d1365 0x2dc403b844b02ce))) (q (q (w 0x16840b5800f142e 0x3662007c02b002e 0x13c53386e1035a 0x5ac0b1816700d6) (w 0x133450d80030452 0x5ac63087c9002e 0x7200dc017001e 0x2a7450d89fd088a)) (q (w 0x1ac12e84cd0c32 0x5c0b581670f92 0x2de2007c01b001e 0x58c0b38b69009e) (w 0x318426f801b85fa 0x3844172401d82d6 0xbf40b3851b0faa 0x19ec4f98aab0226)))) (q (q (q (w 0x8a40b5801d1b72 0xe00b800f0006 0x215a007ca4d0f51 0x5e426881b189e) (w 0x192a015c3b312a9 0xc34001402f816a 0x13e404b8aae8067 0xfe0018c01065e)) (q (w 0xa020c2910005 0x834001404386a2 0x13e1098002808b 0xa02bc5050005) (w 0x4ac001405b825e 0x196093800280bb 0xa038c1150005 0xc9c00140738246))) (q (q (w 0x21e195800280f3 0xa044c32d0005 0xd5c001408f8652 0x2761978002812b) (w 0xa053c2950005 0xa64001404b8096 0x2ce1aa80028163 0xa05ac3210005)) (q (w 0x29a400140b794a6 0xce01988848173 0xa05dc5d70005 0x346c00140bf89de) (w 0x31e68e8002818b 0xa067cc9d0005 0x13ec00140d187d2 0x36e1fe800281b3))))) (q (q (q (q (w 0xa070c6db0005 0x2b4400140e39406 0x39e379800281cb 0xa074cc830005) (w 0x149c00140eb8e02 0x3d62a0800281e7 0xa07cc2d50005 0xffc00140fd8746)) (q (w 0x42625b8002820b 0xa085c5510005 0x184001410d9536 0x43e3a8800280c3) (w 0xa088c2110005 0x157c001411395a6 0x45e2b28002822b 0xa08dcc9f0005))) (q (q (w 0x1e34001411d900a 0x48645f8002823f 0xa091cc630005 0xa4c00141258f42) (w 0x4a60af8002824f 0xa095c8930005 0x4b4001412f8b12 0x4c629e8002825b)) (q (w 0xa09cc5f10005 0x2aec001413d86a6 0x51e2c58002828b 0xa0a5c2310005) (w 0x22e4001414d916e 0x56e463800282ab 0xa0afc5970005 0x4ec001416191e6)))) (q (q (q (w 0x5be10180028277 0xa0b8c23b0005 0x1f9c00140138026 0x5e6241800282e7) (w 0xa0bec1c10005 0x1a9400141858a42 0x6262698002830f 0xa03ec07d0005)) (q (w 0x2a4001418b889e 0x63671480028153 0xa01dc03b0005 0xd7c00140ef81de) (w 0x6565308002831f 0xa0cbc99f0005 0x54c00141a1859e 0x111c2a582868007))) (q (q (w 0xf7448a4153812a 0x246a0d2c95b10ee 0x2bbc037402b8056 0xde43d9886a80df) (w 0x13543ab80828353 0x118c30084928107 0x2bf20d5c8d511b6 0xb5a0d7c9151bb6)) (q (w 0x12c126836f05ee 0xec0c441b186ee 0xa140bc41b38096 0x24b442e81a316c2) (w 0x10fc054805d00aa 0x29dc42e41798316 0x10fc0bc816b0b06 0x2a60c5805d0152)))))))) (q (q (q (q (q (q (q (w 0x68a0bcc5331325 0x10fc02a81c5050a 0x2a4496818b036b 0x2b64271833a836f) (w 0x4440e285b31bae 0x6dc496805502d6 0x2a6054818b087e 0x17427185950005)) (q (w 0xc1428aec8007 0x68c107852b1086 0x35143cf818b00aa 0x167a001c0a9125a) (w 0xc0b5816514ee 0x14cc2b1400380ba 0x24b400181b48153 0x35c44740038316))) (q (q (w 0x194083810f0172 0x7c00140d780e6 0xc0a380528007 0x6d62ca80528347) (w 0x247448580a910d9 0x5e443541b7924a 0x14e422e8179921a 0x10fc2658797036e)) (q (w 0x1cc00781cb0176 0x6d4083807100ca 0xc0d1892d0316 0x9445b04003803e) (w 0x10fc02e803f0312 0x6240c2400f925a 0x2145578057092a 0x10fc02e800f032a)))) (q (q (q (w 0x34c553400f925a 0x7e02a80ed1336 0x3a01fc15301c5 0x7bc080400f828e) (w 0x21606184970962 0x18d408c8269197d 0x3c40f885bd0896 0x5ec074836f0196)) (q (w 0x22ca061c2ff02c6 0x30c016c275005a 0x93412482ff010a 0xc0c5804b0312) (w 0x2160b4808100d6 0x136c042802d0139 0x1f4c3cf817b0952 0x1f9426587771a8a))) (q (q (w 0x3c496843f05a2 0x20403581630316 0x1394081402d82d2 0x1ac0408016810b) (w 0x132c3bb8169005a 0x154007892d010a 0x112c44a402d8316 0x20400b817b0e72)) (q (w 0x1ddc0b1816900d6 0x3c49680850996 0x5e016818b00aa 0x5243298d7b035d) (w 0x1ac040866909e2 0xcc4085816900ae 0x1e7c3bb801700fa 0x16140018d450996))))) (q (q (q (q (w 0x1654007892d087e 0x2e467d89ba802f 0x1cc0328071020e 0xd43a084a8805b) (w 0x214201ac71705fe 0xd403ec83f0ace 0xa243948009057e 0x2d46a2879f00e2)) (q (w 0x1c408381790096 0x132c3cb802d010a 0x47a01ac18b00aa 0x32fc06382690126) (w 0x24e22588950a56 0x1e7c049817f00f9 0x5e400180351a8a 0x13f40428071020e))) (q (q (w 0x10fc2658797005a 0x1540078017125a 0x1c5c41740358316 0x22544c9845f10a2) (w 0x21401680350e72 0x41c007805502f2 0x132c3cb801700e2 0x29e201ac18b125a)) (q (w 0x2254220844b0e2e 0xbc3c0873900ae 0xc21f8585006a 0x194038800f0316) (w 0x3e496801700e6 0x2040b340179836 0x1c4007816b0b4a 0x3e00b807300ca)))) (q (q (q (w 0x63200bc1b10329 0x51c00b81850216 0x43428b8168802f 0x360c0a182db04d2) (w 0x3f4025803a806b 0xc01a8331010e 0x43428d4035801e 0x22c01689ee8077)) (q (w 0x1e5c198825501ea 0x62c2658d831aca 0x12e16d807300ca 0x6cc02584dd02e1) (w 0xd403280730076 0xc00780170316 0x13f400d867a802f 0x3c00b816b003a))) (q (q (w 0x7cc04340038006 0x6641c5400f8662 0xa00bc19b033a 0x123455a40038f92) (w 0x3e00785de8037 0x762668a1b0485 0x7201ac0ff02a1 0x29ec01c403b80d6)) (q (w 0x28343a285bd130a 0x1da201cc25d138a 0xb5a025c405009e 0x1da203ec2fb0392) (w 0x11406286110842 0x1ad4043408181de 0x13c4b6805b0096 0x11602281968097)))))) (q (q (q (q (q (w 0x136c16d832505ad 0x16e22e86e70072 0x2fc08d85b909b1 0x1c643e9807e8117) (w 0x16ea03fcd45146e 0x245205ac1cf076e 0x166416b407f80fe 0xe43d582db1472)) (q (w 0xa2201cc25d00b6 0x16441ec40438086 0x7cc034405b8b1e 0xc38c833100f2) (w 0x6440a64069831a 0x63c0ee8a6500f3 0x48a05fc05d00aa 0x69c0a6810500b2))) (q (q (w 0xc02e812d031e 0x59403a810480b3 0x117421140c38006 0x31605c810f111e) (w 0x1354063c4db0351 0x25e00180d9012e 0xa74065c6c9011d 0xc04b800b01a7)) (q (w 0x16404bc6190086 0x312071c61917b6 0x1940398027076e 0x1545ed805901c6) (w 0x63c08240598c32 0x316001805d02be 0x299c013c3b7004d 0x335470e40e38116)))) (q (q (q (w 0x356c03582db02d2 0x21b422e85330072 0x314071890b123a 0x1864001807d0252) (w 0x12c05f405980b2 0x32a025c05d1732 0x1e205fc2150192 0xc09880bf067e)) (q (w 0x31e0638082818b 0x154256804b018a 0x12e08e80590006 0x3bc34980b30e49) (w 0x3940ca81250106 0x20e07c88a302d2 0x11e3d984db008d 0x12b4041890b08ba))) (q (q (w 0xc08e80590096 0x41445381808097 0xc0968049034e 0x15430c8bdb012e) (w 0x1c14e80d88093 0x10c0018049000a 0x108c08740058c32 0x1cc01380498172)) (q (w 0x10c435e402780ba 0xa7406081590402 0x140aa80950472 0x112c02a8bdb004e) (w 0x1630c80430096 0x58c0828b5b0305 0x4a430c8003024e 0x1b401c402780fa))))) (q (q (q (q (w 0xe6225890b105a 0x299c05a80371941 0x1f409480390116 0x12c0018619000a) (w 0xde05f814c800b 0x4ac01b805d018d 0x97402a816d03e6 0x13c0148190806f)) (q (w 0x58c0c1812b007e 0x12b42bf83cf02d2 0x11c48540398006 0x60c0148166807f) (w 0x19402e807114ce 0x15fc01f83cf0072 0x12c2258005006e 0x1d7c08240058006))) (q (q (w 0x7cc08f40298006 0x97438c801d0662 0xde001816900d6 0x2a9c55980a9107d) (w 0x28dc0d487e90b62 0x1740cf802d0e2e 0xc08e8037020e 0x1d3c2658797097e)) (q (w 0x2440b440379b02 0x34c00580070006 0x105c0bc400b8006 0x2c083805d00e2) (w 0x19c01b825d0896 0xde0018d811472 0xc093833f0209 0x387416d89c48073)))) (q (q (q (w 0x1864001803900e6 0x5a201cc07d0252 0x4ac01dc1f30076 0x3872013c003004e) (w 0x97401380730aba 0xdc03e81290072 0x18640218d810e9e 0x1433e80030b3a)) (q (w 0xcc401d8086804f 0x36043a7825d1a46 0x14441f40378006 0x746798ab5010a) (w 0x9746c08a391a82 0x7cc099811e803b 0x28dc19882db003a 0x1d3c01687171a46))) (q (q (w 0x1742658d810f2e 0xc08e8037020e 0x760138005097e 0xc04880e100f1) (w 0x5340f9816c8073 0xc0988039000e 0x1c021800a800f 0xc00e825d004e)) (q (w 0x5b40f98092800f 0x974003805d00e2 0x1e0138003003a 0x2e6c08a3900d1) (w 0x132c3cb80810059 0x4e200ec06500ba 0xc256800b0d92 0x2c02280ee8017))))))) (q (q (q (q (q (q (w 0x9c00384ad003a 0x53a002c003000a 0x132c4fb871915fa 0x2e03880078e72) (w 0x14001803700ba 0x36040188168800b 0x217c4c3883e803b 0x222013c9c505c2)) (q (w 0xcc451a81910326 0x11e42b8840a8063 0x97423289930882 0x1d8c67d813f0dbe) (w 0x41c06780b90092 0x174039807100ca 0x864012898e8073 0x19cc11a838d0d7a))) (q (q (w 0xb6c6f5812f023e 0x1c5c38c8a370662 0x1e7404680650006 0x186c021829d00ba) (w 0xb0c2a4402580e6 0x194c2ef852b0466 0x8d44f181f30d7a 0xc24198812f023e)) (q (w 0x27dc012825d0e32 0x10c30f829d0996 0x1e7402a80730c36 0x174001867d0072) (w 0x21ba012c005006e 0x264c38c8939069a 0x1e7402a80250e72 0x1740388107000a)))) (q (q (q (w 0xc33e80370072 0x1c6400c8030804b 0x9400280230006 0x1940398a668033) (w 0x1401280230032 0x1c5c3cb802c800b 0x1c46dc82050996 0x5ac0b185a100ba)) (q (w 0xdea002c0050033 0x8e112859d017a 0x960308705019d 0xa6c08c828b1c65) (w 0xb626589f7146e 0x1c5c018c4691a61 0xb412e8a37026e 0xdc02e8071004a))) (q (q (w 0xa01bc0050006 0x36a00ec037003a 0x348c121833103e6 0x49201cc74f1472) (w 0x14e4494403b8aba 0x2a8438b844b0516 0xc12e803b0352 0xdc032807314ce)) (q (w 0x1400e805d00e2 0x143ce8012800b 0x19402e807314ce 0x1600c8037003a) (w 0xfd427280ff108d 0x15400f899b154e 0xb445a98d810e5e 0x661cd80348027))))) (q (q (q (q (w 0x283a00ac0151235 0x1cc03287ad01ae 0x17d406e8088803b 0xc0c35c804101ce) (w 0x1dd448f82b7028a 0x215a00fc31d0a3e 0x280400182e10032 0xe5a00ccb53145a)) (q (w 0xdd459d80358276 0x1420440378a3e 0x344634816e8077 0x52a01fc00502fa) (w 0x48a020c00500ba 0x1741a140458a56 0x27403580ae808f 0x1260018169011e))) (q (q (w 0x974006821500be 0x2c00286190006 0x11c12c800d0006 0x17c0c2400b800a) (w 0x4ac2a9805d0a52 0x17ec5788b870baa 0xc7400f85f90bda 0x4c001401f8f06)) (q (w 0x1034373401380ba 0x1de402a845d0026 0x5ac12e80390f56 0x58c0ca806b0006) (w 0x1343f4401380ba 0x233c55380df02ee 0x17430c8013109a 0x4e00580550006)))) (q (q (q (w 0x1e8c3a780191389 0xc037873d1b02 0x2c7200cc4df08ba 0x1ac22e806f0d2a) (w 0x640b1816902d6 0x26200cc00304ba 0x814003404b954e 0x1864025801900e2)) (q (w 0x2c02a801f0026 0xa003c003000a 0x1c30c84df044a 0x1d403d8116800f) (w 0x79c05580a502ba 0x174422586af03d6 0x55c21884291586 0x1aec11b8c6b0662))) (q (q (w 0xec24080010bfe 0x974006851f0086 0x356a000c003000a 0x14ac1548559073e) (w 0x149425e8b5f0302 0x174247857506fa 0x2e00680050006 0x27dc0108063013d)) (q (w 0x1ce44c28a7b153a 0x1d143a5874d1bb6 0x117400689c51ab6 0x34170806e8027) (w 0x21640ba88508033 0x2c009801910be 0x1c000800d0006 0x846fa84988017)))))) (q (q (q (q (q (w 0x291c54e8b510896 0x24543f487470e96 0x2c42688cf1236 0x97400680070002) (w 0x1c00184ad0006 0x10c0f680368003 0x426f80050006 0x2d44470400b800e)) (q (w 0x1e941708a9d11b6 0x974272803d06b6 0x210420b401388ba 0x4e12e845d0026) (w 0x4c446807f1235 0x1674256401384ba 0x15426f800b0026 0x1c001867d0002))) (q (q (w 0x2a4c26f8a368003 0xa000c0030002 0x1040004007946e 0x26140f98d408017) (w 0x6b40e387450342 0x15dc53380bb138a 0x29c0908003135e 0x4e30c800502fa)) (q (w 0xabc2fa87270d7d 0xc2c0d081450576 0x2ec16980f9038e 0x1864009817100a6) (w 0x29c001817d007e 0x4e00580050002 0x1cc6de81e1083d 0x5cc08a80bb05a6)))) (q (q (q (w 0x1400080a70006 0x1ce46ad40138026 0x52c169807105b6 0x1409e80a70006) (w 0x137c000800b0026 0x2005c61f0003 0x25dc08240138c36 0x66001805d0fa2)) (q (w 0x6401785f707d9 0x1614001851f01e6 0x25dc08b4019800a 0x14001805d0fa2) (w 0x860008013003f 0x6c12e800f0e31 0x4f4013807108ee 0x1e7c3a28005086a))) (q (q (w 0x400c80211a8a 0x3e00580030026 0x369c2e085070355 0xefc4f083d91832) (w 0x238446d82ed0c02 0x3c42388d911a6 0x200c51c805b00ce 0x4f46a28d810fa6)) (q (w 0x14001867d086a 0x400580190042 0x2a4c003400b8026 0x421a813d0016) (w 0x1a82000c4df000a 0x247c1c781450c22 0x1e00080050cda 0x4002831d043a))))) (q (q (q (q (w 0x14fc4e989868017 0x14003831c801f 0x40028312800f 0x372c2a380348027) (w 0x10c07d851f0442 0x10ba00cc001000a 0x19a4058802f09fe 0x11200dc001000a)) (q (w 0x1eac1b1811907be 0x1b412e80390ef2 0x1e7c09a402188d2 0x9e38c8d45069a) (w 0x16b421682211149 0x8dc059802f0d42 0x3cc30f81570136 0x6428f80431b96))) (q (q (w 0x6600280010006 0x286c4fe85f30029 0x351426681a50fa6 0xbe225801584ba) (w 0x7638b801d02c5 0x44400a40358002 0x6401a844b0006 0xa00ac61f0c32)) (q (w 0x540bd817f005e 0x187c30c80190002 0x660118002802b 0x7200ac0150c3e) (w 0x278200ec00102fe 0x1f4c00e859b0896 0xbe05180031a8a 0x36e438b81870051)))) (q (q (q (w 0x540b580b70222 0x186401786190002 0x110a00ac0150022 0x2894295833104ba) (w 0x136c11085010142 0xc009800b000e 0x1e002851f0002 0x1614256801f0035)) (q (w 0x1e00a8003000e 0xcc035845d0d29 0x1d7c0b2876b111e 0x42438b817f0006) (w 0x5a005c0550002 0x4e002806500ba 0x6200bc1130001 0x15c0244019800e))) (q (q (w 0x186c00c401b800a 0x42401280c28053 0x4001817f0e2e 0xc24018802c804b) (w 0xa40128019003e 0x1e0018007002e 0xd8426b847d12f1 0x5fc002811309fe)) (q (w 0x6600081090e2e 0x64009875f0035 0x186c00081090e2e 0x279a009c00304ba) (w 0x16f43a789c505b6 0xc08c83d30f56 0x44c02387390002 0x1c12e80050002))))))))) (q (q (q (q (w 0x8440e40198006 0x3c000811310d6 0x1a54486400f8006 0x3c03789311bfe) (w 0x6402a802b0282 0x4c225800304ba 0x8c30d8015000e 0x72007c61b0006)) (q (w 0x3c003800117a2 0x5425680028027 0x2b443e4019801e 0x1ce454780d5004e) (w 0x35143cf8719000a 0xc2668a9d00b6 0x133450d8067002e 0xc009800f000e))) (q (q (w 0x1c00f8018800f 0x61c0054007801e 0x54001871704ba 0x40038011001a) (w 0x1a540388c8c8017 0x9746dc8a170896 0x8a4008800b00ee 0xc003816b0b42)) (q (w 0x9f40754003802a 0x3dc26b81710b0a 0x1c5c0e781671b72 0x299c004815b02c2) (w 0x1c403982db05f2 0xb4c066806500ba 0xc05380bb0296 0x1000a)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h32 h48 h55 h56 h59 h61 h75 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1043,Z1893,(R u56 Z2755 56)⟩,⟨⟨(R u79 Z334 79),Z3982,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1251,Z2083,Z3086⟩,⟨⟨(R Z615 u75 75),Z4091,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1440,Z2265,Z3493⟩,⟨Z814,(R u34 (R Z1729 u2 2) 34),Z2513,Z3706⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3899,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1077 18),(R u98 Z1936 98),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z400,Z4007,Z400,Z400⟩,(R u18 Z1290 18),(R u34 Z2122 34),(R Z3123 u128 128)⟩,⟨⟨Z654,Z4117,Z654,Z654⟩,Z1481,Z2320,Z3559⟩,⟨(R u82 Z907 82),Z1766,Z2604,Z3759⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3920,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R Z1983 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4028,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,Z2172,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z702,Z4144,Z702,Z702⟩,Z1509,Z2354,Z3602⟩,⟨Z941,(R u34 Z1801 34),(R u56 Z2653 56),Z3800⟩⟩,⟨⟨⟨Z275,Z3942,Z275,Z275⟩,(R u32 Z1196 32),(R u56 Z2021 56),Z2978⟩,⟨⟨Z528,Z4049,Z528,Z528⟩,(R u32 Z1400 32),(R u48 Z2228 48),Z3375⟩,⟨⟨(R (R u79 (R Z772 u75 75) 79) u111 111),Z4167,(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,(R Z1550 u96 96),(R u63 Z2394 63),Z3644⟩,⟨(R u82 Z998 82),Z1854,Z2710,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,(R Z1900 u97 97),(R u56 Z2767 56)⟩,⟨⟨Z342,Z3986,Z342,Z342⟩,Z1260,Z2093,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z628,Z4101,Z628,Z628⟩,(R Z1445 u96 96),(R Z2275 u112 112),Z3505⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R Z2539 u97 97),Z3721⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3904,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1088 18),(R u98 Z1943 98),(R u56 Z2872 56)⟩,⟨⟨Z404,Z4013,Z404,Z404⟩,(R u18 Z1302 18),(R u34 Z2132 34),Z3197⟩,⟨⟨(R u79 Z659 79),Z4122,(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3575⟩,⟨(R u82 Z914 82),Z1777,(R (R Z2619 u55 55) u59 59),Z3763⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3924,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1158,(R u119 Z1996 119),Z2958⟩,⟨⟨(R u65 Z452 65),Z4033,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1366 u31 31) u59 59),(R Z2191 u59 59),Z3321⟩,⟨⟨Z709,Z4150,Z709,Z709⟩,(R u32 Z1514 32),Z2364,Z3616⟩,⟨Z952,(R u34 Z1813 34),(R u56 Z2664 56),Z3808⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3947,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u56 (R u32 Z1202 32) 56),(R u56 (R u48 Z2031 48) 56),Z2992⟩,⟨⟨Z565,Z4055,Z565,Z565⟩,(R u32 Z1406 32),Z2233,Z3388⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u32 Z1620 32),(R u48 Z2448 48),Z3665⟩,⟨(R u82 Z1009 82),Z1867,(R (R Z2724 u55 55) u61 61),Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3882,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1064,(R u34 Z1906 34),Z2788⟩,⟨⟨Z349,Z3995,Z349,Z349⟩,Z1268,Z2103,Z3112⟩,⟨⟨(R u79 Z645 79),Z4107,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1455,Z2294,Z3524⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R u34 (R u18 Z2560 18) 34),Z3733⟩⟩,⟨⟨⟨Z172,Z3910,Z172,Z172⟩,(R u82 Z1107 82),(R u98 Z1950 98),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4017,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1319 82),(R u98 Z2151 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z669,Z4127,Z669,Z669⟩,Z1500,(R u48 Z2332 48),Z3582⟩,⟨Z924,Z1789,(R u119 Z2626 119),Z3774⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3930,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u119 Z1171 119),(R Z2006 u111 111),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z497,Z4039,Z497,Z497⟩,(R (R Z1389 u95 95) u123 123),Z2198,Z3327⟩,⟨⟨Z718,Z4155,Z718,Z718⟩,Z1533,(R Z2376 u112 112),Z3620⟩,⟨Z965,(R u98 Z1829 98),Z2682,Z3823⟩⟩,⟨⟨⟨Z319,Z3953,Z319,Z319⟩,(R (R Z1232 u96 96) u120 120),Z2064,Z2998⟩,⟨⟨Z602,Z4060,Z602,Z602⟩,(R u32 Z1413 32),(R u48 Z2241 48),Z3422⟩,⟨(R u48 Z792 48),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u48 Z2458 48) u64 64),Z3682⟩,⟨Z1021,Z1877,(R u119 Z2730 119),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1072,(R u34 Z1917 34),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z378,Z4002,Z378,Z378⟩,Z1280,(R Z2112 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z650,Z4112,Z650,Z650⟩,(R (R Z1471 u31 31) u61 61),(R Z2302 u61 61),Z3540⟩,⟨(R u82 Z901 82),Z1756,(R u98 (R u82 Z2586 82) 98),Z3745⟩⟩,⟨⟨⟨Z184,Z3915,Z184,Z184⟩,(R u82 Z1121 82),Z1962,Z2921⟩,⟨⟨(R u1 Z423 1),Z4023,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1328 82),(R u98 Z2160 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z695,Z4132,Z695,Z695⟩,(R u32 Z1504 32),(R u48 Z2342 48),Z3593⟩,⟨Z936,(R Z1795 u97 97),(R u119 Z2639 119),Z3789⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3935,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1187 32),(R u48 Z2016 48),Z2969⟩,⟨⟨Z515,Z4044,Z515,Z515⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3335⟩,⟨⟨Z722,Z4160,Z722,Z722⟩,Z1545,(R Z2381 u112 112),Z3637⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),(R Z2699 u120 120),Z3829⟩⟩,⟨⟨⟨Z330,Z3958,Z330,Z330⟩,Z1239,Z2070,Z3016⟩,⟨⟨Z611,Z4079,Z611,Z611⟩,Z1428,Z2253,Z3458⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 (R u1 Z1668 1) 34),Z2488,Z3688⟩,⟨Z1032,Z1886,(R u119 Z2738 119),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3873,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1044,Z1894,(R u56 Z2756 56)⟩,⟨⟨(R u79 Z335 79),Z3983,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1254,Z2086,Z3087⟩,⟨⟨(R Z616 u75 75),Z4093,(R Z616 u75 75),(R Z616 u75 75)⟩,(R Z1441 u96 96),Z2269,Z3495⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1735 98),Z2525,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3900,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),(R u98 Z1937 98),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z401,Z4008,Z401,Z401⟩,(R u18 Z1293 18),(R u34 Z2125 34),Z3177⟩,⟨⟨(R u79 Z656 79),Z4118,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1490,(R (R Z2323 u111 111) u125 125),Z3560⟩,⟨(R u82 Z909 82),Z1768,Z2610,Z3760⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3921,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),(R Z1984 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4029,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1343,Z2174,Z3317⟩,⟨⟨Z704,Z4147,Z704,Z704⟩,Z1510,Z2361,Z3613⟩,⟨Z948,(R u34 Z1802 34),(R u56 Z2654 56),Z3801⟩⟩,⟨⟨⟨Z287,Z3943,Z287,Z287⟩,(R u56 (R u32 Z1197 32) 56),(R u56 (R u48 Z2025 48) 56),Z2989⟩,⟨⟨Z532,Z4051,Z532,Z532⟩,(R u32 Z1401 32),(R u48 Z2229 48),Z3382⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R Z1552 u96 96),(R u63 Z2396 63),Z3649⟩,⟨(R u82 Z999 82),Z1855,Z2719,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,(R Z1901 u97 97),(R u56 Z2768 56)⟩,⟨⟨(R u79 Z343 79),Z3991,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1262,Z2094,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z637,Z4103,Z637,Z637⟩,(R Z1446 u96 96),Z2276,Z3517⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),Z2541,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),(R u98 Z1944 98),(R u56 Z2875 56)⟩,⟨⟨Z405,Z4014,Z405,Z405⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u79 Z660 79),Z4123,(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z1497 u95 95) u125 125),Z2329,Z3577⟩,⟨(R u82 (R Z916 u66 66) 82),Z1779,(R (R Z2620 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3926,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u119 Z1159 119),Z1997,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z455 u75 75),Z4034,(R Z455 u75 75),(R Z455 u75 75)⟩,(R (R Z1367 u31 31) u59 59),(R Z2193 u59 59),Z3323⟩,⟨⟨Z710,Z4151,Z710,Z710⟩,(R u32 Z1515 32),Z2365,Z3617⟩,⟨Z960,(R u98 Z1826 98),(R u56 Z2665 56),Z3810⟩⟩,⟨⟨⟨Z300,Z3949,Z300,Z300⟩,Z1211,Z2041,Z2994⟩,⟨⟨Z571,Z4057,Z571,Z571⟩,(R u32 Z1407 32),(R u48 Z2235 48),Z3397⟩,⟨Z777,(R u32 Z1623 32),(R u48 Z2450 48),Z3668⟩,⟨(R u82 Z1010 82),Z1868,(R (R Z2726 u55 55) u61 61),Z3841⟩⟩⟩,⟨⟨⟨⟨Z88,Z3883,Z88,Z88⟩,Z1069,(R u34 Z1910 34),Z2789⟩,⟨⟨Z353,Z3996,Z353,Z353⟩,Z1273,Z2106,Z3113⟩,⟨⟨(R u79 Z646 79),Z4108,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1464,(R Z2297 u61 61),Z3536⟩,⟨(R u82 (R u65 Z864 65) 82),Z1751,(R u34 (R u18 Z2561 18) 34),Z3735⟩⟩,⟨⟨⟨Z173,Z3911,Z173,Z173⟩,(R u82 Z1108 82),Z1955,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4018,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1322 82),(R u98 Z2152 98),Z3222⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,(R u32 Z1501 32),(R u48 Z2333 48),Z3587⟩,⟨Z926,Z1790,(R u119 Z2627 119),Z3784⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3932,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1176 u95 95),Z2011,Z2965⟩,⟨⟨Z498,Z4040,Z498,Z498⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨⟨Z719,Z4156,Z719,Z719⟩,Z1534,(R Z2377 u112 112),Z3632⟩,⟨Z966,(R u98 Z1836 98),Z2693,Z3826⟩⟩,⟨⟨⟨(R Z322 u15 15),Z3954,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1233 u96 96) u120 120),Z2065,Z3003⟩,⟨⟨Z604,Z4062,Z604,Z604⟩,Z1418,(R u48 Z2242 48),Z3428⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u48 Z2459 48) u64 64),Z3683⟩,⟨Z1023,Z1880,Z2732,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3895,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1074,(R u34 Z1918 34),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z380,Z4003,Z380,Z380⟩,Z1282,(R Z2114 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z651,Z4113,Z651,Z651⟩,(R (R Z1473 u31 31) u61 61),Z2307,Z3542⟩,⟨(R u82 Z902 82),Z1763,(R u98 (R u82 Z2587 82) 98),Z3749⟩⟩,⟨⟨⟨Z185,Z3916,Z185,Z185⟩,Z1126,Z1971,Z2922⟩,⟨⟨(R u1 Z424 1),Z4024,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),(R u98 Z2161 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z698,Z4141,Z698,Z698⟩,Z1506,(R u48 Z2343 48),Z3594⟩,⟨Z937,(R Z1796 u97 97),(R Z2644 u123 123),Z3791⟩⟩,⟨⟨⟨Z244,Z3937,Z244,Z244⟩,(R u32 Z1190 32),(R u56 Z2017 56),Z2971⟩,⟨⟨Z516,Z4045,Z516,Z516⟩,Z1394,Z2223,Z3337⟩,⟨⟨Z723,Z4161,Z723,Z723⟩,Z1546,(R u63 (R u48 Z2385 48) 63),Z3639⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),Z2700,Z3830⟩⟩,⟨⟨⟨(R u79 Z331 79),Z3959,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1242,Z2076,Z3017⟩,⟨⟨(R Z612 u75 75),Z4081,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1429,Z2257,Z3488⟩,⟨(R u79 Z804 79),(R u34 (R u1 Z1669 1) 34),Z2499,Z3697⟩,⟨Z1037,Z1887,(R u119 Z2739 119),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,Z1898,(R u56 Z2757 56)⟩,⟨⟨(R u79 Z340 79),Z3984,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1256,Z2089,Z3091⟩,⟨⟨Z617,Z4097,Z617,Z617⟩,(R Z1442 u96 96),(R Z2270 u112 112),Z3496⟩,⟨Z830,(R u98 Z1736 98),(R Z2537 u97 97),Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),(R u98 Z1938 98),(R (R u119 Z2855 119) u120 120)⟩,⟨⟨Z402,Z4011,Z402,Z402⟩,(R u18 Z1297 18),(R u34 Z2128 34),Z3194⟩,⟨⟨(R u79 Z657 79),Z4119,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1494 u95 95),(R (R Z2325 u111 111) u125 125),Z3572⟩,⟨(R u82 Z910 82),Z1769,(R (R Z2615 u55 55) u59 59),Z3761⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3922,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1154 u31 31) u55 55),(R u119 Z1987 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4031,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1363 u31 31) u59 59),Z2179,Z3318⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,(R u32 Z1512 32),Z2362,Z3614⟩,⟨Z949,(R u34 Z1810 34),Z2655,Z3803⟩⟩,⟨⟨⟨Z288,Z3944,Z288,Z288⟩,(R u32 Z1199 32),(R u56 (R u48 Z2028 48) 56),Z2990⟩,⟨⟨(R Z533 u15 15),Z4053,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1402,(R u48 Z2230 48),Z3384⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u32 Z1617 32),(R u63 Z2399 63),Z3651⟩,⟨(R u82 Z1000 82),Z1860,(R (R Z2721 u55 55) u61 61),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,(R Z1903 u97 97),Z2778⟩,⟨⟨(R u79 Z344 79),Z3993,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1264,Z2096,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z638,Z4104,Z638,Z638⟩,Z1447,Z2281,Z3519⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),(R u34 (R u18 Z2551 18) 34),Z3724⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3907,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u18 Z1094 18),(R u98 Z1948 98),(R u56 Z2878 56)⟩,⟨⟨Z406,Z4015,Z406,Z406⟩,(R u18 Z1306 18),(R u98 Z2145 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z663,Z4125,Z663,Z663⟩,(R Z1498 u125 125),(R u48 Z2330 48),Z3578⟩,⟨Z917,Z1780,(R u119 Z2621 119),Z3765⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3928,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,(R u119 Z2000 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z483 u2 2),Z4036,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1369,(R Z2195 u59 59),Z3324⟩,⟨⟨Z713,Z4152,Z713,Z713⟩,(R u32 Z1516 32),Z2374,Z3618⟩,⟨Z961,(R u98 Z1827 98),Z2671,Z3813⟩⟩,⟨⟨⟨Z310,Z3950,Z310,Z310⟩,Z1214,Z2044,Z2995⟩,⟨⟨Z581,Z4058,Z581,Z581⟩,(R u32 Z1411 32),(R u48 Z2236 48),Z3399⟩,⟨(R u48 Z790 48),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u48 Z2453 48),Z3670⟩,⟨(R u82 Z1011 82),Z1872,(R u119 Z2727 119),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3884,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1070,(R u34 Z1911 34),Z2799⟩,⟨⟨Z361,Z3997,Z361,Z361⟩,Z1274,Z2109,Z3117⟩,⟨⟨(R u79 Z647 79),Z4109,(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z1469 u31 31) u61 61),(R Z2299 u61 61),Z3538⟩,⟨(R u82 (R u65 Z866 65) 82),Z1752,(R u98 (R u82 Z2577 82) 98),Z3738⟩⟩,⟨⟨⟨Z175,Z3912,Z175,Z175⟩,(R u82 Z1109 82),Z1958,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4020,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1323 82),(R u98 Z2154 98),Z3223⟩,⟨⟨Z691,Z4130,Z691,Z691⟩,(R u32 Z1502 32),Z2339,Z3589⟩,⟨Z934,Z1791,(R u119 Z2632 119),Z3786⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3933,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,(R u48 Z2013 48),Z2966⟩,⟨⟨(R Z509 u66 66),Z4042,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1391 u75 75) u123 123),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3331⟩,⟨⟨Z720,Z4157,Z720,Z720⟩,Z1535,(R Z2378 u112 112),Z3633⟩,⟨Z970,(R u98 Z1837 98),(R Z2694 u120 120),Z3827⟩⟩,⟨⟨⟨(R u79 Z328 79),Z3955,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1235,Z2067,Z3004⟩,⟨⟨Z607,Z4063,Z607,Z607⟩,Z1423,Z2247,Z3446⟩,⟨(R u48 Z795 48),(R u34 (R u1 Z1663 1) 34),(R (R u48 Z2460 48) u64 64),Z3684⟩,⟨Z1025,Z1881,Z2733,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3896,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1075,(R u34 Z1922 34),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z383,Z4005,Z383,Z383⟩,Z1285,(R Z2115 u97 97),(R Z3121 u123 123)⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,Z1478,Z2309,Z3543⟩,⟨(R u82 Z903 82),Z1764,Z2594,Z3756⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3917,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1129,(R Z1979 u55 55),Z2932⟩,⟨⟨(R u1 Z426 1),Z4026,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),(R u98 Z2163 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z700,Z4142,Z700,Z700⟩,Z1507,(R u48 Z2344 48),Z3595⟩,⟨Z938,Z1799,Z2647,Z3792⟩⟩,⟨⟨⟨Z247,Z3938,Z247,Z247⟩,(R u56 (R u32 Z1191 32) 56),(R u56 (R u48 Z2019 48) 56),Z2972⟩,⟨⟨Z520,Z4047,Z520,Z520⟩,(R u32 Z1395 32),(R u48 Z2224 48),Z3339⟩,⟨⟨(R u79 Z752 79),Z4165,(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z1547 u96 96),(R u63 (R u48 Z2388 48) 63),Z3641⟩,⟨(R u18 Z983 18),Z1850,Z2706,Z3831⟩⟩,⟨⟨⟨Z332,Z3960,Z332,Z332⟩,Z1247,Z2077,Z3071⟩,⟨⟨(R Z613 u75 75),Z4083,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1430,Z2258,Z3489⟩,⟨(R u79 Z805 79),(R u34 Z1719 34),Z2511,Z3703⟩,⟨Z1038,Z1888,(R Z2751 u125 125),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,(R Z1899 u97 97),Z2762⟩,⟨⟨(R u79 Z341 79),Z3985,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1259,Z2091,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z618,Z4099,Z618,Z618⟩,(R Z1443 u96 96),(R Z2271 u112 112),Z3498⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),(R Z2538 u97 97),Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1087 18),(R u98 Z1942 98),(R u56 Z2871 56)⟩,⟨⟨Z403,Z4012,Z403,Z403⟩,(R u18 Z1299 18),(R u34 Z2131 34),Z3195⟩,⟨⟨(R u79 Z658 79),Z4121,(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3574⟩,⟨(R u82 Z912 82),Z1770,(R (R Z2616 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3923,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1155 u31 31) u55 55),Z1988,Z2948⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1364 u31 31) u59 59),Z2185,Z3319⟩,⟨⟨Z707,Z4149,Z707,Z707⟩,(R u32 Z1513 32),Z2363,Z3615⟩,⟨Z951,(R u34 Z1811 34),Z2656,Z3806⟩⟩,⟨⟨⟨Z289,Z3945,Z289,Z289⟩,(R u56 (R u32 Z1200 32) 56),(R u48 Z2029 48),Z2991⟩,⟨⟨(R Z534 u15 15),Z4054,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1404,Z2231,Z3385⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R u32 Z1618 32),(R u48 Z2446 48),Z3661⟩,⟨(R u82 Z1007 82),Z1866,(R (R Z2722 u55 55) u61 61),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,Z1905,Z2787⟩,⟨⟨(R u79 Z346 79),Z3994,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1265,Z2102,Z3111⟩,⟨⟨(R Z640 u15 15),Z4106,(R Z640 u15 15),(R Z640 u15 15)⟩,Z1452,Z2285,Z3521⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2557 18) 34),Z3726⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u82 Z1103 82),(R u98 Z1949 98),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4016,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1316 82),(R u98 Z2148 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z664,Z4126,Z664,Z664⟩,(R (R Z1499 u95 95) u125 125),(R u48 Z2331 48),Z3579⟩,⟨Z922,Z1781,Z2623,Z3773⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3929,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u119 Z1168 119),(R u119 Z2003 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z486,Z4038,Z486,Z486⟩,(R (R Z1388 u75 75) u95 95),(R Z2196 u59 59),Z3325⟩,⟨⟨Z715,Z4153,Z715,Z715⟩,Z1525,Z2375,Z3619⟩,⟨Z963,(R u98 Z1828 98),Z2681,Z3817⟩⟩,⟨⟨⟨Z316,Z3951,Z316,Z316⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2063 u112 112) u120 120),Z2997⟩,⟨⟨Z585,Z4059,Z585,Z585⟩,(R u32 Z1412 32),(R u48 Z2240 48),Z3417⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u48 Z2456 48) u64 64),Z3680⟩,⟨(R u82 Z1012 82),Z1874,(R u119 Z2729 119),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1071,(R u34 Z1916 34),(R Z2802 u120 120)⟩,⟨⟨Z377,Z3998,Z377,Z377⟩,Z1277,(R Z2111 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z648 79),Z4111,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z1470 u31 31) u61 61),(R Z2300 u61 61),Z3539⟩,⟨(R u18 (R Z900 u2 2) 18),Z1754,(R u98 (R u82 Z2583 82) 98),Z3739⟩⟩,⟨⟨⟨Z176,Z3913,Z176,Z176⟩,(R u82 Z1120 82),Z1959,Z2912⟩,⟨⟨(R u1 Z421 1),Z4022,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1325 82),(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z694,Z4131,Z694,Z694⟩,(R u32 Z1503 32),(R u48 Z2341 48),Z3591⟩,⟨Z935,Z1792,(R u119 Z2633 119),Z3787⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3934,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1184 32),(R u56 Z2014 56),Z2968⟩,⟨⟨(R Z510 u66 66),Z4043,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3333⟩,⟨⟨Z721,Z4159,Z721,Z721⟩,Z1536,(R Z2379 u112 112),Z3635⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),(R Z2696 u120 120),Z3828⟩⟩,⟨⟨⟨Z329,Z3956,Z329,Z329⟩,Z1236,Z2068,Z3015⟩,⟨⟨Z610,Z4064,Z610,Z610⟩,Z1424,Z2252,Z3456⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 (R u1 Z1666 1) 34),(R (R u48 Z2461 48) u64 64),Z3686⟩,⟨Z1027,Z1882,Z2736,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3898,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u98 Z1932 98),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z397,Z4006,Z397,Z397⟩,Z1286,(R u34 Z2119 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z653,Z4116,Z653,Z653⟩,Z1479,Z2311,Z3553⟩,⟨(R u82 Z906 82),Z1765,Z2598,Z3758⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3918,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1130,(R Z1982 u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1334 82),Z2170,(R Z3228 u125 125)⟩,⟨⟨Z701,Z4143,Z701,Z701⟩,Z1508,(R u48 Z2345 48),Z3596⟩,⟨Z940,(R u34 Z1800 34),(R u56 Z2652 56),Z3799⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3939,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u56 Z1192 56),(R u48 Z2020 48),Z2977⟩,⟨⟨Z522,Z4048,Z522,Z522⟩,(R u32 Z1399 32),Z2226,Z3341⟩,⟨⟨(R (R u79 (R Z771 u75 75) 79) u95 95),Z4166,(R (R u79 (R Z771 u75 75) 79) u95 95),(R (R u79 (R Z771 u75 75) 79) u95 95)⟩,(R Z1549 u96 96),(R u63 (R u48 Z2390 48) 63),Z3642⟩,⟨(R u18 Z985 18),Z1852,Z2707,Z3832⟩⟩,⟨⟨⟨Z333,Z3981,Z333,Z333⟩,Z1248,Z2080,Z3085⟩,⟨⟨(R Z614 u75 75),Z4088,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1436,Z2259,Z3491⟩,⟨(R u79 Z808 79),(R u34 Z1723 34),Z2512,Z3704⟩,⟨Z1039,Z1892,Z2753,Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
