import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136355146301546) (lf 155655) (lf 155655)) (lf 11879702701) (lf 66526426882073) (lf 3547567)) (node (lf 1140957193) (lf 66524279136297) (lf 128108608643239) (lf 3539315)) (node (lf 119859250946186) (lf 56630151012359) (lf 16175136944) (lf 1597468)) (node (lf 15637815465) (lf 113813078204559) (lf 8658034801) (lf 12483076154))) (node (node (lf 4765048839) (lf 92487031301390908245950482) (lf 12765570287405265141786) (lf 3211601)) (node (lf 12013756563) (lf 1414163272302936090) (lf 108807456308923179341512744) (lf 3539325)) (node (lf 811043) (lf 598087) (lf 1099011914909499570) (lf 12483584058)) (node (lf 129205167055019) (lf 50033618214931) (lf 3375377) (lf 15704342595))) (node (node (lf 5033385995) (lf 3557187605) (lf 121510666338508) (lf 3539291)) (node (lf 5838921751) (lf 12685107381) (lf 59930565173323) (lf 14362001424)) (node (lf 1368103) (lf 58829979607051) (lf 66528306077785) (lf 100067235512366)) (node (lf 15906218155) (lf 8929206034056095482002) (lf 3227941) (lf 136353267253326))) (node (node (lf 1140973575) (lf 1396146674501828630) (lf 8929260084949279064226) (lf 3359083)) (node (lf 1269787) (lf 696393) (lf 7315742765) (lf 13825064984)) (node (lf 127005338427527) (lf 6241755211) (lf 1925339) (lf 13087719478)) (node (lf 96218744414351) (lf 12617996333166656798742) (lf 3309875) (lf 15435874405)))) (node (node (node (lf 1335431) (lf 16174686383) (lf 14564384981) (lf 3260741)) (node (lf 5570207763) (lf 11511025036863824265240) (lf 127558852821158) (lf 3408249)) (node (lf 10478164998020038606868) (lf 127007486189767) (lf 63228563054643) (lf 827420)) (node (lf 32438747504683) (lf 13893157006) (lf 3227907) (lf 131953878499386))) (node (node (lf 13355835527) (lf 133602945179827) (lf 14698569931) (lf 3277139)) (node (lf 15944596496403) (lf 12685107371) (lf 132506789404873) (lf 3441023)) (node (lf 1859747) (lf 860233) (lf 66528306159669) (lf 14362001443)) (node (lf 8633913990596238000266) (lf 102158438002440724053245970) (lf 3375385) (lf 16241279043))) (node (node (lf 11476770955) (lf 12416622771) (lf 6376054863) (lf 3228003)) (node (lf 117657878806662) (lf 1548473) (lf 1630362445917274154) (lf 15704342544)) (node (lf 30239724199943) (lf 120410416455883) (lf 13872528070709319761976) (lf 113261375242286)) (node (lf 12684992653) (lf 7852499029) (lf 3309863) (lf 126458199326806))) (node (node (lf 3154239499) (lf 101717107957911) (lf 893029) (lf 3539307)) (node (lf 6107144219) (lf 1745091) (lf 132507057873101) (lf 1875992)) (node (lf 8486322021408760414342) (lf 7315496973) (lf 8657936445) (lf 12214640694)) (node (lf 96768768688270) (lf 119311441649815) (lf 3473719) (lf 16107044965)))) (node (node (node (lf 1597579) (lf 1466419) (lf 16711885013) (lf 3293511)) (node (lf 3422773267) (lf 16711622839) (lf 1908841) (lf 3539321)) (node (lf 1288081172219478030) (lf 127008023109831) (lf 1666395090623021106) (lf 16107044892)) (node (lf 58827831894059) (lf 7583948817) (lf 3350935) (lf 13826023502))) (node (node (lf 13745036271623) (lf 133603213631667) (lf 6241869909) (lf 3424599)) (node (lf 1237015) (lf 846779546229620890) (lf 136905372803273) (lf 196624)) (node (lf 1482915) (lf 15638012103) (lf 8121131061) (lf 15436374118)) (node (lf 3020251149) (lf 133605361361107) (lf 3359007) (lf 117661569302606))) (node (node (lf 11476885643) (lf 16443187381) (lf 1802456) (lf 3408231)) (node (lf 48929945346069) (lf 581699) (lf 130307900137643) (lf 229400)) (node (lf 88859811084653856798556166) (lf 129207314800843) (lf 136905574121688) (lf 15369355310)) (node (lf 25841409253391) (lf 14832836821) (lf 3408175) (lf 136353804124246))) (node (node (lf 5301985295) (lf 101167352135846) (lf 1941733) (lf 3375473)) (node (lf 6107127827) (lf 1745101) (lf 1080994218402152620) (lf 16241279000)) (node (lf 7046766631) (lf 14832738445) (lf 1711438234930479164) (lf 131953610063926)) (node (lf 26941189365777) (lf 118761685926038) (lf 3359035) (lf 16643981413)))) (node (node (node (lf 1105927) (lf 32439284424723) (lf 51133398278171) (lf 3342667)) (node (lf 14161191059) (lf 1116994424628740264) (lf 66527500755017) (lf 3391869)) (node (lf 1288081172219478030) (lf 7896134315035445444742) (lf 134706483585203) (lf 11678277678)) (node (lf 90068884532266470469812234) (lf 1728595) (lf 3547567) (lf 14631329882))) (node (node (lf 1812062219) (lf 8929061900174174208146) (lf 6241820701) (lf 3277145)) (node (lf 5838675991) (lf 4094124061) (lf 8855486620552901755048) (lf 12214255632)) (node (lf 1482925) (lf 50033081294923) (lf 136905641074869) (lf 16241279011)) (node (lf 7315365933) (lf 8929206034056162730178) (lf 3490079) (lf 126457662455886))) (node (node (lf 15944059559947) (lf 31339772796967) (lf 106994141352965631956762658) (lf 3178857)) (node (lf 10330428896601853558792) (lf 1630403) (lf 1941613) (lf 12214255640)) (node (lf 100616656707719) (lf 8634058123378647646346) (lf 1121530463204868280) (lf 133052584837166)) (node (lf 1360112928808026126) (lf 48934106587207) (lf 3522863) (lf 128657491050586))) (node (node (lf 113259295359110) (lf 1515577) (lf 1612345848116297766) (lf 3482023)) (node (lf 120409073868947) (lf 1630279) (lf 132507057856689) (lf 11677319196)) (node (lf 11879653543) (lf 5302214727) (lf 1056863) (lf 13087752250)) (node (lf 62125695688721) (lf 66526426882133) (lf 3506491) (lf 133056342933606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133057014022256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132503030849709) (lf 66526426865689) (lf 3178821)) (node (lf 3288473609) (lf 66524279136281) (lf 128108608413863) (lf 3309941)) (node (lf 51131384569883) (lf 98530627489893313900199942) (lf 132506990739632) (lf 13825064988)) (node (lf 15637881001) (lf 13893189830) (lf 3162371) (lf 15369453626))) (node (node (lf 79187223900077411688054791) (lf 92487031319405306755432466) (lf 121510733439179) (lf 3244369)) (node (lf 14161240211) (lf 1414162721943142426) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 1368227) (lf 5973286983) (lf 2007157) (lf 1597603)) (node (lf 6862972516324592599178) (lf 63227757748243) (lf 3457297) (lf 15705071722))) (node (node (lf 5033517067) (lf 4094107701) (lf 6376087639) (lf 3318163)) (node (lf 118209782145171) (lf 12685107373) (lf 59930564976683) (lf 14630469648)) (node (lf 30239724216359) (lf 99739700883462732043010058) (lf 13872528070710125199448) (lf 102266258800686)) (node (lf 12685025453) (lf 5973385299) (lf 3309861) (lf 119861129461846))) (node (node (lf 3154255887) (lf 1396146674501730326) (lf 8929278099347788546210) (lf 3391851)) (node (lf 1946378259) (lf 11953940565911115726914) (lf 7584194637) (lf 14362001432)) (node (lf 127005875298439) (lf 761933) (lf 1925307) (lf 113261912113206)) (node (lf 792729753094504590) (lf 12617996332616565440534) (lf 3359031) (lf 15436914790)))) (node (node (node (lf 1597575) (lf 16174686381) (lf 14564384969) (lf 3293509)) (node (lf 1812127763) (lf 12416639157) (lf 1044962122311188646) (lf 3424633)) (node (lf 10478164998020038606860) (lf 113812943986823) (lf 1666395641519816786) (lf 1875996)) (node (lf 58827026571307) (lf 113813011087502) (lf 3260675) (lf 133053390143546))) (node (node (lf 11208417415) (lf 102816485367955) (lf 14698569883) (lf 3342675)) (node (lf 29139004497941) (lf 12685107355) (lf 132506789404841) (lf 3473791)) (node (lf 10773348927599370633250) (lf 598025) (lf 7852679253) (lf 14362632278)) (node (lf 1417261) (lf 102158438020455122562727954) (lf 3424537) (lf 16241942642))) (node (node (lf 10403045515) (lf 12685058227) (lf 778327) (lf 3309923)) (node (lf 117659959222418) (lf 1548465) (lf 1630361895557480490) (lf 16107044880)) (node (lf 56628540203047) (lf 129206509478091) (lf 136905641238745) (lf 117659421818926)) (node (lf 15906349229) (lf 14564368595) (lf 3162411) (lf 128657222615126))) (node (node (lf 5301723147) (lf 101717107859607) (lf 958565) (lf 3260781)) (node (lf 50029725442067) (lf 1679561) (lf 132507057873069) (lf 15435874328)) (node (lf 3288670247) (lf 14832738507) (lf 8657805373) (lf 15369420854)) (node (lf 96768768655502) (lf 118211661586583) (lf 3506487) (lf 16108003440)))) (node (node (node (lf 1335443) (lf 32439284441139) (lf 16711885001) (lf 3342663)) (node (lf 5570256915) (lf 136901614297257) (lf 66528037642343) (lf 3187075)) (node (lf 157236471218198) (lf 118211393151111) (lf 16443662563) (lf 16241279004)) (node (lf 58827026554891) (lf 7583932433) (lf 3449251) (lf 14362001475))) (node (node (lf 22541666230281) (lf 133602945163411) (lf 6241869901) (lf 3473751)) (node (lf 1677910035) (lf 1548349) (lf 136905372803241) (lf 229392)) (node (lf 1417385) (lf 13490512009) (lf 112434528969722038816768052) (lf 15704809578)) (node (lf 7315234859) (lf 133605361377491) (lf 3408159) (lf 119860592590926))) (node (node (lf 13624369291) (lf 16443220149) (lf 1859683) (lf 3424615)) (node (lf 31337759301641) (lf 614467) (lf 15772442827) (lf 286744)) (node (lf 88859811120682653817520134) (lf 120410416439435) (lf 136905574121656) (lf 126455514972206)) (node (lf 1360113478899417126) (lf 16443449557) (lf 3440943) (lf 14630559834))) (node (node (lf 113811198697611) (lf 101167352135830) (lf 2007269) (lf 3408241)) (node (lf 3959644171) (lf 1876173) (lf 1067481769849749676) (lf 16643981336)) (node (lf 3825606697) (lf 15906480269) (lf 1711438234930348092) (lf 133053121708086)) (node (lf 62125695688749) (lf 118761685827734) (lf 3391803) (lf 16644874360)))) (node (node (node (lf 2617368583) (lf 63225878470707) (lf 12765570287955625001034) (lf 3457359)) (node (lf 10403111059) (lf 1531963) (lf 66527500754985) (lf 3416479)) (node (lf 319523) (lf 8486430125394151096454) (lf 16309313747) (lf 12214255651)) (node (lf 102816082665643) (lf 50033618231379) (lf 3383707) (lf 1876163))) (node (node (lf 2885804043) (lf 1482805) (lf 6241755165) (lf 3359067)) (node (lf 47832447000599) (lf 4094074909) (lf 9150634525732254580904) (lf 12482723856)) (node (lf 1876141) (lf 58829979639883) (lf 1103514964915290292) (lf 16241680498)) (node (lf 11879686315) (lf 8043744303020015894674) (lf 3522847) (lf 128656685744206))) (node (node (lf 24740957921293) (lf 31339772698647) (lf 106994141370980030466244642) (lf 3211625)) (node (lf 10330573011789929414664) (lf 1663171) (lf 7584194667) (lf 12482723864)) (node (lf 127005875314855) (lf 8634058124478159274122) (lf 1990891) (lf 136351119769646)) (node (lf 97318524510375) (lf 48934106488855) (lf 3244337) (lf 131956025983066))) (node (node (lf 113261375774858) (lf 31339772813337) (lf 1612345848116068390) (lf 3359091)) (node (lf 120409073868939) (lf 47834058006599) (lf 16175169768) (lf 12214255644)) (node (lf 12416524455) (lf 5302181903) (lf 25636634718) (lf 113262180548666)) (node (lf 62125695672337) (lf 48934106603545) (lf 3522875) (lf 136354877866086))))) (node (node (node (node (node (lf 1138823) (lf 136355548954736) (lf 1138823) (lf 1138823)) (lf 11879702697) (lf 66526426767385) (lf 3195205)) (node (lf 10035244958226898321416) (lf 66524279119897) (lf 127008828350631) (lf 3252619)) (node (lf 10478020865789331144716) (lf 98531217785703672605851654) (lf 1990771) (lf 14362001436)) (node (lf 8560118009301034123400) (lf 113813011087502) (lf 3187075) (lf 126456320278586))) (node (node (lf 10134610055) (lf 102816619602099) (lf 14832853203) (lf 3162451)) (node (lf 14161436819) (lf 103916399648939) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 1400995) (lf 7047028807) (lf 8121131123) (lf 13825064995)) (node (lf 8633913991695816810658) (lf 63228026183699) (lf 3490065) (lf 16107044931))) (node (node (lf 80396297311661228071944203) (lf 7852204085) (lf 6376087631) (lf 3514795)) (node (lf 118209782145159) (lf 103916332548268) (lf 1630362445917470794) (lf 1875984)) (node (lf 56628003282983) (lf 99740291179273090748661770) (lf 13872528070710125199416) (lf 11677491246)) (node (lf 11879686285) (lf 6241820755) (lf 3326245) (lf 14362124374))) (node (node (lf 5301739535) (lf 1396146124410372118) (lf 827491) (lf 3441003)) (node (lf 1946378251) (lf 1646787) (lf 7584194605) (lf 14630469656)) (node (lf 6715398561535624495238) (lf 630797) (lf 1794235) (lf 117659958689846)) (node (lf 96768768688294) (lf 119311441748167) (lf 3408183) (lf 15704342629)))) (node (node (node (lf 1204363) (lf 16174686377) (lf 16711885015) (lf 3342661)) (node (lf 3422740499) (lf 136901614297269) (lf 127558852591782) (lf 3449251)) (node (lf 1812127759) (lf 127008023060679) (lf 1666395641519816754) (lf 15435874332)) (node (lf 58827831877675) (lf 5302231057) (lf 3293443) (lf 136351925076026))) (node (node (lf 13355901063) (lf 133602810945683) (lf 990912328639266970) (lf 3359063)) (node (lf 46731190542357) (lf 12550824107) (lf 136904835915977) (lf 3506559)) (node (lf 1384611) (lf 7047159881) (lf 7852679221) (lf 14631067738)) (node (lf 3288703019) (lf 120410953392339) (lf 3391773) (lf 16643981379))) (node (node (lf 11476787339) (lf 16443154611) (lf 778319) (lf 3342691)) (node (lf 117659959222406) (lf 1515697) (lf 15906726091) (lf 16241278992)) (node (lf 56628003266567) (lf 113813212455051) (lf 136905641107641) (lf 119858445107246)) (node (lf 1433647) (lf 14832804051) (lf 3244331) (lf 131955757547606))) (node (node (lf 3154239495) (lf 100617327796375) (lf 1876195) (lf 3309933)) (node (lf 50031738724379) (lf 1745097) (lf 130307900154029) (lf 15704342552)) (node (lf 3825541159) (lf 15906480331) (lf 7852630109) (lf 126456051843126)) (node (lf 96218677297294) (lf 118761685926086) (lf 3522871) (lf 16241279077)))) (node (node (node (lf 1597587) (lf 63225610018867) (lf 1117012018962530504) (lf 3162443)) (node (lf 5570453523) (lf 16711622837) (lf 62129454243913) (lf 3219847)) (node (lf 157236471218190) (lf 127007486173319) (lf 16443662547) (lf 16643981340)) (node (lf 58827831861259) (lf 7583899665) (lf 3482023) (lf 14362894422))) (node (node (lf 40133852274697) (lf 6863008549520194945170) (lf 51133398229021) (lf 3490135)) (node (lf 1677910023) (lf 4094124085) (lf 132506789159081) (lf 1335312)) (node (lf 1482921) (lf 15638143177) (lf 136905641320661) (lf 16107044899)) (node (lf 4094042157) (lf 120410953375891) (lf 3440927) (lf 13825253454))) (node (node (lf 13624500363) (lf 9002857885867424759956) (lf 63229100089443) (lf 3457383)) (node (lf 48932092846103) (lf 680003) (lf 15772442795) (lf 1335320)) (node (lf 100617059377319) (lf 129206509461643) (lf 136905573990584) (lf 128654538260526)) (node (lf 1360113478899417102) (lf 16443482325) (lf 3457327) (lf 15369715802))) (node (node (lf 113811198697607) (lf 101167352037526) (lf 1892455) (lf 3441009)) (node (lf 6107127819) (lf 1876181) (lf 1974385) (lf 286748)) (node (lf 7046832169) (lf 1062970472097464460) (lf 1711438234393477180) (lf 136351656640566)) (node (lf 26941189333009) (lf 118211594469526) (lf 3440955) (lf 128658296356966)))) (node (node (node (lf 4764852231) (lf 63225610002451) (lf 12765570287955625000986) (lf 3490127)) (node (lf 12013723795) (lf 1414163272303001642) (lf 66528037642313) (lf 3441021)) (node (lf 352291) (lf 8486466154191170060422) (lf 16309313715) (lf 12215148598)) (node (lf 129204361732267) (lf 63228026200147) (lf 3424519) (lf 15435874371))) (node (node (lf 5033287691) (lf 3825639475) (lf 14832853205) (lf 3391835)) (node (lf 3691175955) (lf 4094009373) (lf 9150666052578913616040) (lf 1597456)) (node (lf 1876149) (lf 50033081278475) (lf 1117027413064843444) (lf 16643981347)) (node (lf 12684992683) (lf 8929188018558074372242) (lf 3178789) (lf 131955220676686))) (node (node (lf 11543879818) (lf 30239992635415) (lf 133606435250403) (lf 3309929)) (node (lf 10330573028832560988180) (lf 1728707) (lf 62129722712109) (lf 548888)) (node (lf 100617059360903) (lf 1679437) (lf 1990875) (lf 102266795671606)) (node (lf 97318524510351) (lf 12617996333166656897094) (lf 3162419) (lf 133055537627226))) (node (node (lf 113261375774854) (lf 66524279136309) (lf 1612345298024710182) (lf 3391859)) (node (lf 119857170497674) (lf 56630687948871) (lf 132506990739632) (lf 12482723868)) (node (lf 15637749927) (lf 52232104534087) (lf 1056889) (lf 117660227125306)) (node (lf 62125695639569) (lf 66526426882121) (lf 3326269) (lf 131957099724906))))) (node (node (node (node (node (lf 1204359) (lf 136355683172466) (lf 1204359) (lf 1204359)) (lf 132503030849705) (lf 12691900403601495457864) (lf 3227973)) (node (lf 1204243) (lf 66524279021593) (lf 127558852821190) (lf 3375481)) (node (lf 10478164980977407000588) (lf 118211393167559) (lf 64329148424243) (lf 14630469660)) (node (lf 1400875) (lf 13893189774) (lf 3195139) (lf 128655343566906))) (node (node (lf 11208351879) (lf 100617462112403) (lf 14832853195) (lf 3227987)) (node (lf 1220629) (lf 12685107379) (lf 136905372803303) (lf 3408255)) (node (lf 1466531) (lf 729161) (lf 66528306159701) (lf 13825761358)) (node (lf 8633859947400709554314) (lf 102157552558725185994768402) (lf 3424531) (lf 16107724912))) (node (node (lf 9597722763) (lf 7852171285) (lf 778331) (lf 3162467)) (node (lf 100065692762246) (lf 12685090993) (lf 1630362445917470762) (lf 15435874320)) (node (lf 56628540153895) (lf 99740291233316286277107722) (lf 13872528070710125068344) (lf 13087653934)) (node (lf 15906250925) (lf 5973385237) (lf 3211559) (lf 15369683030))) (node (node (lf 43433863553039) (lf 101717107957927) (lf 860261) (lf 3457387)) (node (lf 3959660571) (lf 1679555) (lf 110016382146554406048989228) (lf 827416)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 133056612221114) (lf 119858981978166)) (node (lf 792729753094504590) (lf 119311441748119) (lf 3424567) (lf 15705350250)))) (node (node (node (lf 1335435) (lf 1080961229026328744) (lf 136903762043081) (lf 3211591)) (node (lf 5570224147) (lf 12416639145) (lf 127008761233574) (lf 3473785)) (node (lf 157231907782670) (lf 118210990497927) (lf 1666395641519685682) (lf 15704342556)) (node (lf 32438747488267) (lf 5302198289) (lf 3326211) (lf 13825065027))) (node (node (lf 13356032135) (lf 102816619585683) (lf 1810525) (lf 3408215)) (node (lf 14228299922) (lf 12550758555) (lf 136904835915945) (lf 3539327)) (node (lf 1417379) (lf 14564270279) (lf 8121131093) (lf 15435874339)) (node (lf 4094009387) (lf 133605092925651) (lf 3522845) (lf 16644595832))) (node (node (lf 13624270987) (lf 12685090997) (lf 1810649) (lf 3359079)) (node (lf 963870385950048390) (lf 12617973936) (lf 15906726059) (lf 16643981328)) (node (lf 56628540137479) (lf 120410282221707) (lf 136904835801273) (lf 11677769774)) (node (lf 26941189349415) (lf 16443416787) (lf 3309867) (lf 133055269191766))) (node (node (lf 5301723143) (lf 828762948696850582) (lf 1908965) (lf 3285391)) (node (lf 3959644179) (lf 1876169) (lf 132507057627309) (lf 16107044888)) (node (lf 2751782921) (lf 15906611405) (lf 1711438234930479196) (lf 128655075131446)) (node (lf 1450033) (lf 972895731106496662) (lf 3211577) (lf 16242221170)))) (node (node (node (lf 873787397950750854) (lf 63225878454323) (lf 1794139) (lf 3244363)) (node (lf 82814444134824463330082835) (lf 16711622825) (lf 62129454243881) (lf 3375485)) (node (lf 157236471185422) (lf 127008023044231) (lf 16443662515) (lf 11677319203)) (node (lf 90067113590792198824411146) (lf 1513271052682756168) (lf 3514795) (lf 14630469699))) (node (node (lf 1138699) (lf 8929043885775664726162) (lf 6241869853) (lf 3539287)) (node (lf 3691192343) (lf 4094124077) (lf 136904835670185) (lf 11677319184)) (node (lf 1876137) (lf 1663051) (lf 136905641320629) (lf 16107462768)) (node (lf 7315267629) (lf 133605092909203) (lf 3473695) (lf 15369617486))) (node (node (lf 7453250302387237781643) (lf 1499191) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 48932092846101) (lf 811075) (lf 1062978719843958954) (lf 11677319192)) (node (lf 127005338443943) (lf 8634004080183119200394) (lf 136904768684216) (lf 131953073193006)) (node (lf 1360113478899384334) (lf 1761367) (lf 3506479) (lf 126458467762266))) (node (node (lf 95667109314694) (lf 100617260679318) (lf 1612345848116297798) (lf 3457393)) (node (lf 6107389979) (lf 1026937276964864194) (lf 13577380161132188991536) (lf 1335324)) (node (lf 7046897705) (lf 1695823) (lf 1711431637323710524) (lf 12482797626)) (node (lf 62125695688745) (lf 1777753) (lf 3473723) (lf 131956831289446)))) (node (node (node (lf 4764917767) (lf 92484965266054652776169490) (lf 12765570287955624935450) (lf 3178833)) (node (lf 14161207443) (lf 1414163272303001626) (lf 66528037642281) (lf 3473789)) (node (lf 417827) (lf 1646665) (lf 16309182643) (lf 12482723875)) (node (lf 102816082649227) (lf 63228026216531) (lf 3391755) (lf 15436636262))) (node (node (lf 2885902347) (lf 4094074931) (lf 14832853197) (lf 3490139)) (node (lf 3691175943) (lf 11658617006051033448476) (lf 1925227) (lf 13825064976)) (node (lf 1026919682631073954) (lf 58829174300683) (lf 2039929) (lf 16644333688)) (node (lf 11611234445) (lf 8929206032956583854226) (lf 3195173) (lf 133054732320846))) (node (node (lf 1171471) (lf 1396146674501828646) (lf 8634112179769926238370) (lf 3342697)) (node (lf 10330573028832560988168) (lf 1859779) (lf 7315742797) (lf 1597464)) (node (lf 127005875364007) (lf 630859) (lf 1990843) (lf 12214362166)) (node (lf 97318524477583) (lf 12617996333166656897046) (lf 3277107) (lf 136354072559706))) (node (node (lf 3288473615) (lf 31339772715033) (lf 128108608643271) (lf 3424627)) (node (lf 119859250946194) (lf 47834057990151) (lf 16175169712) (lf 548892)) (node (lf 12416589993) (lf 12322848423038629232654) (lf 1056881) (lf 119859250413626)) (node (lf 11215841098488869093392) (lf 48934106505241) (lf 3350935) (lf 133056611369066))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11da404c3b307d9 0x11e2405c2d105ae 0x752406c11b0242 0x1a94327480f80c6) (w 0x204635285b08c9f 0x204e329868d0ba5 0x1da40ac0f70225 0x1a342da4817809a)) (q (w 0x1a3434548198ca6 0x1a2c34686749037 0x207e0128388903b 0x16ec2a385990d21) (w 0x208e22e84869043 0x15ea412c4930a85 0x1a1a413c59b0d46 0x1a2c2a348298d4a))) (q (q (w 0x1a94351468b8b26 0x20ae32786868d47 0x20b6249882508ee 0x170a2f8c6a50be1) (w 0xb8c095860b0c86 0x20c62ca8654905f 0x20d6347883388fa 0x15ec351c6a30d0d)) (q (w 0x151241cc825106f 0x20a42f1483b8d0e 0x20a61f583828bc7 0xe0a41ec2f90705) (w 0x5f425e483f8622 0x210e02783889083 0x16ea422c04b070d 0x19142d245bb8b32)))) (q (q (q (w 0x211e356857a8b4b 0x16da424c5b90b2e 0xe22425c5d50cf2 0x213e02f884d85f2) (w 0x452428c0b104e5 0x6440ea485381ee 0x1b0418886c690ab 0x1f0c18887d690af)) (q (w 0x16f434985dc90b3 0x12ea2eec12b0442 0xe0a42dc3310906 0x94429e485d869a) (w 0x14c415a857090bf 0x127c27b48618afa 0x207427b41f783ee 0x15f426d84930a92))) (q (q (w 0x2196425811490c7 0x1222433c2490469 0x1cac00b486982be 0x166c34b486b8f2a) (w 0x186e33c861a8b37 0x179a30ec6450c39 0x166c2d845938b26 0x179e352863a8b63)) (q (w 0x16cc31dc69b0be5 0x1e64396801690db 0x21be2f386968e5b 0x1c863bc8721002d) (w 0x792354c6a90af5 0x1752438c20902be 0x3407f48738b2a 0x112c3d840ff8202))))) (q (q (q (q (w 0x20840874101889a 0x17ae2cb85ea9043 0x16d4318c68d0c61 0x18b243bc3e110eb) (w 0x164c2da462d8d4a 0x16e42f5826490f3 0x1c7400b45eb8436 0x19e4355471d8ec2)) (q (w 0x21f62bd85d510f7 0x16642ec487f83ae 0x220631b81d70bb3 0x1a62441c15f04ed) (w 0x165c2dc48858d36 0x221e100813e8b2f 0x4fa444c8770221 0xb8a395c7c70e56))) (q (q (w 0x16442e2488b8c06 0x81444345918256 0x48c09382768b8b 0x22360d081e4910f) (w 0x223e16c82dd07e9 0x1792448c209059d 0x224e14f85e58c76 0x18bc44ac69b0c79)) (q (w 0x225e43c810e8c5f 0x43a44cc3110711 0x8243ad489b8b76 0x22762bf857d100a) (w 0x1f2244fc61b0b6d 0x1bba450c7cd094e 0x49c13848a38afe 0x112c3a548a58246)))) (q (q (q (w 0xe0c0278076914f 0xb6418e48a98712 0x22b622587c69157 0x17542ca85b7022d) (w 0x22be12582708bab 0x1d2c458c877022d 0x10fc07f80569167 0x22bc2e240ff86d6)) (q (w 0x1d222e2c8a502be 0x111c3e148a5889a 0xd341c348af8896 0x112c3ca48b580e6) (w 0x22e60af81ec916f 0x22ee3fc839f0fad 0x22f616c82df091d 0x22fe27f81c103c9))) (q (q (w 0x111c3ef48c18406 0x2316249847a9187 0x1f42463c44d0f81 0x1d1c00b48c98896) (w 0x221c00b47198e32 0x1c9c00b4887911e 0x17540eb47278f22 0x67427684d69197)) (q (w 0x48c0b344ed8696 0x93428b823882cf 0x55410281ea919b 0x1e14073870c919f) (w 0x1ab632286ac91a3 0x212408b45b98b72 0x11bc239855291a7 0x235e19a850091ab)))))) (q (q (q (q (q (w 0x198233bc5950ced 0x236634386618d4a 0x152446dc4910a01 0x64415048dd8d0e) (w 0x4e414c48df8572 0xb3428048e18266 0x19fe346867e91c7 0x13fa352c6a50cf5)) (q (w 0x236c2a248e589b2 0x23a60c1850091cf 0xe22475c3130711 0xb6c1c148ed80ea) (w 0x52c3eb48ef85b2 0x198434b48f18ece 0x166e2cd867a91e7 0x1f3233dc6870a91))) (q (q (w 0x23d626c84db09fe 0xe2247bc47109e5 0x221434448f9805a 0x23f62a2856f11f7) (w 0x16f447fc6930b05 0x64c480c12b0006 0x1a6c33e49038316 0x241e0f784fe920b)) (q (w 0x1942484c4d909f5 0x15c233ec67d0d36 0xcdc262490b8566 0x16142c18002921b) (w 0x16161a983868b07 0x1942345c68b0d39 0x2214339490f8c76 0x244610485008ce7)))) (q (q (q (w 0x143a489c02f0711 0x179413249158a4a 0x178c2a445e5853a 0x6ec0d445e384c6) (w 0x246634d85d0922f 0xb1416745f38be6 0x4d448ec20d1237 0x6443ad491f8266)) (q (w 0x86c15149218f1a 0x24960a581d89247 0x15ca2ccc5990bf5 0xae438345fb8a4a) (w 0x24a615c8572924f 0x1182495c14b08f9 0x1a5a230c12908da 0x16542f4492d8be2))) (q (q (w 0x17a6249867a8b2b 0x144233dc4930a91 0xc1c1c1492f8436 0x2dc44b82609263) (w 0x19e433349338506 0x7a249ac5f70ccf 0x7a249bc1bd0386 0x165432a493982f2)) (q (w 0x11f448789228b2b 0x243e22a814b0322 0x1322491c21b053d 0x24d4150493b8322) (w 0x1a6c331493d8992 0xa8449a84c6927f 0x250614782ce926b 0x198a4a1c5990539))))) (q (q (q (q (w 0x1a4c31246639232 0x185634986148c4b 0x61619983310309 0x15d2199c5790cf5) (w 0x844139467b89b6 0xc1c20482f69233 0xfca4a2c3f507e2 0x11424a3c40b060e)) (q (w 0xbdc4a4c3cb079a 0x194a4a5c947128a 0x10fc22846538d1a 0x10fc17b494d85ee) (w 0x25461e882f6929f 0x13ec27f81810975 0x102420582f692a7 0x255e18983f492ab))) (q (q (w 0xfba4acc41305ed 0x84413b43ef92aa 0xdac21183ee92b7 0x25761e682f687df) (w 0x15442ab82510a75 0x258621e894e92bf 0x98a4b1c4010a8d 0x12e22cac47b0b2a)) (q (w 0x25962a885550306 0x59a4b3c6670991 0x25a613b827302f6 0x1b5636f86d5002d) (w 0xb8c00188ff0c05 0x2a401a80310c07 0x23fe06e80df015a 0x86610982191201)))) (q (q (q (w 0x5a4b5c2530a79 0x11cc4af412d825a 0x64449a496d8aa2 0x1f0c076870492df) (w 0x1d2c221874c92e3 0x6160c2831c92e7 0x15e426d84370ae9 0x117e236845e92eb)) (q (w 0x15524bbc3510705 0x1ae24bcc5510306 0x25f63a0897b80c6 0x25fe22580b90225) (w 0x11824c0c2b90541 0x1a6c2d94983890a 0x15ec3518546930b 0x1a9a4c3c5250d47))) (q (q (w 0x15ec20d8989912a 0xce419e86029317 0x263e43682a0931b 0xfc24c8c0e712fe) (w 0x21e408b4993881a 0xdbc279499584c2 0x265e10684fc89e7 0x14024ccc4db0989)) (q (w 0x261431e499b894e 0x3dc20f88150c7b 0xe841cd8602930b 0x256620889588737) (w 0x267619d80e9083d 0x140427d81c709e5 0x15842ad83be933f 0x268e07381129343))))))) (q (q (q (q (q (q (w 0x7b24d2c31107e9 0x9c45449399272 0x14c42249a78712 0x15ec2dc8114908b) (w 0x26a642481128b73 0x234a43cc87904c1 0x21dc08949ab80ca 0x56c255848890ef)) (q (w 0x15ec3568634935b 0x15ea4d7c3e10d5b 0x1a6434d89b18d4e 0x1a9a4dac56f1367) (w 0xb8a34cc6990d36 0x3044d7460d8c1a 0x15ec43d86548d4f 0x18d243dc4770cab))) (q (q (w 0x1a642ba46358c8a 0xf5422846998af6 0x1aba4dbc3d3135f 0x15ec15189b98b32) (w 0x17b630085ec9377 0x26f61f6802d07e1 0x26fe1c380290705 0x11424e0c2b9053d)) (q (w 0x17b413249c387ee 0x26f418d83ec938b 0x27261fb83ec938f 0xc761c189bf0639) (w 0x11424e5c40d12c9 0xfc43a549cd881a 0x9cc0158166939f 0x30408949d184e2)))) (q (q (q (w 0x27561b7845093a7 0x11da4ebc3910d6d 0x18c41ef49d98926 0x277604f827293b7) (w 0xb8a4efc15b0911 0xbc18c46078c0e 0x123a4f0c4870912 0x21042474315862a)) (q (w 0x129c2a84841890e 0x1d0414186d693c7 0x279e19b831c93cb 0xa8a4f4c29104e9) (w 0x5f425c49eb81ee 0x27be07b841e93db 0x15ea305c60b05c5 0x5c425246ab8d56))) (q (q (w 0x271a0b8c47708fa 0x191431f49f1881a 0x19164dc857a8c7f 0x26e63a988390ead) (w 0xa7a4f9c409138d 0xacc16749f58c8a 0x15ec4c4841c93ef 0x27e60c389809313)) (q (w 0x13ea4fdc31107d9 0x19408a49fd894e 0x2806148855493ff 0x260a230c2df08c1) (w 0x4a422f498385b2 0x8e6093823888bf 0xeea0b2c12302c9 0x11cc29d43bb85ba))))) (q (q (q (q (w 0x118e09484628a77 0x8da18cc2d90631 0xb741df4237824e 0x68e09281a2877f) (w 0x6a20d2c1250349 0x4940d341a9824a 0xee616e83b8834f 0xf021dec2dd0779)) (q (w 0x48c0b443c185ba 0x216e237885a82d3 0x8d218dc2d90635 0x11cc42f4235824e) (w 0x14f6239853c90bf 0xd5a1acc2db06b1 0xb6c1ad435785b6 0x12e623784b886b7))) (q (q (w 0x13c225ec46f0979 0x11bc25d44f188e2 0x219e09388668977 0x245a466c1271199) (w 0xf544b54917824a 0x268616e89a092d7 0x1282412c5811049 0xb4c1a344a188ce)) (q (w 0xd161698344868f 0x6621a1c2d30685 0x119c2514199823a 0x129623384a48947) (w 0x88a299c46b0a65 0x47c1104223823e 0x87e08f821e8443 0xeaa273c46909cd)))) (q (q (q (w 0xb541d343ab85aa 0xea616a83a8874f 0x54a0cbc11d032d 0x46c0a841538236) (w 0xc16168830482a3 0x1162181c2d10605 0x48422b44598242 0x116e090845a88af)) (q (w 0x7da40ac4471029 0x160441641f78b02 0x177608f85dc905b 0x612163c2c70b89) (w 0x223c4a2418585b2 0x240e08e89028b8b 0xfba4a2c2d31319 0xb541cd43ef85b6))) (q (q (w 0x252e447894a8737 0xa459c8a71165 0x163c001458d8b1a 0x161e2c380028b1f) (w 0xa2c4c5890005 0x167401140038b16 0x1162cf80448047 0x4aa04bc5a7012d)) (q (w 0x16fc095458b8b7a 0x167e2e0812a8b3b 0xb8a095c5c30255 0x182417145a78c0a) (w 0x15ee357857a85c7 0x1122d6c69b0b59 0x1a342d540458d36 0x8e34680228b57)))))) (q (q (q (q (q (w 0x168a04bc68d012d 0x18042d745a38cf2 0x16f634986468b5f 0x161a2dfc6930b95) (w 0x1a542ce45878d2a 0x169e34a85a68b3b 0x189a2e0c6850c91 0x1a142c445c38d0a)) (q (w 0x167e342859e8b13 0x19aa2e5c6850c0d 0x19bc00146018cde 0xb8e33782e28007) (w 0x1632302c6430c21 0x190c305458d8c86 0x17f62ff85fc8c0f 0x5a2c7c5ff0b1d))) (q (q (w 0x4c400b41238246 0x4a609480168263 0x5a092c125002d 0x4bc00b4127824e) (w 0x17fe3988016825f 0x5a304c73b002d 0x1bdc00b460b8e6e 0x189e39f80168c23)) (q (w 0x5a321c733002d 0x2409f40178d6a 0x3e007813e8013 0x4fa009c013027d) (w 0xb5c22c413f8e46 0x115e16b845688b3 0x116222dc2d708b5 0x119422b445988ca)))) (q (q (q (w 0x116e232845a88af 0x118a323c2df08bd 0x5f442d446388da 0x19ae239896a8c93) (w 0x4fa094c2df0251 0x1e7c2ff413f8f36 0x18263d586088bff 0x1842305c7a70c15)) (q (w 0x1ebc31346118e02 0x190e3d186428c4f 0x274a00bc6bd002d 0x111c4c2466f8896) (w 0x3fe1b880fe8cf3 0x181a1b8c44b0d4d 0x4a1fcc3fd07f2 0xdac22843fd84aa))) (q (q (w 0xf8c086837e8d0b 0x2254318861b0842 0x1a364d886a90d56 0x27d2349c63b053d) (w 0x1a5637c80ed0572 0x1b5c37c80ed12fd 0x4cc25d85008d37 0x254c353c8f7038e)) (q (w 0x211c2cb869a8d5f 0x1d2c4b987430e9a 0x1ad607689c08d37 0x15d43ab84d912a5) (w 0x17c44d8869712ea 0x3b415c829f0c76 0x11443a8842f0df2 0x1af6108855b0eaa))))) (q (q (q (q (w 0x155437bc26910cd 0x10241f8809d0d7a 0x1d343a882f70d36 0x117c2af87430a42) (w 0x98234dc55b0e8e 0x2ec07682b91126 0x2741f8874b0df2 0x9e43a088670dae)) (q (w 0x1d6c20885550522 0x8443a1869b0afa 0xbdc22f85210abe 0x156c3a687470ea2) (w 0x1d1c3a882f7136e 0x1d1c3a882f71292 0x24093469b8aba 0x111c34a46bd801e))) (q (q (w 0x14842af82110e86 0x156c3a6874708be 0x1c8e223874c8e03 0xcdc19d83850e91) (w 0x3dc08a842100be 0x107407686f88e63 0xbe43984733885e 0x1cde1fb874b07ba)) (q (w 0x114439b83e50e61 0x165c31a863f0e66 0xe642ad8755108e 0x1c042af8743088e) (w 0xb3427f47018e9a 0x1554228873186de 0x1cde3a889650e67 0x262a39dc8951361)))) (q (q (q (w 0xdbc27f473f8676 0x1ad4436897e8f37 0x1d2c36b86f901da 0x1d5c3ad8733081a) (w 0x8443a1857f0afa 0x1d6a399c5210abe 0x1a6c380857d0e6e 0x19e419d87488e6f)) (q (w 0x1be445484370172 0x1c455855f0e86 0x10343a583bb0dae 0x1ccc2be875b0e6e) (w 0xbc43a3845f0e02 0x156c3aa874d0d36 0x1c06193882e88bf 0x150c1e381b102e6))) (q (q (w 0x42c15084f70a8a 0x166433b881b0212 0x1a8434f869d0b5e 0x3b424984db0ae6) (w 0x267c37c87570572 0x1d143a78751085e 0x11443aa835d0e2e 0x1d0c09a823b0976)) (q (w 0xbc43a9855f0a7a 0x1d6c291855b0d36 0x1d3422389b8878f 0x126c417473387ee) (w 0xadc21887378932 0x1a1c2b8856f0a86 0x111c4d88827110a 0x8ec399895309b2)))))))) (q (q (q (q (q (q (q (w 0xfdc2af853d0e86 0x1d3c3a8875b078e 0xbc43a987170e8a 0x148c3a6869b06ba) (w 0x111c41343c788be 0x1be415c85730d2e 0x148c228874d085e 0x1a6e2af874308be)) (q (w 0x1a5c37c84371251 0x1a6c2068973104e 0x1d341e3855f0e86 0x25a21e3c45f0a46) (w 0x9ca34dc007013e 0x15f43ad471787ce 0x25fc05889ce8e67 0x15da3a7c5791346))) (q (q (w 0x2214150841f0986 0x1b5a3cfc63b112a 0x1e7c2d9844f0e9e 0x10bc37c80ed0572) (w 0x1d0c2bc85230eaa 0xae43cf85b28e9f 0x1be407b897f086e 0x1d3c4e6874b0dae)) (q (w 0x1d54399855f0e86 0x1d3e2bc85230ab6 0x178242dc63d0229 0x14543a748938b1a) (w 0x15743a6845f078e 0x117e1a4831c878f 0x19ba349c6930b65 0x227c08a474f81d2)))) (q (q (q (w 0x194074889f86fe 0xd62494c6b70df2 0xe241c1896b809e 0x26164fd874892eb) (w 0x13ec28081c711ed 0xec41d789729317 0x3b439d841e8763 0xcec3a1842f0df2)) (q (w 0x15d4437841e931b 0x26de15c843701da 0x1b5c21b80b90cf1 0x14d44f149c18df2) (w 0x274e4e0874a939f 0xcec4c684510812 0xbdc2ad87550e92 0x157c3a187470ea2))) (q (q (w 0x1a624c6c55d0e9a 0xae434cc75709b6 0x8444fa4a038eaa 0xe0c4c5847f0a42) (w 0xf5421783371406 0x1be407682b9079a 0xf344fd874b1382 0x25fc2d885749407)) (q (w 0x1b5c15c843701da 0x280c22845b18df2 0x1d5c26d85b09407 0x157c3a1855b0eaa) (w 0x2792502c55d0e9a 0x1524240827904e2 0x209c10886870a42 0x1d342af87430d2a))))) (q (q (q (q (w 0x28144c584910aba 0x25641e9874b0eb6 0x280c1fb84090796 0xbdc1e3855b131a) (w 0x157c3a187470ea2 0x261234ac55d0e9a 0xec44b984450812 0xf1c2ae874d0d2a)) (q (w 0xec63a3875105ee 0xeea34ac4371339 0x19cc2b84973813e 0xcec41f87488ce7) (w 0x2438c4985866e 0x123238cc00f0026 0x25fa4c6c4910282 0x1b5c37c89e581d2))) (q (q (w 0x1a6634c87549407 0x1d2c2d884c31321 0x16c636b82b9130a 0x20fc2dd89ff0e91) (w 0x270420f874b0c82 0x1be407686b70b62 0xec41e3842f06d6 0x157c3a1855b0eaa)) (q (w 0x1d544c284148b63 0xec417883c70ab6 0x24621d8c5b108a2 0x1d0427f829f059a) (w 0x2c405b87570b32 0x19e426c84db0c82 0x10dc15c89b7083e 0xec436b86f901ee)))) (q (q (q (w 0x157c3a1855b0eaa 0x16c6253899e8763 0x10bc37c82b90d32 0x2e445949c18ea2) (w 0xfdc36b805f0e96 0xe0c17c89c108a2 0xcec4c28749070e 0x26da4c2c755066e)) (q (w 0x16c437c875709b6 0x274a4dbc7550ea2 0xec44c289b7139a 0xf1c2ad855f0e86) (w 0x16d420089da8763 0x26de13c89f6930b 0xec61d8855d0e99 0x25fa4e0c17904e1))) (q (q (w 0xedc1fa49d39092 0x27de18b83f493b7 0xec61d8855d0e45 0x1d5c2be85b10eb5) (w 0xf1c2ad87510afe 0x148c3cf4a058762 0x10dc15c85530b66 0x1be41668a0301ee)) (q (w 0x129c20685010e96 0x15fc2be87570eb6 0x157422887430e9a 0xec42bc8a050abe) (w 0xec62ad8755078e 0x2512502c8850ae5 0x21bc20e4945874a 0x107431783de90df)))))) (q (q (q (q (q (w 0x18be1cf84010172 0x1d4414a82970e31 0x25fc31e841c940f 0x15ca504c6d701d2) (w 0x21be15c80ed10de 0x282e3aa85630e85 0x1d0c15c8a051361 0x283626d89b4940b)) (q (w 0x15bc15c84db1415 0x14943ab89b30ae6 0x10bc1d887590eb6 0x10f43a686f9088e) (w 0x282e3a3875105ee 0x19fc26c869d0add 0x1d5422a850b12a6 0xe7c43787430ac6))) (q (q (w 0x1d643ad85250ea2 0x12ea507c7530762 0x254c4c584f30266 0x158c40a87429423) (w 0x15bc35085bb1422 0x1714058895309b2 0x10bc507874b138e 0x1d3437c83cd07a2)) (q (w 0x1d643ad8525087a 0x1d1c3a882f70762 0x13042b74a0f9416 0x1a94442841b0a16) (w 0x149434386890bce 0x150c20086d69423 0x1d544c584911422 0xe7c43787430ac6)))) (q (q (q (w 0x1d3437c842f0e96 0x1d643ad8525087a 0x1d1c3a882f70762 0x14945024a0b9416) (w 0x26c444a8694940b 0x1d2450285630eaa 0x10bc5078a0b13f6 0x1d3437c83cd07a2)) (q (w 0xec43ac875b087a 0x111c3a3875105ee 0x1d4417b843d0e9a 0x10bc5044a058e8e) (w 0x1d343a5839f0df2 0xbdc1d88759087a 0x1072505c7470ea2 0x283e2b986b50a0e))) (q (q (w 0x26c434b863b112a 0x284607682b9104e 0x275c3a44a138e86 0x1d5c4b289fb13af) (w 0x13ac27f4a158ea2 0x286650382cd142f 0x28643aa845510f5 0xbe450a89e30ea6)) (q (w 0x1d641e68a0b07da 0x154424885550762 0xbdc1e883d5140a 0x159a43dc7470ea2) (w 0x111c43d4a058562 0x1d4417b843d0e9a 0x282e228887b8e8e 0x1d4a50ac279059d))))) (q (q (q (q (w 0x2e44c24a1b93c2 0x261636b839f1406 0x214250ec0270245 0x148c28548518422) (w 0x181c3364a1f88a6 0x1942dc466d89ce 0x288e37c80e91443 0xf7426286670c65)) (q (w 0xe7c19d82fd08aa 0x209446c89988c67 0x222246cc52508aa 0xf82444c2fd00ca) (w 0x1024453484f909e 0x1be407389fe944b 0x10dc4374a278d6e 0x1394271882e90df))) (q (q (w 0x28ae07389d29453 0x1d342b287430df2 0x10243a586d7130a 0x1d1c3a882f71416) (w 0x26161d887590eb6 0xbdc4c28a2508a1 0x21ee43d87470ea2 0x261637c84371411)) (q (w 0xfc2512c0b911a5 0x3b45074a2d8732 0x10445054a0f886e 0x1d1c3a882f710f6) (w 0x3a421b841c90f7 0x1a6e052869a9417 0xfd2517c2f907e9 0x1d4438c4a318052)))) (q (q (q (w 0x28ce26d856e8e33 0xfcc1f6809f077d 0x28de2488908946b 0xd5a51cc463090d) (w 0x3144fb435786da 0x28ee058811293ef 0xd861b383610989 0x122251ec5251465)) (q (w 0xfca51fc48f0662 0xc3c17b4a41862e 0x291605082729487 0x289a523c3351315) (w 0x15943a1857b0b76 0x292617e83dc944f 0x292e176830d1469 0x262a526c40b08a1))) (q (q (w 0x28b2254c2eb0952 0xe642874a2d8162 0x29462b28742949f 0x1adc5138a230e99) (w 0x289e1088a4e9447 0x9c2527c4570a15 0xa441674a538462 0x121c017816494ab)) (q (w 0x92411c4a578912 0x13ea52cc27704ea 0x12c417b4a5b89d2 0x297e256848694bb) (w 0x2986243832f13c1 0x257a531c24d0a75 0x129c4f18a6587aa 0xbb4258895e94cf))))))) (q (q (q (q (q (q (w 0x29ae29d855494d3 0x65a536c58f0c31 0x142a2dfc58b0b7e 0x9da537c6a90cfe) (w 0x124423d4a71845e 0x29d6146855494e7 0x26a253bc2530a75 0x10bc2284a7981c2)) (q (w 0xbb4178887a94f7 0x29fe1b589cc94fb 0x2a0625c81350a75 0xbe417e8a350e95) (w 0x25161ce89449507 0x1ab4524c39f1491 0x29d629b8a748d5b 0xfd2542c0b70225))) (q (q (w 0xb0c1674a878162 0x2a2e11889d09513 0xe0a281c2cd0a05 0xcdc41e4a8d8696) (w 0x283e15c8a0e907b 0x121a547c3370705 0xcbc18e4a918622 0x17c08a4a938706)) (q (w 0x2a5e22a8476952b 0xe0c41f82f90ea6 0x2a6e29c85549533 0x2a761058a070e32) (w 0x207e189881f07e5 0x2a7e25984a702cd 0x28d254ac0e11529 0xfd2550c2ed060e)))) (q (q (q (w 0x169c3074aa38732 0x126c0a38478954b 0x2a9e06081168937 0x592554c2f908ed) (w 0x1a0c2994aab804e 0xdac4a845338c0e 0x26364c685488d07 0xe1a556c3310705)) (q (w 0x30c1f84aaf86aa 0xdb427d4ab1876e 0x2ad61f283829567 0x262a55bc2690a41) (w 0x219a55cc2f70962 0x1554290855f013a 0x25ac1c44abb87e2 0x98a4b5c311107e))) (q (q (w 0xc1c4ba498d931a 0x1a9a55fc2eb157b 0x1dc1c346a786da 0x2b0e07b841c9583) (w 0x254a559cab31315 0xcdc1c546a78d4e 0x25d4198898a958b 0x2b1e175855d0ab6)) (q (w 0x15224aec36b12b9 0x177c10f4ac9906e 0x2b36248898a9597 0x2b3e1fa83810859) (w 0x26a2568c32908ed 0x58c18a4ad38162 0x2b5e1e583be95ab 0xc441f9809f13f5))))) (q (q (q (q (w 0x28c04d89a495b3 0x121c19a884095b7 0x297e1848a5e95bb 0xe2256fc17902c9) (w 0xe7c1ef4ae18616 0x2b961cf83dc95c7 0x28de23b8a370989 0x26e2573ca250e95)) (q (w 0xedc1f64ae98a4a 0xbe44594aeb860e 0xd243a583830172 0x1d443a38959081a) (w 0x209c2f44aed87ee 0xe0c1a584628bd3 0x2ba2577c2eb1082 0x1034188875b12a6))) (q (q (w 0xfdc3a88a230e92 0x26e41888aee95d3 0x1d1c3a88a230e92 0x269c2474aef8eb6) (w 0xd2c353846315e3 0x13644da4af38706 0x14945778af315d2 0x103420589550eb6)) (q (w 0x1d1c3a88a230e92 0x1be43a684370a0a 0xe7c5044ae987ee 0x10dc5748a098e96) (w 0x257a574c6f90e9a 0x28f454c875b0922 0x194c44285630eaa 0x284435489b10e86)))) (q (q (q (w 0x1be43a684370eae 0x1144220836b0a0a 0x1d243a88a7d15d2 0x158c5094a119446) (w 0x195454c4a13886e 0x13ec2488a130eaa 0x27543a686f91422 0x2ba4228844106d6)) (q (w 0x2824511874914fa 0x195637c874d086e 0xf9421688491529 0x10fc1a48383070e) (w 0x1d44511874912aa 0x109c1c148498e8e 0xe1c02f8aec9423 0x2564509c3490dae))) (q (q (w 0x1d445118749152b 0xbac20a4a998e8e 0xd4451c4ae994fa 0x21ec19a832f0706) (w 0x1d6c29289b915d2 0x1d1c51187491532 0x195442483f70a0a 0xcbc4bb898a9373)) (q (w 0x105251cc87b066a 0x26e451c82eb1426 0x288c3a48a7d1092 0x2c446948498caa) (w 0xe0c1f7805f1373 0x288c3a483070712 0xfbe21f887b0ea2 0x158434c82b914a1)))))) (q (q (q (q (q (w 0x2124228842f0df2 0xc2450846998caa 0x14143a88a689423 0x142c1ec85429427) (w 0x194c33f881b08ee 0x1d4c24884550d52 0x15843aa84a9133e 0x1d2c509875b0a4a)) (q (w 0x10fc43d869907de 0x1d4432a884908a2 0xe2402f8ae687df 0x1144205832f0dae) (w 0x288c3a48a7d0882 0xfbc3ac83b105d6 0xfbe1f787590aba 0x9c232ac30707d9))) (q (q (w 0x16ec50146998422 0x10343a58a490c6e 0xf1c3ac875307ee 0x15f43ad84b1094e) (w 0x21261f7857f0eae 0x135c31d89f90e85 0x27fc3aa85b30ac6 0xdac49480e90676)) (q (w 0x2a7454182f70df2 0x13fc35b884908a2 0x1d243a687510e8e 0xf1c23087530966) (w 0x15f43ad84a70962 0x1d0e1f7857f0eae 0x1be41e689f11411 0x11444ea842f05ee)))) (q (q (q (w 0xf1c3ac87431092 0x1d443a384a70962 0x15fc3ab87490e9a 0x1d0e1f7857d0eb6) (w 0x1d5423186331435 0x14dc52d874b0eb2 0xfdc2098959081a 0x281c38c85570aa6)) (q (w 0x140426c820b041a 0x1d443a3874309f6 0x15fc3ab87490e9a 0x18ce1f7857d0eb6) (w 0x1a523a1c0b71329 0x1664150484990b6 0x1d2c1cf898490b7 0x104c1d88759081a))) (q (q (w 0x24a61f7857d0eb6 0x26161b789fd1525 0x2812494c9290e99 0x205c03b84d7108a) (w 0xdac12689bf070e 0xb3422087190aaa 0x13fc1658a9d0416 0x11dc40c81128e33)) (q (w 0x1d0422a82f9016e 0x2864148875512ea 0x275422083d50aaa 0xf1c23087590e32) (w 0x129c25884b30ea6 0x11442be875b0922 0x1be43a680e90dae 0x18cc2bf87571252))))) (q (q (q (q (w 0xb342ab43c787de 0x15f43ad83c70a02 0xfbc2bf87571252 0x18ce1888af0878f) (w 0x1d4c37cc4a7090d 0x2e445982f905fa 0x1b5c23186b700ca 0x10341d8874b0ac2)) (q (w 0x15f43ab875b0826 0x1d241fb87470afe 0x2a5238cc3c707de 0x1c641e387510e8e) (w 0x257a38cc3ef0e66 0x1d6c25887338aba 0xbdc2bf857d0eae 0x1d1c228843d087e))) (q (q (w 0x1c641e383ef0ea2 0xfbe14b8556878f 0x17238cc3d514ed 0xf4c29d4047808e) (w 0x10723a4c5530e8f 0xa9c138475181da 0xac04f81228ea7 0x22ce1c886b88eab)) (q (w 0x7a2494c2b90ae9 0x127c51449f9830e 0x3cc2c74a03893a 0x3d42c64a0581de) (w 0x3c38e4a0781e2 0x142a504c76b0026 0x77c56f4a138a4a 0x245044a19804e)))) (q (q (q (w 0x286e10181e89413 0xeea511c0730715 0x5a40f64a398796 0xf444a74a499272) (w 0x7ac48b81ec87a3 0x22c605c88b0922f 0x12224a7ca5b12b1 0x133c27f4a5182ae)) (q (w 0x25ce1e5897294fb 0x11ea504c76b1411 0x5a2415c5491056 0x55c0f24a8382fa) (w 0xb0c1608a08952b 0x2a7607688de9533 0x1a2a56fc8b30ee1 0x111c08a468b84f2))) (q (q (w 0xae44b74ae781d2 0x237c496867a92df 0x5040eb492d8572 0x291e52386a695d3) (w 0x10b2532ca650aa1 0x2a044b24aed908a 0x19f42854a8192be 0x2ba62ec8ae88cfb)) (q (w 0xfca577c24d046d 0x178a578c3ed0eaa 0x121c24784910282 0x2bce10184fe8bc7) (w 0x13dc23c81cf098d 0x15e433b88310cce 0x2bd656b83f2839f 0x15c257bc09d024d))))))))) (q (q (q (q (q (q (q (q (w 0xcbc18d4af989c2 0xed457dc3f507e2 0x2bfe253891095fb 0x7b2580c15f04e9) (w 0x2922581c1250246 0xe241c3831100aa 0x123c0be8164960b 0x17cc1504b07890e)) (q (w 0x255c1e583f29613 0x17cc14e4b0b8626 0x198c26445f383aa 0x2c36188848e8cc7) (w 0x9ca583c311160d 0x59c09a817b0472 0x2bd41fa4b0f94b2 0x5340a2890095eb))) (q (q (w 0x2c4e22a850a9623 0x2a0258ac1f90d75 0x19cc27b4b17860e 0x155c2aa84910a46) (w 0x2c6646a87f28ce7 0x2a961688aa50605 0x74a58dc9050a1d 0x86c12f4b1d8bb2)) (q (w 0x11bc54887e2963f 0xf941c44b2188da 0xb5c23289009647 0x29b65368342964b) (w 0xfca593c20b1511 0x1552594c3350662 0x9c52c4b2b8592 0xa42474b2d961e)))) (q (q (q (w 0x50434c4b2f804e 0x16640e9829d0d33 0x23ec2b84b318bb2 0x262c198838891f7) (w 0x2cd625384889667 0xad610982b50539 0x2cde2d38621072d 0xd624adc14112b5)) (q (w 0xcc44554b3986d6 0x2cf626d85709677 0x240259fc32f1155 0x4225a0c05900b6) (w 0x1432075c0eb0152 0xe4435d4b4388aa 0x1c403186be968b 0x2d2645283c6968f))) (q (q (w 0x7625a5c40d0201 0x1c44694b4d90fa 0x2d460a5887e969f 0x2d4e3bd80e70e05) (w 0x2d563c480e70e21 0xdfa4cac0c11329 0x2d5e3de87f705fa 0x173a4a1c9430af5)) (q (w 0x18225acc1970b1a 0x18263f7800f0012 0x2d6e10282010011 0x2d7610282010d79) (w 0x1e0c00780090e41 0x49409181e48e43 0x2d7e09f800f0012 0x7a40f2804b1439))))) (q (q (q (q (w 0x1c860098720943b 0x2d86158855f046d 0x15125afc01316bd 0xaa40f24b6391f6) (w 0x2d9e0e084fe96cb 0xc62437c52510dd 0x11742474b69947e 0x5fc0bd81e496d7)) (q (w 0xeee1f983ba96db 0x1dea5b7cb290975 0x193422c4b718722 0xc44804b738b22) (w 0xa5414b800896eb 0x2de61b6895496ef 0x1ffa5bdc5250f7d 0x14943664b7d8a4a))) (q (q (w 0x2bd62af8af496ff 0x2d825c0c563034d 0x1db25c1c2b1013a 0xce41cd4b8588aa) (w 0x8ac1584339867a 0x80410280130582 0xbb42204b8783ba 0x15943b34b8985d6)) (q (w 0xfc44de80c69717 0x2cbc0b081ea971b 0x157c2318488971f 0xac0f54b918ac6) (w 0x156c2304b93804a 0xcd44f64b9589ae 0x155a5cbc5530aaa 0x14ec1e982ed13da)))) (q (q (q (w 0xd8c38043d3972e 0x15bc0da81730486 0x1c062bf84f70ae2 0x6a25ccc1db04e1) (w 0x4cc5b681eb009a 0x13da0bdc17f02f6 0xfd40804b9b8926 0x2e7e25384fc973b)) (q (w 0x14025d0c4b30a01 0xcec20f4ba3840e 0x1cc03a8af6974b 0x2e9e0f5827104ea) (w 0x11da5d4cb8908a1 0x1c18d467d8cfa 0x131a5d5c3bf146a 0xcbc4114bad8322))) (q (q (w 0x12bc2444823866a 0x27c1398a82895f 0xcc4174baf800e 0xa445444bb1806a) (w 0x22ac1b589749767 0xa441384bb5863a 0x115441986aa976f 0x1e3420086da9067)) (q (w 0x2eee0178af09773 0x155a5dec1cb09fd 0x29411c4bbf8522 0x9c228cc24d0a32) (w 0x14641394bc1849a 0x14661488a0107e2 0x15c25e1c88710d5 0xd3c2164bc58b36)))))) (q (q (q (q (q (w 0x5740644bc7887e 0xfb419889c69793 0x13fc0e58b5e9797 0x2f3e02681e4979b) (w 0x8e25e8cbbd0589 0x2f4e13a8271013a 0x7aa582c0731609 0x1d4c5e94bcf979e)) (q (w 0x6040be81ea8ea7 0x2f5e59d838897ab 0xe1a599c2eb1665 0x155a5ecc2eb06b2) (w 0x26125edc3ed0662 0x82c50449858d06 0x1c43b14bdd841a 0x844291825497bf))) (q (q (w 0xa7c2b980a717c3 0x16b431d88850212 0xb7c2314be38572 0x1d5616e875488c7) (w 0x13ca4b9c3e712e5 0x11bc4f644f388e2 0x1a0e16d868293db 0x27ba4aec2dd12b9)) (q (w 0x4c35e49ef888e 0x17ee2be85fa8d7b 0x2b8a33dc57f0cf5 0x11144ce4ae38886) (w 0x282e2238a0a933b 0x1a524ffc44d13fd 0x111c4294695888a 0xbbe1778a6890a7)))) (q (q (q (w 0x2c92534c44b154d 0x103c5ed4aa78242 0x18be221862e964b 0x1ab2299c46b0a65) (w 0x1458246ad888a 0x24b62bf892c960b 0x2e5a5acc11d16b1 0x160441c4b9791aa)) (q (w 0x261e2be89869073 0x28a222fc2eb08bd 0x119c5014a2988d2 0x2c4608d8b109407) (w 0x22c239bc4670e6d 0x112444448b18896 0x1a36226868c8893 0x1f2339c57f0ce5))) (q (q (w 0x33203dc07b000a 0x1af203ec0cb000e 0x110c57240cb827e 0x103e2078aa0819b) (w 0x28f2221c56515e9 0x111439f46bd8b02 0x1c863c187208e7f 0x2962444c0251461)) (q (w 0x115423c4a3182ba 0x2b961a88386947b 0x2bd601784831505 0x7945e781c10351) (w 0x2f9614582ce97b7 0x28025f3cb3b0705 0x25dc5d44be992b2 0x2fb6064827297d7))))) (q (q (q (q (w 0x11ea5f7c2eb11ed 0x1c0b34bf185fa 0x92c3a98bf38472 0x11bc23884fc97eb) (w 0x2fe65ed84fe97ef 0x12ea5fdc02504e9 0x57c5cb4bef97de 0x2ffe5ec88aa97fb)) (q (w 0x9d2600c055070d 0x14450e4c0397fa 0x301e26a8462980b 0x12f62448a3f0979) (w 0x28fe3e083910d9d 0x30262ce85ef0511 0x9ca605c4370cf5 0x17ea606c553049a))) (q (q (w 0x124c4034c0f8572 0x4c5814c118ff2 0x81409f8b5b001e 0x4c2ff4c138402) (w 0x8141008b5b001e 0x3c009862696b7 0xa4460ac7f30012 0x305e0bf82010516)) (q (w 0x191a5b4cb69091d 0x14943e74c198ab6 0x307619d84ca9837 0x3f25b2cb651121) (w 0x5541384c1f8136 0x308e15988909843 0x309616182c116bd 0xe0c613c42708a1)))) (q (q (q (w 0x30ae1058bb29853 0x26c5c0cb810561 0x158c2314c2d801a 0x25061068940985f) (w 0x1512618c8d708a1 0x12d42804acd959a 0x30d60be87529867 0x28a2317c4370c5d)) (q (w 0xaf40954a29872a 0x2a2c0bc8a52986f 0x1fcc29287ee9517 0x189c29286089873) (w 0x30e4004800f0026 0x30f61ca86069877 0x30fe22883f11769 0x2400780130251))) (q (q (w 0x57c25e446d88da 0x310e11280ca9883 0x3c622c0130245 0x8045444c47827e) (w 0x312e1e7853a9893 0x1f7a626c5251005 0xb3a627c715086e 0x6bc2df4c5183b6)) (q (w 0x314e4ac84508b7f 0xb3a62ac5250ee9 0x2a0262bc297040a 0x316e4e68c5987aa) (w 0xe0a556caad0971 0xe1a549ca9305b2 0x124c2a24c5d83ba 0x394071858e98bf))))))) (q (q (q (q (q (q (w 0x318e206855698c3 0xac0ac8c4304e5 0x319e04d82b098cb 0x2542634c3e90191) (w 0xfc41fa888f065e 0x2fee0138bfa92a3 0x322635c30b0709 0x89429d4c6d881a)) (q (w 0x13bc27f4c6f8462 0x31ce3a98a5498e3 0x8bc158809b04e5 0x31de0ed850098eb) (w 0x9ca5f7cbef0a01 0x57c1384c798186 0x31f60268c0098f7 0x9cc13a815b1885))) (q (q (w 0x15f44d985fa98ff 0x320610684fe9367 0x12cc641c749177d 0x321e2918a00990b) (w 0x834644c4ab0a01 0x32361028a949917 0x155a647c0f91439 0x154a648c5530e8e)) (q (w 0x86c1304c93852e 0x207c02786d4992b 0xfb404f83830712 0x2f142864c9787e6) (w 0x324c14a846c978b 0x18741bf4c938aa6 0x112c3714c99908e 0xfb421183829937)))) (q (q (q (w 0xc1c4aa8c96993b 0x1ba421e82f71936 0x1b9264bc43f0dbe 0x325e64b8c9b888e) (w 0x325c64fc44d0dc1 0x3c00986d4992f 0x328637480090dd2 0x4c00780090c85)) (q (w 0x240924ca38fce 0x243934ca58026 0x329e3db8013001e 0x32a63dc814b0ec5) (w 0x9c2409c81303ad 0x39c3834cab844e 0x32be08a8853195b 0x198e0c8866310a9))) (q (q (w 0x13ea52bc4a714ad 0x1c3a658c46f08e2 0xa7414f819101ce 0x64449e4cb38c76) (w 0x32d622a87d6927b 0x19e2656c0f71959 0x2dc3714cb78676 0x52c2ca4cb98182)) (q (w 0x1d740c8876e8b2b 0x140058bba9977 0x9c0d481e89777 0x3a437e4cbd800a) (w 0x1b6c05c877c997f 0x1b6405c87649983 0x212c4294cc39972 0x242ff4cc583aa))))) (q (q (q (q (w 0x331e3f1800f0026 0x232a304c0130c11 0x1e1405b80630296 0x1b22664c6db0d76) (w 0x33360c88ccb80c6 0x3312667c21113a1 0x2c742bd4cc580c6 0x1dd40a587fa963b)) (q (w 0x227e226889e99a3 0x98a669c57f0d55 0x39c5424cd58182 0x336603888ca99af) (w 0x154266dc63d1415 0x1fd22a8c47308de 0x75c42a876f0296 0x337e26d8bac99bb))) (q (q (w 0x16a2670c09d07e1 0x50425e45a99022 0x338e03181149023 0x15844574ce581ee) (w 0x6fe0df81a899cf 0x12f218ac1610629 0x16425eac48917aa 0x1512674c28104fa)) (q (w 0x199c2634ceb9836 0x1d561a9875499db 0x154a079c0f30b05 0x55c2574cef894e) (w 0x33c60738704895f 0x33ce26d8ced19a5 0x1caa42dc85b0af5 0x15c267ac2070406)))) (q (q (q (w 0x11e2479c4c711e6 0x2a0c2804cf78e6e 0x7940f4802719f3 0x4041a888ae99f7) (w 0x33f61fb8a7a86a3 0x107a67fc14104c9 0x27e2261c5750986 0x27e608a82a100be)) (q (w 0x27e2680c14103c9 0x26a24fcc5bb0b32 0x8243e6857f1986 0x2b1c4f34d0381ee) (w 0x10dc3d889ef1336 0x1f443e687050d2a 0x19042bd857d0afe 0x1f2c3ca8d0313f2))) (q (q (w 0x156c2ae87c301ee 0x27e615c870493cf 0x1df42ae88af13ce 0x165c661881493cf) (w 0x1f0c07b829f0bf2 0x2b1e3b2821b13f2 0x1792681c05f021d 0x7a40f581870282)) (q (w 0x148c2a987d08bcb 0x15c424882790506 0x164c34b84f7192a 0x17dc2fa85f10cee) (w 0x1b8c6618cf1053e 0x8243e6857f09b6 0x17d63b2821b03de 0x165c6618d030bc9)))))) (q (q (q (q (q (w 0x1c14073829f0bf2 0x1d943e7821b0bea 0x15844fc87cb0efa 0x1df44f387cf158e) (w 0xa8443681188bcb 0x17d633b8cd28233 0x279e29b82950aa9 0x22ba563c0bf0b05)) (q (w 0x9244484d038aba 0x18f44ce4d058496 0x9c5414d0793fe 0x30ce61982f69a13) (w 0x1402685c05f03d1 0x18ec4914d0d8962 0x1f3445085009a1f 0x11f419284a49a23))) (q (q (w 0x12a417b4d1388f2 0x76408682649a2b 0x3ce07780f29a2f 0x1f2a68cc4db09ed) (w 0x162a68dc1910ab6 0xadc0a4814301e6 0x26ec14e82b51a2e 0x15ec2cc85ed0bb2)) (q (w 0xad64a7855681e7 0x15f431d8d031361 0x1df467882a10fa2 0x2b1a4ddc77d13f2) (w 0x346c4dd4ac7817a 0x26ee3be85e50e96 0x7640f7814b1a21 0x18c3604d0383aa)))) (q (q (q (w 0x7540fc8d029a23 0x345c15c8b089a2f 0x1d9436080630e0a 0x82c50b4d1799e2) (w 0x26ec68d8d169a3b 0x26ee2f2874b0efa 0x15c42b088f50f95 0xa740f785f10d2e)) (q (w 0x27e42be821b0be6 0x306c07988af1a22 0x1ca43e287930afa 0x340a079c7cf0436) (w 0x34443b285f710e6 0x1d9410d8cf10546 0x18c0fc85f291eb 0x23d438286c10572))) (q (q (w 0x1f3c10d80f30fa2 0x27e414f40f38eca 0x33c408a85b30c76 0x1d9468887cf0436) (w 0x6443e58ce70e96 0x1d2c3be89bb01e6 0x6444a140f38bca 0x115c294850c8bcb)) (q (w 0x1632294c64b0256 0x7522f9c06d00d2 0x13bc52e48f59096 0x2bda4a1c4ff0a02) (w 0x2c041388bcf1726 0x115467949bb82be 0x2e5c12683d293f3 0x2146428829e94bb))))) (q (q (q (q (w 0x339e5e781a903c9 0x1df24efc18313bd 0x197c6894cf199e2 0x92c12782709a07) (w 0x346e03888529a2f 0x24ea68fca7b0cf5 0x117c629493b8676 0x644584885498a7)) (q (w 0x129c10489d09613 0x14943894d218522 0x34961cf89149a47 0x762111c8930445) (w 0x2002425c1171096 0x1dc2449c2fd1066 0xf8a693ca090966 0x88a694c2d105aa))) (q (q (w 0x19ba111c11f0122 0x24e243cc0c110f2 0xbf44954d2b80e6 0x72c0e18b9e9a5b) (w 0x34be03188d2973f 0x1aca698c07503d9 0x30944484d3381d2 0x34de03186b29a6b)) (q (w 0x34e661584b31885 0x281a69dc39f1415 0xf546374d3d80da 0x350638c85549a7f) (w 0x32926a1c071022d 0x1832652c13f001e 0x3c07e4d4598c2 0x1fbc3044d478026)))) (q (q (q (w 0x352612d81d68c13 0xd5e02a84d106ad 0x1fea6a5c12304e1 0x1f6a449c8071126) (w 0x9d26a6c71101d2 0x16ec5734ae995d2 0x354607389a89a9f 0x204e0a5881308f5)) (q (w 0x354e5a78b531351 0x234c2bd80b115d1 0x1ecc076870295d3 0x355e0ad8bd29aab) (w 0x356623584670a85 0x1d9a6adc4a70aad 0x180a6aec7c30182 0x165c57340f181e2))) (q (q (w 0xb7c16c84869abf 0x358e62189d09ac3 0x3f6002800701f9 0x352a6b2c17d17a5) (w 0x24844004d4b824e 0xb44169889e9243 0x1a6634c81d69acf 0x2da2637cc6f0aa9)) (q (w 0xcec3874d698282 0x251420e4d6b8e06 0x209c46e4945883e 0x2fc60a58bf091bb) (w 0x35b600880150bfd 0x35be3dd84db0f79 0x3c00480130c21 0x24009860a8c23)))))))) (q (q (q (q (q (q (q (w 0x1e944174d71801e 0x154a6b9c7350fd2 0x6444f54d758a6e 0x241e48381d693d7) (w 0x108227ec1cb09f9 0x329207ac0f50682 0x224c3e04d778376 0x35e60a58a3c9127)) (q (w 0x1b226a7cd4f0c81 0x1afa6bdc78719ca 0x317c3c64d7d99ca 0x237a6bfc7850f12) (w 0x1e3438a8d8181ce 0x1dec42a87ba9b07 0x1e240c887fc9b0b 0x353e6a786949b0f))) (q (q (w 0x83e09a8139041d 0x1afa58acb150f11 0x27fa35fc7bd03f2 0x343c2d94d8981ce) (w 0x362e31283a89a1f 0x1aca6c6c0670d81 0x7e46c7c6bb01ce 0x35ec3ec4d9196aa)) (q (w 0x2b4e0708ad29af7 0x1cb26c9cd2f0d81 0x3656009800f0012 0x1b0a6b8c7eb1ae1) (w 0x365268dc6bb1a36 0x25c414f4d958faa 0x18c35d49718efa 0x36665a388d29b2f)))) (q (q (q (w 0x366e05c8063022d 0x4544bf80630d61 0x367e67186c09b3b 0x320a068c0d10211) (w 0x4d40bc818114a6 0x261c3044a53851e 0x368e68b8bd29b43 0x36963e88c1b0ae5)) (q (w 0x369e08a863d1749 0x213a6d4cb190195 0x213e35488d30c62 0x2bea6d5c2fd1161) (w 0x36b613a83f5005e 0x19e20e4c1c9059d 0x1c5c5004daf866e 0x148238bc5150a3e))) (q (q (w 0x121a6d8c5530902 0x2efa6d9c3ed0a96 0x144c6d983e90906 0x1c5c1398bb71b62) (w 0x9b41f4848e9b63 0x9d424183f49b67 0x145c50085531b66 0x1c5e38b8db10a3a)) (q (w 0x13f610584fd059d 0x36c61058bbd14a9 0x25ac41f836d09fd 0x36d656e83f29b67) (w 0x2c8455f851b1081 0x156c23a89a50622 0x1b0c07b86ba9b6f 0x36e608b811300c6))))) (q (q (q (q (w 0x36ee06180c50251 0x20026d0cda11829 0x30346414d839b06 0x13c41ba4c0d8522) (w 0x1dec6be87b29b7b 0x21fe0f7887e9afb 0x200a6dfcb6f0a01 0x2c846da4dc1930e)) (q (w 0x20943864db58622 0x1d5441f4dc39a46 0x2b7442089fb1496 0x12f423a83111642) (w 0x24844fc88048eab 0x210640387fb1002 0x2c3a4fcc4751b69 0x292e52c8b2d1226))) (q (q (w 0x358a6abc1351aad 0x358e14888d51856 0x20126dac46f090d 0xcd45354dc19b82) (w 0x89464184b905da 0x1f8a535c29113a2 0x30546218c3b1072 0x32126e2c2251ae2)) (q (w 0x1402642c28f026a 0xa9c1674c35986a 0x27ec1e78a349b8f 0xc441f94dc98622) (w 0x37362b188009b97 0x373e065800912d1 0x3c09f80091889 0x27440bc82ce988b)))) (q (q (q (w 0xa4438b4dd184e2 0x374e06288a88e2f 0x2c226eacc851ac5 0x154a6ebc06303f2) (w 0x33c46cf4dd98a2e 0x1bf4074877e9bb7 0x377e08a8caf1bbb 0x2efa2dcc0630b71)) (q (w 0x19146c14de1894e 0x83c1298a548c8b 0x23541e98bd29bc7 0x379e2b086e49bcb) (w 0x2f4a6f4c02f02cd 0x2e6a5f9c9d117e6 0x37ae36486cb09b6 0x200c3fe8c4d1685))) (q (q (w 0x2df626d8b7c9bdb 0x1fe43fa85251679 0x20543834def8fee 0x24641514df19346) (w 0x37c40c8810d0162 0x19ec3764919995e 0x37d60318ae89be7 0x37de0ad81810911)) (q (w 0x1842432c86503a9 0xb0416746118e16 0x2476099891c9bf3 0x37ee16d83551a95) (w 0x37f616d83531a95 0x154a6ffc67b0fb5 0x1c0a700cc831bc6 0x24ee383870f1276)))))) (q (q (q (q (q (w 0x36546518a9d0e15 0x17a43054e03801e 0x1f7a2ffc5ff0c4e 0x1e3438a8807141e) (w 0x1cce2a887329c0b 0x3d25adc7e316b5 0xb9c22f40f5888e 0x30b604e8c2c88bf)) (q (w 0x348266cc44d19b1 0x16045cd4d218966 0x34e62378d389737 0x19b22dfc11d0b7d) (w 0x112c4ca466d88d2 0x2d8e2be8b62932b 0x250a10cc11f0431 0x11345a749438276))) (q (q (w 0x320e1488c82969f 0x32621e9c8d507a5 0x235452e4c99888a 0x28862268a2094bb) (w 0x2eba5d2c4451749 0x111c6724baf814a 0x1116222894499cb 0x25164028ded0fed)) (q (w 0x20143e68c4d12c5 0x70465249638dde 0x4d41478d649bdb 0xa1c5144d6596de) (w 0x152427b85310a5e 0x17cc08b4a298a86 0x9cc10f80b10bc2 0x14341d18211047a)))) (q (q (q (w 0x15ec2dd825714de 0xe8e13c86a90cfe 0x1b2a10fc2bb043d 0x28926cdc6ef1b36) (w 0x1acc3688a2580c6 0x1af408185709c0f 0x2894376410389b6 0x381c0818e098d92)) (q (w 0x16ec2928d9b1b3a 0x382e413857b0d2e 0x38363638a250dd5 0x158c707c5610efd) (w 0x381c07480e71c23 0x382c2bd85bb1b3a 0x1b3451286f09c17 0x212705ce0b1c27))) (q (q (w 0x2cc14282871682 0x261c2d080d3016a 0x18c0fc88271b26 0x1c143e786c10f9a) (w 0x1b8c39487c50f26 0x28943e845a19c16 0x1684512c6cf0de6 0x1b942b28bb88b43)) (q (w 0x16ec6ce8ae701ce 0x1b4435880630af6 0x35146cf4e0b8802 0x364c2dd80b50726) (w 0x1f3420184050af6 0x1f143c987050d82 0x168470586e30e52 0x47c1d145a1944a))))) (q (q (q (q (w 0x19fc537850d05aa 0x4340eb43a38d52 0xbe428083e103de 0x383424484870282) (w 0x21cc2318e0908aa 0x367435486310d56 0xe8c708857b0b76 0x381c6ce80e901ce)) (q (w 0x16ec35185430922 0x209c2bd85250d0e 0x1c3431786ea8747 0x1682317c8d10fae) (w 0xe8e7058e130746 0x367c0f880e51201 0x16942cb8b41010a 0xa1c05a80b301a6))) (q (q (w 0x261c4698847050a 0x18c3c987c50e52 0x87c6d240d38d82 0x17841d3843b0a1e) (w 0x31842c6862b0c1a 0x367c57380e501ce 0x1a5c33f8403080a 0x34c05a80b30b2e)) (q (w 0x234c42388270d52 0x1c143e786c100c6 0x1ca43e287931836 0x2ce12b83a30dc6) (w 0x2892069c5611c09 0x157c35d40b38166 0x211c2cb811700c6 0xa162af8cc0843f)))) (q (q (q (w 0xa1e36784010d61 0x36740738285043d 0x2cc4238e070b2e 0x165c2af8dda843f) (w 0x2ce059821f108e 0x39c6608d2f0d75 0x376c6ce8e07043f 0x3672142c8470b2e)) (q (w 0x211c7038597043e 0xe8e05c89a2843f 0x4d4529817d18e5 0x7346ea8e0114d6) (w 0x101610f80b30522 0x7e42d0c5650d85 0x38046cd84911a32 0xc622d2c291039a))) (q (q (w 0xfdc058802b109e 0x378463f86f90912 0x16942548c2b094e 0x381c7048d9d01d2) (w 0x1aac42386770b2e 0xa4446a856308c6 0x2ce10f84050166 0x2b9c10fc5650f85)) (q (w 0x18c42385971bb6 0x2ce05987050d82 0x1016253894f1bc1 0x2ce059855f0509) (w 0x1b22142c2b91611 0x16960c88d8703f2 0x1f6a2f0cbb90ef9 0x10dc4d9462b941e))))))) (q (q (q (q (q (q (w 0x19dc5cd484f8572 0x1dfc21b86fc9203 0x1f3c4f28712944b 0x18c5734a538de2) (w 0x1b343ee871314d7 0x3284200872a9683 0xb0460a4c739b42 0x31cc60a4d198586)) (q (w 0x320a639c2790516 0x1f5a641c1350302 0x34be1f08ae305fa 0x2dca6a2c4db1735) (w 0x337c0fb886108ca 0x34a43c94b7389b6 0x24423285dc9a53 0x6441508cdf10c2))) (q (q (w 0x1bb22f2c4db0bca 0xf1a430c7cb0802 0x5543a94cdf840a 0x78c5fd80c89b0f) (w 0x9c413a82a5013a 0x4d416283c702aa 0x2cc66f82cf0266 0x20744124cdf851e)) (q (w 0x23ec412481d9736 0x136c22a88f291f7 0x1f3c3e687cb0f92 0x55444648f39836) (w 0x9c45e48272911b 0x20725e4cb9918ea 0x2f226c9c4db0a4a 0xc5654d9b9b8a)))) (q (q (q (w 0x25146a287e28007 0x7bc5e482111886 0x8041668d9b10c2 0x26c448288270ce2) (w 0x2b244c38c109597 0x1f2420086ea9b37 0x149452987dc9b3b 0x100429286f094a7)) (q (w 0x124c2a28d9f9836 0x258e4b18d9b1b3a 0x1a1c56582cf04f2 0x2cc1e38cdf104e) (w 0x31246218bc89597 0x342a5e4c7f3059e 0xb3463988d30336 0x1f4437980b91792))) (q (q (w 0x337c05983c71596 0x1e142008d929597 0x1b6c3be878b0f12 0x39c4bf4bc98f0e) (w 0x342e15c8dee98e7 0x342c5cd8b7d1071 0x35146ce4d939b86 0x25fa6c9cd9310c2)) (q (w 0x364c3e686ef16aa 0x19c434386970b2e 0x2f265e48827108e 0x9e4413868712c5) (w 0x258e5e481ef059e 0x1e346c9ca2b0e29 0x258c6d0c7d10de6 0x2b8c70749639596))))) (q (q (q (q (w 0x149441286870c5a 0x1e243c28cc10802 0x1e3436d877d0f16 0x165c2b08a528c5b) (w 0x18ba529c839108e 0x294c3fc87c90ac2 0x22142b0862a8c5f 0x25fc2d9863b112a)) (q (w 0x1f343778b550e22 0x1bc2315c62f1006 0x3692317c6d1181e 0x18bc20087050572) (w 0x209c34b8451085e 0x18ae316862b07ee 0x18ac3e88d930de5 0x258c315c5630c5a))) (q (q (w 0x118c62083c68c5b 0x2fec04e80c88c5f 0x7941668b0104e2 0x57c62084d51172) (w 0x2cc316862f078e 0x1c042a2462d99be 0x57c68b87528c5f 0x206c4128cc68e03)) (q (w 0x136c20085710d3a 0x1cac61d8d711942 0xacc16082c31946 0x2ee429288fa92c7) (w 0x1e2c3c4878509b6 0xa2247dc7870efa 0x7ec2ce85ef0746 0x5cc60d8b7f048a)))) (q (q (q (w 0x366c41c8d591b86 0x211c2cb88270d0e 0x1aa43298493101a 0x11541ed89d88513) (w 0x100436886f11346 0xf6c60d8b3c87b7 0x209c34b828910c2 0x211c2cb86a90ca6)) (q (w 0x1bbc1d187108513 0x37bc14487cd07b7 0x209c42386970b2e 0xacc4b18bc911f6) (w 0x34646a8878c8513 0x1f4438a86f30172 0x26ea144c62b0512 0xf1c2f7c15f117a))) (q (q (w 0x18b416482cb0512 0xa26059825719be 0x13fa315c8930fa1 0x1924280462d97de) (w 0x12c03c83590706 0x99c2b284ef0562 0x7a42b184ff02ba 0x2f945af819b03ca)) (q (w 0x8245fb89411122 0x1e435383829127 0xa941378b93030a 0x14040f28bcf096a) (w 0x1c044468155119e 0x2fdc44982c9184a 0x235c61441858412 0x2fdc28086af0c92)))))) (q (q (q (q (q (w 0x12d615c86d084df 0x1df2446cbb90802 0x223644687050572 0x1a5c4468d9f0ae1) (w 0x9bc31588dd104e 0x136427784eb0ace 0x22fc0a084ff02be 0x22445f2827916be)) (q (w 0x6141048bf71282 0x9be14480b3078e 0x1e41c18b3b0a01 0x7ac5e784d117f6) (w 0x235c5d444d183ca 0x140432484bb12ee 0x1e40068bec8c57 0x57431584cf03d2))) (q (q (w 0xb143168d0509a2 0x1c0448f84ff0396 0x8240c2826f0592 0x6160598289078e) (w 0x3702137c073155d 0x20543ed42899b36 0x1842268c4930f12 0x1c843958ca11456)) (q (w 0x15cc6f88a248c57 0x165c2688543111a 0x211c29186870d2e 0x27c3238521104e) (w 0x2c4064855d0ab6 0x8a4138827302ba 0x23444e944d18c56 0x368426887c90dd6)))) (q (q (q (w 0xf1c1008205059a 0x134605981850abe 0x31040af851d04e1 0xf1c166820509a2) (w 0x347a268c0b3030a 0x18ae43083f7111a 0x1e1437583a30e19 0xf6c3c447018f92)) (q (w 0xe8c38a43db8f9a 0x21863e886f30f1a 0x3304514807f022d 0x28a2446c6db0d76) (w 0xe8c46986b300fe 0x209c34386710172 0x4521d1c8470b2e 0x1b046788a2900fe))) (q (q (w 0x209c34386710746 0x2e6a1d1c8470b2e 0x39c26d811500fe 0xe8c35886d10dda) (w 0x209c3438671111a 0x203440588470b2e 0x18ac35486530926 0x165c38083db10c2)) (q (w 0x156c41388470d2e 0x9da1d1c1850abe 0xa3c620851d1372 0x7ac45e805f1376) (w 0xf1c26883a302be 0x18b21d1c1850166 0x824448891f177a 0x237465785e087b7))))) (q (q (q (q (w 0x824423859710c2 0x13fc0e081e900be 0x9e4145828f16be 0x13461048bf707b6) (w 0x18b42f0c17d19cd 0x1574268462b8a02 0x156c059855f078e 0x2fe2268c1850746)) (q (w 0x157c1e3820902be 0xe8c2ad80b309a2 0xf6c1e340b3830a 0x2ba20c2c55b0abe) (w 0x37d436743a39996 0x1c066fa86c689a3 0x13443808df51bd5 0xf1c268c8270ce2))) (q (q (w 0x1b22430c1ef059a 0x22360fc8b7f167a 0x18c45fc9b904e5 0x22344a286cb0422) (w 0x2414413869709a2 0x7e4367488d9362 0xb3c159888d100a 0x40c08a44d189a2)) (q (w 0x1fd4363870d00c6 0x150660884930a82 0x150427b8b7d0a89 0x209c34b86870ce2) (w 0x2a922a0c8470b2e 0x234a010c4790042 0x11540318a6f145a 0x31343fe87f70d96)))) (q (q (q (w 0x2dfc62f488d9006 0x22342a081f90d8e 0x209c144868707ee 0x18641a1454184f2) (w 0xe4c0c9814d18c2 0x75c08a8ae71332 0x24fc439859703aa 0x211c0fc839100c6)) (q (w 0x1c5436789b10d56 0x20143fd880108aa 0x1504403873d0f5a 0xf1c43080b309a2) (w 0x20122a0c55f0ac6 0x240434f4619947e 0x1eec1c886c8911b 0x149422a8bc491bb))) (q (q (w 0x24066c38d1891f7 0x2d6c6518d451ae1 0xac24b1c20503de 0x2c40ed82c114f2) (w 0x258c112827304e2 0x25fe62488270ce2 0x328c6b88c3b1679 0xacc160875302aa)) (q (w 0x209c34b897f059e 0x2b4c15847539892 0x8146218d1904e6 0xb04480497f8fe6) (w 0x131c0c3897f059e 0x1fec400845509b6 0x31243a98807100a 0x1d4e4d8893f0a82)))))))))) (q (q (q (q (q (w 0x331a480c20112c5 0x35c461d85450926 0xac40518a1c92c7 0x9ac133888f07e2) (w 0x19c4059890103ca 0x66c161828907ee 0x9e4145828f12c6 0x150441386870ea6)) (q (w 0x22c05a858892ff 0x17c2e68115022e 0x131c0f48043032e 0x136c0d5819b1332) (w 0x200460b8c1508aa 0x1eb440287fb0de6 0xa3c4bf88070e7a 0x16ec49f87530516))) (q (q (w 0x73414d857b1362 0x22e2b1855f0a82 0x2fca268c4d1078d 0x13422a0cbd302f2) (w 0x17d448044d190c2 0x162610082051ae2 0x17d63c28d0b0e19 0x1d4e3c389a30e1d)) (q (w 0x16ec2fa8b9b09b6 0x209c34b86710af6 0x24144a280b110c3 0x16146b749019362) (w 0x17d46f58b9b0722 0x159c41386970ce2 0x223c0ae81df024e 0x89c4a2890114b2)))) (q (q (q (w 0x16240f780b30422 0x25fe04589b1120a 0x11e419286130605 0x20cc4d58061140a) (w 0x1fdc365878908aa 0x194c40187a50ffa 0x21844d488d30d52 0x2c44808141023e)) (q (w 0xf5c4bf827304e2 0x22c05981ef09a2 0x185c20b834290c3 0x65424b859f0ace) (w 0x13dc2628393031a 0x8ec67986710cce 0x209c66984db0722 0x200460a86cf08aa))) (q (q (w 0x1fc440287fb0f1a 0x80443088070e7a 0x22c26881ef040a 0x294517847a89a3) (w 0x2f4c11c814104da 0x14bc55248618496 0x15c41b1837b0642 0x1d4c00e84db0cf6)) (q (w 0x11e423d88d308ca 0x9cc13880b10282 0x16ec1eb849310c2 0x194c41386970af6) (w 0x33da1bdc2b30d52 0x29bc13883c50282 0x138422a8211042e 0x1e244d9857109be))))) (q (q (q (q (w 0x1e9462687fd128a 0x37bc1bd88030e6a 0x1aa434b89050ca6 0xdee15988271362) (w 0x11e424b8495105d 0xd840c68da30282 0x15d4263852d0a56 0x1a5c41886670ae2)) (q (w 0x209c66984db08aa 0x20143fd878d1002 0x201c39e87ad0fe2 0x22c16782b306f6) (w 0xb341bdc4d10166 0x347c15c8d2289a3 0x1a5c29287ff0f16 0x1a1c2a2828907ee))) (q (q (w 0x9e40458493104e 0x1a5c2fa452b86f6 0x10ec4da4753904e 0x85c39b871109be) (w 0x25143c485450806 0x1e9462687fd0dde 0x1d4c29588030e6a 0x1a1c48289630356)) (q (w 0x22c41389b10512 0xdec147828b04f2 0xf24296882e8513 0xae4494857106c2) (w 0x1cf424b84950e2a 0x115426d87f10f5a 0x199c41386970356 0x340423c436199a6)))) (q (q (w 0x199c263818706c2 0x334c26d84551062 0x1e344008841182a 0xa2440388050ff6) (w 0xdec145828f09a2 0x157451242898116 0xacc2f283618aea 0x7dc0f781f3059e)) (w 0x7ce28284db1736 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(16,487301631484064890391735115939970007236679),(17,127242025229758921382625287),(34,126033247002113479417102347),(35,11543896205),(61,13825851535),(62,14362787991),(69,74962256289193120330940510),(75,127242468005662085500534803),(89,1117010367614025822),(101,1026919683100868776),(102,12618090910408166268998),(104,703177750891737809656326856727),(105,63145348291007674442215020608770474078),(117,85837127803408787347546131),(120,16617195854582279560451134473835200518),(121,117660227911766),(122,1558304301049856011),(126,14631002247),(127,8154384220769223819403),(128,14362984543),(129,7707632598611978024394049550786587),(140,28411970635968100255842318),(145,873790146729820294),(146,873792345753075846),(147,873796743799586950),(148,124804368777350),(149,14905419600110310195234),(150,873791246241448070),(151,873793445264703622),(152,873797843311214726),(159,107214464712872),(168,10847144907794660253702),(169,10847144912192706764806),(178,819750800968704134),(179,1035923583082487942),(180,1035927981128999046),(184,7302553858654636807934968194465862),(189,1053944579802652841),(194,74962367019220798056153134),(203,10994520702001000833034),(204,10994736881380184383498),(209,837765199746654346),(210,1053944579064430763),(211,1053937981860438154),(212,1053944578930204810),(223,1053944578862850186),(228,101166882332813),(231,8620303888645783627377463232553007),(249,2329668625478626496502140509276003554841660809857817034799),(251,13577348635934796931113),(263,131953543487662),(268,2028404386284037923462673126735878),(271,117660294266966),(272,11289920813158069854226),(273,282270278373146871828672757766),(282,837769598330101906),(283,1089971177462849682),(284,1089973376486105234),(311,129206509232267),(322,32340942606690650733887502),(323,136345415245840),(324,614091408353126425564543975518),(346,75264524660127665212637368),(355,8523422686684984516783),(369,14794739153262386675778),(375,1121529364297220297),(385,12027664488512367419398),(386,12027736546106405347334),(394,1040455772629491847),(396,963883583378350214),(397,1035941177416278150),(398,8486466158039662133442),(409,113643491664804369251631160),(412,2028466291749516073564784185065478),(417,12175256455500821782538),(418,12175328513094859710474),(419,12175328519691929477130),(424,129206979223647),(427,130305953980587),(428,1053962173263995018),(429,1053962173398212746),(432,114856918818749501122510906),(440,576509136654090295),(461,2028466291749516060052333485178886),(465,579411555725345091605250834479),(467,12470404365078758055954),(468,12470512451469814947858),(469,12470512453668838203410),(472,133604085973038),(476,1089990970954121427),(477,65894427117316265315844242),(478,1089988771796639890),(479,1089990970819895442),(480,1089990970954113170),(483,11677712430),(488,8412710713540291920066),(489,75264561576132708304060583),(493,74962293200719305961308335),(503,136904768684201),(508,122408203798455938494070850),(510,4949472500775224442290482588057747),(514,75264524660127115456823479),(519,9187568539678377894089),(545,968382784086392978),(546,57491443542417847953778846112267059206),(548,31133086873890274165309457),(555,194620672491619),(556,194621209362531),(557,194621209395299),(559,1035948325181448397),(560,16242229475),(561,16242262243),(566,124806650757288),(589,13208413748962376736809),(592,13282160193960348811304),(593,13282196222757367775272),(594,13282196226605859799080),(596,132506856513737),(599,1121523315976298665),(602,4094124056),(604,1080992019110232232),(605,1117020816129196200),(606,9150666051479267508390),(609,63145347830451359732031829871780257818),(627,13429734148749316948012),(630,8670987641972487217325),(632,131957302050988),(633,130307833176236),(638,132506721910957),(641,132506990739641),(652,9187451444436852465814),(660,549957784193497929607120731413282958934050),(665,297140974714950986839901093940),(669,134706416484532),(670,136355885252788),(672,599232499111769452597506089134),(680,16711983320),(701,28992077918),(705,14351864145614343323654),(706,120410415939723),(707,14499438098204019736582),(708,594281949503743006916144472158),(709,14315123789751604543522),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,3449143),(714,31435871654542306642878486),(715,3514655),(716,3547451),(717,3121523),(718,14499591230488700059682),(719,14647165183078376472610),(720,12550094864),(721,3481873),(722,72544183090806216125177899),(723,14499591248083033849922),(724,2351385),(725,3449113),(726,3416349),(727,3547421),(728,9187564044875917459677),(732,576512432504258577),(733,3547423),(734,3187043),(735,247606446115881703097323814922),(736,3252579),(737,3252563),(738,8412683686994054316182),(741,14647165200672710262850),(746,166582320021518),(748,3547439),(750,282280554095039643588122443794),(752,70730757467960454830981289),(753,4685796227187843842207020426387478),(755,3383643),(756,38690090848697360352739384),(757,10588949044705714552854),(758,3547447),(759,1040432681274704047),(760,3383611),(761,14942159963120948363279),(762,7707914884910832174187430684860518),(765,1711434386572542012),(766,3350845),(767,41210936217133817416515543696430268472),(768,3285357),(769,2028448957264014187361744988487686),(770,3318087),(771,14942313105852063088706),(772,1089970077414260850),(773,1080944184179867760),(774,15052993570294320398402),(776,98967590600732),(778,3187019),(780,136355549659256),(781,3481935),(782,3514703),(786,3187027),(787,1116972981198831736),(789,614091105900292554434501009580),(790,74962293200719305290121384),(791,284384107951089109192711361750684151359496743438270498),(792,3449175),(793,1040455773166624942),(794,3514711),(797,3416379),(798,2842911),(799,3514715),(801,1053922586415644778),(802,74962034730073412390862895),(803,15705358563),(804,136355079839911),(807,3383655),(809,3449191),(810,972895731106570441),(816,3383659),(817,32644945066125572801159182),(819,3481963),(821,136355885326525),(822,277331515939597768003812868140),(823,157236001693722),(825,75263602093174969743147056),(827,3481969),(828,414381198463688726),(829,1711429987989159996),(830,35063091988392191936053318),(831,3449203),(833,1026942225639629000),(834,14497194187),(837,14057252220474607173720),(838,38688983926947801589170246),(841,1292566082363998234),(842,1558304301049831453),(844,91280688606910400382230542),(845,1035943925054292115),(849,4722911482202540408888),(850,3383667),(851,74962293200719308780036296),(852,28186771550),(853,28455207006),(854,38689869442725882091987023),(855,74962293200719308780044488),(858,1414180314733232157),(862,14020070494803673833564),(863,1080977165501472815),(874,80273610948632),(891,837771247530205330),(892,1121528813870399686),(896,569508035411062047207034585135),(907,1121529913381937335),(908,134706416558269),(910,819735405792378934),(912,837768498281513018),(913,119858445148206),(915,927821796849270862),(917,963869287847886934),(918,981864992377716826),(920,132505983885497),(921,1121523865262686420),(923,2454431560583041301546289728946210),(925,23287824478),(927,4722848418613416312911),(929,3468240117676453863438),(931,134706416525492),(932,9187568547375093317812),(935,1288079527045947421),(936,104575551798932480008347677),(938,5030636817228700979763500968902807),(973,132505983885488),(975,8458052039154094851968165726347290),(1028,1094495120471548102),(1029,196819561537603),(1030,196819561537571),(1031,1360113478899417105),(1032,9150666051479267508263),(1033,31435871654541756417302542),(1034,157236270161942),(1035,95668988403846),(1036,2941215),(1037,3449209),(1038,36574286196933771584536624),(1039,118761685901447),(1040,316949224343141665562605830158),(1041,1094503917571219657),(1042,13872496542763753201752),(1043,27717009502),(1044,968389932254576791),(1045,316949223900487379383126261798),(1046,36574286196931022469922886),(1048,3481959),(1049,38689869460746878073749542),(1050,1697913690944749606),(1051,25301090398),(1052,4464634545523806421080),(1053,15200693644017212915768),(1054,13892149319),(1055,127008023109834),(1057,113813078196363),(1058,13892804747),(1059,28723642462),(1060,32342234072448186565476366),(1061,3468199578132176617486),(1062,13892698183),(1063,4464630031478012993565),(1064,94907466065759236446699543),(1065,157236270161934),(1066,11142315338119512449038),(1067,932354531118465040),(1068,8043712770668483002454),(1069,4722789854223926640666),(1070,113813212414091),(1071,136355885252793),(1072,59487861686870414517395828986201571431),(1073,36574175489444981777039408),(1074,3468204084480851525646),(1075,837771247731761298),(1076,1044962122311065775),(1077,963850593868234838),(1078,2580767),(1079,316949224306275218258162835485),(1080,1085494516071653546),(1081,3481903),(1082,2810143),(1083,3468384250458057949206),(1084,391843957598208026),(1085,918844286824349742),(1086,20335034462),(1087,6530723914525685628942),(1088,1544761063621574670),(1089,1040432131183337622),(1090,3416445),(1091,7932924192900087103622),(1092,118211594018951),(1093,14315123807345938333762),(1094,14056963981851245731888),(1095,14430003350),(1096,132503769120943),(1097,9150670531436777758895),(1098,3416411),(1099,170975803129870),(1100,127008023109774),(1101,238046012424206),(1102,136351321169966),(1103,355825057190330382),(1104,9187528005075795230806),(1105,16107184152),(1106,113261375381550),(1107,117659421892654),(1108,113812742455430),(1109,1035945575462789254),(1110,15369683039),(1111,14631485535),(1112,396364600662237198),(1113,100063142076470),(1114,113813212225675),(1115,14362894431),(1116,1040432130981970062),(1117,8929260079443331440723),(1118,15503745190),(1119,6789226075722049372174),(1120,132502896615590),(1121,136354072559711),(1122,13208413754460270542886),(1123,136353267253343),(1124,136353804124255),(1125,3468204084480583057422),(1126,134702658117778),(1127,100617059377294),(1128,126456320278555),(1129,70375052591118),(1130,16711983288),(1131,132505715417264),(1132,36574249303445074409619530),(1133,16174678121),(1134,128656685801578),(1135,11585037195888474431514),(1136,136351858475181),(1137,16175136953),(1138,16174678125),(1139,113647919167122581708767288),(1140,132503567728809),(1141,118211392684167),(1142,113812742463623),(1143,1695939),(1144,8486484158686758821927),(1145,40214015230224041072210711570341658666),(1146,1292559484488859662),(1147,130307833036972),(1148,113809588076679),(1149,316949224306338277450448338994),(1150,38690090862210908685041720),(1151,3122240455364105195389349438561857214248787978),(1153,2170465435547780508135207559380998),(1154,3416435),(1155,11142918917776291971086),(1156,16175136877),(1157,1711471770840498284),(1158,1630414672786972770),(1159,284758551601656718154589921306),(1160,16175136943),(1161,113810661818503),(1162,1666398390298755122),(1163,8633913992245169733770),(1164,6369384783142342145670656328949807),(1165,837770697841705132),(1166,1085469777127178409),(1167,132503634903209),(1168,9150639005139001606187),(1169,11585073225236054728730),(1170,11142297321521912561678),(1171,119852807725115),(1172,14020102016151365050397),(1173,13208332681418425950255),(1174,34156102421708652494954522),(1175,13651108582383788974135),(1176,118211393175753),(1177,4464359791306752598030),(1178,32644945174212514352021530),(1179,103915594293390),(1180,96218677321870),(1181,896339318646770991871876784156),(1182,32644945066126123295170586),(1183,3416427),(1184,132503769112745),(1185,9187564032778806100141),(1186,916150591401302634678472015922),(1187,118211393167510),(1188,1745107),(1189,1026938926433665174),(1190,8412701704691434193090),(1191,75264524660127665212825794),(1192,8412710711340798935190),(1193,9150670557827942875336),(1194,1026940026482163906),(1195,968389382498336903),(1196,1121521666105114818),(1197,100615380688935),(1198,1026942225236975816),(1199,9187568547375831777492),(1200,1026942225773822146),(1201,511825890825898186263412883142650931126328),(1202,75264635363109006095352008),(1203,1914089222441615402),(1204,8486326530506415587462),(1205,8634116677871190270156),(1206,1121529363693240532),(1207,32644945174211963790794778),(1208,94908720584037108189462578),(1209,119861331779735),(1210,1053962173465329862),(1211,129207314800838),(1212,136905573990569),(1213,100059182391311),(1214,100067235512335),(1216,1414162721406165018),(1217,133056142303399),(1218,41377109994087445669221091778103935170),(1219,544998783139381304),(1220,4722789871818260496410),(1221,132506856521932),(1222,62480003920856322745138433435445420054),(1223,1292566082363932698),(1224,3210003717241516040217),(1225,136903627784342),(1226,391843957598208014),(1227,132506990739625),(1228,1630365194696540234),(1229,136905372786864),(1230,12765628834750780792861),(1231,1085496168627863773),(1232,129206845071506),(1233,1288081174434127894),(1234,1040449725517127830),(1235,113812742455463),(1236,70375052623894),(1238,1085494518957400233),(1239,16443441365),(1240,27918336094),(1241,544998783139414076),(1242,576524531226361948),(1243,11811659833),(1244,83021718601742),(1245,8523269561548874842287),(1246,118761685926023),(1247,13893189767),(1248,828762948696940713),(1249,1802329),(1250,1950088878576943126),(1251,69521204589670402503540930),(1252,118211594469465),(1253,75264635363109006095343816),(1254,16711909591),(1255,9187573055923462799573),(1256,8486331036855090659496),(1258,15906570445),(1259,113261375529006),(1260,13208413754460270772294),(1261,1094492920239800467),(1262,950360688727310483),(1263,1040455771153162409),(1264,70126220951341723301773506),(1265,1121530463808970968),(1266,1288079527045734425),(1267,136905506881717),(1268,136901479940246),(1269,11585037213481465954351),(1270,1080992019110232231),(1271,1558296054712582203),(1272,75264118741673954950840514),(1273,69521167687175055829696706),(1274,4722789854223926706202),(1275,1040449725516931207),(1276,74962256293718162583183510),(1277,1040450275608510671),(1278,136905372827879),(1279,157235464585233),(1280,136905573990583),(1281,299615645683329272013247643682),(1283,14942272563556993163270),(1284,819754099772031030),(1285,190221619183645),(1286,4722888962556008579164),(1287,7708172398800219968447085843800093),(1288,1040453024655990985),(1289,1666398390298886226),(1290,12617908281),(1291,132506923172013),(1292,100067437764751),(1293,1085463729074946190),(1294,7158129430352400441490),(1295,1666466567536140370),(1296,70374045990929),(1297,932356186829086859),(1298,119859250438202),(1299,1666447872617250931),(1300,4193041014237967155953513137992385532415647761),(1302,118761684885527),(1304,73146875099735434166681735),(1305,14020102020550821240924),(1306,8929206035155875692742),(1307,896376796195283413657660768326),(1308,981904030141407378),(1309,157240296980506),(1310,13208386729564038815782),(1311,136353267253361),(1312,1040450275608019079),(1313,68916704772860842610278535),(1314,828762947153215635),(1315,614091105900292577526996893899),(1316,8486322025257252274310),(1317,599232499886541710892159123602),(1318,14765711561),(1319,111838699131638170830815314),(1320,1044962122311000233),(1322,136901815623856),(1323,75264524642109965081100456),(1324,8929061901822569136274),(1325,132506923630797),(1326,75264561576132708304052391),(1327,1121523315976560841),(1328,70126220951343373106135234),(1329,134706416484531),(1330,9187568547375831818456),(1331,75264561580636860640370904),(1332,157236001693710),(1333,1288079524361379857),(1334,1825610005947136739023415943446534),(1335,4722888963654916227154),(1336,842273746773524627),(1337,1612416766616059942),(1338,1121529912375042229),(1339,134706416484541),(1341,1769565),(1342,132506923172011),(1343,136903627743435),(1344,616567288431679170618536394952),(1345,1049465169229701254),(1346,1288081174165667865),(1347,118211594469399),(1348,102816686669997),(1349,73450729886136926427553966),(1350,129206509478086),(1351,13893156939),(1352,1044962122311327951),(1353,1035947225669820618),(1354,1040428282691272873),(1355,13208386729564038815814),(1356,851283146125410358),(1357,1121515068766748853),(1358,11585037213481465929757),(1359,9187564044322335940742),(1360,8929206035155875651785),(1361,118210788769875),(1363,29922832695026112912244742),(1364,1612398074985767010),(1365,819750800968704143),(1366,8855486620551492485288),(1368,1094493471136735379),(1369,132506856521931),(1370,977399330801049802),(1371,73753441132041179422449815),(1372,75264524655621865488351426),(1373,616567893005251421379734683830),(1374,8634058129426230116553),(1375,1053962174002225353),(1376,932356185218171014),(1377,12765570287955625001019),(1378,113812742193227),(1379,14351864157160289263626),(1380,4722911475605470642232),(1382,931003755957232779328836501560),(1383,544759813907237043329574289551),(1384,1612345298024734790),(1386,1040455772629557383),(1387,1089990971155439762),(1388,1040450275608486035),(1389,1040449725315375251),(1390,74962256293719262833090758),(1391,131953609793590),(1392,113812943519879),(1393,12618090910408166268950),(1394,129207314800782),(1395,157236269916174),(1396,55617339787116352303915022),(1397,8966090515553747280019),(1398,8117553796213210955915),(1399,1103514961828012178),(1400,7969961822627082592394),(1401,132506990272685),(1402,128106460790951),(1403,873796744135131270),(1404,14020102020550418202669),(1405,8486470663288824971398),(1406,69521315270132641979064454),(1407,136905372786863),(1408,1040432681274695830),(1409,7158124910807975280774),(1410,968387731553378443),(1411,69823804979453883109982342),(1412,32340979549718945017839630),(1413,968391031765778567),(1414,1040455773166624934),(1415,599232499111764944048062873734),(1416,2089335797133173826439968242941962),(1417,13651113095330943262802),(1418,1080966169043017775),(1419,41377130306210330752672156457958498503),(1420,15369437304),(1421,1878064824006098994),(1422,4722789847626051567654),(1423,11437499272096421175334),(1424,125908511481958),(1425,977399330801049742),(1426,1121514518809747640),(1427,132503702012077),(1428,128107534688406),(1429,136905573990589),(1430,599232499111764944048062873743),(1431,127008760782983),(1432,1072111691360620170398830813226),(1433,1085496166949920910),(1434,1121528813870399654),(1435,33853612676369613555564610),(1436,1053963823470960778),(1437,1049465171377447046),(1439,1035947225669755014),(1440,1288162548965589039),(1441,13651113095330943262770),(1442,102262165332026),(1443,13824811023),(1444,13825851438),(1445,136903761969247),(1446,4722789847075960176654),(1447,70374046162966),(1448,38689426680315922522431502),(1449,113262180548635),(1450,131953878499355),(1451,6774919088359350094984720541106190),(1452,163425616307353245215308726278),(1453,1035926882221416550),(1454,68915929865480813361356946),(1455,8412526042313250930856),(1456,56826413423925238221193362),(1457,4464634542775094181944),(1458,8892172917825204510886),(1459,132502963724459),(1460,8523413693231168536710),(1461,1094503917571063974),(1462,101716571013289),(1463,9150634525731381903510),(1464,927843785403482129),(1465,4237642543514947281423974719777342669803847714),(1466,136123913954134861145157962233594213646345),(1467,1121521663957368967),(1468,8744783630964809621698),(1469,1089984367642452046),(1471,133049028091920),(1472,56826413405907541311045770),(1473,56826413423925238221193367),(1474,8486321992267675230262),(1475,68915671597550781978534031),(1476,14832845001),(1477,102816551747638),(1478,972895731106365586),(1479,1040455770549117063),(1480,1044962120163614886),(1481,96768768532615),(1482,1062978720112394410),(1483,9187577558973266985127),(1484,6789226075725338370219),(1485,13577348635934797389872),(1486,945869184734249055),(1487,1121528813870096557),(1488,136905372336297),(1489,132506721837225),(1490,12765628834750780792858),(1491,62569069330520607659778214),(1493,4908912642396202648349303235002568),(1494,13355929156955920621615),(1495,8597218682273772396691),(1496,16617053857904990317674203731435069449),(1497,1121499123834814637),(1498,4746653366473757432138642799214726),(1499,136901480038566),(1501,118761685573767),(1502,132503836164269),(1503,136904768684215),(1504,1103483076057931942),(1505,6752183951195412414550),(1507,986403780873633931),(1509,70428415467721786926940354),(1510,72846193198358316763701416),(1511,96768768655499),(1512,1085471426528837808),(1513,8929061902373466046630),(1514,74962256293718159898493070),(1515,8597218683924583137414),(1516,8634058125027780444298),(1517,8744810635517526139046),(1518,1085467577835462710),(1519,927841582420713487),(1520,6936804533561962962995),(1521,8458230325794783869908324549107738),(1522,103366375415984),(1523,8597218683924583628934),(1524,9187577552374452469943),(1525,1058464673581048006),(1526,7896035226496384778374),(1528,108202698242195238399959087),(1529,599232499111769452597506064552),(1530,4908912633630383511871285630451880),(1531,16175112368),(1532,8892384588107202551974),(1533,101167351849095),(1534,75264635363083714307678375),(1535,4746653365566915461945481910894726),(1536,113810930253963),(1537,75264635363083714307678358),(1538,7158129430351393734795),(1539,16242204843),(1540,247605237042488134778759692312),(1541,14020034461607131578397),(1542,1121529363692970134),(1544,9150675058121249792105),(1545,1026919682966675598),(1546,1116991675178483832),(1548,16309338339),(1549,1089988765688963158),(1550,13355924648408021327914),(1551,119857170538634),(1552,828762948696924329),(1553,132503500611645),(1554,8412566580757278351528),(1555,14698610891),(1556,120411020452038),(1557,1121528810917257389),(1558,6936818040514165268627),(1559,16242204859),(1560,132505916743856),(1561,72846193301954303540723881),(1562,599235823768453857269993832617),(1563,122105197404640455812202525),(1564,136355684065397),(1566,122407908650548009623896081),(1567,38884584370724776037883720257508655238),(1568,74962256293718160435437736),(1569,8412557571359201657000),(1570,1026919682631073959),(1571,8412526040113757872262),(1572,102816686661805),(1573,134706416476340),(1574,1090003059340124272),(1575,136354072559709),(1576,846777896760860839),(1577,616563661211453428017772748994),(1578,1116992770998689846),(1579,136901815558313),(1580,5050926655077383331691285249196232),(1581,5050926655077383331691284913643720),(1582,932356185419800747),(1583,113643749955257346237980728),(1585,136904768676024),(1586,68915671629080378624761991),(1587,6936818042713054306451),(1588,977390530680995974),(1589,932356187030143111),(1590,1121515614361501830),(1591,75263602219316446341030067),(1592,132504909906093),(1593,1288077326143430681),(1594,6936818046012461760659),(1595,1085495065290563751),(1596,968375087236792467),(1597,1040432681274720431),(1598,13892935819),(1599,69823878640316744065187990),(1600,16175169705),(1601,1121529360404586665),(1602,1121529364296949929),(1603,136903694671989),(1604,132506654736553),(1605,16175128745),(1606,127005338452137),(1607,66195846802871445708161179),(1608,1121529363692978356),(1609,1121530463204958380),(1610,11437499272096421175318),(1611,14831837208),(1612,4722776353871411855374),(1613,14630510616),(1614,8154447287659701854406),(1615,13825204248),(1616,98967590600728),(1617,1053941280395296874),(1618,1026919682631098536),(1619,927840490828922958),(1620,8486430115490425069607),(1621,828762948898177171),(1622,14630215707),(1623,1288149346504105998),(1624,1974501),(1625,15385638432775879409711),(1626,8486484121854260568154),(1627,3948017612972643278870),(1628,14361747479),(1629,8633913996085943459883),(1630,70729023428980979902242951),(1631,102260688764955),(1632,117660226895895),(1633,14362787863),(1634,3357573160184586780689),(1635,1035926881885814886),(1636,69520097240006852000219183),(1638,1053874751552184335),(1639,8486331036854822174771),(1640,9150620988537844391975),(1641,28455084126),(1642,1396163716999208998),(1643,10551960980966120595481),(1644,355810761995763734),(1645,157786026164253),(1646,747786514375139103323181146126),(1648,972895731106341011),(1649,1288081173628796945),(1650,1288079525166833681),(1651,8633913992795529773222),(1652,123617129618052973334986786),(1653,931004057450475642616636162104),(1654,1914089222441812010),(1655,1121530463808970936),(1656,117660227125275),(1658,8892294512816187367510),(1660,8892366571509669748870),(1661,8892366571509669814442),(1662,761945),(1663,1396207697397170198),(1665,1010267275345448851108805279782),(1666,132503299317935),(1667,32342160285471891727269905),(1668,1049465169229701263),(1670,136905372541104),(1671,10588949045255738941466),(1672,117653515919375),(1673,891425031574052344718489354278),(1674,72846414748464776323104962),(1675,103916131229862),(1676,1116996623987441784),(1677,10552519497140513660944),(1678,16175161517),(1679,1711486613240766524),(1680,9187564044322940010673),(1681,133049028091932),(1682,13651135613328006242354),(1683,75264229273503114548084790),(1684,1540348726613663766),(1685,932341341543014539),(1686,108202661326189092844003375),(1687,6937153602757642903437406078885910),(1688,932341341542989959),(1689,6107127824),(1690,72846193189353316532215976),(1691,3154345999),(1692,9187564044323208487091),(1693,1558308699096408093),(1694,122407096840666035289022479),(1695,1103503417291497651),(1696,9187568541327712297144),(1697,1288081175776452630),(1699,8412697181297912905883),(1700,91276002557453276517949454),(1701,7158165463545855164550),(1702,131956025983003),(1703,481935193209544718),(1705,7600896298274078973974),(1706,981897973699403803),(1707,8929264565456276480169),(1709,1121528813870317752),(1710,981902378725490711),(1711,235851351302158),(1712,15571148995),(1713,75264524637584925044097192),(1714,614091408094853985887965339798),(1715,43435205804046),(1716,8523413693231168274471),(1717,1053955568609878044),(1718,126456924520550),(1719,1080992567254687822),(1720,1080962878159519856),(1721,594245071879327059109264850984),(1722,1121529913448792245),(1723,1026919682966642856),(1724,108203104088588605979025455),(1725,86446830160559462524108847),(1726,86446239810705907484573743),(1727,7626800101776549144912080545464376),(1728,1414189110826229789),(1729,11585672299652529979439),(1730,747786513489713412628992614414),(1732,1288072928096919569),(1733,14352080346988189212690),(1734,963817604559265807),(1735,12482469904),(1736,1080966168439021595),(1738,981883686357368922),(1739,102258474082319),(1740,927811898291118102),(1741,5030636814202585928513700313628728),(1742,1035945570160394329),(1745,8929075414271926919334),(1747,32342234076958386618056718),(1748,6789212565475876470904),(1749,3800425643785433849870),(1750,69521167673662056447795350),(1751,914281307998478358),(1752,136905372393645),(1753,72846414748459278966317232),(1754,127008962789574),(1755,614091710584567811828033904790),(1756,10552519497141520293910),(1757,1022435325195247754),(1758,72544183244008878073282700),(1759,74962293182696660443398294),(1760,74962330121164173783793720),(1761,113647956303801260178079772),(1763,102816686694576),(1764,74055635715979087561023695),(1765,1040450275608486038),(1766,136351992184938),(1767,569521333595312034896233693334),(1768,8486349051803691532462),(1769,7933032305681906385047),(1771,34156102277593464419074065),(1772,1121529913448792243),(1774,119859250151451),(1775,1288149352678408206),(1776,1121528813870317751),(1777,9187582062569740214446),(1778,616567288431679147526644490420),(1779,15771320344),(1780,1035937327380496551),(1782,1067478468093370536),(1784,1288149346504106006),(1785,14020579400460645400600),(1786,55617339787116352303915025),(1787,1040455771018895529),(1788,102816686710960),(1789,71032029768737871476441222),(1790,66196326490279354777616518),(1791,114856808282388700995469372),(1793,6369256037378108842663419367088175),(1794,63145348291007674442138459415105175646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c0f9855d1af5 0x19c42bd85990b76 0x26c449f88270d2e 0x181c1ca81fe83e7) (w 0x5cc2cf812b0bb6 0x6ac68f83f70bd2 0x19ec1e48363058a 0xacc2b8853108d6)) (q (w 0x25cc68f41ff89b6 0x7fc11482730a42 0xacc2b885230aba 0x136c5cd81ef059e) (w 0xdee058881483ff 0xf264d180e710a1 0x1574139837b0fb1 0x12563c385890452))) (q (q (w 0x15ec2cc85bb0791 0x125416782b30e1e 0x7cc1e381ff0f0e 0x1a5c329880b101a) (w 0x209c35485bb0ce2 0x22c32384930af6 0xadc59841f38512 0x1f5a0ffc19116e6)) (q (w 0x8a42ae827306f6 0x7bc0ff83c716b6 0x7fe2dd872f0a0a 0x15743eb84370e19) (w 0x7fc16782b30cf6 0x209c33b86670d2e 0x1e143fa8cd30af6 0x7ce144808b03e6)))) (q (q (q (w 0x24a421b855d0fad 0xf260c88b3083ff 0x234424ac8511345 0x1f6a24bc70d0f0a) (w 0x8a42ae827306f6 0x1c421bdc7890b12 0xdec1e383c90572 0x15ec2dd87fd03de)) (q (w 0x2d5424a437b8f12 0x15ec2cc85bb0e22 0xdec16782b30f12 0x7ce144808b03e6) (w 0x282c1cc8ab707e1 0x1514291855d0efe 0x19c433a85e71036 0x9e44318b9b07ee))) (q (q (w 0x15ba1bdc4db0926 0x30f21e4c52f0872 0x125609583938726 0x1c7c3bb87810576) (w 0xf241b0837b03fa 0x6ac26d86bb0dfa 0x2cc147828b0e42 0x22c0f982890c8e)) (q (w 0x1aec0fe849486c3 0x13dc2a2852f0a62 0x1a7c34e86771036 0x1c7c39081ab06c2) (w 0x9e404587810eee 0x124c0f9828f0516 0x1fc42941fd89b6 0x347c15c87070d66))))) (q (q (q (q (w 0x1a5c27b855d07ee 0x209c2f486770b76 0x136c0fe8cd30af6 0x124c0f982790512) (w 0xae421b80d080ff 0x1f6438780f71be2 0x17a42dd85af0aba 0x1fc3c386ed0af6)) (q (w 0x7cc13c82890116 0x1a5c0ff870c80ff 0x1e143fa84db104e 0x1fe144808b00fe) (w 0x10dc07684c310b5 0x1ff415c855d0fb6 0x26c444a88270d2e 0x22c03f87890e22))) (q (q (w 0x1574627407f8512 0x209c34b87151252 0x201440084db0f1a 0x1fe045828900fe) (w 0x1aec1e38b151be9 0x7ce62e8b9481a3 0x252c40f80c31bf5 0x1dec0f9834b12aa)) (q (w 0x13643bc87830722 0x22342b741f38f12 0x1e143c481ef03e6 0x35c41241f38a4a) (w 0x16bc40d81091afe 0xacc2fd86a10d3a 0x289407481f3059e 0x1aec06885610efe)))) (q (q (q (w 0x1bf403f80b30db6 0x1e143c4878b0a4a 0x83c2a040d18116 0x7ce09982c481af) (w 0xb3c43089d1026a 0x283c36140d781ae 0x2f8c30441fd8d9a 0x2254507843701da)) (q (w 0x28a406a854483ff 0x1f7437285251346 0x334c33b81fd03fe 0x35440a41fd912a) (w 0x348c36887070a8a 0x8140fe40d59b86 0x7f60f782cb0402 0x218413980b11be1))) (q (q (w 0x158406a81fd059e 0x124c405880d01ae 0x16642dd8cd31062 0x209c34b86870af6) (w 0xae424b40d59362 0x16ec2cc80d50e1a 0x22c03f80b30af6 0x27fc36540d581a2)) (q (w 0x15843ed41fd96aa 0xae438889b3086e 0x35440181ff8e22 0x1fc2ad807f01a2) (w 0x149441b8d7e81a3 0x34404582790f16 0x14942b08b4081ab 0x234467186c68513)))))) (q (q (q (q (q (w 0x16ec14485450926 0xa2641386870af6 0x1fe4386886f0fad 0xfcc1cc82f9118a) (w 0x15840a0826b07e2 0xa241e3819d03ca 0x20c41fb868712c6 0x3546698d9b104e)) (q (w 0xa2c13c807f0166 0x344166808b051e 0x200c0ff878881a3 0x156c045807f01a2) (w 0x34c03f40d180fe 0x209c34b857b0b32 0x34404589b1112a 0x1d5203fc07f0ab6))) (q (q (w 0x2a4458689f902fa 0xa9c43f82ce8117 0x2c413982750282 0x118c0458b471b32) (w 0x275c059807f0ac6 0x1fc2b184630116 0x40c35940d18166 0x35636686c916fe)) (q (w 0x3540fc881103ad 0x17642dd8697022a 0x2d1c231857b104e 0xf1c14784630116) (w 0x2cc03f856301a2 0x40e2b28d4c81a3 0x1b2c2bd85bb13fe 0x118c04580d10f7a)))) (q (q (q (w 0x346059807f0ac6 0x22f41478df71375 0x118c068815f1882 0xe0a068c07f0ac6) (w 0x676188808b09a6 0x4545a9839101a9 0x15ec41385bb0d2e 0x356231808b168e)) (q (w 0x16ec6be83911a35 0x3542b0819d0af6 0x34403f80b3078e 0x6761478d5681ab) (w 0x17c16689b91601 0x118c26a88b903ca 0x67406a815f1882 0x1b2a06ac07f01a2))) (q (q (w 0x7fe1e38b550b72 0x2f4c5f185b310a5 0xb1c166843701da 0x22e40f287db00be) (w 0x310423184d50ac2 0x1e2438881ff02be 0x3440ce80d50fd6 0x39c14f40d180fe)) (q (w 0x374c6db40d58572 0x338a0ffc55d0622 0x237c2fc86cb0b2e 0x1e2438887fd16aa) (w 0x1aec0ff8b708513 0x24ec6c888de853f 0x23745a384db10aa 0x16dc31d893f10e6))))) (q (q (q (q (w 0x7fc5a38caf0b66 0xf1c2ad829f0aba 0x2cc03f80d10abe 0x157c1e3855b0512) (w 0x81425e41ff81a2 0x22f413889bb0a3a 0x36ec13b428982be 0xb346208bcf0a3a)) (q (w 0x7fc0af8289051e 0x34603f80b301a2 0x1824390884f1b29 0x8144dd41ff8c22) (w 0x2f3c6dd429f851e 0x14741448277059a 0x118c0458a3e8513 0x34a163c8050ac6))) (q (q (w 0x16cc31d8895110a 0x18c43281151242 0x1c5436780e703f2 0x1d6c163878d100a) (w 0xb1e06880b300fe 0xd8619b883f0f81 0x7e403186630722 0x20043c686cf09b6)) (q (w 0x1d6c163855b0abe 0x344402807f0166 0x22544428e04858f 0x17c42985b30c76) (w 0x158445c878d0fbe 0x12f42318c070ac6 0x3443d7829f02be 0x12f4144807f058e)))) (q (q (q (w 0x1ebc163815f053e 0x1fe059807f01a2 0x2c41398a271b59 0x26c44828b4711a6) (w 0x83461a894081a3 0x37d43624289826a 0x18b44e881ef1886 0x2c9c2b183c70512)) (q (w 0x149406842c780fe 0x13bc55e84ba81a3 0x13fc280862d0aca 0x12565dd827686f7) (w 0xe64287821112d2 0x14944c383f707e2 0x125c2b28b40892f 0xdec5a388d30162))) (q (q (w 0xb1c13c828f059a 0x26c448288470b2e 0x1fc0598563078e 0xdee0588b4e858f) (w 0x149428684550745 0x1e2a1d1c9b1120a 0x1c041d1871301aa 0x84412582cf03de)) (q (w 0x166448f89d117e6 0x239a1d1c3c70af6 0x125e41386870a4a 0x1c4c3c58d810ffd) (w 0x9e4166849709a3 0xf1c2bd85990746 0x2fcc1138a4a8747 0x2d0448f89d101a2))))))) (q (q (q (q (q (q (w 0x211c2cb8db90162 0x3461d18561078e 0xa3c1668a1703fd 0xe8c2b080d10516) (w 0x34616380b300fe 0x39c3ef85650f19 0x18c2cb811515ce 0x7fe38a86cf108e)) (q (w 0x1d6a069c0d30c89 0x2d1a068c0d103fe 0x31fa0ffc05f1132 0x2ba405881ef17ee) (w 0x239a163cb2711a6 0xb1c1d1c279059a 0x1a1c2cb8b410a4a 0x20fa163c827108e))) (q (q (w 0x7fc1634497866e 0x2cc03f80d10aca 0x120c27e42c7878e 0x92c1cc82c507ea) (w 0x7bc10882cf0a1e 0x2414574827304ea 0xe8c46980b11362 0x209c34381ff0a4a)) (q (w 0xe8e2bd859909a2 0x165c1d185611bbd 0x34405981ff108e 0xb1e16383c700fe) (w 0x225434a8361083d 0x313c0748ae70b66 0x158c2b288010fbe 0x221406943618e2a)))) (q (q (q (w 0x4542d9863b112a 0x7fc1b0878d01ce 0x2cc163875b0e2a 0x10fc68a40d181a2) (w 0x2472069c561087a 0x1aea163c135051e 0xd863bf86fd14d6 0x2dbc1b088e31231)) (q (w 0x16646bd8db90162 0x2cc423857b0b2e 0x33921d1c07f058e 0x15741d144d190da) (w 0x3442af83c70ab6 0x43446f86b28747 0x36e41b08caf00c6 0x15ec2cb85991af6))) (q (q (w 0x125c3bd44d3908e 0x16cc44a8695083e 0x1bf43c3836101d2 0x54a24bc77f144a) (w 0x16742ee85c70002 0x11a45d64001823e 0x8fc0b5800108ca 0x27ac15081d9036a)) (q (w 0x177a000c19110aa 0x91c11084e70c02 0x15d42b9818906d2 0xa84085810901d6) (w 0x1bb415c80d5086e 0x600080eb8e1e 0x43ec88df0e0d 0x24fc4428873195a))))) (q (q (q (q (w 0x16cc2db85ad0c76 0x95c0ff8497195e 0xf1c23a850509ea 0xe8c2af855d0ab6) (w 0x603f80b301a2 0xb2461282a71841 0x41048bf71126 0x359428040d180fe)) (q (w 0x13fc1ed8bdb04d6 0x17c45f41538412 0x2d7c0f48d050516 0x13fc0a98a17099e) (w 0x41048bf7058e 0x34606880b300fe 0x2bcc5ed826b1b7d 0x157c0c2862b051e))) (q (q (w 0x73405980d10ab6 0x2ce03f80010412 0xa2c068cded09fd 0x79445e829f1376) (w 0x8245fb80b302be 0x2742000c07f0002 0x256c23e407f9382 0xfcc1cc82f90a22)) (q (w 0x50448b40b387e2 0x6161178c7882d7 0x2f3a0dac19b1949 0x8cc63c422182aa) (w 0xa7e5ff8388848f 0xa9e13b80a514b1 0x29c21b4c51f04ed 0x32ac00943a38186)))) (q (q (q (w 0x139e039858488d3 0xf843fc82fd0f7d 0x81c110452b95c6 0xbcc1b689528443) (w 0x14c64ba838305d6 0x1506103815503c9 0x30722bac0a513b9 0x9448b458988aa)) (q (w 0x15742b2856114b2 0x16760ae8007000a 0x25622cfc44b0f95 0x309c4df45af8692) (w 0x22b4005845f12b2 0x15842318ad50202 0x25322dcc1010aba 0xfcc2a883ad061e))) (q (q (w 0x16e4062840d07e2 0x16e6457830f8016 0x171e223844d0f65 0x31420683f30626) (w 0x1a9a187c30f0b72 0x23ca2dcc9bf15c2 0x15842bc87050572 0x112c3be81910efa)) (q (w 0xc3c46488ad0b72 0x4042b0859f114e 0x15742318ad50aba 0x29622dcc1010ac2) (w 0x16e401380250aba 0x16e62b2859d000e 0xe122edc4db1039 0x1a3a1c2c349165a)))))) (q (q (q (q (q (w 0x209422a84db039e 0x1fbc3f58c390926 0x21ec3f987e30fce 0xe141fb857912aa) (w 0x1574187800b000e 0x31418983f3128e 0x1d448b41cf8b72 0x73e00281cf02ba)) (q (w 0x290a1c2c44d0f6d 0x25544de83f3075a 0x11343dc45dd8016 0x2dec35f85da8bbf) (w 0xfdc22687bb0f7a 0x177c18788c708a2 0x177421f8a31114a 0x31400381cf070a))) (q (q (w 0x1ef20e7c55d0b72 0x5fc0da45db889a 0x73a0bfc1eb03da 0x10a44df41b58aca) (w 0x73e2dc80c512ae 0x1dec5a988df0e05 0x174431d844d0f76 0x14040f78b4703ae)) (q (w 0x29640a0815916de 0x314187855d000e 0x6d40e788a50b72 0x123a0acc59d0aca) (w 0xc5c1d981b588c6 0x16e40ac816313ee 0x73e45781598ac2 0x255a187c4470fad)))) (q (q (q (w 0xda60e780c506d2 0x255c1b480271645 0x73c062831307e6 0x2c2c0038957077e) (w 0x73c06281590b8e 0x73e22387d482b3 0x1c9a1b4c3130a61 0x111c39643b3889a)) (q (w 0x2edc5c489ec8b73 0x111c3ed45dd977e 0x1b0c6568dd68bcb 0x111c3ec874d0efe) (w 0x18061f483828bf7 0x111c2fd89270efd 0xfac42188288bf7 0xfa442e89548c8b))) (q (q (w 0x1cc2fd46638022 0x7b42fd46758b8e 0x11041ea852104da 0x198c228867501fe) (w 0x19142ad855f18fa 0x56406185b9039e 0x17942ad86470b8e 0x1792322c55d115e)) (q (w 0x102442f46638bf6 0x2ac41238521081a 0x25a2119c233076e 0xebc28f82f7116a) (w 0x1cc3314247911e 0x91c2e2834d070e 0x156c32382330b72 0x251c0ac81cf0abe))))) (q (q (q (q (w 0x171c2ae88af0c8a 0x112c43542478aba 0x198e22587c88c8b 0x18ba33ac44b0f99) (w 0x198440d86710d2e 0x23644cc84030cca 0x115426d84930af2 0xbe41cc89c88c5f)) (q (w 0x206c4ec8b130a86 0x1a5c34e864f0d4a 0x19de24984550af2 0x2364347c4470fb9) (w 0x1f6234fc5e5061e 0x111c36146c5888e 0x1d3633b86bc8e03 0x1fbc3f38c390fe6))) (q (q (w 0x19dc2b747538fd6 0x1fbc2bc8c390fe6 0x11343df475589b6 0x203622687ba9017) (w 0x204654083ad138d 0x2c4a3a6c5250e99 0x166e2bc856f0b36 0x206c2a2827901ad)) (q (w 0x15bc34b869d0c9e 0x35e24982470af2 0x272a414c40b1541 0x43a417c40d18b6) (w 0x16cc02f82730162 0x22141c3821104f2 0xcdc47d857116c6 0x33c4382862f0572)))) (q (q (q (w 0x1f143e7877d0dc6 0x124c60d87290f26 0x167c464844b09b6 0x15e408086630cea) (w 0x18be2b08565048e 0x9dc13c81411055 0x12c44380a104e6 0xe0c17c83e5085a)) (q (w 0x25541a483870c02 0x198e1fb81590af2 0x2364394c83d1059 0x1fbc3f38c3908aa) (w 0x20dc4778662906f 0x198e24983f70ac2 0x43c4cc80b514d9 0x195c32885bb127e))) (q (q (w 0x50449a847d032a 0x28438a82770572 0x3840258627010e 0x17c17c83e5085a) (w 0xd241c386010706 0x136c4aa845506ba 0x1ebc40386f30f1a 0x1fcc400873d0f5a)) (q (w 0x159420b81590cc6 0x1fca331c3770ac2 0xe0c16c83d1106e 0xfdc2b08663084e) (w 0x20d42a346638816 0x9cc13b82790282 0x2b3c02588870142 0xe0c30082f907ca)))))))) (q (q (q (q (q (q (q (w 0x15e44aa8349070e 0x20d647783f702b2 0x20f600880150c15 0x115441e83d11069) (w 0x20143fe8c4d1006 0x15840ac86630fd6 0x1a2c13946638816 0x12c44380a10bea)) (q (w 0xe0c30083e5159e 0x15e44aa8349070e 0xfdc2b0856502b2 0x91c3fc85250fc6) (w 0x1f8c6b683d111de 0x56420586630ff6 0xfb21e8c62f048e 0xbda2fac2dd05b2))) (q (q (w 0x10941f683070ea6 0x1584217843f087a 0xf4412384510bea 0x195417b46638c5e) (w 0x10fc21e8655884a 0x17d433187e308a2 0x1c0a1e8c62f07a2 0x23641be877b0572)) (q (w 0x149422a83f7105a 0x19dc217857108a2 0x231c292874d09b6 0x177c2ed880d1016) (w 0x91c2bc862f07a2 0x314a1bec5610aca 0x27341be88b7115a 0x2f9c4af43d186fa)))) (q (q (q (w 0x18be45b88ad12b2 0x10341f68551162d 0x10f421284270c5e 0x91c0ac83d1087e) (w 0x17d440843d186fa 0x198e2128bca8c5f 0x18bc176895f08a2 0x4041c28b4b0bea)) (q (w 0xdf6123837d07a2 0x21741fa80c30b71 0xf462e388af02b2 0x18be00880150b71) (w 0xf945898a8d0d89 0x19de2e388af0732 0x1dc276828f0025 0x29641c3800d02b2))) (q (q (w 0x9dc2b1834b0492 0x11540a086c504ea 0xbe41f4882d118a 0x193c352867707a2) (w 0x255429285430d0e 0x22bc230857907ee 0x18bc34781cf0b8e 0xf46187849302b2)) (q (w 0x19de2f281f90e01 0x179412383d108a1 0x7845ca43d186fa 0x30c34d89d5054e) (w 0xf344d0838705ee 0x35a153c56312ba 0xd541378b9509b2 0xfc406185b918fa))))) (q (q (q (q (w 0x158c2278525054e 0xf44217874d0d8a 0x1a3c41481590c5e 0xc3c2e385e5039e) (w 0x35e123837d115e 0x20a406b882f1185 0xdf445785c7039e 0xd4452340d7848e)) (q (w 0x22b445b89591526 0x2cec61488af08be 0x22bc22f85611316 0x2aca123c0d702b2) (w 0x1aba1bec6a708de 0xdbc1e8c98b08de 0x1a2e298830712a6 0x25a413b81df0c55))) (q (q (w 0x2b3c02588870142 0x18044a983e509de 0xbcc21f8383070e 0x103420583d106fa) (w 0x159412380d702b2 0x11bc17b469b8ac2 0x10f4213898b1262 0x1a6c22885f5087e)) (q (w 0x1a6e12380d70ac2 0x157c11482c71b9d 0x1abe14782888d4f 0x25a435385671886) (w 0x18b411986ae8d4f 0x1a9c03982090b72 0xe1c274864709de 0x102c4a9836d0c02)))) (q (q (q (w 0x73c06b8955081a 0x91c0ac869b0c5e 0x11041ea8be88467 0x73c0ac862f08a2) (w 0x2edc69c88cc8c03 0x145c53146a79402 0x275427f8a011a42 0x1a2c4cf860105e2)) (q (w 0x114434d81cf048e 0x43a300c0d70466 0x5340a28aa70126 0xd84287850d0312) (w 0x16ec35281d503ae 0x15bc35086970bb2 0x230c10881ef0a4a 0x345c5f48271059e))) (q (q (w 0x3c1ea823b0516 0x13ac02f81670882 0x1c8c35784d909d2 0xd5413784d7070e) (w 0x30c2dc803718fa 0x1a3c15383f10162 0x156c2b184611052 0x8cc228842f0c02)) (q (w 0x1a6c18781cf0c5e 0x35c0ac8579048e 0x2bf20a2c101006f 0x21b408742338186) (w 0x1c0c3bd8b5311be 0x76c0ef8056848f 0xf9c5878a590c56 0x91a153c34f178e)))))) (q (q (q (q (q (w 0xdc4068b47089a 0x1806226877a87cf 0x2c40a983e71149 0x35c153842b15f6) (w 0xecc008838512aa 0x171c2ae81590466 0xdcc2b28145006e 0x25544a984e909de)) (q (w 0x35c4e684510816 0x8cc1d98011070a 0x56401b81450b8e 0x10945e5899e82a7) (w 0x54c21f89550ac2 0x171c11983b30022 0xdc06b8159070a 0x10dc4944037828a))) (q (q (w 0x35e3d987030ef6 0x1df438282b91279 0x229c0a2c44b19e2 0x10b419b819d1882) (w 0x105406483cb0136 0x19d426d88af02b2 0x4044568add0612 0xf2c20a4153806e)) (q (w 0xa9e1a98aec8467 0x1dc1c383370289 0x31020a2c101114e 0xa9c0a28b0113be) (w 0x136c18481530466 0x1574231859f15ba 0x19d445681590ac2 0x22bc08080370aca)))) (q (q (q (w 0xa442ba415388a2 0xf9e457855d077a 0x26c050829104e5 0xf9c153842d0c8a) (w 0x25641a4841102b2 0x22bc45b8451115a 0xbda0a9c1530202 0x54c21f843d1422)) (q (w 0x40445688b7115e 0xb342344153806e 0x2acc27f84830416 0x1dc0a2838709b2) (w 0x15942cf88ad1152 0xa9c3228463135a 0x15742b084a90466 0x22bc01b815308a2))) (q (q (w 0x7920a2c1590202 0x57c46081a90412 0x12a411982a7028a 0x22bc01b85650ac2) (w 0x5160a9810108a2 0x1dc00683bd054d 0x1574119c46310d2 0x25644a7836d070e)) (q (w 0x5144fe84a70822 0x22dc457815908a2 0x54c01b8101115a 0xc241a88382828b) (w 0x10fc21e82f70952 0x22dc4568153028a 0x51601b8101115e 0x16ba0a9cdb515b9))))) (q (q (q (q (w 0x4a4586435185b6 0xf9e1888ad915e2 0x118c0948dbb13b5 0x2c340af8632882b) (w 0xf9c4aa8a8d082a 0xc441c482db009e 0x11d40ac8b21107e 0x1dea20ac145006e)) (q (w 0x2d4c38186bf050a 0xa165a3880d089a 0x11a600880150765 0x6741428c411691) (w 0xdc2ae84630aca 0x29920cec561082a 0xbdc18684ad1012 0x27342fa843f087a))) (q (q (w 0xdc0ce840d0aa2 0x35bc06b419d828a 0x10540ce85c681af 0x13fc1b98056833b) (w 0x75c0ec81ef030e 0x12442a186910bb2 0x15e45e383e5090e 0xd3c1fb89cd118e)) (q (w 0x564234845112aa 0x67401b8cb1028a 0x1dea02bc4150b8e 0x1134142c70301aa) (w 0x9cc2e882110c76 0x14040f782cd03ae 0x15c2158b9d0906 0x57c452807b168e)))) (q (q (q (w 0x14940068a590282 0x231c2b084631016 0x5142e38565139a 0x15e0ce8037082a) (w 0x2acc1668a450859 0x4a1a7c3b50a02 0x9d411382cd18e2 0x2e741a7848304ee)) (q (w 0x255402b83b3076a 0x32c40ac846908a2 0x158423189ad028a 0x67401b84150b8e) (w 0x6442ec81d880af 0x150c4528691168e 0x123c248814102be 0x180402b83e9090e))) (q (q (w 0x15942b0880d08c6 0x114429283f70af2 0x273446385c7006e 0x157420a880b028a) (w 0x11a406984150b8e 0x10540ce8cb10b8e 0x355a01bc03702b2 0x11343b1405793be)) (q (w 0x2dc64a4145806e 0xa0c2a386910bda 0x231c1fb8525193e 0x4042bc89cd08a2) (w 0x11a2080c601028a 0x159408041598016 0x50424541019016 0xa0c64f419d8922))))))) (q (q (q (q (q (q (w 0xd244aa434f828a 0x824315437385b6 0x1bec4b787410767 0xdc3b7876d08aa) (w 0x105607085610aca 0x1da215c9330dd5 0x1bb21edc27907b6 0x1a9464a8b43016e)) (q (w 0x151c34886870bda 0x105410d842b07b6 0x15842b285790a4a 0x325220ac0e100be) (w 0x1bcc1ed80b7112e 0x159401b84150eea 0x1056070805f0ac2 0xf242a4818d0e6d))) (q (q (w 0x18ec442881b0542 0x1c4c2d985b50572 0x2dc499810f0426 0x1ffc3b988070506) (w 0x1fe437887a90e72 0x158401b8579082a 0x20820c6c0e100be 0x1b6c1ed8525016e)) (q (w 0x6343ae878b0f1a 0x15842b280370af2 0xa9c21680e100be 0xf940808387137e) (w 0xf4426c84ef06ba 0xdcc41f838312a6 0xfdc2b081011962 0xb3a0c6c40b081a)))) (q (q (q (w 0x13c40e588e1038e 0x7140e443c9806e 0x25541ba805d11c2 0xdc1b9838305b2) (w 0x1faa0e2c2a7081a 0xf240e287e3106e 0x4040c6808b07ee 0x726206856108c6)) (q (w 0x243c0b48bdb0eb5 0xbe40708133038e 0x26fc1c1842d09e2 0x1fec4008373038a) (w 0xdc0e487750fe6 0x4040c6808b0aca 0x716206856108c6 0x1a4402f80e11135))) (q (q (w 0x2dc2a48387085a 0x1dcc40383730506 0x200c3f786f11822 0xfdc08080370af2) (w 0xbe441641c7881a 0xdcc22a85250706 0x1e143c3878d0f12 0xfdc2b281c50f06)) (q (w 0x118c080808b038e 0x6360c6840d0ac2 0x4040c684291569 0x63622580f28203) (w 0x4062b280370202 0x11420e2c09b0859 0xdc0c641018202 0xdb450c84fe831b))))) (q (q (q (q (w 0x20fc586889912d6 0xdc2238766838f 0x119c0a585be8393 0x11f42b884c50086) (w 0x131c10d821508ee 0x2d0c17c84d90936 0xc3c298895308aa 0x19843528885038e)) (q (w 0x151c34386890c9e 0xfdc2058c9b0506 0x22bc01b857908a2 0x14940e481cf0b8e) (w 0x404362868f1186 0x1ca434f404388c6 0x11542f285250b8e 0x22c4e1868f061e))) (q (q (w 0x230c2e388af0086 0x10e23181010d8a 0xa9e16d834b12a9 0x254c16c84e912a9) (w 0x102c153883f0706 0x207c1f3437388a2 0x20fc16f8355054e 0x7bc0f243c98116)) (q (w 0xdd426c84cf103a 0xbe4462814100ba 0x2094343864f0706 0x1c8c1c3807309da) (w 0x193c4aa88c50296 0xe0c343862f05f2 0xfdc1538825137e 0x171c0e481cf115e)))) (q (q (q (w 0xf6e223877e854f 0xc3c23082a708a1 0x22bc1b985e50792 0x230c29281cf0b8e) (w 0x10e08080430d1e 0xa9e0e482831935 0x40445789cd0085 0x406005862e8087)) (q (w 0x22a220ac55d0085 0x146c44484ff0412 0xc440e3889906da 0x10c2e38037107e) (w 0x22bc0e7810112aa 0x2f8470141c7882a 0xb2c166854704be 0x18ec40d8593041a))) (q (q (w 0x12442e885d30a02 0x344158925015e 0x1c8c03b814b0322 0x10241fb86c50af2) (w 0x7244578c9b0506 0xf6c46183b300be 0x22bc2e38369061e 0xdf417c84ef070e)) (q (w 0x171c0e3853112a6 0x73c08089550816 0x10c2af88af139a 0x206c4c641c7882a) (w 0x19a433280b10bda 0x114c28d8999134a 0x20fc1888153066e 0xdd21b4c3f70af2)))))) (q (q (q (q (q (w 0x2c145ed81e5037e 0x23140a0814b0762 0x6fe01b838305f2 0x5041db8a8704c5) (w 0x1d40f283810b72 0x61c0c883b103d2 0x6fc19b834d0992 0x7bc2f6864f0cc2)) (q (w 0xccc43186910d0e 0x179426d8369061e 0x171c2af83db038e 0x102c1fb86c50086) (w 0xa0c0e7810112aa 0x22bc4e688c31936 0xf9a0dfc4150392 0x71e41f896b069a))) (q (q (w 0x10a0dfc1bf08a1 0xf9a021c1bf0ab6 0x6fe40f883f06aa 0x12b426d859b0bbd) (w 0x155c2ed83990a46 0x231c1778b250aaa 0x202c021842f069e 0x6742a2433384f2)) (q (w 0x1a742f6881b04c6 0xfcc35e80b10d42 0x15e4254830d0bb6 0x20340a28043085e) (w 0x2f2c4c541458a4a 0x10fc0ac838512aa 0x1a1c566419d8086 0x6741cc8b130d4a)))) (q (q (q (w 0x10bc2bc874d0bb6 0x177c0218525087e 0x10f417b8145101a 0x10fc0ac838512aa) (w 0x12b433141458086 0x202c0a288c712be 0xbdc406833308c6 0x5641c28955087a)) (q (w 0x5162b08043087e 0x32c422785f50ca9 0x1f8a0acc43d087e 0xbda0cec7e70eaa) (w 0x103420587f30f5e 0xd3622780428667 0x6721a7c3111939 0x158432a87eb0aa2))) (q (q (w 0x10bc0ac85f5069e 0x5141a6843d087e 0x10342fa41458086 0x5162ae814482b3) (w 0x5160a285650319 0x63641f836b12d5 0x171c45780430d16 0xc3a0cec145039e)) (q (w 0x6742f2808b0e9a 0x230c21786c508c6 0x10c45785c70d1e 0x20fc4a9434f828a) (w 0xf6a1aac36b06de 0x1a842f68c950ac6 0x254c05884d90ade 0xf340df8951054e))))) (q (q (q (q (w 0x15e41aa82f712aa 0x14940e488af085e 0x230c02181cf0202 0x9821aac1450b8e) (w 0x1a4414185ed016e 0x10c1fb8825192e 0x24521b4c1450392 0x17b43528261145a)) (q (w 0xa9c2a286910d0e 0x158c1ed821b06d2 0x14940e488af0af2 0x5142f2830f0926) (w 0xd5446181cf0792 0x22bc2e38829069e 0x17ea1a7c1450d1e 0x15e447e4355828a))) (q (q (w 0x30fc57b852086d3 0xd5458285b9076e 0x148c32380370abe 0xc3c24982a706d2) (w 0x22bc2e3834f038e 0x6742f286c509b6 0x10bc0a288c30202 0x171c1a6881f0086)) (q (w 0x22bc55f8145115e 0xd3a0cec1450b8e 0x16e20cec19d0ab6 0x1c8c03981dd18ce) (w 0x86c12c83db03ae 0x176448283f11686 0x19441cc805f03de 0x19f41c384ff0cae)))) (q (q (q (w 0xdac1b7824d08ee 0x28d417b853b05f2 0x1554291871907aa 0x171c40f81c904f2) (w 0x2994248868f08aa 0x404457819d081a 0xa9e0218145039e 0xbdc02f836f120d)) (q (w 0xfc44ae83cd070e 0x17642f682630162 0x10c0a584790cae 0x4040e481cf0b8e) (w 0x514457819d081a 0x13cc10484fe869b 0xd3e39180431182 0x1a3c22a82a7069a))) (q (q (w 0x2a0c24886c5061e 0x71c02181cf14ca 0x4040ce840d103e 0xdc0a288af0b8e) (w 0xd3662c8964854f 0x71c02181cf054e 0x4040ce840d103e 0xa9e0a288af0b8e)) (q (w 0x17c0f78813069d 0xe0c1c384ff05f2 0xc3c0e4836b06de 0x73c4cf8a830922) (w 0x103440f81c70086 0x22bc2e38101033a 0x2aea1a7c037028a 0x10c01b83af07aa))))))))) (q (q (q (q (q (q (q (q (w 0x514457819d081a 0x52c33b81d686ab 0x246a1b4c1450392 0x155c5568133040a) (w 0x10408743818abe 0x61c26384c9154e 0x51c0a782130356 0x9840b4801303ca)) (q (w 0x9e414b82cd04c6 0x2c42af83db0702 0x16e404383b707e2 0x19841b4872300e6) (w 0x1a5c2ec85bb0bda 0x148c29b856f0d42 0x17944b2805f09b6 0xbdc1b5834f070e))) (q (q (w 0xc3c32382a706aa 0xdc2bc881f038e 0x10342e381c9085e 0x73c08088af033a) (w 0x21e0a286c50086 0x158c26b8c7d0345 0xbdc09c836b06de 0x135a087c3d50a76)) (q (w 0xdac1b78387102e 0x2c417c8594828f 0xbdc1e683f107da 0x43c2aa8279028e) (w 0xc3c40f81c90e46 0x171c04381bf08c2 0x6742068a650922 0x5140e78101115e)))) (q (q (q (w 0x29f40f241478086 0x299454181470412 0x6fc0e78043006e 0x171c043881f0202) (w 0x514457819d081a 0x2a020a3c0870ab6 0x51c4b283d50ab6 0x171c0218087037e)) (q (w 0x22bc2068101039e 0x31a021c19d028a 0x2a845758947103e 0x10342e380370086) (w 0xde0a288af033a 0x12f2021c4010dc1 0xa82043c123025a 0x2ac5d841019aaa))) (q (q (w 0x2caa096c0dd01be 0x129c530414594ee 0x53e4778ab8828f 0x129c24481791741) (w 0xebc4f8419d94ae 0x14820d1c40d139e 0x272a0dfc3cd07aa 0x15441e683d513f6)) (q (w 0x15f439f41c7881a 0x73e01b88268393 0x1dbc37d892d0ee1 0xa9e6ff87d88427) (w 0xa9a187c2830dd9 0x221444a82a7883a 0x2bd4578434f806e 0xda62be854486ab))))) (q (q (q (q (w 0x16d431d881b1b06 0x14842918df10b66 0xfac18d847f15ee 0x157c5c4855b005a) (w 0xe0601b80b10922 0x110424789d512a5 0x2e241f683cd0a36 0xc3c3b743859962)) (q (w 0x21940c889210702 0x157c5a48b47195a 0xdc2ad8cb1133e 0x275427f849703de) (w 0xc6c23f81bf0882 0xe145c4802d15ee 0x2d24658899f06aa 0xc3e01b855b0abe))) (q (q (w 0x1cb432181c90c4d 0x27544a98a410e4e 0xe641db83cd0882 0x2e242ad842f07e2) (w 0x1e448b41c99962 0xe140e4802d061e 0x32c44cf83550abe 0xb342aa41c98ab6)) (q (w 0x271c4ea851509fe 0x7240d185b10882 0x68e5c4855b1962 0x2f8c06b8a210d65) (w 0x37c465685b3110a 0x6a40f48037113a 0x19ac42f853d0272 0x2c457b8521037e)))) (q (q (q (w 0xc6c1db848507e2 0x245c5788bbb0246 0x2e242ad842f039a 0x134a06bc1a30abe) (w 0x35c5a486190afa 0xdc0d1855f0ab6 0x1a542bf873a81af 0x1dec3c386fd0f12)) (q (w 0xfca0e4c0370efe 0x1e4187c029004a 0x156c0e480d70703 0x1c3a06bc1a30abe) (w 0xae43818707174a 0x16cc31d88950542 0x72601b8cad1be2 0xfc40f480b1030e))) (q (q (w 0x48c2ab83b7059a 0x156c48b8bbb06aa 0x86435a43558abe 0x359c3f287d90e1e) (w 0x5240a18189031e 0x75c4328d8510aa 0x21cc2d9863b195a 0x62601b8caf0b6e)) (q (w 0x7640e4825d0545 0x18ec43981890b4a 0x84c65785b30b6e 0x32b41aa8b49168e) (w 0xe0401b855f0ab6 0x1dec5a287888313 0x68c06b81890427 0x69206bc55f085e)))))) (q (q (q (q (q (w 0x3fc27f81bb0412 0x2e341e6844113aa 0x6262af855b001a 0xfcc1048af5179d) (w 0x3400280c700f6 0x156c658899f0312 0x1074493407b81ae 0x62601b8895069e)) (q (w 0x17c431f8697054d 0x68e01b82a10bf2 0xae438180650d65 0x6242d98caf0346) (w 0xf3422080ff030e 0x157c2178b8d0732 0xdc2ad8cad001a 0x6241cc8b8c81ff))) (q (q (w 0x3fc02f8caf0b66 0x342ad842f195a 0x35c03d8213006e 0x192413b407b8abe) (w 0x35e1f883f30a3e 0x190c3938cb70e59 0x125207fc0b1018a 0x3fc1f88bc30a3e)) (q (w 0x3fe558855b07ae 0x6442be80eb0fb1 0x3ae6568b491242 0x3ac11088710975) (w 0x61c2d6863b110a 0x2c46f881c90b66 0x157c2ad850501ae 0xdc27a80ff04ae)))) (q (q (q (w 0x271c28a8a0081d7 0x3fe2ad8cb10b62 0x156c658899f01d6 0x3ae217807b1712) (w 0x6262be857f1009 0x17720d1c0370002 0x68c38b8a010a2e 0x35a075c07b01d6)) (q (w 0x267c07f80371476 0x35e2af87830ab6 0x15fc2b78c870345 0x1a5c06b878909b6) (w 0x267432085e70b76 0x1dec3c386fd01d2 0x10bc03d80eb0efe 0x1ee5c4855f0ab6))) (q (q (w 0x2b0a06bc57f0f79 0x3ae40a863d006e 0x1ea07fc037108d 0xa0c2f1407b889e) (w 0x601b80008377 0xa0c0dd83d10bfd 0x15f436f80010e3a 0xccc1fb80b1081a)) (q (w 0x5417385f5111e 0xb9416c82e90022 0x156c03d82df0016 0x21b4657407b806e) (w 0xdc656807111be 0xdc0a58b4c8377 0x84e1b789528393 0x266213bc09d0ded))))) (q (q (q (q (w 0x3ac3d942a78676 0xa8e43682a285bf 0x27ca173c0e91a0d 0x336c1b0434f879a) (w 0x358a1aac77f0dfa 0x1c0a1b0cbbf0966 0x282c387436f9416 0xdc20d836f0676)) (q (w 0x1ff46a688488703 0xebe0328385806e 0x2e321d9c0710391 0xdc43e43b799c2) (w 0xf6e01b8da68793 0xc5e18b8161091d 0xece3fb83b30ee1 0x262220ac0370d51))) (q (q (w 0x25cc1394429806e 0x271c1a78baa8857 0xdc089444780f6 0x45e01b81168227) (w 0x4521eec03707b9 0xdc0884115806e 0x107e01b841e8223 0x106a20ec0370839)) (q (w 0xdc1f0441b806e 0xf8e01b83e287c3 0x10821efc03707bd 0xdc1bf4421806e) (w 0x112e01b88d286ff 0x232a226c0370ba9 0xdc4c34469806e 0x121601b89a288ff)))) (q (q (q (w 0x15ea245c0370d45 0xdc4d84495806e 0x134e01b86aa892f 0x1e7a26bc0371351) (w 0xdc50744ed806e 0xf1e01b83c68a37 0x1d4228fc03716ad 0xdc419453d806e)) (q (w 0x15ee01b8a6e8af3 0x2a122cdc0371071 0xdc4da459f806e 0x16e601b8cae8b5f) (w 0x26ca2dfc0371991 0xdc4fa45c7806e 0x175601b8cd68ba7 0x462261c0370985))) (q (q (w 0xdc58e4119806e 0x177601b8b508bb7 0x1d0a2efc03710b5 0xdc43245e3806e) (w 0x17a601b85e88bcb 0x28322f8c0371b81 0xdc42545f9806e 0x17fe01b8d2e8bf7)) (q (w 0x36e2300c0371be1 0xdc5644619806e 0x18be01b8d528c57 0x14aa319c0371a51) (w 0xdc43b452b806e 0xde01b8d428c87 0x11a2322cd5f01fd 0x18f420f464f8296))))))) (q (q (q (q (q (q (w 0x1f3c18e89e5066e 0x44a328c0e90f56 0x107c05886410b76 0x195619b8a7f1296) (w 0x1824330c8c1078d 0x15543b982950296 0x12cc17b83d517d2 0x16d4329847b0282)) (q (w 0x12441c3805f15ce 0x19541c182f914ca 0x1c4c07486f10ca2 0x1fe421789610fba) (w 0x18263f787ab14ce 0x52c00686a70ee5 0x1e6c104875900ee 0x194c23d81410c12))) (q (q (w 0xbe402f8ae70b6a 0x207c32a8383070e 0x124437880e90ca2 0x10bc5338a650ff2) (w 0x1eac4b087dd0e26 0x26144ac46098fde 0x1eac3f78609081a 0xbe402f88b08c13)) (q (w 0x19561b68383070e 0x1f7438984370ca1 0x1bc432a89fd08be 0x11444ac83f70f9e) (w 0x18244e687ab0fde 0x117c20982ee88bf 0x182605c864288bf 0x140423182cd0569)))) (q (q (q (w 0xbe43fc84a7090e 0x1eac3f788b10892 0x117c3df86cd00ca 0x114215ac6f10172) (w 0x1fbc17e87f914ce 0x19b42bb444987ee 0x42c12081b10a66 0xeac21b86950212)) (q (w 0xe3404a82e30c52 0xffc1fd844907c6 0xae40738991056a 0x1fb429f84f501aa) (w 0x225431d85ad0f52 0x16d431885b3110a 0x19437880b9022e 0x6c622f87bf0d9a))) (q (q (w 0x129c17783190919 0x5c401187f90282 0xce422d80190062 0x1fb429f84f50d2a) (w 0xf5c3df80650e72 0x18c405c83e30ca6 0xce62b287dc8483 0x222c32d85bd0482)) (q (w 0x11241bf838d0b4e 0x1fb41fb83ff07f6 0x1efc36680650f52 0xce2120c6f108be) (w 0x1e2c12082b501d2 0x16dc44a861b0362 0x2e408b85b30b6a 0x1efc36680650de2))))) (q (q (q (q (w 0x258422341b188be 0x27341778a670483 0x1eac3f787cf081a 0x6c6389845f0362) (w 0x2a6a15ac4b307dd 0x1d2415a4339852a 0xe3609a84b3052e 0xf821d5c9c50cad)) (q (w 0x32c41a843ff8c6a 0x140a224c40d1526 0xb0c11a445f88e2 0x8d6167824b1b52) (w 0x1664139821112e1 0x282c07586410162 0xa4438284370572 0x1236079877d0f86))) (q (q (w 0x1482281c2291b51 0x36c4281842b8856 0x14fc14885530966 0x18641d845338aba) (w 0x157c2ad855d17f2 0x82c16583fc8c53 0x154c5d784b30c52 0x18dc2dd809911aa)) (q (w 0x148451c8cc307be 0xfdc2ad86470a66 0x104c2ae855f091a 0x153c4714099881a) (w 0x186204cc09907fb 0x2242314c55f0aba 0x19461048d05179a 0x16ec3148655878e)))) (q (q (q (w 0x12cc66183df0c6e 0x2641fe88d50aa6 0x157420683f7091a 0x156c32385330abe) (w 0x8b40e582c48133 0x157c11a82cf09fe 0x8d62df875c845b 0x337402f8389168d)) (q (w 0x18c443983e105f2 0x8d430085b50b6e 0x19441d8822d03de 0x23542a984b31986) (w 0x3cc1cc852107fa 0x14fc32385330132 0x1574209840d07ee 0x33ba04cc55f0ab6))) (q (q (w 0x26604c84a711c6 0x51e37c82d9028d 0xec400b81911989 0x328c3908013001e) (w 0x83410480091b2a 0x157c27e850103de 0x11cc209855d0ab6 0x2642a6854b0a6e)) (q (w 0x52c44083e08133 0x82c4a1422d8176 0x26604c84508763 0x1dbc3b188950d29) (w 0x21e42d986fb0ece 0x2640d843fd8226 0xc740028b388133 0x156c4cf4473976a)))))) (q (q (q (q (q (w 0x21d41f1448d8962 0x1ec44ca87628963 0x1f244ca876c89fb 0x1c3415c87848a67) (w 0x91e12387ba8a9b 0x6c42a8848d0131 0x1bec0768766891b 0x14cc17e85950eba)) (q (w 0xf1c5a383fd09fa 0x340b4807903ce 0x11cc1088867000e 0x6fc0798cc304f2) (w 0x110452a82cf05d2 0x13fc3cd8ded0396 0x191c2af81390416 0x156c4cf84910b62))) (q (q (w 0x11cc0dd872683cf 0x328c3908013001e 0x14dc09f80090c22 0xb341048555078e) (w 0x16c40f384f309fe 0x123404c82b50aa2 0x2e340d8855f0ab6 0x4c007813f1a96)) (q (w 0x279c15a85510012 0x260d885550a2a 0x82c1fec79b0881 0x2642aa85350012) (w 0xedc29040098362 0x16c429a83cd0c8e 0xad42a881e70882 0x24148855b091a)))) (q (q (q (w 0x2640d8820b0f36 0x6fc39882f683cf 0x79c23680cb027e 0x123415a85510012) (w 0x15740d8809913ce 0x2604c844f0362 0x2666b18bf513a1 0x11a209fc96108a1)) (q (w 0x6444c841b19952 0x1bac38687850fea 0xede013816883cf 0x5c17e80670459) (w 0x1b7c3c88d6d0e3a 0x8b60058011002a 0x330c5a3844d19b9 0x336211ac40d046a))) (q (q (w 0x330c6b6871d0296 0x4400a85f50f22 0xbbc22889610016 0x7bc2b08565046a) (w 0x8d600485051962 0x23bc22482ef027d 0x32c40048505046a 0x1e441d58d2c846b)) (q (w 0x2ec22a821b0296 0x1e8c6b6871d0706 0x17d43ca86df0ef2 0xb64008801505b6) (w 0x45a1d5c13f0016 0xbf41f086370b76 0x330c159824703ce 0x14042a782cf168e))))) (q (q (q (q (w 0xfdc206844901e6 0x67411a8d0d0756 0x14142b084630aca 0x79e1e38cb10012) (w 0x23443c28b090fe9 0x15a45d642358a9a 0x174431d893f053a 0x1b6a1d5c19110aa)) (q (w 0xeaa220c77d1b56 0x36ac37643ab88aa 0xeae22083ab0f96 0x1ec437080b9048d) (w 0x7bc5a382350756 0x274404c821114aa 0xe342b283f7028e 0x24282856108c6))) (q (q (w 0x2660f38291078e 0x28044e8824d17e5 0xe1a11ac2911bc2 0x122406981630466) (w 0x11241a888ef094e 0x8d4208840d0132 0x118c1c6856503ce 0x32c400485050ac2)) (q (w 0x79e224813e8133 0x8ce686899b11de 0x2641048d0d027d 0x29dc50042479962) (w 0xba45fc816914aa 0x15842b282470016 0x8240048505071a 0x2ebc0e242478132)))) (q (q (q (w 0x9cc47b80c906da 0x32f4227824b09fe 0x36c46d18b5f0a02 0x15842b2829114aa) (w 0x7162068209071a 0x32f2174c20917f1 0xba40b4800b0762 0x15941238411038a)) (q (w 0x24282838d0ac2 0x266c04c82091962 0x2e3204cc0990412 0x2ddc69a41c5801a) (w 0x9c0f48b67197a 0x2e844cd8bf702d2 0x6a414a8d34848f 0x2f3c0f28b6716be))) (q (q (w 0x91e5fb8ba1048e 0xa545af42e994fa 0xba467d43ab852e 0x34240f442e99336) (w 0xe7c1b743b183ca 0x1d9a1b7c7b10f66 0x11063eb87c317e2 0xe7c38286950f95)) (q (w 0x110453d83818702 0x16d444a865306de 0x112666181170b66 0x273451a85f5069d) (w 0x141418d8b470892 0x22ac0e28358869f 0x2e0a0e2c389070e 0x2ed42e280770096)))))))) (q (q (q (q (w 0x53c2b383cd038a 0x14141a7845111de 0x53e1e380990012 0x1c07e8b610acd) (w 0x1404248854f029e 0x13fc27781cb059e 0x4cc50b846314ae 0x26400485050272)) (q (w 0x7161748bf71a1a 0x45a1a7cd4108a1 0x1cac17e839f0962 0x330c6638d95194e) (w 0x14141c68d63164e 0x2e421b80ea8893 0x3284390839f01d7 0x8d2226cd950c22))) (q (q (w 0xf8c1ee8cc307ee 0x18dc2dd811488e7 0xe7c1aa80f708e6 0x3de0e68505071a) (w 0x61c19b84eb1729 0x39c4c8889f0fb2 0x1b943bf82b90376 0x3aa07bc0f70e0e)) (q (w 0x1f5c3c2870d1176 0x141407b82fd0dd6 0x2e416f40eb968e 0x1b843bd8437073e) (w 0x113407587030f66 0x3ca075c505071a 0x2d1c22480eb17e6 0x3ae282838d039a)))) (q (q (q (w 0x1e4006823917d9 0x3124174893717f6 0xf1c1048b5f1122 0xe3404c88d501d6) (w 0x13a42b340eb8a0a 0x104400a82f709fe 0x9cc0ae8a010192 0x34341748da304a6)) (q (w 0x235410488911a0a 0x21b457340f78132 0x1f0c382877d0d6a 0x3dc4d7853a8377) (w 0x2428282350aaa 0x236a16fc2c70522 0x1f5c4e884790412 0x11264a7856686ab))) (q (q (w 0xf7c2848355094e 0x2edc0a082df07ee 0x8443b38291058e 0x18c432980d51246) (w 0x2e42d985b50c76 0x1c1c3728c730572 0xf5c28287990faa 0xd5604c8009195a)) (w 0xa4416f88d50891 0x358400485050132 0x449894e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644497536),(1,1338782651207984607975840436797446),(4,16712081522),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(16,487301631484064890391735115939970007236679),(17,127242025229758921382625287),(27,157235464757270),(33,927808049665204302),(34,126033247002113479417102347),(35,11543896205),(43,8929264587446643253417),(61,1094496220117393614),(62,14362787991),(63,8486331036855090684078),(67,614090803558139176332473483398),(69,74962330121229603585056975),(75,127242468005662085500534803),(76,136905372688513),(89,7505377983709173572520184189345890),(101,1026919683100868776),(102,12618090910408166268998),(104,8892357563210903412904),(105,8892371100401084883138),(106,172627285393437),(107,131955220815950),(117,5050916747929332251002782570520691),(120,16617195854582279560451134473835200518),(121,117660227911766),(122,1558304301049856011),(123,5050919227133956735631570119286913),(126,14631002247),(127,3506304),(128,94908720547948935797760042),(129,131953945608219),(135,40712516295937867886692180168686452910),(136,157231907782670),(137,19193348118),(138,19193348110),(139,19193315342),(140,2213875024314650247182),(145,873790146729820294),(146,873792345753075846),(147,873796743799586950),(148,124804368777350),(149,14905419600110310195234),(150,25577393810344079191474197003519500690074068238353),(151,873793445264703622),(152,873797843311214726),(159,1026941126060867778),(162,1121529362619465917),(163,75264524642109967430238414),(167,12505464157712262592376789028041663730528502678870736306708584),(168,10847144907794660253702),(169,9150666051479267909830),(172,16711868611),(178,819750800968704134),(179,1035923583082487942),(180,1035927981128999046),(181,8633913992243559088167),(184,7302553858654636807934968194465862),(189,1053944579802652841),(191,68915671633582329186009230),(194,968376736571383955),(196,16644964481),(198,8634116679520659103951),(203,10994520702001000833034),(204,10994736881380184383498),(206,9187564043226314096814),(209,16644964535),(210,1053944579064430763),(211,1053937981860438154),(212,1053944578930204810),(216,569514684465951229848739561486),(218,1089999768187879590),(221,8043744288717974945806),(223,1094498969097773234),(226,75264524421406094945239169),(227,75264487703579776154984648),(228,4722830383870988599310),(231,3383424),(243,616566985831280373339390542018),(249,103916332548265),(251,13577348635934796931113),(254,1288161447306461263),(255,127008021798927),(263,131953543487662),(265,74962293182703810289180872),(268,2028404386284037923462673126735878),(271,117660294266966),(272,1085468127255666827),(273,282270278373146871828672757766),(278,569514684946034972119351558191),(281,9187564041576577097904),(282,616567288468509585279213224104),(283,1089971177462849682),(284,1089973376486105234),(288,569521334997426736627015286978),(291,9187564044872628699311),(311,129206509232267),(315,102266997989527),(322,1414243545174884402),(323,136345415245840),(324,1090003613324337321),(335,579425459663930110096941596806),(337,1292565532004139034),(339,13355951674954057736271),(346,136905372663977),(355,132503634895017),(367,75264524574549373869285505),(369,14794739153262386675778),(371,3948017612972643033105),(372,1121528810581655727),(375,1121529364297220297),(385,12027664488512367419398),(386,12027736546106405347334),(391,118761685377159),(394,1040455772629491847),(395,1040455773166362759),(396,963883583378350214),(397,1035941177416278150),(398,8486466158039662133442),(409,977399330868134008),(412,136903694917813),(417,12175256455500821782538),(418,12175328513094859710474),(419,12175328519691929477130),(422,616567288431679170618871972040),(423,1121529362619277496),(424,9187505489833484738763),(426,75264524439394649360752699),(427,130305953980587),(428,1053962173263995018),(429,1053962173398212746),(432,75264524637600868231209134),(436,1693419988130267192),(439,12766128801387346026574),(440,576509136654090295),(441,74962293205221808359006415),(445,83021718478895),(446,9150670556728431042760),(447,1504245711217672206),(448,856725237242064874335934046287),(450,594281949060714857087010840590),(454,136905439977641),(457,14942371661443848749073),(461,2028466291749516060052333485178886),(465,968376736504135827),(467,12470404365078758055954),(468,12470512451469814947858),(469,9187505471139035340972),(471,594281949060714857087010840593),(472,8597218666330316988586),(473,594280738806801738289658585130),(475,1035927981128999055),(476,1089990970954121427),(477,65894427117316265315844242),(478,1089988771796639890),(479,1089990970819895442),(480,1089990970954113170),(483,1425454),(484,2482304),(488,9150670556728431050952),(489,75264561576132708304060583),(493,3948017612972643008526),(494,1540279456911474758),(495,1540279456911474710),(496,1540279456911376406),(497,1540278906820018198),(499,69823436044572409723961478),(503,136904768684201),(508,122408203798455938494070850),(510,1085489020862628016),(511,1932092624492609558),(514,75264524660127115456823479),(519,9187568539678377894089),(522,3440768),(525,1558296054712647754),(526,1558296054712647706),(527,1558296054712582170),(528,1558295504352788506),(532,576511335945879578),(533,604188189753717388217981264050),(544,7261672156419722481872720093634607),(545,968382784086392978),(546,57491443542417847953778846112267059206),(547,569519219266561946583702241474),(548,75264524642103368279842945),(549,8590114830),(555,194620672491619),(556,194621209362531),(557,194621209395299),(559,132506722279609),(560,16242229475),(561,16242262243),(564,216198623187353614),(566,124806650757288),(575,66528171720760),(578,157234122432534),(581,576527280542253112),(586,3539072),(587,3408000),(589,13208413748962376736809),(592,13282160193960348811304),(593,13282196222757367775272),(594,13282196226605859799080),(596,132506856513737),(599,1121523315976298665),(600,1292580927314640918),(602,4094124056),(604,1080992019110232232),(605,1117020816129196200),(606,9150666051479267508390),(609,7708172342584394489531290641326106),(616,1418683914360578065),(617,3473536),(619,8590147606),(627,120410416210059),(630,1032477055560793586483304292378),(632,131957302050988),(633,130307833176236),(641,73449032767664997121982584),(652,9187451444436852465814),(653,940939013525417476616874319901),(655,827016490278240978391219650574),(660,549957784193497929607120731413282958934050),(661,846824135369716858559388114966),(664,74962293200719308108980422),(669,134706416484532),(670,12765561280206010277917),(672,1085468127255675049),(680,16711983320),(698,116010826260627),(700,4722884455657577693222),(701,576524531696156754),(705,14351864145614343323654),(706,120410415939723),(707,14499438098204019736582),(708,109412029908202684592807978),(709,14315123789751604543522),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,3449143),(714,31435871654542306642878486),(715,3514655),(716,3547451),(717,544999334170386520),(718,120408805597319),(719,157233853972505),(720,12550094864),(721,3481873),(722,72544183090806216125177899),(723,14499591248083033849922),(724,2351385),(725,3449113),(726,3416349),(727,70376529690716),(732,157244792987662),(733,3547423),(734,3187043),(736,3252579),(737,3252563),(739,66528171753532),(741,14647165200672710262850),(745,576493741612089370),(746,1288061932712206361),(748,3547439),(749,576487143736950822),(750,4722830383871055749134),(751,576493741612023834),(752,70730757467960454830981289),(753,252231819058159630),(754,216198623455821838),(755,3383643),(756,4722911480553876947000),(757,10588949044705714552854),(758,3547447),(759,1040432681274704047),(760,9150675063618673508408),(761,14942159963120948363279),(762,14497276099),(764,576524531562012764),(765,211692274780913678),(766,3350845),(767,846820508149126327687409426454),(768,157244792987670),(769,2028448957264014187361744988487686),(770,3318087),(771,14942313105852063088706),(772,396364600662245401),(773,1080944184179867760),(774,15052993570294320398402),(776,98967590600732),(778,3187019),(780,1288149352678023190),(781,3481935),(782,3514703),(786,3187027),(787,1116972981198831736),(789,576527279736946744),(790,74962293200719305290121384),(791,927843786410024982),(792,3449175),(793,188030850195478),(794,3514711),(797,3416379),(798,2842911),(799,3514715),(801,396364600662245398),(802,70374851321870),(803,15705358563),(804,136355079839911),(807,3800277003555106373646),(809,3449191),(810,8892357565410127970350),(816,132502762340398),(819,3481963),(823,157236001693722),(825,75263602093174969743147056),(828,414381198463688726),(829,1711429987989159996),(831,3449203),(833,1026942225639629000),(834,14497194187),(838,38688983926947801589170246),(841,1292566082363998234),(842,1558304301049831453),(844,91280688606910400382230542),(850,3383667),(854,38689869442725882091987023),(858,1414180314733232157),(863,1080977165501472815),(874,80273610948632),(917,963869287847886934),(921,1121523865262686420),(923,2454431560583041301546289728946210),(927,4722848418613416312911),(931,134706416525492),(935,1288079527045947421),(973,132505983885488),(1028,1094495120471548102),(1031,1360113478899417105),(1034,157236270161942),(1036,2941215),(1037,3449209),(1039,118761685901447),(1041,1094503917571219657),(1044,1089990971021189321),(1048,3481959),(1053,15200693644017212915768),(1055,127008023109834),(1057,113813078196363),(1058,13892804747),(1062,13892698183),(1065,157236270161934),(1066,11142315338119512449038),(1067,932354531118465040),(1068,8043712770668483002454),(1071,136355885252793),(1076,1044962122311065775),(1078,2580767),(1081,3481903),(1084,391843957598208026),(1089,1040432131183337622),(1090,3416445),(1093,14315123807345938333762),(1095,14430003350),(1096,132503769120943),(1098,3416411),(1100,127008023109774),(1102,136351321169966),(1103,355825057190330382),(1104,9187528005075795230806),(1105,16107184152),(1108,113812742455430),(1109,1035945575462789254),(1112,396364600662237198),(1113,100063142076470),(1117,8929260079443331440723),(1118,15503745190),(1120,132502896615590),(1126,134702658117778),(1127,100617059377294),(1130,16711983288),(1131,132505715417264),(1133,16174678121),(1135,11585037195888474431514),(1136,136351858475181),(1138,16174678125),(1140,132503567728809),(1141,118211392684167),(1142,113812742463623),(1143,1695939),(1144,8486484158686758821927),(1146,1292559484488859662),(1147,130307833036972),(1148,113809588076679),(1151,3122240455364105195389349438561857214248787978),(1153,2170465435547780508135207559380998),(1154,3416435),(1156,16175136877),(1157,1711471770840498284),(1158,1630414672786972770),(1160,16175136943),(1161,113810661818503),(1162,1666398390298755122),(1163,8633913992245169733770),(1165,837770697841705132),(1167,132503634903209),(1168,9150639005139001606187),(1169,11585073225236054728730),(1172,14020102016151365050397),(1173,13208332681418425950255),(1174,34156102421708652494954522),(1175,13651108582383788974135),(1176,118211393175753),(1179,103915594293390),(1180,96218677321870),(1183,3416427),(1186,916150591401302634678472015922),(1188,1745107),(1191,75264524660127665212825794),(1193,9150670557827942875336),(1194,1026940026482163906),(1196,1121521666105114818),(1198,1026942225236975816),(1200,1026942225773822146),(1203,1914089222441615402),(1206,1121529363693240532),(1210,1053962173465329862),(1211,129207314800838),(1212,136905573990569),(1213,100059182391311),(1214,100067235512335),(1216,1414162721406165018),(1217,133056142303399),(1221,132506856521932),(1223,1292566082363932698),(1224,3210003717241516040217),(1225,136903627784342),(1227,132506990739625),(1228,1630365194696540234),(1229,136905372786864),(1234,1040449725517127830),(1235,113812742455463),(1239,16443441365),(1243,11811659833),(1246,118761685926023),(1247,13893189767),(1249,1802329),(1251,69521204589670402503540930),(1253,75264635363109006095343816),(1254,16711909591),(1256,8486331036855090659496),(1258,15906570445),(1260,13208413754460270772294),(1264,70126220951341723301773506),(1265,1121530463808970968),(1267,136905506881717),(1268,136901479940246),(1270,1080992019110232231),(1271,1558296054712582203),(1277,1040450275608510671),(1278,136905372827879),(1279,157235464585233),(1280,136905573990583),(1281,299615645683329272013247643682),(1283,14942272563556993163270),(1284,819754099772031030),(1285,190221619183645),(1289,1666398390298886226),(1290,12617908281),(1291,132506923172013),(1292,100067437764751),(1293,1085463729074946190),(1294,7158129430352400441490),(1295,1666466567536140370),(1296,70374045990929),(1297,932356186829086859),(1305,14020102020550821240924),(1306,8929206035155875692742),(1307,896376796195283413657660768326),(1310,13208386729564038815782),(1316,8486322025257252274310),(1317,599232499886541710892159123602),(1318,14765711561),(1319,111838699131638170830815314),(1320,1044962122311000233),(1322,136901815623856),(1323,75264524642109965081100456),(1324,8929061901822569136274),(1325,132506923630797),(1326,75264561576132708304052391),(1327,1121523315976560841),(1328,70126220951343373106135234),(1330,9187568547375831818456),(1331,75264561580636860640370904),(1332,157236001693710),(1337,1612416766616059942),(1338,1121529912375042229),(1341,1769565),(1342,132506923172011),(1343,136903627743435),(1344,616567288431679170618536394952),(1345,1049465169229701254),(1348,102816686669997),(1349,73450729886136926427553966),(1351,13893156939),(1352,1044962122311327951),(1354,1040428282691272873),(1355,13208386729564038815814),(1356,851283146125410358),(1358,11585037213481465929757),(1359,9187564044322335940742),(1361,118210788769875),(1364,1612398074985767010),(1365,819750800968704143),(1366,8855486620551492485288),(1369,132506856521931),(1376,932356185218171014),(1378,113812742193227),(1379,14351864157160289263626),(1384,1612345298024734790),(1387,1089990971155439762),(1389,1040449725315375251),(1391,131953609793590),(1393,12618090910408166268950),(1394,129207314800782),(1395,157236269916174),(1397,8966090515553747280019),(1399,1103514961828012178),(1402,128106460790951),(1403,873796744135131270),(1404,14020102020550418202669),(1407,136905372786863),(1408,1040432681274695830),(1409,7158124910807975280774),(1411,69823804979453883109982342),(1414,1040455773166624934),(1416,2089335797133173826439968242941962),(1418,1080966169043017775),(1420,15369437304),(1421,1878064824006098994),(1423,11437499272096421175334),(1425,977399330801049742),(1426,1121514518809747640),(1427,132503702012077),(1428,128107534688406),(1429,136905573990589),(1431,127008760782983),(1433,1085496166949920910),(1434,1121528813870399654),(1435,33853612676369613555564610),(1439,1035947225669755014),(1441,13651113095330943262770),(1442,102262165332026),(1443,13824811023),(1449,113262180548635),(1450,131953878499355),(1452,163425616307353245215308726278),(1454,68915929865480813361356946),(1455,8412526042313250930856),(1456,56826413423925238221193362),(1458,8892172917825204510886),(1459,132502963724459),(1460,8523413693231168536710),(1461,1094503917571063974),(1462,101716571013289),(1466,136123913954134861145157962233594213646345),(1468,8744783630964809621698),(1472,56826413405907541311045770),(1473,56826413423925238221193367),(1474,8486321992267675230262),(1475,68915671597550781978534031),(1476,14832845001),(1477,102816551747638),(1478,972895731106365586),(1479,1040455770549117063),(1480,1044962120163614886),(1481,96768768532615),(1483,9187577558973266985127),(1484,6789226075725338370219),(1487,1121528813870096557),(1488,136905372336297),(1489,132506721837225),(1490,12765628834750780792858),(1491,62569069330520607659778214),(1497,1121499123834814637),(1499,136901480038566),(1501,118761685573767),(1502,132503836164269),(1503,136904768684215),(1504,1103483076057931942),(1510,72846193198358316763701416),(1511,96768768655499),(1512,1085471426528837808),(1513,8929061902373466046630),(1514,74962256293718159898493070),(1515,8597218683924583137414),(1516,8634058125027780444298),(1517,8744810635517526139046),(1518,1085467577835462710),(1519,927841582420713487),(1522,103366375415984),(1524,9187577552374452469943),(1525,1058464673581048006),(1531,16175112368),(1533,101167351849095),(1534,75264635363083714307678375),(1536,113810930253963),(1537,75264635363083714307678358),(1538,7158129430351393734795),(1540,247605237042488134778759692312),(1541,14020034461607131578397),(1542,1121529363692970134),(1545,1026919682966675598),(1546,1116991675178483832),(1548,16309338339),(1549,1089988765688963158),(1551,119857170538634),(1553,132503500611645),(1554,8412566580757278351528),(1557,1121528810917257389),(1558,6936818040514165268627),(1559,16242204859),(1560,132505916743856),(1561,72846193301954303540723881),(1563,122105197404640455812202525),(1568,74962256293718160435437736),(1569,8412557571359201657000),(1570,1026919682631073959),(1571,8412526040113757872262),(1572,102816686661805),(1573,134706416476340),(1575,136354072559709),(1576,846777896760860839),(1578,1116992770998689846),(1579,136901815558313),(1583,113643749955257346237980728),(1585,136904768676024),(1586,68915671629080378624761991),(1588,977390530680995974),(1589,932356187030143111),(1590,1121515614361501830),(1591,75263602219316446341030067),(1593,1288077326143430681),(1594,6936818046012461760659),(1595,1085495065290563751),(1596,968375087236792467),(1597,1040432681274720431),(1598,13892935819),(1599,69823878640316744065187990),(1600,16175169705),(1601,1121529360404586665),(1602,1121529364296949929),(1604,132506654736553),(1605,16175128745),(1606,127005338452137),(1607,66195846802871445708161179),(1608,1121529363692978356),(1609,1121530463204958380),(1610,11437499272096421175318),(1612,4722776353871411855374),(1616,98967590600728),(1617,1053941280395296874),(1618,1026919682631098536),(1622,14630215707),(1624,1974501),(1625,15385638432775879409711),(1626,8486484121854260568154),(1628,14361747479),(1629,8633913996085943459883),(1631,102260688764955),(1632,117660226895895),(1633,14362787863),(1638,1053874751552184335),(1639,8486331036854822174771),(1640,9150620988537844391975),(1642,1396163716999208998),(1645,157786026164253),(1651,8633913992795529773222),(1652,123617129618052973334986786),(1653,931004057450475642616636162104),(1654,1914089222441812010),(1655,1121530463808970936),(1658,8892294512816187367510),(1660,8892366571509669748870),(1661,8892366571509669814442),(1662,761945),(1663,1396207697397170198),(1665,1010267275345448851108805279782),(1666,132503299317935),(1670,136905372541104),(1671,10588949045255738941466),(1672,117653515919375),(1673,891425031574052344718489354278),(1676,1116996623987441784),(1678,16175161517),(1680,9187564044322940010673),(1682,13651135613328006242354),(1683,75264229273503114548084790),(1685,932341341543014539),(1688,932341341542989959),(1689,6107127824),(1690,72846193189353316532215976),(1691,3154345999),(1692,9187564044323208487091),(1693,1558308699096408093),(1694,122407096840666035289022479),(1695,1103503417291497651),(1699,8412697181297912905883),(1700,91276002557453276517949454),(1702,131956025983003),(1703,481935193209544718),(1709,1121528813870317752),(1710,981902378725490711),(1712,15571148995),(1716,8523413693231168274471),(1717,1053955568609878044),(1719,1080992567254687822),(1720,1080962878159519856),(1721,594245071879327059109264850984),(1722,1121529913448792245),(1723,1026919682966642856),(1724,108203104088588605979025455),(1729,11585672299652529979439),(1732,1288072928096919569),(1733,14352080346988189212690),(1734,963817604559265807),(1735,12482469904),(1736,1080966168439021595),(1738,981883686357368922),(1739,102258474082319),(1742,1035945570160394329),(1745,8929075414271926919334),(1748,6789212565475876470904),(1751,914281307998478358),(1753,72846414748459278966317232),(1758,72544183244008878073282700),(1763,102816686694576),(1764,74055635715979087561023695),(1765,1040450275608486038),(1766,136351992184938),(1768,8486349051803691532462),(1772,1121529913448792243),(1774,119859250151451),(1776,1121528813870317751),(1777,9187582062569740214446),(1778,616567288431679147526644490420),(1779,15771320344),(1780,1035937327380496551),(1782,1067478468093370536),(1785,14020579400460645400600),(1788,102816686710960),(1790,66196326490279354777616518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11360898815197d 0xbe44f18a1f090d 0x18c457183e307ee 0x11342d985b5120a) (w 0xf5c25384491986 0x1c32239c009073e 0xf5c1b782fd1416 0xcdc20d448d873e)) (q (w 0x12342288383085e 0x2b8c1f183f705f2 0x16cc2da88950c62 0x2641cf8473089a) (w 0xd543bf44738012 0x166435a43558132 0x9cc50582110c82 0x330405c82910da2))) (q (q (w 0xe7c23980b11986 0xd5600483d706aa 0x8440dd80630ca9 0x3cc14882c704e6) (w 0xd5404c87c70d82 0x25744488ac088e7 0x514003800d088e 0x129c1e783bf08a2)) (q (w 0x15442fa85570aaa 0x11420a2c40d05de 0xf344e643fd87fa 0x51416683fd091b) (w 0x264239840d07e2 0xefa239c0090a0a 0x26404f83c1091a 0xf0623980090a0a)))) (q (q (q (w 0x11b416684d50389 0x295c2ab825108c6 0xc6c2538de113c6 0x26f41f6838d05de) (w 0x3ca246c0090a0a 0xd5424682df85be 0xb1c2248cce891b 0x103407981bb0522)) (q (w 0x2640e68b47091a 0x3dc07541bb86aa 0x141452a8da302be 0x82417482910012) (w 0x3dc20683ec81ef 0x29546d1815f0636 0x2e4c68682e90522 0x14140dd83c70412))) (q (q (w 0x3de1e084730012 0xba41fe83d51401 0x6ee04c84510412 0x4c1668a7d0389) (w 0xbdc08783390aaa 0x1dc1c38a7f06b2 0x6ec11a80c7001a 0xf0423989bd071a)) (q (w 0x118404c8b8911de 0x3dc658845114ce 0xd5416f80090a0a 0xc7421b8dae821f) (w 0x1c14079877d0892 0x23bc087840d0826 0xd5423980b101ee 0xe340dd823481ef))))) (q (q (q (q (w 0x43e20680090a0a 0x43c3b38d0f0ba9 0x1b943bf80e70572 0xd5407b87070f86) (w 0x273207bc0990012 0x91c0ce410f888e 0x155c2b182cd08c6 0x11ea11ac40d094e)) (q (w 0x30b45c642479032 0x514593834f07e2 0x37b40a74145881a 0xb3416484ff0f36) (w 0x29942488145052a 0x207c0dd84510ac6 0x10341778551071a 0x2428280f7046a))) (q (q (w 0x26411a810f0132 0x141417785f501ee 0x34d2087c40d0012 0x2efc69c83611a42) (w 0x154408782911bc2 0x24282840d071a 0x2244616410f81ee 0x319406480130582)) (q (w 0x23546218273176e 0x5161488c2b190a 0x225432983810881 0x53e08b85b30b6a) (w 0xf1c1ad8375085e 0xf1c5a381b10ac6 0x13e417b838900ba 0x155c19c88ab0922)))) (q (q (q (w 0x514661809905de 0x5416781ef021e 0x24282838d0026 0x1dc46a80f7164e) (w 0x158c1ad41bb801a 0x8d627c838906ea 0x1f0c38284370701 0x16d444a86310bfe)) (q (w 0x2d1c0d881170b66 0x8d44a7838905bf 0xfdc2278959167e 0x51466180990376) (w 0xb3c0f783c7021e 0x23540048505002a 0x1dc07b8b2700ba 0x253c231405d801a))) (q (q (w 0x129c52b81bb8aae 0x43c0a2801500ba 0x24282838d01ee 0x22f40dd405d91aa) (w 0x6ee46a84a714ae 0xf1c66188a905bd 0x2cfc1fb8009129e 0x1e54477822c846b)) (q (w 0x235411a422d87ee 0x95445480ea846b 0x2bc11682350a96 0xf1c04c8411167e) (w 0x6ec02e82cf03de 0x43c0a2838d02ca 0x176004850501ee 0x158c5a3814f0361)))))) (q (q (q (q (q (w 0xf1c22888a9085e 0xbbc2ab88ab0922 0x2640b281bb00ba 0xe3408781451986) (w 0xb3c0f780090a0a 0x3f45c0405d81ee 0x2c9c04c805d000a 0x193c3e4405d81ee)) (q (w 0x2b8c47840af8eca 0x45c23485b50c62 0x34cc36140af815e 0xe2417c80630c86) (w 0x2bc02f8d11168e 0x934677855507ee 0xb3c0f7805d1b52 0x51466180990a7e))) (q (q (w 0x3dc59383c7021e 0x1760048505071a 0x2be3a7839f19b5 0x2a643958d950c22) (w 0x2641c6805d0582 0x24282810f028a 0x117a02ec0f7164e 0x351c15840eb88de)) (q (w 0x3ac06881c50196 0xa5c14a82cd0592 0x43c0a2809900ba 0x176004850501ee) (w 0x51402e820905d1 0x2428280f7021e 0x2662bf8d7080bb 0x1f32068c297052a)))) (q (q (q (w 0x1f6c3888771015e 0x19408b40af8afe 0x1ef41d787da81d7 0x3f62bf87110d96) (w 0x15942bf80af1005 0x362057c05d0abe 0x45a087c27f0066 0x2bfc52b414f80c6)) (q (w 0xa345e085548363 0x6d62b181b48377 0x9cc1f8824d1895 0x8b60738114838b) (w 0x8d603188f5022d 0xb26002800d0191 0xb7e1e280930c05 0x1252174c3b51349))) (q (q (w 0x2efc000431b8b76 0xd560e78696869f 0x33521b0c00d1809 0x203a1c0c5b50b26) (w 0x1cc093438d83f2 0xed60f08388875f 0x9cc0ae822f0245 0x57c24743c184ea)) (q (w 0x111e1cf84288883 0x21e2224c4b10221 0xe6a22fc21b01ce 0x22541508421032a) (w 0xbfc17d84350c76 0x27fc44f83db0b66 0xf6e19d80e900ca 0x108221ac4551001))))) (q (q (q (q (w 0x20c454b44618c7a 0x6a40398c0088e7 0x1a141ac448d834a 0x3a4230874e86b3) (w 0x12c631f8ba488c3 0x13562538d6113c1 0x5e0088015002d 0x112a27ec39f0839)) (q (w 0x11343bf450980be 0x19fc20a444d8c02 0x153606084d68a67 0xf8a2a7c4130971) (w 0xd542b845698c6a 0x16c658d849686ab 0x10c421080f501e1 0xbfc17d88950866))) (q (q (w 0xcec34684970e7e 0x5545e7807881e3 0x11942bd40f5919e 0x48426542fb88d6) (w 0xb440784121823a 0x4841cf868d05f6 0x3c619d8497127e 0x45217dc0e90b3d)) (q (w 0x259c26944219a22 0x119667a899a8867 0x1caa235c2951ae9 0xb3a2cfc2c10586) (w 0x199c26945bf852a 0x136c2bf83548b8b 0x7a41db81e486ab 0x180641884d2876f)))) (q (q (q (w 0x8da301c0e909ad 0x158c07940a5814a 0x18a617c8578846f 0x1b8c38282fb043d) (w 0x3cc3b280ff0b2e 0x11943e8421f8afe 0x129c2a9829508cb 0x94423246378fa2)) (q (w 0x2acc50c838688cb 0x356c53085010c7b 0x12243ca863708ca 0x87c3e687d1094e) (w 0x1f32232c0f30ac6 0x20ea31bc21f0412 0x73c3434641839e 0x224413c86408c87))) (q (q (w 0x322428084910b3e 0x11942be8c1b0c6e 0x119610f87cd01e6 0x15f428084910c81) (w 0x82467d46378412 0x18dc14186e28c9f 0x18de10f87cd0eca 0x2e841d5859f059d)) (q (w 0x193c10487c70336 0x3cc31b87d10c9f 0x18de232821f0f9a 0x87c3e6864f01e5) (w 0x119431b85250fa2 0x11960798c2f0f9e 0x3ca245c2830915 0x36340ea4637985e))))))) (q (q (q (q (q (q (w 0x33ac3e8464f83de 0xb3c13c82950ca3 0x242a32ac72b0b3e 0x60c3e882cf1836) (w 0x13e424886550966 0x24c210465589b2 0x295c10e87d1122a 0x50c0a487c91206)) (q (w 0x19c11d81d70bba 0x83432786c10e56 0x1e4c3e281ef0416 0x1f3c10f87cd0eca) (w 0x12542dd85d90c6e 0x11943a584150cfe 0x115445086508127 0x15943e1833b098a))) (q (q (w 0x136432a8a8904f2 0x24c28084ff0922 0x1f2c3e7821f0f9a 0x199c0e786970d0e) (w 0x3cc3d8823709a6 0xc7450c8b908127 0x262c55982eb070e 0x1404049879501e6)) (q (w 0x24e25f821f0f9a 0x3cc04985630f95 0x124460d86408127 0xb3c13c84a70fa2) (w 0x1f3404984ab0b3e 0x45a11bc0f3043e 0x16ec2a28d111a92 0x73c24a86870bb2)))) (q (q (q (w 0x8dc0f78c1b0fa2 0x1244232874b0eca 0x1f3404984a70fa2 0x18046bc4237843e) (w 0x1f242b187cf0f96 0x3cc0498491046e 0x24e232874b0eca 0x8de2be805d0fa1)) (q (w 0x157c10f87cd0126 0xcec219409381e6 0x87e18d811481e7 0xc6e35c8d890df5) (w 0x75c0ec85a51629 0xd0e1af8342863b 0x22408985a901b9 0x3fa044c3a9011e))) (q (q (w 0x14942d740dd87fe 0xffe15c89908753 0x2bc5248789030e 0xc1c3e68189177e) (w 0x1c4418483310616 0x1e22184c44f0dde 0x71c0578cc30cf2 0xf540c487db1402)) (q (w 0xdac18482f712c2 0x1fac3d3842f089e 0x40c5aa41c7866e 0x1f3420681888613) (w 0x11441fb83090c12 0xe1c1c482f9038e 0x18c03287570f7a 0x71e02f86cb0dde))))) (q (q (q (q (w 0xc2e05683c5020d 0x4b401981730109 0xaec15e80ad1ae6 0x1cd43d2810b020e) (w 0x15943c440338fd2 0x4b63ed82b9010b 0x1c44085c41f0216 0x1ff40ca808486d7)) (q (w 0xdac21b87db0ac2 0x1b2c388805901ca 0x16cc2d68895008a 0x71c0728059022a) (w 0x22c2022c7110d96 0x36a042c3270642 0x11443e683f70172 0xfec06d436b939a))) (q (q (w 0x4b408444218172 0x1c4421c80ad083e 0x16cc44a85ad0dde 0x1fda096c1c7022a) (w 0x2a4256858f0602 0x9e44b080db0aae 0xcc47f87db0102 0xfcc21780b1083e)) (q (w 0x1f3420389cd081a 0x1b2c3f587a70e6a 0x11429f86ef0e22 0x16ac2d988950b5a) (w 0x4542db85a30b6a 0xbe417186390c1a 0x169c3108397113e 0x1fa43d28189025a)))) (q (q (q (w 0x25841b54433838e 0x282c2ab87db095a 0x3641fb83d904f2 0x2e43f587a701b6) (w 0x41c2b5810481b3 0x160c05480d90102 0x227c21982ff0a3e 0x222c310839706ee)) (q (w 0x1fa439a87a50b4e 0x11437787110d96 0x16ac2d988950b5a 0x4542db861b0b6a) (w 0x1160c4812d038e 0x10bc4b0841f0fb5 0xc7c04287cd139a 0x16cc44a87eb0f4e))) (q (q (w 0xd9408540d9822a 0x225406c804506c6 0x71c08a85b30b5a 0x1160c486ef0e22) (w 0x172c01880ad0841 0x36630f86230b06 0x41615d82bd0b15 0x1122022c3090089)) (q (w 0x1154401410b8172 0x2e2420b855d068e 0x2ab43de837908ee 0xd7c19b8491096e) (w 0x1ccc5c4412d8fee 0x12b409642bb85da 0x16d432980450576 0x11440e38309022a)))))) (q (q (q (q (q (w 0x3f2096c1890826 0x5c422d84bf027e 0x169c303865b0c96 0x1e9430483f707f6) (w 0xaee3f587a70fd2 0xaf64e6840d0481 0x1e9c28282bb0f9a 0xaee3fb853f0fd6)) (q (w 0xd1c32d845502e1 0x11241fd839f0b4e 0xaf43e680b90c12 0xe3c1bc82bb1006) (w 0x1e9c3f487a506ee 0x14fc37786cb0fd6 0x194c022835f0312 0x71c18481150b6a))) (q (q (w 0x282a15dc7f7025a 0x2141cb80d90742 0xf0c04080da81b3 0x41217fc0ad0616) (w 0x5b405485771b16 0x11dc47f80db0982 0xca4193832b08f6 0xbe405882ff166e)) (q (w 0xe6428283ed07e2 0x10bc291841d069a 0x1f344e6840d1396 0xaec1a1834501b2) (w 0x1fa439a87a50fee 0x1bbc38886cb0fd6 0x16b4022835f0312 0x16ac2d98885112a)))) (q (q (q (w 0xc2408a85b50ca6 0x1f3215dc12d038e 0xe3c04287bd107e 0x20fc06c87cc85ff) (w 0x1cd43d287bd0686 0x1bbc38886cb0fd2 0x2254022835f066e 0x4542da85ab0b66)) (q (w 0x36615d81c70612 0x8c401845d1ad1 0xe7c1c280190062 0x1fa439a84170736) (w 0x1f3405c83770e22 0xcac09f87da8657 0x2e4304844907ee 0x16d43f587a70f9a))) (q (q (w 0x2ac6b9413f822a 0x23fc06d805b02da 0xb8c31c84070066 0xe7405a80310046) (w 0x1ec20e8803088a 0x273421789610fb6 0xddc1bc813f07ae 0x4b415d82ff01b2)) (q (w 0x1e9c3f487350f4a 0x1bbc38886cb0fd6 0xd7c19b81890a7e 0x16cc44a85ad008a) (w 0x16dc2d185b50b56 0xce0e38309022a 0x1e242b1856501f9 0x10e41bb81090572))))) (q (q (q (q (w 0xbfc2e58397015a 0x1c4436587e90f4a 0x1141af83370dde 0xc2408a85b30b5a) (w 0x185430f8617038e 0xaf42b28b8880b7 0x10843c487cd139a 0x41c08480810572)) (q (w 0xe3c2e580ad0872 0x1e9c3f487a506ee 0x16cc2d687110fd6 0x71c08a85b50b56) (w 0x15dc0b681048103 0x116c20e84c10112 0x258429185050fb6 0x10344e5842f069a))) (q (q (w 0x11ec23b87cd139a 0xca41938321010a 0x2041cb831f05c2 0x170c30f805b0fee) (w 0x1cd430b86150b82 0x1b2c3f587a70fd2 0xd7c0c486ef0e22 0x16cc4428895008a)) (q (w 0xc2408a85b50ca6 0xd043fe405b838e 0xd344b0855b0fb6 0x41c0568b37063e) (w 0x1e944e6840d085e 0x1bbc3f587a70fd2 0x16cc2d6835f0312 0x1640e38309022a)))) (q (q (q (w 0x16c01986cb0e22 0xfec1ef4081808a 0x2e40428b370616 0x1fa43d280810f9a) (w 0x16b4022835f0dde 0x4542da86310b66 0xcc02c81c70612 0x206365871100b6)) (q (w 0xcfc3ed85610ff9 0x1140408085867a 0x42a040c05b0066 0xc2c1c187cd05f2) (w 0x2143de8b37107e 0xcc02c808105fe 0x4542d985ad00b6 0x11419b835f0612))) (q (q (w 0x71c36587110dde 0xa82019c7e90f4a 0x18ec44a88850986 0x1e2415c88530b66) (w 0x1162ad855f0ffa 0x310c6b8824f04e5 0x16616181550fd6 0x194c33f80b30f99)) (q (w 0x1bbc20a83f70802 0x9e440281890be2 0x310c6b88273051a 0x14ca02dc8030fd6) (w 0x99c52e89450312 0x16c0cd82b10422 0x158c40187fd08aa 0x57c3fb81550abe)))))))) (q (q (q (q (q (q (q (w 0x2a8c3e6405b80b2 0x15e4223842905f2 0x21614881888103 0x1f6c3fe84370101) (w 0x31d407c8563010a 0x1c4407087f70282 0x157c0af880300b6 0x7a202cc0590336)) (q (w 0x182c025819b0402 0x1660ae805b00b2 0x9cc3fe80850101 0x157c21b88030ac6) (w 0x3843fb80fb0fb6 0x20414583c08103 0x1e9c02c8c431ae2 0x5540af81410fd6))) (q (q (w 0x31d202cc05b0e22 0x70c6b8405b98a2 0x20612781e516da 0x16602c89e90345) (w 0x216145828f1ae1 0x204158804b183d 0x9ac3f5856502fe 0x66c09c805904d2)) (q (w 0x3c43ed4081810a 0x30c062860a810b 0x16c1298d708113 0x182c138815517fa) (w 0x312402c87a715ee 0x78a02dc0810346 0x310c5ae8c57054a 0xac0128271044a)))) (q (q (q (w 0x1e9c624805b000e 0x68c04080590fd6 0x1e9c5ae81e480b7 0x16c0cf800d0fd6) (w 0x2ae0408271044a 0x11f43de82f91445 0x16d444a86530d2a 0x21143de40ad8b66)) (q (w 0x1154056811100ca 0x38402987db0d96 0x200c2b287110ffa 0xb0429b85630562) (w 0x1fdc6248bfd1ae2 0x504136815f02aa 0x68c02d819f0156 0x16602c80b10102))) (q (q (w 0x233413980b10909 0x16e02c878904a2 0x2061458b970345 0x1244164840d177d) (w 0x9cc2da865308f2 0xa2c0408a5d00b6 0x68c00681410fee 0xbe41c487bc80b7)) (q (w 0x194c3e6847d05fa 0x121402d85b50112 0x2c416781df0e22 0x2ff452e827304a6) (w 0x1e240d182911bca 0x1fdc401845500b2 0x1c3a02cc7fd0282 0x1714265405b886e))))) (q (q (q (q (w 0x3346ae83e08103 0x5041e481d68157 0x2ce0e584f2815b 0x175405ac86d01a9) (w 0x81c54a40c38436 0xb5c26287a081b3 0xcd425c40fb85a6 0x3f66f28553026a)) (q (w 0x15f44018009100d 0x1c41bf41058afe 0x4260318468820f 0x31ba085c9cd0191) (w 0x324425c82ed066a 0x32a088c2250462 0x564064412d8406 0x371a093c22f024e))) (q (q (w 0x6d4088413f84d2 0x8c40a2813f1906 0x49c01680c504da 0x2d0c3ec40c584d2) (w 0x31b42aa41278fba 0x143c1cf8126827f 0x5161e783be824f 0x31b42aa8d3f0215)) (q (w 0x9a411780c5000a 0x2b5c0a28554818b 0xa4c2598c908217 0x9d463f8a5c82b3) (w 0x8c4065829302b2 0x45a065c0c5044a 0x8442e941598172 0x11a20bfc0b104e6)))) (q (q (q (w 0x23bc3c841b5968e 0x14dc2158a74838f 0x10aa0f1c28d0452 0x2bd428042318a96) (w 0xd3c59f838884cf 0xa36634838884d3 0xd3c540840f17ad 0xac0af81df051a)) (q (w 0x55462142938002 0xa9613a82731892 0x300c580851714b9 0x4148827504e6) (w 0x1dec24287028577 0xaec05880ff0b2e 0x2d7c0aa8ce685c3 0x1c4421b804485c7))) (q (q (w 0x1162ae87db1a9a 0x78c1718509126d 0x23542ad855d0c8e 0xa4416785ef0162) (w 0x94c6f241e38002 0xb3c0f18da317fa 0x78e00082910bde 0x2ab2134cbd704d1)) (q (w 0xa341a782931bfa 0x379429c826918f2 0x9b40af8bfd03be 0x414888d50056) (w 0x31f40924269840a 0xb60f68389005a 0x22f40168025075d 0x2740dd824d01fa)))))) (q (q (q (q (q (w 0xa441348bb717a6 0x14dc609402d8002 0x140c5db8bfd03be 0x78c1028201005a) (w 0x235429f82bb05c2 0x1aca016c0010522 0x1aec36486c3153a 0x11a42d980630c76)) (q (w 0x156c0a080b10c32 0xe2207ec3c70aba 0x78e2a981258906 0x11a2134c0010522) (w 0x226417c80dd1a22 0x2c41e383f70712 0x496092834e81bb 0xa440f7807f01ba))) (q (q (w 0x37613681410002 0x1ac435985a51321 0x3f40fc8b1510ae 0x9a41c4853b0ab6) (w 0x11d415983c70822 0xa4406e8125059e 0x18c02240fd8002 0x104413486cb0a76)) (q (w 0x41e3812501fa 0x3f60f989d0808b 0xa4406e82cf008a 0x9a2022c26d0002) (w 0x4d40b380011bc6 0x3742022c02b008a 0x376136829101fa 0x1dc027883f0591)))) (q (q (q (w 0x94c06e40fd8056 0xa4407e8dd1172e 0x116000804504da 0x23e205ac0b50909) (w 0xa44466813f17f6 0x45db809d01bb 0x3740004045808a 0x1574361409d813a)) (q (w 0x1b24359892d086e 0x21cc0ec80630d96 0x16946c8829d0bee 0x333418e40dd962a) (w 0x32cc2e8416783a6 0x103466041d382ce 0x136c031867308d2 0x74c3c487870d76))) (q (q (w 0x8440a082b301ba 0x4206851881bb 0x1aec660810883e7 0x1c14031815884d3) (w 0x74a0acc6b30da2 0x175c2cb81590572 0x29540f7826902ce 0xd4403b812482cf)) (q (w 0x297c2b38961085a 0x5400685750142 0x8e452e8463000e 0x23540b3824b01ba) (w 0x84413a8141078e 0x7cc000829104e6 0x58c45440dd808a 0x156c52e8c0d0906))))) (q (q (q (q (w 0x11413a80dd04e6 0x2f4a022c0010522 0x1eec0eb81410ab6 0x17942db819110e6) (w 0x1c0c5a98b47045a 0x1afc3bd80010522 0x37601683c7008a 0x2d4c5a386930459)) (q (w 0xa4416782b30e06 0x83c06e41258ef6 0x1140008211024a 0x6d206ec02d078e) (w 0x9cc5db80b10282 0x414886bf01ba 0xb601683c7008a 0x246a022c6bf0369))) (q (q (w 0xa3c099813502f2 0x29540c08dd881bb 0x4d45e98133058a 0x62414780dd176e) (w 0x62401640dd805a 0x27bc2418ac4824b 0x3f43ed8c91086e 0x274413985610ab6)) (q (w 0x237c10887fd176e 0x16cc31d889501aa 0xa441e38063022a 0x10dc27640fd8d96) (w 0x4543fe87db0b66 0x17c291855b0aba 0x2e9c49b8b971bca 0x3f410082cf0bde)))) (q (q (q (w 0x4e43888b550572 0x3f63d387890522 0x2f5c455832f177d 0x9bc0ef83890112) (w 0x94c139805914aa 0x57c0ae824d0a6e 0x2d202cc29117fa 0x2edc13a82110162)) (q (w 0x120c4d340898522 0x1646f18553172e 0x35c438882910112 0x3743de878901fa) (w 0xcd44f64059824a 0x8a44f3846b176e 0xb42bf80588113 0x1f7a02cc0f7005b))) (q (q (w 0x1e343678d8309a2 0x3762ad855d0afa 0xa2c1668a171829 0x360c06a821104e2) (w 0x18c11685b30c76 0x15f43c686cf0e2a 0x4962be8c1481fb 0x166016805901f9)) (q (w 0xa445db809d04e9 0x292a02cc0590002 0x89c114824d19de 0x22a204ec29104da) (w 0x2aca07ec0c907d2 0x1dc0b1c387099a 0x37844fe80fd001a 0x9cc03f8d210056))))))) (q (q (q (q (q (q (w 0x274204ec291013a 0x2954125825319de 0x311a04ec291013a 0x9cc4e8802b173e) (w 0x3f45de8da881fb 0xa4446a853f14aa 0x3f41058c4481fb 0x27604e829111aa)) (q (w 0x175c2cb822d02b1 0x17c0b140fd83ae 0x2a4427d826901fa 0x269c4c186491bd2) (w 0x5041e381ef01ba 0x269a06ec09d0002 0x27406e85010c92 0x16601683c700b2))) (q (q (w 0x27603182871a21 0x16601682c700b1 0x406ec57d0f81 0x1eec20289d081fb) (w 0x18ec14288df0422 0x2d4c5a3822d0b66 0x3f41488703058e 0x1edc3c883c7005a)) (q (w 0x135a02cc0590ef6 0x2c426b416382fe 0x1641488d0504e6 0x2f34016800116a6) (w 0x2fdc0008a55058e 0x59e01680590412 0x59c01680f701f9 0x14c42138c3081ef)))) (q (q (q (w 0x57c27583830976 0x140446084ff0c92 0xa2c1478b5f0522 0x2faa0b3c20917ee) (w 0x2fa425d88d70662 0x13fc2808bf709d2 0x2804118856682ff 0x5fc323862d0466)) (q (w 0xb1c5af8d0504a6 0x14040e384ff0396 0x3dc0b388910bde 0xb402c820917ee) (w 0x2a2c6418110805b 0x1661488a551ba2 0x42c0648b251501 0x76c2b28c7518da))) (q (q (w 0xb045f280890a72 0x2ff40ae815f188e 0xa94062827102aa 0x22614888d51892) (w 0x27b207bc02d0346 0x2c9406282710906 0x155c50081c507da 0xa440c2840d0216)) (q (w 0x1d1c4d7410b8aca 0x1ec2088cde30a76 0x269c02286e10172 0x4445cb85530906) (w 0x3dc14883c70282 0x11601681a30216 0x3165db80c504e9 0x68c02280f78522))))) (q (q (q (q (w 0x116016855f005a 0x3782085c55f0059 0x224403f8c2d18da 0x321462382c117ca) (w 0x32c63282730216 0xa4446a80f71856 0x346203fc045005a 0x7fc06440f78afa)) (q (w 0x31940588c2d08d2 0x9c41398dd10282 0xb3c09e822503de 0x459380f7024a) (w 0xb403f83c70512 0xaa42a0410b808a 0xb4085889101ee 0x42e03f8001008a))) (q (q (w 0x1fc022816701f9 0xe7c07484488223 0x1c543ef80b900c6 0x15f411b86cf0de6) (w 0xbe419884bb1b66 0x13bc275856512ea 0x494166850109fe 0x3f4000828f0516)) (q (w 0x42c08883c7020a 0x1fc0008045005a 0x2e8a016c02d0abe 0x30c417b40458966) (w 0x2e62388dec80ff 0xd8207ec4090665 0x32c44a9410b8022 0x5562fa89c68223)))) (q (q (q (w 0x84a0aec55114c9 0x14454416785d6 0x6162bf85f882ff 0x2aa0d1c2d505bd) (w 0x154454040ab87ae 0x7162a8834c836b 0x6220e3c5f50481 0x16042f440d181a2)) (q (w 0x59e179816683a7 0xf1a0f9c57d0751 0x81407a41ff8412 0x2c1c597889881eb) (w 0x89615b8af88427 0x1c411680e7131d 0x8c62be8000844f 0x1e3449082b9044d))) (q (q (w 0xf1c11887150aca 0x91c6394227805a 0x15943e8878d05fa 0x1bcc0a0826b1652) (w 0x70405981e51122 0x13fc24887fb0c5a 0x25842808c330952 0x10f401687af0e2a)) (q (w 0x89c1048bf7087e 0x42be80010312 0x270c45840b38ac2 0x1fa113c06505fa) (w 0x13bc21687d1075a 0x18b4085804f044e 0x57c27f80790ff6 0x61c2ce81e503d2)))))) (q (q (q (q (q (w 0x360c150875b113a 0x8b407385b30c76 0x15943c682c70572 0x1c5436780650ac2) (w 0x2cc01683770de6 0x1ebc3f980010312 0x200203fc0010afa 0x2ce38a87df0d2a)) (q (w 0x1f7c62782e71001 0x42e2be87150d9e 0x89e000807f005a 0x89a118c57d0fbd) (w 0x40c4820b142e 0x282c28385768417 0x1c54627878d01aa 0x221427f84d90afa))) (q (q (w 0x45c2d9863b112a 0xacc12582730162 0xa2c03f823117ca 0x62410582c7024a) (w 0x1a6406a42278002 0x16cc2db863b10e6 0x15f438a878d15ce 0x8c40f78209078e)) (q (w 0xb1c092828b00fe 0x89c10580010312 0x82c2b1810a8417 0x82e03f8001005a) (w 0x82c082855b0215 0x1fe03f8001005a 0x1fa085c57d0d9d 0xb4000810b00ca)))) (q (q (q (w 0x1fe2be878c8003 0x2c646d48c4504e1 0x82e00082910a7e 0x452113c57f0065) (w 0x1b2c03281fd0206 0x15fc3884103805a 0x8ce1c8802c83fb 0x39c0b1c2b902c5)) (q (w 0x89c14882330d66 0x8ce0168b450002 0x1c443c48b5502c5 0x89c00082910466) (w 0x1682119c56302c7 0x8cc01686c91a9e 0xddc35986b7168e 0x58c062815f005a))) (q (q (w 0x40a119c0010522 0x75c2eb85970722 0xf1c5a382330282 0xa440b180c502be) (w 0x40e01683770002 0x2ecc52a82c10415 0x7bc08142338002 0x58c062815b0466)) (q (w 0x162081c0010522 0x40c0b180010112 0xb042af83d280b3 0x58c062810300b2) (w 0x82a02cc0010522 0x8244488d05177a 0x226000829100b2 0x22413982bd0191))))) (q (q (q (q (w 0x3d403c8011001a 0xddc1048d0d0bde 0x16429f8b19005a 0x226000829117f6) (w 0x402e837b0059 0x31602c8209078e 0x2d1c06280ad04e9 0xddc0f78209078e)) (q (w 0x402e8291005a 0x22450d402d80b2 0xb452a81bd00b2 0x30ac06540ad8002) (w 0x164148853f1632 0x29541258bd10002 0x3160008059005a 0x326016850100b1))) (q (q (w 0x4fc0068a7d0351 0x82c044825303d2 0x3242598a9f0466 0xac0168a5500b2) (w 0xa44062827304e2 0x2b44e840898002 0x3144cd80890266 0x41488059005a)) (q (w 0x241409388ba8003 0x5e4644402d8b62 0x1b9405b876680b3 0x16602c81648113) (w 0x2b652881811529 0x452062c2830fbd 0x17ea064c5b91bba 0x13c1ad40cb816e)))) (q (q (q (w 0x1c006807881eb 0x49e103812c8207 0x1912096c243186d 0x2934088413f80ca) (w 0x58e000809282b7 0x24c20bcc39907bd 0x14820c0c3071086 0x20fc1dc420b8a96)) (q (w 0x8ce4b083cd12ba 0xc6408181451719 0xa624781ed0052 0x248a0a2ccad1bb9) (w 0x16cc31d8c95136e 0x121211bc5b50b26 0x199c26242398bd6 0x2b9c53486fa8483))) (q (q (w 0x92e02e81fc848f 0x20fc1c4804f07cd 0x8423b404f903e 0xa0c00086fa8043) (w 0x9ae2ae807a84d3 0xbba134c2690da1 0x5b423c426d8a0a 0x11543c2426f82ee)) (q (w 0x2e143b742718f0e 0x9d619089d884e7 0x1292142c1dd14f9 0x173c0cc42878cbe) (w 0xa2642685788333 0x2aa2145c667146d 0xdf41c3428d8922 0x1b0c69286ce851f))))))))) (q (q (q (q (q (q (q (q (w 0xb601684968523 0x23e2149c0630d95 0x157c6174025804a 0xde5638036854b) (w 0xaee597816117a9 0xb1e24481830979 0x1bea164c23d0a51 0x1bf415b800119d2)) (q (w 0x14a215bc6f50e12 0x317c24f8a03047e 0x139429285810a8a 0xadc14d82be85bf) (w 0x181c2fe82df0486 0x19fc27284e30c1a 0x1c2420a85c703e6 0x6142c086ff0dea))) (q (q (w 0x158438342b78a4a 0x193422b857b073a 0x90c2728a030b22 0x1bd438485c703e6) (w 0x61438785810dfe 0x151c2a181770a4a 0x190c292859b0b02 0x1b420c2c7150b02)) (q (w 0x1a1c19382b70806 0x1c542c08185039e 0x9a423f83f714f6 0x2438a41858e2a) (w 0x11b459a42698afa 0x2aac47542b7988a 0x1a0a15fcb0d160e 0xe0c027818d1046)))) (q (q (q (w 0x121a0c6c07b0622 0x11c1ba420b8416 0x1246de404781ea 0xb2c612404980aa) (w 0x2c3418883b480ab 0xb7e05b860281eb 0xf1a170cb670761 0x20c06f42e383ca)) (q (w 0x129c63b8b348107 0xbfe141826285cf 0x43b985d50de1 0x1c4c08284950b76) (w 0x99c1c443078f16 0x4cc2f0426783d6 0x7ac57a83888613 0x159416f87dc8617))) (q (q (w 0x43b98713060e 0x49a082c6f1020a 0x49e63d85ef0452 0xb7e37985250b35) (w 0xb7c183c55b0209 0xd2c41f86eb05bf 0x1ba436f895507ee 0x1ac218cc6e1081a)) (q (w 0x5cc0d6812b0726 0x13dc26482450a5e 0x124c26d859b03a6 0xfdc37386dd0da6) (w 0x134c33381cf0ce2 0x103437986ed0afa 0x4443774173866e 0x102c206836d02e6))))) (q (q (q (q (w 0x1bac37486df12aa 0x74e42986da82e7 0x17c2ae855f0dca 0x12542dd86e1070e) (w 0x5cc20686f30afa 0x20c413a802082e7 0x124c2cd84d30a4e 0xfdc1eb86e70b02)) (q (w 0x1ba436f895506ba 0x86082840d0de6 0x131c12181af0e6d 0x1a5c33385430ae2) (w 0x73c26983c50d0e 0x15f423f81f30af6 0x1b4c08884d90a4a 0x1154379835d0dba))) (q (q (w 0x8437741af8dd6 0x5cc0828455035e 0x103420583f70dd6 0x1bb437486df12aa) (w 0x36cc0008a188043 0x1414231808b161a 0x20fc1a48899081a 0x1b7c4aa86e10042)) (q (w 0x21540ff41738dd2 0x7bc376855f0db6 0x41444c805f1b66 0xd2424a85d902e6) (w 0x25543708021107e 0x26620b9c6e90dbe 0x5cc377815308a6 0x1bb420684d30cce)))) (q (q (q (w 0x8441f83370622 0x15f437940218dc2 0x86206802102a7 0x1bba0b9c16706e5) (w 0xd2c41f81730632 0x255420686e10042 0xb7a010c6e90dbe 0x5ce20686eb07ee)) (q (w 0x1bbc0b384e902b5 0x1b7c4aa840d02e6 0x190c2a141678dd2 0x156c08285250afa) (w 0x124420686f307ee 0x1ba436f895514b6 0xe742de8a4e82e7 0x14940dc8a030b16))) (q (q (w 0x7cc21b86d0835f 0x1b743698243035e 0x160420a867f0dce 0x181c16441af82ee) (w 0x15c421884e51406 0x1b7436981af0ae6 0x73c34b85250dce 0x5dc2c084150cfe)) (q (w 0x1a1c2a18de7093a 0x414292847f039e 0x1b7c4aa835d07ee 0x59c23a84bf0dd2) (w 0x1bbc20686f30b02 0x1b620b3c55b02e6 0x19435841738002 0x124424382f91932)))))) (q (q (q (q (q (w 0xcec0e786870a86 0x118c37285250afa 0xfdc2af8565020a 0x59c376840d0de6) (w 0x242437741af8042 0x150c1aa85710922 0x90e2ae81048373 0x1bcc1fb81b90a4a)) (q (w 0x73c34b8687081a 0x1b6c25a81670dda 0x1034379857d035e 0x1b440328d4e835f) (w 0x6bc0dcc6e50d62 0x6be0b386ed0042 0x1ac2122c52506a9 0x9d637780210722))) (q (q (w 0x143410d82171811 0x194c33f822504de 0x14940e784150d2e 0x41422a857d08fe) (w 0x1bcc37586e70da6 0x85c2ae81b8842f 0x1bb401081af0db6 0x6e61fb840d02ce)) (q (w 0x136422a833b0481 0x44408286e509a6 0x1bb4375855f0aca 0x8420586f30afa) (w 0x59c0dc8275035e 0x157c0824021881a 0x6be379852502cf 0x7c40c980370b15)))) (q (q (q (w 0x1b4c03385dd0392 0x436c86e70dba 0x109c5c440378d62 0x114427981111262) (w 0x8436b80370dc2 0x1bb42be84950b76 0x1bcc13e82810dd6 0x9e459380010db2)) (q (w 0x15c426c8c80806f 0x82415982c116be 0x9e459380371122 0x73c34b81af0dd2) (w 0x41201bc6f30afa 0x2c42af83f30c52 0x244436b814b04c6 0x1a1c01b85450922))) (q (q (w 0x1b6424a81cf0bda 0x1bcc2be80210002 0xde0d786eb0dda 0xda033c02108a1) (w 0x12d42b940378ac6 0x73c34b8451085e 0x1b6c379857d0042 0x156c1e84037806e)) (q (w 0x1494082811113aa 0x44601086f3006e 0x60657581810da9 0x157403d881f0222) (w 0xdc292810508a2 0x273401bc6f30042 0x71c13582ee80f7 0xdc01086e900f6))))) (q (q (q (q (w 0x4460c082ee80f7 0x1cc36b85dd02e5 0x82403b417380be 0x29fc0f7838702e6) (w 0x1bac03bc2f707fa 0x207c08881e700ba 0x1ba403d86df0042 0x30640df4173806e)) (q (w 0x6042af82768303 0xf341ea89930aaa 0xdc010845102e6 0x32842ca866082e7) (w 0x419c86d902d2 0x155405882f904f2 0xf341ea899307da 0xad4228881f0dd6))) (q (q (w 0x57424880770042 0x17408881e702e6 0xdc03d8451103e 0x8436f86e90dd6) (w 0x13e188804e806f 0x28d203bc8090319 0xfb41e6807701a6 0x4fc358407788a2)) (q (w 0x63453386f30afa 0xc344b086d10dca 0x1b84374845100ee 0x1b7c0108037009e) (w 0x13e11989fa806f 0x59a03bc455054d 0x19c21784db03e6 0xdc37785630dda)))) (q (q (q (w 0x13c37040678de6 0x2e2407481c51442 0x8436f86e90dca 0xdc377857f00ce) (w 0x1b82027c6b10da2 0x108c075830f18d6 0xfb4058809f018e 0x13c4b083311652)) (q (w 0x1ba40ae84950b76 0x8403380010dbe 0x1ac401b86ef0afe 0x13e01084510abe) (w 0x86c2bf82b90ba5 0x1b6401b86ef020a 0x1b6c36880e70002 0x156c6f94067809e))) (q (q (w 0x15fc15c81cf0d2e 0x114421786d100ce 0x1b6c01b86ef0042 0x1943b14021809e) (w 0xa5412a40378d72 0x1bbc05d877080cf 0x1b9420087de80f7 0x34e1f083e3073e)) (q (w 0x135c22580e71b2d 0x2002088c44b1a6e 0x15fc3fe857d00ba 0x5ce2be87ae827f) (w 0x60609e81370249 0x240a0c6c57f0d95 0x50c0a4821d042a 0x1dc20d7c26304c2))))))) (q (q (q (q (q (q (w 0x1e9a0dcc0010afe 0x6bc0b341bf8afe 0x7162bf87e8835f 0x4fc0c8805d00fd) (w 0x6bc09f41c7844e 0x45c2da8593038e 0x157c0e341af80c6 0x1fec22a8d1283cf)) (q (w 0x8c210bc00119a2 0x38c04b83a50aca 0x52412c89030152 0x3dc16781ef08d2) (w 0x79c08282171916 0x16d432984f50e2a 0x9e41418063022e 0x164432f8227038e))) (q (q (w 0x9fc09f818b04f6 0x89c02e811d035e 0x1742be87ac812f 0x1743f840a9844e) (w 0x2a411380970afa 0x2a602e8226812f 0x118a04bc09702a6 0x17408540e38abe)) (q (w 0x1dd204bc227012e 0x402e81498afa 0x24c05b804e835f 0x89c0d780970182) (w 0x25c05b86db0002 0x4fc0c88227035e 0x8d405b8148809f 0x402e81530216)))) (q (q (q (w 0x4fe05b8020812f 0x54c03185e30291 0x2b120d7c0010216 0x40a441c785f2) (w 0x52c03180ca8293 0x1740a981490216 0x15f43fd40cb809e 0x17407b8c8b03cf)) (q (w 0x39c05b811881ef 0x15f40a9871500c6 0x42c0a482b3009e 0x32c07b805d00fe) (w 0x27541fb80828197 0x45c2da85ab11ee 0x13fc0318149016e 0x25c13c88e10216))) (q (q (w 0x4167805d02a6 0x2002041c0cb009e 0x7bc04b40cb8afa 0xb3a027c04f0106) (w 0x25e00080838532 0x1ff207bc57f0f11 0xe4401942178afe 0x13c0194225831a)) (q (w 0x13e2bf87da8067 0x1ee000857f00f5 0xa8a0e3c1c708f9 0x15fc019422781ce) (w 0x4dc09d80988067 0x10340aa4137827a 0x3da09ec2dd05ca 0x2dc08441558186))))) (q (q (q (q (w 0x5240f7810b0213 0x79c17c8b6a8463 0xc423c81650046 0x864082845b0032) (w 0x37e403f818f0436 0x164432685010922 0x9e414187ad0fe2 0x164c329826504c6)) (q (w 0x7c42fd85b5023a 0x2dc118811703ea 0x54c085810900c6 0x73400081890292) (w 0x8ec0548033097e 0x1c5412d80b48033 0x1fc10d8149035e 0x5242ad81050ac6))) (q (q (w 0x642be80a90066 0x62468e81248033 0x6605480330032 0x14040c18563123d) (w 0xcc0c48019041a 0x4ec0c040198152 0xce07382368047 0x24a054c13f1971)) (q (w 0x2d61fb840d15c6 0x1752084c39f08c1 0x23a448f40338066 0x641e381890412) (w 0xf1c48881888277 0x5f45b241658032 0x82409d81650306 0x4ee00c83c70312)))) (q (q (q (w 0x17c032826701b9 0xf1c0c482090002 0x2de441f41658032 0x181418288b10126) (w 0xc423a81510b92 0x37c25d816f006a 0x5cc00083f711ae 0x16ac0a9813b0046)) (q (w 0x82406e84ff0a02 0x98c00c83c70312 0x59408b85b50b26 0x8e0a480a90216) (w 0x8c228828509e5 0x164c131814103ca 0x42c0b281170b6a 0xc2c27f81490152))) (q (q (w 0x62410485010002 0x8e06e8019078e 0x2bd447b836d0705 0x4140c381e50ab6) (w 0xacc07380c30542 0x22446fc87150f1a 0x4e401182790506 0x16cc31d81530002)) (q (w 0x2a40858165022e 0x82427f85010292 0x37400c83c70312 0x4940e580968047) (w 0x82427f80230063 0x4ec00c83c70312 0x62410480308047 0xc609d8019078e)))))) (q (q (q (q (q (w 0x9a201ac55d0165 0x46414e80e70436 0x45c2d9863b0312 0x524054810b02ca) (w 0x4142ad8034812f 0x994131821b0506 0x25c0c381e50282 0x82415982c100fe)) (q (w 0x54c00c83c70312 0x16d42c985b3112a 0x2a40858165022e 0x2f6a01ac0230292) (w 0x98c0a081e5099e 0xc401a889104f2 0x59408b85b50b26 0x8240a480a90216))) (q (q (w 0x1fe00c83c70312 0x32c2638453165d 0x1e403f81a10c5a 0x7940f58bcf030e) (w 0x224413c82630282 0x13640188139006a 0x641e381890412 0x164c2d9893f0276)) (q (w 0x42c0b281170b6a 0x8c1bb81490152 0xf1c0c4820909fe 0x82411240238032) (w 0xc606b8019078e 0xf1c104800119f5 0x824011899b0032 0xeda01ac019078e)))) (q (q (q (w 0x641e38001052e 0x318c057407f8046 0x2a0c09a8133058a 0x7940f483b7004e) (w 0xf1c000807f059e 0xfb2013c0230032 0x2cac2ab851515ea 0x1fe0118001081a)) (q (w 0xf6c06b86850705 0x14d417b855b042e 0x92c0e281bf1656 0x13c159811f031a) (w 0x41403f80930aba 0x4dc02a80f70436 0x9e41678265152a 0x45c2da859304c6))) (q (q (w 0x2a40a081e900be 0x8c25680350372 0x9c0f2800115ea 0x82a04bc019078e) (w 0x120404b83f702f2 0x24c108863115ea 0x3dc10d810500fe 0x99454a813700aa)) (q (w 0x164c1318279059e 0x7a402f81170b6a 0x7940dc80a90282 0x641e380270046) (w 0x121a04bc001006a 0xfdc1f082f90a26 0x24c04b85570aa6 0x3dc10d810500fe))))) (q (q (q (q (w 0x99413c82cf00aa 0x16d42c9863104c6 0x7a40a0805f022e 0x2a40138a9503ca) (w 0x8c00c83c70002 0x9e01a81370372 0x2bc125823901ed 0x11ac20681050152)) (q (w 0x6e401180010aae 0xd4100809901a2 0x641e38027040a 0xd41c4803080ff) (w 0x9c00c83c703be 0x50403f800115ea 0x12b46e4802880ff 0x15542ab856508c6))) (q (q (w 0x4057840d0ac6 0x9c01a820101a2 0x1fc0118019078e 0x228c0dc810502aa) (w 0xa601a81fd006a 0x36c0d9819516e9 0x48426284cb021e 0xe0c0338337014e)) (q (w 0x71422780470a3a 0x4dc0df89590476 0xb442d585b3127e 0x85c24784530742) (w 0x22c417c8b6b09e2 0xf7c2af80f71146 0x13c57385b50c62 0x17c0fe818d0aba)))) (q (q (q (w 0x14dc054807f03da 0x103404983f70372 0x264011800113ce 0xf1c01382050402) (w 0xb2c01a80290032 0x153c4f34029804e 0x80404c802308d6 0xf1c0138205006a)) (q (w 0x552023c0290032 0x420688a3015e 0xd40fe81b90046 0x8a027c047020a) (w 0x9c10080d10aae 0x13c01a8019078e 0x41406181fc80cf 0xd40dc88a3008e))) (q (q (w 0x2c942128a3480ff 0x1fc07b80af139a 0x80406880230002 0xcc4176804f008e) (w 0xf1c01382050972 0x19c01a80290032 0x3dc0198104804f 0x2dc0118df913ce)) (q (w 0xaa416240298372 0xb2c12588a30052 0x9c0de80d10046 0x86c11384848053) (w 0xc2019c027030e 0x2e2451a84b90622 0x2bc19c85570aca 0x41401980f70002)))))))) (q (q (q (q (q (w 0x315c1678d7713ce 0xa40dc824b0152 0xf1c0138023026e 0x2602014c4510032) (w 0x121407385b30c76 0xa4068819b01ee 0xf1c0dc824b0152 0x9c0c380230032)) (q (w 0x8a014c02300ba 0x1414004403180ba 0x264407b40098046 0xb3c15980af03fa) (w 0x40498027030e 0x7f201ac0231146 0x3440cd80f707fe 0x641e388a3006a))) (q (q (w 0x40498027030e 0x1240d440098012 0x256422780af0ab6 0x82410081bf026e) (w 0x8c00c83c70002 0x10340048029004e 0x7f2004c0290046 0x3440cd80f708be)) (q (w 0x1034049803504f2 0xf1c00080310372 0xa401380230032 0x7f2013c009020a) (w 0x6e400481050066 0xa4206809300f6 0x9c10480010046 0x82407b8019078e)))) (q (q (q (w 0x2bc00c83c7004e 0x40118029081a 0x189c0298a228013 0x189a00ccadb0622) (w 0x8e1d181ed033e 0xfd417c85791b99 0x2002013c0090146 0x14c2b18a230c52)) (q (w 0x8c0a080270c4e 0x643fd855f020a 0xe245ec88ab0012 0x165c08a805f1492) (w 0x1c070856301fe 0x11d407c809b001a 0x15343ba40198012 0x1fec56d88830fa2))) (q (q (w 0x38404d80a10032 0xbc47640198012 0x2428440239a62 0x1fcc00c8b86804f) (w 0x24e469580750c4e 0x2a3c4cc402983ca 0x15e426982f90cce 0x1404400880508aa)) (q (w 0x77c0be87fb0ac6 0x414014814102ae 0xa600489390abe 0x312460a40319a32) (w 0xa401882b10456 0x8ac14c40318032 0x34641584033845e 0x6401480310066))))) (q (q (q (w 0x8e01186268033 0x2403982890ff5 0xf7467e841a8053 0xcdc07f86350c7e) (w 0xc443e8839f070e 0x504014838905f2 0x2004011807303da 0x157c2b187df020a)) (q (w 0x6600480190aca 0x131439f856d0af5 0x2419d84d30cce 0xc0456885ca8047) (w 0x2040cb8b590b9a 0x2420a86530676 0x2e94217815a8053 0xe743e88029007e))) (q (w 0x138401183a5073e 0x131440284d909be 0x20431f866700ee 0x1f7c19d80ff09a6) (w 0x158c400856508aa 0x1eb43fd855f020a 0x1f040e6829b0fe2 0x11c0090032))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,1338782651207984607975840436797446),(4,129),(7,1026919682631073931),(9,1026919682631073939),(11,13087326224),(12,9150517408498885935224),(16,1761304),(17,9150620991290315456632),(18,13892771975),(19,1171478),(22,4908922549543367785345734207529010),(27,113261911916559),(33,927808049665204302),(34,136905372328105),(42,1026924631440089256),(43,8929264587446643253417),(44,8892371075109162901638),(45,128649974751323),(59,109412029935226482185691215),(62,14362787991),(64,576519582752784426),(65,9150431837357522419880),(66,594277110037035987648226451535),(67,614090803558139176332473483398),(68,119858981978135),(69,74962330121229603585056975),(73,14362787926),(78,1117010361305128975),(82,1089987120515678387),(84,450583),(85,103371201177185291808202822),(86,1040455770481967273),(89,12766263920372088766543),(90,103372345032980684209872918),(92,130304208887976),(98,9150566894760553275417),(100,157244794028046),(102,12618090910408166268998),(105,103372308143959300899389462),(106,172627285393437),(108,1085494515534741673),(113,15705333947),(117,157235464552465),(120,4722884455656772526159),(121,4722852930459380867114),(122,8523413693780991533227),(125,199027308986435),(126,119311441690744),(127,3506304),(128,94908720547948935797760042),(129,13825630351),(130,1982578),(131,1504245711217672239),(132,4243161012353009901597),(136,102263171702806),(137,19193348118),(138,19193348110),(139,19193315342),(145,873790146729820294),(147,73451135912689120964960431),(148,124804368777350),(149,14905419600110310195234),(150,122105197404643204591271965),(151,873793445264703622),(152,873797843311214726),(158,1121522765482541251),(159,14428856343),(162,14631256091),(163,75264524642109967430238414),(167,157233317068817),(168,10847144907794660253702),(172,157244524453916),(174,1121529363693281496),(177,1753174),(179,1532018),(180,1035927981128999046),(181,8633913992243559088167),(184,7302553858654636807934968194465862),(189,1053944579802652841),(191,113812742455435),(194,136347160289308),(204,14905446625006609326090),(206,9187564043226314096814),(209,2028471242300489109506482273075206),(210,1053944579064430763),(211,1053937981860438154),(212,1053944578930204810),(216,9187564043226314096808),(218,75264561576132710451806408),(221,1121515066753458342),(227,108206498447123605403295782),(228,4722830383870988599310),(231,3383424),(233,1288131754116448270),(241,75264635322563962112106638),(249,66528171884636),(251,13577348635934796931113),(255,16174686254),(263,131953543487662),(265,8523413693780991590574),(271,8590147598),(272,1085468127255666827),(273,282270278373146871828672757766),(278,157234122432526),(289,1794162),(290,544998784414605372),(291,1288129555093708814),(310,1121528812863561843),(311,1612345298024603689),(312,8634112156672665083962),(313,8634112154473641828406),(323,15053083657681976754216),(325,1052357241145241328294950420550),(326,1612416773058781282),(327,74962293200719307370725518),(328,111834788881261705122168848),(329,131948911910927),(335,579425459663930110096941596806),(338,1859771),(347,75264524642111064458494120),(349,9150666051479267565703),(350,75264118800223498885726402),(351,69823804979453883109982376),(355,9150666051479267647654),(368,72846377850447738093035693),(369,96768433111086),(371,9187564043226314039467),(372,8523382168583599734931),(381,1288079524898250777),(383,11437526291493953937430),(385,12027664488512367419398),(387,1925234),(388,8634125667475641458857),(394,1040455772629491847),(395,1040455773166362759),(397,1288129554288173110),(426,63779258589244),(427,130305953980587),(428,1053962174069301386),(436,1693419988130267192),(439,12766128801387346026574),(440,576509136654090295),(448,1292580925569687590),(454,1360149213027319825),(467,12470404365078758055954),(469,9187505471139035340972),(472,8597218666330316988586),(473,594280738806801738289658585130),(476,1089990970954121427),(477,65894427117316265315844242),(478,1089988771796639890),(479,1089990970819895442),(483,1425454),(503,136904768684201),(508,122408203798455938494070850),(519,9187568539678377894089),(522,3440768),(525,1558296054712647754),(538,9150638968851158327395),(544,1040455772025577647),(545,968382784086392978),(549,8590114830),(550,157244794028054),(556,194621209362531),(561,16242262243),(569,15680250435441118732358),(575,66528171720760),(578,157234122432534),(581,4722911482202137485337),(582,1053956124741828779),(586,3539072),(587,3408000),(589,13208413748962376736809),(592,13282160193960348811304),(593,13282196222757367775272),(596,132506856513737),(599,1121523315976298665),(600,15827788350986566361114),(606,9150666051479267508390),(609,7708172342584394489531290641326106),(617,3473536),(618,75264524642109967228846280),(619,8590147606),(627,120410416210059),(632,131957302050988),(633,130307833176236),(638,12765664863547799822362),(653,940939013525417476616874319901),(661,846824135369716858559388114966),(670,12765561280206010277917),(680,16711983320),(692,1932092074401251350),(700,4722884455657577693222),(701,576524531696156754),(705,14351864145614343323654),(706,120410415939723),(707,14499438098204019736582),(708,109412029908202684592807978),(709,14315123789751604543522),(710,14942159955973048975366),(711,15089733908562725388294),(713,3449143),(715,3514655),(716,3547451),(728,576524531696025650),(733,3547423),(735,136901815607472),(739,66528171753532),(748,3547439),(749,576487143736950822),(750,4722830383871055749134),(751,576493741612023834),(755,3383643),(758,3547447),(761,14942159963120948363279),(767,846820508149126327687409426454),(771,14942313105852063088706),(776,98967590600732),(782,3514703),(786,3187027),(789,576527279736946744),(790,74962293200719305290121384),(791,927843786410024982),(792,3449175),(793,188030850195478),(794,3514711),(798,72846414752956829064896679),(799,3514715),(802,70374851321870),(809,3449191),(819,3481963),(823,157236001693722),(829,1711429987989159996),(831,3449203),(842,1558304301049831453),(850,3383667),(854,38689869442725882091987023),(1037,3449209),(1044,1089990971021189321),(1048,3481959),(1068,8043712770668483002454),(1071,136355885252793),(1076,1044962122311065775),(1081,3481903),(1089,1040432131183337622),(1090,3416445),(1095,14430003350),(1096,132503769120943),(1098,3416411),(1100,127008023109774),(1109,1035945575462789254),(1113,100063142076470),(1133,16174678121),(1136,136351858475181),(1138,16174678125),(1147,130307833036972),(1153,2170465435547780508135207559380998),(1158,1630414672786972770),(1160,16175136943),(1161,113810661818503),(1162,1666398390298755122),(1163,8633913992245169733770),(1172,14020102016151365050397),(1173,13208332681418425950255),(1175,13651108582383788974135),(1176,118211393175753),(1179,103915594293390),(1183,3416427),(1186,916150591401302634678472015922),(1188,1745107),(1194,1026940026482163906),(1198,1026942225236975816),(1200,1026942225773822146),(1206,1121529363693240532),(1211,129207314800838),(1212,136905573990569),(1213,100059182391311),(1214,100067235512335),(1225,136903627784342),(1227,132506990739625),(1228,1630365194696540234),(1229,136905372786864),(1234,1040449725517127830),(1247,13893189767),(1249,1802329),(1253,75264635363109006095343816),(1254,16711909591),(1258,15906570445),(1265,1121530463808970968),(1277,1040450275608510671),(1283,14942272563556993163270),(1284,819754099772031030),(1289,1666398390298886226),(1290,12617908281),(1294,7158129430352400441490),(1305,14020102020550821240924),(1306,8929206035155875692742),(1310,13208386729564038815782),(1316,8486322025257252274310),(1324,8929061901822569136274),(1326,75264561576132708304052391),(1332,157236001693710),(1337,1612416766616059942),(1345,1049465169229701254),(1369,132506856521931),(1379,14351864157160289263626),(1387,1089990971155439762),(1389,1040449725315375251),(1391,131953609793590),(1393,12618090910408166268950),(1394,129207314800782),(1395,157236269916174),(1399,1103514961828012178),(1402,128106460790951),(1407,136905372786863),(1409,7158124910807975280774),(1414,1040455773166624934),(1416,2089335797133173826439968242941962),(1423,11437499272096421175334),(1425,977399330801049742),(1431,127008760782983),(1433,1085496166949920910),(1441,13651113095330943262770),(1443,13824811023),(1449,113262180548635),(1450,131953878499355),(1456,56826413423925238221193362),(1460,8523413693231168536710),(1473,56826413423925238221193367),(1477,102816551747638),(1478,972895731106365586),(1479,1040455770549117063),(1480,1044962120163614886),(1484,6789226075725338370219),(1488,136905372336297),(1501,118761685573767),(1511,96768768655499),(1514,74962256293718159898493070),(1517,8744810635517526139046),(1518,1085467577835462710),(1519,927841582420713487),(1541,14020034461607131578397),(1553,132503500611645),(1554,8412566580757278351528),(1568,74962256293718160435437736),(1570,1026919682631073959),(1572,102816686661805),(1573,134706416476340),(1578,1116992770998689846),(1595,1085495065290563751),(1598,13892935819),(1605,16175128745),(1606,127005338452137),(1607,66195846802871445708161179),(1609,1121530463204958380),(1610,11437499272096421175318),(1617,1053941280395296874),(1618,1026919682631098536),(1622,14630215707),(1624,1974501),(1626,8486484121854260568154),(1629,8633913996085943459883),(1633,14362787863),(1642,1396163716999208998),(1654,1914089222441812010),(1660,8892366571509669748870),(1663,1396207697397170198),(1665,1010267275345448851108805279782),(1666,132503299317935),(1673,891425031574052344718489354278),(1683,75264229273503114548084790),(1688,932341341542989959),(1693,1558308699096408093),(1694,122407096840666035289022479),(1702,131956025983003),(1709,1121528813870317752),(1710,981902378725490711),(1717,1053955568609878044),(1719,1080992567254687822),(1720,1080962878159519856),(1724,108203104088588605979025455),(1735,12482469904),(1738,981883686357368922),(1742,1035945570160394329),(1765,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3fc2cb8ae70e29 0x159402f80090fbe 0xc6004844a8053 0xce0048071043d) (w 0xd600480850ff9 0x412023c2290209 0x148408240498a6e 0x14e2828462809f)) (q (w 0x152202ec505077d 0x242a140678012 0x1fe28283b880f7 0x15ba042c5050779) (w 0x2427b40978012 0x26e00485708133 0x159a050c0090ae5 0x14144b640a38a0a))) (q (q (w 0x2be0048370814f 0x73a061c5051469 0x2424a40cb8012 0x35e004841481a3) (w 0x3fa06dc009092d 0x2426940dd8012 0x3de00484d681bf 0x1ab207cc0090a35)) (q (w 0x141420740ff8012 0x43e2828a588217 0x57208cc5050369 0x242bc41218a0a) (w 0x4ce004857a824b 0x297209bc0090985 0x242ed41398a0a 0x52600485dc8277)))) (q (q (q (w 0x22a0a9c0090bbd 0x14144a2408b8a0a 0x56e004862a82ab 0x18ba0aec0091251) (w 0x141441441658012 0x5ce282852a82df 0x72202bc50500ad 0x241d941798012)) (q (w 0x60e2828aee8303 0x3c20c4c5051895 0x2432240f18012 0x2060048080831b) (w 0x2b5a079c00901e5 0x242d8418f8a0a 0x65e0048a32832b 0xb20d7c0090915))) (q (q (w 0x292016c5050012 0x49c08240a58a0a 0x260048110820b 0x37202ec94900b9) (w 0xda2088c4370962 0x14941b4412791b6 0xae409b82a08367 0x1d8a076c0ed086e)) (q (w 0x1154676413781e6 0x1ee43dd81b581be 0x3cc65a84c68373 0x13640dec0df0cce) (w 0x33e45e741bf830e 0x71600280010412 0x7260d481a509e2 0x70426781bf0aca))))) (q (q (q (q (w 0x13640c384cf0372 0x1f6402d81f2837f 0xaf440041cb8aca 0x1e8c26c84710396) (w 0x70447b82eb037e 0xfdc4ea41cf899e 0x1f640e787cb01fe 0x6e40e0856511ee)) (q (w 0x6fc3fa84d9030e 0xbc404240ff899e 0x133c27988f7085a 0x6fe028800d0382) (w 0x133c07f81c10391 0x13e40dd8c4081ff 0x7ac08783e90172 0x57c434844100ae))) (q (q (w 0x694026800d00a6 0x2002026c4cf0382 0x4029819d0396 0x136405184f1033e) (w 0x15e26780ff0382 0x13e45c7807903d5 0x69c27880530912 0x133c07f80570382)) (q (w 0xda413c8890821f 0x16c04b869d1036 0x140440084910a4a 0x13c408781db1336) (w 0x15c0d481a70552 0x3fc0e084d90fb2 0x9e46114057899e 0x57e58f829d021f)))) (q (q (q (w 0x245434085ed0b32 0x2f3c4cd81411002 0x1dbc10d81870412 0x6fc216804d0732) (w 0x1e1c27984f100a2 0x15c2b281a9034a 0x3fc1ab81c1099e 0x15e63b848880a3)) (q (w 0x26a0afc21b02bd 0x1dd4087c369021e 0x206c34b815f18aa 0x35c06585ed0b32) (w 0x1a5c087415f81a2 0x35c06585251036 0x2f3c0a0815f0f1a 0xb9c02b849109f2))) (q (q (w 0x28c27881bf009a 0x14c1ab818709b2 0x133c0e081a501fe 0x1dec079877e809b) (w 0x2f6c27c84888147 0x57e0608264821f 0xfdc0ad80b30f81 0x18fc167827908a2)) (q (w 0x122424884f901ba 0x3fc029819d00b2 0x67c1548565000a 0x133c02684f109e6) (w 0x1f7a026c0010382 0x6cc3e0805981e6 0xb3c13c80d71036 0x1594028818709b2)))))) (q (q (q (q (q (w 0x15c27c849105ce 0x13c407f8053034e 0x133c02681a90552 0x28c3c3404d8382) (w 0x2ce079870280a3 0x106a07fc43700b6 0x1c3a0adc53d1ad6 0x179c34b815d0166)) (q (w 0x1204027839902b6 0x82448880ff179e 0x61c26c8051038a 0xbc442f824309e2) (w 0x2e40d4824911ee 0x133c0e081a502f6 0x54a028c04d02ce 0x1dfc38382b9195a))) (q (q (w 0x59c121818700a2 0x11c5cc4051809a 0x88408280b90c5a 0x59c0d281a908e2) (w 0x11e0e084cf09e2 0xfdc05883f302c5 0x192c033826307f2 0x1164248814115ea)) (q (w 0x71423a8057021e 0x17b433384c708a6 0x32c06880df0d0e 0x1e5c3e987d90ece) (w 0x6940d4818709b2 0x70447b835d09e2 0x11c0b38243099e 0x1dba02bc04d00a2)))) (q (q (q (w 0xeec02740b3826e 0x97c13182110162 0x17b429183f70166 0x90c068836900ce) (w 0x50457a8481001a 0x136424884f9179e 0x6a427881a5030e 0x70447b82f102ce)) (q (w 0x1340288047099e 0x694488868700ae 0x70426784f102ce 0x6a40e280cb009a) (w 0x70426784f1034a 0x402028c04d02ce 0x56a02bc0a301e6 0xe6402b878700b6))) (q (q (w 0x12046828253009e 0x14041848a830172 0x6940c384d9179e 0x133c0d4800509e2) (w 0x3442cc82b30382 0x59c12180dd0c7e 0x6944488209009a 0x59c26781c109e2)) (q (w 0x1340288279008e 0x1d9c14186e4800b 0x14413c8047000a 0x2002002c04d0486) (w 0x136400287c100b2 0x13412184cf030e 0xb9c2538c92800b 0x69402280b90092))))) (q (q (q (q (w 0x59c0e084f1000a 0x6a40e284cf009a 0x7042788167034a 0x37a002c4cf009a) (w 0xbe43ec885908e6 0x11e573870c808b 0x11dc22a818d0e1d 0x37c2dd8831008e)) (q (w 0x11402f82f901a2 0xbac4df88ab07ae 0xe1c0ee85010922 0x6a42b28167034e) (w 0x23dc1b6838318fa 0x11626780050382 0x1c140588883048d 0x332023cae7022e))) (q (q (w 0x10dc04b40499386 0x18c402487050a4a 0x11c2d985b5110a 0x220c6ae404782ce) (w 0x18c406940498162 0x216402481170b6a 0x3d41738029008e 0xab4029804508ea)) (q (w 0xbe402f856502ce 0xe0c1c381a9034e 0x13cc47b836d18fa 0x140e084cf09b2) (w 0x1e1c0928784800b 0x70400284f08053 0x199c06f4005899e 0x11e2498a3c808b)))) (q (q (q (w 0x4b2024c63501b9 0x127421d84390c0e 0x1360bb8197048a 0x1dbc02689110ee1) (w 0x12443af871b0ed2 0x1a1c34b807b0ac6 0xfdc62a847f0196 0x13620687750df6)) (q (w 0x1bec4be818d1715 0x61c040404d809a 0xd2c524876f04e6 0xe241c38313066e) (w 0x8b402f897d1132 0x3742cb831b0ec6 0x1bec3b0876b12aa 0x1d72026c04d0eba))) (q (q (w 0x165c37d8565090a 0x37431a8ae30ece 0x330c026809307ee 0x330c018404d809a) (w 0x2c46e58cc2809f 0x15e41880de80a3 0x3da02cc0630291 0x52c09d405b8182)) (q (w 0x1fe1e5807e80cf 0xada04bc67f01ad 0x80c6ad89e304a2 0x15a406e40a3840e) (w 0x13540a3826c8167 0x33621b84fc8173 0x3ce33d888501b5 0x29a07ac4db0369))))))) (q (q (q (q (q (q (w 0xbd417987f301fa 0x7e402c40a788de 0x166406a870a80b3 0x90c3c1821b01a2) (w 0x356000876b0aca 0x3543ea80ed0e15 0x3442cc80cb0d2e 0x1c2a07ec0db112a)) (q (w 0x2d207fc1f3086e 0x1fcc05385511986 0x3f43c1816701fe 0x1f5400080d70c62) (w 0x32c43f584db01aa 0xc1c07c870a814f 0x32c34b85630f06 0x34406d8599112a))) (q (q (w 0x3543ea80a70fce 0x2d60548030814f 0x3da06ac0270711 0x9406740fd828a) (w 0x1b22012c001013e 0x2c4013409f829e 0x9601283eb0712 0x4a013c0a71395)) (q (w 0x29c0074013814e 0x33e053895c801f 0x329207fc0a71849 0x29c4b04101814e) (w 0x43e05383aa820b 0x3112096c0a70579 0x29c02a4137814e 0x28e05380a280ab)))) (q (q (q (w 0x2662053c0bb05fd 0x38c15f4045808a 0x1e4c06086328177 0xb44083878f0176) (w 0x2ee0e6825705a6 0x38e16a82d71425 0x18d40c880bb0eed 0x322c06e80810c3a)) (q (w 0x2ee25f82d705a6 0x22443438279024d 0x1d14352820901fe 0x322c05d852501c6) (w 0x14c0d840bb82ce 0x12fc645825702ce 0x20205dc0bb0f5a 0xb5c16983c70322))) (q (q (w 0x239407d40e38eee 0x82425f80db127e 0x372a05dc0bb01c6 0x24ba012c9fb004a) (w 0x1dda071c2d505ae 0x158c3d040fb8ac6 0xc1c3d041078176 0x25c07140bb8176)) (q (w 0x1dda05dc0bb012f 0xc1a05dc0bb020e 0xa2a04bc0fb012e 0xb4406b80df0ca6) (w 0x2ec3ce82d705a6 0x9205dc0970f42 0x1143d040e3881a 0x1e9416b82d3012e))))) (q (q (q (q (w 0x43af40458176 0x4142284045808a 0xc440578092812f 0x34f408940af85f2) (w 0x1ea05dc045022e 0x1ee24c84770646 0x3dc05b80010ee1 0x15943778b5501f7)) (q (w 0x44e22a87fc820f 0x1bba093c0a901ed 0x3ee0838d4d01f6 0x1632083c0451205) (w 0x1142c74147808a 0x54e0228582829f 0x281a0adc0450b0d 0x114588415d808a))) (q (q (w 0x64602285f282f7 0x88a0cbc045158d 0x114001419d808a 0x1160008bdc8007) (w 0x4b20d2c0011985 0x63c4d2412d827a 0x12c2c2413d804a 0xf941e580848097)) (q (w 0x10b4121817f08a2 0x362738353001a 0x3742cb81a5022d 0x414498858500be) (w 0x361a98011001a 0x32008c0c10061 0x874132400d8096 0x15e02b8a3c8097)))) (q (q (q (w 0x162a042c0a31335 0x54c2c540a3832e 0x171c21b8184820b 0x644095417f8a7e) (w 0x646291809a831f 0x1c420adc15b0c1d 0x2bc1c44185830a 0x1600284fe815f)) (q (w 0x17b402f816b04c9 0x12320b5c0d10062 0x69628083b105c2 0x2eec54183ef02d1) (w 0x7409241698002 0x104040401b8036 0x66c1e3401d807e 0x66e15d83c68083))) (q (q (w 0x5460a881470b91 0x69e3b780f10ecd 0x6a63b38d3b0df5 0x6c608e811b03b1) (w 0xf1a0d9c38114d1 0x48c58641bb83d2 0x6fe05f81168247 0x4520dec1bd0371)) (q (w 0x2ccc14741c18b2e 0x1be03781be838b 0x3742cb80a90899 0x6fc01b80c8837f) (w 0x6fe00080dd0b2e 0x3bc0b6811b02a1 0x3dc64a826500d6 0x11d405481650062)))))) (q (q (q (q (q (w 0x1bc06b85930436 0x3da035c0dd0b2e 0x1ae03580a916a6 0x1dec01880650d75) (w 0x8b2035c06b0152 0x1bec2cb806f806e 0x4035875d01ba 0x3e2035c1bf0486)) (q (w 0x34434b863f0b32 0x1bec3b380cb01ba 0x3e607586ba81df 0x17c06e85970191) (w 0x1ac06081631132 0x46e09481228193 0x46c597897700a5 0x2264064800d05d2))) (q (q (w 0x3040b18311111e 0x3f4064c06b0162 0x35618880d48237 0x29c36d412380d6) (w 0x245c10d81410f1a 0x164c02f8ae502d6 0x58c00680d70062 0x32408d812300d6)) (q (w 0x17c04e80ae814f 0x48c03580010062 0x27605383c70192 0x226402f81d30111) (w 0x113406080b702c6 0x3742cb806b0002 0x2641ca84a2814f 0x54c32f858b03f6)))) (q (q (q (w 0x136c13f8061029e 0x1e1c36d86bb19aa 0x8740a087890f02 0x2bfc08f82150436) (w 0x241e3816b122e 0x32c338853f08ea 0xe400680d70b26 0x3dc572889902c6)) (q (w 0x324018805f014e 0x14201cc06b013a 0xe4000806b009a 0x14424286fa80a3) (w 0xe406e85970eba 0x3b43b740398002 0x1d9c18380518df6 0x1a5c31f85990486))) (q (q (w 0xe406580dd01a2 0x90a04ec0010eba 0x58c06080fd0072 0x4fc06a4039813a) (w 0xe60358039013a 0x692021c0430f81 0x1ae01c80010412 0x2fc05e815b0605)) (q (w 0x51c0cc409d8182 0x5e40a4803f035a 0xfe05e80bf021a 0x29e00080a90eb9) (w 0xc402f8ae50899 0x2be06e8597014e 0x2bc3bd80a701f1 0x3ba057c0dd0b2e))))) (q (q (q (q (w 0x158400080af0152 0x2be183856101fa 0x165c38180eb0d65 0x32607b80e701ba) (w 0x243206ac891078d 0xbe4095838b09ba 0x674138802904de 0x8f435d8061028e)) (q (w 0x17c48b814104c6 0x3dc018809101ca 0x17b400680a902d6 0x24fc06b865301a2) (w 0x1e1438f878101b6 0x1e1c000875d0072 0x2a407c4029815e 0x1e2437e80290ef6))) (q (q (w 0x406e85970eba 0x5ac10d82428053 0x18600680af0152 0x5040b480470ee9) (w 0x17c1218917009a 0x1bec242822d1986 0x1843b6876f0ee2 0x194c06e8597001a)) (q (w 0x4057803901ae 0x2a4064400d8052 0x1bea01cc00d0052 0x3401c804780de) (w 0x406e85970052 0x32ec1c686b8801b 0x176400480a90ee2 0xf1c00080af01a2)))) (q (q (q (w 0x2bc035400d801a 0x1bec4be822c8053 0xf1c00480a70152 0x3401480dd0b2e) (w 0x3ac6c740098002 0x3742cb80f716a6 0x2a4023875c801b 0x2406e8597001a)) (q (w 0x14404440098002 0x18fc2cc8697014e 0x34406580f7024e 0x51400080af01ba) (w 0x14945a140098012 0x21a006c7b90f82 0x6841e340298252 0x11e03a83c68073))) (q (q (w 0xf1a028c161078d 0x7b41e3406183d6 0x1be0cf83c680d7 0xf1a03ac205078d) (w 0x1cc1e3408783c2 0x29e0ee83c680e7 0xf1a057c157078d 0x8041e340c983b6)) (q (w 0x39e49b83c681cb 0xf1a076ca49078d 0x28741e340ef9606 0x3f662483c681f3) (w 0xf1a07fc0ff078d 0x34141e3410d991e 0x47e69883c68237 0xf1a091c1cd041d)))))))) (q (q (q (q (q (q (q (w 0xc5c1e34129895e 0x5461d883c6828b 0xf1a087c10f078d 0x73410940d981b2) (w 0x2b605683c682a7 0xf1a02ac055078d 0x8c1e34157971e 0x6600c83c68047)) (q (w 0xf1a0adcbd5078d 0x2141e34161862a 0x58e64683c6810b 0x4620b2c43701e5) (w 0x4664c98027079e 0x2aca089c1130fed 0xe241c382f914e6 0x129c31e899a82d3))) (q (q (w 0x2e4206808482d7 0x2acc1c3408580a6 0x1ecc02181728173 0x5b607586c88087) (w 0x34c2ff82fd1b39 0xa6c00440438086 0x6662b1800882e7 0x220cec5650011)) (q (w 0xb04004419f8456 0xe601c80088343 0x220d2c2ab0011 0xac400441ad855e) (w 0x59e0b38008837f 0x220e4c2a90011 0x1bc00440418082 0x72e161800880df)))) (q (q (q (w 0x220e6c4430011 0x2d8400441cf9706 0x76e5c8800883a7 0x2207ec0fd0011) (w 0xa9400440ff81fe 0x436086800883bb 0xa02ac0550011 0x8c004400382e6)) (q (w 0x2600c80088047 0x144200cc173007d 0x2f4046808f04e6 0x9cc62a850a807f) (w 0x23e21a87fa811b 0x1ef20b9c0f50ed9 0x77e3fb87db0b12 0x65c04e865902e1))) (q (q (w 0x5c66b781b8813b 0x5460ff81510a01 0x2e8408780ff01a9 0xa3405c40ff83fe) (w 0x43e22a80b98712 0x2a417d80c504c5 0x45c0c68088818b 0xe1a044c0dd0b2e)) (q (w 0x33e5918451019e 0x6e63eb80f50fb1 0x2c4054804d07e1 0x3a402f80f7019e) (w 0x33e0b78185031a 0xe7c02f8a690119 0x3742cb8093053e 0x6e20b7c0d70cfe))))) (q (q (q (q (w 0x5bc0c380fb019e 0x1bc0c380fb0372 0x34a067c19d0332 0xc4c069c0931986) (w 0x33c023838905f2 0x33e0ce80dd0c6a 0x33c0e280a70009 0x1dc36340cf8332)) (q (w 0x165c054816d01d6 0x1de06f866701ba 0x182075c0a90df5 0x5be280862d02fa) (w 0x77a0bec1b90fb5 0x2b7c054816d00ee 0x37c33380dd0b2e 0x6640c3817d02e2))) (q (q (w 0x45c04480ea80ef 0x17c044c0dd0b2e 0x1dc0ff816f01d7 0x6740cc8041019e) (w 0x33e07580ec80ef 0x11c08bc913023d 0x330c0214047819e 0xac01781cd0126)) (q (w 0x33c075800700d6 0x18d403b8023008e 0x1bea003c19d01ba 0x4545348d5d01d2) (w 0x3742cb80930062 0x1bec34a87628047 0x59a015c7670ede 0x5cc3b84007800e)))) (q (q (q (w 0x3d4363402f8ede 0x1dc2023c6c90087 0x1de3ba876f048a 0x372067c11701d9) (w 0x384067805f0382 0x3ae093802a819f 0x3a438680f50e1d 0xbc05480f71a9a)) (q (w 0x61c02080ff02fa 0x17c01140ed800e 0xb3409c81be822f 0x17c0dd806b0596) (w 0x67407681510112 0x2260b380070332 0x10407f8127005d 0x38400381870072))) (q (q (w 0x1e04480cf0112 0x1c06e863f01d5 0x2240ce819901c2 0x2c408c400782ce) (w 0x8c018840d0216 0x48419880c28113 0x103409689cd05da 0x33e14886c08187)) (q (w 0x34a003c001000d 0x14c045838905f2 0x29c16382ce81d7 0x182043c0eb010e) (w 0x4040578075022e 0x18d404380410342 0x664029808b01ba 0x1860b38007033a)))))) (q (q (q (q (q (w 0x5040648a1504c5 0x17b4018805f02b6 0x67401580a901a2 0x37431f80530392) (w 0x59c003819900c2 0x6840e5813680c3 0x77405684bd00eb 0x21e0038061037e)) (q (w 0xe2417c804901a5 0x66c0ce802900e6 0x1c0cc80530116 0x4c47080fc8053) (w 0x58c01480af833e 0xa60438061000e 0x845c680c50099 0x33c1c88034818b))) (q (q (w 0x614062809306de 0x18fc2cb821100ba 0x19fc06885ed01ba 0x67401480af01ae) (w 0x14c25e8141010e 0x18400381630332 0x7fc002402982ce 0x69c3b140058052)) (q (w 0x1bec0748110806b 0x1763b787630ece 0xa406c8055037d 0x20a030c005000e) (w 0x3640ff80550236 0x18400280070052 0xa644a80cc800b 0x7ca02ac1ad0009)))) (q (q (q (w 0x1dbc3b384db086e 0x24c0c2805b0ee2 0x38400380090116 0x6640298055000a) (w 0x2a401b4009833a 0x1407080f7022a 0x2600480dd0b2e 0x43201bc07901dd)) (q (w 0xa437d405b83fe 0x4540d985b30ece 0x24c0d280d504f2 0x3e40a0805f15b6) (w 0x1c07082e30376 0x1402a800900b6 0x3e2014c00903fe 0x15400281bb0206))) (q (q (w 0x59c00481ff0052 0x12405540058002 0x7242df400987ee 0x1402081290202) (w 0xa601c8053000e 0xe1a004c0090125 0x18d405583f706b2 0xbe4037819d01ba)) (q (w 0xe402980c9091e 0xa405388990126 0xbec3614041800e 0x35bc1c880210d66) (w 0x1742cb86710132 0x3ec0f780dd0196 0x12440208b69033a 0x14c01480c90912))))) (q (q (q (q (w 0x262014c0070072 0xe7c3ec87db09b6 0x19c401a80c10166 0x7bc24882f90196) (w 0x1224247819d0126 0x1440b0814502ae 0xa401c8053000e 0xe6063813c8053)) (q (w 0x1060738073025d 0x328c6ca81650c21 0x74c15980411ae2 0xa40ee80ad0332) (w 0x78a020c007033a 0x68414a81bf0306 0x104098807300d6 0x1060148007000a))) (q (q (w 0x12600380e30009 0x39402ac1170375 0x14c05680130092 0x67401480070332) (w 0x1d4247405b8082 0x1554024800905f2 0x7740df824f04a6 0x10402d8135033e)) (q (w 0x6740148007000a 0xd60af80348013 0x3e0e5800f006d 0x2b400781cb0025) (w 0x264a007c00700a6 0x3c0df81cf014a 0x6640048029000a 0x6fc0e18054801f)))) (q (q (q (w 0x6740078b69026e 0x66402980ad0012 0xd2009c029000e 0x2da40a080130422) (w 0x34400785ed0126 0x674003819900a6 0x330c67f400f8012 0x9242aa840d16d2)) (q (w 0x6840df8211049a 0x77402e80d10bda 0x674004800f0332 0x260148007000a) (w 0x6a2007cadb0071 0x3742cb863f0cde 0x1c0ce800f0126 0x3da007c00901c2))) (q (q (w 0x19bc04980e1027e 0x38402e80dd0b2e 0x24007819d0332 0x1ac0ee8b2e8013) (w 0x1c014800900a2 0x5ac042400982ce 0x59c253819903b6 0x400380050012)) (q (w 0x61407480f6800b 0xbc0ce817d0152 0x6f2003c1870332 0x5e43fa84db033a) (w 0x260b8818100e2 0x27c14980630085 0xbc0ce80a90112 0x1406e8597030e))))))) (q (q (q (q (q (q (w 0xa4c0318046801f 0x66400780068027 0x61c0cc802f0012 0x5fc3ec4007800a) (w 0x1643674009848a 0x26004800f8ff6 0x241498ae70fb5 0x165c1598077030a)) (q (w 0x3c62a400981ba 0x6bc010400f8a4a 0x23c04983f107ee 0x3c286802d04e6) (w 0x73c10880a502aa 0x1c0ce8009037e 0x140cc80d70cfe 0x9940e880128013))) (q (q (w 0x330c04981a90046 0x36546058610801f 0x103403f40139946 0x9a010c18912f2) (w 0x30c08583550a46 0x165c058807d013e 0x164361402381ba 0x3cc21b87d70ece)) (q (w 0x264c6618159013e 0x1a5c00980210046 0x165c0e582b30196 0x2b9c388401381ba) (w 0x165c00982930fb6 0x264c007401381ba 0x37406b85930c7e 0x6fc0e78211014a)))) (q (q (q (w 0x240cc819d0026 0x452003c005000e 0x165c0d880310032 0x2606f887301ba) (w 0x3e10a827d04bd 0x51c24d84670255 0x64c0c584551af2 0x5e4004803f017e)) (q (w 0x20c443980310362 0x52c007867f01be 0x5a2009c0d70b26 0x63a00cc0df1062) (w 0x6d409d81b70e4a 0x115410e849b020e 0x643dd800d0f6a 0x4c02f806d00e2))) (q (q (w 0x164c06f8831001e 0x140a580d70cfe 0x64c0a78d02801b 0x5e401f80bf02ea) (w 0x35c33f80310292 0x37c418814b08f2 0x8403186ce8043 0x3439e808f1002)) (q (w 0xe9a006c00509ea 0x196432e862502ba 0x6541e1832d0942 0x96c12e847f06d2) (w 0x149406586870286 0x5d41b44023817e 0x75c0ec81070502 0xfc05f8023001e))))) (q (q (q (q (w 0x165c0188a69022a 0x21cc065868701ba 0x35c33f859301be 0x14943fa87e10e5e) (w 0x1c40e287b8801f 0x343fd800f00be 0x412006c4f5000a 0x20400d84e1007a)) (q (w 0x68a007c179036a 0x8fc2e3809b06ce 0x492001c0950006 0x74001814d003e) (w 0x3742cb8031022a 0x35c33f850d0d2e 0x1a1c06f883100f6 0x7145ef40038196))) (q (q (w 0x31543b7800300be 0x1db404682730eea 0x19fc006871b0ed2 0x1c002819901ae) (w 0xc0c0bb8cd48037 0x24ac23c8d13064a 0x18c36340238296 0x2422a8020804f)) (q (w 0x2606f88730362 0x1402f814b0031 0x3e083800e8033 0x994048823d04de) (w 0xc9404e80f704c6 0x1c9422a8d79024a 0x1a400c87bb0f6a 0x52c004806d00e2)))) (q (q (q (w 0x37c418853f09ea 0x2600280d70b26 0x2401880b70dd5 0x6640028009004e) (w 0x642004c0070036 0xb3c2ac84d90566 0x660228297132e 0x28420c819d0ecd)) (q (w 0x14b42868133047e 0x1a5c3b481ab02f6 0x8606b867f0196 0x13d45048d270031) (w 0x5d40a782868033 0x15c0eb801f064a 0x8400c401f824a 0x45401f801d003e))) (q (q (w 0x1c6c29f84f50062 0x1a5c06e8597009a 0x19fc06f88730196 0x1dbc139876d01ae) (w 0x17c0878bde8033 0x6643b78019003b 0x243b680df1062 0x1e00380050036)) (q (w 0x992004c0f50d91 0x61c0df82110152 0x35c2c980590012 0x3a004c14b0342) (w 0x4c24d821d00da 0x201408987fd02aa 0x8ec00487350fd2 0x35c33f80df1062)))))) (q (q (q (q (q (w 0x21cc1c686c68013 0x1f5a007c7f701be 0x162c0ce81970176 0x3c0c581930256) (w 0x1fd43fd84db03ee 0x2439787e10fee 0x19c406e85970476 0x48c2df40098196)) (q (w 0x3152004c1a10012 0x934124850d0aaa 0xbc0c381bf0422 0x13406b867f0342) (w 0x140cc800904e6 0x21cc0ea4009800e 0x2f4025400f81be 0x660d085be8027))) (q (q (w 0x62c0c981430145 0x21cc00781d70062 0x8ec002802701be 0x6200dc7e10e5e) (w 0x3400d801983de 0x6643fa8009000e 0x8c22a86c88037 0x18c0a786130cbe)) (q (w 0x13d4009806d00e2 0xec08e853f0296 0x37c41880670292 0x1400d80d70b26) (w 0x640048199001a 0x6640048007001a 0x62c01f817a801b 0x3c0eb80310326)))) (q (q (q (w 0x35c33f80df10e6 0x37c418801c801f 0x315400140138ede 0x3c00c8775011a) (w 0x35c33f823b0026 0x9cc3b687690e36 0x240cc800d0ede 0x49a001c007000a)) (q (w 0x71a003c00301c2 0x1dc4017899903a2 0x36c49f80d70ca6 0x17c3b7876d04e6) (w 0x4543b1805f0172 0x1c139876d0066 0x34406b85bb0ca6 0x14001819901c2))) (q (q (w 0x145a380b48007 0xcdc08486c2800f 0x17c03183870d66 0x54c049819d0022) (w 0x1c002819900a6 0x22cc3b140078006 0x25c01540098ee2 0x2406e863f0952)) (q (w 0x1c02680030332 0x144bd804e8013 0x1340018009004a 0x60b38001000e) (w 0xb6400040038016 0x1e00a8000800b 0x732004c2db0001 0x1c3ca80310162))))) (q (q (w 0x5a003c001000a 0xc000879100ca 0x2e07881668007 0x1e62001c003000d) (w 0x1e8c001819d0016 0xe0c00087910332 0x50012 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h15 h31 h40 h55 h59 h61 h62 h79 h80 h95 h96 h112 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4160,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z1210 96),Z2233,Z3620⟩,⟨(R u40 Z366 40),Z1403,Z2624,Z3841⟩,⟨(R (R Z668 u78 78) u79 79),Z1765,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3948 u78 78)⟩,⟨(R u82 Z1009 82),Z1997,(R u63 Z3269 63),Z4057⟩⟩,⟨⟨(R u1 Z104 1),Z1259,(R Z2302 u61 61),Z3690⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),Z2670,Z3879⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1800 34) 40),(R Z2962 u123 123),Z3986⟩,⟨Z1064,Z2077,Z3392,Z4093⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1296 18),(R (R Z2380 u78 78) u126 126),Z3741⟩,⟨(R u15 Z531 15),(R u96 Z1527 96),Z2706,(R Z3907 u72 72)⟩,⟨Z917,Z1872,Z3085,Z4017⟩,⟨(R u82 Z1109 82),Z2116,Z3491,Z4112⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1364 u31 31) u59 59),Z2538,Z3801⟩,⟨Z618,(R u34 Z1720 34),(R u62 Z2762 62),(R Z3928 u76 76)⟩,⟨Z962,(R u34 Z1910 34),(R u127 (R u125 Z3164 125) 127),Z4037⟩,⟨Z1167,(R Z2195 u59 59),Z3560,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1217 96),(R u112 Z2250 112),Z3637⟩,⟨(R u1 Z415 1),(R Z1415 u32 32),(R (R Z2642 u119 119) u123 123),Z3859⟩,⟨(R Z694 u16 16),Z1778,Z2932,(R Z3953 u78 78)⟩,⟨Z1025,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3321,Z4061⟩⟩,⟨⟨(R u65 Z127 65),Z1265,(R u125 Z2319 125),Z3703⟩,⟨Z460,(R u125 Z1482 125),Z2679,Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1811 34) 40),Z2969,Z3995⟩,⟨Z1074,Z2088,Z3432,Z4097⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1316 82),(R u63 Z2399 63),Z3769⟩,⟨(R (R Z560 u76 76) u79 79),(R u96 (R u80 Z1644 80) 96),(R (R Z2724 u55 55) u61 61),(R Z3913 u72 72)⟩,⟨Z934,Z1880,(R Z3096 u59 59),Z4022⟩,⟨(R u82 Z1119 82),(R u34 Z2134 34),Z3505,Z4118⟩⟩,⟨⟨(R u15 Z314 15),Z1370,(R u34 (R u18 Z2560 18) 34),Z3809⟩,⟨(R u15 Z622 15),(R u98 Z1732 98),Z2782,(R Z3933 u76 76)⟩,⟨Z967,(R u34 Z1924 34),(R u62 Z3192 62),Z4042⟩,⟨(R (R Z1179 u95 95) u119 119),Z2205,Z3577,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1235,(R u112 Z2261 112),Z3649⟩,⟨(R u1 Z423 1),(R u96 Z1427 96),Z2647,Z3864⟩,⟨(R (R u15 Z746 15) u16 16),Z1789,(R (R Z2938 u59 59) u61 61),(R Z3957 u78 78)⟩,⟨Z1038,(R u40 Z2021 40),Z3328,Z4080⟩⟩,⟨⟨Z146,Z1274,(R u62 Z2335 62),Z3719⟩,⟨Z512,(R Z1494 u95 95),Z2690,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R u62 Z2978 62),Z4006⟩,⟨(R u18 Z1082 18),Z2096,Z3460,Z4103⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3786⟩,⟨Z569,(R u34 (R u1 Z1663 1) 34),Z2736,(R (R Z3918 u76 76) u78 78)⟩,⟨Z940,Z1892,(R (R Z3118 u123 123) u128 128),Z4027⟩,⟨Z1141,(R u98 Z2154 98),Z3538,Z4122⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨(R u15 Z631 15),(R u98 Z1739 98),(R Z2801 u126 126),(R Z3937 u76 76)⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),(R u62 (R Z3199 u61 61) 62),Z4046⟩,⟨Z1185,(R (R Z2219 u111 111) u123 123),Z3589,Z4149⟩⟩⟩,⟨⟨⟨Z88,Z1247,Z2283,Z3670⟩,⟨(R u65 Z441 65),(R Z1444 u76 76),Z2655,Z3874⟩,⟨(R (R u15 Z750 15) u31 31),Z1794,Z2948,Z3982⟩,⟨Z1048,Z2064,Z3339,Z4084⟩⟩,⟨⟨(R u1 Z205 1),Z1286,(R u62 Z2348 62),Z3729⟩,⟨(R u15 Z519 15),(R u62 Z1510 62),Z2696,(R Z3901 u72 72)⟩,⟨(R u82 Z910 82),Z1854,Z3007,Z4011⟩,⟨(R u18 Z1094 18),Z2111,Z3465,Z4108⟩⟩,⟨⟨Z249,Z1343,Z2512,Z3793⟩,⟨(R Z586 u16 16),(R u98 (R u65 Z1689 65) 98),Z2753,(R Z3923 u76 76)⟩,⟨Z951,Z1903,(R Z3123 u128 128),Z4031⟩,⟨(R (R Z1155 u31 31) u55 55),Z2172,Z3543,Z4128⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1394,(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨Z663,Z1746,Z2898,(R Z3943 u78 78)⟩,⟨(R u82 Z997 82),(R u40 Z1959 40),(R u63 Z3235 63),Z4052⟩,⟨Z1192,Z2226,Z3595,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4162,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1212,Z2239,Z3632⟩,⟨(R u40 Z372 40),Z1404,Z2630,Z3848⟩,⟨Z681,Z1768,(R (R Z2911 u104 104) u128 128),(R Z3949 u78 78)⟩,⟨(R u82 Z1011 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3317,Z4058⟩⟩,⟨⟨Z113,Z1260,Z2307,Z3691⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u61 61),Z2671,Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),Z2965,Z3992⟩,⟨Z1070,Z2080,Z3395,Z4094⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1299 18),(R u63 Z2394 63),Z3756⟩,⟨Z554,(R u96 Z1528 96),Z2710,(R Z3908 u72 72)⟩,⟨Z922,Z1874,(R Z3092 u59 59),Z4018⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),Z3495,Z4114⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1366 u31 31) u59 59),Z2539,Z3803⟩,⟨(R u15 Z619 15),(R u34 (R Z1729 u2 2) 34),(R u62 Z2767 62),(R Z3929 u76 76)⟩,⟨Z963,(R u40 (R u34 Z1916 34) 40),(R u127 (R u125 Z3165 125) 127),Z4038⟩,⟨(R Z1176 u95 95),(R Z2196 u59 59),Z3572,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1223 96),(R u112 Z2254 112),Z3639⟩,⟨(R u1 Z417 1),(R u96 Z1421 96),(R Z2644 u123 123),Z3860⟩,⟨(R Z695 u16 16),Z1779,(R (R Z2933 u59 59) u61 61),(R Z3954 u78 78)⟩,⟨Z1027,(R (R Z2010 u111 111) u119 119),Z3323,Z4062⟩⟩,⟨⟨(R u65 Z128 65),Z1267,(R u125 Z2321 125),Z3706⟩,⟨Z471,(R u125 Z1483 125),Z2680,Z3884⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1812 34) 40),(R u62 Z2971 62),Z3996⟩,⟨Z1076,Z2089,Z3434,Z4098⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1319 82),(R u63 (R u15 Z2401 15) 63),Z3773⟩,⟨(R (R Z561 u76 76) u79 79),(R u96 (R u80 Z1646 80) 96),(R (R Z2726 u55 55) u61 61),(R Z3914 u72 72)⟩,⟨Z935,Z1881,Z3111,Z4023⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),Z3517,Z4119⟩⟩,⟨⟨(R u15 Z315 15),Z1375,(R u34 (R u18 Z2561 18) 34),Z3814⟩,⟨Z625,(R u98 Z1735 98),Z2783,(R Z3934 u76 76)⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R u62 Z3193 62),Z4043⟩,⟨(R (R Z1180 u95 95) u119 119),Z2211,Z3578,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1236,(R u112 Z2266 112),Z3651⟩,⟨(R u1 Z424 1),Z1429,Z2652,Z3866⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1790,(R u125 Z2943 125),(R Z3958 u78 78)⟩,⟨Z1039,(R u40 Z2027 40),Z3333,Z4081⟩⟩,⟨⟨Z158,Z1277,(R u62 Z2337 62),Z3721⟩,⟨(R u15 Z513 15),Z1500,Z2691,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2989,Z4008⟩,⟨(R u18 Z1083 18),Z2102,Z3462,Z4104⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2488,Z3787⟩,⟨Z573,(R u34 (R u1 Z1666 1) 34),(R u125 Z2743 125),(R Z3920 u76 76)⟩,⟨Z941,Z1893,(R (R Z3119 u123 123) u128 128),Z4028⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3539,Z4125⟩⟩,⟨⟨Z342,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨(R u15 Z632 15),(R u98 Z1740 98),(R Z2804 u126 126),(R Z3938 u76 76)⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R u62 (R Z3200 u61 61) 62),Z4047⟩,⟨Z1186,(R (R Z2221 u111 111) u123 123),Z3591,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1248,(R Z2297 u61 61),Z3684⟩,⟨(R u65 Z443 65),Z1447,Z2656,Z3875⟩,⟨(R u18 (R u1 Z833 1) 18),Z1795,(R u125 Z2955 125),Z3983⟩,⟨Z1051,Z2065,Z3341,Z4090⟩⟩,⟨⟨(R u1 Z206 1),Z1288,(R u62 Z2349 62),Z3733⟩,⟨Z522,(R u62 Z1519 62),Z2697,(R Z3902 u72 72)⟩,⟨(R u82 Z912 82),Z1866,(R Z3016 u126 126),Z4012⟩,⟨(R u82 Z1103 82),Z2112,Z3467,Z4109⟩⟩,⟨⟨Z261,Z1349,Z2513,Z3794⟩,⟨(R Z587 u16 16),(R u98 (R u65 Z1692 65) 98),(R u62 Z2755 62),(R Z3924 u76 76)⟩,⟨Z952,Z1904,(R u127 (R u125 Z3161 125) 127),Z4032⟩,⟨Z1156,Z2179,Z3547,Z4129⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z1397,(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨Z664,Z1751,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3944 u78 78)⟩,⟨(R u82 Z998 82),(R u40 Z1965 40),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4053⟩,⟨Z1198,Z2227,Z3596,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4163,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1213 96),Z2243,Z3633⟩,⟨(R Z374 u16 16),Z1410,Z2636,Z3854⟩,⟨(R Z692 u16 16),Z1769,Z2912,(R Z3950 u78 78)⟩,⟨Z1021,(R (R Z2006 u104 104) u111 111),Z3318,Z4059⟩⟩,⟨⟨(R u65 Z125 65),Z1262,(R u125 Z2308 125),Z3697⟩,⟨(R u65 Z452 65),Z1478,Z2673,Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),(R u62 Z2966 62),Z3993⟩,⟨Z1071,Z2083,Z3397,Z4095⟩⟩,⟨⟨Z218,(R u18 Z1303 18),(R u63 Z2396 63),Z3763⟩,⟨Z558,(R (R Z1551 u78 78) u126 126),(R (R Z2721 u55 55) u61 61),(R Z3911 u72 72)⟩,⟨Z924,Z1875,(R Z3093 u59 59),Z4020⟩,⟨(R u82 Z1114 82),(R u34 Z2122 34),Z3496,Z4116⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3805⟩,⟨(R u15 Z620 15),(R u98 Z1730 98),(R u62 Z2768 62),(R Z3930 u76 76)⟩,⟨Z964,(R u40 (R u34 Z1918 34) 40),(R u127 (R u125 Z3166 125) 127),Z4039⟩,⟨(R (R Z1177 u95 95) u119 119),Z2198,Z3574,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1226 96),(R u112 Z2255 112),Z3641⟩,⟨(R u1 Z420 1),Z1424,(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u15 Z735 15),Z1780,(R (R Z2934 u59 59) u61 61),(R Z3955 u78 78)⟩,⟨Z1032,(R u40 Z2015 40),Z3325,Z4063⟩⟩,⟨⟨(R u65 Z129 65),Z1271,(R Z2324 u111 111),Z3716⟩,⟨Z472,(R u125 Z1491 125),Z2681,Z3885⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),(R u62 Z2972 62),Z3998⟩,⟨(R u18 Z1077 18),Z2091,Z3452,Z4099⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),(R u63 (R u15 Z2402 15) 63),Z3774⟩,⟨(R (R Z563 u76 76) u79 79),(R u96 (R u80 Z1649 80) 96),(R u125 Z2734 125),(R Z3915 u72 72)⟩,⟨Z936,Z1882,Z3113,Z4024⟩,⟨Z1129,(R u98 Z2148 98),Z3521,Z4120⟩⟩,⟨⟨(R u15 Z317 15),Z1381,(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨Z628,(R u98 Z1736 98),Z2789,(R Z3935 u76 76)⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R u62 Z3194 62),Z4044⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3579,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1239,(R Z2273 u76 76),Z3661⟩,⟨(R u1 Z426 1),(R u96 Z1433 96),Z2653,Z3868⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1791,(R u125 Z2944 125),(R Z3959 u78 78)⟩,⟨Z1043,(R u40 Z2030 40),Z3335,Z4082⟩⟩,⟨⟨Z159,Z1282,Z2338,Z3722⟩,⟨(R u15 Z517 15),(R u62 Z1507 62),Z2692,(R Z3899 u72 72)⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2994,Z4009⟩,⟨(R u18 Z1087 18),Z2103,Z3463,Z4106⟩⟩,⟨⟨(R u65 Z239 65),Z1337,Z2499,Z3789⟩,⟨Z575,(R u34 (R u1 Z1668 1) 34),(R u125 Z2744 125),(R Z3921 u76 76)⟩,⟨Z948,Z1894,(R (R Z3120 u123 123) u128 128),Z4029⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3540,Z4126⟩⟩,⟨⟨Z345,(R (R Z1392 u95 95) u123 123),Z2594,Z3828⟩,⟨(R u15 Z633 15),(R u98 Z1742 98),Z2859,(R Z3941 u78 78)⟩,⟨(R u18 Z983 18),(R Z1955 u104 104),(R u62 (R Z3201 u61 61) 62),Z4048⟩,⟨Z1188,(R (R Z2222 u111 111) u123 123),Z3593,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1251,(R Z2299 u61 61),Z3686⟩,⟨(R u65 Z446 65),(R (R Z1469 u31 31) u61 61),Z2664,Z3876⟩,⟨(R u18 (R u1 Z836 1) 18),Z1796,(R u125 Z2956 125),Z3984⟩,⟨Z1053,Z2070,Z3343,Z4091⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1290 18),(R u112 Z2356 112),Z3735⟩,⟨(R u15 Z524 15),(R u62 Z1520 62),Z2699,(R Z3905 u72 72)⟩,⟨(R u82 Z914 82),Z1867,(R Z3017 u126 126),Z4013⟩,⟨(R u82 Z1107 82),Z2114,Z3488,Z4110⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z1355,Z2525,Z3799⟩,⟨(R Z588 u16 16),(R u98 (R u65 Z1694 65) 98),Z2757,(R Z3926 u76 76)⟩,⟨Z960,Z1905,(R u127 (R u125 Z3162 125) 127),Z4034⟩,⟨Z1158,(R Z2191 u59 59),Z3553,Z4130⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z1398,(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R (R Z666 u78 78) u79 79),Z1763,(R (R Z2907 u119 119) u128 128),(R Z3945 u78 78)⟩,⟨(R u82 Z1000 82),Z1969,(R u63 (R u62 Z3265 62) 63),Z4054⟩,⟨Z1201,Z2231,Z3604,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1215,(R Z2244 u48 48),Z3635⟩,⟨Z406,Z1414,(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨(R Z693 u16 16),Z1777,Z2922,(R Z3951 u78 78)⟩,⟨Z1023,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3319,Z4060⟩⟩,⟨⟨(R u65 Z126 65),Z1264,(R u125 Z2310 125),Z3701⟩,⟨Z459,(R u125 Z1480 125),Z2678,Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1810 34) 40),Z2968,Z3994⟩,⟨Z1072,Z2086,Z3405,Z4096⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1308 18),(R u63 (R u15 Z2398 15) 63),Z3765⟩,⟨(R (R Z559 u76 76) u79 79),(R u96 Z1643 96),(R (R Z2722 u55 55) u61 61),(R Z3912 u72 72)⟩,⟨Z926,Z1877,(R Z3094 u59 59),Z4021⟩,⟨(R u82 Z1115 82),(R u34 Z2132 34),Z3500,Z4117⟩⟩,⟨⟨Z310,Z1369,(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R u15 Z621 15),(R u98 Z1731 98),Z2776,(R Z3932 u76 76)⟩,⟨Z966,(R u34 Z1922 34),(R (R u125 Z3175 125) u126 126),Z4040⟩,⟨(R Z1178 u119 119),Z2200,Z3575,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1231 u72 72),Z2257,Z3644⟩,⟨(R u1 Z421 1),(R u96 Z1425 96),(R (R Z2646 u119 119) u123 123),Z3862⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1781,(R (R Z2935 u59 59) u61 61),(R Z3956 u78 78)⟩,⟨Z1037,(R u40 Z2018 40),Z3327,Z4079⟩⟩,⟨⟨(R u65 Z130 65),Z1273,Z2329,Z3718⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u125 Z1493 125),Z2682,Z3886⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),(R u62 Z2977 62),Z4005⟩,⟨(R u18 Z1081 18),Z2093,Z3458,Z4100⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1325 82),(R u112 (R u80 Z2474 80) 112),Z3784⟩,⟨(R Z564 u79 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u125 Z2735 125),(R Z3916 u72 72)⟩,⟨Z937,Z1887,Z3117,Z4026⟩,⟨Z1130,(R u98 Z2151 98),Z3524,Z4121⟩⟩,⟨⟨(R u15 Z318 15),(R Z1388 u95 95),(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u15 Z630 15),(R u98 Z1737 98),Z2795,(R Z3936 u76 76)⟩,⟨(R u18 Z973 18),(R u98 Z1948 98),(R u62 (R Z3198 u61 61) 62),Z4045⟩,⟨Z1182,(R Z2218 u111 111),Z3582,Z4148⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1242,Z2276,Z3665⟩,⟨Z429,(R u96 Z1438 96),Z2654,Z3873⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1792,(R u125 Z2945 125),Z3981⟩,⟨Z1044,(R (R u40 Z2032 40) u48 48),Z3337,Z4083⟩⟩,⟨⟨Z194,Z1285,(R u62 Z2339 62),Z3724⟩,⟨(R u15 Z518 15),(R u62 Z1509 62),Z2693,(R Z3900 u72 72)⟩,⟨(R u82 Z909 82),Z1852,Z2995,Z4010⟩,⟨(R u18 Z1089 18),Z2106,Z3464,Z4107⟩⟩,⟨⟨Z244,Z1341,Z2511,Z3792⟩,⟨Z581,(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),(R Z3922 u76 76)⟩,⟨Z950,Z1901,(R (R Z3122 u123 123) u128 128),Z4030⟩,⟨(R (R Z1154 u31 31) u55 55),Z2170,Z3542,Z4127⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨(R u15 Z634 15),(R u98 (R Z1745 u66 66) 98),(R Z2881 u55 55),(R Z3942 u78 78)⟩,⟨(R u18 Z985 18),Z1958,(R u62 (R Z3202 u61 61) 62),Z4051⟩,⟨Z1189,Z2223,Z3594,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1256,(R Z2300 u61 61),Z3689⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u61 61),Z2665,Z3877⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,(R u125 Z2957 125),Z3985⟩,⟨Z1063,Z2076,Z3363,Z4092⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1293 18),(R u112 Z2357 112),Z3739⟩,⟨(R u15 Z529 15),(R Z1521 u32 32),Z2700,(R Z3906 u72 72)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1868,Z3071,Z4014⟩,⟨(R u82 Z1108 82),Z2115,Z3489,Z4111⟩⟩,⟨⟨Z300,(R (R Z1363 u31 31) u59 59),Z2537,Z3800⟩,⟨(R Z590 u16 16),(R u98 (R u65 Z1695 65) 98),(R u62 Z2761 62),(R Z3927 u76 76)⟩,⟨Z961,(R u40 (R u34 Z1906 34) 40),(R u127 (R u125 Z3163 125) 127),Z4036⟩,⟨Z1161,(R Z2193 u59 59),Z3559,Z4131⟩⟩,⟨⟨(R u40 Z363 40),Z1402,Z2623,Z3837⟩,⟨(R (R Z667 u78 78) u79 79),Z1764,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3947 u78 78)⟩,⟨(R u82 Z1007 82),(R Z1984 u55 55),(R u63 (R u62 Z3266 62) 63),Z4055⟩,⟨(R Z1203 u32 32),Z2232,Z3613,Z4159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
