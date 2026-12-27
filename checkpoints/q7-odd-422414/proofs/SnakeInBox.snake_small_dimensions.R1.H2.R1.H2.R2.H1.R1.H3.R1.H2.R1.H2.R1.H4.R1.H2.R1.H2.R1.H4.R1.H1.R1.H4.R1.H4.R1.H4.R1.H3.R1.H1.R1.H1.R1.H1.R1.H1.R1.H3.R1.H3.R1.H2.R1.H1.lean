import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737416622125) (lf 63227757748243) (lf 3449251)) (node (lf 1204243) (lf 101717107859607) (lf 12765570287955625000986) (lf 3424599)) (node (lf 120407060603027) (lf 68723570860061) (lf 15504007367) (lf 117657408552976)) (node (lf 3288670247) (lf 7047159881) (lf 1099011914909499570) (lf 126457662455886))) (node (node (lf 7305658333200028598407) (lf 864788446912544912) (lf 6241853525) (lf 3260709)) (node (lf 954848893111279762) (lf 66524816023605) (lf 68725718605853) (lf 3424615)) (node (lf 10478164998020038606860) (lf 139101174472877) (lf 59930565173323) (lf 1245208)) (node (lf 1400875) (lf 129207314784459) (lf 139104933028021) (lf 136354072559706))) (node (node (lf 13624270987) (lf 133602945163411) (lf 12617996332616565440534) (lf 3408183)) (node (lf 100615582834823) (lf 106115288604825) (lf 1135028616763637916) (lf 3482023)) (node (lf 1253521) (lf 106115490054320) (lf 1062978719843958954) (lf 126455514972206)) (node (lf 1053944579064430763) (lf 14832738507) (lf 136905574121688) (lf 1053944579064430763))) (node (node (lf 113809185431691) (lf 12416622771) (lf 5973385241) (lf 3522881)) (node (lf 12416393367) (lf 103916399648923) (lf 63229100089443) (lf 3219847)) (node (lf 30239724199943) (lf 113812943986823) (lf 1892527) (lf 119859250413626)) (node (lf 15906250925) (lf 14027448523) (lf 139104597278908) (lf 15906250925)))) (node (node (node (lf 9799024774) (lf 35737416622097) (lf 133605361361107) (lf 3383707)) (node (lf 3422773267) (lf 101167352135830) (lf 121510733439131) (lf 3391835)) (node (lf 12550627475) (lf 68723839311917) (lf 1908841) (lf 1179664)) (node (lf 7046897705) (lf 14564335817) (lf 66528306159669) (lf 136353267253326))) (node (node (lf 110511187370119) (lf 63225878454323) (lf 14564368595) (lf 3244331)) (node (lf 30238247673875) (lf 106115288719541) (lf 6241755165) (lf 3211625)) (node (lf 12684861589) (lf 9298023808194401632412) (lf 1630362445917470762) (lf 102265050841116)) (node (lf 32438747488267) (lf 129206509461643) (lf 1135043461982617780) (lf 133056342933606))) (node (node (lf 7453250302387237781643) (lf 1089971177462849682) (lf 118211661586583) (lf 3522871)) (node (lf 14429642899) (lf 7084382990303170461848) (lf 778319) (lf 3473779)) (node (lf 12953264273) (lf 1745101) (lf 1639370194860736556) (lf 105565330604086)) (node (lf 1417261) (lf 15906513101) (lf 136904768684216) (lf 1417261))) (node (node (lf 11745239183) (lf 16443187381) (lf 136903762043093) (lf 3293509)) (node (lf 119309428007049) (lf 103366643826858) (lf 16242229475) (lf 3359103)) (node (lf 100617059377319) (lf 118211393151111) (lf 63228563054643) (lf 138550948364346)) (node (lf 1433647) (lf 1712209) (lf 25636634718) (lf 1433647)))) (node (node (node (lf 11208302727) (lf 106114751783085) (lf 133605361344659) (lf 3424537)) (node (lf 10403111059) (lf 35737953558581) (lf 120960977617050) (lf 3408225)) (node (lf 14698373275) (lf 106115557187757) (lf 1621361843598065704) (lf 100065759117336)) (node (lf 15637749927) (lf 1663051) (lf 13724918087124272185396) (lf 128657222615126))) (node (node (lf 1138699) (lf 11289920815357093109778) (lf 16443449557) (lf 3457327)) (node (lf 47832447000599) (lf 106115288719513) (lf 139103053766861) (lf 3391851)) (node (lf 1269911) (lf 35738222010417) (lf 15906726091) (lf 119857237147676)) (node (lf 10994736874783114616842) (lf 1053962173263995018) (lf 66527500640313) (lf 136355146301546))) (node (node (lf 25839664226315) (lf 7852171315) (lf 118211594469526) (lf 3473723)) (node (lf 14429905047) (lf 9150449853405299277976) (lf 6241853521) (lf 3277173)) (node (lf 1417385) (lf 56630151028807) (lf 139104127393965) (lf 126456051843126)) (node (lf 3288702989) (lf 15906480269) (lf 14020102025498824900668) (lf 3288702989))) (node (node (lf 11745222791) (lf 1499191) (lf 136903762043033) (lf 3408207)) (node (lf 32437539397643) (lf 102816283967642) (lf 1612345848116297766) (lf 3473791)) (node (lf 100617059360903) (lf 963883583378350214) (lf 1666395090623021106) (lf 126456722931776)) (node (lf 1360112928808026126) (lf 5436448785) (lf 1056889) (lf 1360112928808026126)))) (node (node (node (lf 13355835527) (lf 106114751766673) (lf 1089990970819895442) (lf 3490077)) (node (lf 14161240211) (lf 66524816023607) (lf 6241869909) (lf 3539297)) (node (lf 1286173) (lf 103916399599773) (lf 136355080093896) (lf 117657945423896)) (node (lf 12416524425) (lf 50033081278475) (lf 136905641320629) (lf 126458467762266))) (node (node (lf 10403029131) (lf 102816485367955) (lf 1761367) (lf 3162419)) (node (lf 100615582834835) (lf 136901614297241) (lf 139103053652125) (lf 3244397)) (node (lf 10335993998) (lf 1441222253865271344) (lf 15772442827) (lf 136349911810076)) (node (lf 102816082649227) (lf 6241787981) (lf 13872528070709319761976) (lf 2064508))) (node (node (lf 43433863536651) (lf 4094074901) (lf 8120901719) (lf 3375425)) (node (lf 31337759301653) (lf 1414163272303001626) (lf 1585337443887579216) (lf 3375481)) (node (lf 1368103) (lf 56630151012359) (lf 1925351) (lf 138550679928886)) (node (lf 12684992683) (lf 12322848423588720623686) (lf 139104664395965) (lf 12684992683))) (node (node (lf 44533509398543) (lf 1396146674501730326) (lf 1117012018828214424) (lf 3539279)) (node (lf 10537361547) (lf 35738222026781) (lf 128108608643271) (lf 85771570872336)) (node (lf 1035927981531660455) (lf 5436416071) (lf 133605898215603) (lf 136352327729216)) (node (lf 11745452199) (lf 1728595) (lf 3187075) (lf 11745452199))))) (node (node (node (node (lf 1138823) (lf 26941189365777) (lf 63228026183699) (lf 3482023)) (node (lf 1812127763) (lf 100617327796375) (lf 12765570287955624935450) (lf 3473751)) (node (lf 102814874558603) (lf 35738221977629) (lf 15504007335) (lf 119856431841296)) (node (lf 3825541159) (lf 14027399367) (lf 133605831098546) (lf 128656685744206))) (node (node (lf 40133852274697) (lf 864788446912512144) (lf 7852466261) (lf 3309861)) (node (lf 954862087519248530) (lf 35737953443865) (lf 8389369941) (lf 3457383)) (node (lf 10537361557) (lf 139101174472861) (lf 59930564976683) (lf 136349643374616)) (node (lf 32438747504683) (lf 120410282221707) (lf 1135043461982863540) (lf 138553095848026))) (node (node (lf 11476885643) (lf 133603213598867) (lf 119311441748167) (lf 3424567)) (node (lf 118207768879239) (lf 136902151184553) (lf 1135028616360984732) (lf 3359091)) (node (lf 1581209) (lf 178126521466952) (lf 1941613) (lf 128654538260526)) (node (lf 1053937981860438154) (lf 15906480331) (lf 136905574121656) (lf 1053937981860438154))) (node (node (lf 9731956871) (lf 12685058227) (lf 8120901705) (lf 3547567)) (node (lf 14563877015) (lf 103916399583387) (lf 194621209395299) (lf 3375485)) (node (lf 56628540203047) (lf 127008023060679) (lf 1695919) (lf 128655343566906)) (node (lf 15906349229) (lf 113813078204559) (lf 139104060407996) (lf 15906349229)))) (node (node (node (lf 1105927) (lf 35737416605713) (lf 133605361377491) (lf 3162383)) (node (lf 5570256915) (lf 101167352037526) (lf 121510733373595) (lf 3490139)) (node (lf 14698111123) (lf 68723839311901) (lf 66527500755017) (lf 136349106503696)) (node (lf 11879653543) (lf 15638077641) (lf 68727329415221) (lf 138552290541646))) (node (node (lf 900803498022609030) (lf 32439284424723) (lf 14832804051) (lf 3359023)) (node (lf 47830433718291) (lf 101717107974297) (lf 8389369885) (lf 3309929)) (node (lf 14832345237) (lf 9298010295745849426076) (lf 1630362445917274154) (lf 105563585773596)) (node (lf 58827831894059) (lf 129207314768011) (lf 2039929) (lf 136354877866086))) (node (node (lf 112711552868493) (lf 1089973376486105234) (lf 118761685926086) (lf 3359035)) (node (lf 118209782145171) (lf 9150449853405433594008) (lf 6376087639) (lf 3506547)) (node (lf 105563586494608) (lf 14228750536) (lf 1639378441399271468) (lf 113261912113206)) (node (lf 3288703019) (lf 14027432077) (lf 1121530463204868280) (lf 3288703019))) (node (node (lf 13892722831) (lf 12685058197) (lf 119311441764505) (lf 3342661)) (node (lf 7969822186296669536392) (lf 103366643826842) (lf 16242262243) (lf 3383707)) (node (lf 96218610196615) (lf 127007486173319) (lf 1666395641519816786) (lf 113262583201856)) (node (lf 1360113478899417126) (lf 5436465229) (lf 8658067577) (lf 1360113478899417126)))) (node (node (node (lf 13355786375) (lf 97318524526737) (lf 1089990970954121427) (lf 3490073)) (node (lf 12013723795) (lf 31339772813337) (lf 120960977551514) (lf 3440993)) (node (lf 120409073868947) (lf 139101174472891) (lf 136904835915977) (lf 102264782405656)) (node (lf 12416589993) (lf 50033081294923) (lf 13724936103172250435636) (lf 1753174))) (node (node (lf 1812062219) (lf 102816619602099) (lf 14564368533) (lf 3506479)) (node (lf 47832446984211) (lf 136902151184567) (lf 121510733389981) (lf 3457387)) (node (lf 1269903) (lf 11806492703664571351088) (lf 15906726059) (lf 126454307012636)) (node (lf 102816082665643) (lf 1679437) (lf 13872528070710125199448) (lf 138554169589866))) (node (node (lf 25839664226311) (lf 4094107701) (lf 1777753) (lf 3506491)) (node (lf 118209782145159) (lf 1531963) (lf 12987084340327049003088) (lf 3309941)) (node (lf 1482921) (lf 56630687899719) (lf 138554371817676) (lf 128655075131446)) (node (lf 7315267629) (lf 1695823) (lf 14020102025498824769596) (lf 7315267629))) (node (node (lf 13892706439) (lf 31339772796967) (lf 136903762026649) (lf 3440975)) (node (lf 50031738724379) (lf 1548349) (lf 1612345848116068390) (lf 3506559)) (node (lf 127005875364007) (lf 1035941177416278150) (lf 134706483716307) (lf 128655746220096)) (node (lf 97318524510375) (lf 114912858316945) (lf 8658034753) (lf 97318524510375)))) (node (node (node (lf 11208417415) (lf 106114751733905) (lf 1089990970954113170) (lf 3178789)) (node (lf 14161436819) (lf 31339772715033) (lf 6241869901) (lf 3342691)) (node (lf 33537051025421) (lf 139100906021037) (lf 128108541313192) (lf 119856968712216)) (node (lf 15637881001) (lf 58829174300683) (lf 139104664576213) (lf 128657491050586))) (node (node (lf 11476770955) (lf 133603213615283) (lf 12617996333166656897094) (lf 3326259)) (node (lf 10268893319) (lf 106115288703129) (lf 1135028616763703500) (lf 3309933)) (node (lf 1286297) (lf 12953559225) (lf 15772442795) (lf 138548935098396)) (node (lf 129205167055019) (lf 7315529805) (lf 136905641238745) (lf 136355683172466))) (node (node (lf 43433863536647) (lf 7852236853) (lf 5973401625) (lf 3440961)) (node (lf 48932092846103) (lf 1414163272302936090) (lf 1585337443887546448) (lf 3424633)) (node (lf 30239724216359) (lf 56630687883271) (lf 1925327) (lf 105565599039546)) (node (lf 11611234445) (lf 12322848423588720623630) (lf 139104127525053) (lf 11611234445))) (node (node (lf 44533509398541) (lf 1396146124410372118) (lf 1794139) (lf 3162451)) (node (lf 12550643867) (lf 68723839311931) (lf 15638257863) (lf 100065222246416)) (node (lf 1035923583082487942) (lf 7047028807) (lf 134156727894226) (lf 138551351017536)) (node (lf 11745452175) (lf 63227757764691) (lf 3293443) (lf 11745452175))))) (node (node (node (node (lf 1204359) (lf 35737416622121) (lf 12470512453668838203410) (lf 3514795)) (node (lf 3422740499) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3490135)) (node (lf 120407060603019) (lf 68723839311925) (lf 15503777959) (lf 126453501706256)) (node (lf 3825606697) (lf 14564270279) (lf 2007157) (lf 1687630))) (node (node (lf 84122371432583) (lf 1466419) (lf 5973385237) (lf 3326245)) (node (lf 954862087519273109) (lf 66524816023593) (lf 6241820701) (lf 3539303)) (node (lf 14832345243) (lf 139100905906333) (lf 58830516477995) (lf 138548666662936)) (node (lf 58827026571307) (lf 129207314800843) (lf 1117027414004367540) (lf 128658296356966))) (node (node (lf 13624369291) (lf 837769598330101906) (lf 119311441748119) (lf 3473719)) (node (lf 118209782161559) (lf 136902151184537) (lf 778331) (lf 3391859)) (node (lf 1581201) (lf 1679561) (lf 68726792478797) (lf 1425454)) (node (lf 1053944578930204810) (lf 13758980237) (lf 136905573990584) (lf 1053944578930204810))) (node (node (lf 96216999387271) (lf 16443154611) (lf 5973286937) (lf 3178821)) (node (lf 14563877013) (lf 102816351084699) (lf 133606435250403) (lf 3391869)) (node (lf 56628540137479) (lf 118210990497927) (lf 128658297176238) (lf 1523770)) (node (lf 15906218125) (lf 13893165199) (lf 1139544861982818492) (lf 15906218125)))) (node (node (node (lf 1543626759) (lf 35737416572945) (lf 120410953375891) (lf 3490065)) (node (lf 10403094675) (lf 100617260679318) (lf 120410684874907) (lf 3318163)) (node (lf 12550627467) (lf 68723570810909) (lf 66527500754985) (lf 138548129792016)) (node (lf 12416524455) (lf 15638143177) (lf 64329148440629) (lf 119861129461846))) (node (node (lf 900812294652502150) (lf 63225878470707) (lf 16443416787) (lf 3408175)) (node (lf 30238247673863) (lf 136901614297269) (lf 139103053766869) (lf 3342697)) (node (lf 14832607389) (lf 9298023808193998979228) (lf 1630361895557480490) (lf 113260167282716)) (node (lf 58827026554891) (lf 981897982156300426) (lf 66528306077785) (lf 138553901154406))) (node (node (lf 918820095555379338) (lf 3825639475) (lf 118761685926038) (lf 3391803)) (node (lf 12282159239) (lf 9150418326558640242840) (lf 6376087631) (lf 3539315)) (node (lf 368681) (lf 1630279) (lf 139104127639757) (lf 117659958689846)) (node (lf 4094009387) (lf 15906611405) (lf 2072701) (lf 4094009387))) (node (node (lf 11745222795) (lf 16443220149) (lf 136903762043081) (lf 3211591)) (node (lf 1269787) (lf 103366643761306) (lf 1892455) (lf 3408255)) (node (lf 100616656707719) (lf 127008023044231) (lf 1666395641519816754) (lf 117660629778496)) (node (lf 1360113478899417102) (lf 5436465225) (lf 1056893) (lf 1360113478899417102)))) (node (node (node (lf 10134610055) (lf 106114751783081) (lf 981902380739747986) (lf 3162395)) (node (lf 14161207443) (lf 35737953558569) (lf 120410617757850) (lf 3490145)) (node (lf 120409073868939) (lf 103916399665309) (lf 136904835915945) (lf 105563317338136)) (node (lf 11879653513) (lf 58829174317131) (lf 139104933028083) (lf 136353804124246))) (node (node (lf 5033287691) (lf 100617462112403) (lf 16443482325) (lf 3522863)) (node (lf 47832446984199) (lf 101717107875993) (lf 139103053766813) (lf 3506539)) (node (lf 1237135) (lf 1441222253865304120) (lf 130307900334251) (lf 128653330300956)) (node (lf 102815948431499) (lf 6241755211) (lf 13872528070710125199416) (lf 1982578))) (node (node (lf 43431850270727) (lf 3825639445) (lf 5973401685) (lf 3522875)) (node (lf 7896026202252887867526) (lf 33539064487979) (lf 1585318752055656528) (lf 3342709)) (node (lf 1482925) (lf 56630687948871) (lf 130307833036972) (lf 1490998)) (node (lf 7315365933) (lf 44535523139655) (lf 14020102025498287898684) (lf 7315365933))) (node (node (lf 13892968591) (lf 1396146674501828646) (lf 136903761928345) (lf 3457359)) (node (lf 10404368996933625331722) (lf 35738222026805) (lf 1612345298024710182) (lf 3539327)) (node (lf 127005875298439) (lf 1035945575462789254) (lf 134706483716275) (lf 1572928)) (node (lf 11879702699) (lf 114912858284177) (lf 1056833) (lf 11879702699)))) (node (node (node (lf 13355901063) (lf 864788446912544936) (lf 6241820755) (lf 3195173)) (node (lf 7748434236364146507923) (lf 66524279136281) (lf 8389369947) (lf 3359079)) (node (lf 51131384569883) (lf 139100906021021) (lf 136355079848104) (lf 126454038577176)) (node (lf 15637749897) (lf 120410416455883) (lf 139104664576181) (lf 1785946))) (node (node (lf 13624254603) (lf 102816619585683) (lf 12617996333166656897046) (lf 3424565)) (node (lf 12282175639) (lf 136902151184565) (lf 995415378645057692) (lf 3342701)) (node (lf 1286289) (lf 12953559217) (lf 15772246187) (lf 117659421818926)) (node (lf 129205167022219) (lf 5436448781) (lf 136905641107641) (lf 138555109113976))) (node (node (lf 9961593089371192508422) (lf 7852171285) (lf 66526426882073) (lf 3473729)) (node (lf 10330573028832560988180) (lf 1414162721943142426) (lf 1585337443753328720) (lf 3449251)) (node (lf 56628003282983) (lf 12027736550504451858438) (lf 1925295) (lf 113262180548666)) (node (lf 15906218155) (lf 12322848423588720590862) (lf 139104597410012) (lf 15906218155))) (node (node (lf 10035389090457605750796) (lf 101717107957927) (lf 50033349713947) (lf 3359063)) (node (lf 14698127515) (lf 33539064504349) (lf 15638257831) (lf 102264245534736)) (node (lf 1035927981128999046) (lf 5973352521) (lf 134156727894194) (lf 117661569302606)) (node (lf 792729753094504590) (lf 63228026200147) (lf 3326211) (lf 792729753094504590))))) (node (node (node (node (lf 1204363) (lf 26941189333009) (lf 133605092925651) (lf 3547567)) (node (lf 5570224147) (lf 101167352135846) (lf 121510733439179) (lf 3359067)) (node (lf 120409073885339) (lf 35738221912093) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 7046832169) (lf 15638012103) (lf 68727597867123) (lf 133054732320846))) (node (node (lf 92918464454791) (lf 32439284441139) (lf 7852499029) (lf 3326247)) (node (lf 1237015) (lf 66524816023577) (lf 8389369933) (lf 3178857)) (node (lf 121508719730843) (lf 9298023808194401697948) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 58827831877675) (lf 120410416439435) (lf 1135041812513849524) (lf 1884262))) (node (node (lf 13624500363) (lf 1089973376620331187) (lf 119311441649815) (lf 3506487)) (node (lf 12282159251) (lf 136901614182553) (lf 778327) (lf 3424627)) (node (lf 10537345169) (lf 1745097) (lf 68726792478765) (lf 133052584837166)) (node (lf 1053944579064422538) (lf 14832771277) (lf 1121530463204868280) (lf 1053944579064422538))) (node (node (lf 113809185431687) (lf 12685090997) (lf 8120901657) (lf 3195205)) (node (lf 14564139161) (lf 846779546229620890) (lf 15705358563) (lf 3416479)) (node (lf 10847144912192706764806) (lf 127008023109831) (lf 1990771) (lf 136351925076026)) (node (lf 8707709976289488486540) (lf 936862535504150670) (lf 1056863) (lf 8707709976289488486540)))) (node (node (node (lf 4764852231) (lf 11215841098488869093392) (lf 133605092909203) (lf 3375385)) (node (lf 12013707411) (lf 1515577) (lf 120960977617098) (lf 3375457)) (node (lf 14698111115) (lf 106115557187765) (lf 1621353597059530792) (lf 85772107743256)) (node (lf 11342766217) (lf 15638012041) (lf 68727597867061) (lf 126458199326806))) (node (node (lf 900812294652559497) (lf 11289920813158069854226) (lf 14832836821) (lf 3440943)) (node (lf 47830433718279) (lf 106115288719529) (lf 121510733455517) (lf 3359083)) (node (lf 121508719730837) (lf 1581121) (lf 15906726115) (lf 117658213859356)) (node (lf 58827831861259) (lf 1053955576194228362) (lf 66528305946681) (lf 1917034))) (node (node (lf 1171471) (lf 4094074931) (lf 118761685827734) (lf 3440955)) (node (lf 14429642887) (lf 9150449853405433495704) (lf 6376054863) (lf 3178869)) (node (lf 160532187676712) (lf 47834058006599) (lf 139104127639725) (lf 119858981978166)) (node (lf 4094042157) (lf 14832738445) (lf 14020102025498824900700) (lf 4094042157))) (node (node (lf 13892706443) (lf 9002857885867424759956) (lf 119311441666201) (lf 3359055)) (node (lf 32437539397651) (lf 846779546229620890) (lf 1612345848116297798) (lf 3441023)) (node (lf 127005875314855) (lf 1035945575865450695) (lf 1666395641519685682) (lf 119859653066816)) (node (lf 1360113478899384334) (lf 5436465169) (lf 8658067521) (lf 1360113478899384334)))) (node (node (node (lf 11208351879) (lf 97318524493969) (lf 1089988771796639890) (lf 3375389)) (node (lf 12013756563) (lf 35737953558553) (lf 1810525) (lf 3514795)) (node (lf 8043618171440365453450) (lf 139100906021045) (lf 136904835670185) (lf 113259898847256)) (node (lf 15637815465) (lf 58829979639883) (lf 136905641320661) (lf 138552827412566))) (node (node (lf 2885902347) (lf 133602945179827) (lf 14832803989) (lf 3211569)) (node (lf 10268893331) (lf 136901614297257) (lf 139103053717661) (lf 3539307)) (node (lf 10403111055) (lf 1441222253865304112) (lf 130307900137643) (lf 1277980)) (node (lf 129205167038635) (lf 7315497035) (lf 13872528070710125068344) (lf 2031736))) (node (node (lf 43433863553039) (lf 7852204085) (lf 5973401673) (lf 3350935)) (node (lf 1253401) (lf 1414163272303001642) (lf 1585337443887579224) (lf 3252619)) (node (lf 12081004712) (lf 47834057990151) (lf 138554371571884) (lf 136351656640566)) (node (lf 11879686315) (lf 44535523106831) (lf 139104664527037) (lf 11879686315))) (node (node (lf 7600842263877932630150) (lf 1396146674501828630) (lf 977398781112287384) (lf 3490127)) (node (lf 10537361555) (lf 35738222026797) (lf 15638257891) (lf 83572547584016)) (node (lf 819750800968704134) (lf 1646665) (lf 134706483585203) (lf 133053792796736)) (node (lf 11879702695) (lf 114912656949392) (lf 3162371) (lf 11879702695)))) (node (node (node (lf 13356032135) (lf 797232803100295312) (lf 7852433491) (lf 3227941)) (node (lf 29139004497941) (lf 35737953542169) (lf 6241869853) (lf 3408231)) (node (lf 10478164998020038606868) (lf 139101174472885) (lf 1925227) (lf 128653061865496)) (node (lf 8560118009301034123400) (lf 113813212455051) (lf 139104933028053) (lf 133055537627226))) (node (node (lf 11476787339) (lf 133603213631667) (lf 12617996333166656798742) (lf 3359031)) (node (lf 14429659287) (lf 136901614280857) (lf 1135028616763703452) (lf 3285391)) (node (lf 1581213) (lf 12953526449) (lf 129207851638955) (lf 119858445107246)) (node (lf 837765199746654346) (lf 7315628109) (lf 136904835801273) (lf 837765199746654346))) (node (node (lf 9731956875) (lf 93091568025198314593337364) (lf 8120901717) (lf 3506497)) (node (lf 10330573028832560971784) (lf 103916399648939) (lf 1859683) (lf 3187075)) (node (lf 56628540153895) (lf 118211393167559) (lf 1892559) (lf 117660227125306)) (node (lf 12685025453) (lf 12322848423038629232654) (lf 139104597409980) (lf 12685025453))) (node (node (lf 7674638247921714299016) (lf 101717107957911) (lf 12765570287955625001034) (lf 3408215)) (node (lf 102814874558611) (lf 33539064438813) (lf 128108608413863) (lf 105562780467216)) (node (lf 1384489) (lf 7047094345) (lf 134156727763122) (lf 119860592590926)) (node (lf 1450033) (lf 63228026216531) (lf 3350935) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf623dfc40b0895 0xe241a547c18992 0x1f161a6844a8f87 0x18ba34ec6eb0d39) (w 0x1f2635087c78dba 0x1f2e3db84670e41 0x19823e6c09105d5 0x1b7436d46618c0e)) (q (w 0x1f461c484788f9f 0x18aa237c46f0695 0x1b74349462b8dd6 0x16dc26d86db0fa7) (w 0x1f5637985e88db7 0x1ba42f447d78c0a 0x1f6636c86098c12 0x1ba23edc6eb0d1d))) (q (q (w 0x1ba62f4868f0dd6 0x1bac32547dd89b6 0x188a3efc68f0c97 0x1f860a786690d1a) (w 0x1f642db47e38686 0x1a8e30186a28fb3 0x63414447e589ea 0x1fa614782888fcf)) (q (w 0xd2a3f5c40b091d 0x18321f9c3f307ea 0x58c0f543f58d2e 0x1fb611f82e88c1b) (w 0x1fbe3ce849f0e6d 0xbaa3f8c2f90e6d 0x1d523f9c2430212 0x7b23fac7a702de)))) (q (q (q (w 0x90c00447f78356 0x186c36f86388ff3 0x4e2117c14f045e 0xa6413a463981a2) (w 0xcce17d83328ff7 0xb23fec2690b51 0xe2422747ff8022 0x141422743838706)) (q (w 0x200e13082449003 0x20160ec81dd0bbd 0x7ba403c64b0cb1 0x1722404c6030c62) (w 0x16542bf480b88e2 0xaee15d8156901b 0x197c34ac6970d29 0x19d2408c4d9101f))) (q (q (w 0x1a5c33b46758d82 0x190a409c6330cef 0x1bac34346018c02 0x194a40ac68f0d0f) (w 0x1b9c32648178c0a 0x205e40b868a9033 0xaea377c6ef0bd1 0xe7424942bb8582)) (q (w 0x11ac23742c18962 0x11be301863088d7 0x22301c8090cb9 0x18fa32ec10b021e) (w 0x206e32c88098dd6 0x1814323481d84f2 0x207e36e86808c0b 0x196233ec6eb0cf9))))) (q (q (q (q (w 0x208e19b88218c12 0x17a431886c10de1 0x18d2412c1ef0c63 0x5cc14646358c0e) (w 0x20a6258834a904f 0x1d363a684590ead 0x1b92415c67d0d1d 0x6440ab482d8dce)) (q (w 0x20c615c8288905f 0x1892419c6650685 0x1f822ffc14f0bfe 0x171212ac34304aa) (w 0x75c17446258b2a 0x20ba3f0c3110682 0x20be2e285c90b32 0xba241ac31305d5))) (q (q (w 0x136241bc2eb0086 0xfc17848398dd2 0x20f6315868e9077 0x4e241fc80f066d) (w 0x103422648418222 0x211603780089087 0x434423c1090011 0x212e03681389093)) (q (w 0x1d409c484d821a 0x214640c8640909f 0x15f2429c27b05b2 0x180c19b48558b2a) (w 0x19be375866e8c07 0x1b9c34448578d1e 0x120442cc67f0d13 0x17bc2f5877890b7)))) (q (q (q (w 0x217e2ca85c090bb 0x21862fa85f10ef1 0x1e62321c7c70c85 0x1cea3d4c7a907fe) (w 0x1dda3e3c2fb05f2 0x1eca431c76f07fe 0x1bca432c7350616 0x17c43db46f38d2e)) (q (w 0xc3c11982e890cf 0x2e411e828890d3 0xd1c1a483f690d7 0x1abe37586ae87ef) (w 0x21b618081ab05b5 0xb2e16781530595 0xb3e0a881550599 0x1b1a437c2090671))) (q (q (w 0x21c632786c78dba 0x1bac36148738ada 0x5e60c681788d87 0x1bae3a781630f31) (w 0x21d636286e70c81 0xbaa3efc7df09b9 0x70a43bc26104ce 0x21e617582f103b2)) (q (w 0x186c43dc6df0bed 0x6b443ec14f0002 0x119c2db41a5834a 0x21fe37386c4835b) (w 0x2440c1ab03e1 0x1a7a2fbc5f90bee 0x214413d45f99032 0x18b234fc22d05ae)))))) (q (q (q (q (q (w 0x221632688838dce 0x1c8a443c2f30669 0xd02444c2970532 0x444248432b8656) (w 0x22360b181f09117 0x174a303c6070ca9 0xa740d646558b0e 0x223e0538138835b)) (q (w 0x1df2448c16309e9 0x16142ee4893898e 0x161417985e0912b 0x21464288274912f) (w 0x224a414c4ad1051 0x10c42d248938992 0x206e40d82769133 0x1b1244dc2650bc1))) (q (q (w 0x150c44a46c59106 0x122417648838ad6 0x22760898490912b 0xb62359c6c10d65) (w 0x6ac29546c1845a 0x1ac637386b0913f 0x10b420b48a18c82 0x22962a185e29147)) (q (w 0xbc2453c60705ad 0x58c13a48a98222 0x22b621a85e29157 0x19ee33286df0cf5) (w 0x1782457c0730011 0x82438448b18626 0xa2245ac7451167 0xa743bc48b7844a)))) (q (q (q (w 0x22e620584948ef3 0x5ea350c6dd0d41 0xc0439547e78fce 0x6c00f84509177) (w 0x22fe217834a917b 0x230600b801f07cd 0x1132461c01f089d 0xf0424848c5870a)) (q (w 0x23260858138918f 0x1242465c36908a1 0xb42466c34b085e 0x10ac1a548cf82a2) (w 0x88c0a8822091a3 0x88e44185268443 0xb22441c5090b91 0x66c28d48d384c2))) (q (q (w 0x125246ac5c10b8a 0x1acc29548d78756 0x236e0c6817a91b3 0x199246ec7e70519) (w 0x19961a1800110f6 0x158443dc55d09cd 0x89c115887c91bf 0x176413685a8844f)) (q (w 0x238e26f857c91c3 0xbc2472c23f0519 0xc4417648e7847e 0x23ae21885dc91d3) (w 0xcb2476c60705b1 0x1dea477c5d904da 0xdc2478c5ed0bea 0x20fc26b4371870a))))) (q (q (q (q (w 0x12fc1a484c0907f 0x13062fa883e897f 0x124a41fc40b0899 0x15ea479c4b10742) (w 0x11b42e048f5886a 0x66c2e248f78a2e 0x231422848f98b82 0xf1c1e7807e918b)) (q (w 0x231e463849491f7 0x1f6247ec23f0b05 0x1ba426b48ff8b0e 0x240e34486ec9203) (w 0x1274482c5e908fe 0x1992483c4c50bda 0xeba1ccc3930732 0x2426248848f008a))) (q (q (w 0x242e13285770b49 0xbc2486c11105d5 0x20ac26d453f8a7e 0x1f5c345490f887e) (w 0x99413682e88faf 0x244e1b384509223 0x120448ac81509ad 0x246611f857c922f)) (q (w 0x9da302c6050d09 0x1f4c26b491b844a 0x6f447346818d02 0x24761f684da8fa7) (w 0x17a248fc46709ad 0x1b9e37386ed8dda 0x1bcc34246e58dca 0x1b942e746f38bd2)))) (q (q (q (w 0x248e25589009243 0xd0a492c49d1201 0x1f6c31f466b8cd6 0x1f6e03781388c7f) (w 0x1a12378c6f10bd1 0x6f43fc46858d2e 0xb7430386f4924f 0x198c32449298bd2)) (q (w 0x17a413b86f50c93 0x112c00e844c8cc7 0x24b618082d89257 0x24be49583730895) (w 0xa1c144801b02f5 0x1a4c40f843c9263 0x24d604a82889267 0x193248ac91508fd))) (q (q (w 0x1b9e16d864d8dce 0x177249bc26d05d5 0x131449249398b2a 0x24ee2de8288924b) (w 0x146a49ec4531201 0x25062e4893f8322 0x123a334c6690685 0x9942d449438742)) (q (w 0xd0a4a2c57b0b06 0x1a5c345467b8cf6 0x251e217848e8d17 0xb624a4c1150929) (w 0x240c240464d8c9a 0xd9c22549038bd2 0x2536067844e9297 0xf724a7c0770271))))))) (q (q (q (q (q (q (w 0x6c1434951869a 0xacc2e249538512 0x1ffe0c787fe92ab 0x2382457c06f115d) (w 0x17c40d648e1886a 0x243e263890e835b 0x248bc4c5122d 0x17f400045fb8bf6)) (q (w 0x17f630d814e8003 0x53a30dc61d029d 0x18840a7461d8c3e 0x53e311814e8c3f) (w 0xd0a12fc63d04bd 0x1bd42f443438cce 0x184636e86108bd3 0x184a12fc6dd04bd))) (q (q (w 0x1a5c30c46138d2e 0x182e36f860a8c33 0x186a30ac6df0c29 0x1b841a1461b8dc2) (w 0x187636b861c8687 0x17ea30fc6bf0c3d 0x1a3433445fb8d1a 0x188e32b86268c43)) (q (w 0x2313c6570c75 0x10b448540018cae 0xcce2f783328c77 0x19c231ec5ed1249) (w 0x3cc49646578d12 0x19a613f88028ccf 0xcd2338c0170519 0xe5c482468d85f2)))) (q (q (q (w 0x105404d857c8d2f 0x142c28687e28d7f 0x1b7602181c28daf 0x1b7e002809511b9) (w 0x1b86003809910f1 0x124a37ac1590515 0x10ac47a49058746 0x15f4216858291eb)) (q (w 0x17840f185549217 0x24b607d82ea924b 0x19924abc3090bfd 0x224acc357069e) (w 0xce24adc0cd018e 0x25420a495d9042 0x1a6e000869a92bf 0x15fa4b0c03f0385))) (q (q (w 0x2596112896387f2 0x238a4b3c005022d 0x31c14448e3844a 0x8943f449698482) (w 0x25ae18985e28fd3 0x12424b6c18b050d 0x21e24b7c0ed07f2 0x103c2284971847e)) (q (w 0x25d61b6845092e7 0x15602a835907b9 0x55a1acc4030731 0x25de15e84038586) (w 0x17824bcc8210669 0xbcc411497b885a 0x25fe058843c92fb 0xd5c1ccc34f0731))))) (q (q (q (q (w 0x1aae31086aa9303 0x143e30d86a90a1d 0x224c1c1110925 0x24942ee49858122) (w 0x261e1fc844c924b 0x1b7a4c4c2fb1045 0x9b42d246df8136 0x263600c84509317)) (q (w 0x262e2ee898b0bc5 0x1132007c00f06b9 0x12e41a5435d817e 0x1af24c8c4b7131f) (w 0x10bc47549938bfe 0x26561fc844a91d7 0x113c22580950831 0x152635c8548932f))) (q (q (w 0xf6235cc0bf089d 0x135a007c3db001e 0x101c2bd49998d2a 0x314227499b8b36) (w 0x267e2ce857c933b 0x26861dc83b507b1 0x10ec21f80870809 0x10161e183ae810f)) (q (w 0x262e2ee842d1315 0x149a4bac0d312e9 0x112a1dac3bf076a 0x203c26b43bf86c6) (w 0x114c1ae4527866a 0x268e1d58492901f 0x2696178831b0385 0xbaa4d3c31305d9)))) (q (q (q (w 0x135a4d4c5e10aee 0xbe426049339266 0x26b625584d69357 0x9224d7c36d089d) (w 0xbc44d8c2ed04c6 0x167411d857c9367 0x26de08182ec936b 0x26420b49b9837a)) (q (w 0x25c14449bb8926 0x26fe37285d2937b 0xd5421d49c18602 0x1b8604d86e09387) (w 0x271617581d70db9 0x271e18881b705d9 0x8944e4c3f90add 0x27361d784929397))) (q (q (w 0xcd24e7c23f050d 0xd2a4e8c7d9112e 0x170a257c4b3095e 0x18a40d844b38b0a) (w 0xacc1a041b18c3a 0xfe41c882228c53 0x92a111c4910926 0x274e146828b04c2)) (q (w 0x113a4eac0cd02ea 0x25424ebc36308da 0x254609c844f009e 0x276623684690695) (w 0x26ba4edc043037d 0x11cc1a549dd81a6 0xf1c3e149df88ea 0x169c2e247c3885e)))))) (q (q (q (q (q (w 0x26ee4dd848e93c3 0xcd24f1c26702ad 0x40424849e585f6 0x279e17d83368203) (w 0x6c0c6828102ed 0x170a0bbc44f0a0e 0x1722140c5a1055a 0x178a0bbc36302ee)) (q (w 0x17824f4c54f0636 0x15024f5c5a1062e 0x23cc2a685e305c6 0x25c12449ed8742) (w 0x13a24f7c2e905da 0x1b1c2b549f18ab2 0x27d627089f38dde 0x169a4fbc23d0519))) (q (q (w 0xadc2e449f984da 0xd624fec51513f7 0xffc4e1435987fa 0x24ec2be43fd8de6) (w 0x8fc0db82e89277 0x27fe41489389387 0x28061e683c3091d 0x2762501c4b11271)) (q (w 0xd2a502c40b1402 0x8fc1754a07878e 0x166411d857e9413 0x27645028a029417) (w 0x281608882ec9407 0x12f2506c3050669 0x165449c85df063a 0x1afe35f857a941f)))) (q (q (q (w 0x146a508c3110681 0xe744dd4a13832e 0x83c30d8636942b 0xd1c2cf88d4841f) (w 0x285e2a785de8c6f 0x28524bfc45b12fd 0x12bc2494a158692 0xd1c1af8996895f)) (q (w 0x286e1a384bc9433 0x1436286815f09e1 0x8ba50ec31305d1 0x1b4c2c8424d849a) (w 0xf0445f45918c42 0x96c2118590943f 0x103c065844c8b23 0x17542c885ce9443))) (q (q (w 0x173e21484768b23 0x912511c40f0899 0x90c1784a2584c6 0x23461e088d0944f) (w 0x14b2514c45909b5 0x10440804a2b835e 0x28b621484188203 0x1b2a517c13b08f1)) (q (w 0xb1c2e446cb8d0a 0xadc2e14a318a2a 0xd242aa4a338a2a 0x28de0678450946b) (w 0x1ae251cc3ff0879 0xffc21d446b88d6 0x28ee3fc82ea8d73 0xa1a51ec81705b5))))) (q (q (q (q (w 0x16842e24a3f844a 0x290e21885c29483 0x1f0e2ee87c30b81 0x172235ac6770d69) (w 0x7842ef4a458586 0x292621885a6948f 0x51410f4a4b8b86 0x293e13685c2949b)) (q (w 0x29360a981551499 0x1e72528c0f30901 0x224e26688931172 0x6c529c0950011) (w 0x295e067813894ab 0xbb252cc369089d 0x109412a4a5b8372 0x47c0c281d1077a))) (q (q (w 0xbe441141d18242 0xc2c25584c084ab 0x11441f18494877b 0xa9c3ab43e3881a) (w 0x297605f8710884b 0x279a52fc1bb05e1 0x2972408c49d1022 0x29763ab874d08ce)) (q (w 0xbc2530c3010ba9 0x119c4804a63837a 0x119c153852694cb 0x28361508a0c8a4f) (w 0x299e10082050bf9 0x26aa1ddc3bb0a95 0xa7c19a49ab893e 0x8140a74a6985ea)))) (q (q (q (w 0x44424a4a6b8402 0xbb413182f094db 0x29c608382ec94df 0x15ea48bc49f122d) (w 0xbb2539c4310852 0x6ec1764a75863a 0x29e6104881094ef 0x29ee08580b70271)) (q (w 0x216a53ec4290829 0x257a42dc6b907fe 0x8ec174495f8852 0x2a0642b83da94ff) (w 0x178a541c24305d5 0x16642be4a8583c2 0x25c1744a878476 0x3cc4364a8985da))) (q (q (w 0x3a40cc802e9517 0xda403383e681d3 0x2a3e4148490951b 0x9e2548c2650491) (w 0x1614147856b10ea 0x113a43ac5c10b92 0x7b252ac44b14aa 0x231c4664a938c6a)) (q (w 0x232606488c8919b 0x77c54ac2630659 0x2a6614182f0952f 0x113a40ec81d0671) (w 0x24c0044a9b945a 0x124c2158a06953b 0x9941224a07892a 0xdca54fc5830af6)))))))) (q (q (q (q (q (q (q (w 0x11442268aa1870a 0x160a552c40d1547 0x9942c14aa78816 0x160a554c40b0af6) (w 0x2aa62058aa9048a 0x1e12555c0e708f1 0x6e44d94aad8992 0x2ac62b18aac955f)) (q (w 0x113a40ec2971039 0x2ace1b488cb0852 0x922428c85105b1 0x2ad617682f1061e) (w 0x9ea442c88505ad 0x22360b1888d0c86 0xa2255bc3630695 0x54c0c68ab98496))) (q (q (w 0x1e7255dc9d302f6 0x2afe32e8abd898a 0x17842ef83cd0979 0x2b0e2be82e11583) (w 0x15ae16d88710ad5 0x15aa438c22d0add 0x178c2ee82f30b0a 0x12ac3ef886c8ad7)) (q (w 0x13841e4856b0f72 0x1ed43b2834b0356 0x1ebc3d387450e6e 0x157c1f383e90706) (w 0x102c24684890ab6 0x179c55e811101fa 0xfe455980ed1562 0xda422784531196)))) (q (q (q (w 0x21d21c1c131157e 0x21fc2b7456b89c2 0x21b631a81ea8fbf 0x9e243ac22d04e9) (w 0x1f2c14e84dd0c7e 0x281c1c5856b0f6e 0x111422483e707d2 0x12543da849707f2)) (q (w 0x58c1d388b90926 0x1d1400487210f5e 0x29c2f387550f4e 0x324067855f017e) (w 0x2ac41c1855b0c72 0xe0e1c18139157a 0x13761c68387089d 0x2ab22b5c539128d))) (q (q (w 0xc0439b43838706 0x99c19d82c88bcf 0x27e231fc5c511f2 0x6455049478bb2) (w 0x1502503c451089a 0x2a861d08493079a 0x2ac655d801713a5 0x177a442c88503e1)) (q (w 0xbb417585330c76 0x11341b188cc957f 0x137428c48cd88a2 0x2af41f180088a33) (w 0x1cc03781350266 0x11321c1c383155a 0x25409c4aad88f2 0x16542bd4abd8216))))) (q (q (q (q (w 0x3f425a8492958b 0x26964d282ea958f 0x124a564c55f09cd 0x2b2e4a484170856) (w 0x2b36001800701a9 0x28fa567c95b0271 0x181c0f582d702b2 0x33454e4a3f8c6a)) (q (w 0x105a568c28b050e 0x139c2be4ad38856 0xe0c263879295ab 0xd2c2048a8e8707) (w 0x12b44bd8a8e95af 0x62c19544ad868e 0x5ec0a9832b82a2 0x25ee1448287019a))) (q (q (w 0xdd256cc38706e9 0x13842b64375870a 0x2b762ca891895b7 0x98c2a082df0489) (w 0x15342ee85df0782 0x121c16f854095bf 0x2252570c5dd0bbe 0xb8424948958bb6)) (q (w 0x14c429988950bc2 0x1afc2e1880315c2 0x2b7c1a589d9071a 0x16542be857b0136) (w 0xc6c2ef42e194e6 0x200c13081570a9e 0x26c17085c511f2 0xb862ca857d0af6)))) (q (q (q (w 0x82298c35507b9 0x18c40f8489586de 0x33c249895e95bf 0x22d4027813911f6) (w 0x17bc31881eb03e2 0x1e9c3dc889302c6 0xd2c3c287550eea 0xe3428d8197033a)) (q (w 0x156c3a2857b14e6 0x249c16f83410a7a 0xb840d081bb05ca 0x54c12281970b7e) (w 0x15ec04d838d0a36 0x18f43ce453d8afa 0x58c41246318f72 0x224e31e876e904b))) (q (q (w 0xb8455084530c61 0x2a86539838d0696 0x84570c10d0011 0x1afc22284430266) (w 0x26c0a9824514e6 0x1cda571c57d0af6 0x2b9e3dc8ae59246 0x54c122811115c5)) (q (w 0x24fc2be857b0136 0x14f428d8aa1033a 0x22ac3a2453d871a 0x1ee42f686ee9157) (w 0x100a550c8ab0c02 0x1e9a201c261138e 0xe0c2ae87551542 0xb8429e85c3051e)))))) (q (q (q (q (q (w 0x14f62ac857d044a 0x22550c0450759 0xbb40868ae3819e 0xb22574c80303c6) (w 0x79c1888aeb817e 0x156446a84dd15d2 0x9840ab8803036e 0x15ec04d88f90b8a)) (q (w 0x2ba629e85c10afa 0x77c2a08aa105d9 0xeb2550c1b703c2 0x2ba40f28541007a) (w 0xd142ad840b1542 0x200c0db855911aa 0x23e42e2826102ae 0x14f42be857b0136))) (q (q (w 0x1e9c1aa83de807b 0xcd43ba41e58f0a 0x1e4a1efc6790cc2 0xe0c47883df03ca) (w 0xbcc05d8021009e 0x100c17680090592 0xa3c1c8848d0756 0x200c1308157036e)) (q (w 0x28120bcc1790136 0x1afc0bc854103c6 0xd1c1c3838f007a 0x15742ad855911aa) (w 0x200c1308157036e 0x14f42e288f90b82 0x15f42bd809b05c2 0x5e645385e8807b)))) (q (q (q (w 0x8440ab41e585f6 0x7640e243df842a 0x7f42b0817c8807 0x14f608682ec82fb) (w 0x2a86244842b0831 0x2ba62ef84350b49 0x3041464aed8bc6 0x242c3fe4aef82e2)) (q (w 0x42409c4af18afa 0x39c1ae4af3816e 0x1dc41aa876c95eb 0x2be613382e895ef) (w 0xc6c2a78ae913d1 0x2bee18d89ee95d3 0xeba57ec42b0829 0x1d624a88c700ea))) (q (q (w 0x1552456c8ad0b49 0x17842ef8aff879a 0x1552581c8051603 0x10d42f18b0583ba) (w 0x7f2583cb030692 0x98457c4b0980e2 0x64c0c681fc95f3 0x168e45685a29617)) (q (w 0x1cea456c3ef0f09 0x295239dc49d093e 0x24146801f01ce 0x2f4021810905ca) (w 0x2bd42058116961b 0x14577824b0276 0x237c2be4aef8556 0x1ce4233870e95eb))))) (q (q (q (q (w 0x1e84233871a961f 0x8423680e89623 0x16f42bd40e9889e 0x127c3944b13889a) (w 0x19be33783da962b 0xf6258bc5611545 0x103c55143d9872e 0x22f400f8a9a9633)) (q (w 0x125446383ae9637 0x2c760388138875f 0x1d44644b1f819e 0x44458f8009081a) (w 0xa3203ac1bb0372 0x26c1784b2182e2 0x2c9603180089647 0x9241754b2780be))) (q (q (w 0x2cae54e894e9653 0xd141a484191559 0x2ca643b8b28955b 0x1e8a596c53b09cd) (w 0x1cee39d87310956 0x28e2597c5950bbd 0x7d457c46818d02 0x177c0dd8afe9663)) (q (w 0xc5c1744aff8bc2 0x258e2c289629667 0x85c0b5806503f9 0xf1c41484bc80cb) (w 0x24fa59ac4351322 0x170c2e28b37871a 0x10c41a389409673 0x29c259dcb390b4e)))) (q (q (q (w 0xc4c1a04a71863a 0x177c59a85e2967b 0x168418b85de966b 0xe0c2fa8900967f) (w 0x2d0e1618b3c9683 0x170a410c3831041 0xe5c2414b458586 0x41e0838490968f)) (q (w 0x10644cb800506e5 0x2d2e4ec8a7c9693 0x16fc0cd838d0a39 0x14760d585288337) (w 0xca22dfc81303dd 0x2842193c32702aa 0x17c43de43298566 0x157c28d4b4d8bda))) (q (q (w 0x17d414b895c969f 0x13843f286f096a3 0x2d4e15985c88fcb 0x1c8e22c845b0e45) (w 0x92a38cc4670e31 0x9942bb8b558136 0x1c8c38c879496af 0x1c5c22d877c8e33)) (q (w 0x2d6613282868f2b 0x24ba5adc1f70681 0x1c7a5aec44b070e 0x139c2c14b5f88b6) (w 0x844190834096c3 0xa1c049824a96c7 0x17b453c4b658516 0x28e4365857094f3))))))) (q (q (q (q (q (q (w 0x212431c46cb87fe 0x112c1c385c896cf 0x114c2e4871896d3 0xd141a4847696d7) (w 0x257e222895e96db 0x2a824a3c435128d 0x17bc4f34aa18132 0x19562f5865493cf)) (q (w 0x2c8251cc4cb1471 0x17ac5064b2181a6 0x2ba60aa8ae8941b 0x2da25b7c5f50669) (w 0x144ea4b6988da 0xff626683fc93ab 0x23fa53cc4c514f1 0x131440848ff8bd6))) (q (q (w 0x149e2f885269023 0x1ae24bfc4c712fd 0x11b450c46b98996 0x2c5e2b18b169433) (w 0x26aa4f6c4b113d9 0x1c55749ab898a 0x1a5e2668696955f 0x216a408c5f51021)) (q (w 0x17bc4c4485b8996 0x7962f781e49313 0xf72577c00315dd 0x131c1aa83ef00ae) (w 0x11424583b096e3 0x242c2d4857c96e7 0x263600a898c8b53 0x7f25bac17113a5)))) (q (q (q (w 0x13c44744038806 0x2de624b849096ef 0x259a5bdc4e109e1 0x2df609c89678006) (w 0xd025bfc2cf0681 0x1c325c0c2a9063e 0x1cb23c5c78b07de 0xd025c1c6f907de)) (q (w 0x140bd4b858552 0xdcc2274b878496 0x2e2e00a828a9713 0x2e3614581731671) (w 0x241656b88291209 0x2ae256bc5030af9 0x2e3e0bd8005019a 0x2e4656881710011))) (q (q (w 0x12124dec0c71379 0xe5c2964b93872e 0x2e5e216844c972b 0xba25ccc0ff05d5) (w 0x1b741754b9b84fa 0xc3c0aa88690dbb 0x2bc611f8af0973b 0x1362a9804d03cd)) (q (w 0x55a5cdcb9b03f9 0x8445084b9f8466 0x2e8e21685a69743 0x161e3dc85870f69) (w 0xc3c43481f30681 0xb0c10a834083e7 0x2e9604c858290d3 0x24aa5d3c40b0af5))))) (q (q (q (q (w 0x5b41424ba98816 0x2eae1d58948850b 0xbc45cf831905d9 0x27c64f88540975b) (w 0xa225d7c09105e1 0x2ec611f89cf0036 0x6c0b68b9f0511 0x11441c288be8037)) (q (w 0x1fb45744bb3889a 0x28e2574c311036e 0x122420a4bb588ba 0x2bb451a85a4976f) (w 0x2ee61348a359602 0x2eee2cf842f0b89 0x172200bc0171715 0xf9a1c4c38b0712))) (q (q (w 0x8cc2d3436186c2 0x7845764b8b847e 0x12cc2b64bbd946a 0x2efe06582888967) (w 0x2e7a5bcc3f916f1 0x2f06144828b02de 0x19525e1c2df0681 0x174a2f5c5eb0dca)) (q (w 0x1a2c371848112c6 0x2d4a372c7d50c12 0x29242e449639496 0xb0c28a8a498b86) (w 0x2f1611682769497 0x170c5a282bd02ad 0xab415b8156968b 0x2f2618b82ea978f)))) (q (q (q (w 0x22e249bc9371231 0x17125e5c043008e 0x3340044bcd8592 0x2f46370857e979f) (w 0x1d2a5e9c2af02ad 0x13525eac78102c6 0x2a0602b83971502 0x2aec07180d108ed)) (q (w 0x15b436281ea97af 0x2f662ca85c28d8b 0x2a025edc6ab0a21 0x1d8437e875d093e) (w 0x1d8e1c187630e52 0x58c28e88a104e9 0x1aaa450c22d09c2 0x61c28883b7083e))) (q (q (w 0x14b42b8856d06f6 0x22840f584f109ea 0x1a8c23784e10356 0x190443f86450d66) (w 0x1aae0b1822d04ea 0x1352450c3130bbd 0x2c422d8a391056 0x2a062f888389057)) (q (w 0xe0c38985f114c9 0x2f762f887dc94cb 0x204e0f6881307b5 0x1eaa436c86d0bd1) (w 0x1d8a3abc75702c6 0x1d8e37e875d07de 0x2f7e4638bb30921 0xe343df4be18816)))))) (q (q (q (q (q (w 0xe9c5ae4be3870e 0x15fc27c80930012 0x10d447a8ba90f7e 0x22e45f1834b143e) (w 0x102c24888c717c2 0x13c42c288e297c7 0x180435085b50ff6 0x8ac13d45b58f9e)) (q (w 0x238e15982868457 0x2e42522c5151489 0xffc4384be5818e 0xd541cb87a490e3) (w 0x1dd23d2c3dd07b6 0x64c10e4be79166 0x257614c895c97d3 0x2fae18881b50fd9))) (q (q (w 0x15044f6855d13b5 0x2fb611f857e93b7 0x2fbe46f853b0385 0x120a467c155119d) (w 0xe0c3044a3d947a 0x2fce251862097e3 0x255a5fac2a716dd 0xe0c4bc4305860a)) (q (w 0x129c251866a92af 0x2476231891c92f3 0xa2a5f9c4a717e5 0x2fe60ba8bf78182) (w 0x8c25fdc56716c9 0x2e7c1434231810a 0x90449a858297fb 0x2ffe3598528926b)))) (q (q (q (w 0x13c22a4c61d0a91 0x2fc4371461d8dae 0x160c48584149803 0x12ac1f788389807) (w 0x148c2414c058e5e 0xaf42e245238baa 0x127c5284c078b32 0x302e20f85929813)) (q (w 0x17a24e4c5851391 0x208419c4c0d8706 0x303e2fa81ff1043 0x1932608c5950bc1) (w 0xbfc2fe4c13845a 0x305e24f8838982b 0x144260cc5170b95 0xdee27884f506f6))) (q (q (w 0x5e2269c46309a5 0x17d44ab41798356 0x306e32c8b6e8a23 0x302e2b68c0b0ae1) (w 0x152a272c4e505c1 0x30762968529076e 0x2d1260fc0ed111d 0x20a42f04b458a2a)) (q (w 0x308e0d181ea9843 0x141a612c09b0489 0x29aa613c55909d6 0x3b43264c2997e6) (w 0x6ac16b4c2b8272 0x30be1c18988985b 0xb6c16b80890499 0x2ce41328b3a849b))))) (q (q (q (q (w 0x9a413385de9863 0x30d627085709867 0x18945ec838d1425 0x30441c689909427) (w 0x171261bc62517b2 0xa042d0851b071a 0x16841318b009873 0x8dc4cf4c3b82aa)) (q (w 0x30fe0c58b64987b 0x25f22a5c9930a95 0x1684580497d8bea 0x1bb4358852c9327) (w 0x1ab41bd4c4189c2 0x99c1434c438bfe 0xe5c44f4c4584c6 0x311e0b48b64913f))) (q (q (w 0x31260f7815916c9 0x312e104805703d9 0x1e82449c8930ef5 0x26da626c7bd093a) (w 0x40c5d649b78372 0x11641f78788975b 0xcb2627c4d709b2 0x314617582f103b2)) (q (w 0x19aa629c34d07cd 0x315622b845507e2 0xa54106c20d0671 0x31661aa889098af) (w 0xf62bb85790079 0x316e1a585170b91 0xd3c22b83ed121d 0x317639d8838869f)))) (q (q (q (w 0x313c26b84590e15 0x1ce45c18a28989f 0x1ef43c58a2898bf 0x28a66278c5f0956) (w 0x23a2456c8ad0e11 0x2e7c627ca1103ae 0x318609282ea98bf 0x10d45c54c63825a)) (q (w 0x182432c886e98cb 0x31a61f7877e98cf 0x31ae26b84db093a 0x170c217838d08ed) (w 0x11dc2e44c6d8b8a 0x1a0624e868098df 0x1c42638c49d137d 0x1c52212c889084a))) (q (q (w 0x17123bcc8890ef2 0x1afa444c5a1057e 0x1b7417446bf8b2a 0x115425487e28dbb) (w 0x22b43ee445788ae 0x20e263ac45318e7 0x14dc2024c77915a 0x15c37f4405808e)) (q (w 0x12743814c798ed6 0xc2c3dc470d8e1a 0x16fc2984c7b8e6e 0x89432645bf82c6) (w 0x31fe0b78b6498fb 0xce40ac828f0515 0x17fc62a4c8183de 0x320e63d833498ab))))))))) (q (q (q (q (q (q (q (q (w 0x2f260ab8b9f1791 0x55a4ccc9990c65 0xbcc0f34c8584ca 0x32260018372990f) (w 0xc962a78325165d 0x13d25c5cb8b0b89 0x5d40044c8b89be 0xfb42694c8d89ce)) (q (w 0x120c1ac848089a7 0xafc2cc85c486b3 0xa6422c85b8991f 0x8ec1754c918bea) (w 0xb1c28a85c29927 0x32560a088b4858f 0x200a12ac5f504a9 0x325e2bd857d0136))) (q (q (w 0x55a62dc63718b5 0x16642e14c998636 0x326e2ba85c28b33 0x178a64ec49f0e55) (w 0x75c0ab4c9f897a 0x328e0b18b7a9943 0x1e5a652c3131469 0x55a380c701180a)) (q (w 0x11643ec4c058642 0xc8418f8156994f 0x55418f8b009953 0x1e2c4918b829957) (w 0x17b43dc4cad8fba 0x1d940d587ae995f 0x32ce380877c9963 0x32d60a98155043d)))) (q (q (q (w 0x67a442c1ab1109 0xeac0044cb782b2 0x32ee1aa87a69973 0x32f638b84670f11) (w 0x1bda65fc4670ecd 0x32f41f7870b08ce 0x2902385c4d709b2 0x119c3de4cc1855a)) (q (w 0x32fc38944678e4a 0x135c24e878a997f 0x12ac39b4cc389b6 0xd82663c7b9198b) (w 0x12742334cc98762 0x116c3cb4ccb8e16 0x8640ab47978e4a 0x330e6658cc2999b))) (q (q (w 0x62c0cb89cf12c5 0x135a665c2af02a6 0x1ba63748ccf8f96 0x22b2668c45b0e39) (w 0x12743ce4cd38432 0x335e1c68b4e99ab 0x1894539851708ed 0x14ec4b84cd997b2)) (q (w 0x1b7c0488a2711fa 0x32a46084971800e 0x1ed2513c59518da 0x1a063dc879d0d02) (w 0xa2c228801f1545 0x238c281858299b7 0x326e27b8c9a99bb 0x337e5a984fb0f7d))))) (q (q (q (q (w 0x16ec14184470a0d 0x337464d8ba719be 0x10d448444478816 0x2d4a3fec7fd0692) (w 0xa24471895f09fa 0x13f41454c9b8566 0x2d5c4aa85c3088a 0x326e15985651936)) (q (w 0x33765a984fb0895 0x1c343d18b1118d5 0x2f4a386c70b1986 0x2d5c2e14c6b8552) (w 0xa2c66d81911987 0x140c2734cdf8512 0x23941598af119c3 0x22671c23f0512))) (q (q (w 0x1ed2672c0cb01a6 0x2aea47fc7b911fe 0x339e36f89d3003e 0x33a6229844d089e) (w 0x2e7263fc15318fd 0x13f44b14b9d8466 0x33ae2ac82b3173a 0xdb44d7819b0a0d)) (q (w 0x8f413e81b50012 0x1eda676c2eb05da 0xe344f048ff91fe 0x8cc4b1851b068e) (w 0x19ba4f0c2b31262 0x113a337c68f07de 0xc7c44d4cef86ce 0x111c4af489b8496)))) (q (q (q (w 0x13dc513828b0af6 0x2f64312851509fa 0x266c23c44478b2a 0x113422883850a02) (w 0x291e5238b0099e3 0x1654312895f0af5 0x33d61908a1699e7 0x1134228838508f1)) (q (w 0x33e62ca8b3899ef 0x1f441a283b11181 0xc1b48a5508f2 0x33ee14688dd0fa3) (w 0x33d267ec8010515 0x168e190854f0b46 0x16845b28191171d 0x1d825a9cb530b8a))) (q (q (w 0x2e5c2d24b15962a 0x62c5cf48999132 0x2e3e59e82890516 0x2e5e4e184e715e1) (w 0x18a267fc1e1043d 0x2d92680ccb504da 0x7c0bd4d039676 0x24c45c38b649a0b)) (q (w 0x1ebc2c38ada970f 0x2e740ab4d078f6a 0x5bc11f85590fc2 0x140c2d44d09939e) (w 0x156411f89cf173a 0x1a3c5148cb29a17 0x4944d34a298c12 0x2cd61c48b349967)))))) (q (q (q (q (q (w 0x2b3a64dc40b1935 0x5ec0018017022e 0x34466d828b0816 0x26f45954acf92d2) (w 0x22686c24b000e 0x12ac5c14d0f874e 0x12ac587478b8f16 0x1a3c656870b08ce)) (q (w 0x179c51f4d118c12 0x81c11745e78356 0x94404487090a8e 0x174c61682db0baa) (w 0x179c0ff834105e6 0x159c13881ab198a 0x1ebc3dc87650c0e 0x136c34c8691105a))) (q (q (w 0x116c3c94089915a 0x326c66e42518e42 0x157c044845304a2 0x2260f4813f0ab2) (w 0x33f22f3cb5f0f21 0x1a46229871901a2 0x4fc044855f195a 0x2d7e09f8ae68113)) (q (w 0x2b3e0688cdf159d 0x1c0464dc45b0e41 0x1c4c22d875e8e03 0x2d7c38087948ebf) (w 0x22409f855b159e 0x4fc2ad8d1103d2 0x2b3e0f485648e03 0x270626889c10e6d)))) (q (q (q (w 0x1cbe387845b0e5d 0x16144e088390956 0x114c3cb875f0b8a 0xcac0bd49c195ce) (w 0xa2c59c8b571196 0x8dc56789c101a2 0x2240f4813f12f6 0x1c64573432b8e02)) (q (w 0x302440b86668e03 0x11341fc840b1622 0x1d945728453161e 0xcac38080d10f72) (w 0x7a409f897b044a 0x98c1a040898112 0xcae681897b196a 0xcac4bdc7cb15cd))) (q (q (w 0x258c68085c28657 0x340427e8b6492c7 0x258c57384530b8a 0x2706044813f03d2) (w 0x4fc4e0869115cd 0x7a4044813f0656 0x240ba8ad08113 0x50c0a280888657)) (q (w 0x1a4638c8c728113 0x1cc439a889f0e59 0x27060878be0913f 0x2ea467b856b14e5) (w 0x156c688456b8816 0xac409f897a95cb 0x2dca4bdc0890566 0x86c6664ae78782))))) (q (q (q (q (w 0x133e26785308437 0x30221ecc4cd07b1 0x5542d14531898a 0x1f3604987cc8b47) (w 0x24da525c1531495 0x132448e49378466 0x134e2f884d2923b 0x1b6a5afc24317a1)) (q (w 0x132c3d246db8be2 0x131e263882a8f4b 0x2472415c5ed18e1 0x1324269491d8be2) (w 0x134e2668b468993 0x1b2a0f9c2a903e5 0x17cc4ae44cb8996 0x1316262882a8d97))) (q (q (w 0xd62415c54d13b5 0xfbc1ed4359899a 0x25760208aca899b 0x1f4c02383e70ac9) (w 0x11dc1c283890012 0x20bc6848b390b2e 0xc4417889cf1762 0x16a2417c23f05d6)) (q (w 0xc3c4178d0b165a 0x4d409882eb05e2 0x8fc0a1828912d2 0xbac0988ce2905f) (w 0x20bc635833b1386 0x33ac5fe482f847e 0x2b2c00449db9496 0x22b462e8cb9165b)))) (q (q (q (w 0x343c5964b478ab6 0x1a063408792965b 0x1e5c46a8585137d 0x2cb439d868108a6) (w 0x3340638b470aca 0x18a414582f3014e 0x278466581910a2e 0x4fc4b18c4f13b6)) (q (w 0x25ec4178143028a 0x50c380468183d2 0x1a063408701827e 0x258e3db8d070f4d) (w 0x5c2b2823d1089 0xd244e649bf8512 0x27361d784170856 0x135c34786c312c5))) (q (q (w 0xa2c1128c310e32 0x4c441781430512 0x4fc4bd81110e76 0x1a42361c68103d2) (w 0x1b0c2af828b19d6 0x1a040988143028a 0x1a460f4897b105e 0xa2c2ad8c311451)) (q (w 0x4c434885590512 0x20bc0a2813f0d02 0x1c02340c1e912f6 0x26fa340c6810566) (w 0xa2c474815702de 0x5c004803f0466 0x18e40688289047a 0x44458d8b668d23))))))) (q (q (q (q (q (q (w 0x2ab2361c0d10266 0x27c42ab83cd0926 0x1040a18691138e 0x18e400b8009007e) (w 0xa2c144823d0d86 0x33ac59d455781a2 0xa2414582330aae 0x1cc2b2455781a2)) (q (w 0xfc11e8ced0012 0x34417682eb12c2 0x7a427586918c72 0xb940268156905f) (w 0x4243618aad051a 0x3444178111021a 0xabc0a18145027e 0xcec159833f0552))) (q (q (w 0x50c2ab82b315ca 0x25ec0f4813f028a 0x6454d404d8d02 0x5d44234557931a) (w 0xc445f58b9705d6 0x23941448c6b0566 0x1a04068804d047e 0x14cc576404d92f6)) (q (w 0xbac0eb8233194a 0x1a060268313134e 0x2e7457681e11949 0x2ba45c7482f8626) (w 0x7a43408131105e 0x327a340c04d167a 0x6f40238b05092a 0x167c23b834515a2)))) (q (q (q (w 0x65c2e185c91146 0x313c0ab823d0316 0x4fc18989a705d6 0x1592417cb3d0286) (w 0x2419589f11182 0x2eec25e83c1078e 0xa2c0f081d70bc6 0x4440868109171e)) (q (w 0x1a0465a882f0262 0x13418981e9167a 0x55a340c145027e 0x1fbc480482f83ba) (w 0x1c644178a0512f7 0xabc15482b315da 0xc4c09f81430d02 0x32d45de4681809a))) (q (q (w 0x245e0798916937f 0xd040a281e9137d 0x16942f049c7809a 0x25ec48084ad092e) (w 0x87c65a8c3e895b 0x7a41a089c70b46 0x16960a28681009a 0x22b416085551315)) (q (w 0x240424b84910fba 0x1c640a2813f12f6 0x1342d283210286 0x124c1d28c728b4b) (w 0x262e4bd8901092e 0x1694154833b0959 0x51409f804d1316 0x22256c1430e32))))) (q (q (q (q (w 0x43c085824b050a 0x24c2142c15312f6 0x125c456889b0abe 0x25ec48087dd0216) (w 0x1a0402681e9050a 0x50c38c8145027e 0x1eea142c4ad0262 0x329c3d7851d09c2)) (q (w 0x1d943d385850a86 0x157c2f085e30f26 0x1f7424b86b1115a 0x1a0402689010dda) (w 0xa3c0a18719028a 0x55a256c2850676 0xabc15484ad0b46 0x343a142c04d050a))) (q (q (w 0x197424984910dbe 0x18a42ec856512f6 0x2d4c0c5816d08a6 0x54c63f8b651672) (w 0x22b2256c2b3027e 0x1eee3ee85a58abe 0x1a042568b87028a 0x13414282b303d2)) (q (w 0x179c0d5886c9137 0xd040ff889b0ebe 0x2d940ac81570642 0xa1425681430566) (w 0x12b60f4804d0d02 0x179e18f8cb51709 0x15642ad8c7516a5 0x7a40a285e7095a)))) (q (q (q (w 0x13414282b30d02 0x300c29d8ce0850b 0x4c40888109051a 0xc4c11f87ed05d6) (w 0x3340248008895b 0xf0c1e881350262 0x178c0c585550516 0x1260a889690682)) (q (w 0x124a1e8c1790f5d 0x300c09880cd1a1e 0xbcc1e882250512 0x25a448084970092) (w 0x159427381510382 0x50c38c876503d2 0x1eec0268285095a 0x1260a18719028a))) (q (q (w 0x55c1798a850681 0x1d94480849707a2 0x12b40f48931044a 0x50c38c804d050a) (w 0x1c640a287bb0092 0x16dc3db40498286 0x125c3e785e10b0a 0xcec38c89010dde)) (q (w 0x50c0268049051e 0x51402681e90bce 0x1e9c5b887848093 0x1242ad8c728383) (w 0x1260a181450e32 0x24e4256c52f09cd 0x16545138c6d19b2 0x50c02482b3088e)))))) (q (q (q (q (q (w 0x70a024c04d050a 0x2a845d9428583ae 0x17841a083cd0d22 0x22644df8aed09d6) (w 0x1a0618985e701a2 0x240ba87d10ac9 0x10c58381110212 0x8fc47287ed05d6)) (q (w 0x51406883130d02 0x22dc1e846818286 0x125c2f082f30676 0x34444c89010eca) (w 0x12434081450bce 0x2caa1e8c1e9009a 0x1c04b809b1226 0x205466746918496))) (q (q (w 0x1d7e588849f0a62 0x275434888010519 0x114c227844d19ce 0x5142f380d107a2) (w 0x7a402680490d02 0x240378c2a87a3 0xbcc19d828b0fa2 0x33ec11285771582)) (q (w 0x266c67b840b081e 0x34427387650aca 0x7a43408143027e 0x1a46026804907a2) (w 0x15dc0b78c051581 0x7a42f382890516 0x1eee67884070816 0xd1444f84bd1149)))) (q (q (q (w 0x20043ce84790a62 0xcec560863b051a 0x1a3c34386af0f76 0x101c456876309b6) (w 0x33c42af83f90816 0x51409f80d10d22 0xf440f486810286 0x1d7a31dc04d0092)) (q (w 0x32fc22683f90816 0xf4431d8453161e 0x34402681e90d02 0xf460a1813f0092) (w 0x18ee5748bd3171d 0x262c15789bd1571 0x179c31d813f02ae 0x168c0f480d1028a))) (q (q (w 0x33a4026804907a2 0x179c1e885590c76 0x13402480d1028a 0x14c439b45a383d2) (w 0x15ac55146818f3a 0x2df4551456b8816 0x1a1c3404691940e 0x22b43b284db0d1e)) (q (w 0x2c3c3af8cbe8d03 0x15ac34883f90d02 0x156c2ac863b0b46 0x1340f485e707a2) (w 0x51409f804901a2 0x2d5466d43d18286 0x1b0c627456b8512 0xa2c1448b8f047a))))) (q (q (q (q (w 0xf9422845a381a2 0x25c04d86391656 0x168c1258005000e 0x179c06882b30512) (w 0x111c67c45a3828a 0xf44159828b0b46 0x34402681e90286 0x138426540498092)) (q (w 0x27c42ad83ac809b 0x41e1fc810687a3 0x28e4223c3550f31 0x8f400445a3887e) (w 0x4cc03882e70c77 0x1a060d98b9b00da 0x1d12348c13f0e6d 0x5a40ab475f8092))) (q (q (w 0x2e84144828b0466 0xcec34081568ec7 0x1d8c15482af067e 0x1d7c38080d10d03) (w 0x3440fb89d28ec7 0x1d8c1ef8701046a 0x1e6406882888f33 0x18723ccc7010ebe)) (q (w 0x27cc143841d02b2 0x151c27082250452 0x1d942f585d10a8a 0x1ed42c387af12c6) (w 0x1b8c43f86a10f4e 0xbcc30486ed0dde 0x1d8c1a087b90f6e 0x1f2c47f441d8f32)))) (q (q (q (w 0x1074158828f0c3b 0x5242b188ac883b 0x12ac3a287cb1072 0x1cdc3dc80891246) (w 0x1ff2044c763027e 0x5265d3840b0ac6 0x2a2c1128aa70f39 0x1b9a3ccc30102f2)) (q (w 0x1e7425080f30a46 0xc043cc87450292 0x17a430387af0f72 0x1bb434486090dc6) (w 0x1c0404487650d22 0x22620e876309ce 0x1a1c16c896514a1 0x15743af41498c96))) (q (q (w 0x54c62340898112 0x192e1578c7e883b 0x224380c5610ebd 0xefe1df834a8113) (w 0x25123b1c453130d 0xabc20e479991ea 0x1eee068828a883b 0x31ca3e8c96d1261)) (q (w 0x50c38c87fd828a 0x1e4a400c75f0ac6 0x1e8240ac7b708b2 0x162436b4899893e) (w 0x227e0a288ac9137 0x1ff63af85630ff9 0x55c452cc3d0f69 0xd340ac81690fca)))))))) (q (q (q (q (q (q (q (w 0xac42278b630516 0x1e9c3d787cb018a 0x15743fe845309ce 0x226044875f1002) (w 0x8f45df42b18e02 0x1d7e0d981568e03 0x32c2bf843119ed 0x10c62078a210482)) (q (w 0x1ff61d3810f0925 0x1dd430e82a70e41 0x7e4488461d8562 0x2bd457885a9139e) (w 0x16a2400c23f11be 0x8fc3e984e7126e 0x8fc3f388e4916f 0x2408688b6926f))) (q (q (w 0x1874400893712e2 0xeac1d385648c3b 0x1c8417d8bf4916f 0x19643ba87b90eca) (w 0x1876158861d0c12 0x23724b2c3e918a5 0x27da4b4c23d0196 0x21ae05c886b11b6)) (q (w 0x125c08188b70925 0x18f448087370f3a 0x21ac00487b91246 0x29ac41148db8c3a) (w 0x24044bc8bf3060a 0x25c62d9850b12db 0x1cdc3ce810713e5 0x248c31e84e1092e)))) (q (q (q (w 0x15743d387af1202 0x236c3dc85870f6a 0x11344e588dc820f 0x161c3da8815018a) (w 0x114c30e86ed10fe 0xfe44fa48db820e 0x1574062844d0f5e 0x1e9c2c387b5102a)) (q (w 0x1874083845311b6 0x200405e8936820f 0x25c2083c61d020e 0xa843dc87a70b0e) (w 0x1d143ba88ff054a 0x200615886090db2 0xcdc32a82291851 0x161c3da82fb0ade))) (q (q (w 0xfe43ba87b90eca 0x118c3c980c5089a 0x21fc400845308b2 0x182437686590dc6) (w 0x41c30e82b10e8a 0x1b5c0e988228cab 0x129c25185b30ba2 0x17ac36c86e30542)) (q (w 0x161c3d3860911fe 0x1dd43dc82fb0f6a 0xa8608387650562 0x161e146809b13a5) (w 0x1ed43f2855d0f5d 0xd342c381590f4e 0x1e4c062844d089e 0x1954150845308b2))))) (q (q (q (q (w 0x12ba150c1070c3a 0xddc65883ab020a 0x4044b6824d0012 0x1cdc3ce82050402) (w 0x26245068335092e 0x159c48089230c7a 0x181c304865905f6 0x9c43a287650bd2)) (q (w 0x158c0a388ac8203 0x4045ee89230e6e 0x187415887750f72 0x22b2080c2a1020e) (w 0x5743f141058282 0x13cc19981d3076e 0x16b42d7858f0baa 0x131432c86e30d42))) (q (q (w 0x1d1448386090dde 0xbec3d3846308be 0x13ba0a3c49d0eca 0x1a842d685d50a42) (w 0x182437784c50dc6 0x51c2ae87af120e 0x1d943ce82fb093a 0xd343ba87b90f4e)) (q (w 0x113422783f90816 0x114c22c8793018a 0x187408382a10202 0x1f9c4fb41018562) (w 0x17642494107847a 0x139c02389191806 0x51e3e982eb05e2 0x576176831b1791)))) (q (q (q (w 0x51a150c0690295 0x17c09c4147847e 0x5740da8bc88667 0x51e003814682bb) (w 0x17c01f8a750295 0x1bd443644638272 0xbaa257c2ed0342 0x1bcc5da45878c76)) (q (w 0x18241798c1a8b1f 0x1e74565804705da 0x1e4c0a387b50b1e 0x29c06882a7000e) (w 0x1dd4080872108c6 0x25f4257458f8562 0xac43ba8745192a 0x2f4080815d056a))) (q (q (w 0x1b7c24844af8b1e 0x163e29384970fde 0xc742c7886b0e41 0x12bc004858705e6) (w 0x212415887750202 0xfe424b89328203 0x1e4a257c4950926 0x163e2298459089a)) (q (w 0x1c2439082a710dd 0x1c822d6c13d0276 0x2fd445985af8282 0x16b439b82f904aa) (w 0xac43ba86090cb2 0x3dc3f745ad8eca 0x163c48085b38216 0x4042d687448b1f)))))) (q (q (q (q (q (w 0x16b6203857e8203 0x1dba2e8c0cb13ed 0x12d4248461d993a 0x1dbc5c9876a8cab) (w 0x158c3c246f38ee6 0x205421f83550fcf 0x18e434280a70f26 0x1e9c03687d50272)) (q (w 0x114c4a888149003 0x22b43ea8bdd0cee 0x4e442780690f0a 0x4044008009018e) (w 0x185c03d81208203 0xbe43048255182e 0x149c39081410e12 0x1cdc3ce87ef05f2))) (q (q (w 0x43407c810f0eca 0x163a03dc0ed0eea 0x1ec00480910132 0x18e203dc2b10202) (w 0x31c427409180da 0x1ee03d87b68203 0x10641a384291711 0x163e1ff8c348243)) (q (w 0x1dca400c49f0e65 0x21ae3b887770fca 0x832090c1211545 0x1b7c2c1420d854a) (w 0x19644e842a58482 0x1c56548db8c12 0x23fe5028587008e 0x2b2a499ca5b0b0d)))) (q (q (q (w 0x18e24b6c0070756 0x1b7c55d4971807e 0x25ee57b876a8dbf 0x1c0a117c1cb045d) (w 0x25c5d2470398d2 0x23fc4b88a0492fb 0x261e0658be092e3 0x194c19a87e905b1)) (q (w 0x2bc45d849898cbe 0x2acc20c88ca9317 0x142ab49bd800a 0x26fe08787da8aaf) (w 0x16b24e3c1b905e1 0x103c2c145ad8b36 0x2c2c16849cb8482 0x276e11e89a493a3))) (q (q (w 0x45456549e18226 0xe8c24749f5800e 0x28360658aa493ef 0x13ac0048ce512e5) (w 0x24264fb890892e7 0x2d9c11f810d1075 0x27de1d389f49077 0x1d543d381630ff5)) (q (w 0x288e0648a22944f 0x268a514cacd0271 0x289c3a249a3821e 0x1efe55b87be944f) (w 0x15f24a6c3691299 0x234e2e288f911a6 0x160621584350b01 0x4e252dc1bd0011))))) (q (q (q (q (w 0x29d60678a6b80e6 0x113a542c7790e91 0xdcc00cc019002a 0x2a2e0688639089e) (w 0xe0c09f88f109b1 0x2a961c187d49537 0x2402556c13f097d 0x31f43724ab78706)) (q (w 0x12ea372c0f30706 0x136255cc345068e 0xe0c1f780570cde 0x2b2e09d84be8cdf) (w 0x2b7e1c1816315bd 0x1b92572c38318ed 0x103c12246e58602 0x1cdc09e8ae495d3))) (q (q (w 0x19a2372c4970dca 0x17bc3ba4ae58126 0x15ea372caad0dca 0x2ba2556c5c109f2) (w 0x17142bd857d057a 0x2ab4225495592aa 0x20e61c18838955b 0x1b963dc86e50f39)) (q (w 0x2ada517c42f145d 0x294439a4ae9892e 0x2a7a39ac3830d2e 0x2a7e511844d01a2) (w 0xe0c37686890e69 0x194c34585308e6b 0x45c644844e95e3 0x1c7a08bca8b01a2)))) (q (q (q (w 0x1a5c34a87b1123e 0x240238fc3830faa 0x1c7c48fc3831622 0x1ba61c186e89517) (w 0xfe439a4af790c2 0x1e144308af706ba 0x14c4396435d8f3a 0x125c1ae47358efe)) (q (w 0xe0c09d8cce86bb 0x218424b87d50d2a 0xd761ae87d58706 0x1bb43448a510e6d) (w 0x125c49783f915ef 0x286a58dc38310c2 0x2c6c3ce4a1b868a 0x1f541ae85591436))) (q (q (w 0x1f561c18af686bb 0x2bde06884fb089d 0x2b04227826715d5 0x200c42a85ad09f2) (w 0x23e42e0862515ee 0x15f2575ca230b2a 0x2bac27381171006 0x286c31285951446)) (q (w 0x45e16986e506ba 0x2d742be840f0cd1 0x264428984dd09ce 0x170431282d3022e) (w 0x45e372835d0b2a 0xb84164852f1865 0x286c46a466981a2 0x1dd2575c5590b2a))))))) (q (q (q (q (q (q (w 0x11ac33445f58bea 0x12e44c8838709ba 0x23e4312811715d6 0x1b941ae85950b82) (w 0x112c2808a9e822f 0xe0c4338c7686bb 0x4fc08b446b828a 0xd761ae892e8cd3)) (q (w 0x1cd61c187d70e69 0xfe439a81431515 0xb4c24b886706ba 0xd763348a1b022e) (w 0xfe43ce88670fa9 0x125c50d8559125e 0xd7608b813f06ba 0x13e41a5842b0895))) (q (q (w 0x2cbc27383cd0a26 0xaf40ab8ca919ea 0x18942e088f912aa 0xb4c08b835d0b2a) (w 0x2d043b541178dca 0x19a63f8877486bb 0xce239ac3831279 0x219c55b47d5884a)) (q (w 0x45c22984970faf 0x1e842f8891e8fe3 0xe0c2fa84d6923f 0x5260798148927b) (w 0x5224aac38309ad 0x1a3c0a4c7370706 0xbcc2ca8453127a 0xe0c44f84d4927b)))) (q (q (q (w 0x114c49e81490d1e 0x2b043ce82f30b2a 0x125c3728595085e 0x11b44c781170fe2) (w 0x1b9408b842f0fe2 0x5261c18822822f 0x21743de85f30ef5 0x239446189368dcb)) (q (w 0x112c28087988f7b 0x1fc641d80088f33 0x1bee38281630df5 0xd72382c9b71475) (w 0x1fe443c435d997a 0x5d406988e49047 0x230e07f800890bb 0x24f63f68a090086))) (q (q (w 0x1b9409d871f06b9 0x24ea372c94507f2 0x684177471f92be 0x1e642bc8c629277) (w 0x28bc08b84bf0eca 0x1b923ccc4bf1572 0x12fc24b879911ea 0x26dc46187048dcb)) (q (w 0xbb408187f88e0b 0x15c384479985d2 0x196431581ed1187 0x4f45f387750672) (w 0x20dc2ba85c7051e 0x15d60d087450386 0x6d43fc8b990011 0x1e1449587990aea))))) (q (q (q (q (w 0x1d94478844b09f2 0x1b9408b84bf0ac2 0x1abc5ca87ae89f3 0xbb40d084d70d1e) (w 0x137c47880090206 0x2a0a081c38308a6 0x125c3c2810301fe 0x3fc1b68a3681ff)) (q (w 0x45c25f876509f2 0x3fc2bc8c6081ff 0x3fe08b84bf0eca 0x8fc5e3816f050d) (w 0x12fc09680fe8207 0x13e642e893c81ff 0xce40f5828f196d 0x2a6c34c86610c6a))) (q (q (w 0x1dd40ab8515115a 0xac3fc81a1036a 0xbac176822117ce 0x23c407d813b027a) (w 0x15dc469402b8e8a 0xae543802a8aeb 0xbaa357c4970eca 0x26bc06181250aea)) (q (w 0x13e43b286af1256 0x7b2061c12d0eca 0x4e40d0804f1332 0x4f406782ed17ce) (w 0xac3a280fb0706 0xae22988f1092e 0x13e611f871f11f9 0x1d94061812d0055)))) (q (q (q (w 0x1b9455c856101fe 0x4fc3ce84bf022e 0x3ec52b402b897e 0x3fe07d8b1e8187) (w 0x1d9407f812d0e09 0xac2b28117097e 0x15d63fc82f08057 0x2992357c1b90011)) (q (w 0x45c3b384971596 0x16d614c85b48dcb 0x1c7e215842f125d 0xbc418a853b0b51) (w 0x64061431585d6 0xc542bc8541124e 0x3ec09d8479125e 0x12ec1e683c10e3e))) (q (q (w 0x2ae437284bf0e3e 0x2fb218ac02b0ab2 0x1d9223cc42b086a 0x4b41764117822e) (w 0x4b43e646e581f6 0x3ec06181390012 0x1e9c0b187548187 0x20de02781f10f33)) (q (w 0x1b940d081bd0186 0xe0c2f486350e8a 0x15cc46a46e591e2 0x1b9425f48f1925e) (w 0xac2ac81170aba 0x2f32372c4bf027e 0x10ac21a8a0b11f2 0x34c52d854091eb)))))) (q (q (q (q (q (w 0x23c63de88f11442 0x14ec3f6812711cd 0x2ae425f88f109f2 0x12ec2ae83c1079a) (w 0xc542ac86e508f2 0x1bba015c1170056 0x29c48d41278706 0x17a45d985830c92)) (q (w 0xe0c24b869707f2 0x12ee1c186ca862b 0x1e241ae81051501 0x203c667435d8706) (w 0xfe4304868f156e 0x1ebc1c188610d2e 0x125c1ae879d092e 0x21422f866486bb))) (q (q (w 0x142c26b805b00b2 0x1a540f787fb04f2 0x197c31588090b6a 0x58c19c86590cb6) (w 0x1f8a25fc3830532 0x135c264830308be 0xe0c32d8693066a 0x4c00c88fa88bf)) (q (w 0x29c39a844f06e6 0x80422f860104f2 0x12fc0ff8be7040a 0x1cdc3d3829902c6) (w 0x1e141d984970f6e 0x1d143aa8a1b10c2 0x156438f855d097a 0xd763ba8a1b06ba)))) (q (q (q (w 0x1ebc34b87351329 0x218424b87850f3a 0xac1ae899106c6 0x1e7418a87ae88bf) (w 0x1e143db84e70532 0xac1ae88610972 0x29745d9445f88be 0x1d4c34b83f91202)) (q (w 0x125c22f874f0e96 0xac1ae88610972 0x2634061445f8706 0xbac4dc8927157e) (w 0x30e18e80fb05da 0xac1ae811708be 0x240422983be88bf 0x1dac3b9869707f2))) (q (q (w 0xefe3b785590706 0x1dcc18a813b0ef1 0xaa18ac76b09ce 0x125c1df83150186) (w 0x218408b84b70972 0xd7422f87490ede 0x219c37440c38056 0x30c24b846a862b)) (q (w 0xd761c189028187 0x284a150c2a10271 0x257c15043bf8326 0x15ec56188d508e2) (w 0x45c2b084e71336 0xac0618a1b0b2a 0x11ae21788f488bf 0x2fa40cc8b2700fd))))) (q (q (q (q (w 0x12fe27b815717b2 0x257c09c84631649 0x18fc25f857b1586 0x2b0418d83170296) (w 0x117c5af85650b2a 0x12f41e783c70b2a 0xac061811708d6 0x117e64c8ac0879f)) (q (w 0x30c2ca81170e3e 0x117a231ca1b0056 0xafc2318aad0856 0xf3c238862511f2) (w 0xac0618595022e 0x2f9c2608774857f 0x15d21e7c38308a6 0x23ec02f813300c6))) (q (q (w 0x125c0ce83cf08bf 0x66422f814a833b 0xefc29d819d17b2 0x12f4179855d0e8a) (w 0xc6c0ab88f908e2 0x286c38f8ac1062e 0xafc17081170ab2 0x676061802b0b2a)) (q (w 0x2b0446a842b1559 0x22841e689d91436 0x165408b819d0626 0x13720cec02b0186) (w 0x30dc27388d301c2 0xc744ec85c10a26 0x49417742bf8b2a 0x153c29a81570476)))) (q (q (q (w 0x12e447b82bf05c2 0xafe18e89910b2a 0xafc15e882f1965 0x283c4c88c3711ee) (w 0x67425c84b7063a 0xac08b80c30b2a 0x282402187ec8187 0x45c42e87f0833b)) (q (w 0x67400442bf8186 0x159448c8b2111c2 0x45c11f82bf09ce 0x140455142bf8186) (w 0x103c05c89cb12e6 0xafc00280070862 0x2aac14440b98186 0xafe11f80d10f7a))) (q (q (w 0xafa1e7c31b1385 0x11e450d85590aba 0x2e606181170172 0x2e418e81251411) (w 0x2e601580c3022e 0xc5c18d810302ad 0x103c42e8009033a 0xa22081c59517da)) (q (w 0xf3c5e3862512be 0x8fc5f6810309ce 0x2e408b859515ba 0x2d22015c02b0186) (w 0x2e6015892f0e3e 0x136a061c3830875 0xe0c24141038706 0xafe1c18480822f)))))))))) (q (q (q (q (q (q (w 0x1362218c38308fd 0xe0c26a443b8706 0x10fe1c1843e88bf 0x10f2220c3830881) (w 0xe0c242443d8706 0xf6e1c183da88c7 0x13021eec38307b9 0xe0c331446b8706)) (q (w 0x11fe1c187d888f3 0x1bc2240c3830dd9 0xe0c00744838706 0x12161c18928801f) (w 0x152043c383010d 0xe0c4d040558706 0x12fe1c18950896f 0x1f72260c3830a4d))) (q (q (w 0xe0c0f244c98706 0xef61c183bc83cb 0x1f9226ac38314a1 0xe0c4f944d78706) (w 0x136e1c186da89b3 0x204a27cc38316a1 0xe0c490450b8706 0x15d61c185ea8a4f)) (q (w 0x28f22dac3830c99 0xe0c5ee45e98706 0x148e1c185228bd7 0x305a0bcc38302f1) (w 0xe0c62046098706 0x19361c1886c8c57 0x16fa32dc3831049 0xe0c37345bf8706)))) (q (q (q (w 0x19961c1870a8cc7 0x952349c383199d 0xe0c60942558706 0x1261c180488d97) (w 0x13322d1c3830b45 0xe0c4d644cd8706 0x1b961c1870c8db7 0xac2373c3831245)) (q (w 0xe0c03d42b18706 0x1ba61c18c6680f7 0x1bca376c38310d5 0xe0c04446ef8706) (w 0x12be1c184ae8113 0x2452378c38311b5 0x1a2c55243838706 0x1c2e342843e8de7))) (q (q (w 0x23e2017c02f0041 0x3cc2f4470d8b2e 0x1cd640b84d48bd3 0x1d4e1cb87a50f21) (w 0x2cf418982bd13dd 0x1e4415e875e8f23 0x155a3afcb3d1686 0x11943354557802a)) (q (w 0x6ac28547a588c2 0x2d642e247bd872e 0xdc428347d9855a 0x29621b8c51513fa) (w 0x126c21d450781a6 0x2a640fe47dd87d6 0x146a3f2c1b9022a 0x1a5408147f189ba))))) (q (q (q (q (w 0x203e42b843a8ff7 0x204e33086351901 0x17241c3893f0515 0x205e23882b9089e) (w 0x1212412c10d14c5 0x17cc37848578356 0x19c633888dc8de3 0x1dba361cbb10d85)) (q (w 0x8f45d7485d9472 0x195e32b83da90c3 0x21ae0898095075d 0x300c196812d0925) (w 0x282411f84e7028e 0x21b60b78370828f 0x234e1f3855b15cd 0x33c08486c30515))) (q (q (w 0x2a5c0a8817c8d87 0x280c312417d952a 0xffc1ae48db99e6 0xaae155828891e3) (w 0xeb23d5c3550f55 0x18fc2f043ad8782 0x23d607682be8c7f 0x1d9247bcaf913dd)) (q (w 0xc6c176490185d2 0x245611687649207 0x1b160b1822d0d89 0x246e38a80b10e91) (w 0x139a212c4251509 0x2d24209492189ee 0x17fa491c59f0827 0x25c09c49278416)))) (q (q (q (w 0x1c002807711ba 0x4340ae4929818e 0x24f61ff844082bb 0x251600280cd13a5) (w 0x11021a9c35309dd 0x1d4c1ed44418d0a 0x1f7e3ef84808ea7 0x120a4a8c34d184d)) (q (w 0xe9424a49738cea 0x236646c8482931f 0x293a4c8c49d12a9 0x55410e499584ce) (w 0xaf42cc421d82a6 0x266635984828b33 0x1d12386ca730e19 0x277c312499b8ac2))) (q (q (w 0x26b604d82489343 0x55a4dcc49f022d 0x2c041328a3510d2 0x5544c949cb8366) (w 0x143e0c3850e9327 0x11fa4f9c27306f5 0xc145b749fd853a 0x283e0a182ce860b)) (q (w 0x2eda46cc39711b1 0x2886175858312fa 0x10ac24480990829 0x1bbe43186ee945f) (w 0x7c2431cc010ba9 0x102c1244a379962 0x20642404a3b881a 0x17b42558838947b)))))) (q (q (w 0x26e607989b8949f 0x1c2e1aa870b1549 0x1ea431c2fb10c5 0x21244994a518ac2) (w 0xc5c64c4a5982e2 0x29660b48a5914b7 0x2e7c0ab82670511 0x5c4424426782d2)) (q (w 0x894618896294bb 0x198419a828f0512 0xbcc0938c0d0d8e 0x1dd452e88e70aba) (w 0x99c18881d90bea 0x133ca5902e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(7,827042477460455760500823244872),(11,101167351849095),(12,118761685377159),(13,6899911046515666509959),(21,1094496220117393614),(23,4056972195766900522854823616430215),(30,9187573052623585460403),(36,106115154051119),(38,284758551601751309691830812694),(42,12322888955985366491143),(50,788223404620783751),(58,986406528444915883),(61,1117019163707097216),(67,846853145309220565352855535686),(68,1117019164378587264),(72,968374536943911051),(92,69521389070625237620080840),(97,1540279456911474758),(116,5050852365374812762992500056113287),(127,968376735967191175),(128,932345739924947091),(129,193522637144144),(130,13825679441),(131,69520134534379144305860742),(139,1558296054712582170),(144,599232500292500697545736077446),(147,3440768),(163,22199165617246654666798821398578661615708828483723),(164,70373106745392),(167,222104838832168),(174,1139513522344231051),(187,616564265785070719723181252782),(188,4722848401019082522671),(190,41874576557865098696580131602163679366),(205,15638143161),(206,1094478076094898315),(210,32340684347767820887670790),(214,1693419988129865753),(216,32038452888361113923944458),(224,12323460982407812210705),(232,47189460052425859839010432891090083866),(242,562985691509047338),(249,7121285486199667286183),(262,11806492734451232350225),(263,1918682085339255078928),(269,106114953126033),(270,105565264421038),(272,105564995960976),(273,7505387898412236316570225952514146),(275,17833685210871661313736710),(277,11437247068317056942099),(279,282266651374322594358569009170),(280,11289920815357093109783),(294,6368958884011645846577117779017768),(296,14362542169),(298,35738087718941),(303,127243722429311588778786836),(307,6973711533609588154518),(320,1139547610493149365),(322,1053939631262097546),(336,7084337940011500634262),(338,8966153571994233585811),(341,824258249557745814),(344,136352395354240),(349,106115288629401),(351,1558296054712647706),(352,1139531116141191322),(355,1121530463137374361),(357,1116998273120780440),(359,1116994424628682904),(368,9335174031210683580598),(386,15090877872899011051560),(394,16644243548),(402,9335174031210683146397),(403,1135012671898730652),(404,9187347846252058771629),(405,1040432681274458250),(409,84672462856331),(417,216059672625224),(423,576508586361430038),(425,13208337187768711700553),(428,856689267197407851383156326406),(430,576511335945879578),(432,7674777890850203615367),(440,5050891987919620723782104919621766),(442,1035947225669755014),(445,108816532174561988472799270),(449,4722780864069048614986),(452,136903225057464),(460,225331384385924658206408327174),(470,995415378242396298),(471,8634062630277010899082),(474,1630361895557636173),(477,1639378441399312428),(478,562998336295403549),(479,9335174031210347634857),(487,9335147005211651268781),(488,73148720008353628869181578),(492,12322906976431257542726),(493,1504246261309063182),(494,1504246261309030414),(495,106114953126063),(497,66196621656182437750923407),(505,116562259992721),(506,3514641),(507,14295900304),(510,38689869442725882091987023),(513,579413066993516285054074077322),(514,130305953980587),(521,599232500292505204447992463560),(526,8929093428670369226921),(530,1116998272919207993),(536,1558296054712647754),(541,193522637176912),(542,1540279456911474710),(543,1540279456911376406),(544,1932092074401251350),(547,8486484108109022879815),(555,28110809218327006448779293),(559,193520221225040),(561,1558295504352788506),(563,1135043455740772441),(565,414379548592275504),(567,3481903),(572,576491542320398358),(575,576527280542253112),(576,3408000),(577,3473536),(578,576493191252230170),(598,15906685155),(599,66196141802131443239542806),(601,111834825837838182355058738),(603,1504253408134668358),(605,66524816007216),(607,100953275899619970961244239),(608,544986136809275417),(610,68727262109756),(611,34760011924705551545983001),(612,8590655568),(613,34760233285634986286137366),(614,1504245711217238030),(615,12322888959833724805134),(617,12765628834750780792858),(618,12765561280206010277917),(619,4722884455657577693222),(620,576524531696156754),(621,544999332492476472),(622,128107534688406),(626,9335174031210683621558),(636,35737819283481),(643,972895730905047175),(645,24181431311148993462222862),(646,13208413748962376736809),(647,3874275662226906292268),(648,4362567736),(652,1117020816129319062),(654,13355929156955920621615),(657,63145347830456800377835441619514777626),(659,576529479565672540),(664,1558295504352665629),(670,103366643761291),(671,8670992143371883397274),(676,4021867631414115401768),(677,4575283464424284061736),(683,1089990971020664967),(693,4908912641489139218137072927146134),(698,563016481593065532),(704,1094498969097773234),(707,6936818045460759527558),(711,111829881547431942942285874),(712,63140926257734053179022696360545189960),(716,1121529913448865973),(721,846820508149126327687409426454),(722,15503327313),(724,9298276039463032750258),(726,1139544310817661106),(727,1187864),(729,10403078237),(730,576493741612089370),(735,255041945181199821217651351566),(743,977398781045178520),(744,968376736504135827),(755,9334921796642577694864),(756,27808651491857247890653213),(757,8120893520),(762,1572993),(763,213856219643910),(764,2941243),(765,222652312666118),(766,213308745809960),(767,224853617901608),(768,3449143),(769,38688024574640084908032014),(770,2810167),(771,3547451),(772,70374851739677),(773,3186959),(774,11142297321521979711530),(776,3449113),(777,3514649),(778,3186971),(780,3514653),(781,216057524879400),(782,981890282352779328),(783,220455571390504),(784,222656742391880),(785,3350823),(786,1139547611231617208),(787,3350835),(788,1121502422705299632),(789,4722884455657577725994),(792,16913219672),(794,3547439),(795,1139547610359202005),(796,118209782169742),(797,842273747645841542),(798,8389353560),(799,76473745668173272511332504),(801,2548015),(804,3547447),(805,8929264569304701395113),(806,576487143736950822),(810,1139531116342124698),(811,1562793056464879630),(813,4722830383871055749134),(814,14698111110),(816,3547457),(817,576493741612023834),(818,106394622638973023098503260),(819,11585118278274758623261),(820,105563585749051),(821,224306009833544),(823,4722780857471039037457),(824,8486326530506415587471),(826,3481935),(827,3514703),(829,186372858675272),(830,3383639),(832,869297544702058646),(834,3514711),(835,3383643),(836,3416411),(837,3514715),(838,11806492703664504242205),(840,1581084),(841,1585403418477854812),(842,3514721),(843,4722848418613416312911),(845,195164521971718),(846,3383655),(847,34758831188952051322503190),(848,3449191),(849,3481959),(853,297140369993872321539377389615),(855,842269349062525062),(856,3416427),(857,3481963),(858,2974031),(860,12618090910408166268998),(863,76473745663672971553325268),(864,11585073225236054728730),(865,7932942225992777425031),(866,2353044271366085089298874074783786),(867,3449203),(869,4722884429816101527578),(875,36573880323514957748928556),(877,1585337445967921181),(878,8633923006042299809964),(879,599232500034115663481835536518),(880,1053958323832209555),(882,871585959134110393705593700480),(883,70377133506589),(884,576496490189807633),(885,8486484158686758821927),(886,599233709660938544266187636774),(887,7018312956572696246457826399485978),(888,9335043359741414219832),(889,2842752),(890,101167351906343),(893,8486322008206566809616),(896,968376736571383955),(897,981897978128842833),(898,8965964399368870273158),(901,4722830402015615115286),(902,1121529913046376617),(908,136353804386393),(911,8486497687635838484680),(913,136349643120727),(919,963856092365529116),(922,11621863147636018077725),(925,138553096110173),(934,1117010367546597430),(937,827014676889547573699134742542),(939,9150620988537844391975),(943,626472924439766858985140256943),(945,118207567044691),(956,1116998270905163831),(965,9298086840444423741521),(968,626472924439766858985140256938),(970,963883580156223566),(971,1135024764043100249),(972,126456051392551),(978,224306345377817),(980,8929260079443331440723),(981,9150620954450769600583),(989,118209849516198),(990,264946674421302480245042307086),(991,73450766923757856256327884),(992,1504246261309063238),(993,9335174031760506552529),(994,118761685925959),(995,1134992872366907451),(996,2941231),(997,16644243545),(998,103366643605651),(999,3449209),(1000,8486331036855090684078),(1001,8966176068551893532811),(1002,96723215973969597569703984),(1003,16643752024),(1004,1121515066753458342),(1005,113809789468811),(1006,1585337443686146125),(1007,576524531696025650),(1008,869297544769192109),(1009,3099395317540793450536),(1010,542274261241364605049249054859),(1011,1433678),(1012,100615380738099),(1013,1094495670428688586),(1014,1094478076094898346),(1015,14631010397),(1016,1049465171444301974),(1017,133603280773267),(1018,92919940562998),(1019,11142315338119512449038),(1020,1094477525801844870),(1021,235853834813520),(1022,120960977592459),(1023,109962371203209),(1024,1035913683048046683),(1025,837771247731761298),(1026,139104596893867),(1027,2629947),(1028,3383607),(1029,1121523864993988761),(1030,1139547611231568050),(1031,184176788340816),(1032,4612095889978306289712),(1033,1072111387911986405949902807054),(1034,16644751449),(1035,9187514494831434080406),(1036,3416379),(1037,1445686270402904086),(1038,38688024552122086167093270),(1039,3449175),(1040,70373106712624),(1041,73450877460084016599351430),(1042,129205167079563),(1043,1040432131183337622),(1044,139103053766856),(1045,626468692609219500911581560987),(1046,3416445),(1047,130304208887976),(1048,1121496924475826326),(1049,213310893555784),(1050,1139516821147631770),(1051,11142869348500019470378),(1052,8590688336),(1053,8966085996559346000006),(1054,2892079),(1055,1094495120471548054),(1056,120409073827982),(1057,986407080079573139),(1058,113809252540550),(1059,102814740201606),(1060,12550627462),(1061,96217603424395),(1062,102816082477195),(1063,113811198787734),(1064,18136064262251954405949466),(1065,18136064257745605194104854),(1066,1139547611231699122),(1067,4722848400468722704410),(1068,2842967),(1069,34760011924706101771681818),(1070,846816880412436791966988501014),(1071,1139547611231748312),(1072,842273747041968275),(1073,4722929492202868973627),(1074,9298212941231439749181),(1075,2031745),(1076,1121502422705234089),(1077,70730241049204429214081162),(1078,616563963369094326633557729414),(1079,11806492703664302841873),(1080,111829918476942290041921591),(1081,1418697662014439474),(1082,11437499272096421175334),(1083,102816753819802),(1084,8633918497494601515146),(1085,15436898479),(1086,1918659564040838266886),(1087,3416435),(1088,11142315338119445266446),(1089,136903694680169),(1090,32340979549720044529565710),(1091,1441255793197850680),(1092,1139547609419391129),(1093,120960977617083),(1094,31131869222130632009891854),(1095,10335928343),(1096,13208332681418425950255),(1097,1135026965750415424),(1098,4665484109443757495728421985124487),(1099,139102985822269),(1100,1117012562409136157),(1101,299616854830509825973505589292),(1102,990912328639144083),(1103,13826007121),(1104,1139544861982597307),(1105,1103514963975757970),(1106,1139534962821079154),(1107,1950091627960090666),(1108,120409074057386),(1109,11437765008663691845682),(1110,13825605713),(1111,13892731023),(1112,1139544860908855483),(1113,79169199677487),(1114,95667175825457),(1115,1035948324442980491),(1116,1094495120404332698),(1117,7084252354570109820987),(1118,118211594215559),(1119,121510599164104),(1120,936862535503896711),(1121,79170139185167),(1122,118211594494102),(1123,120410617782426),(1124,120410952851598),(1125,968389382498336903),(1126,8523382168583801094294),(1127,1116998273120706712),(1128,121510196502728),(1129,8154397743114857177230),(1130,1121530463070650568),(1131,1058466323049431179),(1132,4722852930459380867114),(1133,76473745663672971351752855),(1134,8486326530506415587462),(1135,1859759),(1136,136355885326525),(1137,1121502422369714342),(1138,1094477526070509718),(1139,1094477526070542490),(1140,869297544030929050),(1141,139104060383445),(1142,1950091627960090650),(1143,9039899997201130422428),(1144,4722884447410435317786),(1145,1139539913039519898),(1146,1558330689396105298),(1147,8929070911222122463402),(1148,136905573990569),(1149,8154384215269987958920),(1150,1094498968359362743),(1151,599229175598801197092744413318),(1152,103366039781434),(1153,1139513521673158810),(1154,9335146996416430424203),(1155,68725584314442),(1156,8634067138824709456011),(1157,133605831123122),(1158,120409141239986),(1159,4722762847470978908182),(1160,134702725243050),(1161,1040449725517127830),(1162,102262299353139),(1163,4722776358819750961181),(1164,1099011914909311159),(1165,7084369463005371957271),(1166,193522167308361),(1167,1117012564556611674),(1168,15705383139),(1169,42041886293353041494925658299154677960),(1170,1139544861848600780),(1171,15089729414860783288337),(1172,8486430116046624153744),(1173,118761685926023),(1174,103366643826845),(1175,8486475169637500305608),(1176,8486331036855090659496),(1177,6936818045462168944774),(1178,1094498966614499475),(1179,73450729886136376067539078),(1180,1139547611231781084),(1181,846779546229489707),(1182,12618090910408099020822),(1183,128108541313191),(1184,9187514495382330998951),(1185,1058466873409683661),(1186,1089973376687325319),(1187,134706416558269),(1188,986403780672577675),(1189,1040450275608510671),(1190,118761685901447),(1191,62266099870727869073277062),(1192,1089998668675989575),(1193,101167352135815),(1194,193522637176920),(1195,70373106745400),(1196,26297235985448724523532298),(1197,12282159242),(1198,599229175598796675348692066443),(1199,119861331779735),(1200,1053937981860438159),(1201,111834936590392112474538034),(1202,932356183070220359),(1203,981886983818403975),(1204,69521167570066619963170950),(1205,1139540462862344379),(1206,73148683042805687247913099),(1207,120960976576539),(1208,599229174639565999459250823302),(1209,2744448),(1210,1040449725516931207),(1211,136902151184556),(1212,224308761436232),(1213,8486466157489234174016),(1214,133605830647955),(1215,1540278906819895321),(1216,27506272508047443628711954),(1217,120960977551547),(1218,85222285721734),(1219,8966104026351018393747),(1220,1059731987519132603201716969498),(1221,76171477315281164759916679),(1222,118211594018951),(1223,1058466323049865370),(1224,1585337445967945816),(1225,1139547610627408053),(1226,136904768463029),(1227,8929206035155875692742),(1228,2973824),(1229,1892398),(1230,972895730301067417),(1231,1139544311555596466),(1232,9335174031208602861721),(1233,129207382007947),(1234,76473192009122789901680778),(1235,1139516821147566234),(1236,76473524199153047258488986),(1237,3357703773920434716701),(1238,1089987120515678387),(1239,1040450275608019079),(1240,73146911988722182323912850),(1241,8929066404872709161106),(1242,1139544311555645621),(1243,846779546028187787),(1244,1558295503815794717),(1245,8929215044004330766538),(1246,8929206034605582499975),(1247,120410416005259),(1248,1094495120403906699),(1249,8966176069101918019757),(1250,70729097265498520244568235),(1251,842270998598467723),(1252,1666466566462398514),(1253,5132048863432168478759510655492267),(1254,599233709255209296722970951818),(1255,1094477526137757862),(1256,614076294750996169974489481358),(1257,8929061901822569136274),(1258,1089998115900416135),(1259,1121523315238314134),(1260,136903762043084),(1261,626468388938756412872705859722),(1262,1040450275608289415),(1263,136903761952921),(1264,626468390119366052937771147402),(1265,103916265373864),(1266,11806492736650255753272),(1267,1441220604597854256),(1268,1139539913106481325),(1269,1139547609687875765),(1270,9335110971468977643707),(1271,8929070911221921120426),(1272,1090000867967975594),(1273,7302553858654304744000000899833896),(1274,8929210537655118815371),(1275,8929210537655454359691),(1276,1135041812513849533),(1277,1121523865061089449),(1278,4722911482202137485337),(1279,9335174031210750632136),(1280,130306826453197),(1281,9335174031209609765079),(1282,120409141239978),(1283,8486470663288824971407),(1284,1094478076094898330),(1285,1121529911972421813),(1286,69521315270132644193656966),(1287,1116998822876594349),(1288,869297544769175725),(1289,9335174031210347692209),(1290,8929215044004330725581),(1291,1139544861915447469),(1292,9187568539678377894089),(1293,121510666248348),(1294,1139516821147631786),(1295,121510599155912),(1296,601707171555927807610074914994),(1297,133605160050835),(1298,851282596369686674),(1299,93700237342158465247223858),(1300,7896026203352466571403),(1301,13355924648406880313355),(1302,1089990971155439762),(1303,121510397894811),(1304,1121523315305160857),(1305,1121530463137489065),(1306,76473708765685620539818156),(1307,11142887365091109683214),(1308,12618090910408166268950),(1309,8080642294215360282803),(1310,2580608),(1311,1072111691360620170398830813226),(1312,1139547609419415733),(1313,1121523865128444088),(1314,1121523315305357481),(1315,1139544861848338609),(1316,9298280542513306992820),(1317,9298280542513239957673),(1318,106115020234926),(1319,8389263389),(1320,1116993324646973568),(1321,116008611299462),(1322,972895730300936330),(1323,118207835914375),(1325,139100906021032),(1327,1058448728716075162),(1328,114852675792881974466011165),(1331,1747432393037717551),(1332,11806492703664504217625),(1333,113809789468807),(1334,120410617757883),(1335,102816485294234),(1336,1139531114798727325),(1337,133605831155925),(1338,118211392782471),(1339,1058449279075868826),(1340,37782289530702285125312529),(1341,120406792102030),(1342,981904030141407378),(1343,1094478076094881962),(1345,1094478076094660755),(1347,1121529913046163637),(1348,103366643761299),(1350,7933036814230610911367),(1351,1139531116342476954),(1352,1103514961828012178),(1353,1950085030084952078),(1354,9298023808193931870364),(1358,98416425255046),(1360,133055739748507),(1361,8486470663288824971398),(1362,3506304),(1363,1094498968963571890),(1364,73450582456316567458594962),(1367,8929066404873044705419),(1368,599232499111764944048062873743),(1369,968391031765778567),(1370,73147133372170714242826386),(1371,8590688344),(1373,599232499111764944048062873734),(1374,120410684416142),(1376,9335151499467107565724),(1377,5132053817913626334644123978662043),(1378,1139547611231699154),(1379,139102919409821),(1380,15705333967),(1382,963870386017198219),(1383,128658297176111),(1384,101167352037514),(1385,1089992620221554834),(1386,1099011915446534322),(1387,1099011915244781735),(1388,1049465171377447046),(1389,13651113095330943262770),(1391,4722830383870988599310),(1392,102814740267142),(1393,118207634620554),(1394,102266997989527),(1396,14832107608),(1398,9335169527061367193780),(1399,532370438769445160685260710023),(1400,1418683915904180253),(1401,102814606057614),(1402,134156727500975),(1404,102816753819818),(1405,76473487157030168680571050),(1406,995415378779332754),(1407,76473560948512811589664939),(1408,1139544861848338604),(1409,1139544861848338603),(1410,130307833036971),(1411,1139539362880913579),(1412,792729753094504583),(1413,833262149740863630),(1414,64986662719836433367130265),(1415,1116978479696125980),(1416,1117012564556595289),(1417,75264598406562216347639958),(1418,981886983817895994),(1419,968389380350853254),(1420,73450730012249808406995078),(1422,96217603424391),(1423,118209245298823),(1424,968374537145409671),(1425,950362337122140307),(1427,9799082127),(1428,73146948904731627220058258),(1429,62266284428242797739458694),(1431,1139547611231781052),(1432,842274847292006575),(1433,1139513522210095274),(1434,9335174027360647741624),(1435,128108541452455),(1436,1121530463070388391),(1437,76171514204267911373553831),(1438,1139516821147680944),(1439,1139547610761617589),(1440,6174736449),(1441,9335174003719671251113),(1442,9187577554022981533865),(1445,9187460452737296728210),(1446,16913465473),(1447,128106997809320),(1451,134704335896755),(1453,869298094524981415),(1454,8597218685024632193230),(1455,9003105611335123452051),(1456,1094503367748239538),(1457,1139516820946280621),(1458,8929061902373466046630),(1459,968376736503939206),(1460,1121514518809747640),(1461,1044952773643403353),(1462,119311374590104),(1463,175926223011896),(1464,12322888959833657434129),(1466,73146875099735434166681735),(1467,10334953487),(1468,120406858768467),(1469,13208386729564038815782),(1471,74960522106096258035064984),(1472,1139516820879220912),(1473,927827294809628700),(1475,599232499111769452597506064552),(1477,623997043402050974995499638963),(1478,9187577528183787217046),(1479,76471679376112044857458838),(1480,828762948495360138),(1482,13355924648408021327914),(1486,8633945524040772264110),(1487,842273747646120104),(1488,869297544769167533),(1489,1135041812513841332),(1491,1099011914909573335),(1493,1058466323049701515),(1494,6899906535768945041547),(1496,1094477526137757831),(1500,626472622319213121990771024044),(1502,76473708765685620539818161),(1503,968375087236792467),(1504,8523238036351483216022),(1505,7121285486749288890539),(1506,11437499272096421175318),(1507,136901614297260),(1509,1094495120404078731),(1511,100615448576138),(1514,8486430115490425069607),(1515,40213812364032602537367685725259186310),(1516,1139547611231748280),(1517,4427691501835755520040),(1519,986406529988247702),(1520,1094495120403939478),(1521,1094502817254269082),(1522,828762948495401098),(1523,105562780344367),(1527,124806113878154),(1528,3383424),(1530,1441218405574606873),(1531,828762947891437703),(1532,1040432681274515591),(1533,6863017558368784269427),(1535,1914089222441812010),(1537,8966135553199758000274),(1539,1121529912375124149),(1541,921139219441970303187357696050),(1542,3539072),(1543,11878801464),(1544,1139547611231649980),(1546,14314948153214964662301),(1548,9187577545777181294761),(1550,110025605586145804856688682),(1551,9529679895),(1552,1139544860841803964),(1553,11142099159290017587238),(1554,950361788171845811),(1555,1089998668676251814),(1558,11585037196439035723823),(1559,68723839295536),(1560,76171514204267911373545639),(1561,139104060121269),(1564,76473745605103084304244904),(1565,1139547610627350707),(1569,886401339703391376240919511078),(1570,103916131229862),(1572,6125886919503658430242193880244238),(1573,11142189240628413808657),(1574,1135043460169924701),(1575,869297544769151130),(1576,76169411027718040785748122),(1578,26901809584714484671643665),(1579,11806492703664235683857),(1580,108202661326189092844003375),(1581,76473745605120677899600041),(1583,58337570707452373815853210),(1586,9298262516566905512115),(1590,9187577548526832779416),(1591,75264192524147749270519960),(1596,7600923328665922953231),(1597,138548934615101),(1601,11807051200050707832888),(1602,134702188298408),(1603,8707655931444491026493),(1605,1612413468081176614),(1606,8634098644228005576842),(1607,1121529912375025817),(1608,13872496536164938293303),(1609,1094478076094881946),(1611,9003105606937009922230),(1613,10201276503),(1616,98967926169768),(1617,108203104088588605979025455),(1621,1139544861848379573),(1623,2064513),(1624,128655343083563),(1626,99517682008208),(1629,126449676312647),(1631,1116994972370542650),(1632,1139547609419407541),(1633,9187523499831867146419),(1635,16912711773),(1636,4746623651983399795855580090941575),(1640,1035911484024758359),(1641,927847637990088785),(1642,14630756445),(1643,128107668955304),(1644,626472924476808980763803721880),(1645,69521167673662056447795350),(1655,1040450275608486038),(1658,1139544861915488429),(1659,9150553451042148909206),(1660,9335174031210347692199),(1663,1067450430144184464),(1664,75264672044902129350328464),(1665,623997044361362731071933178036),(1666,1035937327380496551),(1670,40213325509441369353630309240347426950),(1671,986402131471908998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212413381711265 0x2966145826782e2 0x258a52ec8670561 0x298e5de81270d8e) (w 0x1dd411988871469 0x2fc432c8a59051e 0x17d409386c712c6 0x23942ae85610d02)) (q (w 0x2c22443c22504ce 0x221c0d9831b14c6 0x157409386c712c6 0x89413388e50ac2) (w 0x213411e80090466 0x2c22443c6810bea 0x1dd42fa882103fe 0x55c0d9828f0d02))) (q (q (w 0x8cc52c8887056e 0x99c426823d0012 0x271a133c267051a 0x31c06680091092) (w 0x99c13f868184ce 0x2241898b4c910f 0x17d40668a508113 0x22613385610112)) (q (w 0x2184044853d1721 0x256a044c88704ce 0x22613380890372 0x258e4438be504cd) (w 0x1a0613382830d01 0x251c26589090f39 0x17242e184531146 0xbb40ef8157032e)))) (q (q (q (w 0x8cc3d7856309c2 0xa1c2ae81fd044a 0x15843da87a70d02 0x2124036879311ce) (w 0x221c13380a701a2 0x6e400380030112 0x2664296408992c6 0x20940de89b084cf)) (q (w 0x1a0647084908997 0x2f12242c22d0909 0x146a302c43f0c0a 0x1b841d74887871a) (w 0x3aa470c0070226 0x3ec17640298052 0x1145684909863a 0x24b24b1c2ed13de))) (q (q (w 0x6f429e492d863a 0x26662178ac08a7b 0x2e2a4d8c29704f1 0x292428d8347071a) (w 0x12ca4e3c233047e 0x163c3be44b38d8e 0x1dfc3c387830f02 0x29466328c6c8efb)) (q (w 0x2e8c20b84290b89 0x1bde22d86f68853 0x207c55b8b790879 0x2f0c0fe4a59824e) (w 0xd5449e4a6387be 0x1db642e876c927b 0x2b6c3cd47778eee 0x13439f479f8f3e))))) (q (q (q (q (w 0x1d1c39e87430e82 0x4f43f78ab68e7b 0x1343d3473f8bea 0x1ed43c987af0f3a) (w 0x114c11f80a7044a 0x32bc024404d81a2 0xfa42fa84c88e83 0xd041fb89f88e87)) (q (w 0x65c3a18145167a 0x1d021fbc3890a36 0x2f9c0a44741934e 0x1d042fa873f0eee) (w 0xf9c023896305e6 0x434037823307ee 0x1342e48ad90b8a 0x29c14185630e7a))) (q (q (w 0xc13f8225047e 0x2a921fbc0d112b6 0x2cf4657473f8bea 0x313c0ab8049032e) (w 0x17241fb86850e7e 0x8cc112873d009a 0x158c086827f014e 0x13611f80d112b6)) (q (w 0x3441fbc0bd04a1 0x1d043a2404d809a 0x1362af804c8e7b 0x256c086827f18bd) (w 0x4d453185648e83 0x21b4141827f0466 0x13ac4ad80030e82 0x2ada3a0c0d1047e)))) (q (q (q (w 0x94439d87438bea 0x5740ab81b5175a 0x344001856506e2 0x1343a084eb017a) (w 0x8fc119828312b6 0x2924484814a8e8f 0x77c0ab8197042e 0x1b40fe893303bf)) (q (w 0x8fc3a087470372 0xc141827f0466 0x1344ad810d017a 0x15bc1ff879e809b) (w 0x168e2d1877e842f 0x1cfc34282511471 0x1cf43da879d0f26 0x8fc02681bd0aba))) (q (q (w 0x43405e80d1014e 0x25b43a0404d92b6 0x8fc06889f7021a 0x222a39ec95b009a) (w 0xdc40ae842914a2 0x9fc119823d116e 0x13ac05e80030506 0x27dc4fa810d12da)) (q (w 0x256c026823f01a2 0xdc40ef87e486e3 0x23fc16f895d0e7a 0x34405e810d009a) (w 0x9fc119823d047e 0x1062026c95b0006 0x65c4e341df885a 0x2924036856103fa)))))) (q (q (q (q (q (w 0xa0c13f8233047e 0xcda141c95b0372 0x171216fc77518f6 0x20821b8ca2d03be) (w 0x2f04618442997ce 0x8fc0ab82b70516 0xaaa39ec04d0466 0xefc5b242ab846e)) (q (w 0x21dc0ab47418316 0x2c421f4747831a 0x222a3cfc45b0eef 0x230414547e58986) (w 0x51e023814690bb 0x291a024c0490e89 0x1f9c024486d8b2a 0xc8410c86288fcf))) (q (q (w 0x236c386847690ef 0xe3428a855b09ce 0x2d945ec862501c6 0x1c3615781530516) (w 0x1fbc1f383910bd1 0x1ff41c483850f3a 0x1d940048bd7026a 0x30b209ac0c70e6e)) (q (w 0x4d4144822510e6 0x17642cf87b509c2 0x32c417983230b0a 0xd0459c8cf913f6) (w 0x5bc0c887f50e8a 0x1c340b4816d0316 0x1e143b2855b0f5e 0x1f9a09ac2af04e2)))) (q (q (q (w 0x1f9c4338135195e 0xabe43387e6826b 0x2e1c1908a130c51 0x157c65785e702ae) (w 0x5143f387850ac6 0x4d615782b3026a 0x2e1c5ec8cd70c49 0x168465542af8abe)) (q (w 0x166459b88e2870b 0xac22ccc237180e 0x15643e842b1969a 0x2e0411982a9173a) (w 0x179e04481348553 0x5c4b58b3511a5 0x34140bd81e1189e 0x1341458b8f0316))) (q (q (w 0x18a43c2855f0fa2 0x179c3f388670566 0x1222f3c1350626 0x55a386c5e7195e) (w 0x1cf4143816903e6 0xac4159870d1742 0x24fa09ac1350bce 0x13414541f389fe)) (q (w 0x13fe15988e30563 0xd9c20780cb08a1 0x7c00e88e486cf 0x21840ec87cc8bcf) (w 0x239c0ec87468e1b 0x1d1e3e680088e7b 0x2543868bef11f9 0x2822386c00710c2))))) (q (q (q (q (w 0x8fc144828d0e7a 0x237c28189368e7b 0x1c34146873d12fa 0x1e12386c23f000a) (w 0xa3428184e70ab6 0x44460147d1847e 0x262c2de844f0fcf 0x179c39e870d0636)) (q (w 0x6342be826902ae 0x1fd611f828d0512 0xb423f3c23f0fcd 0x1f9c28385bd161a) (w 0x1fd43f689c30aca 0x1cf4386817502ae 0x15f4134828d031a 0x4d4570823f0512))) (q (q (w 0x1f463e8873d0e1a 0x1cf43e8817115c1 0x1f46386823f051a 0xc64628810d179d) (w 0x8fc09a81550636 0x2b5c0bd43198e1a 0x54c1368c4515ea 0x8fc412814682f7)) (q (w 0x157c3c2414791ce 0x2b840a380088fcf 0x334068817b0fce 0xc64386823f026a) (w 0x3343a341478fa2 0x51e3e88147033a 0xdec02e860b0d4d 0x82431584e1006a)))) (q (q (q (w 0x7ac0f88781040a 0x256c146815902ea 0x1e1c0d085ab0016 0x1a8460686350ed6) (w 0x211c09a85f5024e 0x6dc17580430f06 0x261446e405d85d2 0x1ee4527872a82f7)) (q (w 0xfa41f98b071906 0x19343308be700fe 0x56400880fb181a 0x5ec066828d0ce2) (w 0x1742af8931051e 0x10c0db81d703b6 0x17d417582e90342 0x5443a28147026a))) (q (q (w 0xae44ef80288023 0x10e2588a148053 0x155402ec15515f5 0xe741f3417b960a) (w 0xd1c2cf8c2083b7 0x182e22c89548633 0x2782143c2b1050d 0xadc14342b1800e)) (q (w 0x1f3409c467182da 0x1c360ce87468d4f 0x25a236dc5ed0db5 0x14506472b800a) (w 0x1e0e2f789e48e8f 0x41a3c3c5ed1321 0xc41d4107800a 0x1fd6003886a8fa3))))))) (q (q (q (q (q (q (w 0x83241dc00713b5 0xe84415420d8be6 0x17ce1a3871e8743 0x154a38fc09b0899) (w 0x17b4373417b82f6 0x1b9e08689708aa7 0x132a2c0c5811441 0x17d416f44cb800e)) (q (w 0x20ae2dd892285bf 0xcda423c1bb1395 0x1bb219bc32f0bea 0x24c38f46ed8bea) (w 0x17be2f788628e3f 0xa2430c2ad1871 0x31440b40298182 0x205e2ca882a818b))) (q (q (w 0x139a415c0bb1639 0x48c05148638a2a 0x17841e68b2e8147 0x14542898a5b0696) (w 0xdb400441238b2a 0x27045f084510216 0x111c3c6486b8816 0x45a223c75307ba)) (q (w 0xacc3a046578cae 0x192a3a0c15314ba 0x2974159851517b2 0x7ca3a0c7410c97) (w 0x275468641f3870e 0x2d8c0f08b2f0ad6 0xa2409a83d302aa 0x1d4e52e82b301a2)))) (q (q (q (w 0x7843a28b2f1891 0x2974159815516c6 0x336420e478d83fe 0x2974159864b09ce) (w 0xaa410d88c290e7 0x4d40448b3d0e8a 0x21ca45bca5d0566 0x297415981690f76)) (q (w 0x1eec1c281568f77 0x1d140a18b630aba 0x2974159813500ae 0x51438447bb916e) (w 0x11da3ddc7bb10e7 0xa2c071838d11b6 0x139c3128bd914e6 0x55c325841d02d2))) (q (q (w 0x29741598b630aba 0x23fe46d8cd8916f 0x24e44ff802b18d9 0xe342b288ff0a5e) (w 0x2d942ca862517b2 0xacc09a83d30516 0x1c22297c64b14ba 0x1a0c0a2867516e2)) (q (w 0x3443c98355087e 0x1a0e2298135014e 0x12441a281bf07a1 0x1b7c23b8007012e) (w 0x1a0c144856b1576 0x175c2ec89fb0aca 0x33e40b681910b3e 0x4d41e9852f1672))))) (q (q (q (q (w 0x1e9c45b87450566 0x55c3a086290c96 0x26ea0dfc14314ba 0x1e7422f8319092e) (w 0x50c3a987bd04a2 0xf6c2ac83910f5e 0x2cbc33b8695170e 0x22b467f81ff0c66)) (q (w 0xc8443b83410f1a 0x22dc3a281bf02a2 0x2974159813507a6 0x195a0dfc7650f76) (w 0x1fbc0798397113e 0x156461087af0f3a 0x290418f8861071a 0x6fc0a985a10502))) (q (q (w 0x2974159813507a6 0x4663b287bb0232 0x117c228814304a1 0x13424b8aa1069a) (w 0x1f843f6896b07ba 0x328462781e119a6 0x19dc34a82a902ae 0x7fc0c581ef0c66)) (q (w 0x2cf418981590e8a 0x1eec08c82870112 0x2974159813507a6 0x218208cc691195e) (w 0xc6652e81530ac2 0xca4314830f02ad 0x13f42e4432994ba 0x13f608c804887a3)))) (q (q (q (w 0xacc5c08b3d037d 0xc640ab41bf94ba 0x1d0452e82b316c6 0x12608c8049037e) (w 0xacc143818b02b9 0x240248a5d037e 0xaa46508a8902ea 0xacc143818b03ee)) (q (w 0x12418981bf14ba 0x14f424583ac8633 0x25ac18c856513e2 0x55c4d387ed03c2) (w 0x62c0fb82a91942 0x6fc02482870626 0x2974159813507a6 0x6fe2ae84fc8093))) (q (q (w 0x9943ec88870b85 0x1241598d03083a 0x13fc47184fd0ac2 0x100c31441f794ba) (w 0xacc00b81bf07be 0x15840fb859909fe 0x24c0048a5d09fa 0x297415988e30516)) (q (w 0x29741598934837f 0x139c0df81710012 0x2d6a0b8c4fd0ac2 0x5c459d8b3904da) (w 0x1240df84fd0ac2 0x13f42ae8a5d0566 0x6fe5ab8b3882e3 0x344144828b1546)))))) (q (q (q (q (q (w 0x2974159813507a6 0x1cba0fbc1710006 0x9b62648797149e 0x12408c88ad0286) (w 0x4fc0fb813507a6 0xb9c19e83288233 0x21340dc828302d2 0x297415982870092)) (q (w 0x15920fbc171021a 0x7dc6808b3b0fa6 0x4641438b39021a 0x2974159813507a6) (w 0x1260a281710092 0x126024856109f9 0x1e6a08cc7fb0ca5 0x30b43d9870714f2))) (q (q (w 0x82424e846a826b 0x4d43b486fd0ec2 0x1e2c55b41198232 0x85c3d441358992) (w 0xafa0b8c7df10fe 0xc7438241f787f2 0x103c12185828413 0xa0e1f78838842f)) (q (w 0x304449c81e302ad 0x1dd414c87b68553 0x78c49c42b38eaa 0x1ad41ed42bf9822) (w 0x1ca4185876885cf 0xd5406143198f8e 0x124c56984948653 0x100e65d878487bf)))) (q (q (q (w 0xeac22689850921 0x10763f5840b1256 0x3aa051c0a30051 0x16fc3d3438f871e) (w 0x22d40a4448b8f0a 0x40c1f6897889fb 0x72c0d844ff92aa 0xde16c82d7006e)) (q (w 0x24da0d8c37d03a1 0x7ec17641cb9762 0x14be37a84f283a3 0x904207836716c1) (w 0x15962ca88f886cf 0x15ae2fa86f30ddd 0x21c22ccc1ab0cc5 0x21fc40c86c1112e))) (q (q (w 0x1c6c14b876e8b7f 0x18a62b281568bb3 0x192e3ce88d90f5d 0x195e2fa82b30669) (w 0x1e743d7858f0f4d 0x2fe22c7c7930f6a 0x59427a46838572 0x216426a435b86b6)) (q (w 0x2c6226ac3ff1472 0x127c38146b5800a 0x1b7e55b84c91706 0xa545338c230bf9) (w 0x16456f46ef8522 0x2cc11546f38352 0x6240c184f08167 0x18942b289e28307))))) (q (q (q (q (w 0x325c2e2422b9822 0x149e2f685268deb 0x2b02056c0ad10f9 0x200c1768489024a) (w 0x2b1442a842b0136 0xb3c3da82bf0b2a 0x78e0f181dd095a 0x15ec21584890979)) (q (w 0x6ac30642cf8bc2 0x1bf6205898c8bdb 0x324a115c2bf0455 0xc3c53f4703861e) (w 0x55c1df8b428e0b 0xae45fb43bf8e0a 0x1ca622c85ea8e0f 0x1dd2397c3ef0991))) (q (q (w 0x33453547418092 0xf4c0a347538222 0x66411982d08ec3 0x84146828b004a) (w 0xc2c39940258092 0x7442e42338f5a 0xe2c664401d87ce 0x10a21c5c003068a)) (q (w 0xa3c3a080490bea 0x1da62b187448853 0x5c424044298852 0x7400a885c82e3) (w 0x120443f858e802b 0x1242fa855f003b 0x1e2e3a983d3028e 0x10a43c5822512a5)))) (q (q (q (w 0x22d441044298ab6 0x73c213889a8f17 0x2fd441085b70f6a 0x303433082a70b72) (w 0x2adc1dc8bf10db2 0x4f439c478d8992 0x1d043c687a1093e 0x1242fa8ab70852)) (q (w 0x1e9c38c87210ea6 0x1e3621481410ec2 0x5d41b580cd0049 0x9621480670f1a) (w 0x1242fa855b0039 0x24c41128bb10ea6 0x163a00ec0250ce2 0x120443f82250ab6))) (q (q (w 0x1d4c11f80490bea 0x255c179801086d7 0xa3c156815706d6 0x1d0402485f5003a) (w 0x157c01283d30ce2 0x4ac01440118ac6 0x46200ec34b0986 0x123c0f3845305e6)) (q (w 0xf1c1e583c90b92 0xfcc1a58b4f0442 0x17d41f483e10712 0x156c0e387450092) (w 0x4ec19340258006 0x71c024822103ce 0xf0c0a080110006 0x9400a855b078a)))))))) (q (q (q (q (q (q (q (w 0xabc0ab8b3b0b2e 0x5d459c8b5704ca 0x5b40608289044a 0x158c3a080110e0e) (w 0x7424840298572 0xa41a583b10146 0x2cec2cb8025002a 0x2d5c13282af02ae)) (q (w 0x156c1448b39044a 0xae4383817502da 0xc00287410182 0xc6200ec5630022) (w 0xb643b2402581fa 0x960768025147a 0x125c390845b1681 0xe2c15780250922))) (q (q (w 0x17145a78b5704ca 0x1d0402485f50b92 0x742ad80110f26 0x158c4988225002e) (w 0x9424840298abe 0xd842e183b116ae 0x8940018389071a 0x11dc5a78a42804b)) (q (w 0x125c1a280248147 0x170c13282af156e 0xa422980a3071a 0x1242fa80171262) (w 0x156c2b180110e82 0x19a200bc01d0abe 0x1e2c4ab8765027a 0x5c14780490bea)))) (q (q (q (w 0x5e2b180110e82 0x2b4200ec1e50f71 0xc00b816d056e 0x960cd832a802f) (w 0x1e2a014c00516e9 0x24fc66140a3851e 0x157c0018ad10512 0x9f42ad8ad48183)) (q (w 0x1cc06080e90b7a 0x232c1b487610abe 0x5c283846d01a6 0x26f41ce834a8183) (w 0x2acc1f480150182 0x5c283846d01a6 0x114c02485f50992 0x17d405180170a0e))) (q (q (w 0xd2a00ac1e90092 0x11b426483e903b6 0xda455989bd08a6 0x1242fa850701a6) (w 0x19e00b801500ce 0xce419a81ff190d 0x255409e873a8147 0xafc051865f0d2a)) (q (w 0x12c54688d10786 0x71c0ab89d907e6 0x114c236840b0ab6 0x34c4658ab3028e) (w 0xadc03380170a0e 0xc1e9828f055a 0x540f480490bea 0xa2c0df8288802b))))) (q (q (q (q (w 0x5c2af80d31196 0xc6c25885e2802f 0x6c61889d90aa2 0x24c428380d3137a) (w 0x443388bb1050e 0x7a400a80170abe 0x563a085630e8a 0x1cf200bc0d31195)) (q (w 0x23f46018099012a 0x11c4421404b847e 0x11a4203892e80cf 0x25441ee40a3868e) (w 0x12641f6866a8183 0x1f743d28ab70992 0x2082074caa50d2a 0xf6a08cc2050546))) (q (q (w 0x12441c88497101e 0x18640d8412b892a 0x2a942a98a4f12ae 0x16c45ed419b8956) (w 0x178a0c4c1890702 0x11743bb41bf880a 0x76e5f387f6838f 0x21d20f3c97307b1)) (q (w 0xb843da42218dde 0xabe55387b48547 0x8b4242896f0fbd 0xcd65dc8b00864f) (w 0xdba0e8c13303a1 0x25ac0108555068a 0xb944be85810012 0x243a010c1390626)))) (q (q (q (w 0x8405384db0f56 0x219c38c88ad0f0a 0x7440fe81b9028a 0x16142ca818d0332) (w 0x1e4c15d8b0102ae 0xc4c2ae8341051e 0x158446f89b50ac6 0x30445178ac48043)) (q (w 0x28bc2bb88b08333 0x23a40cc8a0e83a3 0x12446f80210366 0x2bfa010c3130682) (w 0x8440ab87050b3a 0x861898021042a 0x666189855d1601 0x55c0cc81f51221))) (q (q (w 0x6ec19a4199842a 0x6641a0875f11ee 0x66601083130092 0x840cc81b300b9) (w 0x19e41ee40218092 0x85644687a68333 0x1d5410a80b10e41 0x1d1409c855f009e)) (q (w 0x1f340a28b2b0092 0x20d45948225000a 0xb140da81a10f26 0x75c1a0815515da) (w 0x12402e81dd0626 0x131c3ce42158042 0x44445687550e42 0x125c3da8793028a)))))) (q (q (q (q (q (w 0x75c1a08aed058a 0x25ac0aa8313042a 0xaee024805d03ba 0x1c8422d885b0f39) (w 0x12f41e388d3069a 0x49415d81330222 0x1e4c3da821501da 0x20144b58435092e)) (q (w 0x5540ee8aed058a 0x12402e81d70682 0x16545bf42158626 0xc4c024880503ae) (w 0x304467f8b7e8577 0x544189804912d6 0x125c38c87d6866b 0x8640f08335165e))) (q (q (w 0x8540a18021167a 0x140c01741e18626 0x4c450d80090a02 0x514502810d0266) (w 0x23a40928a8902a2 0x16545628cf509ce 0x7440f082cd1822 0x50c15d88e905d2)) (q (w 0x1240aa8151042a 0x14d41df402f8626 0x2cbc58084e505c2 0xbc18980490b2a) (w 0x10dc04680a083a3 0x28615e826e811b 0x64c0cb842f0b95 0x2840ab8ac11686)))) (q (q (q (w 0x4fc175890d011a 0x29b44cc408d8626 0x64c0cb85370b96 0x55c4f789ad1686) (w 0x2c04450813f0092 0x51467f40a18626 0x2840a98261167a 0x2caa046c8a1011a)) (q (w 0x286c63740a1931e 0x1400381c30142 0x10d454889ad05ca 0x156c44a800883c3) (w 0x4cc0988a1b0ab2 0x1b7448688250212 0x6540a281e105d6 0x2d0c0c981970316))) (q (q (w 0x2342d0815713de 0x841898049027e 0x1b72046c1d1005e 0x25ac010802f0a66) (w 0x12404689eb13de 0x70a0c5c31303a2 0x62c54880070a66 0x22c44b589eb13de)) (q (w 0xc4c02481d1011a 0x2c02046c02f0042 0x9a46198af90a66 0x2cf20c5c02f0626) (w 0x62e010818b149a 0x1cc099806f1045 0x15541e183c907ce 0xc4c4b5855b146a))))) (q (q (q (q (w 0x1c64574802f0042 0x1ce046818b10ce 0x19f434787ef12a9 0x1c64039834d087e) (w 0x4fc3c9808d10ce 0xe941d381c280e7 0x1cc0888a05095e 0x219c38c802f0626)) (q (w 0x863c9808d0042 0xbe39080b10ea9 0x8602487930042 0x51401088ad0991) (w 0x8604688670e32 0x82039c5f10205 0x202430740218286 0x1c2402b848a811b))) (q (q (w 0x217a0c5c3d30eaa 0x4944ec82cf1242 0x16545978c11079a 0x844d3899313de) (w 0x12465788670626 0x32c40d081258bea 0x656270837a8327 0x328a0e8cb7704f5)) (q (w 0xa120f0c60d0f92 0x264c4f78a91000e 0x21b42fa8049148e 0x8544c98246842b) (w 0x17d4024886710da 0x113210accaf03d2 0x9dc058879313b2 0x137c29486b70c92)))) (q (q (q (w 0x2b94401809b158a 0xf342a1882f024a 0xa3c1128c11165e 0x1243aa87af04c2) (w 0x219c16287210586 0x16f4226426f8bea 0x1e440ab87cd100a 0x91c12489ad0042)) (q (w 0x12443382c304de 0x17d41a082610326 0x55a10accaf042a 0x2b14137c4e7168a) (w 0x2894123809b0b2a 0x219c65783130642 0x91e13185f50092 0xcf42fa4215842a))) (q (q (w 0xa162c187b484c7 0x8b45bd85f905ad 0xb3e18986dc859b 0x14aa19ac1430be9) (w 0xb0c43342e785ce 0xb5a19cc5f50682 0x1f411382dd0236 0x102c560407d8736)) (q (w 0x1e4c2d68595101a 0x9e443a802f0f6a 0x17d4024875510ce 0x1e1403e850a8237) (w 0x5843cc855f115a 0x18041fa811b02b6 0x18b431786331032 0xa3c10a819303da))))))) (q (q (q (q (q (q (w 0xb1402487550f5e 0x1c2439b85f50682 0x264c19c81570392 0x1634419407d90ce) (w 0x27c06f825f0046 0x53c3d287b505fa 0x17ec2fb800110d6 0xe5c1cd83950f3a)) (q (w 0xbf443e40018c22 0xb7416b80f10047 0x426686790c0e 0x29c01780a90f26) (w 0x17d4024875504ee 0x150c17340018e42 0x89c3da839b165e 0xe6c011409f845a))) (q (q (w 0x19cc32783db05ae 0x1d5413b80010152 0x639085f50092 0xb5c1cd80ef0045) (w 0x19d440c83db05ba 0x27c00086450c82 0x1e642af88ad0f0a 0x1ebc147819302c2)) (q (w 0xd0416280490eaa 0x264c19c81570392 0x514384820710ce 0x190c08d40018bea) (w 0x1d9403e8001146e 0xa3c10a81450e6e 0x17d41a08867058a 0x1132000c5f5027e)))) (q (q (q (w 0x16f455080238262 0x77440282bb0bc6 0x8450e88350dba 0xd0443382c50002) (w 0x610a81e90bea 0x117a03ec9c51439 0x11341f28453115a 0x2c4447879308a2)) (q (w 0x17d40248755014e 0xbfc43e409f892e 0x94c09f873701e2 0x9ec13b815b02c2) (w 0x1243aa862f0c02 0x206416b82dd0bea 0x2a60c981ed0c5a 0x27c07984910f39))) (q (q (w 0x51409f87210e6e 0x2a407685f50286 0xb742b783f90116 0x21b43da8765045a) (w 0x161402488670eaa 0x18b443f8819148e 0x7fc0f686330d2a 0x854000807d0326)) (q (w 0x665785f503d2 0xfe426f85690509 0x21544908bd8813f 0x22b406087848153) (w 0x5143d3855f0a2a 0x19440ac81630cea 0x1ed411682d7110a 0x1d940ab82c30152))))) (q (q (q (q (w 0x64c02487af0eaa 0xc8418982f3042a 0x17d40008caf063e 0x86c2fa400190ce) (w 0x3060a285f48153 0x243442481311379 0x1aac3b28021106a 0x139c3d388550f6a)) (q (w 0x1c2402b87850abe 0x8541a0828f0b56 0x1243aa87af0002 0x219c2fa8caf0182) (w 0x1424259864e81bf 0x1d9411682cd05ae 0x37c17983130676 0x1243cc87550326))) (q (q (w 0x139c42a87b509c2 0x157c3d387af042a 0x30438480570f0a 0x443385f5195e) (w 0x1d94189807c81bf 0xf9c3e185850d8a 0x13d41c88543069a 0x1ac4350852d0a52)) (q (w 0x784316862f0a12 0x138406f81ff03d6 0x1e643d388550f6a 0x15c3c2855f09ce) (w 0x1d5465780c10e12 0x402788670f5e 0x64c0f485f50092 0x4fc2fa4001842a)))) (q (q (q (w 0x21542ca826e80fb 0x46e19a872081bf 0x55a0a7c59d1955 0x153445f41938a2e) (w 0x170c2ef85e1071a 0x17d415e831f0b42 0x78640687b483bb 0x286a103c3ff12fd)) (q (w 0x178c2de80b9027e 0x156c1908cf50682 0x17d40008caf0ab2 0x8564bb85f48173) (w 0x194c30c849f023d 0x214c42882d901b2 0xc8c116873701e6 0x2cf41a0876505e6))) (q (q (w 0x58c3ce80b9042a 0x465785590f4e 0x2e62fa80490eaa 0x104a06cc02b1271) (w 0x2d7431b83210326 0x202c23888890682 0x1ed405c8721058a 0x15642ad85f501b2)) (q (w 0x171205cc001195e 0x8544ec83410bae 0x17d405c854f0a9a 0x55a05cccaf0002) (w 0x47e52085c9032e 0x153c2a6821513b2 0x32ba0c9ccaf0002 0x117a08fc215023e)))))) (q (q (q (q (q (w 0x6840f586330d2a 0x178c24b8a1f0a82 0x11b405488ad04c6 0x32bc08f845303ba) (w 0x1243aa81630002 0x7760c981ff0bea 0xd2c0ef833f16d1 0x27c41d683c1000e)) (q (w 0x33d40eb85e30b3e 0x36427481dd0642 0x15643d380b90326 0x465785f50ab6) (w 0x1240db87908173 0x2206cccf50b2a 0x1134064813111ae 0x21fc2b783f91256))) (q (q (w 0x1d9411688750c82 0x16542de87b501b2 0xa3c10a8cf50b0a 0x1e9c0b18caf0682) (w 0x1d5405c80010ab2 0x23ca06cc5f50092 0x276462d41dd8742 0x7744ff84e883d7)) (q (w 0x55c0f583450a9a 0x17d4190831f042a 0x2e40008559195e 0x1dc464800883bb) (w 0x27c424383ab1256 0x2a4236811f03ae 0x178c59785a11052 0x77406c81930bbe)))) (q (q (q (w 0x32bc0f480b90ab6 0x62c3c240a98002 0x1e4c0ff8219115a 0x2e62fa80490152) (w 0x304456825108bd 0xb1443a86470d2a 0x156c05c8341051e 0x1243aa87a702c6)) (q (w 0x1ed405480210eca 0x178c24b8cf50b2a 0x17d419080010a9e 0x2e60008559195e) (w 0x1ed424b8b6b09a9 0x2dac51c40c197b2 0x1ed406085bf0cfe 0x3cc0cb80b117b2))) (q (q (w 0x50c39b821f0e42 0x1d540f4813f028a 0x843b280490f26 0x8542fa8caf0152) (w 0x2bc436040c18172 0x1243c9875507fe 0xc8c39b80f305e6 0x2e410a80c10682)) (q (w 0x32bc05480210eca 0x15fa06cc79d0bea 0xb6411281430b9e 0x58c27886a50c0e) (w 0x1e9c26f8509071a 0xb842ca862917b2 0x3cc06c87b509ca 0xbcc191831f0e6e))))) (q (q (q (q (w 0x1d543ce80c10682 0x843b280490002 0x8542fa8caf0152 0x12b44ff40c18172) (w 0xb843128bd9071a 0x32bc024800109ca 0x30405c82150bea 0x1e7c2ad84028173)) (q (w 0x9ec32386850002 0x1e4c0a187210162 0x1d9405c87b5045a 0x58c65780a90042) (w 0x17d402487550f4e 0x643380010ab2 0x492054c99302ad 0x2e600087450366))) (q (q (w 0x7f409984bf0f09 0x29c05881590f26 0x192433a8bc510ea 0x1243aa86cd0d92) (w 0x158c2fa81430e42 0x1e9a060c0010e8a 0x3042b684e10ac2 0x2d8c14785850b7a)) (q (w 0x1d141088563115a 0x1d5411681450002 0x2b0206cc5f50092 0x1e4c23684691842) (w 0x3043248bc50162 0xa3c03e87550d9a 0x1240a1872116c6 0x1d141088563115a)))) (q (q (q (w 0x17d40a288670002 0x2c420186048183 0x177c2a889d90f26 0x219c02487550ac2) (w 0x43a28b63051e 0x50c39084530bea 0x17d400087450ac6 0x1a8c20184ee823f)) (q (w 0x1e4c0588bc50c8a 0xe1c2b883f90896 0x15843d3851b09c2 0x30408f85c10a12) (w 0x1d543da822d01b2 0x2d8c14787650f5e 0x21a42b181430e42 0x43a288670092))) (q (q (w 0x237c37a40c18bea 0x17d400087450092 0x104440140d98b2a 0x2b0446f8af50af6) (w 0x165460880d9085e 0x219c03e80490182 0x17d4000874516c6 0x2f1460f82dc80fb)) (q (w 0x15b436686490c0e 0x7ec3d3858509c2 0x1ed411685611606 0x1f40d0882f165e) (w 0x21a40aa8b63051e 0x1243aa80010e8a 0x17d443387650f5e 0x43a288690152))))))))) (q (q (q (q (q (q (q (q (w 0x55a03ec5f510ce 0x21a403e83850172 0x17d443380010e8a 0x1f600087450aba) (w 0x4054c55d0e89 0x1b4c14985928173 0xd440538621178a 0x158c1a6878508a2)) (q (w 0x170c1d9850909de 0x1a8c2d585cd03d6 0x107c1fc86010ca2 0x15b42c2811b0ae2) (w 0x1384116864f0d8e 0x1b043d785610f4e 0x2e412380df0f6a 0x854000874505e6))) (q (q (w 0xc7c190886702ae 0x1e12060c5f500fa 0x6bc29685630736 0xa4c60586cf0bee) (w 0xd6c20080b1178a 0x15c408d80c10f26 0x1a8c35986010d8e 0x173436086510c9e)) (q (w 0x138411685ab05e6 0x43a285610f4e 0xc8406f87b50f5e 0x1f418f8867048e) (w 0x1b32060c5f50172 0x17f460581a7114e 0x17340b285f70d9e 0x8b40bf85ab05e6)))) (q (q (q (w 0x1d142b087a709c2 0x37c3da87af0002 0xc7c123832102ae 0x30407780f10172) (w 0x1f419188670e6e 0xd6c2fb40d98bea 0x19240d386a50bfa 0xbcc06c827b0d3e)) (q (w 0x1e9c270822d02fe 0x1ebc00087450ac2 0x2e412380df0f6a 0x46c05880ef01e2) (w 0x55c19187370182 0x1f418f832110ce 0x114c60c40d98bea 0x21fc11180dd1052))) (q (q (w 0x191c32086b30c26 0x95c12e8bc50c8a 0x1e9c270821501b2 0x1ebc00087450ac2) (w 0x2e412380df0f6a 0x2c4079879d01da 0xc8c39b80c10236 0xc7c190886702ae)) (q (w 0x133a08fc5f500fa 0xa4c06c4125915a 0x1ed43668649178a 0x2c405c824701be) (w 0xc7c19088670236 0x47a06cc5f500fa 0x8b406c856d0b0a 0x1d142b087a709c2))))) (q (q (q (q (w 0x37c3da87af0002 0xc7c43382470642 0x2e62fa80b900fa 0x124c20683a30011) (w 0x7ac58f84b1118e 0x3cc3ce80b90f26 0x55c2b080c101da 0x1d1443382150e6e)) (q (w 0xc7c19183210002 0x1d52000c5f500fa 0x42fa80b98092 0x17d403e83130eca) (w 0x1f62d487b48003 0x32ba060c57d0f69 0x36660680018002 0x37e5d38a3b0d01))) (q (q (w 0x22a208dc0690271 0x1ed208fc3af0136 0x26041ed41338d6a 0x8b4148803682cb) (w 0x29c23c4037830a 0x15c5ea418b8002 0x230c3c240578df6 0x6be20587b48327)) (q (w 0x1ed20ebc5670495 0x8ec3da41dd846e 0x8462bf87b483d7 0x1ed210ac5670b4d) (w 0x159c27542198ff2 0x88e2bc87b48437 0x92211bc5730f69 0x159c20c423b8ace)))) (q (q (q (w 0x40e0008102848f 0x1ed2124c00112a9 0x166c3da424b8b2a 0x95e00085b684a7) (w 0x1ed212ec0010b71 0x10243da425f880e 0x9be2b3841684c7 0x1ed215dc5670835)) (q (w 0x103c3da42cd8822 0xb662bb87b485af 0x10ea170c0010ba9 0x42e942e78002) (w 0x8fe11f87b485ff 0x1ed2121c2430f69 0x1fcc3da42418482 0xc8645c87b4863f))) (q (q (w 0x13a2191c5671145 0x455b43358ace 0xcee3e987b48673 0x1ed21a8c00108f1) (w 0x23943da435b9272 0xdae2b3899686c3 0x11fa1b7c00117e1 0x4093437b8002)) (q (w 0xe160008480824f 0x120a1c4c0011549 0x434b438b8002 0xe5648587b4871b) (w 0x27521d0c0010b21 0x280c3da43bf8ace 0xf0e4d487b48783 0x1ed21e2c00107f9)))))) (q (q (q (q (q (w 0x159c50c43c994e6 0xf660008a688797 0x2aea1edcaa90f69 0x159c4e943e18ace) (w 0xfd600084c887cb 0x1ed21fec0011039 0x159c55a4401950e 0x10262b38aae880f)) (q (w 0x2ac2205cac30f69 0x159c4a3440f8ace 0x104e58987b48823 0x1ed220bc00109ad) (w 0x159c59444199506 0x10a600084d88837 0x1ed2217c8550f69 0x441c443b920a))) (q (q (w 0x117e48c87b488bb 0x1ed2234c9cf0f69 0x267c3da4477965e 0x11fe2b38a4a88f3) (w 0x1ed2240cbd90f69 0x2f2c3da44839416 0x122e4ff87b4890f 0x1ed2247c0010b69)) (q (w 0x2f8c3da44b39386 0x13265f087b4898f 0x1ed2266c9b50f69 0x159c4f844cf96be) (w 0x135e000852289ab 0x5220bcc00102f1 0x30443da41498002 0x136e31287b489b3)))) (q (q (q (w 0x1ed2274cc030f69 0x430444e589ca 0x13be000862a89d7 0x21ba280c0010c99) (w 0x432d45098002 0x145e00086628a17 0xd3a28dc00118ad 0x4332434f8002)) (q (w 0x14ae00086928a47 0x27ba296c0010c05 0x436545378ace 0x15562b38b868aa3) (w 0x1b922b4c001122d 0x33643da456f8002 0x15de0008a608ae7 0x1bb22bcc0010dd1))) (q (q (w 0xa943da457b8ace 0x1ee000807a854b 0x12ba2bec0011311 0x159c2ab44af8002) (w 0x15fe2b389bc8aaf 0xe0a090c5670241 0x261c3da43838002 0x160e2b386e68b03)) (q (w 0x1ed22c6c7d10f69 0x4337458f92fa 0xae01587b48b23 0x1f522c9c00115bd) (w 0x6743da45958002 0xc9619287b4833b 0x1ed21e7c3cf0f69 0x41ae45978f7e))))) (q (q (q (q (w 0x166e51187b486bb 0x1ed201ec03d0f69 0x159c4a2459d9046 0x168600088f08b3f) (w 0x1ed22d3c567184d 0x159c4e645a991ce 0x16c600088208b5b 0x1ed22dac0011025)) (q (w 0x2b143da45b78d7e 0x16fe42f87b48b73 0x1ed22e5c8db0f69 0x26843da45cf980e) (w 0x121600084848ba7 0x1c2a2eac0010d19 0x413345d78002 0x178650487b484cf))) (q (q (w 0x132a2f8c567108d 0x430544cb8ace 0x17e60008a588beb 0x1ed20bdc56702f5) (w 0x159c1b84147828e 0x17ee2b3877c86e3 0x1ed2136c00104d9 0x1cf43da41238246)) (q (w 0x181638687b48c07 0x26ca021c5670085 0x159c51646098ace 0x4d600081348c17) (w 0x320a306c0010fbd 0x159c0ef460f8002 0x179e2f387b483bf 0xf7a02ec56700b9)))) (q (q (q (w 0xafc3da43df8ace 0x184600086de857f 0x1ed22b5c5670ad5 0x18a43da42098412) (w 0x107620e87b48c27 0x13f2154c2a90f69 0x432544fd8002 0x18a600088568c4b)) (q (w 0x1ed2315c00113f9 0x427f45658aca 0xd9e1b387b489ff 0x1ed210bc2170f69) (w 0x437941cb8396 0x46600081188c5b 0x1662317c7030f69 0x43c545998002))) (q (q (w 0xa0e00082828c67 0x5c62b3800102e1 0xa2074c00101d1 0x8ac3da40298ace) (w 0x190641f87b48457 0x26b2095c0010255 0x439745678ace 0x66e000819a8c87)) (q (w 0x1ed2051c0a30f69 0x1bf43da404b8096 0x79e00081e68c8b 0x1ed2000c001064d) (w 0x37c3da414f829e 0xc9e64787b481bf 0x1d92155c2ab0f69 0x5cc4a046478cd2))))))) (q (q (q (q (q (q (w 0x9f41e8464b84fa 0x3ac0c7864b0aaa 0x8d41208093011e 0xe3a075c23d04fa) (w 0x17240eb80eb011e 0xba2047c2b91982 0x102c16c81570636 0x97c0fc88df099a)) (q (w 0x3ac39d833881d7 0x182c229816b01fe 0x2c7c0888005117a 0x3ae001801f14aa) (w 0xfd20b5c73b08b9 0x1fbc22e418f88a6 0x3fc2b181d7915a 0x27420fccb1f0222))) (q (q (w 0xa2c590826105ca 0xe3e60781fc84fb 0x55c67b82470999 0xc521e8c005160e) (w 0xf461e8840b8e76 0xb8c1e88027033d 0x1dd41c781f50366 0x146413e82cb084a)) (q (w 0x15742b088df01fe 0x5040758b1f0222 0x1c406781f9028a 0x16ec40b844c84fb) (w 0x67c2de892a8597 0x2c0421782cb03be 0xfe41ae419f800a 0xce4229879d089a)))) (q (q (q (w 0xd940cf42cb8e76 0x77c0ab8451004e 0xb2c580842f1326 0x140fa81b305c6) (w 0x15842ae88df01da 0x26540ab40278ac6 0xba403282130fe2 0x44407f802703fa)) (q (w 0x1c40758561163e 0x9e06781f904fa 0x32140ab8b310b85 0x7f403282130fe2) (w 0x158458f802705ca 0x1c406781f901d6 0x24741ac402784fa 0x6e42f8821880cb))) (q (q (w 0x9c4d38313106a 0x106435782ec81d7 0x1f406f840a81ff 0x18bc07f856109ce) (w 0x3ac2ae8049004e 0x47a03ec143027e 0x12403a84070812 0x158c20580758aba)) (q (w 0x1f40a1813f01d6 0x4fc03a816a80fb 0x1d60758145115a 0x6bc00483a30fc9) (w 0x1b8a06fc0270642 0x47e2c282ff06de 0x139c10b80df02d5 0x1d42b0813f0146))))) (q (q (q (q (w 0x157403e8145115a 0x9c424856301d6 0x1f6013800880eb 0x144206fc109021a) (w 0x9ac05240eb852e 0x27407284330252 0x2c8c58b40e5889a 0x1f4064813903f6)) (q (w 0x392013c02701be 0x324121841905ae 0x7fc0a4877480fb 0x180413d875481cb) (w 0x3940fe8159024e 0x2134053806d00ea 0xbb417982f1044a 0x37c01380910372))) (q (q (w 0xc0426b82da804f 0x199a06fc0f30942 0xa0c3b540e58e6a 0x5ae1f482e68253) (w 0x67e58f884b0011 0x2ffa0d9c22d06a1 0x3720dcc38b09c2 0x96c306408d811a)) (q (w 0x3643038229185a 0x7d6298873881bb 0xe2a0fcc15310c1 0x125c19c41fd88de) (w 0x85e58a83388427 0x1c843aa82970365 0x8b431441b38eea 0x1a2c34a806484fb)))) (q (q (q (w 0x3cc2d040658712 0xb2e0d082668507 0xb8e51c881f024d 0x1172172c28f0b61) (w 0xfa422e4301893a 0xd7622c83388643 0x16521c7c6a30715 0xa645b743a39036)) (q (w 0x102e24b845c87a3 0x13c2094c1290dfd 0x7d43d04433871e 0x1ca444c873883eb) (w 0x27cc60544a188ba 0x187c2ff86d10d5a 0x310a266c291052a 0xb9a26bc163040a))) (q (q (w 0x82278c65f0d2a 0x156c015407580ea 0x6960b081a48a33 0xabc2c780930991) (w 0xfa41fa409387b6 0xfec2138428855f 0xd4e1bf835287b7 0x1cec1bfc8ad08b9)) (q (w 0x1c4c24f828287f7 0x1ee2141c70f0e36 0x43420444298c7a 0x1d942b487368aab) (w 0x163e01783508ad3 0xe222cac2070bb1 0x50c56644418882 0x18322f8c84d0b77)))))) (q (q (q (q (q (w 0x176413c461f87fe 0x26c439245d98e9e 0x22ec3bd462f8eb2 0xa3c288464b8632) (w 0xa606980288c9b 0x202a069c0d30afd 0x254457464f8572 0x1841f983e68ca3)) (q (w 0xfce45a833680c3 0xc6632583190eb5 0x1d3413d84590ead 0x8943428649087a) (w 0x139c1ca838901b2 0x157c2ad88d50e8a 0xe561a387930ac6 0x2352325c24b11a9))) (q (q (w 0x257c20a8347085a 0x94419c4653812a 0x194c3fe865b892e 0x33405e855f00f6) (w 0x33404a800901a2 0xfe405384408cc7 0x19ae0678a528ccb 0xdc604a83710b95)) (q (w 0x241c1b8862f0ef5 0x9e42ec828f084a 0x1d543cc83f9014e 0x139c3b481270c02) (w 0xe9c1d4855f0cc6 0xff21b8c3910cd6 0x1eb43bd872502c6 0x326c2fc43a98eb2)))) (q (q (q (w 0xec424680a70f26 0xec63318371159a 0xe761a4839d0829 0xdc41ce855b0761) (w 0x94421e4371812a 0x29c3c983890d0a 0x25468743b187f2 0x7d43b345cb819e)) (q (w 0x7d40d6872083eb 0x1cec218879c835b 0xbc42c281ad0456 0xe2434584e70182) (w 0x10c20d6c1270f9e 0x9ec37581631002 0xe2434581ad044a 0x1d143aa81270c02))) (q (q (w 0x4fc50d855f0ac6 0x1141cf80470696 0x198c1fc80a70cd6 0x1114224836b0722) (w 0x1161b883b10b96 0x235439d8431123d 0x157c1c4868b124a 0xd24216842b027e)) (q (w 0xfe42e58045068e 0xec422283710722 0x174c25040458ab6 0x1e820d6c73b09a2) (w 0x11640d684310b8a 0x1cfc342868b087a 0x4ec07087930722 0x257c1fc80a70286))))) (q (q (q (q (w 0xe7420a842d0576 0x343c04a8045017e 0x11602280950176 0x114224832107cd) (w 0x259422e41ad892e 0x29c0d687930882 0x114249849707f2 0x43c52941ad8ca2)) (q (w 0x8ac13641f5835a 0x1a1421e84530e32 0xc861f483f90712 0x9bc191834711a9) (w 0x10f422987190642 0x2ec3c983890d0a 0xf9c2af81f5019e 0x11404a83f9014e))) (q (q (w 0x6b407e8489026e 0x11242208792826f 0xfe40538137069a 0x1e4c1a68664826f) (w 0x33541d441ad8892 0x4f409d813f17ce 0x7d63a2845d0e76 0x8ac3e580bf1029)) (q (w 0x257c22e83f5092e 0x1bc1f383e903ea 0x1140d685630abe 0x1be0538663026e) (w 0x184c16481e31141 0x92c26d85650802 0x1054216839483c7 0x29c0378a53019e)))) (q (q (q (w 0x257c331809507f2 0x29c0fa406f826e 0x2494331855f0ac6 0x10ac1a481df0ab6) (w 0x25409b806f048e 0xfa442283e683bf 0x33c02281ad03be 0x25409b806f0576)) (q (w 0x36402b8a92808b 0xbf460a40578a02 0x3c407781790bee 0x56c0b0827d045a) (w 0x3be09184e680df 0xa1a078c16507b9 0x6e0aa82ad0036 0x48e1d3839f1695))) (q (q (w 0x33ba09bc44306e9 0x279a0adc94b008a 0xde17d8783006e 0x586229849d0705) (w 0x1d920b2c67102ad 0x162428741ad8112 0x295a0efc25d04ae 0x18c09c41f58222)) (q (w 0x44412bc0cf00c7 0x9be128842884bb 0xab62b988630901 0x9e215dc58f0ea9) (w 0x18043cc8755005e 0x152a17ec793024e 0x253a190c1d3040a 0x3dc0038005027a)))))))) (q (q (q (q (q (q (w 0x93c2ff4323818e 0xd4428881190402 0xd1e14b84f901d2 0xd2619c849f0f39) (w 0xdae1b786590cad 0x16602d80590bed 0xdc60d082d51201 0x93c533805903e2)) (q (w 0x9d425d8225010a 0x1e643db82b304f2 0x49c30087850eaa 0xdac179838b08de) (w 0xbcc1b84059865e 0x1fbc08b4371844a 0x4f432388410f3a 0x342fb80350066))) (q (q (w 0x1e9c03583710b26 0x2141c286890c66 0x1e641598279014e 0x1804513824f14ce) (w 0x12ec197836b024e 0x363db875503d2 0x1c8407481190bfd 0x13943bc83a28067)) (q (w 0xcbc2f08755005e 0x2bc3118166806b 0xb8c07484f90a02 0x3ec4968225006a) (w 0x1ee43b287370c4a 0x80418381cd03aa 0x1e4c0a6830905ee 0xbcc276847b0e42)))) (q (q (q (w 0x23413b403584a2 0x187c2f08755005e 0x96c39b876501f6 0xc0c17a824f04b2) (w 0x94401a8033053e 0xce17987210f26 0x16e200dc01b02c9 0x13443e040358ca6)) (q (w 0x50412840858862 0x2be2c280c0811b 0x1bda08bccd10f1d 0x536136813507de) (w 0x40a039c45900e5 0x1384165410388b6 0x12ba0b2c4191512 0x59e21c802f04a2))) (q (q (w 0x2cca092c1250f09 0x9220e6c157173e 0x3b41e141d58fde 0x1a2c3f78463063a) (w 0x5843dc8389071a 0x33c22883f9135e 0x1ebc3ce839706da 0x1f9c1e9802b0ab2)) (q (w 0x93e09e870882c3 0x4fc3f7859110e5 0x1e743d783970e8a 0x96e09e873684b3) (w 0x1d14112879904e9 0x1d54188855d05d2 0x22d40f64277836e 0x22165c7450326))))) (q (q (q (q (w 0x1442089c113022a 0x932174c7750c8e 0x181c19b8b6f030a 0x22443c424d8cc2) (w 0x42c06484c88613 0xbc12885f8865f 0xdc619787930216 0xa142dc82250039)) (q (w 0x1d14658826709be 0x1d944c7884f0f5e 0x50c3ba845d020a 0x125c24a8391016e) (w 0xb3408583710922 0x124424b835c803b 0x1edc3c982cd0216 0x47a00ec01d065e))) (q (q (w 0x9043ba821105f6 0x1d943dc82cd0092 0x78440a8338823f 0x16042488497023e) (w 0xb3400e82410216 0x86429f8284803b 0xb3424a801d000a 0x21e208fc0070216)) (q (w 0x47c14284e70ac2 0xb3400e80050432 0x4aa00ec0070216 0x4e40a0804f115a) (w 0x140038a9d0216 0x1c2208fc7850136 0x922197c2510c86 0x124424b835d84a2)))) (q (q (q (w 0x26c085836f0d1e 0x23343a34371823e 0x26c0028007153a 0x233455143758216) (w 0x2a7408583710707 0xdc604d8005000e 0x140038a9d17bd 0x1da21cac09b0216)) (q (w 0x1ebc3d384ef1962 0x12541c8801d131e 0xdc42af810b0136 0x1e64354819486e3) (w 0x162c23f861b0f4e 0xb8417f87b70a8e 0x5fc29b82f30aea 0xdbc37181570386))) (q (q (w 0x1a8c3d787b90e8a 0x157c3d3417f8716 0x5fc1888165032b 0x263c3d7801d000e) (w 0x5ec450884f0216 0x231c0028007153a 0xe4411e889d092e 0x263c1b88239092a)) (q (w 0x59600e809b0216 0x2a740bdc10b109d 0x6920bfc005000e 0x146c0f681ef0522) (w 0x1ac3848be70af2 0x19643ba8841009e 0x1d141c5846f06de 0x263c3d7816502fe)))))) (q (q (q (q (q (w 0x140038a9d0102 0x26c1b8823d0eaa 0x16405441658216 0x1c0a280a082ff) (w 0x1574085809b000a 0x42c04d8007075e 0x144414b85ae834b 0x7429b82f307e6)) (q (w 0x15741b786590eaa 0x1dd41d7823d0472 0x26c1b88165034a 0xd72170c10b000e) (w 0x1a5423782cb0282 0x6840dd873f0716 0x125c0d2877505c2 0x1c0b283af113a))) (q (q (w 0xe541b8810b0136 0x1d0c04680a082cb 0xebc44e8497000a 0x236085809b000e) (w 0x28604a884f0dc1 0x696003823d0611 0x99c65881010e89 0x263c3d787a709c2)) (q (w 0x6942af801d0216 0x42c4c784950722 0x5ee04a817a8203 0x26c48682f309fa) (w 0x1240a18166834b 0x2841d281a50eea 0x28620687930216 0x28404a806b1081)))) (q (q (q (w 0x59e0278abc8143 0x1d143d781fd0fed 0x5ec3a28be70ab6 0x6960b380a10eca) (w 0x11bc440806f0d21 0x1d542ad87af0716 0x1d140b381a50092 0x74050876502f6)) (q (w 0x2840358abc8143 0x1dd2080c1010143 0x1ee40f28167827e 0x5ee08580a10caa) (w 0x1cdc03781d11101 0x4043aa822d02f6 0xe2c093846f0c02 0x1ebc00e87451962))) (q (q (w 0x1d9408580a1131e 0x59443c406f8ac6 0x13bc0d08a050822 0x1ebc003855f0f4e) (w 0x1bc24a8391113a 0x42c050898f0ac6 0x84046406f803a 0x7444e8435042a)) (q (w 0x8e40b2809b00de 0x1c54e8382811b 0xeba050c09b000a 0x26c050808d14ee) (w 0xbac085800700de 0x504052408d8216 0x9ac21b812f00ee 0x1c002809d1082))))) (q (q (q (w 0x32432d409d9116 0x234445809d016e 0x2760f4810b00de 0x2743a28a5f075d) (w 0x276085806f000e 0x28609e813b065d 0x1dc2b081250f4d 0x10343c98007000a)) (q (w 0x13c03783890cee 0x1f8a052c09d157a 0x80414f83790232 0x40c1f580c3094a) (w 0xd743ba81ed16de 0x5143a2872104a2 0x1cdc052811b0282 0x22a402781a10142))) (q (q (w 0x1a3c342846f157a 0xdbc1c4838b0cb2 0xfe404a840d0f26 0x1bc3c2810b013a) (w 0x222a04ec08d05e6 0x27404d81650822 0x1eba046c01d011a 0x20c403d409d89c2)) (w 0xa1904e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66499000275189672045895722),(6,9150621002285900636207),(7,827042477460455760500823244872),(8,963884132261617799),(10,136903090692231),(11,968389382498607239),(12,118761685377159),(13,1121499123834781831),(14,14698045554),(16,139102583791803),(17,118761685926043),(18,8597223189171867369610),(19,14429937839),(20,7932937721842857205875),(21,995415378846400626),(23,100065759387671),(25,571992981289415139073108451375),(26,626472923997193637048391753842),(27,6491148537296380845987170557026350),(30,9187537010630480781426),(33,9335038907277064642675),(34,14161666199),(36,1581239),(37,8338910223695779127410),(38,1121499123834839191),(42,12322888955985366491143),(43,69520835506133846121111594),(44,9150621001736144822319),(46,9334894774494520754291),(48,7822351843439678726283),(49,84672462856327),(50,36574249208860684530696198),(51,9187464955233519714451),(55,14698537107),(57,193522167373904),(58,139101174456495),(61,136354878382214),(62,968376734557823090),(66,856755455849129258633535242310),(67,846853145309220565352855535686),(68,12550856879),(70,14698373267),(71,42041886221535592520729387290466631795),(72,968374536943911051),(73,8338914727845095194738),(78,128650578813027),(79,97863179329587),(80,6752310067928904155270),(81,9187514494833447780466),(84,1925166),(86,136189121980540456635149205514),(87,124256760275058),(89,11437373171306787553299),(92,1581110),(96,134155586650226),(97,1540279456911474758),(98,1121522765482352793),(105,8043748803868984664179),(108,432),(110,4243233067197262110767),(111,940939013525403961419945697309),(114,37782326473739374294351901),(116,224306479620121),(117,35738154885145),(119,626472924144799119783128162418),(120,826971452515142071626267508750),(127,6936818041062712983666),(129,193519885615129),(130,13825679441),(131,8486344547653704138899),(137,120409073868934),(139,1035945572240769113),(140,35737282355225),(141,96217603424401),(143,986401580105539731),(144,569518312461471699435135221875),(145,75263639108311990523805835),(147,420),(148,927847086019018816),(149,8080619744874296107022),(153,8486470661086043594866),(154,1135020366265188440),(155,1035947225468428422),(163,102816619053134),(164,4362567728),(166,623986464931942244692758552655),(167,1139539361538678898),(173,127008090284239),(174,1139513522344231051),(176,8523377664982630064242),(179,1286208),(181,23624032348),(184,70730646931578211273465906),(187,616564265785070719723181252782),(188,481918149437308975),(190,41874576557865098696580131602163679366),(191,9150643532930032779329),(193,1612345298024603689),(196,472926894779105337),(197,83016886444082),(199,1777744),(201,113259361722383),(202,1695846),(204,1945599024791339022),(205,4611978785391804391450),(206,846779546564911218),(207,968370137488081042),(214,12282355770),(215,120410953375858),(216,5760432135305891039584357900853274),(217,7084369463007250964502),(220,517973337956999210),(223,9335043406478376927403),(224,12323460982407812210705),(227,12618117929805699014681),(229,69520134538887693346193522),(230,9334894775044209459368),(234,193528677498968),(235,119860593131664),(237,91280983579205981331382286),(238,100617462112370),(239,7626485627222915987498670978637868),(240,1139547609016713330),(241,5132066193385010265678384666443890),(243,481935193277063238),(245,102816485367922),(249,15637995687),(250,986406528444645511),(251,1558361475721682970),(252,1139547610358931637),(259,12618090910408098897945),(260,9334894770645156020338),(262,1441218405574451217),(263,1918682085339255078928),(264,134154512908402),(265,1810520),(267,981886983817855034),(268,842271545871089778),(269,15705333875),(270,105565264421038),(272,7870342540319347485069841906655270),(273,124808731189362),(275,17833685210871661313736710),(277,1139547609688113266),(279,282266651374322594358569009170),(280,11289920815357093109783),(281,9298194926832661831741),(283,134705409843314),(285,819754100241612915),(287,102816619585650),(288,100617327632498),(289,102816350888050),(291,981901281160478835),(292,23623073880),(293,139104933027954),(294,1072090530805345312993221902378),(295,1286160),(296,14362542169),(297,139104664330354),(298,35738087718941),(299,118207835938951),(300,1053962172525559887),(301,1187868),(302,986406528444670087),(303,118211795902578),(305,120410819158130),(307,58830449360938),(310,1135024764311765072),(311,138552827641947),(315,767593857235209701352499683384),(318,4243233054552609906714),(320,1139547610493149365),(321,65893320060437822446428184),(322,124258908258418),(323,1121499123901980838),(336,7084337940011500634262),(337,9335174026812032729202),(338,8486520188039171563634),(340,9335174018562608398450),(341,824258247879999602),(342,626472924144713527747822157938),(343,1712216),(344,76473192153242926384005267),(345,136352328237113),(349,819738700904071218),(351,1139547609687761010),(352,1139531116141191322),(355,1121530463137374361),(358,120410684416114),(359,76473192036149335736828076),(363,118211661160562),(364,134704335839346),(367,1441290432109838384),(369,517963990832963606),(370,12415672368),(371,23623073872),(372,105565599793208),(382,8486466144292410163247),(383,1711436585662906428),(384,8389353552),(386,15090877872899011051560),(394,16644243548),(396,1135012671697158205),(399,103366643572850),(400,37480722140570882396266543),(401,927842140230492307),(402,9335174026808475754610),(403,1121515066619011186),(404,12618036865563303231567),(405,1040432681274458250),(407,117657945899087),(409,84672462856331),(410,15436898419),(411,175926223011888),(412,753752),(413,8670811988389457387634),(417,216059672625224),(419,27505977274560675336888342),(420,14630453277),(423,47834058006550),(424,30790016974870),(425,13208332681419567013961),(428,856689267197407851383156326406),(429,1139547610761887858),(430,193528409030748),(432,842273746773524594),(435,8634044614227690414194),(437,1116998272918495292),(439,413),(442,8080642291466648314003),(445,66528238829624),(447,13825605724),(450,416),(452,428),(453,424),(454,481935743771099215),(455,359),(460,225331384385924658206408327174),(464,7707625170669437038695704552898632),(470,995415378242396298),(471,8634062630277010899082),(474,1630361895557636173),(477,1639378441399312428),(478,562998336295403549),(479,1040433780785995891),(480,9335174018015335997554),(482,4243215057748501389391),(484,124259378307186),(485,9187460451637516640371),(487,9335110950026084720754),(488,1441218405574606903),(492,1441187618846318617),(493,517967839459205205),(495,8080637785666051260531),(496,569508639874179046496250413171),(497,66196621656182437750923407),(498,6863013045421294633075),(505,1441247547934384188),(506,720976),(507,117660026331225),(509,1135026966690496656),(510,2398324453952576495638),(513,126457662332999),(514,130305953980587),(515,58337570698438026057629811),(516,6899902034917157068915),(517,1810512),(519,569508639874179046496250486899),(521,75263971167721363864731762),(523,517972787932479526),(525,56826413437437135541125235),(526,8670960626972531286130),(530,1116998272919207993),(532,16912179288),(535,1139547610090455154),(536,1558296054712647754),(537,57181517660198),(541,9335038899576925937778),(542,1540279456911474710),(543,1540279456911376406),(544,47834259308566),(547,827014676889565655717609332750),(555,28110809218327006448779293),(558,753744),(559,1099002566443196530),(561,1558295504352788506),(563,1135043455740772441),(564,842274297670320242),(565,414379548592275504),(567,3481903),(571,1139547610761625714),(572,1139534962686836850),(575,9298280536463375671411),(577,1121511768487010418),(578,517946396431958042),(579,986406527370879090),(581,9335174027361318928498),(583,32989308665882),(598,15906685155),(601,8670816494190054449266),(603,1504253408134668358),(605,66524816007216),(607,100953275899619970961244239),(608,544986136809275417),(610,68727262109756),(611,1049459124130234482),(612,986406526230118514),(613,8670811987839701573747),(614,503677388511116232133760272788673823957036),(615,9003065053099081228402),(617,12765628834750780792858),(618,1062978718233084019),(619,59485386955572692686589590814037762092),(620,1139547609687883890),(621,1139547609419415666),(622,128107534688406),(626,9335174026812368273522),(628,8338910223695174844530),(629,6107562013),(632,21542699088),(636,35737819283481),(638,95667175825468),(639,1837662170402979919),(640,26391433527334),(643,972895730905047175),(644,1441187618644942865),(645,463901001410535438),(646,13208413748962376736809),(648,4362567736),(651,32989308600346),(652,1058467423098429554),(653,1441187618577784849),(654,13355929156955920621615),(657,12987624833859011608668),(659,68727262249052),(661,193530690732124),(662,2398346971951317434382),(663,108205650081569638412247110),(664,1558295504352665629),(667,6936818044912748806259),(670,129205234262155),(676,4021867631414115401768),(680,517946946456313882),(681,8389328925),(682,842273197621600371),(683,981902925864427635),(690,1139547609419292786),(691,950359589014364275),(692,837755298705506386),(693,579421832443650278667359617050),(695,106394770402113085169139856),(699,14020088505352482938909),(700,35737886384145),(701,70730646814484068185931814),(702,129361814882671981649944602),(703,8043748803866770071667),(705,66195625441946407068024947),(707,6936818045460759527558),(710,968376736503914610),(713,463901001343385614),(714,6937123884340047380452213776637977),(715,69823546729544850863652978),(716,481918149437284378),(717,118761685409906),(718,70729060313450380912541810),(719,837770147146031219),(720,517964540790104090),(721,6937153602761000305435512970862614),(722,15503327313),(723,1044962120431878259),(724,842273747041992818),(726,579422134970316159343226077299),(727,1187864),(728,4362534960),(729,10403078237),(730,130872972157190267312922638),(731,76473745587107379573063794),(732,1139547610090717298),(733,963876435344416907),(735,1139547610493419634),(743,1121515067424546930),(744,968376736504135827),(746,1441187618846343197),(747,463919145969901590),(755,896319142465953906),(756,27808651491857247890653213),(757,8120893520),(758,91277847448039477437923375),(759,563009333223759931),(760,7896075761092323041419),(761,1035949424760234190),(762,193522167414871),(763,213856219643910),(764,986372986695770134),(765,7505070978810781986970028349177906),(766,213308745809960),(767,224853617901608),(768,3449143),(769,842273745968218226),(770,6936818045460558168178),(771,3547451),(772,6899902032168378056819),(773,981904029939548275),(774,63779392602162),(775,1441290429693173816),(776,981897978934591576),(777,9335174016363585175666),(778,3186971),(780,3514653),(782,981890282352779328),(784,222656742391880),(787,3350835),(788,481917599077490714),(789,544999332492271641),(790,3800385095994014294027),(792,16913219672),(793,95667175825464),(794,3547439),(795,1139547610359202005),(796,118209782169742),(797,842273747645841542),(798,8389353560),(799,76473745668173272511332504),(800,986407080079573106),(801,5906227217),(802,986406525491798130),(803,105565599793213),(804,3547447),(805,9335174024062582718578),(806,12415672380),(807,1121523864993980569),(814,14698111110),(816,3547457),(819,11585118278274758623261),(820,105563585749051),(826,3481935),(827,3514703),(829,186372858675272),(830,3383639),(833,1121523313090437255),(834,3514711),(835,3383643),(837,3514715),(840,1581084),(842,3514721),(845,195164521971718),(846,3383655),(848,3449191),(849,3481959),(851,846779544618819726),(855,842269349062525062),(856,3416427),(860,12618090910408166268998),(865,7932942225992777425031),(867,3449203),(875,36573880323514957748928556),(877,193522435817501),(878,8633923006042299809964),(880,1053958323832209555),(887,960732746783178471124440047654),(888,9335043359741414219832),(896,968376736571383955),(908,136353804386393),(911,118761685672083),(913,136349643120727),(916,8120885328),(917,8486470650642897944723),(925,138553096110173),(927,3506368),(928,1499200),(929,12885655640),(931,8486488680436113793171),(945,118207567044691),(948,1695790),(950,846816881224440323224990384150),(961,1441220604597854264),(963,193522435842136),(970,963883580156223566),(972,126456051392551),(978,224306345377817),(990,264946674421302480245042307086),(994,118761685925959),(997,16644243545),(1005,113809789468811),(1008,869297544769192109),(1009,3099395317540793450536),(1011,1892430),(1012,100615380738099),(1015,14631010397),(1016,1049465171444301974),(1018,8634062628076712550547),(1023,109962371203209),(1026,139104596893867),(1027,2629947),(1028,3383607),(1032,4612095889978306289712),(1034,16644751449),(1036,3416379),(1039,3449175),(1042,129205167079563),(1043,1040432131183337622),(1044,139103053766856),(1045,96217603448967),(1046,3416445),(1048,1121496924475826326),(1050,1139516821147631770),(1051,11142869348500019470378),(1053,76473192009125538680750227),(1054,2892079),(1056,120409073827982),(1060,12550627462),(1062,102816082477195),(1063,113811198787734),(1074,9298212941231439749181),(1082,11437499272096421175334),(1084,8633918497494601515146),(1085,15436898479),(1089,136903694680169),(1095,10335928343),(1096,13208332681418425950255),(1097,1135026965750415424),(1099,139102985822269),(1103,13826007121),(1106,1139534962821079154),(1108,120409074057386),(1109,11437765008663691845682),(1110,13825605713),(1112,1139544860908855483),(1113,79169199677487),(1114,95667175825457),(1120,936862535503896711),(1122,118211594494102),(1123,120410617782426),(1124,120410952851598),(1125,968389382498336903),(1127,1116998273120706712),(1130,1121530463070650568),(1134,8486326530506415587462),(1135,1859759),(1136,8634062628076712738963),(1140,869297544030929050),(1141,139104060383445),(1142,1950091627960090650),(1143,9039899997201130422428),(1145,1139539913039519898),(1146,1558330689396105298),(1148,136905573990569),(1149,8154384215269987958920),(1153,1139513521673158810),(1155,68725584314442),(1156,139100771664029),(1158,120409141239986),(1161,1040449725517127830),(1162,102262299353139),(1165,7084369463005371957271),(1166,193522167308361),(1170,1139544861848600780),(1171,15089729414860783288337),(1172,8486430116046624153744),(1174,139100771729565),(1181,846779546229489707),(1182,103367400792108542871592982),(1185,1058466873409683661),(1188,986403780672577675),(1190,118761685901447),(1196,26297235985448724523532298),(1197,12282159242),(1200,1053937981860438159),(1203,981886983818403975),(1210,1040449725516931207),(1213,8486466157489234174016),(1217,120960977551547),(1225,1139547610627408053),(1229,1892398),(1230,972895730301067417),(1233,129207382007947),(1234,76473192009122789901680778),(1235,1139516821147566234),(1237,3357703773920434716701),(1243,846779546028187787),(1244,1558295503815794717),(1247,120410416005259),(1252,1666466566462398514),(1259,1121523315238314134),(1260,136903762043084),(1262,1040450275608289415),(1263,136903761952921),(1268,1139539913106481325),(1270,9335110971468977643707),(1280,130306826453197),(1282,120409141239978),(1283,8486470663288824971407),(1288,869297544769175725),(1291,1139544861915447469),(1294,1139516821147631786),(1300,7896026203352466571403),(1301,13355924648406880313355),(1303,121510397894811),(1304,1121523315305160857),(1305,1121530463137489065),(1307,11142887365091109683214),(1308,12618090910408166268950),(1311,1072111691360620170398830813226),(1314,1121523315305357481),(1319,8389263389),(1325,139100906021032),(1333,113809789468807),(1335,102816485294234),(1336,1139531114798727325),(1338,118211392782471),(1341,120406792102030),(1342,981904030141407378),(1351,1139531116342476954),(1354,9298023808193931870364),(1358,98416425255046),(1361,8486470663288824971398),(1374,120410684416142),(1376,9335151499467107565724),(1379,139102919409821),(1380,15705333967),(1382,963870386017198219),(1383,128658297176111),(1393,118207634620554),(1399,532370438769445160685260710023),(1401,102814606057614),(1406,995415378779332754),(1408,1139544861848338604),(1413,833262149740863630),(1415,1116978479696125980),(1416,1117012564556595289),(1423,118209245298823),(1424,968374537145409671),(1427,9799082127),(1439,1139547610761617589),(1454,8597218685024632193230),(1459,968376736503939206),(1460,1121514518809747640),(1462,119311374590104),(1463,175926223011896),(1468,120406858768467),(1469,13208386729564038815782),(1478,9187577528183787217046),(1480,828762948495360138),(1482,13355924648408021327914),(1487,842273747646120104),(1493,1058466323049701515),(1503,968375087236792467),(1506,11437499272096421175318),(1507,136901614297260),(1523,105562780344367),(1530,1441218405574606873),(1533,6863017558368784269427),(1541,921139219441970303187357696050),(1550,110025605586145804856688682),(1554,950361788171845811),(1559,68723839295536),(1565,1139547610627350707),(1573,11142189240628413808657),(1574,1135043460169924701),(1578,26901809584714484671643665),(1580,108202661326189092844003375),(1590,9187577548526832779416),(1596,7600923328665922953231),(1597,138548934615101),(1605,1612413468081176614),(1606,8634098644228005576842),(1608,13872496536164938293303),(1616,98967926169768),(1621,1139544861848379573),(1624,128655343083563),(1626,99517682008208),(1631,1116994972370542650),(1635,16912711773),(1640,1035911484024758359),(1645,69521167673662056447795350),(1655,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50c046813b05d1 0xfd422b82e6814b 0x1c2445682550416 0xa5409d81410e6e) (w 0x4060a187750522 0xacc08080670f25 0x1a3c0378271014a 0x50c046876506de)) (q (w 0x47c0504067816e 0x1d540a08a7b00ee 0x1c00280b700ce 0xc8c174406780de) (w 0x1d1c5df8827051e 0x124046806f06ea 0xfb43f140a5818e 0x40c25284a90402))) (q (q (w 0x46439b835d04aa 0x1bc3c287450646 0xdbc32c83d90d1e 0x19c390808d0eca) (w 0x2943c980490eea 0x46c45681028203 0x31c05287930202 0xdbc347806f0216)) (q (w 0x12fa052c0670e42 0x190c3c9810188a6 0x1c2445680a7005e 0x1e1409f813d0366) (w 0x42c08dc3890cee 0x1d94052806700de 0x2a3a08fc01d011a 0x9443dc840d16d2)))) (q (q (q (w 0x1edc4568643149e 0x1e14085828f053a 0x1d54033872100de 0x4aa092c709014a) (w 0x1e4c02788ad081a 0x4945e2802f111e 0x1d9403787850216 0x7404681270c02)) (q (w 0x1cdc052875500ce 0x2f9c27c411f823e 0x51408f41258eea 0x175408d8736823f) (w 0x1d5408f8775052e 0x19640338721014a 0x1d94037810b06de 0x6c200ec01d011a))) (q (q (w 0xc1c62a40678c2e 0x146c12482e70522 0x1964347850907e6 0x1fbc1b787090e8a) (w 0x740a0813b0e6e 0x1e4c3aa81430eea 0x1dc579864680df 0x140a0813b07e6)) (q (w 0xdbc32c8775000e 0x50409d81d6811b 0x7403780a5909e 0x74052406f816e) (w 0x50c04640a5816e 0x8843b2408d814a 0x1440298af30bee 0x142c2378601009e))))) (q (q (q (q (w 0x1e9c3cc838b024e 0x2dc040859b19de 0x1fba085c7550e8a 0x197c34a82490276) (w 0x114c23882b30a12 0x50438488b50216 0x1bc0528745011a 0x1be0a18775003a)) (q (w 0x39c23587010c8d 0x743f7877508a6 0x33bc062807a811b 0x1ee2046c005011a) (w 0xffc3b2808f01ca 0x90431d823517f6 0x1441882b9044a 0x23e00e879d000e))) (q (q (w 0x11ac17985870c8d 0x1dd40038005102a 0x15a2052c01d0fde 0x90431d845307fe) (w 0x1e4c0528831011e 0x1442788b5011a 0x50c3ba879d000e 0x1fbc39b8141016e)) (q (w 0x23600e806f0276 0x191c079822511d9 0x2240d680a10d32 0x234456807705ce) (w 0x50409c87370fde 0x140a1806f0276 0x2dc00e879d000e 0x13aa046c5b300df)))) (q (q (q (w 0xdbc174825500ce 0x50c3ba86470e86 0x3dc3b28737011a 0x1403780ed1092) (w 0x1422033c01d0f3a 0x13c43c1406f852e 0x4fc0ea408d893a 0x9ec14b80db0eea)) (q (w 0x1d142af879910ea 0x1a3c11680670e42 0x1d5406c864906de 0x16d2047c563003a) (w 0x18e4027806b116a 0x1446e809701b2 0x157c3a280490eea 0xd9a047c08f0ac6))) (q (q (w 0x6a405640a18ab6 0xa4c2c9827b0346 0x22ac02787990536 0x25c42781390e8a) (w 0x19c3908081044a 0x36432487550f4e 0x23c16b89130142 0x1edc12584288103)) (q (w 0x20410885850c56 0x166c22980670e42 0x23c16b80a10eaa 0x89a040c01d0f3a) (w 0x17b402880530406 0x1c242ad87af146e 0xa5c14d8775028a 0xb4c3cc827904f6)))))) (q (q (q (q (q (w 0x1da405882710f4e 0x18d43c980670e42 0x14604080d90c92 0x3cc2ea87e9091d) (w 0x196416987370c8e 0x14e024877506de 0x4e445a804f0b69 0x1d1402980f7027a)) (q (w 0x1d5402487750ac6 0x743ce80d900a2 0x14e14b85d480a3 0x1da2028c55f00a1) (w 0x1cdc09e870900de 0x19640b3872100a6 0x144063875506de 0x9440ea405380ce))) (q (q (w 0x1a3c033805300df 0x7402880c906de 0xf6449380e880a3 0x1c243ba84f90a36) (w 0xdbc32c813d027e 0x743ce80670e42 0xb42029c0510f0a 0xcba040c42f08f2)) (q (w 0x1443c28067027a 0x22b408083f4811f 0xe2433b808f027a 0x3dc0298755018e) (w 0x14c2028c0510f0a 0x1e7403781d50ec6 0x9441a440538e6e 0x1a3c3458052811f)))) (q (q (q (w 0x23c064836f0712 0x19c00e80510e6e 0xc0c18387e280a3 0x3ac230846507d6) (w 0x1dd419c845d0232 0x4f40a287370fde 0x1c002878500ee 0x4e400e80670e42)) (q (w 0x9c3a280c90212 0x21e2029c0510eca 0x754229855b0e3e 0x14c0358125027e) (w 0x1c84003836f0d1e 0x42409c801d00ce 0x1d9401387450192 0x24ec0f8405380a2))) (q (q (w 0x364288863505e6 0x17443a0828f02b2 0x14c3aa823d0e02 0x9c09c8745009e) (w 0x1443b281090192 0x1ee449687ee80a7 0x8f4047c63d0672 0x1443b2801d0f3a)) (q (w 0x25e033805304a2 0xbc1718219011d 0x14c3c98251012e 0x743ce8007000a) (w 0x146028876500ce 0x15743a2820109ad 0x11cc2db80ef09be 0xa5c148872108e2))))) (q (q (q (q (w 0x145423487a70eaa 0x2dbc14785c30322 0x1a6434786610d3a 0x23e43ba846b0492) (w 0xc7452d83130fde 0x14e12585ab05e6 0x1ee4029821309b1 0x1312029c63d08f6)) (q (w 0x16143dc834105e6 0x19e47c85650586 0x57c13a823104f1 0xc34348408f8fc6) (w 0x15143d28627011e 0x1243aa84c50a4e 0x364324846508c2 0x62c26e408f893a))) (q (q (w 0x30446a85c1044a 0x78c3dc808f0b0a 0x192413b87af09ce 0x1d5416987a701b2) (w 0x1c8414781c90092 0x2844162805304a2 0x156412c8784811f 0x11ec04785610abe)) (q (w 0x23c0338156811f 0x114c02940678b9e 0x8c128406780ce 0xcf465082ed0286) (w 0x65c0ab87e105b2 0xcfc2e285cf0b92 0x8e033805308a6 0x1e6406c864904f1)))) (q (q (q (w 0x9c033c7550e8a 0x25e3aa8297011f 0x304307824b00b1 0x1c2411284df027a) (w 0x1e642bc827509ea 0x113c1a680270e8a 0x1e9c14b8097014e 0x19241b786590eaa)) (q (w 0x25e09386a101b2 0x4fc3f780230a55 0x1a5406b80a58f3a 0x2b604b87750712) (w 0x2b432080a7011d 0x2d740d780a4811f 0xa3c14e87b70b92 0x1a5404b8775011e))) (q (q (w 0x23e06b87550712 0x13ec3f082d90895 0x29142e485c502ae 0xa5c3db87750b9e) (w 0x96204bc28f053a 0x9c29e82ed090e 0x227c25f40ad9092 0xe241a88677014e)) (q (w 0x25c0ad87851092 0x2b204bc0490eaa 0x2b612180090626 0x35e22985530f71) (w 0x25c06b80ad0fcd 0x4fc39b81430e42 0xbc204bc003044a 0x1eda056c113090e))))))) (q (q (q (q (q (q (w 0x1d54033829d0046 0x22b418040d78092 0x1e743dc855f028a 0x212404b80ad106a) (w 0x1e7204bc0510012 0x130a056c02701ae 0x231c4d383a70be6 0x6bc24389490922)) (q (w 0x243908097015a 0x14409f8849017e 0x44c2644097814e 0x8c3f78314815b) (w 0x2b43ce813f0286 0x1a540524097812e 0x2960a181110712 0x33c53a80630c21))) (q (q (w 0x29401187cb027e 0x8e0a180970f3a 0x29401180cf0991 0x19140fa4023812e) (w 0x54416485c6812f 0x16fc2cb8a95086a 0x13043db806713b2 0x1c84179812d052e)) (q (w 0x2fc4548a0514de 0x231c0118775004e 0x125c05680a7098e 0x16a43aa81af0922) (w 0x44c00e8009090e 0xda40474097812e 0x14841d0408f8bce 0xe043dc849d120e)))) (q (q (q (w 0x342d580530c96 0x13d4279855b0f5e 0x1d1441686a10f32 0x158c1d98385024e) (w 0xd7c0a387a70696 0x1e743ba83d302b6 0x2961a68023012e 0x1fbc056c13d1159)) (q (w 0x15643d7838d03ce 0xd3404b879d06e6 0xfe412f80a50f0a 0xe3206bc44d089e) (w 0xbcc3d789b70fde 0x19841e8817f0e8a 0x1ec06c875500b2 0x1e143ce87750f6e))) (q (q (w 0x150411b85c081b7 0x1ebc1d081bd0a86 0xe3441683910726 0x16ac1fc8385120e) (w 0x14c11587b9093a 0xddc1b1838701b6 0x8c3ce800901ae 0x97c052802b0f0a)) (q (w 0x113c22683f905ae 0x41418040d7812e 0x25c3ce864b0f72 0x214378863081b7) (w 0xacc0bf87af072e 0x19dc34580db0f6e 0xd9404787210712 0xac06b81610bce))))) (q (q (q (q (w 0xfe412f80a50f0a 0x1dd4227844d069a 0x21601180970f3a 0x17ac1a4825b1159) (w 0x21422980530f6e 0x1da2047c0970f3a 0x51c3ba855f001a 0x114c029808f07a6)) (q (w 0x8c04b879d010a 0xa141a68c8a801b 0x9ec23882250896 0xacc30086a10e42) (w 0x19c3cc8127052e 0x1dd43d385630e8a 0x3402280a70046 0x157c1e981470eaa))) (q (q (w 0xd1c05f872080a7 0x25c3ce80230eea 0x1d143aa800d014e 0x3440298785004e) (w 0x124203400d801a 0x14e2c1819c8047 0x2bba042c0490be1 0x11424a408f804e)) (q (w 0x25e1d3810f137e 0x296273822312e9 0x144206bc38f16f5 0x28409940db85e6) (w 0xe6c51540a1818e 0x1a8c36384cc81cb 0x49c2d884e105ee 0x12ec61781490716)))) (q (q (q (w 0x2de412440e98f5e 0x197c33e8695087a 0x15943f840ef8cb2 0x3b424240f78b7e) (w 0xc2c0cd81488203 0x1c8420181c68217 0x46e48a87548227 0x47e13482610421)) (q (w 0x1142092c1630f4d 0xd2a095c44f0c16 0x264123412f918a 0x4ce238822a8133) (w 0x11320afc54d06b5 0x45a0b0c40d0192 0x144c414411786aa 0x3aa0b2c22b0b7e))) (q (q (w 0x89404f416785f6 0x58c62c827b013f 0x1d3c1e2875082f7 0x19ec04341918e96) (w 0x19d425b84a307da 0xe2c19c83f5103e 0xb8c2d14087824e 0x64409380b1103e)) (q (w 0x64600e80088163 0x20641b78659006d 0x15342454037870a 0x9320cbc47513be) (w 0x1a6c271419b8402 0xfac25382e6833b 0x6963d284fe8347 0x6a60d1829f0bfe)))))) (q (q (q (q (q (w 0x66a0d6c5f50f6d 0x1ee46588c2f05f6 0x17a20d9c0d90eca 0x30720ddc49f05f2) (w 0x1af436a8c0b05aa 0x1b1c17a82f70bfe 0x74c29441c7824e 0x60406b41a7834e)) (q (w 0x14442d881c7030e 0x188435d40d789c2 0x61e17d852c8303 0x8aa099c02b0265) (w 0xa2a0e8c15f13b2 0x16e415b8169088a 0x5da0b4c22b0552 0x21ec2dc417788da))) (q (q (w 0xf045ae85c083a7 0x13320f1c1af0496 0x79627080d7034e 0x3a201bc0370f65) (w 0x28042ee41e583ca 0x15c42c283f9124a 0x1e1c3ce41e78ada 0x7f6238864083eb)) (q (w 0x8a406e847d05b9 0x117206ec0d90c0e 0x102a082c315020a 0xeac1ef4203915a) (w 0x1ee2108c007021e 0x6b4626845903ea 0x2d40bd84408427 0x316431680b3033a)))) (q (q (q (w 0x192428f816306aa 0x5ee09386a101b2 0x21a0ceccbf042d 0x116c14140878c7a) (w 0x199c3ce42158f26 0x1cdc3b2822d0f72 0x15da10bc0d90c0e 0x33c46542218956)) (q (w 0x15c4028800907f2 0x1ebc2af87a709c2 0x8b404b81270d8e 0x652111c55b0eca) (w 0x24942c2856d09c2 0x10c38c8339092e 0x1ebc3b2822d0446 0x156c09386c70286))) (q (q (w 0x27640b08008832b 0x3b41608a750447 0x89e04b876904fa 0x161419c84971249) (w 0x1e9c270856d04a2 0x8b411380430abe 0x50c3d781950eca 0x10e2ad81270d8e)) (q (w 0x2c3c079827d0ed1 0x1e9a0cac19d1622 0x23542c2856d09c2 0x49c36383cb02b6) (w 0x6543b2822d042a 0x1a5402181d508a6 0x50c2ad87af0712 0x114c4a64043827e))))) (q (q (q (q (w 0x1cdc3dc80090aa6 0x154a0adc09700a2 0x65639b87b904a2 0x50c021821702b6) (w 0x1f2c1fa4043827e 0x161431f415b915a 0x2b8c22683f90c1a 0x268c0a1804902c2)) (q (w 0x8b4229849704a2 0x11741fa815b0eca 0x10c0a18145115a 0x22b409f845d0fde) (w 0x11720b0c043028a 0x22b409f8161198e 0x5e20b0c043028a 0x15843a2827d023a))) (q (q (w 0x1dfc0f384e10f02 0x1d74396822d09d6 0x49c36387af027e 0x22b40b0845d092e) (w 0x124a08ec043028a 0x3c1c885250202 0x12a423283430cda 0x138466887330e3a)) (q (w 0x1b1c1c4867703ce 0x8b42108497024e 0x5e444b8000801f 0x8b42b087450356) (w 0x4743b287ef001e 0xfd43d7813f0286 0x22b40b0845d092e 0x11746638043028a)))) (q (q (q (w 0x10c0a288ad027e 0x50c0a2815a8003 0x80c1ad400f8ab6 0x3c15184ad028a) (w 0x4024855b0ab2 0x1ee43e58552801f 0x107439d40438e6e 0x9b422e8453092e)) (q (w 0x4fc2ad88ad026a 0x40078143028a 0x914057862a801f 0x14439087cb0f6e) (w 0x139c0008049029e 0x4fc0218143001e 0x157c0ad40438286 0x10e0218143028a))) (q (q (w 0x2be2178c250b71 0x22b427b818f0b7d 0x2bc273855f028a 0x10c0078049029e) (w 0x24c3ce40438002 0x1ee42a980df04a2 0x50c09f87650e6e 0xdbc34586070dc6)) (q (w 0x124273838901b2 0x1ee42d28a4e81bf 0x37c0a2813f0e6e 0x3c3d780010086) (w 0x1c9410387a28003 0x4d40a68794801f 0x2c3c321872c8087 0x12ac29140df8df2)))))))) (q (q (q (q (q (q (q (w 0x37e09a80df08ce 0x1d12080c4031121 0x7a403b407180e2 0x4760f481c280ef) (w 0x1d120a6c1730e89 0x1a43a2406d80da 0x53e0fd874480d3 0x1d120adc1e9043d)) (q (w 0x7a4370416191be 0x63e0f483e082e7 0x1d120cec1e911b9 0x7a44d241c38812) (w 0x7ee0f4840e83cf 0x1d12047c08f0e89 0x2c843a242039616 0x8565c88744840f))) (q (q (w 0x133a10bcb8d0e89 0x7a465a421f83d2 0x8c60f48960844f 0x1caa11ac1e90549) (w 0x7a4083423783d2 0x2460488744820f 0x1d1211cc84d0e89 0x7a443c423d8542)) (q (w 0x91e0f4859c848b 0x24a20bec17d0e89 0x7a441d425983d2 0x9860f486dc84bf) (w 0x2382044c0890e89 0x7a410e426b83d2 0x9d64158744843b 0x13f213bc1e90561)))) (q (q (q (w 0x7a40e5427d83d2 0xa0e0f486328397 0x1d12145cb1f0e89 0x7a416742098412) (w 0xa6e35787448527 0x1d120cfc19f0e89 0x9c3a240ff81fe 0x2160428744804f)) (q (w 0x1d1214ec5550e89 0x7a4033407580ea 0x5de0f4817680cf 0x1d120b4c1690e89) (w 0xa43a241d383a6 0x600080b88053 0x9c40bf40b98eea 0xba20bfc55b0172))) (q (q (w 0x40f4c283027a 0x27245ae42998532 0x184a14fc5c90b8a 0xaa150c325064e) (w 0x57a0e8c1d103c6 0xa8615089df0972 0x17da14fc471053d 0xa7c3c980b3016a)) (q (w 0x18b414782970e42 0x46c43a827b0dde 0x1e9c3b287990f0a 0x192431a82710172) (w 0x2ce09386c701b2 0x7443c981010f4d 0x156c05982a309be 0x2a409386a104e2))))) (q (q (q (q (w 0x58c21940b382fe 0x88424e80f4816b 0x18542a480830bde 0x154410082050522) (w 0x1bbc13d81a30c5a 0x1e1417d8c2f0f06 0x1dd43dc87a70f32 0x1b8c31a86490ab6)) (q (w 0x36411686590d1e 0x4054876506de 0x3d6059851f04e2 0x5ec3c980bf03f9) (w 0x59c3d387850e42 0x2cc2ad87b90172 0x5fc054876501ea 0x12742a485ee81eb))) (q (q (w 0x80410282910346 0x30bc3c187850f3a 0x3d42ad87750f72 0xdbc32c868f0eca) (w 0x2cc28f80010152 0x69c3f140b38ab2 0x1e142868589123a 0x4141da87b701d2)) (q (w 0x1ac4350836f0d1e 0x15b42b8841f070a 0x49c36387a709c2 0x1e9a07ac7af045a) (w 0xe1435886a103ca 0x16ac3d781270d8e 0x17343b4877501ea 0x3d63b280b30002)))) (q (q (q (w 0x17dc27f837d00a9 0x107c04587e3041e 0xa4414a85fd0bfe 0x15c42b680e50aa2) (w 0xbec3c181a70346 0x1ee4074878509c2 0xdbc34786590f4e 0xe1435883890cee)) (q (w 0x1dd401b81270d8e 0x3d4000822d0ed2 0x1e9a01bc7650166 0x2cc3d74055813a) (w 0x17b419888748117 0x1e9c116817902c6 0x43b287750116 0xdc06c86490c6a))) (q (q (w 0x93a045c99b006f 0x1cdc2af87851896 0x1ebc0d5817905f2 0x2e411680d90c6a) (w 0x1d94059808b006e 0x10bc61d80ae806f 0x22e01b80b304e2 0x8343f1409d82c2)) (q (w 0x126c24c8709123a 0x41409e879d0f0a 0x139c01b80930ed2 0x9c415982e90d1e) (w 0xf4417a84bb039e 0x2cc1b786590f6e 0x24e00087750eca 0xdec1dc84270dad)))))) (q (q (q (q (q (w 0x20542fa80731922 0x73c17a80930f26 0x1edc15984bb07a2 0x1d9413887a70eea) (w 0xdbc36c868f0cb2 0xa643db40738002 0x1ce00080730eea 0x1dd415981e91335)) (q (w 0x1ce039800104e2 0x2b240454093813a 0x1d0a04ec0b300e6 0xd6c0b2849708a6) (w 0x14745ca85430f3a 0x1ac43d78cb10f0a 0x1d94000809d070a 0x22c27384df006e))) (q (q (w 0xde059809300e6 0x108c3f140738f72 0xbfc105837d07e2 0x331c3848553149e) (w 0x1b8c09d81410e6e 0xa541488c2f05f6 0x1c841b786590f06 0xdc05c807302ce)) (q (w 0x11407b40378eca 0x22e01b875480e7 0xabc460409380f6 0x5c2cf8453091a) (w 0x33453580d30a0e 0xd4c0c083ba802f 0x1e9c02a81b907b6 0x6ac16d82fb05ee)))) (q (q (q (w 0x17d439483b90eca 0x156c3d780170f26 0x36430383890d2a 0x3b43b481270d42) (w 0x2e404580cd14d6 0x18a200bc7b70126 0x2760ce80ed044a 0x4e2057c0d10c72)) (q (w 0x1ac0ed409d813a 0x2294168406b809e 0x1cdc0d9816d0276 0x89417c828d0512) (w 0x43b286290b32 0x3343d784e7006e 0x24c0668a6b01da 0x156c3b480170172))) (q (q (w 0x6c412440178116 0x175424f80f309d6 0x1a5430c82f904aa 0x24e1b786590712) (w 0x15f2059c24d0d31 0x157c00b40e58d16 0x3a60cd8698802f 0x18207ac3c90c6d)) (q (w 0x11407b81370246 0x18600a85b901ea 0x40653e8afd0455 0x2412082cd03c1) (w 0x16da082c015012e 0x1db207ac10501ea 0x2438a809708b6 0x1e4c05380c7017a))))) (q (q (q (q (w 0x1dcc03580af013a 0xe2434280150002 0x5c3b480d90c6a 0x5404b8190820b) (w 0x28fa08dc0170116 0x37414781c70642 0x99c06b8183076e 0x32c43d780550372)) (q (w 0x41408d87a70f3a 0x49c1c286a10d62 0x22c3b485ab01b2 0x173400b87650ab6) (w 0x35e137879c80ab 0x31c05e8009012e 0x1ebc03580af013a 0x1da400080d90c6a))) (q (q (w 0x1d942ad808b002a 0x52a02ac055002e 0x1f6c030847101f2 0x8d4068800901ee) (w 0x543b4800101ea 0x6cc05c4017802e 0x22c00b8769006e 0x157c02a855b09ce)) (q (w 0x1562898176802f 0x3443a3865d033d 0x3441f2814d0242 0x175a014c0170052) (w 0x18605380bd04a2 0x1ebc20b815907ca 0x1e143d384030152 0x1440148793002e)))) (q (q (q (w 0x22014c99b0116 0x2a3c249840d0082 0x16d40cc40419052 0x2765fa85ae80d7) (w 0x3f42f58669115a 0x18e4227812b08a6 0x1dd403d81fb003e 0xdbc32c87b70002)) (q (w 0xf943b280170052 0x2be04580d100a2 0x13c5938be70b69 0x24c39b40b981a2) (w 0x18e432e80f90f3a 0x2bc1df80090172 0x1d9400087750116 0x2be01480d900a2))) (q (q (w 0x5043348bf50e41 0x22b4063c775027a 0x196405787930e52 0x1d9400087b706de) (w 0x8043f140af802e 0x1cdc1f68149094a 0xfd419c83b30cd2 0x4ac22989d901fa)) (q (w 0x196408c83d9089e 0xdbc390801f0c72 0xa4062818f03f6 0x1e143b280010eea) (w 0x14406883e5002e 0x1ee200fc08b015e 0x2c9c0208be7030e 0x1dd432e8639009e))))))) (q (q (q (q (q (q (w 0x10602887650002 0x15f403f869502d5 0x19a43f780ed0072 0x22cc593813d0c72) (w 0x344028877503fe 0x22b40c9806a8073 0x11941ac406b8f0a 0x15f44d5805b0d16)) (q (w 0x1cdc3f780ed0a5a 0x2c9c09e86390cd2 0x1c843ff803900d6 0x4ac1a681f30c9e) (w 0x275c00480410f3a 0xf940ac801f077e 0x43ba802901a2 0x5c3c280510eca))) (q (q (w 0x123a00fc08b015e 0x19a40768329013e 0x4f403184f504a2 0xf940c781590282) (w 0x100c0e0870900c2 0x1e1402887650f4e 0x439f86850cee 0x5c3c981270d42)) (q (w 0x12a425287e28073 0xd741a782010452 0x29c0a48179030a 0x19a439b82e90282) (w 0x1c2402f813d0272 0x43c3d78cb11896 0x1e1400087750422 0x18d43b2836f0d1e)))) (q (q (q (w 0x2400b879301b2 0xa400f8039077e 0x9f2020c0510116 0x1cdc09e813b0066) (w 0xe4020879d0126 0x1dd43b28785003e 0x5c01480010116 0xb440e28202803f)) (q (w 0x8540ee808f119e 0x1c414580a9040e 0x4050807b0006 0x139c0b440299336) (w 0x81a019c0a903f2 0x2a8c20980a9014a 0x24201cc1af19b6 0x2a8c00483f911ea))) (q (q (w 0x201c5b7404181a2 0x12d4244823c80b7 0x85c15c82b70552 0x31b4154406b8496) (w 0x2f413f808b855a 0x30404d810100d6 0x92c0fc81d309ce 0x125c235406b8152)) (q (w 0x3f427389430632 0x336c209812f08a6 0x78c0d786410992 0x5c05180d10002) (w 0x2460e88ace811f 0x6bc26489750cb9 0x1984063409381a2 0x1e4c39480d9115a))))) (q (q (q (q (w 0x5c00087b70052 0xdc3aa8765003e 0x1a1c00180408053 0xb9c147868f042a) (w 0x26e2020c49d011a 0x18e439b80ed01ca 0x1044568069027a 0xcc1cb87b905f6)) (q (w 0x34401c802b0f3a 0x14ba015c78500a2 0x1e0c0d182b90312 0x1984347825108aa) (w 0xdbc3dc80870d46 0x100c030838b01b2 0x1e9c015879300d6 0x1e143b280010eea))) (q (q (w 0xa400f80370eaa 0x266c05487af002e 0x2f9c0c985b48053 0x43ba8661018e) (w 0x1d5406680170eca 0x1ec06c802b806e 0x1edc01480370eaa 0x2f9c0c987bc8067)) (q (w 0x6ec39b813d115a 0x1e743d78cb1072e 0xdc3aa80930ab2 0x1e143b280010eea) (w 0x43c3f74039802e 0x2402f813d0272 0x36419c88ad0056 0x1edc00b80510e52)))) (q (q (q (w 0xcc01c88150f26 0xba2015c01f0052 0x1c841538729015a 0xe43c9802b017a) (w 0x1dd400f87b70066 0xa401b87550002 0x23ec4a1402b802e 0x4bc0ff88b30026)) (q (w 0x23c2288aa3140e 0xa40008775035e 0x28c01b875501a2 0x4e00b802b003e) (w 0x5c4568be71021 0xa43b280010eea 0x2a8c34581f68067 0x18e407989670afa))) (q (q (w 0xcc09e8b270e6e 0x344028879d093a 0xac04887b905f6 0x7c01480370eaa) (w 0x43ba8765002e 0x336c27384128067 0x34401981af0026 0xdc3aa801f002e)) (q (w 0x43c19940138056 0x524055822e8067 0xf642eb8517091e 0x94407686690232) (w 0x504031813d0e42 0x1d940008775003e 0x1d543c287a700c2 0x1c2406c8661006e)))))) (q (q (q (q (q (w 0xa41c586750382 0x10600b80130f26 0xcc035c14100dd 0x1c240208009027a) (w 0xdbc33a868f0382 0x4c3c980610716 0x1d543c280510f4e 0x4e00b8029006e)) (q (w 0x2f9c0c985b501b1 0xdc3aa80010eea 0xb6a020c029002e 0xa3c076866900b6) (w 0x241958063027a 0x1dd42ac8cb10066 0x1d5402887650002 0x1040098029006e))) (q (q (w 0xe5c0dd825a8067 0x1e742ac87af1962 0x43ba80410066 0xa400b87850eca) (w 0x72405940338026 0xa0424b815706ba 0x28cc5b68513124a 0x1dd412581650876)) (q (w 0x32c405e87650002 0xac00980390ab2 0x24087801f0052 0xdc3aa8033019a) (w 0x3a436d402b80a2 0x1cdc01587b9077a 0x1d9400087750cd2 0x156465880bd04a2)))) (q (q (q (w 0x1d5400980390066 0xae014801f006e 0x1c24081883d1895 0x6ea020c785115a) (w 0x1cdc015879d072e 0x1ebc6588041027a 0xcc05e87210ab2 0xa400980390f26)) (q (w 0x1d543ba87650f0a 0x7c00b80370002 0x4e0d181a48003 0x1c5c38d893d0e39) (w 0x7e08085b8802f 0xbc40e18567075d 0x2014c00114de 0xc3c000402b83d6))) (q (q (w 0xde18b80008067 0x201cc1b70001 0x8640004041837a 0x18608a800080b7) (w 0x2043c1110001 0x3ec000408d821a 0x2460848000811f 0x2049c2ed0001)) (q (w 0xbac000409b85de 0x28618e8000813f 0x2051c2f10001 0xc4c00040a5847e) (w 0x2b612180008157 0x2057c1b50001 0x212400040b38636 0x31e19d80008183))))) (q (q (q (q (w 0x206ec3610001 0x27b400040e582e6 0x3ce4f4800081d3 0x2011c0230001) (w 0x79c00040f5934e 0x3e6579800081ef 0x207dc41b0001 0x2cfc00040fd91d2)) (q (w 0x40e53880008203 0x2082cb9f0001 0x2d9c00041099756 0x43e22f8000821b) (w 0x2088c4690001 0x12cc00041158906 0x46e50e80008233 0x2090c21f0001))) (q (q (w 0x41c0004123846e 0x4be11c8000820f 0x209bc2450001 0x17440004149848e) (w 0x58629b8000829b 0x20b3c8250001 0x1fd400041699162 0x5ce4c1800082d7)) (q (w 0x20bbc6c30001 0x574000417984be 0x5ee484800082bb 0x20bfc2610001) (w 0x9ac00040898112 0x60e26580008303 0x20c2c53d0001 0x296c0004147828e)))) (q (q (q (w 0x6261438000830f 0x2026c04d0001 0x180c000418f8d4e 0x66630280008323) (w 0x20cdc6090001 0x2434000419d925a 0x68e13b8000833f 0x20d2c5e70001)) (q (w 0x72c000405d80ba 0x6ae41a8000834f 0x2025c04b0001 0x8400040118022) (w 0x6c62c680008043 0x20d9ca6f0001 0x22a400041b5879e 0x14e0298000836f))) (q (q (w 0x20dcc2090001 0xa6c00041bb8526 0x3fe07f8000837b 0x203ec07d0001) (w 0x2140004027804e 0x70614e8000810b 0x203ac0750001 0x6c00041c38c76)) (q (w 0x71612e80008037 0x20e3c8410001 0x73400041c99206 0x3600680008397) (w 0x6fa000c31f0001 0x2860508ac7096a 0x1dd43dc810b0e6d 0x113431b80988217))))))))) (q (q (q (q (q (q (q (q (w 0x1da400e85ac8133 0x9c05481c1010e 0x1e9c1e28784803b 0x1e4c3db84590f3a) (w 0x7600e8769004e 0x30a0dfc4590f6d 0x12440df83f90806 0x9c3c981ad092e)) (q (w 0xdbc40f868f010e 0x27a061c769024e 0x10fc112897b01b6 0x1c6421280a70316) (w 0x1e4c03882750272 0x36e01383890d0a 0xbcc2fa83d10c39 0x36c07f81b90f6e))) (q (q (w 0x1d4061801d0f26 0x1d541b7868f0cb2 0x44a00ec0270ed2 0x1a1422c86110282) (w 0x127c26940758712 0x1e843d887890e72 0x74076808f00ea 0x1e4c1c4868b0eaa)) (q (w 0x2a43b480c3004e 0x1d605b81bc803b 0xdbc34782130f25 0x22401380c3003a) (w 0xebc0a78abc803b 0x21c01481c1037a 0x5f2014c7690152 0x50c09d80e109b6)))) (q (q (q (w 0x6f406a8453036e 0x71c053816b0bf2 0x21c07f80270f26 0xb340de81b68187) (w 0x30c03683af00b6 0x2a4043801d0052 0x45c3ca40298ed2 0x30e3c984410bf2)) (q (w 0x30a050c0a10205 0xebc0e383f9014e 0xa4001807104ea 0x21c01387690152) (w 0x17ec45684468053 0x1440de40c3844a 0x36c06180a281b7 0x49c36383890cee))) (q (q (w 0x9c01487690152 0x1a609c8069009e 0x28a058c45b0161 0x29c54e801700ea) (w 0xe2434281c100d2 0x1e4c01487690162 0x1442744069804e 0x1d6013812f00b6)) (q (w 0x214036813b02f9 0x2dc0de84e900b6 0x254142405b804e 0xd402d80d5015a) (w 0x7403480ff00ea 0xa405484e7004e 0x5e0588016806b 0x29c00b801f01ad))))) (q (q (q (q (w 0x1403882750272 0x139c1c480350d0a 0x1e4c00e87690152 0x5a00ec029004e) (w 0x75a00bc0a70176 0x23c1b7868f00d6 0x9c014801d0ed2 0x684049401d8112)) (q (w 0xbcc04f402785e6 0x764cd801c8053 0xd602e81b302ad 0xd0202dc4530f89) (w 0x994655405d857a 0x7b2034c1550376 0x172036c38b08de 0x13c03640338066))) (q (q (w 0xeac02084d480bb 0xadc0b7818880e3 0x153c1d684d480eb 0x21600d803901e6) (w 0x18403885db0125 0x722030c0411346 0x141422840398072 0x1c606580e5029a)) (q (w 0x2260ba836d0b4d 0xc1201bc0371325 0x4c10082050352 0x28a009c6590d1e) (w 0x2561d78495008e 0x7404b81c3026d 0x3c41dc84308153 0x2c61ab89590732)))) (q (q (q (w 0x2de3c981c50445 0x66c004804702e5 0x21c0c081c51052 0xa407540c3803a) (w 0x1dd439087550476 0x156401b802980a2 0x4ac1b680c08197 0x32c06ac1310122)) (q (w 0x743c980550186 0x2202ac5590436 0x21c0d185ad038a 0xdb409540c3803a) (w 0x30c3c980710012 0x7403a815d12b6 0x50402a40db8ab2 0x18405b405581b6))) (q (q (w 0x22030c08711e6 0x2de0c1805104ae 0x33c04c845303a9 0x36e1c486950182) (w 0x1e4c5678061016e 0x18609e8055003a 0x6c2de80b3142d 0x4340e381770132)) (q (w 0x48c0688b270c72 0x1540308acf0f26 0xfc01a4055803a 0x11c409c8a3100ee) (w 0x15400e80cb017e 0x8ec07b40358f26 0xd401fc003000a 0xd62ac8037003a)))))) (q (q (q (q (q (w 0x1e4c01a808701a9 0x24341814a806b 0x5742ac801d02f2 0x944ee406180ea) (w 0x1e4c03880090112 0x156401a807502ba 0x1440cd4025803a 0xd404380da806b)) (q (w 0x1e4c02b81a102f6 0x155c004403597ce 0x52c0bd80a10082 0x2b3c12c80c50c72) (w 0x23c0a54041803a 0xd43c980c50082 0x9600e8055004a 0xd60a0805f1451))) (q (q (w 0xfc02880418012 0x21c035403f803a 0x1a5421c813d007e 0x9f463c403f8712) (w 0x27c0d082f300da 0x1565f3823b0336 0x7403b8a9d0271 0x1c07b800500e3)) (q (w 0x1b2044c01d00aa 0x5840d080998326 0x21c2b5827d05e6 0xfc5f3808901da) (w 0x13403140a1803a 0x740bc80f70012 0x304341806e816f 0x10e409e80c3016e)))) (q (q (q (w 0x2de03a815d0ab2 0x1340d0805d0271 0x7403080f702f6 0x17603a815d0ab2) (w 0x2442b582e50655 0x2f9c02e80ed010e 0x28403a815d016e 0x156401b83890d2a)) (q (w 0x2202ec025003a 0x1d60c1806180a2 0x94414b80ef16dd 0x27c17987210eaa) (w 0x1dd420281010476 0x5040cd83df014e 0x10e403a800500c6 0x5c0314075804a))) (q (q (w 0x1441c486850012 0x174012818300ea 0x9401b803e802f 0xe2434a806a807f) (w 0x4f401f8017010e 0x52a00bc0250872 0x1dc004819d01f2 0x15a012c01d00e2)) (q (w 0x1401fc19b0342 0x9600e8183004a 0x17401280370111 0x9600e801717ce) (w 0x1d6043808f03ad 0x4e200bc017004a 0x960b3805f009a 0x9403080cd00c5))))) (q (q (q (q (w 0x7402e8017159e 0x21c04280c0804b 0x9f43ba4085811a 0x1840c282f30113) (w 0x6a050c01d159e 0x21401280a10072 0x7402e8017159e 0x6e14b8720802f)) (q (w 0x19843ba860f0eaa 0x4f400b814101b2 0xe60aa811c804b 0x17609b819b0476) (w 0x1dc00480c90271 0x4da042c183003a 0x262050c01d00e2 0x1c0cd81a117ce))) (q (q (w 0x1564012801d0142 0x66c01c80548133 0x156404c8003000a 0x652012c01d004a) (w 0x240a08257027a 0xe600b818300a2 0xe402acacf0039 0x9440fa4039804a)) (q (w 0x1a543428755001e 0x1c038400f8f26 0x15c0d0819b0146 0x7401c8be7004a) (w 0x145f3803e80af 0x74012803900ae 0x3b4047810a804b 0x9600b80250073)))) (q (q (q (w 0x18e43ba80510171 0xf7c037403f81b2 0x50402680a3008e 0x15e09e805f0272) (w 0x24c04f80af0209 0x2f9c3ba833705e6 0x19841c4869500ae 0x1dd202fc03f01b2)) (q (w 0x4e45f3804f0b6a 0x7ba038c0cd00c6 0x2f9c0c481590326 0x2402f8057056e) (w 0x18d41c48695007e 0x7401280d900a2 0x9400e80d900e2 0x157c00bc0170072))) (q (q (w 0xdc05f8028804b 0x222014c0170fb6 0x27c17980290082 0x156c00480370476) (w 0x224a014c017003a 0x25c2bd804500b6 0x240b187db0306 0x183a01cc7710e92)) (q (w 0x1e64280401b8036 0x1d5400d813d17ce 0x1f6c0d080bf00af 0x198400e80090336) (w 0x5c00e803901b2 0x2d201cc029004a 0x219427087551106 0x2b34071813b0466))))))) (q (q (q (q (q (q (w 0xa3c00487db0306 0x1dd4020827d0506 0x5c00e80290072 0x1652014c051004a) (w 0x1c5413c845b0bf2 0x19241c486851236 0x8ea01cc74901b2 0x1062ad8137006e)) (q (w 0x1dc43a481630071 0x19840cd81a100ae 0x2ec3c9804101b2 0xc0028a6b14ea) (w 0x5c00e80250052 0xa6067857e804b 0xe63b7861d0b41 0x21c014808f00d5))) (q (q (w 0x5c413987548083 0x20140d085850a02 0xa0c179817f02c2 0xe40208be704fa) (w 0x157c11d83890d2a 0x23c076855b006e 0x30401487930122 0x5c0128087003a)) (q (w 0x9404780ed0216 0x242af8122804b 0x5400e80d10fb6 0x1340ce806e8083) (w 0xe243ed8695017a 0x156c0bc80a90012 0x940208015003a 0x156c054404d802e)))) (q (q (q (w 0x1f6c1fb878680af 0x14400487b90f3a 0x15c02083890d2a 0x9400b804d002a) (w 0x5c01280150182 0x5e0a087ca802b 0x16c45f3820103be 0x13b415987b7123a)) (q (w 0x1a543ba80590f0a 0x541b786d90712 0x1dc07c4025803a 0x2322020c0070282) (w 0x157c033404d87c6 0x1f6c05380bf084a 0x9400a801d00c2 0x2f9c15985b080af))) (q (q (w 0x15c030803500b7 0xd600a801d0eea 0xe2434285f90ed9 0x1e74112819e80af) (w 0x15c1b582bb05e6 0x1e4c391842505c6 0x29ac53a80a70176 0x9600a8025006a)) (q (w 0x1e743f7800b00c9 0xd63c287b70012 0xe601c80290f25 0x1fbc14180170671) (w 0xd406080390566 0x234043808f0122 0x5400e802501da 0xbcc04e827c802f))))) (q (q (q (q (w 0x2406c80530cc2 0x5400e80510f6e 0x2c2012c775002e 0xf54231808307ae) (w 0xffc51c86b90932 0x1e4c40a81ad0e52 0x1a143458695007e 0x1e741c480310cee)) (q (w 0x1443c287b70012 0x5c00a801d004a 0x542af807a804b 0x1b2012c017004a) (w 0x2f9c027827d004e 0x33409c877500c6 0x9600b801d004a 0x1edc3ce87ef00c9))) (q (q (w 0x23c04380ed0f0a 0x23404880090016 0x42005c015004a 0x244004800b01a6) (w 0x5c012808d010e 0x460c180088017 0x7404b8a9d026d 0x1240a28084802b)) (q (w 0x4fc0a28042802f 0x2c012c7930042 0x740088041002e 0x6aa008c00b0092) (w 0x5e02480690476 0xc60ad803302ad 0x5141bf403388fe 0x240238173092e)))) (q (q (q (w 0xca011c00b0046 0x3f40184033815e 0x15ba018c47f0066 0x28401883890d2a) (w 0x7400b8023028a 0x8e00581430022 0x8e011801100a9 0x32409c814500ed)) (q (w 0x2c00e8023000e 0x1040c0800e800f 0x1c01083890046 0x2c024801d0022) (w 0x27640748134800f 0x8ea007c01908a6 0x6ac07d8341044e 0x37a008c0490156))) (q (q (w 0xe241fd8695001e 0xcd409f82570022 0x17406781390ab2 0x50c00e80050006) (w 0x160058049000e 0x4fc01088ad04d9 0x2c0a28143000a 0x16005814500ea)) (q (w 0x20dc0c740078ab6 0x2ac07a81a1002e 0x12400e80d90c6a 0x134004400f8016) (w 0x4653a8097002a 0x140422e80790e11 0x1cec0d0879903e2 0x36431a813f0336)))))) (q (q (q (q (q (w 0x2c0a28049003a 0x1c2af800f0022 0x302007c051000a 0x1400780870052) (w 0x1242dd87da801f 0x1c02e801c8023 0x1400780110092 0x1b6a002c0510016)) (q (w 0x1e8c398871b08b6 0x50c1b785a10d1e 0x3b4043808f0e76 0x3c0108793000a) (w 0x28bc04d40058016 0x177c01581150a6a 0x159411581870592 0x1e151824b09b6))) (q (q (w 0xff413c88090025 0x3e125808a8017 0x461b7801309f1 0x69a009c0050019) (w 0x6d42ac8bc712b6 0x140528167003a 0x21c4ad8190802b 0x4245714017800a)) (q (w 0x21c0d7807d0992 0x125401e81b68033 0xd6c0bd84bd010e 0x12b429d8b6d11d6) (w 0x139415180070a72 0x1ee414b800a800f 0x1d54390802f0f32 0x1e143c98775003a)))) (q (q (q (w 0x1400980070ab2 0x2e1a3879c800f 0x743ba855900b1 0x1a541ae4007800e) (w 0x24945b784970cbe 0x15945808b6d05e6 0x3c14782c902a2 0x143ba824b006e)) (q (w 0x1ee2003c0070026 0x1e143aa87210022 0x1e00e8775000e 0xbc00580870bf1) (w 0x1c643c287550e42 0x7400380130f26 0x193408840078eea 0x140ae816f0017))) (q (q (w 0x874016807e801f 0xcb41a283c702a6 0x43c273800f0986 0x98c096814b11de) (w 0xec179809502e6 0x31c0ec80470462 0x5c0db819f0006 0x2943ba801d010e)) (q (w 0x1792001c005000e 0x9a408f853515fa 0x5b416881cb030e 0x1ec06e8289020e) (w 0x1564009804b12b6 0x740b381b5002a 0xc0028007014a 0x32340c68080801f))))) (q (q (q (q (w 0x4dc06e82890122 0x29400e81b101a2 0x1ba008c005000e 0x3c008836f0d1e) (w 0x1400380a5033a 0x1a54037400f8006 0x23c147860f0cbe 0x1405281910512)) (q (w 0x1c001800f0026 0x140c005400f8eea 0x256c179816709ce 0x12c00780cd0332) (w 0x1c05287750026 0x156c001c003000a 0x2e2af8002800f 0x21c04b8a6b0011))) (q (q (w 0x3c006801e801f 0x92c2dc8121008a 0x3600284e7003a 0x2f9c13e80270a01) (w 0x6c047813d0f32 0x196400283d3028e 0xc3ba800d06de 0x1d54005801d000e)) (q (w 0xc00283d3028e 0x7400982fc800f 0x51c0058007084a 0xe002800307a6) (w 0xd9409882d908a1 0xd2c07a811b0012 0x5a42a6853304a6 0x146400085e3030a)))) (q (q (q (w 0x1400c80030156 0x156c0a283fa8003 0x1409f80190002 0x9400140018006) (w 0x92000c0010ab6 0x1e00180130abe 0x2e000801d159e 0x894053812504f5)) (q (w 0x25c0a4813714d6 0x1c0938601010e 0x14005801d0002 0xc009802101ae) (w 0x1d6422d85528003 0x1c4400980210f26 0x12409f80010e4e 0x153c23b40018006))) (q (q (w 0xc9c2b28613030e 0x65c001c001000a 0xa82003c001000a 0xaa2005c001000a) (w 0x92c4ef82c70962 0x4002803702ca 0x11c40398132801b 0x10bc2dc80ad003e)) (q (w 0x29aa007c001000a 0x277c2df40118176 0x7c23b84f7079a 0x55c09982bf0166) (w 0xdc16381210abe 0x400e800d0496 0x440a4400d800a 0x4ec16f4011812e)))))))) (q (q (q (w 0xdbc32c814117ce 0x400e8559001a 0x1dd40a0805a801b 0x7400680138002) (w 0x560a08000801b 0x1400e80870021 0x11ac3ba40118002 0x125c179814117ce)) (q (w 0x277c239815f1582 0x2c003800308a6 0x141258001003a 0x2b3c008800e8007) (w 0x3400e800309ce 0x1e09d80008007 0xe00e80030025 0x1dd413e800718f5))) (q (q (w 0xe00e80150006 0x1cec17985110251 0x12c27381b50232 0x5040ba80e7133a) (w 0xad40048157034a 0x21c0478091051e 0xa2415583d3011a 0x2f40a380dd0322)) (q (w 0x40028003014a 0xc0a180008007 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h48 h55 h56 h59 h61 h79 h80 h95 h112 h119 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1184,Z2080,Z3333⟩,⟨Z406,Z1375,(R Z2299 u61 61),Z3719⟩,⟨Z651,Z1510,(R u119 Z2632 119),Z3907⟩,⟨(R u18 Z971 18),(R u34 Z1813 34),(R Z2962 u123 123),Z4108⟩⟩,⟨⟨Z139,(R Z1232 u120 120),(R u34 Z2128 34),Z3493⟩,⟨(R Z507 u66 66),Z1407,Z2339,Z3787⟩,⟨(R Z695 u16 16),Z1541,Z2706,(R (R Z3936 u56 56) u120 120)⟩,⟨Z1023,Z1886,Z3004,Z4131⟩⟩,⟨⟨(R u65 Z233 65),Z1277,(R Z2196 u59 59),Z3574⟩,⟨Z546,Z1437,(R Z2379 u112 112),Z3830⟩,⟨(R u80 (R u79 Z808 79) 80),(R (R Z1654 u95 95) u128 128),(R Z2751 u125 125),Z4028⟩,⟨(R Z1071 u81 81),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128),(R Z1071 u81 81)⟩⟩,⟨⟨Z330,(R u82 Z1316 82),(R u48 Z2236 48),Z3619⟩,⟨(R u80 Z597 80),Z1479,Z2499,Z3868⟩,⟨Z934,Z1779,(R u127 (R u119 Z2850 119) 127),Z4055⟩,⟨(R u82 Z1115 82),(R u119 Z1987 119),(R (R Z3226 u125 125) u128 128),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1190,Z2096,Z3341⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),Z2309,Z3735⟩,⟨(R u79 Z656 79),Z1515,Z2647,(R (R Z3914 u56 56) u120 120)⟩,⟨(R u18 Z985 18),(R u98 Z1836 98),Z2969,Z4112⟩⟩,⟨⟨Z176,Z1242,(R u98 Z2145 98),Z3521⟩,⟨Z515,Z1421,(R u48 Z2344 48),Z3794⟩,⟨(R u80 Z709 80),Z1550,(R (R Z2722 u55 55) u61 61),Z3945⟩,⟨Z1037,Z1894,(R Z3017 u114 114),Z4155⟩⟩,⟨⟨Z244,(R Z1285 u81 81),Z2211,Z3579⟩,⟨(R u79 Z551 79),Z1441,(R u63 (R u48 Z2390 48) 63),Z3839⟩,⟨(R u80 Z820 80),(R u98 Z1739 98),(R (R Z2776 u50 50) u56 56),Z4035⟩,⟨Z1076,(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128),Z1076⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1329 82),Z2252,Z3639⟩,⟨Z611,(R (R Z1495 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3880⟩,⟨Z948,Z1790,Z2932,Z4064⟩,⟨Z1129,Z2011,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1210,Z2109,Z3434⟩,⟨(R u65 Z443 65),Z1395,(R (R Z2325 u111 111) u125 125),Z3759⟩,⟨(R u79 Z660 79),Z1528,(R (R Z2673 u50 50) u56 56),Z3923⟩,⟨(R u82 Z1000 82),Z1852,(R Z2989 u50 50),Z4119⟩⟩,⟨⟨Z194,(R Z1260 u17 17),(R u98 Z2157 98),Z3540⟩,⟨Z522,Z1426,Z2363,Z3803⟩,⟨(R u80 (R u79 Z751 79) 80),Z1617,(R u119 Z2729 119),Z3951⟩,⟨(R Z1046 u17 17),(R Z1903 u97 97),Z3091,Z4160⟩⟩,⟨⟨Z303,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3594⟩,⟨(R u79 Z557 79),Z1446,(R u48 Z2446 48),Z3847⟩,⟨(R u82 Z906 82),Z1752,Z2799,Z4044⟩,⟨(R u18 Z1088 18),(R u98 Z1950 98),(R Z3199 u61 61),(R u18 Z1088 18)⟩⟩,⟨⟨(R u79 Z343 79),Z1341,Z2259,Z3682⟩,⟨Z626,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨Z960,(R Z1794 u97 97),(R (R Z2938 u59 59) u61 61),Z4073⟩,⟨(R (R Z1155 u31 31) u55 55),(R u48 Z2026 48),(R u63 (R u48 Z3270 48) 63),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1222,(R Z2115 u97 97),Z3456⟩,⟨(R u65 Z450 65),Z1401,(R u48 Z2330 48),Z3764⟩,⟨Z671,Z1534,(R (R Z2694 u114 114) u120 120),Z3929⟩,⟨(R u82 Z1010 82),Z1867,Z2995,Z4127⟩⟩,⟨⟨(R u65 Z225 65),Z1267,Z2170,Z3553⟩,⟨Z541,Z1430,Z2375,Z3813⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z1631 u16 16) u31 31),(R u119 Z2738 119),Z3959⟩,⟨Z1063,(R u34 Z1916 34),(R Z3096 u59 59),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z316,(R u18 Z1305 18),(R u48 Z2229 48),Z3614⟩,⟨Z568,(R (R Z1470 u31 31) u61 61),(R u48 (R Z2459 u16 16) 48),Z3858⟩,⟨Z917,Z1765,(R u127 (R u119 Z2843 119) 127),Z4049⟩,⟨(R u82 Z1107 82),(R Z1979 u55 55),Z3222,(R u82 Z1107 82)⟩⟩,⟨⟨Z363,(R (R Z1366 u31 31) u59 59),(R Z2275 u112 112),Z3688⟩,⟨(R u79 Z646 79),Z1503,Z2623,Z3896⟩,⟨(R Z965 u81 81),(R u34 Z1800 34),Z2958,Z4077⟩,⟨(R u119 Z1168 119),Z2064,Z3318,(R u119 Z1168 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1185,Z2083,Z3335⟩,⟨(R u1 Z417 1),Z1381,(R Z2300 u61 61),Z3721⟩,⟨Z652,Z1512,(R u119 Z2633 119),Z3908⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z4109⟩⟩,⟨⟨Z159,(R Z1233 u120 120),(R u34 Z2131 34),Z3495⟩,⟨(R Z510 u66 66),Z1411,(R u48 Z2341 48),Z3789⟩,⟨(R u80 Z698 80),Z1542,Z2710,Z3938⟩,⟨Z1025,Z1887,(R Z3013 u114 114),Z4132⟩⟩,⟨⟨(R u65 Z237 65),Z1280,Z2198,Z3575⟩,⟨Z547,Z1438,(R Z2381 u112 112),Z3833⟩,⟨(R u80 (R u79 Z809 79) 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2753,Z4029⟩,⟨(R Z1072 u81 81),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128),(R Z1072 u81 81)⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1319 82),(R u48 Z2240 48),Z3620⟩,⟨(R u80 Z598 80),Z1481,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3873⟩,⟨Z935,Z1780,(R u127 (R u119 Z2852 119) 127),Z4060⟩,⟨(R u82 Z1120 82),Z1997,(R (R Z3227 u125 125) u128 128),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨Z88,Z1196,Z2102,Z3382⟩,⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),Z2311,Z3739⟩,⟨(R u79 Z657 79),Z1516,Z2655,Z3916⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),Z2972,Z4113⟩⟩,⟨⟨(R Z189 u66 66),Z1247,(R u98 Z2148 98),Z3536⟩,⟨Z516,Z1423,(R u48 Z2345 48),Z3799⟩,⟨(R u80 Z710 80),Z1551,(R (R Z2724 u55 55) u61 61),Z3946⟩,⟨Z1038,Z1898,Z3071,Z4156⟩⟩,⟨⟨Z289,(R Z1286 u81 81),(R (R Z2217 u111 111) u123 123),Z3589⟩,⟨Z554,Z1443,(R u63 Z2394 63),Z3840⟩,⟨(R (R u80 Z829 80) u112 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2779 u50 50) u56 56),Z4038⟩,⟨(R u18 Z1077 18),(R u98 Z1944 98),(R Z3123 u128 128),(R u18 Z1077 18)⟩⟩,⟨⟨(R u79 Z335 79),(R u82 Z1331 82),Z2253,Z3641⟩,⟨Z615,(R (R Z1496 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3881⟩,⟨Z949,Z1791,(R (R Z2933 u59 59) u61 61),Z4067⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2013 48),(R u63 Z3265 63),(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1211,(R Z2111 u97 97),Z3437⟩,⟨(R u65 Z446 65),Z1397,(R (R Z2326 u111 111) u125 125),Z3760⟩,⟨Z663,Z1530,Z2681,Z3924⟩,⟨(R u82 Z1007 82),Z1854,(R Z2991 u50 50),(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z205 1),Z1262,(R u98 Z2158 98),Z3542⟩,⟨Z528,Z1427,Z2364,Z3806⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z1628 u31 31),(R u119 Z2730 119),Z3955⟩,⟨Z1051,Z1905,(R Z3092 u59 59),Z4161⟩⟩,⟨⟨Z306,(R u18 Z1299 18),Z2223,Z3595⟩,⟨Z558,Z1447,(R u48 Z2456 48),Z3848⟩,⟨(R u82 Z907 82),Z1754,(R (R Z2800 u114 114) u120 120),Z4045⟩,⟨(R u18 Z1089 18),Z1958,(R Z3200 u61 61),(R u18 Z1089 18)⟩⟩,⟨⟨(R u79 Z344 79),Z1343,Z2265,Z3683⟩,⟨Z628,Z1500,(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨Z961,(R Z1795 u97 97),Z2946,Z4074⟩,⟨Z1156,Z2041,(R u63 Z3271 63),Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1225,(R Z2116 u97 97),Z3488⟩,⟨(R u65 Z452 65),Z1402,(R u48 Z2331 48),Z3774⟩,⟨Z679,Z1535,(R (R Z2696 u114 114) u120 120),Z3930⟩,⟨(R u82 Z1011 82),Z1868,Z2997,Z4128⟩⟩,⟨⟨(R u65 Z226 65),Z1268,(R Z2191 u59 59),Z3561⟩,⟨(R u79 Z543 79),Z1432,(R Z2376 u112 112),Z3816⟩,⟨(R u80 (R u79 Z804 79) 80),(R u80 Z1644 80),(R u119 Z2739 119),Z3960⟩,⟨Z1064,(R u34 Z1917 34),Z3111,Z4165⟩⟩,⟨⟨Z319,(R u18 Z1306 18),(R u48 Z2230 48),Z3616⟩,⟨Z575,(R (R Z1471 u31 31) u61 61),(R u48 (R Z2460 u16 16) 48),Z3860⟩,⟨Z922,Z1766,(R u127 (R u119 Z2846 119) 127),Z4050⟩,⟨(R u82 Z1108 82),(R Z1982 u55 55),Z3223,(R u82 Z1108 82)⟩⟩,⟨⟨Z369,(R (R Z1367 u31 31) u59 59),Z2276,Z3697⟩,⟨(R u79 Z647 79),Z1504,(R u119 Z2626 119),Z3901⟩,⟨(R Z966 u81 81),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),Z4078⟩,⟨(R u119 Z1171 119),Z2067,Z3325,(R u119 Z1171 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1187,(R Z2089 u33 33),Z3337⟩,⟨(R u1 Z420 1),(R Z1388 u95 95),(R Z2302 u61 61),Z3722⟩,⟨Z653,Z1513,(R u119 Z2639 119),Z3912⟩,⟨(R u18 Z981 18),(R u98 Z1827 98),Z2965,(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨Z172,Z1235,(R u34 Z2132 34),Z3496⟩,⟨(R Z511 u66 66),Z1412,(R u48 Z2342 48),Z3792⟩,⟨(R u80 Z701 80),Z1546,Z2719,Z3939⟩,⟨Z1027,Z1892,(R Z3015 u114 114),Z4153⟩⟩,⟨⟨(R u65 Z238 65),(R Z1282 u81 81),Z2200,Z3577⟩,⟨Z548,Z1439,(R u63 (R u48 Z2385 48) 63),Z3835⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1735 98),Z2761,(R (R Z4030 u56 56) u120 120)⟩,⟨(R Z1074 u81 81),(R u98 Z1938 98),(R (R Z3120 u123 123) u128 128),(R Z1074 u81 81)⟩⟩,⟨⟨Z332,(R u82 Z1323 82),(R u48 Z2241 48),Z3632⟩,⟨(R u80 Z604 80),Z1490,Z2525,Z3874⟩,⟨Z937,Z1781,(R (R u119 Z2855 119) u120 120),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u82 Z1121 82),(R u119 Z2003 119),(R Z3228 u125 125),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1199,Z2103,Z3397⟩,⟨(R u65 Z437 65),(R (R Z1393 u95 95) u123 123),Z2320,Z3756⟩,⟨(R u79 Z658 79),Z1519,Z2656,Z3917⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),Z2975,Z4114⟩⟩,⟨⟨(R Z191 u66 66),Z1248,(R u98 Z2151 98),Z3538⟩,⟨Z520,Z1424,Z2361,Z3800⟩,⟨(R u80 Z713 80),Z1552,(R (R Z2726 u55 55) u61 61),Z3949⟩,⟨Z1039,(R Z1900 u97 97),Z3085,Z4157⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3591⟩,⟨(R u79 Z555 79),Z1444,(R u63 Z2396 63),Z3841⟩,⟨(R u18 Z890 18),Z1746,Z2787,Z4039⟩,⟨(R u18 Z1081 18),(R u98 Z1948 98),Z3177,(R u18 Z1081 18)⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1332 82),Z2257,Z3644⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),Z2594,Z3882⟩,⟨Z951,Z1792,(R (R Z2934 u59 59) u61 61),Z4068⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2016 48),(R u63 (R u48 Z3267 48) 63),(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1213,(R Z2112 u97 97),Z3441⟩,⟨(R u65 Z447 65),Z1399,(R (R Z2328 u111 111) u125 125),Z3762⟩,⟨Z664,Z1532,Z2682,Z3925⟩,⟨(R u82 Z1008 82),Z1855,Z2992,Z4122⟩⟩,⟨⟨(R u1 Z207 1),Z1264,(R u98 Z2160 98),Z3543⟩,⟨Z532,Z1428,Z2365,Z3808⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z1629 u16 16) u31 31),Z2733,Z3956⟩,⟨Z1057,(R u34 Z1910 34),(R Z3093 u59 59),(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨Z307,(R u18 Z1302 18),(R u48 Z2224 48),Z3596⟩,⟨Z562,Z1452,(R u48 (R Z2457 u16 16) 48),Z3849⟩,⟨(R u82 Z910 82),Z1763,(R (R Z2802 u114 114) u120 120),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u18 Z1094 18),Z1959,(R Z3201 u61 61),(R u18 Z1094 18)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1363 u31 31) u59 59),Z2269,Z3684⟩,⟨(R Z640 u15 15),Z1501,(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨Z963,(R Z1796 u97 97),Z2947,(R (R Z4075 u56 56) u120 120)⟩,⟨(R u119 Z1159 119),Z2044,(R u63 (R u48 Z3274 48) 63),(R u119 Z1159 119)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1230 u120 120),(R u34 Z2122 34),Z3489⟩,⟨Z455,Z1404,(R u48 Z2332 48),Z3784⟩,⟨Z681,Z1536,(R (R Z2699 u114 114) u120 120),Z3934⟩,⟨(R u82 Z1012 82),Z1880,Z2998,(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z1273,(R Z2193 u59 59),Z3566⟩,⟨(R u79 Z544 79),Z1433,(R Z2377 u112 112),Z3817⟩,⟨(R u80 (R u79 Z805 79) 80),(R u80 Z1646 80),(R u119 Z2742 119),Z4023⟩,⟨Z1069,(R u34 Z1918 34),Z3113,Z4167⟩⟩,⟨⟨(R Z322 u15 15),(R u18 Z1308 18),Z2233,Z3617⟩,⟨(R Z588 u16 16),(R (R Z1473 u31 31) u61 61),(R u48 (R Z2461 u16 16) 48),Z3861⟩,⟨Z924,(R Z1770 u33 33),(R u127 (R u119 Z2847 119) 127),Z4053⟩,⟨(R u82 Z1109 82),(R Z1983 u55 55),(R (R Z3224 u125 125) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨(R Z377 u16 16),Z1369,Z2294,Z3716⟩,⟨(R u79 Z648 79),Z1506,(R u119 Z2627 119),Z3902⟩,⟨(R Z967 u81 81),(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z4103⟩,⟨(R Z1176 u95 95),Z2070,Z3327,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1188,Z2093,Z3339⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),Z2307,Z3733⟩,⟨Z654,Z1514,(R Z2644 u123 123),Z3913⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),Z2966,Z4111⟩⟩,⟨⟨Z173,Z1236,(R u34 Z2134 34),Z3506⟩,⟨Z512,Z1413,(R u48 Z2343 48),Z3793⟩,⟨Z707,Z1549,(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨Z1032,Z1893,(R Z3016 u114 114),(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1283 u81 81),Z2205,Z3578⟩,⟨(R u79 Z550 79),Z1440,(R u63 (R u48 Z2388 48) 63),Z3837⟩,⟨(R u80 Z814 80),(R u98 Z1736 98),Z2762,Z4031⟩,⟨(R Z1075 u81 81),(R u98 Z1942 98),(R Z3121 u123 123),(R Z1075 u81 81)⟩⟩,⟨⟨Z333,(R u82 Z1325 82),(R u48 Z2242 48),Z3633⟩,⟨(R u80 Z610 80),(R Z1494 u95 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3875⟩,⟨(R Z941 u17 17),Z1789,Z2912,Z4063⟩,⟨Z1126,(R Z2006 u111 111),(R u63 Z3235 63),Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1205 u56 56),Z2106,Z3432⟩,⟨(R u65 Z440 65),Z1394,(R (R Z2323 u111 111) u125 125),Z3758⟩,⟨(R u79 Z659 79),Z1527,(R (R Z2670 u50 50) u56 56),Z3918⟩,⟨(R u82 Z999 82),(R u98 Z1841 98),Z2978,Z4118⟩⟩,⟨⟨(R Z193 u66 66),(R Z1259 u17 17),(R u98 Z2154 98),Z3539⟩,⟨Z521,Z1425,Z2362,Z3801⟩,⟨Z716,Z1606,(R u119 Z2727 119),Z3950⟩,⟨Z1043,(R Z1901 u97 97),Z3087,(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨Z300,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3593⟩,⟨(R u79 Z556 79),Z1445,(R u63 Z2399 63),Z3842⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1751,Z2788,Z4040⟩,⟨(R u18 Z1087 18),(R u98 Z1949 98),(R Z3198 u61 61),(R u18 Z1087 18)⟩⟩,⟨⟨(R u79 Z341 79),Z1337,Z2258,Z3680⟩,⟨Z624,(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨Z952,(R Z1793 u97 97),(R (R Z2935 u59 59) u61 61),Z4069⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2020 48),(R u63 Z3268 63),(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1214,(R Z2114 u97 97),Z3451⟩,⟨(R u65 Z449 65),Z1400,Z2329,Z3763⟩,⟨Z669,Z1533,Z2693,Z3928⟩,⟨(R u82 Z1009 82),Z1866,Z2994,Z4123⟩⟩,⟨⟨(R u1 Z211 1),Z1265,(R u98 Z2161 98),Z3546⟩,⟨(R u79 Z539 79),Z1429,Z2374,Z3809⟩,⟨(R u79 Z761 79),(R (R Z1630 u16 16) u31 31),Z2736,(R (R Z3957 u56 56) u120 120)⟩,⟨Z1058,(R u34 Z1911 34),(R Z3094 u59 59),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z310,(R u18 Z1303 18),(R u48 Z2228 48),Z3613⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),(R u48 (R Z2458 u16 16) 48),Z3854⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1764,(R (R Z2805 u114 114) u120 120),Z4048⟩,⟨(R u82 Z1103 82),Z1965,Z3221,(R u82 Z1103 82)⟩⟩,⟨⟨Z349,(R (R Z1364 u31 31) u59 59),(R Z2271 u112 112),Z3686⟩,⟨(R u79 Z645 79),Z1502,(R u119 Z2621 119),Z3895⟩,⟨(R Z964 u81 81),Z1799,Z2948,Z4076⟩,⟨(R u119 Z1162 119),(R (R Z2063 u112 112) u120 120),Z3317,(R u119 Z1162 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1231 u120 120),(R u34 Z2125 34),Z3491⟩,⟨Z471,Z1406,(R u48 Z2333 48),Z3786⟩,⟨(R Z694 u16 16),Z1539,Z2700,Z3935⟩,⟨Z1021,Z1882,Z3003,Z4130⟩⟩,⟨⟨(R u65 Z232 65),Z1274,(R Z2195 u59 59),Z3572⟩,⟨(R u79 Z545 79),Z1436,(R Z2378 u112 112),Z3823⟩,⟨(R u80 (R u79 Z806 79) 80),(R u80 Z1649 80),Z2745,Z4024⟩,⟨(R Z1070 u81 81),(R u34 Z1922 34),Z3117,(R Z1070 u81 81)⟩⟩,⟨⟨(R u79 Z328 79),Z1311,(R u48 Z2235 48),Z3618⟩,⟨(R Z591 u16 16),Z1478,Z2488,Z3866⟩,⟨Z926,Z1777,(R u127 (R u119 Z2849 119) 127),Z4054⟩,⟨(R u82 Z1113 82),(R Z1984 u55 55),(R (R Z3225 u125 125) u128 128),(R u82 Z1113 82)⟩⟩,⟨⟨Z402,Z1370,(R Z2297 u61 61),Z3718⟩,⟨Z650,Z1508,Z2630,Z3903⟩,⟨Z970,(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z4104⟩,⟨Z1182,Z2076,Z3328,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
