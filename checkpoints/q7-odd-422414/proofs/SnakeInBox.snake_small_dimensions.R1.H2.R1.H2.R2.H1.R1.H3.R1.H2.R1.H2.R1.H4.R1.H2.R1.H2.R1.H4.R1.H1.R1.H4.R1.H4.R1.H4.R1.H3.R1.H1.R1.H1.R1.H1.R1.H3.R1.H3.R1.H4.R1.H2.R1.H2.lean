import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2578003 : Store4 := (node (node (node (node (node (lf 90119) (lf 96768768655502) (lf 14765605018) (lf 3260753)) (node (lf 927837190414786694) (lf 8389107771) (lf 15638257831) (lf 3473791)) (node (lf 837756402579759250) (lf 14027399305) (lf 132506722107568) (lf 10604027934)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 3383707) (lf 131953878499386))) (node (node (lf 9597689991) (lf 132503030833297) (lf 16980353237) (lf 3490145)) (node (lf 5570256915) (lf 499761) (lf 59930564976683) (lf 126453501706256)) (node (lf 10671546511) (lf 7315529805) (lf 1099011914909499570) (lf 13825064995)) (node (lf 58827026554891) (lf 16309199059) (lf 3260709) (lf 16241942642))) (node (node (lf 5033287691) (lf 8929043885775664726162) (lf 6375989279) (lf 3244397)) (node (lf 954862087519273109) (lf 1679561) (lf 62129722712109) (lf 1245285)) (node (lf 1335331) (lf 12322848423588720623686) (lf 7852597337) (lf 12215238702)) (node (lf 3020251149) (lf 14832803989) (lf 3277107) (lf 133055940280416))) (node (node (lf 25840603750407) (lf 1414163272303001642) (lf 860261) (lf 3375481)) (node (lf 972861642219094152) (lf 1035941177416278210) (lf 8855504637150434525356) (lf 10469810204)) (node (lf 1482925) (lf 62128917192783) (lf 139104597409980) (lf 13825917006)) (node (lf 26941189349415) (lf 6510288969) (lf 3178821) (lf 131957099724906)))) (node (node (node (lf 1597575) (lf 3288719377) (lf 53332555767837) (lf 3293523)) (node (lf 10035389090457605750792) (lf 8389107757) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 10478164998020038606860) (lf 58829174317131) (lf 63228563054643) (lf 131951999451166)) (node (lf 11342766217) (lf 132505178579089) (lf 3490065) (lf 15033172035))) (node (node (lf 11208351879) (lf 1466419) (lf 16980353181) (lf 3342691)) (node (lf 10403111059) (lf 614467) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 15100797085) (lf 14832738507) (lf 13724936101522781798484) (lf 1876003)) (node (lf 90068884532266470469812234) (lf 1744981) (lf 3211559) (lf 13825253454))) (node (node (lf 112161729937549) (lf 12685058197) (lf 1585320401457315920) (lf 3375473)) (node (lf 87421443301523) (lf 1876173) (lf 68727060930605) (lf 16107372656)) (node (lf 811043) (lf 114912858300615) (lf 206715971502168) (lf 113261375242286)) (node (lf 7315267629) (lf 5973368903) (lf 3391803) (lf 15704342629))) (node (node (lf 87420906365063) (lf 103916399648939) (lf 1908965) (lf 3473785)) (node (lf 32437539397643) (lf 5436416071) (lf 62129722695761) (lf 131951865233436)) (node (lf 1368103) (lf 53331750395921) (lf 3129438) (lf 15436529766)) (node (lf 1360113478899417126) (lf 6510288969) (lf 3342661) (lf 138554572243056)))) (node (node (node (lf 1105927) (lf 7583703085) (lf 68725718556701) (lf 3490135)) (node (lf 14027202705) (lf 139100906021045) (lf 7584161865) (lf 95667175669776)) (node (lf 121508719730837) (lf 129206509478091) (lf 1666395090623021106) (lf 11678277678)) (node (lf 15637749897) (lf 132506252353681) (lf 3359007) (lf 1876163))) (node (node (lf 13356032135) (lf 102816619602099) (lf 139103053717661) (lf 3457383)) (node (lf 14161240211) (lf 1663171) (lf 129207851638955) (lf 1335448)) (node (lf 10537345169) (lf 15906513101) (lf 139104664330421) (lf 15704342563)) (node (lf 129205167055019) (lf 5973385237) (lf 3309867) (lf 131955220676686))) (node (node (lf 25839664226315) (lf 12282388631) (lf 63229100089443) (lf 3506545)) (node (lf 100615582834823) (lf 6912811079) (lf 139104396091627) (lf 10469269532)) (node (lf 1859747) (lf 936862535504150670) (lf 1711436585663037532) (lf 126455514972206)) (node (lf 12684992683) (lf 5570617367) (lf 3277117) (lf 16241279077))) (node (node (lf 113810124972175) (lf 103366643826858) (lf 57731273482279) (lf 3391869)) (node (lf 10671595675) (lf 5973286921) (lf 1657386792527921200) (lf 10940039198)) (node (lf 100617059377319) (lf 101553310987325458780586000) (lf 3260675) (lf 16912924796)) (node (lf 97318524510375) (lf 123159866671256) (lf 3162443) (lf 97318524510375)))) (node (node (node (lf 2617368583) (lf 132503030849709) (lf 15101305045) (lf 3318163)) (node (lf 1812127763) (lf 139100905971869) (lf 132506789159081) (lf 13087408144)) (node (lf 1288081172555055126) (lf 5436448843) (lf 16309313747) (lf 12483584058)) (node (lf 58827026571307) (lf 1728595) (lf 3522847) (lf 15705071722))) (node (node (lf 110511187370119) (lf 102816619585683) (lf 6510338127) (lf 3359083)) (node (lf 86321931657363) (lf 11953940565911115726914) (lf 129207784521898) (lf 1245251)) (node (lf 86871888822416) (lf 44535523139655) (lf 1990887) (lf 16241279011)) (node (lf 1053944579064422562) (lf 16443416787) (lf 3506479) (lf 15369764960))) (node (node (lf 43432789811215) (lf 33539064487979) (lf 8929260084949279064226) (lf 3424627)) (node (lf 819742003801809042) (lf 127007486189767) (lf 139104127639725) (lf 102265050841116)) (node (lf 1482915) (lf 1712209) (lf 139104664527069) (lf 138550143057966)) (node (lf 15906250925) (lf 1540282755110715414) (lf 3440961) (lf 128658296356966))) (node (node (lf 113811198697607) (lf 102816283967642) (lf 1612345848116068390) (lf 3359103)) (node (lf 102815008776339) (lf 15638012103) (lf 132506789224625) (lf 10603749406)) (node (lf 127004935774343) (lf 114912858316945) (lf 3416479) (lf 123157785346106)) (node (lf 792729753094504590) (lf 14832722075) (lf 3457359) (lf 792729753094504590))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218677297294) (lf 14094516378) (lf 3342673)) (node (lf 927837191354310790) (lf 68723570860077) (lf 128108608413863) (lf 3506559)) (node (lf 1286173) (lf 15638143177) (lf 1085497268139327664) (lf 15369224222)) (node (lf 8486285992611741450374) (lf 123709085573265) (lf 3293449) (lf 133053390143546))) (node (node (lf 11208302727) (lf 132503030800529) (lf 14832803997) (lf 3514795)) (node (lf 5570453523) (lf 21475328048) (lf 58830516477995) (lf 128652524994576)) (node (lf 87421510402190) (lf 5436448781) (lf 2007157) (lf 13825761358)) (node (lf 58827831861259) (lf 14295916691) (lf 3309861) (lf 16912449603))) (node (node (lf 2885902347) (lf 8929061900174174208146) (lf 1843297) (lf 3309933)) (node (lf 1237015) (lf 1745097) (lf 68726792478797) (lf 1876120)) (node (lf 319523) (lf 12322848423588720623630) (lf 958569) (lf 102266258800686)) (node (lf 7315234859) (lf 16443416725) (lf 3309875) (lf 138553498501216))) (node (node (lf 43432789794823) (lf 1414163272303001626) (lf 893029) (lf 3408249)) (node (lf 1269787) (lf 8486430125394151096454) (lf 9298226494919463764140) (lf 15369207836)) (node (lf 1876141) (lf 53331750412305) (lf 139104597278908) (lf 15033876576)) (node (lf 26941189349391) (lf 794713) (lf 3227973) (lf 133056611369066)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 68725987057741) (lf 3342675)) (node (lf 9731956873) (lf 8389107741) (lf 1908841) (lf 86871082516496)) (node (lf 10478164998020038557708) (lf 12175202411205714526218) (lf 1666395641519816786) (lf 133051511095326)) (node (lf 15637749927) (lf 132506252353737) (lf 3277077) (lf 15033983072))) (node (node (lf 13355835527) (lf 63225878437907) (lf 139103322218709) (lf 3359079)) (node (lf 12013723795) (lf 680003) (lf 1630361895557480490) (lf 10470227996)) (node (lf 10671562897) (lf 15906480331) (lf 139104664576213) (lf 1335397)) (node (lf 102816082665643) (lf 6241820755) (lf 3260711) (lf 15369617486))) (node (node (lf 112161730035853) (lf 16443220149) (lf 15101305041) (lf 3441009)) (node (lf 100615582834835) (lf 1876181) (lf 110016382146554406048989228) (lf 16241590386)) (node (lf 1368227) (lf 114912858300559) (lf 2072701) (lf 123156980039726)) (node (lf 4094009357) (lf 5973368855) (lf 3440955) (lf 15705350250))) (node (node (lf 96216999387271) (lf 103916399648923) (lf 1941733) (lf 3187075)) (node (lf 32437673615379) (lf 5973286983) (lf 62129722695729) (lf 133051376877596)) (node (lf 56628003266567) (lf 62128917192777) (lf 3162371) (lf 15704965226)) (node (lf 1360113478899417102) (lf 123709622493337) (lf 3162439) (lf 138554706460786)))) (node (node (node (lf 1006706695) (lf 7583703057) (lf 68725718491165) (lf 3178845)) (node (lf 7674638247921714299016) (lf 103916399599773) (lf 13282160193960349040712) (lf 12214992912)) (node (lf 8117414155484147122316) (lf 15772262603) (lf 16443662547) (lf 1490979)) (node (lf 1044931881915957384) (lf 8265082710607389065360) (lf 3408159) (lf 15435874371))) (node (node (lf 7305658333200028598407) (lf 100617462112403) (lf 139103053652125) (lf 3178857)) (node (lf 14161436819) (lf 1728707) (lf 129758144512202) (lf 11678187566)) (node (lf 15100780697) (lf 15906611405) (lf 1135041812513980596) (lf 15704809578)) (node (lf 837765199746654370) (lf 7852499029) (lf 3359023) (lf 133054732320846))) (node (node (lf 17043571204103) (lf 12282290327) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 100615985488019) (lf 6912860231) (lf 132507057873101) (lf 10940022812)) (node (lf 160535408902178) (lf 114363102478478) (lf 1711436585663037500) (lf 128654538260526)) (node (lf 11611234445) (lf 1540282755513466950) (lf 3350935) (lf 16242221170))) (node (node (lf 113811198713999) (lf 103366643826842) (lf 56631493189671) (lf 3416479)) (node (lf 102814874558611) (lf 99135754527527676485877768) (lf 1657386792527724592) (lf 95668115193886)) (node (lf 96218610196615) (lf 101553901283135817486237712) (lf 3293443) (lf 12482797626)) (node (lf 97318524510351) (lf 119311240331416) (lf 3244363) (lf 97318524510351)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 15101305037) (lf 3375457)) (node (lf 3422740499) (lf 139100905906333) (lf 1049465172316979368) (lf 113259361976336)) (node (lf 1288081172555055118) (lf 6241755211) (lf 16309313715) (lf 1597475)) (node (lf 58827831877675) (lf 7718215763) (lf 3178789) (lf 16107044931))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 6510338079) (lf 3391851)) (node (lf 99516071190675) (lf 1646787) (lf 1941613) (lf 1597592)) (node (lf 1008893188419813520) (lf 44535523139599) (lf 1990839) (lf 16241680498)) (node (lf 1417261) (lf 14832836821) (lf 3522863) (lf 126458870415456))) (node (node (lf 43433863553039) (lf 33539064487963) (lf 8929278099347788546210) (lf 3309941)) (node (lf 819738705199775878) (lf 113812943986823) (lf 139104396091597) (lf 13087506460)) (node (lf 1417385) (lf 53331750412365) (lf 139104664395965) (lf 12483739706)) (node (lf 15906349229) (lf 1777753) (lf 3473729) (lf 131956831289446))) (node (node (lf 113811198828687) (lf 1548349) (lf 1612345298024710182) (lf 3383707)) (node (lf 10671579283) (lf 13490512009) (lf 132506990739664) (lf 13087522846)) (node (lf 100617059360903) (lf 123709085573321) (lf 3482023) (lf 12483076154)) (node (lf 96768768688294) (lf 14161633435) (lf 3490127) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 1810525) (lf 3162451)) (node (lf 1187857) (lf 68723570860061) (lf 15504007335) (lf 3539327)) (node (lf 33537051025421) (lf 15638012041) (lf 1990771) (lf 126454441230366)) (node (lf 8486322021408760414342) (lf 132505178595473) (lf 3244303) (lf 138550948364346))) (node (node (lf 13355786375) (lf 797232803100295312) (lf 16980353229) (lf 3539297)) (node (lf 12013707411) (lf 1597507) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 10671595673) (lf 7315628109) (lf 8389566579) (lf 15033172003)) (node (lf 90067113590792198824411146) (lf 16309182611) (lf 3326245) (lf 16913031292))) (node (node (lf 5033385995) (lf 12685058227) (lf 1585320401457348696) (lf 3342701)) (node (lf 2080563219) (lf 1876169) (lf 68726792478765) (lf 15436284006)) (node (lf 352291) (lf 12322848423588720590862) (lf 958553) (lf 11677491246)) (node (lf 4094042157) (lf 9003002018649834406036) (lf 3326259) (lf 15435874405))) (node (node (lf 43433863667727) (lf 1414163272302936090) (lf 958565) (lf 3424633)) (node (lf 17044376608779) (lf 1035937878814244998) (lf 9298240007367613317292) (lf 126454307012636)) (node (lf 1876149) (lf 62127843434513) (lf 139104060407996) (lf 1491045)) (node (lf 26941189316623) (lf 729161) (lf 3260741) (lf 138554169589866)))) (node (node (node (lf 1597587) (lf 62125695688721) (lf 53332555702301) (lf 3359063)) (node (lf 11879456911) (lf 11658900734477227884572) (lf 7584161895) (lf 9663963152)) (node (lf 12684861595) (lf 12175328511995280900106) (lf 1666395641519816754) (lf 138549069316126)) (node (lf 11879653513) (lf 123709085524113) (lf 3391773) (lf 1876035))) (node (node (lf 11208417415) (lf 1378133375235407890) (lf 139103322218701) (lf 3408231)) (node (lf 14161207443) (lf 811075) (lf 130307900334283) (lf 10604445726)) (node (lf 15100797081) (lf 13758980237) (lf 139104664576181) (lf 15435874339)) (node (lf 129204361732267) (lf 6241853525) (lf 3162411) (lf 126457662455886))) (node (node (lf 1171471) (lf 100617327796375) (lf 15101272273) (lf 3457393)) (node (lf 87421443301511) (lf 1026937276964864194) (lf 110016824868412175078228012) (lf 16912679036)) (node (lf 1400995) (lf 114912858267791) (lf 68727329366109) (lf 11677769774)) (node (lf 7315365933) (lf 6376071239) (lf 3473723) (lf 16107044965))) (node (node (lf 113809185431687) (lf 103916399583387) (lf 2007269) (lf 3219847)) (node (lf 32437673615371) (lf 5973352521) (lf 62129722499121) (lf 138548935098396)) (node (lf 1324083581831888902) (lf 53331750363153) (lf 3187075) (lf 16107618416)) (node (lf 1360113478899384334) (lf 123709622395033) (lf 3342663) (lf 1360113478899384334)))) (node (node (node (lf 2617319431) (lf 11216124826914795126800) (lf 12839366271999003951132) (lf 3244381)) (node (lf 1204243) (lf 139100906021037) (lf 132506789404873) (lf 102264245534736)) (node (lf 1302559) (lf 15772278987) (lf 16443662515) (lf 1491107)) (node (lf 1400875) (lf 8855378520966094717072) (lf 3473695) (lf 15436636262))) (node (node (lf 145140366778374) (lf 102816485367955) (lf 9298167940976408625308) (lf 3211625)) (node (lf 7748434236364146507923) (lf 1859779) (lf 129758144512170) (lf 1491096)) (node (lf 15100780689) (lf 15906480269) (lf 1103514964915290292) (lf 16107044899)) (node (lf 1053937981860438178) (lf 14564368595) (lf 3408175) (lf 138552290541646))) (node (node (lf 43431850270727) (lf 100617260679318) (lf 133606435250403) (lf 3359091)) (node (lf 100615985488007) (lf 56630151012359) (lf 132507057873069) (lf 95667980976156)) (node (lf 1384611) (lf 114363102445710) (lf 1711436585662906428) (lf 131953073193006)) (node (lf 15906218155) (lf 1540282755513466902) (lf 3375425) (lf 16912449637))) (node (node (lf 96217938911367) (lf 103366643761306) (lf 1612345848116297798) (lf 3441021)) (node (lf 10537361555) (lf 14027399367) (lf 1657386792259289136) (lf 12215107614)) (node (lf 127005338443943) (lf 123709085573325) (lf 3326211) (lf 13087752250)) (node (lf 97318524477583) (lf 123159866572952) (lf 3293515) (lf 97318524477583)))) (node (node (node (lf 4764917767) (lf 132503030849705) (lf 16980386013) (lf 3408225)) (node (lf 5570224147) (lf 851282596235411612) (lf 1080992018976014504) (lf 123154966773776)) (node (lf 1288081172555022350) (lf 7315497035) (lf 16309182643) (lf 1335363)) (node (lf 32438747488267) (lf 7718199315) (lf 3195173) (lf 16107724912))) (node (node (lf 900812294652559497) (lf 133603213598867) (lf 778319) (lf 3457387)) (node (lf 117108257235091) (lf 1679555) (lf 68727060930667) (lf 13825671246)) (node (lf 123155906789520) (lf 44535523106831) (lf 1892535) (lf 16912449571)) (node (lf 3288703019) (lf 16443449557) (lf 3211569) (lf 128657893703776))) (node (node (lf 25840603750411) (lf 33539064422427) (lf 1876069) (lf 3342709)) (node (lf 819742003801809030) (lf 127007083520135) (lf 139104396091565) (lf 113260167282716)) (node (lf 1482921) (lf 62127843434573) (lf 139104127525053) (lf 1491011)) (node (lf 15906218125) (lf 6510288981) (lf 3506497) (lf 133056342933606))) (node (node (lf 783713206245908614) (lf 4094124077) (lf 15638257891) (lf 3408255)) (node (lf 12550660251) (lf 14564335817) (lf 132506990739632) (lf 113260301500446)) (node (lf 127005875364007) (lf 132505178595529) (lf 3514795) (lf 126456320278586)) (node (lf 792729753094504590) (lf 14765670602) (lf 3539279) (lf 792729753094504590))))) (node (node (node (node (lf 1335431) (lf 3288719405) (lf 68725987057749) (lf 3277139)) (node (lf 10035389090457605750796) (lf 4094009373) (lf 15503777959) (lf 10201726992)) (node (lf 10478164998020038606868) (lf 1663051) (lf 64329148555347) (lf 128653464518686)) (node (lf 11879653543) (lf 132506252353741) (lf 3375377) (lf 13826023502))) (node (node (lf 10134610055) (lf 1080961228892078224) (lf 14832738461) (lf 3309923)) (node (lf 14161191059) (lf 581699) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 10671595665) (lf 14027432139) (lf 7852679253) (lf 15033720928)) (node (lf 90068884478223274941366282) (lf 1089987672217763986) (lf 3162407) (lf 123159127523406))) (node (node (lf 5033517067) (lf 16443154611) (lf 1585320401457348688) (lf 3285391)) (node (lf 2080563207) (lf 1745101) (lf 68727060930637) (lf 15704719466)) (node (lf 417827) (lf 12322848423038629232654) (lf 860249) (lf 13087653934)) (node (lf 3288702989) (lf 6376071251) (lf 3359035) (lf 15436914790))) (node (node (lf 81605370723237347941498886) (lf 1414162721943142426) (lf 1876195) (lf 3449251)) (node (lf 32437673631771) (lf 1646665) (lf 1974385) (lf 128653330300956)) (node (lf 1026919682631073954) (lf 62128917192781) (lf 1139544861982818492) (lf 1876150)) (node (lf 25841409253391) (lf 6510288981) (lf 3293509) (lf 133057014022256)))) (node (node (node (lf 106663500726406) (lf 3288702993) (lf 68725987057693) (lf 3424599)) (node (lf 14026940559) (lf 103916399665309) (lf 7047274569) (lf 10939924496)) (node (lf 14832607389) (lf 13893214411) (lf 1666395641519685682) (lf 11677319203)) (node (lf 15637815465) (lf 132505178546321) (lf 3490077) (lf 1597541))) (node (node (lf 13355901063) (lf 1378164161560985618) (lf 139103322218653) (lf 3424615)) (node (lf 12013756563) (lf 1630403) (lf 130307900137643) (lf 1245219)) (node (lf 15100797073) (lf 14832771277) (lf 134706483601589) (lf 15436374118)) (node (lf 129205167038635) (lf 7852466261) (lf 3244331) (lf 128656685744206))) (node (node (lf 17043571204107) (lf 12282388647) (lf 123709823844560) (lf 3482023)) (node (lf 100615985504407) (lf 1630279) (lf 110016824881924623227781164) (lf 86871887822876)) (node (lf 1466531) (lf 114363102478534) (lf 68726792364093) (lf 15369355310)) (node (lf 11879686315) (lf 6376022087) (lf 3522875) (lf 16108003440))) (node (node (lf 96217938927759) (lf 102816351084699) (lf 1892455) (lf 3375485)) (node (lf 87421711769747) (lf 7047094345) (lf 1657386792527921232) (lf 10603487262)) (node (lf 1324114368157466630) (lf 62128917192721) (lf 3227907) (lf 16241836146)) (node (lf 1360112928808026126) (lf 123159866671304) (lf 3424585) (lf 1360112928808026126)))) (node (node (node (lf 1543626759) (lf 97318524526737) (lf 12839492372788570325020) (lf 3342685)) (node (lf 1543675923) (lf 139100906021021) (lf 132506789404841) (lf 9664225296)) (node (lf 17044242358287) (lf 1053955576194228418) (lf 134706483585203) (lf 12482723875)) (node (lf 32438747504683) (lf 8855446076609772716176) (lf 3490079) (lf 15704342595))) (node (node (lf 84122371432583) (lf 133603213615283) (lf 794719) (lf 3309929)) (node (lf 151738241949714) (lf 696393) (lf 129758144315562) (lf 12483493946)) (node (lf 15100747921) (lf 1695823) (lf 1135041811574325428) (lf 16107462768)) (node (lf 1053944578930204834) (lf 14832804051) (lf 3457327) (lf 15033213024))) (node (node (lf 25840603766799) (lf 1531963) (lf 8634112179769926238370) (lf 3391859)) (node (lf 711652314142883974) (lf 98531217785703672605851654) (lf 139104127639757) (lf 12215091228)) (node (lf 1417379) (lf 113813011087502) (lf 1711436585126035516) (lf 133052584837166)) (node (lf 12685025453) (lf 1540282755513368598) (lf 3408193) (lf 16913309820))) (node (node (lf 113810124955783) (lf 846779546229620890) (lf 1612345848116297766) (lf 3539325)) (node (lf 12550643867) (lf 14564270279) (lf 132507057660081) (lf 102265185058846)) (node (lf 100616656707719) (lf 132505178595533) (lf 3350935) (lf 113262180548666)) (node (lf 96218744414351) (lf 14832787659) (lf 3359055) (lf 96218744414351)))) (node (node (node (lf 4765048839) (lf 132503030849681) (lf 15101304989) (lf 3440993)) (node (lf 3422773267) (lf 1135011022027194524) (lf 1925227) (lf 9664503824)) (node (lf 10671579279) (lf 6241787981) (lf 133605898215603) (lf 1597603)) (node (lf 58827831894059) (lf 12470512450370236071954) (lf 3227941) (lf 16241279043))) (node (node (lf 2885804043) (lf 6863008549520194945170) (lf 778271) (lf 3178861)) (node (lf 954862087519248530) (lf 1745091) (lf 62129722712141) (lf 15033630816)) (node (lf 123155772539024) (lf 43435743043599) (lf 16242229430) (lf 16912769148)) (node (lf 4094009387) (lf 16443482325) (lf 3162419) (lf 131956428636256))) (node (node (lf 43432789794827) (lf 32439015923739) (lf 827491) (lf 3252619)) (node (lf 819742003734659206) (lf 127007486173319) (lf 139104127393965) (lf 123155772080156)) (node (lf 1876137) (lf 53331750412361) (lf 139104597410012) (lf 1597622)) (node (lf 1433647) (lf 729173) (lf 3522881) (lf 138553901154406))) (node (node (lf 927828394321764486) (lf 4094124061) (lf 15638257863) (lf 3441023)) (node (lf 12550627475) (lf 15638077641) (lf 132506990543024) (lf 123155906297886)) (node (lf 127005338427527) (lf 114912858284177) (lf 3547567) (lf 128655343566906)) (node (lf 96768768688270) (lf 14765670554) (lf 3178833) (lf 96768768688270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a423f6c4630999 0xd023f7c2130416 0x11d23f8c3610872 0x11da3f9c2a7055a) (w 0xd4a3fac1430292 0xbd41a947f786b2 0xb3c23a47f986ae 0x1ff63f784f48ff7)) (q (w 0x18aa3ffc05703d5 0x19ec2c848018cf6 0x1eea401c5d50b23 0x19ec2ea4805891a) (w 0x202640182a2900f 0x177a405c0a904e5 0x199c33245df8afe 0x192a407c5d9101b))) (q (q (w 0x16ca325c6650cce 0x199c30f48118cf6 0x10ec224461f8cca 0x199610984f48877) (w 0x186a409c48d0a91 0x1a0c2b448158b22 0x205e2cb857d0d07 0x19e42b44819823a)) (q (w 0x2076330881b8b02 0x15a430d867b0cf1 0x1982410c449103f 0x123440984751002) (w 0x209633d85c69047 0x209e3ed836f0d41 0x20a6384836f0d15 0x54c2f386190b45)))) (q (q (q (w 0x15ec318482b8572 0x204a416c47b0c63 0x201c2d9481d903a 0x20be18a83fc900f) (w 0x20c615882b50965 0x19e4419c67b0c91 0x20d6246856909ea 0x20de1bc837f0599)) (q (w 0x19022ccc57f0b31 0x13342cf88398cbe 0x20e42f1483b82a6 0x1622266c2b9099a) (w 0x6c410145898c46 0x204640886489073 0x1ba241ec2cf06ad 0xb3c1aa483f84fe))) (q (q (w 0x1ff624687fc9083 0x2082421c19f03d5 0x13d2422c77907c6 0x192422488478a8e) (w 0x8f400748498c36 0x19ac2df484b829e 0x54c117859b0b7f 0xbe4241849a845f)) (q (w 0xb8c1bb82cc909b 0x20942ea42e385ea 0x214626884fa909f 0x214e36e83150dcd) (w 0x21562bd85b703d9 0x47242bc4d10965 0x187242cc2a31006 0x188242dc6710ce6))))) (q (q (q (q (w 0x217e2ee885d8c46 0x17ea2fcc64f0bf1 0x16e62dc85fb8c46 0x218633886730bad) (w 0x1722431c0f5001d 0xa5c3e148658ce6 0x1c6443148678ef2 0x3a431c0f70eea)) (q (w 0x3a434c73f0f4a 0x3a435c7270f16 0xb3238cc7750e32 0x15a2436c41b06f6) (w 0xc3c200467f8cfe 0x217c151486f884a 0x16de2bd85b690bf 0x21aa42ac8550bb5))) (q (q (w 0x1ec3a54871886e 0xb32439c4370f4e 0x10fc386487586ea 0x21e621f86fc90ef) (w 0x21e243dc00d0201 0xacc1fe4879887a 0x118c252487d8562 0x11b42af487f88be)) (q (w 0x199c307488188d6 0x183633d860c8c1f 0x220e151881b0ba9 0x1c563af8715001d) (w 0xb322ddc57f0b75 0xf8c3b14885884a 0x2226306861a910f 0x165a445c6730ce1)))) (q (q (q (w 0x171c131457d8afa 0x165e15185d50b02 0xae2446c07b0245 0x11b42b0488f8bc2) (w 0x1cfc0b3489188d6 0x15dc2d2473f8fae 0x2b41ff457782a6 0x10fc21b86fe8b4b)) (q (w 0x225640f84469127 0x1de244bc0fd0245 0x6c40fd4899886e 0x227607c800e9137) (w 0xa8a44fc1b1096d 0x10741ff485590aa 0x228e33d85f69143 0x17e42ca48a58c36))) (q (q (w 0xf0408880be8b2b 0x10fc37948a78492 0x22ae03e83549153 0x1c0a456c2af05c9) (w 0x10fc37d48af887e 0xa0413f86ec9163 0x22d614588829167 0x22de3be827f0dc9)) (q (w 0x22e6375827f0f05 0x22ee36a828b0eb1 0x3a45ec48d08f1 0x3a388c7110e8e) (w 0x1c1a391c7870e46 0x230638588bf88a2 0x1402461c4510f79 0x52c0c142e385c6)))))) (q (q (q (q (q (w 0x13f417f849a8307 0x39c37248c589fe 0x1402463c77d0e0a 0x1932464c2fd0606) (w 0x76c25b48cb8af6 0xcc427248cd83a2 0x19ec31c48cf88d6 0xd52469c66111a3)) (q (w 0xd2427d48d585be 0x196633386588693 0x20cc31c45cb8b96 0x19ec32a48d789e2) (w 0x100c078843491b3 0xacc15e82bf10fa 0x11ac27148db8562 0x198e445866289c7))) (q (q (w 0x9cc13c81d10369 0x227603b889d11bb 0x166c46fc66b0ad5 0x684470c1530006) (w 0x149428648e38332 0x239e339865691cb 0x11ea474c19f03dd 0x8a41e7825502d2)) (q (w 0x18ac32a850d0a16 0xa2c09286de8c57 0x195610482a30d7e 0x195244ec2391139) (w 0x34c31585810baa 0x1ef428284510a7e 0x21ac038869d10e6 0x224c21e87a700ee)))) (q (q (q (w 0x14ec3b1465588de 0x195632a87c111d7 0x23b632b86730c59 0x23ac3e085250ca9) (w 0x23be29e87628cab 0x1f0c32a88f18f76 0x23ce292870c8cab 0x23d60f588070545)) (q (w 0x95247bc2090502 0x67c47b48f98452 0x195621b865491ef 0x15ae2b6856b0005) (w 0x3a2b6c2f51159 0xd5247dc0d501a6 0x169409148fd805e 0x149428745a581f6))) (q (q (w 0xd5c2b6835291ff 0x24060e781b68adb 0x1222481c6730b69 0x90c12a43498692) (w 0x1efc462815d02ee 0x154c10284bb097a 0x175433782810546 0x3ec2c0886b0ef2)) (q (w 0x23ec091862b01fa 0x1f043dd852508a2 0x1ef43b1853b0a7a 0x195439387b90f86) (w 0x8020bbc89311b6 0x5da315c2031202 0x5341014177886e 0x18ae31586558296))))) (q (q (q (q (w 0xffa427c84f04c9 0xdf4166490181fa 0x15fe2bf85ce920b 0x21c22e7c5250aa9) (w 0xb341be835300ee 0x12cc0ea833309ca 0x10041d283a10a32 0x5dc18a88db0806)) (q (w 0x544233845891b7 0x24261408552920f 0x6cc46784f70401 0x12e4259803103aa) (w 0xc5403b835706a6 0x14f4483843d0f4e 0x1c9c3c581770a76 0xc541ab48cf886e))) (q (q (w 0x21ac46787629217 0x224c21b80fd01f6 0x13fc17f8392919f 0x23bc22c490d89fa) (w 0x1ee4393878b0972 0x5dc18a8403074a 0x1e9c03b8871119e 0x243e21b8893087a)) (q (w 0x9ca488c43711dd 0xccc0d98435021e 0x244448384b303aa 0xe9405983a3121e) (w 0xc5443884030802 0x224c3d3807b00ee 0x1c9c3c58177087a 0x1e9a487c8cf086e)))) (q (q (q (w 0x2b421e83a711b6 0x10dc3dc878b0246 0x100c20083b7121e 0x14641d348db919e) (w 0xedc46d80ad0972 0x1e2c0bb84030802 0x243c4498123086e 0x10f43d34519919e)) (q (w 0x5dc21b8519062a 0x146621b87a682ef 0x12d2467c43d062a 0x20cc2fb48db89a2) (w 0x20ce2bd85da8bef 0x802487c5230abd 0x6c40ff49118062 0x20ce419864c9227))) (q (q (w 0x7aa48ac4d10abd 0x48c3a58917809a 0x9fc3bc80fd0362 0x15ec2d985db0546) (w 0x13c4324864d0b02 0x1b7c3df88050426 0x65425d84d10d3a 0x12cc067812b024a)) (q (w 0x14f422c86bf0972 0x1c9c3dc87630a76 0x233c0bb84370f16 0x157425945b39126) (w 0x14ec29e8458919f 0x2216210888488b3 0x10f428c491987fa 0x21c601788708a33))))))) (q (q (q (q (q (q (w 0x158a48dc3bd0a69 0x12ec487491d848e 0xffa48fc50b121f 0x193c31e492181fe) (w 0x157a492c5cd1247 0x7fa493c5650496 0x7fa494c1d503b2 0x1594495c1d103ae)) (q (w 0x61c0ff492d9252 0x24c61258534925f 0x195600786550e21 0xff2499c6730c75) (w 0x157a49ac4210742 0x109419883fd0a26 0x129a49ac935059a 0x11440cf8265124a))) (q (q (w 0x12ec31587bb0e96 0x157c01882df04f6 0xee400788990ac6 0x10041d380e301fa) (w 0x22143e083fd0b4a 0x1c9c3dc87bd126a 0xd4c15782f5086e 0x224c2d9817706ae)) (q (w 0x9fc13249258a32 0x24d631e857b0b9a 0x249418384510956 0x3c436f80e30f76) (w 0x1ef4315874b033e 0x48c07e88990b66 0x91411f49379126 0x14ec29585630a42)))) (q (q (q (w 0x3f41fd89370f82 0xb6c0918457059a 0x5dc438803105be 0x3c3dc830f0b66) (w 0x146439388930b4a 0x23aa11fc9250562 0xe1409f4871886e 0x157c433829509c2)) (q (w 0x3341d383b90ac6 0x95c07e812307fe 0x219e2d287b90a96 0x23ae3b188fb0245) (w 0x15ec2e6826501c6 0x1d2c0cf84a90c7a 0x6dc27084f703fe 0x157c13d84bb03b6))) (q (q (w 0xac444981770ac6 0x1c9c492830f060e 0xd542d987bd0f72 0x15ee44c8519047e) (w 0x12a22e6c3b9074d 0x7fc3a5819f126a 0x12ec26e84f7036e 0x1c9c492830702ee)) (q (w 0x18f644c85b30f7a 0x56c0eb88ef1189 0x1ee431e8565053a 0xffc07886df01c6) (w 0x219c2bd85310b9a 0x1694007823f06aa 0x2494158830f0e4e 0x21c42d988930a32))))) (q (q (q (q (w 0x201231ec43702ee 0x13d447dc7630a7a 0x9942e385810c92 0x24b43a5819f0416) (w 0xd642d987bd02ee 0x9ec28c823f06aa 0x13ba2e3c899053a 0x18e42c0864911f6)) (q (w 0x24a43a5819f0952 0x171c2b284bb09c2 0xc1c298863d0f7e 0x22641ac87bd0f72) (w 0x17341ff80f101c6 0x8fc1aa88670af6 0x14641878727001e 0x21c421b81770b66))) (q (q (w 0x224c49282b10b4a 0x13840b085348b03 0x1ee428c8925061e 0x24c42b245c78b66) (w 0x1604166837d0b8e 0xd5443888670af6 0x5dc2d2800f047e 0x249418782b11126)) (q (w 0x10dc3dc87270a32 0xfe4475423f8b66 0x24941588727047e 0xd5211fc4371126) (w 0x13dc270457b86fa 0x171e2bf82608b03 0x7aa31cc49509f5 0x240c31d463d9022)))) (q (q (q (w 0x9e2408c4ab03d6 0x12ec252486781fa 0x23ae1df856490e3 0x23ee15882b30805) (w 0x11d2302c66b0c09 0x15e4280862d0916 0x814106863b0f7e 0xc1c1a588110956)) (q (w 0x1341cc83cf0806 0x114407d80710d3a 0x22640cf853b0f82 0x3c0ef8763113a) (w 0x1e2c393851900ee 0x21cc2d984370f7a 0x18b6449843d047e 0x1a74026820903d5))) (q (q (w 0x227444c819f00e2 0x1dc00781df0ec6 0x1ef43c587270a32 0x8fc43985b3086e) (w 0x17c2481c893087a 0xae418585e10cd6 0x1b7c173826501d2 0x1584214888504f6)) (q (w 0xc7429185270802 0x129c28583070976 0x172431d86570956 0x18b448185b50af2) (w 0x1f0444c8451033e 0x5dc3b1853b113a 0x1ef43dc87b70f12 0x10f443981df0b66)))))) (q (q (q (q (q (w 0x1dc393800f01f6 0x8fc28c84370f16 0x3a621b88f11126 0x21b20bbc5250f69) (w 0xe04227423f8832 0x1c422bcc41d0a33 0x100a2d9c07700f6 0x53446e45b5862a)) (q (w 0xbe40c945f184f2 0x824352419385f6 0x77c105862d8eaa 0x18b63f7862c8c77) (w 0x9e232bc4bd0aad 0x12f42794727832a 0x18be333862e8f13 0xff2436c41b0599))) (q (q (w 0xeec16648738836 0x237603d83529127 0x89a478c32907fd 0x63c24d490382c2) (w 0xa72492c4fb09fe 0x1064436492983ae 0x24c648f84a490db 0x13ca43ac37b10e9)) (q (w 0x1ec1ab463d8c7a 0x24de1c0834e926b 0x1ac635d86b1001d 0xae400188df0bc1) (w 0x156c12585368bc3 0x5560aa800e8a6f 0x9e22adc38b0599 0xef42af423b8476)))) (q (q (q (w 0x24e61da83fc91bf 0x111222bc46708ad 0x188c328485f90be 0x109418984008ca3) (w 0x24f618a834e9277 0x1a4a49fc41d0ac5 0x23c4201494180ae 0x207e40f844491e3)) (q (w 0x14d24a1c31707f9 0x14424a2c2470a2e 0x15224a3c4ab04be 0x12924a4c48b0a46) (w 0xfac166494b897a 0x122c280494d87da 0xe1c2ad494f840a 0x46c40a84488ab7))) (q (q (w 0x46240ac05906c6 0x24bc101495181ce 0x254e26b84b2925f 0x194431049558622) (w 0x112445283408c43 0x255e40b81188ca3 0x13ba4acc27b04e9 0xd7c224495b86c2)) (q (w 0x257e202881e92bb 0x11124b0c1870305 0x187633886730c3a 0x207a4b1c67d0ad1) (w 0x19cc33e4965881e 0x1544338c5690ce2 0x17a62f482b88cfb 0x155a4b3c1370d21))))) (q (q (q (q (w 0x1a042b4486190c2 0x1d02327c64f0d03 0x188c30849698a76 0x259e1b289668c23) (w 0x15a4133857f0d09 0x25b609686f292d7 0x13ba4b7c2850da9 0xac1a7497186b2)) (q (w 0x193c326497386a6 0x193e1c089728c9b 0x111a4bac67312c5 0x25cc172497786c2) (w 0x25b435942e5869e 0x25e6246847492db 0x17222f1c5e30571 0x25d613285c992ea))) (q (q (w 0xae2439c31310e5 0x72426645e78bce 0x187e30f854892f7 0x25f63a8881d0ea9) (w 0x19e433d86490ff9 0x19e63aa87510ad2 0x157a2e4c5c904c5 0x10ac2af467b8842)) (q (w 0x22524c0c52b12ff 0x10644174983880a 0x261e24584fc930b 0x15523f8c2d30fe1) (w 0x16408d49899176 0x263602c86909317 0x115a483c2b5120d 0x53c121445782a2)))) (q (q (q (w 0x6060a581808487 0x116a29ac46d0a69 0xabc170445b82a2 0x9060a7824085c3) (w 0x6da0d9c14d0365 0x5340da41b7829a 0xe9e15983a6836b 0x21320c2c14b0309)) (q (w 0x11b4299484d88d2 0x6e60a681b88a67 0xc5a270c46b09c1 0x11a424e43178562) (w 0x139623584e4893b 0x173224dc4690935 0x11b448d45cd8566 0x11660a884589237))) (q (q (w 0x14da4a2c46d1289 0x5140d34537877e 0x124e2308492834f 0xc32294c4650a51) (w 0xaa4185430d8552 0x6a60a281a88617 0x5b2116c1470459 0x118c267416d8286)) (q (w 0x132e23184ca899f 0x6921cfc2ab073d 0x50c0b741a5828a 0xb5e15382d682df) (w 0x1602229c14908a5 0x51c117458188d6 0x238e0a288e2845f 0x2052328c4390ca1)))))))) (q (q (q (q (q (q (q (w 0xabc17148158882 0x2276005889c85c7 0xa2b9c5730005 0x15bc00145758aea) (w 0xe2b880028adf 0x54a2b8c59b02a5 0x167c0a9459b8b3a 0x167e2d081528b3b)) (q (w 0xae20a9c5a302a5 0x17bc17942b98bca 0x15a6342856885e7 0xbca2c6c6730b19) (w 0x188c2c742f38cce 0x168633585ea8b1f 0x16b22d1c66b0b4d 0x19b42cd45a78cd6))) (q (q (w 0x15be32f856e8b37 0x178a2cec65f0b39 0x191c2d545ad8cbe 0x178e32386008b57) (w 0x167a001c6470005 0x191c15c459f8c8e 0x160e30c85828573 0x18222f2c6190be9)) (q (w 0x18642b945eb8c32 0x179e30c85e68ae7 0x15d22e2c5d30b89 0x52c00745758ba6) (w 0x5660ac800e8297 0x3a0a8c151001d 0x53400741418282 0x53e0a7800e829b)))) (q (q (q (w 0x3a0abc157001d 0x1cac00745d38e3a 0x17d6378800e8bdf 0x3a300c72f001d) (w 0x1cdc00746098e76 0x188e369800e8c33 0x3a323c733001d 0x1c0b3400f8d1e)) (q (w 0x2e0058166800f 0x114a0b3c71f02cd 0x115a229c45f055a 0x119c22d465f856a) (w 0x199e0c5884c88b7 0x251222cc2b508b1 0x11b429b466b8772 0x54615a815088db))) (q (q (w 0x174a0a0c71b0281 0x1e3c2f742a5854a 0x59e3c881668a6f 0x17d22c0c3310b01) (w 0x1e5430045d38df6 0x17d63d086088bdf 0x188a300c79d0c31 0x1e6432346098db6)) (q (w 0x3e34c800e8c33 0x2112311c07b1139 0xf7c2f346479132 0x126c280466d87ca) (w 0x19ce27181d902b6 0xa842a94685924a 0x258c465888b09e2 0x1c0a7468f8d02))))) (q (q (q (q (w 0x1bc6176882a8da7 0x155238ec48f1055 0x2c42f8471f92de 0x1cbe2ef82a28e57) (w 0x19363f7864d09e5 0x2492399c30f05c9 0x165408d473789b6 0x46c3794595868e)) (q (w 0x14040ec84e28e77 0x76c270479189f6 0x21364bf88458ac6 0xd641c187ef09e5) (w 0x227606285749133 0x15da4a2c11d018e 0x26341a1496f8512 0xa8a4bfc3590722))) (q (q (w 0x1c388486190c2 0xa1c470498d8016 0xa8c00b804f018a 0x15f42ea811b0232) (w 0x263e31686831036 0x220a4c8c04d0235 0xe641ff49938c5a 0x15524cac3d501c6)) (q (w 0x266645d89978ce2 0x1d1c3a784190599 0x267629e87409337 0x158a4cfc4bb09fd) (w 0x75427249a18772 0x269625984b91347 0x1aca4d3c0290295 0x179c32149a987d6)))) (q (q (q (w 0x18d424949ab8996 0xc5420049ad8b36 0x204c469894a935f 0x263a469c52508a2) (w 0x1d143a683ff01c6 0x264a4c7c6910e1e 0x232c44c49938516 0x9ec25d82a30bb6)) (q (w 0x264c3ac893f0abe 0x1bcc36a898f0772 0x4b409987ef072a 0x1d3c16686b3026e) (w 0x22663aa899b0e8e 0x113a4c7c04d06ad 0x1c4244cc99b1132 0x3824c9c3fb12e6))) (q (q (w 0x262c4b649b18076 0x25fa40bc0e3102e 0x4b437986830bf6 0x100418386b30e92) (w 0x1a4428c8749102e 0x22644cd844f0722 0x1d1c3a782cd1352 0x1acc09688a8902f)) (q (w 0x39c4c54817902e 0x4b410a84150de6 0x15dc35985bd0c2e 0x72425e84c30b36) (w 0xa0415185550aa6 0x15a42ea866f0b32 0x110c387874d1036 0x131c41544158a4a)))))) (q (q (q (q (q (w 0x3ec38846178992 0x2116422855e8e23 0x269244cc0e30801 0xa04441496d862a) (w 0x266e125856492ff 0x157c2b2824b0a69 0x26a610282a2934b 0x15224c6c74f1319)) (q (w 0x10cc16644938926 0x15dc32244318862 0x237e1dd88de8867 0x263611182211319) (w 0x15424d9c8df1349 0x190426549b5897a 0xbe417a84fa8997 0x13fc17f84fc8c83))) (q (q (w 0x26e61448152936f 0x15224ddc3e3103d 0x136c4a145298a52 0x26f619b874709a2) (w 0xd1423c801302d9 0xae41af848f05e6 0x18bc3a2874d0b56 0x123c2f389b88027)) (q (w 0xe7c29285490aa6 0x1d6420580130c0e 0x1d143a684bb137a 0x222c40684050e1e) (w 0xe6434185fb12c6 0xf4c1eb809d0756 0xbce169867f0c1e 0x16ae18f831b0681)))) (q (q (q (w 0x13ec27e898d0725 0x122c4d282c3058e 0x157c291824b0a92 0x1542ba424b8aca) (w 0xd141a086910082 0x1d1427d8359071e 0xd6449240558e1e 0x15d2348c46f0e9e)) (q (w 0xd141a08041002e 0x263402a8690931b 0xf8c1eb83d3013a 0x17a43a2870f05a6) (w 0x14942a4848b091e 0xe7c282824b0eb2 0xbcc2d580130c0e 0xf4c1eb83ab013a))) (q (q (w 0x1a0c307880d0bf6 0x1d143a682d30cfe 0xf8c2028443066e 0x1564ce87508027) (w 0xf4c1eb809d073d 0x4e00980548497 0x105a179c32b062d 0x20822d6c5ad0c2a)) (q (w 0x4c3aa861586c2 0xc4c259401387c6 0xc944bd469189a6 0x25ee24684ef09ea) (w 0x2636192831b0949 0x1552009c013103d 0xf8c009461d8c3a 0x26d629289b48027))))) (q (q (q (q (w 0x26e613c82950369 0x145e2b1851704e5 0x11124dec0f704e5 0x168c0b649bf881e) (w 0x9d412282409383 0xc0c42849c384f2 0x2e405a49c585fa 0x100405883a6938f)) (q (w 0x106c18988731393 0xfb43594873858e 0x156c4e5c44f07db 0xb0c4e6c74f0e8e) (w 0x25f64ce897c939f 0x1d2c40b89cf0a4a 0xa0c2a949d18026 0x18a43368577098e))) (q (q (w 0xf2428584530c4e 0x1acc4b3834105a6 0x149438787450e9a 0x222c2fd89d10793) (w 0x19fc4b186830cb2 0xff418389cf0eaa 0x4c3a58817093e 0x1b5414289968c4f)) (q (w 0x1d2c2928405083e 0x27343a549678026 0x25f24cbc2c30026 0x196444585fb0792) (w 0x1d5433f89630d06 0x2c42008307132e 0xb0c4b38627074e 0x4c3a58873102e)))) (q (q (q (w 0x127c3ac87570a4a 0xf4c16980548793 0x113c20a83db0736 0x1d2c33f860f070e) (w 0x265c40b40558026 0x1d2c3a9875700aa 0x12f448440558026 0x1d5c29280550eaa)) (q (w 0x1563a989631116 0x154202841f0e3d 0x1d5c29280130e96 0x1d641e489631116) (w 0xf26181879080ab 0x1564b480550e85 0x154c20ac4bb0a05 0x1b5445a82a1040a))) (q (q (w 0xfcc2a481330916 0xb1c292844f07b6 0x19fc4068817070e 0x205c20d89631116) (w 0x189e3ab80130e96 0x265c202841f1331 0x1d5c29280130e96 0x2622313c7590c4e)) (q (w 0x155238fc405083e 0x25a431347438a8a 0xfcc09988ba8c4f 0x3fc1d348bb889e) (w 0x22ec19383fd0802 0x21cc3a984bd0aa6 0x1d643ab85250836 0x4c3a58817058e))))))) (q (q (q (q (q (q (w 0x1d544b1888b00aa 0x1c7c4e540558c4e 0x1d6429289631116 0x1cae059872a8e3f) (w 0x267433c48bb874e 0x1d5c38f8359071a 0x189c009874b00aa 0x1b543f788b480ab)) (q (w 0x152313c133026e 0x6bc272405592d2 0x205a33cc4b90966 0x259e227838b070e) (w 0x1e4220ac48b0829 0x10024bec2c1092a 0x27241fe4989860e 0x26944ccc32b132f))) (q (q (w 0x26924e4c2c700aa 0x272440b49cd89b6 0x19324e4c0130e96 0x113c3aa8359071a) (w 0x1544d284bb12ce 0x272416180130e96 0x193618b8400871b 0x259e4a183a70162)) (q (w 0x4c3a583ed0719 0xd94332438d9392 0x15420e838c87db 0x4e4b480130e96) (w 0x15621384230599 0x12cc25c83331345 0x16742d781a6871b 0x109e115850e8847)))) (q (q (q (w 0x10041cc83071261 0x3141ec45af87fe 0x134c27d4665873a 0x24c614082a289a7) (w 0x15924a9c31312a5 0x9024d1c4d9052a 0x27261388275015e 0x6962b885a70349)) (q (w 0x273e33f86590a15 0x205a4e8c29b0ac9 0x21424e9c2c3058e 0x156c26949d58ab6) (w 0x275e0ed856289a7 0x2262197c32f0599 0x3f413a4899880a 0x276e26e856093b3))) (q (q (w 0x25b41c682c7132d 0x20bc1da899693bb 0xd3c17b82e493bf 0x278e1da882e93c3) (w 0x16ce02685b30e75 0x1cea4f2c30f132d 0xe6420180e30e22 0x25cc167804d07a6)) (q (w 0x6ca388c34f06a6 0x166c2de473b83aa 0xee441749e7842a 0x3944a249e9877e) (w 0xc544ee49eb8236 0xf4c00e82d693bb 0x237c1f749ed87aa 0x278a4f7c4d1138a))))) (q (q (q (q (w 0xb641a749e38776 0x27ce335856693e3 0x10044c9c0b11325 0x20f24fac315105e) (w 0x38c05883d30b66 0xc5441784010732 0x27de1088576907b 0x1d2a331c6630a91)) (q (w 0xca444949bb9376 0xe9407f84028653 0x27e619584fa9127 0xb321bbc3771209) (w 0x237e26889c511be 0x241616082c707dd 0x19ca1f7c30307dd 0x27e43c846738656))) (q (q (w 0x19ce339892493f3 0xffa4fdc23d04f1 0x158c29089fd84d6 0x8b24ffc52b0742) (w 0x6542554a018b82 0x281611485109407 0x1122503c5e70cb5 0xb7c1ab4a0987c6)) (q (w 0x1664306883c9417 0x1d2c22486250c36 0x26ec20289f506b2 0xf8c41ec0130e92) (w 0xe8c1ff49f58e96 0x15ac177888e941b 0x31c1e8803f08ea 0xffc07189570236)))) (q (q (q (w 0x143428580a30732 0xc1c25584a50a9a 0x18bc22483590e22 0x15f4308893311ce) (w 0x1a0c4b1867f0c36 0x26743a884511036 0x101438787450e9a 0x1d2c4dd840b080e)) (q (w 0x27d43a980130e92 0x1d2c1f187570eb2 0x1bcc09286b28e1f 0x26ec20786d50e1e) (w 0x1b564b4874b0eb2 0x11220d9c1b30969 0xb1c4e6461f8c3e 0x46c07d86f28e1f))) (q (q (w 0x16ce02680e30b66 0x1d520c0c1870301 0x11d424584e909f6 0xd641aa84bb059e) (w 0x18bc22485b3094a 0x19fc30d857d1266 0x114440d868312c6 0xffc41783070ea6)) (q (w 0x26ec202874b07fa 0x26743a880130e92 0xd644c945b38eae 0x24cc47384490b5e) (w 0x114440d89630c36 0x1d2c2d9883d0ea6 0x1d2436a89bb080a 0x1d5c4ce87510026)))))) (q (q (q (q (q (w 0x1b5619882cc8b67 0x25a42d983e30e95 0x1bce39b82cc8b67 0xff2388c2c709c1) (w 0x1cde187886f1326 0xd52310c62109e9 0x1c7c40b474585b6 0x274c43a871f8836)) (q (w 0x1d3c00987490b66 0x189c1f9474b8e8e 0x1d542d989d30582 0x189c4e588168c4f) (w 0x16cc4e988750e96 0x1d1c3a780130e92 0x24f43c846278eb2 0x21d440b830305ee))) (q (q (w 0x1d2e3a3874f13a6 0x1d2c3a6c41b13c9 0x1d242d989d30c4e 0x113a313c5050026) (w 0x274c43a86270e3e 0x4c3a487470e9e 0x25a43ab46278b66 0x253435946278c4e)) (q (w 0x189c20e844f0e6e 0x1d1c3a789d310ea 0x4e00987490b66 0x11222d9c0b3074d) (w 0xcb402446218c42 0x1b5c2078770865b 0x1c7e09386928c4f 0x71c19183b11055)))) (q (q (q (w 0x220a084c109020e 0x6c413c432384fe 0x1cde13f82a28763 0x7fa3a3c28b0ee1) (w 0x124430b4749832a 0x1d2e06486b48923 0x15d23a7c8330f11 0x15c23a8c0eb01da)) (q (w 0x213c4984753840e 0xc8426747598502 0x20ce1038152902f 0x112241ec0fd0805) (w 0x9e24b4c44301d2 0x1c524c9c275048a 0x9d24cec7670016 0x7d40c049bb81ee))) (q (q (w 0x1c4ce41818052 0x267624081fa83eb 0x9d24e5c06b0401 0x62c24d49cd8362) (w 0x120427c820093a7 0x24bc0c2820293cb 0x283e018820293eb 0xff24efc31513bd)) (q (w 0x7ea508c4010162 0xed41ff4a13836e 0x1ec1aa4a158776 0x100c0d88316942f) (w 0x14fa50cc27911e2 0x25a222bc4570a42 0xb0c1fa4a1b8c36 0x281c29443f187e2))))) (q (q (q (q (w 0xa5c28b83fe87eb 0x7d228bc42901ee 0x1cc10041f58ece 0x11fc17c849a940f) (w 0x287e0c58184943b 0x9c2510c17503f5 0x13fa511c275015e 0xb641664a2583ae)) (q (w 0x144c1dc8534944f 0x28ae44283fe9453 0x28b649988e70b5d 0xd3a1e4c3c90ce5) (w 0x23b42854a2f86fa 0x28c6123824091db 0x2312519c59d0be5 0x129a51ac15b0432))) (q (q (w 0x248c278847703c2 0x7aa51bc8cb0c62 0x252c3e14a398b76 0x28f6122829e9477) (w 0xcba51fc0ab029d 0xcbe2018401076e 0x13142a942f585ea 0x290e0df88e09483)) (q (w 0x1d3e109874f1261 0x80a522c17b0c55 0x24d2523c14d0296 0x1a72524c2af0562) (w 0x82c10487bf070a 0x12e439d84b29497 0xd5c17a83528e77 0x293618a84b885eb)))) (q (q (q (w 0x142a527c16b11c1 0x172c2874a5188a2 0x294e10686948b97 0x7a2287c8e70a1d) (w 0x201c0f44a558b76 0x295e18384aa900f 0x296634e812b0d7d 0x1fa252dc8c90599)) (q (w 0x1a943aa87e111ee 0x2b409147558f02 0x10a420048f781f6 0x26e41394a5d81e2) (w 0x245e0ca89169373 0x15ea52fc3b7074d 0xbe41aa457b85b6 0x28aa530c37d0f22))) (q (q (w 0x23ec16184211342 0x298e0b481e89343 0x2352532c37d1159 0x137c2b24a6780ee) (w 0x29a617c88ac89bf 0x1432535c2f71159 0xcac25c4a6d88a2 0x1943454a6f896a)) (q (w 0x15c34d4a7180b6 0xd12538ca710dfa 0xd9427a4a7385a6 0x29de032881894eb) (w 0x1ddc37e80e70db9 0x1c2407386e894f3 0x135425a4a7b8f02 0x1f6c169834689ab))))))))) (q (q (q (q (q (q (q (q (w 0x171c2b44a7d8f62 0x17d253fc2810b8f 0x7ea540c7d3000e 0x59c003814d0296) (w 0x7fc4d381fa9507 0x2a0a542ca23134f 0x1c2e94a838016 0x1c0e381800b0e06)) (q (w 0xefe2b083bf0a69 0xcc42714a878aca 0x48a544c4fd0a02 0x100a545c0c901f2) (w 0xefc4d14a8d8166 0x27221dfc29509b2 0x23ac29a4a8f852a 0x275e4eb855e91d7))) (q (q (w 0x2a4610181ad0c55 0x12d2549c4dd1469 0x9d226cc1ad09b2 0x14ca495c1ab1256) (w 0xdbc3d8453391d6 0x156c28048eb86c6 0x2a5e26884fc952b 0x1f2c35182170da5)) (q (w 0x2a6e0fb82789533 0x23c620188f1062d 0x1eca54ec0810245 0x14943f14a9f82ee) (w 0x1aa429286a69543 0x2a9616987609547 0x1382553c4510ed1 0xa441384aa98666)))) (q (q (q (w 0x2ab60d884b89557 0x158a22bc53908ad 0x272a554c5611552 0xb410049cb82e6) (w 0x6b426a4aaf804e 0x71418f86f09563 0x13c42a9855109de 0xbc400a8034838b)) (q (w 0x542c18152802b 0x5604380890382 0x13c201ac2c70725 0x7061058089891a) (w 0xbc611082230e05 0x8b22a8c2971375 0x156c4be45838136 0x2452378c2c30576))) (q (q (w 0x15924cdc4d11336 0x3a440f49bb910a 0x2ad61ed8ab38886 0x158255bc55b089d) (w 0xe3c166456189a2 0x2aee07b83fe9573 0x129a476c8ed08e9 0xc541a94abd833e)) (q (w 0xe0c0398352957f 0x114441686809583 0x2b0e17f849c905b 0x2b160b181db1189) (w 0xe52563c3e30d7d 0x52a564c2c3058e 0xe445384acb81f6 0x62c1004acd8702))))) (q (q (q (q (w 0xb045304acf831e 0x8e454d812294c3 0x8d41394a9b81a6 0x1db41b0876095a3) (w 0x2b56032876095a7 0x116a56bc5310599 0x119c22c445b856a 0x16060ec858088b3)) (q (w 0x19ea194c2b10651 0x34c3a5467b8a56 0x1b4e00586d28e97 0x262a549c1631525) (w 0x10fc332498b8882 0xefe0b083be8ccb 0x250a311c00d0c45 0x23ec1974ad990fa))) (q (q (w 0x268616589a0865f 0x185a399c2c10e65 0x1184248461788c6 0x108621089fe8923) (w 0x1c724ffc143149d 0x1e6454c471d88c2 0x251621f8944949f 0x3724b3c87d12cd)) (q (w 0x1b4a06cc0d9000a 0x10e44bb40dd82ce 0x25de0b18a348da7 0x40251ac1d509c1) (w 0x10141ff4a99800a 0x2b760e6882a95b7 0xbd256fc45108ed 0x120c50f4ae1862a)))) (q (q (q (w 0x1ed41b186a88907 0x1a241b186dc95c7 0x2b9e0ea81b695cb 0x2b9c0fd4ae9895e) (w 0x2bae16084e295cf 0x24d646e8a651269 0x2996234846b09f9 0x2bb63da82d30fbd)) (q (w 0x2bbe0ae853d0305 0x2bc60be81711189 0x1f7a24dcaeb0935 0xe542274aeb891a) (w 0xe5616182c7076e 0x5b2579c07306a9 0x1dc2bd4af58b52 0x34c06a8a4695ef))) (q (q (w 0x1a741b287a695f3 0xc5452285d295f7 0x1e42e94afd86a6 0x2c0603c88fc95ff) (w 0xe5c581c3150ff1 0x12d453784e4960b 0x29be24687dc89cb 0x291a583c48d0fb1)) (q (w 0x34c0914b098016 0xe141c0813a9617 0xcd619a804a8277 0x14054818304a9) (w 0x137429989da961b 0x276e20e85648a67 0x1f5e3e985250fad 0x2c43485251501)))))) (q (q (q (q (q (w 0x12d23ebc7d7000e 0x2c0a84b0f8362 0x372588c467000e 0x14943f34b138462) (w 0x167c2e84b158fd2 0x1e448883568ba3 0x2c5e479870a9223 0x27864f082af069d)) (q (w 0x2a341394b19889a 0x1e45054a8d81fe 0xac415e86789417 0x26242544679856a) (w 0x2c6e07b84009313 0x9d258bc53b162d 0x7fa58ecb130526 0x2c7413c4b1f843e))) (q (q (w 0x2c860358202963b 0x17a2591c0a904f1 0x1c4429a4b2593ee 0x9c2388caa9150e) (w 0x7645434b278472 0x76425a4b298e22 0x166c57a4b2b89ca 0x126e24d8a88965b)) (q (w 0x2b6a597c3070805 0x19c42e74adb8732 0x111442d85ce8ce3 0x2cc607f89a690b7) (w 0x1522599c2d30df9 0x124630b849107ca 0x1b2a59ac29104e5 0xa8a4dac9b50a72)))) (q (q (q (w 0x4bc3434b378516 0x19dc2ef8b37041a 0x2ce60748405136a 0x12a4183823f11b9) (w 0x2cdc10281ff032a 0x1acc2ef88d100f6 0x26d459c86770cde 0x3a420286bb0d86)) (q (w 0x234625e843f0d5a 0x1b1c468841f0d55 0x1b0c11f48d181d2 0x1b224dac0e90d76) (w 0xb6449e86f111a2 0x106c20e82cd0d9a 0x1aec36189b50832 0x27ec29f48d181d2))) (q (q (w 0x6540cf86b70c46 0x1a1c145820911ea 0x1dc03886b30d62 0x1ab4366804d00f6) (w 0x21824dac6c7087e 0x1a1c25e828b0426 0x26d4530812f0d92 0x10141fc83150d8e)) (q (w 0xb3420f86ab11a2 0x106c35d86c30832 0x1ab4074841d0d9a 0x12f43634861887e) (w 0x12ec27d84b70d92 0x6542eb888b0aae 0xa2c10488f50546 0xbe402680710d0e))))) (q (q (q (q (w 0x23741a783530d66 0x107c355840510c2 0x1aec3618419059a 0x3a420e86cd0836) (w 0x3a4225843f0d5a 0x106e21e86bc85f3 0x35435842f985f2 0x1ac2430c0d30897)) (q (w 0x1b0c00386c30016 0xe642e582668d87 0x99e20083fd01c6 0x1f2c00580070c31) (w 0x23460d58a228b97 0x26d600580070299 0x1eac00580070e45 0x1d6c0cf876a9673))) (q (q (w 0x2c003886a9677 0xa40db81fe967b 0x2cf63dc8b3c967f 0x1f1c00580070bdd) (w 0x2a060058a809683 0x16e60f585b90685 0x2d0e25d83070951 0x140252aca550ad1)) (q (w 0x14ec3ad4b45870a 0x16562208594968f 0x2d261698065068d 0xa8a2cac2d30b29) (w 0x1943d34b4b8416 0x2d3e25e8abc969b 0x8025a8c06f163d 0x7242a94b5382e6)))) (q (q (q (w 0x2d5e20385e696ab 0x6a25acc1950951 0x101c2f44b5b807e 0x2d6c0f64b5d8816) (w 0xfa44ae4b5b83d2 0x2d5e2058b5692bb 0x5ba5afc2ef0a91 0x660f481eb0032)) (q (w 0x26ba079c0f315a1 0x168c00c49af81ee 0x1cc55f40198ae2 0x2d861d2892095a3) (w 0x295a5b1c06d11a9 0x1bc43c4a57832a 0x133619284cc96cb 0x129a5b2c07316c9))) (q (q (w 0xc545084b679246 0xf9c1f4861696d3 0x298e0ca8a6296d7 0x8025b6c0790c55) (w 0x207a5b7c07902f6 0x1d0e40d866f0e86 0x186c4ae857716ba 0xc544b94b719036)) (q (w 0x2dd63a8811a96e7 0x295e13c8a570801 0x193a5bbc0ed0ad5 0x16742654b79862a) (w 0xc4618884b68997 0x1d2225bc31510f1 0xdd4399459d809a 0x1d36163874c8e93))))))) (q (q (q (q (q (q (w 0x2a5a0fec19503f9 0xc042804b7b892e 0xd9c5924301860a 0x2df64db8884964b) (w 0x113a50fc029143d 0x91448e4b7f90ea 0x2e0620e80e8923b 0x2dda5c1c20b12fd)) (q (w 0x67c2e34b7781d6 0x18402e85728b8f 0x2e1e26884fe970b 0x14025c4c3db089d) (w 0x2d5c4194b8b8702 0x2e3e10f84fe971b 0x8ba1c4c3891571 0x2ae61328261013e))) (q (q (w 0xd0a5c8c1711425 0xe3c31c4b9380b6 0x2e5620285628c73 0x62219c433099d) (w 0x14025cbc5bb04fa 0xd421c7c495071e 0x19142674b99860e 0x2af42558577063a)) (q (w 0x258c49984aa9737 0xbac2a44b9d88a2 0x126416642eb88ea 0x1bac29286ec973f) (w 0x2e8e02d81ea9743 0x2d125d2c3e30889 0x74414f4ba7892e 0x20ca5d4c27304f2)))) (q (q (q (w 0xd640494bab8ae6 0x7941008012975b 0x2ebe102804d02d2 0xa321a8c2cf06a1) (w 0x15c42c428d8ba2 0x9d451e82788ba3 0x6c459048598362 0x2c8603c8202947b)) (q (w 0x1a222e8c2090ba1 0x2b945044bb180ae 0x103c5718a089767 0xea504cba51766) (w 0xd843524305860a 0x7fa475c8eb0d36 0x1bd210bc1ab042e 0x6bc26a4ad595aa))) (q (q (w 0x2e96105888289ab 0x16b24dac1671369 0x135c1884bb38756 0x2ed602b86a48623) (w 0x886110822301b9 0x9c25dbc2870aed 0x1f4c5404bb9836a 0xa8c10486929503)) (q (w 0x2ef624c85009777 0x17a2179c4af05e5 0x92a206c40d0812 0x11842a44bbf85d2) (w 0x25bc5ae4bc188ca 0x2f1613f86889787 0x2d125d3c223174d 0x174a5a2c2230932))))) (q (q (q (q (w 0xb4c23d4bc78196 0x2f2e01f85729793 0x2f363d784bd0f61 0x2f3e1f0835f1041) (w 0x2f46003800b0c01 0x1cd43e6879b1055 0x13f40ed8a889057 0x17861cd85e097a7)) (q (w 0x46a5eac48f0a51 0x67c3f04bd781ce 0x294c3c04bd98f02 0x65425d863c94a7) (w 0x2f6e33786568c7b 0x1f6a5e8c7cf17a1 0xd8c3434bdd85a6 0x2f8622386bd17bf))) (q (q (w 0x1ed25f1c0570d29 0x13fa5f2c6dd081e 0x2f343da413b8276 0x255c3078994979b) (w 0xc5439d49958cfe 0x20341d983f497cf 0x123440e836b063e 0xfd6410881f0cfe)) (q (w 0x16ca0d9c4d10365 0x10a455d82731342 0xd8c35345b381ee 0x67c3f24be98f66) (w 0x2a8c4094beb8f0a 0x90a551c8270d4a 0x125c5444247848e 0x1f8458a8a6c9513)))) (q (q (q (w 0x12f45504a6d8fce 0x16be22885ae9543 0x231c07386eb0dce 0x53425c4bed81c6) (w 0xc4c1c6899697df 0x103c5724bf1858e 0xdbc3744ae595c6 0x149440e4bf38d12)) (q (w 0x7760ee833497eb 0x218219ac07b15fd 0xa3c0794861819e 0x1bc616286f081e7) (w 0x1cca539c43d14e5 0xb242694733857a 0x202e055880a89a7 0x257221ec43d1691))) (q (q (w 0xaf43a444398872 0x231653288c48e93 0x14ca215c42b1099 0xed41ca453382c2) (w 0x6960a281a4872b 0x2c3207cc0f91535 0x118c4d5484d815e 0x132e23184ca92bb)) (q (w 0x10ca266c4630999 0x2994171443388c6 0x11062208a7685c7 0x9d22d9c2970b65) (w 0x10fc4f549ab87f2 0x10de21b8a0893d7 0x52504c33515f9 0xaf42694015828a)))))) (q (q (q (q (q (w 0x10ae295842a89a7 0xd0a348c69117e1 0xb0c01a4a7786c6 0x354069814c806b) (w 0x1eb454f88129537 0x29b43ed4afd8f62 0x2a8e1b78aa294db 0xe9c1db82c70c99)) (q (w 0x7544da4aff91e2 0x158c3878ad6961b 0x9525a4c165110a 0x73c0da4bf182d2) (w 0x2fe625e87bc97ef 0x2fee27a85f714e5 0x12aa599cb330e09 0x27a456445098a12))) (q (q (w 0x24fc48d8535089e 0x8343514ac9883a 0x9525fec19f17b2 0x2aea577c24515de) (w 0x12f40444bff8732 0x300e0ed84e49803 0x192e044864b1025 0x1de2602c239029d)) (q (w 0x19e45424c0787c6 0xc50046798362 0x126e24d88c49403 0x155c2a9840f1741) (w 0xee180803a950b 0x1e143bc89650db1 0x2e861f187c28603 0x692562cac50935)))) (q (q (q (w 0x11c452a4047808e 0x71630b81c4834b 0x1c3230bc0e704c5 0x2f5e3c286ed17ae) (w 0xabc158807d06ad 0xf8c59e4c098012 0x302e1f187be967b 0x148c2b284bb0c95)) (q (w 0x20345518820981b 0x2fd43c14aa38cfe 0x303e3c287810efa 0x7a2608c1890305) (w 0x3e412a41e98416 0x204a07cc23901a6 0x1b3436286cb0a4a 0x288a609c6610d92))) (q (q (w 0x206c6094a2383b6 0x304e29d8443158e 0x18221a8c35906a1 0x3e43004c15824a) (w 0x17bc5fa8868982f 0x298c5934bf58bea 0x2e942dd827b04aa 0x8e4009820b0ad2)) (q (w 0x298e6098bf50196 0x2d5c4b788331105 0x123c593c81f16ba 0x206c3308c198a92) (w 0x1f343f487db162a 0x4c53187350f36 0x2d0405d80e094c7 0x22b445e82f705f6))))) (q (q (q (q (w 0x5c410b8355059e 0x2bf412a807302d2 0x1854330862f06b2 0x206c33f88211546) (w 0x298c5fa80cb0472 0x2ffc4e742fb9826 0x259422884050dd2 0x2a8e3ed87e1103e)) (q (w 0x12d42728a230c01 0x2c543f38aa30362 0x241c53182fb0fd2 0x154a17dc53b07c6) (w 0xa044bf852509da 0x220a511c7df0fba 0x17a40a989f704fa 0x1fd440e83b30bce))) (q (q (w 0x2f04511848d0fe6 0x19bc317836706d6 0x19fc410881f0cc2 0x288e17d8c0f1036) (w 0x154c38e81c91105 0x19bc20584070a92 0x1cd440d86710cc2 0x1f9c58a87db0f36)) (q (w 0x303c51187e90502 0xbee29d83e305f6 0x2842511ca49148d 0x12ec2b34a63919e) (w 0x148c202827b0382 0x207440f88830c92 0x2bf61058aa39036 0x6545fac27b11e9)))) (q (q (q (w 0x53451f827897ff 0x702607c0cb11f6 0x532487c813121e 0x304e13a82730472) (w 0xd8439583150f59 0x100448784490bde 0x2034465885d07fe 0x17642ed85dd080a)) (q (w 0x304c13d82a310be 0x4c10582fb11f6 0x3fc55185ee8893 0x4c10582fb0892) (w 0x33c5e3444987c6 0x13431d88548bb7 0xa8a42ac1230256 0x2eb43284807900e))) (q (q (w 0xc543d8808305a6 0x201c31d8a63060e 0x304442a893b0096 0x95422c816912c2) (w 0xa540ca86c90196 0x9e4605827b052e 0x3411c8c131372 0xbec00984430c02)) (q (w 0x1802025c4490fb6 0x1124025808381fe 0x1fd42318adc8097 0x18bc0e083670fe6) (w 0x19fc5d286491092 0xfa4246820b1036 0x11260098afd07ce 0x22dc41381310d89)))))))) (q (q (q (q (q (q (q (w 0x11241f18ba51042 0x1126009804b05f6 0x1b22328c1250d91 0xc8c31d88078256) (w 0x2e72328c6510dd2 0x1ec449e87e117b2 0x1f9c1e9843d059e 0xffc1838399074a)) (q (w 0x207c1ac84050802 0x1a0c30885fb1042 0x1e04328870907c6 0x141c1e9443d8c02) (w 0xba42a4852908ea 0x17fc1b982b7091e 0x1745c2856b0cb6 0x46c02b806500c2))) (q (q (w 0x18bc18f80fb0e12 0x207c330857d0c22 0x206c341867f1042 0x38c04a879b0e6a) (w 0x152c300843d07c6 0x1f6c025801305f6 0x27dc206404b8892 0x734044443d86d6)) (q (w 0x17a44fb85771106 0x1fcc3fa881d0766 0x19fc3178649091a 0xdac40d86611782) (w 0xf8c410881f06ce 0x208421e881e8893 0x1b941f1843d9106 0x34609827b052e)))) (q (q (q (w 0x1cb43c987c50bde 0x271c45b46518892 0xfc4b582650452 0x1b145bb85750236) (w 0x223c2f48705018e 0x30c1cc83ab111a 0xd5416783d707a6 0xdac41387ad00e6)) (q (w 0x18442bf835906ce 0x208440f86150afa 0x1e4c39686830ad2 0xf8c04a877d0f8a) (w 0xbec32884490bde 0x8e413c46518096 0x257c490465b8362 0xf8c11c8255015a))) (q (q (w 0x215622485ee904f 0x10f2487c65101fe 0xf8c07a86e5116e 0x1e4c396865110aa) (w 0x10f648784490f8a 0x2082224c42907fd 0x223403788eb1816 0x110c30080d30246)) (q (w 0x1802328c43d0096 0x194621e865101f6 0x16145e7836d00cd 0x3142ba856f0bd2) (w 0x26c2b54067802e 0x1b2460782548b0b 0xa4414a8bd102e2 0x12c17d8c130472))))) (q (q (q (q (w 0x12e21e8601001a 0x13422889470235 0x1ec418a83550fc2 0x1f9c1e982cf05a6) (w 0xffc1838399074a 0x208420283591422 0x1a0c308857d103e 0xf8c4b188e71266)) (q (w 0x1f6c02587810c02 0x12e21e86510e12 0xbee0a980171795 0x25d42be81bd0236) (w 0x9fc34189570646 0x3fc3c080f50dd2 0x1e6c39a8601012a 0x10f432887090f9a))) (q (q (w 0x2a025c04b01c6 0x34c446443d82e2 0x215618a856c8ca3 0x9e425c82b1029d) (w 0x306232dc65b0362 0x243e33f880d0a4a 0x5140a3896b0e2d 0x271e10488429277)) (q (w 0xd6448a894910a1 0x207c410880d080a 0x271c34349498cfe 0x74429949c78d8e) (w 0x1c724fbc1b311b6 0x25fc2a485530392 0x198420385250502 0x207c18f881b0cde)))) (q (q (q (w 0x5c40fd4a639042 0x17ac5df4aa3843a 0x25fc2038833164e 0x18441f18821103e) (w 0xa840d245eb8d06 0x148c25d8549157a 0xf8c13d85630aca 0x258c499881b0cc2)) (q (w 0xba423c41a5833e 0x236c0e881b295bb 0x1e7c39c8b7095fb 0xf4a54fc525153e) (w 0x10542a94b2795da 0x8e439344158a92 0x15343f185f50952 0x24cc10284150a4a))) (q (q (w 0x220c1ac86610cde 0x207c410881b12c6 0x9ec0258401060e 0x1c9e4af88fb1826) (w 0x1144202893314ad 0x1f9440f89630472 0x1c9c43487df0fd6 0x257e47d8c128e4f)) (q (w 0x504152890f0be9 0x13f252bc5370bde 0x9540c1818b12c2 0xffc20080ad095e) (w 0x9e4292861d080a 0xc5454f461d8472 0x8141038401082a 0x10141ac86610cde)))))) (q (q (q (q (q (w 0x207c410881b1106 0x4c52b861d0fa2 0xe6418a8b268c3b 0x101430883ff0802) (w 0x187452bc81f0d06 0x1c9c32d895f04f6 0x18761f189070096 0x26e2393c0c307a9)) (q (w 0xffc395895f829e 0x187447d881f080a 0xf8c30e804b1292 0x15762ae8b7c953f) (w 0x217c1028a6594ca 0x55242fc27b080a 0x1404541818b104e 0x20844418359040a))) (q (q (w 0x217c440827b0522 0x2a7c54988fb1826 0x18761f1804b0c3a 0x209e47f8147121d) (w 0x209c5f58b9d0fc9 0x1f7c5c6893090bf 0x17aa487c72d0efa 0x217c3c187eb0e72)) (q (w 0xf4c15382e9121e 0x18442ea8821103e 0x2f0433f86590d06 0xe64183881b0cc2) (w 0x207c20283ff0802 0x1eca2f5c61d0026 0xba448782d3104e 0xc541e98aed054e)))) (q (q (q (w 0x2f041ff84010732 0x19843088659080a 0x19fc40f88210baa 0x17ac009881b0d06) (w 0x220a2f5c3e30c3a 0x2d744b7857716aa 0xe644e78149055a 0x15245e083ff05de)) (q (w 0x2084330866f080a 0x209e292881b103e 0x54c0b48add16ad 0x12a40ca819b03f6) (w 0x10042a68543060e 0x24cc2028359082a 0x814330866f0c5e 0x19fc4b1881f1042))) (q (q (w 0x1f8c140897f1036 0x1f743e8879f0e72 0x10ca2a6c8270f06 0xc1c25584a50336) (w 0x24cc202831f0802 0x258c40f882108a2 0x1cf43f587850fca 0x1536273854d0fbe)) (q (w 0x1b2c18a813117d1 0x259420286eb0802 0x1534413881f1042 0x18742f5854d14ae) (w 0xa722a6c3e30096 0x137457785ad0206 0xe9c2af85630752 0x17ae202854b0b9a))))) (q (q (q (q (w 0x1bcc0c189611779 0x17ac05983a304aa 0xd641e982a705d2 0xe642028881063e) (w 0x10141ff83990e4e 0x23ec40f88211782 0x1a0c308881b0cc2 0xf8c30e804b0a9a)) (q (w 0x17ae44683168307 0x2fb4393c2990225 0x46c19685cb104f 0x1340398aa3014e) (w 0x1ebc1aa81b70c32 0xb4c2d7877f0e0e 0x16be167840107fe 0x27b40268b750bd9))) (q (q (w 0x1c1418b833706aa 0xb3c153872d0efa 0xe641ea83d3003a 0xcb4413800a8b97) (w 0x1cc0538aa30236 0xd542fa81b7009a 0x16bc3c1870b0f66 0xba42f585cb05a6)) (q (w 0xf541e980c3059e 0x100438788810732 0x24cc202835907fe 0x20842be86110cb2) (w 0x19fc4b18949103e 0x15341f18a930d06 0x14ec30e804b0306 0xa2c20786708307)))) (q (q (q (w 0x3fc30485f510d2 0x2594373454d81ee 0x22cc4ba819f17d6 0x18222d7c4430602) (w 0x3ec078886912ca 0x17bc0a08a628b97 0x1c642fa8869054a 0x2f5c29284148bd7)) (q (w 0x6f40ff822f009a 0x220c4ba8205032a 0xd645e088b30b92 0x2084330866f0afa) (w 0x110c40d86830602 0x25407a85af0026 0x153407185cb0bd6 0x10560c1804b07c6))) (q (q (w 0x8ba2a6c54d0305 0x21f45f7422f837a 0x1c345c28bd68b5f 0x16f454282150f46) (w 0x6f42cd81530996 0x2b944ba8883010a 0xc7c5e0882f1166 0x1984337857d080a)) (q (w 0x1a0c40f88210602 0x127c221893b1036 0x25405880fb01ea 0x15341f180e30bd6) (w 0x60c02584e7082a 0x53c0a58254842b 0x207c061840510fa 0x3fc2e983e312ae))))))) (q (q (q (q (q (q (w 0xc060c180e301fa 0x21f41148acb04a9 0x9fc20288610b92 0x3c438c8609103e) (w 0x6944ba441581c6 0x186438c85ef033e 0x69640f840501c6 0x38c5048991148d)) (q (w 0x14044e98ae68a9b 0x158c13d8883040a 0x2b6416183b9124a 0x694009854d12ce) (w 0xd6443e870f1102 0x1a0c41084050afa 0x12c0c18415103e 0x14020d2c301042a))) (q (q (w 0x213412a818b12c2 0x19a057c0a9015e 0x10244ca811b007e 0x1dfc36c86f7173a) (w 0x24ec3b9877d0f06 0xc7c341857d080a 0x10ca033c81f1042 0x1b3c25283230392)) (q (w 0x2eca20ac8c10e0e 0xf4c17383230556 0x7fc16788ad040a 0x1054382454d86aa) (w 0x19c2a6804d0236 0x2bc0ef8a93036e 0x1c3c56c8bc1060e 0x24cc1ac831f1422)))) (q (q (q (w 0x1014330857d0c22 0x206c34189631042 0x2c407d80f5103e 0x38c273893b034a) (w 0x854025854b0306 0xa72033c3e30602 0x5344cd856501ea 0x12cc4bb82b107f2)) (q (w 0x19c26888db13ee 0x12c48382150602 0xd52033c53b0306 0xe742f040b1870a) (w 0x69609780e88307 0x24f210ac43f0e0d 0x235a180c315065e 0x238220acb4f097a))) (q (q (w 0x2094132819d032e 0x1cdc2cb85d50456 0x1cda0cbc27f0412 0x4b420d454d909e) (w 0x1b2a2cbc0e90837 0x1b0434386ab032e 0x1acc35b86b90d5e 0x4a409681a50022)) (q (w 0x1dc09180fd01c6 0x165c074853b01aa 0x57414e8ac8832f 0xc5432789dd044e) (w 0x5ec1008a910c56 0x3f422c853b032e 0x165c03b81230252 0x65e07480d5034a))))) (q (q (q (q (w 0x3a40d2c1330d59 0xb7c48345bd887e 0x172e18a890b0e76 0xa8a2f0cc0d0ac5) (w 0x1b3c516827f0bae 0x2e042de86f71532 0x82c24684150e1a 0x1c2c22886f70e12)) (q (w 0x1ab220ac215087e 0x16f65c08519129a 0x193c1c0857b0ce6 0x2f9c21f8705082a) (w 0x14f422c88af0012 0x21e4074853b0e9a 0x20422f5c1971152 0x1054104864f060e))) (q (q (w 0x1c14345819f08a2 0x85421f86f70e16 0x17ac026806d17ce 0x65c43c80e91152) (w 0x105629e853b08b2 0x27744f4810d127d 0x2b8432788751532 0x1e43158315157e)) (q (w 0x116429d841502f6 0x21e4457800901d2 0xf344764415832e 0x17ae32583c7878e) (w 0xf342f0461d897a 0x2004151897904f6 0x1ff432986490bbe 0x4dc4a6844f06b2)))) (q (q (q (w 0x2e0421f80e90d5a 0x22a4384820b115e 0x21da1e6c43f1182 0x23041e68b170c3a) (w 0x1c14385820b091a 0x854004843f0e12 0x21e429e87490a76 0x17860cb88a901d2)) (q (w 0x21e445780090b79 0xf3c28545bd81d2 0x198440088d908ea 0x27e424583c70a92) (w 0x1c2c46085bd162e 0x14f429d843f0e0a 0x21e407483810c9e 0x21e429e87490bc2))) (q (q (w 0x28aa2dec0e9032e 0x9b41488a290586 0x2e042b2855f134a 0x23042f545e1915e) (w 0x1c2c58b84bd091a 0x14ec21f87090e0a 0x28d42f088770a7a 0x1d2429d82150012)) (q (w 0x81459080e90a7a 0x1e420a817b0402 0x17ae0cb88790b7a 0x1a1400382911691) (w 0x17ac1c0857b043a 0x1e459082010356 0x14f43a485bd02f6 0x22bc00480e90a76)))))) (q (q (q (q (q (w 0x16f620a819710f2 0x12e44b6826d127d 0x27a422c85eb862a 0xdec1ba8875065e) (w 0x16f418a864f12e6 0x65c4578879082a 0x2db20cbc00901d2 0x1ec511432f82f6)) (q (w 0x16f621f85d2882b 0x1c2230ec43f0e09 0x2364528464b887e 0x204c4118661079e) (w 0x22c41e643cf878e 0xf3607488790e9a 0x3fc35cc2391371 0xf1c33488128ee7))) (q (q (w 0x1c2c4608b17146e 0x21dc25e848d087e 0x85429d88a9079a 0x10f21e6c61d0c96) (w 0xf14315892d0a62 0x21d41a583a3017a 0x22c4356894d089e 0x3a443c874d115e)) (q (w 0x14ec21f8b811422 0x2f60cb85bd079a 0x8e413c8a350bc1 0x21e43a688b101fe) (w 0x16f429d80bd01d2 0x2c5c1e740bd832e 0x123421f870b1182 0x187429d8215017a)))) (q (q (q (w 0x2e0450840bd8c96 0x16f405e831513ba 0x21e429d8907032e 0x85609b82f8817b) (w 0x19a44f088cb12e1 0xf6c4698813060e 0xd3a1e2c48d097a 0x24fa1e6c2af0562)) (q (w 0x26cc0b081db1236 0x277c27043cf883a 0x1d3420e89b3079e 0x177c39b443d81d2) (w 0x1ff432986ab0d6e 0x169452345e18fde 0x4b40cb85e100f6 0x2f443e812f0252))) (q (q (w 0x14ec21e844f06b2 0x257a2f0c0e9083a 0xffc1a588f7148e 0x113c43e80fd0802) (w 0x2832325c0e9083a 0x17842f7465381f6 0x21d432981970c96 0x21f429d843d089e)) (q (w 0x2f4074841d1102 0x215408f83008bc3 0x113c1bd88ad0bc2 0x2f429d8197087a) (w 0x1804074841d1102 0x10f422788750ca6 0x220443e853b032e 0xc0605e80e9083a))))) (q (q (q (q (w 0x106a21ec2c71331 0xc0605e80e90602 0x17bc2fa85250789 0xf1643486010c32) (w 0x22cc359819f11e9 0x1d543f786b70d8e 0x4a4097804d0c46 0x3ec2d28651025a)) (q (w 0x27740cb80e9078a 0x2f429d89070602 0x28441a585a48603 0xc04227812d0d62) (w 0xc0605e819701d2 0x2f417cc12d05f1 0x2f2180c0e90602 0x16f205ec3010b2e))) (q (q (w 0x2bc50a4301832e 0x22ac04688c90de6 0x1c9c00540af86aa 0x6dc2248aa3014e) (w 0x12409c85b301ea 0x29ac1aa80af16ca 0x253446f853b079e 0x22c40cb841d0a32)) (q (w 0x3a41c08733115e 0xf22057c301017a 0x1ccc4578b19096e 0x1f21e2c0e90702) (w 0x241c5f38a61042a 0x76c0ea89ab01d2 0x4dc046813b0936 0x29a424c807d145e)))) (q (q (q (w 0xb3420f879114c2 0x22c41e285190832 0x22bc07483810e66 0x29a40468a948277) (w 0x4ec42a893d00fa 0x22c41c081970a76 0xf1428c8419115e 0x23607480bd015e)) (q (w 0xa042aa83c70cc5 0x1bdc58b870b1182 0x26d209dc877087e 0x9e405a81ab0176) (w 0x4e4065813b0472 0x2d9451783f707f2 0x29842458a690932 0xc0430e81970f22))) (w 0x1064166841f080a 0x22c405783c50a32 0x14ec45783810e66 0x2ee05e80e9011a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073939),(7,80274013601808),(9,11677712430),(10,5517063027102662613042349071278094),(12,747746615026334872448526532642),(26,1008923428546789520),(29,8892123369431062618246),(35,3689686616602887684139),(37,8855473083909187313758),(42,1026942224498704541),(51,1035928528602538078),(65,1080966725309087856),(68,1657386792527913008),(70,8486434619646251614303),(87,9335088443023064023135),(88,1085481322938507406),(93,8634112168222101061727),(94,131956831871071),(108,100066162573463),(110,1026919683100868776),(116,1835103),(121,102816485187731),(124,842273747377578131),(132,3166841946426044148032764345845681046144917530),(160,9798991907),(165,106663836270726),(166,106664104706182),(167,106664641577094),(168,15234908294),(169,222108060057634),(170,106663970488454),(171,106664238923910),(172,106664775794822),(179,107214464712872),(182,161631296610310),(183,161635054706694),(187,1135020363647705166),(192,100067437764751),(193,2332724717515814161207132285911046),(194,1035927981128999046),(201,905332938320978086),(203,12282028127),(210,123705662611486),(211,10994736874783114616842),(212,10994736881380184383498),(217,76473450479738993033724076),(218,128654538801323),(219,128655344107691),(220,128655344124075),(224,1657386792527913007),(226,4237642504136466491769223306672095225784582178),(238,15906078861),(244,1360149213027319846),(250,100067639132328),(254,792729752825872427),(267,842269349196734606),(272,8892357563211104788625),(278,168229171781650),(279,4206308036809350012946),(285,1094477526070542490),(287,8412728729037776216258),(288,1089971177462849682),(289,1089973376486105234),(291,1103514962096447634),(293,103375628089506662567280710),(307,66498373085891165921099818),(326,37480390031619712386088988),(338,9798991939),(348,14794739153262386675778),(363,12027736546106405347334),(368,126457663258823),(369,72846340956976084891861126),(370,8486439136441897910466),(373,113652235435006656753975369),(376,8892141388778314014750),(377,130305953980587),(378,8412647653798116016270),(380,123709890486367),(381,247607956756606848324866293775),(386,1049431081818857606),(389,1486230763086635018),(390,1486246156249423882),(392,1139539912234213546),(395,128656686547147),(401,51681006321693),(404,1026942225639629000),(406,111611974123661),(407,8634008573885799587975),(410,932341339932188702),(420,596758434119240261596547211430),(424,932356183070220359),(443,8892357580805304344770),(452,8892357580805304238225),(454,9298240006267967611082),(455,1085494517279621265),(458,8855450582408893153424),(463,1522279351851835410),(467,133055135768722),(472,1058448728716075162),(479,1139543762403811501),(482,76171219002312391210025055),(486,13960339651),(502,1657386792259280913),(503,128108138799316),(504,15034163352),(506,2515301075337719083077889872822338),(518,123314123386407213708361757),(522,932341340804628614),(525,123708883853407),(528,1139544311555858619),(529,32040223775792190040850442),(531,13651113095329265180691),(533,76473524289237686672859340),(536,9335079443521531822237),(537,4575296993366718644258),(539,12987642848257789526113),(540,193520556695625),(541,1585320401054597151),(542,133056813564109),(544,43433863667734),(548,139102315061402),(549,824246153184993426),(553,194620672491619),(555,73753441168069977045385394),(556,1859767),(557,16242262243),(566,16443482301),(577,1049448126799470726),(584,930968692754622515673381224482),(585,113652309221987349571502152),(589,76171219020333934464827560),(590,131957033337000),(603,129206240657503),(613,4132561623149539852322),(614,307042076882487431396084695084),(615,13429788193594314162220),(617,8892389116998885998797),(618,1085496717980688557),(620,1139539913509036205),(623,1139531665762648237),(624,1080994218401956012),(625,1135037413930401964),(626,9298240006267967209642),(644,109412029908191688335450154),(647,1878064824006098994),(651,139104529899677),(652,1085491220020134095),(660,113652751979875015265550420),(665,1139543762806472877),(666,134706416484532),(667,9798991973),(678,2213875027614258929690),(680,139100771664029),(685,8892357587952331268290),(686,76473450448211047400054960),(688,1139544862318485692),(692,3539038),(693,14351864145614343323654),(694,1035941727305842822),(695,14647012050793696149510),(696,213311967035426),(697,14942159955973048975366),(698,15089733908562725388294),(699,224856839127074),(700,1139543211977146575),(701,1085481323139809415),(702,3514655),(703,3547451),(704,130307833077937),(705,168229171781655),(706,117570471157442691138142214),(708,3514641),(710,3416349),(711,3514653),(712,3383583),(714,3800385104238740717582),(716,3547423),(717,216060746104866),(718,96768767647759),(719,220458792615970),(720,3187015),(721,3186983),(723,3186987),(725,12322848430735546228806),(726,307039356319737415769300418588),(727,8670987649119111233670),(729,139104462790813),(730,129206710821018),(731,3481903),(732,232756908816962640674497576974),(733,3547439),(735,3186995),(738,3350835),(739,3948026603128125538351),(740,423371354281492506),(741,73148682988747097684164743),(742,134706416476306),(743,1711436585595797564),(744,3468258127675641741329),(745,86871217586206),(749,824242854582861854),(751,3547457),(753,3285329),(754,3318091),(755,14942313105852063088706),(756,15052993570294320398402),(757,4949502225542595410079590928310427),(760,1053945129088696474),(762,133050705952882),(763,3023183),(764,3481935),(765,3514703),(768,131951194325104),(770,3187027),(772,85771705958428),(774,3383639),(775,3449175),(776,3514711),(778,508960090515767375),(779,11584825526706189361181),(780,128652659441770),(783,4280113052794485407824),(784,34155991763781452579864624),(785,70729798241776068778418319),(787,1135007172125270109),(789,1053944579131490446),(790,131953073455153),(791,3449191),(792,3481959),(796,1085497268072161425),(797,131951059410991),(798,71635164107590728847581198),(800,132506990485703),(803,123157785215034),(806,1053963272909848730),(807,1085491219147604103),(808,7637776301465502171283),(809,120960574546067),(810,873778601589260334),(811,14020088508102268911676),(812,3449203),(813,71032730672954528108855430),(815,15705358563),(818,1540294299177181203),(819,15637995687),(821,16443400371),(822,1824012830639751234),(824,563013181648896060),(825,623994626214575619725585899720),(828,76171182131326297667141807),(829,139104530301141),(830,563013732344250460),(831,3440734),(832,3473502),(833,3506270),(834,623994626214575619725585907912),(839,4612208498113818460254),(840,1135040162776760525),(856,10201743494),(860,76473192009125538680750227),(865,98967590600856),(873,1585329197751697487),(874,8744783628215627874498),(888,9298244509318174744777),(889,626470506145563411690359947458),(897,810742502202261534),(903,1139543762806735053),(904,76473487395749536770457772),(906,12215009414),(908,102264380375098),(910,31738103172507354574192674),(911,100066229723152),(913,113259496652878),(917,1053958323832209555),(919,29058629680),(921,126457797533901),(923,175925820260381),(925,1058470170803519662),(927,1135006073687965820),(929,563003286044246076),(930,936862535436583047),(931,138550679412765),(932,126458938384589),(933,10671546515),(934,133056008151245),(935,4612194984014522048529),(936,123615100291544634567647238),(937,1747451634289860642),(940,562982392235900954),(953,9335106446426457358483),(964,13577366650333239574576),(968,9298244509318241714380),(1003,9298248983227028275317),(1014,13429788191944845393964),(1016,12322934004627232383050),(1017,196819561537603),(1018,196819561537571),(1019,113813010628689),(1020,113813011112078),(1021,1612398074985767010),(1023,11142049619144025038865),(1025,2629919),(1026,1035951067181686880),(1027,131952066830448),(1028,19260735536),(1029,103366643605651),(1030,3449209),(1031,3088705),(1033,1693417239149863000),(1034,3579064710499651502097),(1035,13429788193594314203180),(1036,51679127060494),(1037,3383390),(1038,522479686094930008),(1040,53332622901328),(1044,8855148803293056737310),(1045,8854941604723439501356),(1046,4243233078744483151910),(1047,129207381934287),(1048,15839617219),(1049,1819509228327788578),(1050,508963389050585136),(1051,8412670175645416308881),(1052,1058448728514674830),(1053,37480722275698114281439266),(1054,115462278439071),(1055,1080949679992578107),(1056,114363101986887),(1057,11142315338119512449038),(1058,9335151511563212128460),(1059,1657386791252656176),(1060,15200626076827186233392),(1061,1094481374629748870),(1064,1139543212648366288),(1065,914316493377355804),(1066,1058472370161959046),(1067,1139543212648317130),(1068,76170997447705630625464474),(1069,37783175050994961982619708),(1070,3514721),(1073,86322065752122),(1074,3416379),(1075,102816283967647),(1076,138548264091772),(1077,123155101302880),(1078,1026944424931295426),(1079,139102114128026),(1080,1630433364417462346),(1081,133056679387341),(1082,8412728724089973891266),(1084,13825720415),(1085,878304192523108507),(1086,1802435),(1087,199018786103370),(1088,16980418780),(1089,6308724784),(1090,1139536064882999490),(1091,15033876569),(1092,2892119),(1093,3416445),(1094,932341340804694166),(1095,14315123807345938333762),(1096,16980418748),(1097,133604220297363),(1098,53332622934096),(1099,102815008735374),(1100,13556752411),(1101,1058448728581857446),(1102,123615100178952994078932998),(1103,1062978718233223343),(1104,139103322128538),(1105,3383631),(1106,2892111),(1107,121508719665298),(1111,15369224287),(1112,13087522911),(1113,138548934582331),(1114,68725785362461),(1115,1035930179346415677),(1116,1089973374874959933),(1117,8929278090550621724846),(1118,1612350795918393382),(1119,8633787858466026315806),(1120,8929278060856559296542),(1121,8634085096041432768608),(1122,1085497268004847784),(1123,8486340030308973068315),(1124,132505715417264),(1125,3481969),(1126,129206173802669),(1127,9335110971469111836861),(1128,846779546028318867),(1130,1040445877024571527),(1133,1139543212648317098),(1134,936862535503962271),(1135,76473450479740094625972418),(1136,30225580658760535538483206),(1137,32342455320769489149247494),(1138,1666400589322141746),(1139,3416435),(1140,11142315338119445266446),(1141,1080977169931051089),(1143,15503982688),(1144,128656954998938),(1145,1134993975368638494),(1146,270242369075757070),(1147,116009148244110),(1148,100616455241779),(1149,1597594),(1150,936862532081139847),(1151,1666400589322010674),(1152,120960373448863),(1153,1080963428250878096),(1154,15034163405),(1155,16242229475),(1156,1711436585663037499),(1157,129206509420686),(1158,72846488503903778604712080),(1160,932356185352691847),(1161,1058448728581857422),(1162,1139544862318485724),(1163,1360181105307025455),(1164,9335079437474352136386),(1165,134706416525492),(1166,139102986346675),(1167,111834973357709642949214290),(1168,120960373448851),(1169,3481963),(1170,8892393619499203035336),(1171,139104060407989),(1172,851282596235452572),(1173,842269349196808334),(1174,1139531663749259406),(1175,96218677321870),(1176,175930249535536),(1177,3416427),(1178,72846267066411499455242374),(1179,1085491219147604166),(1180,120960843423946),(1182,129206576603334),(1183,139104597319868),(1184,819734300173000719),(1185,8634067133876638679234),(1186,123623216890462264161845258),(1187,7505387856700126030729720984199195),(1189,13356005721448725102666),(1190,8412728726838417309849),(1191,132505110650929),(1192,10551960980964509982742),(1193,139103993348301),(1194,1139539913509298381),(1195,51679127093270),(1196,102815746965565),(1197,13577312604388730871887),(1198,277331515939597768003812868140),(1200,1035925232752582790),(1201,3407966),(1202,563003286044213277),(1203,8929278094948735500492),(1204,193520556769360),(1205,423370803921633306),(1206,9298240006267967496396),(1209,114363102478471),(1210,423371354281426970),(1211,1085497268004839597),(1212,1612350795918622790),(1213,500916249433730844048614312445708524388418),(1214,9298244509318174605513),(1215,68725785452592),(1216,1139544312227045589),(1217,121502545199184),(1218,1058469621786099919),(1219,132506990280809),(1220,13356433585953380851754),(1221,1288072926217846801),(1222,1630361895557636173),(1223,113813011087375),(1225,102816485294234),(1227,133055672647882),(1229,1139543212648267957),(1230,1049465718582927530),(1231,132505111232621),(1232,139102516641946),(1233,1139539913106481325),(1234,1139543762471190740),(1235,873795096478564498),(1236,21476286524),(1238,33853797224887238302990370),(1239,1058466872604188829),(1240,534850549461060152197859377286),(1241,1139543762471190745),(1242,1026919682631098536),(1243,132506990485680),(1244,9335106446426121814170),(1245,9335115476166841483452),(1246,103366643826845),(1247,12987070831177568550941),(1248,213858098929670),(1249,8929066404872709161106),(1250,1139543212648243401),(1251,91282533141757310917795854),(1252,8929070911221921120426),(1253,792729753027223687),(1254,1058449279075868826),(1255,522480785271013458),(1256,1139540462862180509),(1258,626470506330048875623198916802),(1259,139104597278893),(1260,103366643761311),(1261,139104060448956),(1262,9298249016216605442255),(1264,1035947225267167434),(1265,129207180632271),(1266,8892380109248801398926),(1267,33853612518726032263757840),(1268,134705946730703),(1269,123623216890462264161968142),(1270,846849518089057878094476066888),(1271,1139543212648300761),(1272,1040445877025063113),(1273,9335115471769533120691),(1274,8486322025257252274310),(1275,76473487400253688703828142),(1276,9298244509318241714379),(1277,1094477525197996179),(1278,990907379427532979),(1279,255045873673460613462607675402),(1280,19949416075656205592248326),(1281,1630397080533745738),(1282,1666430276136091730),(1283,932341891634348177),(1285,1040445326933483655),(1287,896312544523829383),(1288,14765605011),(1289,8633913992795529773222),(1290,14564368538),(1291,936862535235526815),(1292,7748560355297534009498),(1293,226505905602640),(1294,15637995688),(1295,1049465169229701263),(1296,1040428282691272873),(1298,1085497266528559277),(1299,69823878752919380542677186),(1301,9335079437474217869466),(1303,1085481323207401670),(1304,1103514961828012178),(1305,181975885643810),(1306,1080994218401956011),(1308,1950085030084952078),(1309,896344759033901351275193958474),(1310,8670811983992216232071),(1311,106664641618054),(1312,14020088509751536091181),(1313,247607957383796146830655438854),(1314,8633913996643820224647),(1315,873794544776364166),(1316,113812541137055),(1317,8265082711149895884847),(1318,129207784562858),(1319,4746529559774594979481672800354320),(1321,8855274904080005603375),(1322,423364756406353958),(1324,123155973406736),(1325,72846193324476700395323568),(1326,139101778206877),(1327,133055739748498),(1328,9298244509316563935374),(1330,9335137990316284944560),(1331,1040445877024710791),(1332,128108541304966),(1333,126458401448070),(1334,916151800327122249307646722098),(1335,1089997561312190569),(1336,927828394320977935),(1337,1504258905759932430),(1338,13577312602188029493265),(1339,100948885029553636389298190),(1340,7600896314770914394139),(1341,8855274911783164182555),(1342,827016490278240978391689412622),(1343,563001634427650090),(1344,1089970077414260850),(1345,8412526042313250930856),(1347,1139543762470928564),(1348,76171219020334484220641449),(1349,842260551761551502),(1350,111063292403859),(1351,76473487157030168680571050),(1352,837765749569536142),(1353,1139543212312354989),(1354,72846340947976033335263408),(1355,1139543212648366256),(1356,837756402579759239),(1357,873798944500736151),(1358,62266099893248066636087430),(1360,8929278042715557077101),(1361,1085468127255675049),(1362,113261912318023),(1363,1035927977571737699),(1364,9335151511563211866284),(1365,1139513522210095274),(1366,1058470170803527855),(1367,96768768532615),(1368,1085496717980590253),(1369,6510313560),(1370,14563418204),(1371,72846193360509896266252482),(1372,94904883147790148037869610),(1373,120960373448861),(1374,13355929156955920621615),(1375,129206576603278),(1376,1013423729169260689),(1377,131957033410728),(1378,76171219020333935337275560),(1379,15033630809),(1380,626470808745984729164719489168),(1382,8892344068353730928655),(1383,128104850071694),(1384,1058460275534323857),(1385,1080977172481187921),(1386,927841589400035343),(1387,76473598022154291630325941),(1388,1053963273178300620),(1389,10335526995),(1391,13208386729564038815782),(1392,8670996649171003588750),(1393,9298086833846011830353),(1395,8744810635517526139046),(1396,130305752514731),(1397,1135033558256984169),(1398,1135033563760001095),(1399,6973693518111499796614),(1400,72846488521905530851418279),(1401,936862535235526801),(1402,215507366371334),(1403,1085481323139948679),(1404,7158160955549053804686),(1405,8265069165717538734161),(1406,76473450479738993235148974),(1407,1089999766509797522),(1408,936862533691826311),(1409,129206509445262),(1410,594282251513967602572738035854),(1411,1053968764226060393),(1412,564559297458000805908477755526),(1413,824246153319178382),(1414,1067478468093370536),(1415,1062978719843836079),(1416,124806650757288),(1417,8412557571359201657000),(1418,1135040163111411824),(1420,1035951623917658314),(1421,120959836577949),(1422,68915671624569631903293594),(1423,1085463728873414798),(1424,932341341542989959),(1425,842270998262898835),(1426,2292159902540046377451316576657442),(1428,76473487395749536770457777),(1429,9298240006267967250602),(1430,3689556004516642701318),(1431,14094123083),(1432,7158178970498392998043),(1433,1035941174596657182),(1434,1139513522210095258),(1435,175930249445405),(1436,927840490828922958),(1437,1053944579600277547),(1438,1008905284121591897),(1439,70729023428980979902242951),(1440,1035926881885814886),(1441,1630433370859986986),(1442,1085481323140030609),(1443,16308977722),(1444,76473487400234445102874805),(1445,175929444237359),(1446,8265069139324829949967),(1448,1085463728873529489),(1449,792729753027199111),(1451,122408351372412926619615298),(1452,1630397080600928330),(1453,747805852612901954708832616486),(1454,123315045737123898500644930),(1455,1693417237471961161),(1456,133605428256915),(1457,1040445877024596103),(1459,1914089222441812010),(1460,129207381909651),(1461,37783101318063511738794018),(1463,932345739992227975),(1465,129206576603271),(1467,117570471193471488694116358),(1468,1085496717913743495),(1469,9335137998015349260457),(1471,68917073743777711762563266),(1473,563012082136997935),(1474,122406174417886809864421391),(1475,1139543212648169648),(1476,123709823778905),(1477,1085495068646301872),(1479,1085497266528444561),(1480,70729023460506727251017897),(1481,100948774286038799349047313),(1482,139104597016669),(1483,8782535928374583770026730609524770),(1484,936862535235256395),(1485,492749472607348386295151917373951203164194),(1486,4243233078744483184682),(1487,72846377841457033391915177),(1488,138553498501209),(1489,11142189231282564972561),(1490,62128715694127),(1491,1085494517682217105),(1492,9298001285247925452954),(1493,247607956941092303460135682054),(1495,51680335159311),(1496,5756032695184325312527),(1498,8855085735302731653135),(1499,1842027227269840925),(1500,8633923006042299809964),(1501,1441251945980854319),(1504,25233760344),(1505,309515236545922659105995464738),(1506,702640710801121296),(1508,1612345298024783910),(1510,9298240005716868702286),(1512,1080962878159519856),(1513,9298244509318241558704),(1514,931043344219136124505633226825),(1516,8855491099955487432747),(1517,15200680128819680215100),(1518,1080990361922953287),(1519,684626314707738703),(1520,106393072869272050417254492),(1521,6862837345655286128655),(1522,9298086840441269624910),(1523,1058470171139063982),(1524,8929151952371149709393),(1525,9298212957725321977899),(1528,100617260548135),(1529,8855139796093801996316),(1530,851206721006551054),(1531,128654740144299),(1532,8634085101539662078048),(1533,34155991790795353158451214),(1534,594281947880267333963476230187),(1535,851274341038809102),(1536,13577366650333239762992),(1537,76171182140359338062487722),(1538,873801144329461894),(1539,123157785288762),(1540,932352336927637648),(1541,131956428636249),(1545,7158183480145871061126),(1546,716156463190425628),(1547,72542449083416267602313328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2578003,get4 s2578003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2578003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e453481f31529 0x2ec25b8855127a 0x146420c808d08b2 0xe040cb80af078a) (w 0x22bc45880bd01d2 0x19cc23489f8811b 0x1e442348684815f 0x23244b082548177)) (q (w 0x28541d380b307e6 0x285c08f812107fe 0x21f44a68a6b06aa 0x65c20e88810a32) (w 0x23429d87490702 0x27e2065c0bd01d2 0x278418a80af0606 0x47c17c8518823f))) (q (q (w 0x3a41c0808d0196 0x11ac27d408d817a 0x106c43c40bd88d2 0x23629e808d01d2) (w 0x32e046843f0de9 0x47e1ba842b10e9 0xa2c32b41218702 0x65e09686b48277)) (q (w 0x236065808d01d2 0x1db2065c94d0d69 0x3a63b0869307da 0xc5a10ac4bd0951) (w 0x1dc09142f9864e 0xdd616f890a8603 0x13fa198c3310965 0x2344bf43c595ce)))) (q (q (q (w 0x2b8c5c986a8878f 0x1d0a1e4c08d0f6a 0x2344c143cf811a 0x10fe04688948837) (w 0x206a24ccbf90f7d 0x87c10044b7811a 0x169626889b68b2f 0x1c222dec1250d7d)) (q (w 0xca2f0c6fd06c2 0x23422245ef82d2 0x18760468882888b 0x372325c08d1749) (w 0x2a22331c2370356 0x198c139466982b6 0x212c2f8466384ea 0x126624c87c28ce7))) (q (q (w 0x186a33fc08d0cfd 0x13444dd4685896e 0x23408c46b39122 0x476046811c8233) (w 0x46a1e9c08d07a5 0x234223411b811a 0xf5e04683d6888f 0xf521ecc08d07b1)) (q (w 0x23442443d5811a 0xd0e04683428e4f 0xd021a2c08d0689 0x2341a34341811a) (w 0x1d0e0468818868f 0x25423aac08d1169 0x2343474791811a 0x15a604685688d1f))))) (q (q (q (q (w 0x1a0a3f7c08d12c5 0x2343404683811a 0x1ff6046896a8d03 0x255a125c08d0495) (w 0x2342d54801811a 0x4e04680128b57 0x29f2408c08d13d9 0x2344104819811a)) (q (w 0x207e0468a7e9037 0x273a410c08d1059 0x23430f4823811a 0xc8e04683228c3f) (w 0x16e240ec08d1039 0x23433e45b9811a 0x19c604686708cfb 0x171a2e4c08d0b91))) (q (q (w 0x2345c145c7811a 0x209e0468b9c904b 0x2eba416c08d14a9 0x2344ba4849811a) (w 0x174604685d0909b 0xfd2427c08d17c1 0x23453b43f5811a 0x218604689be90bf)) (q (w 0x188243bc08d12c9 0x23442d4621811a 0x19e046806690b7 0x1852025c08d0095) (w 0x23441a4615811a 0x53c0138202811b 0x1b2a126c239049a 0x7fc0094835826e)))) (q (q (q (w 0xf5a43cc04d00b6 0x21ec47d48838c22 0x7fc0148184912b 0x7ec50f81fe830b) (w 0x1cdc401811a9153 0x23542fa48ab81ce 0x22be09886ea915b 0x1924223832509e5)) (q (w 0x1a9a458c3670c36 0x29c08948b58426 0x234e073811a8227 0x286a46bc0f71639) (w 0x6c52148d98b22 0x7b40f580990086 0x16642dd811d0236 0x243e26e8a2491db))) (q (q (w 0x1fb2452c8a5088d 0x1faa49dc19f1262 0x23b41514949897a 0x3242fa48ed8bbe) (w 0xd3c3d940c9819a 0x255e2cc856892a3 0x18724afc88b0fdd 0x67c3fe4961840a)) (q (w 0x259613d861c92c7 0x14a21f5c3eb0d95 0x15dc32e85e905de 0x1874330831f040e) (w 0x152c25b881b1566 0xf6c39c879f0fa2 0xeec2b1827b0752 0xeee1f587c1077a)))))) (q (q (q (q (q (w 0x24f21f5c28b1695 0x1ffa17ec2fd05ee 0x5ec41c420d841a 0x1ffe0bd8b208a53) (w 0x23c24b5c2391645 0x1bca4b7c0ff015a 0xb1c1c384d3092e 0x2e7c4ea44d38582)) (q (w 0x25d610e801292e3 0x25fe2fe85990235 0x24a4c1c0071611 0x4b436441dd83ba) (w 0x6160c281fa9323 0x44e07a811307fd 0x4a4cac9a70025 0x18fc26749998406))) (q (q (w 0x148422c84569357 0x7340e1826488af 0x273e216870e937f 0x4a4e9c53d0ed9) (w 0x134456c49d59072 0x25fc1a149df89b6 0xff4515830701c6 0x2786006800e92ff)) (q (w 0x27424f6c307068d 0x15c08d49d189ba 0xfdc1fc80b49413 0x28560268742941b) (w 0x287e26888311375 0x11d2511c8cb0d01 0x4dc35e4a2585a2 0x28b610984f29453)))) (q (q (q (w 0x211e34088cb108d 0x154a1ecc61107b1 0x15f408d495f92be 0x1fba51bc0650d06) (w 0x524255450f8a1e 0xe1427f4a43828a 0x200e401811894a3 0x1a0252ac4970a01)) (q (w 0x12f44af4a579246 0x11dc318868094c7 0xd541878a2694d3 0x1ad2513c83706a6) (w 0xc4c44f4a77826e 0x5fc59044d789ae 0x14041a68488913f 0x82430e434d8402))) (q (q (w 0x26ba53fc27b14fb 0x6041aa49af80aa 0x9ec4b041818912 0x7bc5fe8a52950b) (w 0x66c4704a5383da 0x46c132803f002e 0x2194341857d1002 0xf842f448e18fde)) (q (w 0x116c24443dd87ba 0x33435a4a898a72 0x1ad2565c88d153f 0x9fc2a64add824a) (w 0x8143ad80f10dae 0x2c841008839032a 0x153603d8acb01c6 0x1ec2a680311215))))) (q (q (q (q (w 0x2b8e207843e8a9b 0x7d459f8581124d 0x16063158173125a 0xe04349874f0ed9) (w 0x1dc45718763025e 0xd6407886d70b02 0xc41ab8a1707f2 0x1ec565875b0c56)) (q (w 0x2b2c07e854d0ed6 0x153407d87148a9b 0x16043a5888c8b03 0x21322a6c54d0e2a) (w 0x654426458184fe 0x9fc109861c8e97 0x220e44186828e9f 0x141429f492d85a6))) (q (q (w 0x206c0cb88868a7f 0x1d840cb876306c6 0x4ac35a454d8a9a 0x15362a686931597) (w 0x15c233ec5250cf9 0xffa572c2a3041e 0x20c6094ae78202 0x2f42584c17b0f3a)) (q (w 0x5c45848291052a 0x2d41cc88229613 0xec43f0860108a2 0xf444114b178fb6) (w 0x1f8422888211002 0x2c5c071826d09ca 0x1f9c58a8c170e12 0x2f44124853b08b2)))) (q (q (q (w 0x5c40b487cf1626 0x5f43ed8b0902f6 0x75c3ce8b3087a3 0x9e2272c3d103a2) (w 0x7442728b09849e 0x1e7460943d187a2 0x5ec04183d102f6 0xf4632c8a6c8107)) (q (w 0x7ec134867f0e22 0x19fa272c2291136 0x1ec21e8cb2907a2 0x38c18387090b2a) (w 0x12e4026807500f2 0xf4441c81b1139a 0x8144b289070fb6 0x1396114815b09ca))) (q (q (w 0x75c0ec84b507a1 0x13945e881ab03f6 0x20c29d853d120e 0x8e430082310452) (w 0x1802041c08304aa 0xf4604180d301aa 0x269c10288030545 0x38c384827b0f3a)) (q (w 0x25ac06183d104f2 0x20c3ce824d0106 0x9341288270849b 0x2584100424d8106) (w 0x2854041827b04a6 0x1e7454d87090186 0x1b22126c24d0106 0x9cc054860101a2))))))) (q (q (q (q (q (q (w 0x20e126808304a2 0x132a126ca570955 0x145c2d94251864a 0x9cc23683fe87a3) (w 0x1fba236c5150a26 0x145628684e591ce 0x207a28bc2190025 0x14944844595832a)) (q (w 0x56c26e88c49007 0xb7616e84889213 0x115a4b5c21d1441 0x3fc1d2846d0762) (w 0x2ddc3a94457801a 0x1d0c0f7811b0036 0x16642dd819f1086 0x72412849a78ad2))) (q (q (w 0x2c5e09b86a694af 0xddc44289e91229 0x1cac478437d86fa 0x10a458d4b1d81fe) (w 0xe601c80e09647 0x21465c3818f10a1 0x6c40ff81871071 0x29be53784f4830f)) (q (w 0xd1a045c08b01c1 0xc1c44c4b2780ca 0x2d3e10c80dc9133 0x2d561188aa303f6) (w 0x1a2a5b2ca390ad1 0x1eea5b6c70914ea 0x2b6c1ea48c39186 0x2b6e33f860f1566)))) (q (q (q (w 0x6d25b8c20b0f11 0x137a049c09303a6 0x13d20e9c42d052a 0x18b430e44df9446) (w 0x23ac57d87be96eb 0x1c14460851491d7 0x234c38645158e16 0x234a460c7850dda)) (q (w 0x1e1a57dc04d12ae 0xd941a24b7d879a 0x2e0617b844e868b 0x2a0a5c1c0af0c9d) (w 0xac41ab4a839722 0xc9c1aa4b8d855e 0x15c343432786ae 0x2e4e1c080bc9723))) (q (q (w 0x2cc25cec39907a5 0x5845474ba584da 0x2e7e5cf8a94951f 0x2eb616688c9156d) (w 0x4fa212c4250e1d 0xf8c409470f81c2 0x2ece1f18444975f 0x48a5dec3e312d1)) (q (w 0x2efe07e807501aa 0x48a5e3c06d0af5 0x11ac5864bcb9016 0x26f614b89bc961b) (w 0x10aa2edc0d10bb5 0xccc21e442b858e 0x10f605e89248667 0x26ea492c3cd05c9))))) (q (q (q (q (w 0x254c34848919122 0x25c60af89708d23 0x260a269c2c909a5 0x514211416782ce) (w 0x260e23089ac8847 0x24ea0c1c2ab0305 0x22144bf41c38386 0xaf615e84d29277)) (q (w 0x46a22bc23d08ad 0x134e02b82091012 0x138a404c0650025 0x11b429041db83b6) (w 0x138e03c8b5288db 0x25fe14a82911621 0x113a4c1c2071305 0xd4a08fc519023e))) (q (q (w 0x290236ac7f90daa 0x14ec19942838506 0x212445e44e189c2 0x1b3457186aa8ff3) (w 0x26ee16989ec935b 0x18744f6c2090d0d 0x2c46104869c9483 0x1eec3e088c314d1)) (q (w 0x247648e80dc94d3 0x1a2a5a9c00500fd 0x46a5e7c7090426 0x2d3437f48d991b2) (w 0x1c2403287b0969b 0x1b64145878497af 0x8745a748b39166 0x2f8616983d2969f)))) (q (q (q (w 0x13d427883611799 0x100452f8402979b 0x20442d0863294bf 0x12cc58684b88b43) (w 0x20465ee87b08c67 0x2a961e98aa50ed1 0x11144b4835f16b9 0x155c0e48570961b)) (q (w 0x6f42114bdd8546 0x426176810897db 0x15dc05b81c70215 0x2de15c85e90b16) (w 0x10c416684db0ac9 0x71e5e7861c8217 0x2f1215cc48d17f5 0x123427a42ed80b2))) (q (q (w 0xb4c22889788b17 0x2fbe13f86dc978b 0x15f43b0898b0d25 0x8241914bf98d06) (w 0x2ff60cf884c97f7 0x25c6268898112e1 0x26063f383ed0d4d 0x23b2606c21d16f5)) (q (w 0x1cd43e6879b0c76 0x304609b86c8981f 0x28b25a5cb4b0ed9 0x13cc5da4a2d86ca) (w 0x1a042be88cb0236 0x4c31685150d06 0x250c29e83831662 0x268c29181d301fa)))))) (q (q (q (q (q (w 0x8a426e81d90976 0x9c4335827501c6 0xafc14a856503aa 0x246c22783590a6a) (w 0x13ca0e9c16113ae 0x10740e941d98416 0x42422241d38a76 0x175430d82a3088e)) (q (w 0x9fc2c985910b1a 0x10ec1f0840c857f 0xac425c43e1888e 0x1df221dc1b1056a) (w 0x1daa29ac77f08a2 0xf8c40d458d954e 0x19ae21288de8b23 0xbf64f182fd0599))) (q (q (w 0x89246fc5fb068d 0xec24a1cb8710a2 0xd7c21f49d79096 0x2a9e183887093c7) (w 0x18f6259863d0971 0x1a1a0c8c1910609 0x2bc410043058266 0x1fee24587fa976b)) (q (w 0x14a260bc0d50601 0x209c363452980f2 0xbc1ab83070d8a 0x654118825501a2) (w 0x14a429e80791642 0xbc12a4c1982f6 0x14ec52f835704de 0x306e0bd8b2100f2)))) (q (q (q (w 0x12a441384bd0fbd 0x2245508490983b 0x1e5c39887d90fca 0x2ca416683a9183a) (w 0x954019826905b6 0x14f410281950012 0x2c1c41386c4983f 0x344580835909ea)) (q (w 0x19243308923183e 0x63404184b70d02 0x65460c8167043a 0x8041028b210356) (w 0x14ec294853d00f2 0x25240414b0782f6 0x9541188b4f1652 0x248c36584a901a2))) (q (q (w 0x1f8c30e868104f6 0x306c183830f160e 0x8041028b21032a 0x14ec294807902f6) (w 0x209c1838c1a9293 0x6543e987c70f96 0x14a429e817b1642 0xc2a294c9490a76)) (q (w 0x118c18e81cd1466 0x6414386e48617 0xc2c253845f08a2 0x7ac41680410286) (w 0x1a0449185690b76 0x11941ce88e28083 0x9c4114850d0a22 0x239c02081950946))))) (q (q (q (q (w 0xaa430e827b0fde 0x1f1e02b88ec8083 0x1ce44a4c70b0d4e 0x15a415480410fa2) (w 0xaa63cf89488083 0x238c138839d1409 0x239c2288827032a 0x1f1c38249498fde)) (q (w 0x187413d85691292 0x281634089231486 0x1be65028a090df1 0x1be434b89490d41) (w 0x187413d85690552 0x21fc34089231486 0x38c07b80fd0082 0xaa2020c6811246))) (q (q (w 0x118c15680191292 0x6d4254824d0376 0x187413d8275032a 0x290c2b485bb0026) (w 0x305c18386811246 0x15f4008804114be 0x14a4009853d0d06 0x2272020c3370a76)) (q (w 0xf84400811b00ba 0x1a741ac86890d16 0x25cc07180f701fa 0x1a7c0088a5f0c9e) (w 0x11da0ddc68d0d2e 0x12940f084bb130e 0x11440dd8307104e 0x18ec10486a70d42)))) (q (q (q (w 0x21742be8041040a 0x1a0449186310d06 0x14ec29480130a7a 0xf8610487c68083) (w 0x1c1a23bc0fd182d 0x1f2439886a307c2 0x11dc2b480410f2e 0x2d6a020c5290026)) (q (w 0xa1c2d886a113fe 0x15cc16f8b750c76 0x1a5c34681bb0d12 0x15c02e890b0d3e) (w 0x16ec08d80c5009a 0x15a4400857d10ba 0x4c00882570d06 0x297c07b80e3093e))) (q (q (w 0x27a42f541bb862a 0x13458186d5072e 0x1c341be87090c7a 0x1a2c36782090eaa) (w 0x1a44259846b0376 0x3dc1ac853d120e 0x10418a8a5f12e6 0x2429d85290026)) (q (w 0x27a42b1404188ee 0x11ac36a826d110a 0xe1425984b913ba 0x2afc5818a5f120e) (w 0x2429d83150a7a 0x302c40d41bb80da 0xde442243978f7e 0x204c3dd4379870a)))))))) (q (q (q (q (q (q (q (w 0x14a625b86611036 0x2b1c068803701c1 0xef41e183970a52 0xe0c1ac83790a46) (w 0xe1444288370a7a 0xde6004837f0376 0x1ee421f84051101 0xde61c1835906f2)) (q (w 0x1ffa1cbc3590b21 0x7642538013032a 0x1f043df87bd1186 0x248c1cb853d0932) (w 0xe0c25b86490d02 0xde429d8359070a 0x230c51d43798376 0x11d224cc7bf0f7a))) (q (q (w 0x11442c584a509d2 0x248c31884b70c92 0x1b1436386cb0d02 0x24a274c20b060e) (w 0x2104274409397ee 0x1b2429d853d12e6 0x13a609b801300da 0x86c12a82310d85)) (q (w 0x5ec10082171602 0x13a6036813709d2 0x14f42748bc71705 0x13a602083790376) (w 0x4c04989590c95 0x293c60e8a808127 0x80410b821b032a 0x8c453680931642)))) (q (q (q (w 0x248c03680850452 0x14f43f788e70d02 0x940178255042f 0x14ec03683550062) (w 0x14a45e380ae8a53 0x14f407b8a5f060e 0x1041bc853b0376 0x1f7c14586e48a53)) (q (w 0x2ebc55081c08b17 0x1f544a445eb8fca 0x17ac228894b0f46 0x12dc33086490932) (w 0x4ea24cc6811246 0x1bac3e087eb081e 0x12642c5413b8fc6 0x4c536864b0276))) (q (q (w 0x1fbc590866f11ce 0x85c137826b096e 0x4427485290176 0xc3c46a853b0376) (w 0xde44b9802505b6 0x8a4002804100da 0x2ee017803104aa 0x9ac5438b2903b9)) (q (w 0x209a049c4e70126 0x1f6c3f0866511c6 0x1e6c3e687e70e12 0x10f411081dc8277) (w 0x24c09d41dd817a 0x24e341861103be 0x2c8410082691651 0xf440ee80930026))))) (q (q (q (q (w 0xbc12a82310176 0xb3c16d8031004a 0x6ec29d84770022 0x104036837911aa) (w 0x25cc1838355000a 0x14020806d06f2 0x10609986e4804b 0x30043f140938d8a)) (q (w 0x25ca05dc7dd0fd6 0x15c384413b86b2 0x2ef43dd41bb8d4a 0x85e589825483bb) (w 0x23f2110c3e10ad1 0x14ec1214379804e 0x82c310424384aa 0x3840ae80be87a3))) (q (q (w 0x2b405485b4817f 0x126606a8a9888ef 0x240a274c3390951 0x211c40d452982ba) (w 0x4dc344458b8416 0x7162a381c48bd7 0x29d225acc030969 0x14c5bb45f78bee)) (q (w 0x187a029c11d0232 0x187e27584ed16d6 0x19e231ec1351169 0x12d60d884b51656) (w 0x17ba327c3e310c1 0xa8455c45ef859e 0x1d5c1048b168cf3 0x4b4154468d8d96)))) (q (q (q (w 0x1d5c3e88739026e 0xaa62b4868d0d96 0x12a346c1310d95 0x2afc3b988ad004a) (w 0x162a348c2a90f82 0x1dbc348869786b2 0x4c4375828b0fd6 0x192c27387c10d96)) (q (w 0x23b403287b3009a 0xaa4105879f0ad2 0x1a463ab87d10e72 0x1d5c15486970f81) (w 0x20042c289628d2f 0x2afc3f1857116ee 0x1a443c1827d0d2e 0x18402e804d0c96))) (q (q (w 0x15a447680650f66 0x1f4439c820b0f3e 0xf8c3e045858eae 0x2aec3c146918552) (w 0x1744f589a70dd6 0x181c30587e30006 0x1e7c39c839f157e 0xeac1cc87570fa2)) (q (w 0xf5c1e980c5018e 0xd5416786110afa 0x21743e08445080a 0x1f9c1c282a90d06) (w 0x17c2001c6910b0a 0x22c05280a70b6a 0x4c437588d30f06 0x30c03685f50d96)))))) (q (q (q (q (q (w 0x13408d80e30e86 0x22e341857d0006 0x1fac43783bb14b5 0x1d5c3d087d310c2) (w 0x22bc15487c107b6 0x46c10280e30116 0x1ce4001804d11da 0x1b2c3ab87d10f3e)) (q (w 0x15f42b485850fce 0x2eaa001c68310ba 0x39404c8b27003a 0x15541d780b68117) (w 0x169445d40b78516 0xd6c05b87eb110a 0xedc559843f13c6 0xc1c2008403080a))) (q (q (w 0x1bac46987830116 0x81407180990d1a 0x19422088ed0236 0x17ec44580030f66) (w 0x1fbc2b4858f0afa 0x1f443cf87390d06 0x1f043ab87a10fa6 0xe2c287e70552)) (q (w 0xc1c20288a50685 0x882045c40307fe 0x1a9c3e8879f0e72 0x14ca001c7570006) (w 0x1b2a05bc943121e 0x396001870b0256 0x1d5c0728a7d0d4d 0x2b8c2c781088553)))) (q (q (q (w 0x426207868310ee 0x225c07e891704e9 0x16ec09280c91172 0x39435382090ad2) (w 0xc38586cb0eae 0x1852001c2a904f6 0x14f43b740c987c6 0xaa6190883a81cb)) (q (w 0x125c0ba821d0699 0xb40138838869b 0xebe2428ab0873f 0xa14001874b03fd) (w 0x1fac375870b01ce 0x8141e343b78f06 0x1e0c3f583b70777 0x1e0c375870b15f6))) (q (q (w 0xe0457187c0876f 0x194424143d786b2 0x21342fa850301c6 0x8040ca8ae90062) (w 0xd4c1aa878303fe 0xf5c4d4800300f6 0xa143f385690bbe 0xedc3f587830dd6)) (q (w 0x1f4c0718ae087af 0xeec3f544458f42 0x4bc3a786a68777 0x1f8c25b8bda8907) (w 0x1f04207884d088a 0xeec0ff81950906 0xa14001807b07ae 0xedc3f587830dd6))))) (q (q (q (q (w 0x4bc51686a68777 0x12f432b840f0f82 0x4b436543d78fd6 0x120e25d8b8e888b) (w 0x2b8c2ab835917d2 0x1f9c22287c1081e 0x12dc324866f07ae 0x1ecc3f580030fc6)) (q (w 0x4ac5f48ae287af 0x125e37587c10d96 0xeec24b8445076d 0x24521dbc7eb076e) (w 0x169450f43bb8aba 0x15764db8890892f 0x1f8a2c2c8bd0fb9 0xc1c4e6827516b2))) (q (q (w 0x10142a78b1b01ee 0x1bac3c183e31566 0xc3f5828b1262 0x1a0449184b70baa) (w 0x16cc2a7c61d04f6 0x19745ea87dc8b67 0x54c2bb853d0bce 0x1f443cf87390ede)) (q (w 0x1024143867f101a 0x152c30e85b30dd6 0x1644559831f0a9e 0x5740b0891c8b67) (w 0x3440bd824304aa 0x14f403345f5800a 0x1dbc36585f50c0f 0x1f4c55984050b66)))) (q (q (q (w 0x153e1f1854f0006 0x5a416784870b09 0x1a9c0398a0706aa 0xc1b0836f0f66) (w 0x19c0c2448786b2 0x1eca2c2c1f70052 0x7fc1aa819509d2 0x199c3ee84790b0a)) (q (w 0x248c001818b0902 0x122c27f84bb0d02 0x18bc24387e70a02 0x62e2c883590cfe) (w 0xd64167833912a1 0x3943ee4339860e 0x12a419c84790903 0xc0c581fb032a))) (q (q (w 0x13fc25d86811246 0x14042458b870fc6 0x19fc31784870fce 0x153c102859106b2) (w 0x940358be88317 0x1204237876f00ce 0x62c0b483c50402 0xc24387e7170e)) (q (w 0x16441ac867f0c5e 0x1dba0c5c54f040a 0xce6001806b0c0e 0x2d5c2f383e71565) (w 0x83c1b6836902a6 0x5ec0be806686d3 0xce4100876f078b 0xda43538003040a))))))) (q (q (q (q (q (q (w 0x16442a7818b0fd6 0x62e39c879f0fa2 0x28f219cc2d9145d 0x18f41e3447982fe) (w 0xebc0fd43b7876e 0x267a0d6c1ad0432 0xebe3f585571352 0x1fac25a83b70f05)) (q (w 0x241c0c587c10006 0x2ada1dbc7e701ca 0x10f416189c5083a 0x1074493448189a2) (w 0x13fc10e82191502 0xc0c587c10702 0x1f4c4a686ca890f 0x13a60c587c10f42))) (q (q (w 0x1f0424384db0af2 0x12bc51a44878316 0x1a9c0398ac103fe 0x10b404482050426) (w 0x1924001818b0f82 0x1f7424387e7096e 0x222216c4bb01ca 0xcac56086a70426)) (q (w 0x12ec216844f09d2 0x1924001818b0f82 0x1f7424387e7096e 0x13a416389a501ca) (w 0x10740c587c1089e 0x29ba163c18b0f82 0xd641c186a70426 0x1f9c25b8649058e)))) (q (q (q (w 0x3940c587c1090e 0x164222870a858f 0x1ecc34185fb14e6 0xd6407287dd058e) (w 0x62c3e083910d4e 0x29bc3fc8a728657 0x19fc32485fb0c5e 0xcac3f384b70d06)) (q (w 0xb1c3d9835905a6 0x2602195c0e50fba 0x62c3e0848d106a 0xb1c3d980e50fba) (w 0xb1e25b864909ce 0x10b616084db0879 0x1f04222c41d089d 0x13a2243c32b0316))) (q (q (w 0x121c072832b085a 0x1a9a163c2c70fce 0x1f0405d8213106a 0x12dc32482c70316) (w 0xb1c1db80e50fce 0xb04199843c8177 0x113405d80e509d2 0x1b2a195c18b0f82)) (q (w 0x62c3e083b78266 0x244c1eb870a889b 0x26a4539804d00b2 0x1f7422686eb0516) (w 0xc16387eb01ca 0x1a0c2fd84b70baa 0x1a9c1c087b306b2 0xe0c587c10722))))) (q (q (q (q (w 0x19e40ca887914e5 0xa041e389a9041e 0x1ecc35380030f06 0x1f441ac83810722) (w 0x3943ee818b0f82 0x12dc2ea82c70fd6 0x1a0c2fd85690afe 0x175416383ae8007)) (q (w 0x113c20284b70cde 0x62c3e0832b0006 0xa2c1db86ea8007 0x1f0416387eb0006) (w 0xd12001c0bb0316 0xc1c4a340bb8bee 0x112421483990802 0x10ca0c5c0e301cb))) (q (q (w 0x2b7c41681c909d6 0x93418e86810c62 0x4d434342c788a2 0xa14338432b8d56) (w 0xd162928a62850b 0x1d821d7c5390005 0x1bfa1dbc69300b2 0x39c5f143d79036)) (q (w 0x1d0c5d888010e86 0x121e1678b98889b 0x1e1a274c38106a5 0x14e615782b1126e) (w 0x21f22a7c505150d 0x27ec0014557883a 0x1e0441f861c8b0b 0x17de0e484ca8b67)))) (q (q (q (w 0x182e3c089790ef9 0x18f6349805b0ec1 0x195e37d80650f0d 0xa29dc53b0005) (w 0x14bc0014237846e 0x14b629680028a5f 0xa290c5210005 0x212c001445588aa)) (q (w 0x116e282845a8cbb 0xa28fc51f0005 0x1414120451b8a36 0x14ae29580028483) (w 0xe9a1d0c3a10005 0xe9400143a78a0a 0x147628e8002874b 0xa289c5130005))) (q (q (w 0x14142e6423d847a 0x19e628289068b9b 0xa346c5051235 0x14144d2442b8856) (w 0x19ee33d80028d23 0x265a34bc50512cd 0x224c001469f8a0a 0x1b2e28288728d4f)) (q (w 0x277236ac5051365 0x108400146eb8a0a 0xefe28283be8843 0x2c52299c5050a65) (w 0x14143eb46f98a0a 0x1c4628287108e17 0x1d3239ccb470005 0x2d84001474b8a0a)))))) (q (q (q (q (q (w 0x1d3e28289c88e9b 0x2d223abc5051591 0x1414536476f8a0a 0x1e0e28289f68ee7) (w 0x1092199c5050665 0x14142e544258a0a 0x198e33180028b97 0x273a339c6730005)) (q (w 0x8ec00147978a0a 0x1e6e2828afe8477 0xa3cfc5051461 0x47c001445788ae) (w 0x1e8628289c2823f 0x14523d1c50514d1 0x11b400145158a0a 0x1ece2828a8e88db))) (q (q (w 0xa3e0c50514bd 0x141405b47c792e2 0x1f464eb8002816f 0xa123c505048d) (w 0x141433540038242 0x141641f87808243 0x2b5a335c80507d9 0x5942b2856309b6)) (q (w 0x1a042288b668fa7 0x1f762468ade8faf 0x2c923f1c5b70d01 0x21dc3b847e786d6) (w 0x1db23f5c3db0dae 0x24e434f47f98c2a 0x2b641da86968fff 0xba428383d2906b)))) (q (q (q (w 0x15dc245840d0a92 0x129410281bd0a02 0x9ec18382a30952 0xef41da85631232) (w 0x12dc33083590586 0x1a0449186830c22 0x16321dac40507b6 0xbdc46484a50302)) (q (w 0x1a7c16683ef060e 0x177c4918835076a 0x1dac22d85690d02 0x241436a89ef0976) (w 0x1d9c3ae87130eca 0x1b5c20284430ebe 0x1db41ed896906b2 0x15dc143861c8303))) (q (q (w 0x6041b5840d0fce 0x1d74389876512d2 0x1a1436b840907b6 0xccc0654181956a) (w 0x10743af87670daa 0x140a065c1810ec6 0x13ac25d876d070e 0xa2c3aa8553040a)) (q (w 0x1faa0c0c94d0916 0x60435a42878196 0x14942a482870ec6 0x1dc425b86610cde) (w 0x1d7c3b386d70196 0x1ad409980cb87b6 0xa1e09986b48303 0x1bd2199c60f0cfd))))) (q (q (q (q (w 0x2aca1c3c7410a9a 0x111c3c543b587c6 0xef6202841d110a 0x38214dc29b0a65) (w 0x6ac0c243ef8322 0x4dc349418582b6 0x141e31b84928813 0x1a161cd83b31045)) (q (w 0x8b23a0c2ef1449 0x15241ce871d0506 0x14942e188230a1a 0x1a143a085ad0bce) (w 0x1c4c3b287690b1a 0xc7c06581030eba 0x1d8c1ed881b1566 0x1964317880d0302))) (q (q (w 0x1dac3f7888b0cfe 0x124c5e18344873b 0x152417785e70c6e 0x1c4c3b284070a4a) (w 0x6043b183db0eba 0x149428342ef863e 0x141e3ae876516ae 0xecc1d585a10925)) (q (w 0x2034307831f0b5a 0x152c559867f1036 0x1d743b2846f07b6 0x6043b180cb0206) (w 0x203428343b389ce 0xecc3b88ab30cfe 0x1d8c23783db09ce 0xbbc3b543b38302)))) (q (q (q (w 0x1d9c3af846f05fa 0xf6c40d8ab30ec2 0x19fc40681810ec6 0x1a4c09883f085df) (w 0x1db4065881b06de 0x16861ed81810ec6 0x2e9c0fa82990edd 0xb9c1b6829b0d26)) (q (w 0xbbc2d087710766 0x1d7c1ed87611036 0xa6e0c087630196 0x1d8414d82fd0739) (w 0xfc4098869306c6 0x206c06587670ebe 0x32e0c0876307b6 0x32e06581811209))) (q (q (w 0xa6e3b087f90ec5 0x1532177c88912d1 0xe76009836d8a7a 0x22021d9c3d90d05) (w 0xa2c37143d9883a 0x1cfc2028671083e 0xfc60b2816302be 0xfc42d0c53b0ecd)) (q (w 0xf7c1f281c487e3 0x1a0440e888b1196 0x14f43858b410fde 0x1ca422e87670a76) (w 0x58c0af873f0f1a 0xc1c1a043df82ca 0x1a0416985f90d3e 0x59429d853d1682))))))))) (q (q (q (q (q (q (q (q (w 0xfc4165816302be 0x11ac23484fb06b2 0xf7c3e78b930f56 0x2aca165c3d90ece) (w 0x1ee44408405167a 0x58c0b2815f0596 0xf6625e87d68683 0xc1c3f8896d0f55)) (q (w 0x1ee416484670c66 0xd0434085f90596 0xb263e7815f02ca 0xc1c1b089250f55) (w 0xb243e584511296 0xb2c3dc82c50f9e 0x1fbc4998b410e7e 0x58c0af81650682))) (q (q (w 0x16443dc42c586b2 0x14f40fa42c98596 0x5941ac80bd058a 0xb242d0815f02c6) (w 0x57e20f8aba817b 0x19a0b1c3db0a91 0x107c43e4165865e 0x4cc36742c590f6)) (q (w 0xb2e2ed86ac8593 0xf545c88383158d 0x4c3a1867f0c1e 0x9c1bc890b065e) (w 0xe6406180d7004a 0x2cf206bc2cb015a 0x3c1aa83d50706 0x19fc110804d0c1e)))) (q (q (q (w 0x14dc0aa83990e86 0x5640ab82a50282 0x285452342a58566 0xd0415280128683) (w 0xacc06180d701a2 0xeca06bc2cb015a 0x35c06182cf0732 0x21d429f83a081af)) (q (w 0x2b406f82b306f2 0x1132152c0bd01ae 0x1bd412080131752 0x4cc0ae8acf108a) (w 0xe041fd849d0b9a 0xebc1bd823f0706 0x23541ab83271512 0x36415980c3054a))) (q (q (w 0x9c017890b005a 0x2f406b80ad01be 0x184444383d4805b 0xb41cc80c30d06) (w 0x2fac106402d81ae 0x65c016402f8fd2 0x366459861c81af 0x2b406b80cf0895)) (q (w 0x35430340cf805a 0x2b406a886b005a 0x1d8c06bc0cf005a 0xd6417740df819e) (w 0x36c563837907aa 0x33c05683990186 0x1d8a067c0df01ae 0x3a06dc3590b22))))) (q (q (q (q (w 0x219c38c812b17f6 0x28fc20a8013029a 0x33c05680cd0566 0x33c0668c15005a) (w 0x28e2016c02d015a 0xb32067c5690c7a 0x2f444240df817a 0xa9605e8874841b)) (q (w 0x2532165c0bd0ab5 0x2f400542cd817a 0x1e05e80068017 0x10c202ac0bd00a9) (w 0x2f417a42ef817a 0x37605e80dc85eb 0x28aa193c0bd1231 0x2f455b4341817a))) (q (q (w 0x8fe05e823e86f3 0xca21bbc0bd06ed 0x2f454a4329817a 0xf5605e8b1286f7) (w 0x26d21efc0bd15e1 0x2f437943e5817a 0xfee05e866287e3 0xe2220ac0bd10d9)) (q (w 0x2f40b34389817a 0x10c605e893a82cf 0x26ba225c0bd11ad 0x2f41be444d817a) (w 0x117605e8b9e86fb 0x47a233c0bd1505 0x2f45aa411f817a 0x42e05e810a88d3)))) (q (q (q (w 0x289a235c0bd169d 0x2f4570455b817a 0x125e05e84968b43 0x2ed22edc0bd16fd) (w 0x2f40014633817a 0x85e05e82168007 0xbf21ddc0bd0775 0x2f409042fd817a)) (q (w 0x120605e84808243 0x17d231bc0bd1759 0x2f41de45f5817a 0xef65e782a2817b) (w 0xffa31ec6410879 0x2f9a331c41d0a3a 0x1394288445588aa 0x1a7e29d875c89cb))) (q (q (w 0xb0c20e89c506f1 0x1bce29e875c8dc7 0x16d230bc27f0c2d 0x30c06b811901c6) (w 0x46620a851881af 0x18bc1e985410fe5 0x1a0c411867f0c22 0xab415386f30f26)) (q (w 0x52a153c69f0556 0x5ec21d865b01fe 0xab62ac844e8557 0x1e021c4c38909fd) (w 0xcc45b945418106 0x48a198c96d062a 0x228c50d406980d2 0xfe4493465b8686)))))) (q (q (q (q (q (w 0x100450881008d3f 0x174c52388088203 0x59a379c04d0e46 0x6c40c3892b1326) (w 0x1c2e1fc8564830f 0x1ca60e4820b0865 0x3bc00281271539 0x17545a540ef81a6)) (q (w 0x1d94476473f896e 0x15a403281ed0286 0x1d7615386810b6e 0xd8407481370ec5) (w 0x232c3b4808d091a 0x1ad43b0820b0d02 0x123c17540e98eda 0x5245e4872c85d7))) (q (q (w 0x2f7c4d641498286 0x10a414c8112891f 0x1b2409688ea8227 0x2aaa3b3c7b114e6) (w 0x1efa3c6c00707aa 0x1e4e202841d1766 0x15f43d5c1e311a5 0x1c2434185b3109a)) (q (w 0x1ee628286e90f02 0x15f40de82fb11a5 0x1a0c400884d0b66 0x1e0438487cd0e6a) (w 0xbee15385050dd2 0x3fc07d80e3012a 0x20c2f845b381ea 0x1f3e20283b48f97)))) (q (q (q (w 0x1ba23f5c53b0ed9 0xcf440d47f18262 0x29ec2e447f39106 0x23aa3fcc7810a0a) (w 0x1a0c2fd8a730266 0x2a42404c7b10fb6 0x80a0bec80902fa 0x5f45e881710b2a)) (q (w 0x4c43528b5300b2 0x16cc3fc84490fd2 0x1ec43c080b30452 0x1fc20bec7090466) (w 0x15a44328c0f0c2e 0x5f40098bd70fde 0x5f63c082290e12 0x1343df88eb0115))) (q (q (w 0x5f4091812d0256 0x140068a3f0b66 0x22e3b687b10166 0x1b220bec8a10f7d) (w 0x19c0be408b8116 0x239c11487730a7e 0x1fac00285b50fde 0x22c4e985b30166)) (q (w 0x5f611c876c8117 0x8e43e5408b8116 0xbee53d82fa8467 0x107c2cac04b0f7d) (w 0x2f64009865105f6 0x143ed8451049a 0x16cc2da87e1012a 0xffc119853d0fd6))))) (q (q (q (q (w 0x16cc2da8403060e 0xfde1fb82f48ca3 0x14f43ed845109c9 0x16843f083990eda) (w 0x139600687eb0b66 0x65412c896103fd 0x14f42a087db104e 0x16cc00685a10fc2)) (q (w 0x13427283070fd6 0x1341fb84010eda 0x1be20ffc5b3001a 0x248c473811b0316) (w 0x1fbc41182fb0afa 0x1c2422886830d02 0xafc469418b8fb6 0x10743748a7b0f7e))) (q (q (w 0xc541c684050852 0x19e40c587e116d2 0x25429e80830a82 0xe643f587cd0e6a) (w 0x2b42d9888d0e12 0x62e3b682a703fe 0x2da422c88cf0719 0x143e58c13062a)) (q (w 0x1db405985b3001a 0x13447b81ba83ff 0x210a0ddc18b0026 0x4c3f082bf8fc6) (w 0x2f9c4e9867887ef 0x62c009863b07ee 0x6ec3f581ff0f02 0x14f409a85948317)))) (q (q (q (w 0xfde03888f68377 0x141fb81bb05f5 0x1db40ff818b012a 0x1db20c5c76d0ca2) (w 0x5f413941bb8466 0x1e4c490417d8b66 0x92436480b91752 0x1c2422080c3016a)) (q (w 0x1ec425b861b02fa 0x30205cc5b30316 0xf0408880810256 0x1405a88970492) (w 0x2a6c3b640c19202 0x3405c88670182 0x77c2d9818b02fa 0x2e450c80128173))) (q (q (w 0x206205cc5b30316 0x1db4200853d060e 0x4c5eb86830bf6 0x4c414f40c18762) (w 0x302088c15b02ba 0x12dc30d81110f26 0x2f5c3648569181e 0xec4009870902fa)) (q (w 0x1db2060c5b30316 0x2b40be800515de 0x6bc13c41118172 0xec4060811117a2) (w 0x3062d981bb0b66 0x2041b687670fb5 0x62c34185fb000a 0x30405c88f7009a))))))) (q (q (q (q (q (q (w 0x22e04580c1100e 0xbea05cc4510fc1 0x22c04a86c90266 0x30629e804a8117) (w 0x1404587bf0eda 0x30606087be8223 0x1b24002876d025a 0x238a045c08b02b7)) (q (w 0xa9c336417d854e 0x7fe153856e8377 0x15d2119c2a70ae5 0xa9c4a2436d854e) (w 0xfde153897a8783 0x179a22cc2a70b59 0xa9c44744e5854e 0x15be15385e88a83))) (q (q (w 0x1d422b5c2a70ad5 0xa9c4ff4573854e 0x1656153871c8aeb 0x12422d6c2a712b9) (w 0xa9c5ab4491854e 0x179e1538b5c8b67 0x2dda2f4c2a71709 0xa9c2664651854e)) (q (w 0x1036153840c899b 0x23b21fac2a707e9 0xa9c470466d854e 0xf7615383dc8d4b) (w 0x2c3237cc2a70fcd 0xa9c110471d854e 0x71615381c48443 0x187a1f0c2a707c1)))) (q (q (q (w 0xa9c500461f854e 0x42615381088ea3 0xda2029c2a700a5 0xa9c5e14369854e) (w 0x1b8e2ab86e2854f 0x7aa3b3cb3f1425 0x46c12ec2a304ba 0x15a42be85df0b76)) (q (w 0x39c42647738d06 0x187410986928f27 0x5445b485ae8f97 0x1a943f245af9422) (w 0x15023f1c73d0faa 0x8245d147e78ad6 0x1fc60718a368fd7 0x16423fcc66d0ad1))) (q (q (w 0xa242b8480986c6 0x1ac2cb48198c3a 0xe561ca83a6906b 0x1b1435e89bb0f81) (w 0x15a42cc811b01c6 0x4cc35686830bf6 0x231c08d43a7800a 0x20de1a38b3305a6)) (q (w 0x1ddc37e88d30db9 0x1f041838837906e 0x16642fd83a71532 0xe9e00285690d06) (w 0xe9a41dc8f904c5 0x1d403c853b0a7a 0x11a412a43a7809a 0x27f43ab483f82f6))))) (q (q (q (q (w 0x19e425a8395083a 0x20fc294853d04aa 0xe9c0d8853b03f6 0x14013806b00f2) (w 0x207c366402782f6 0x91409b893f0d6e 0x95429d8229048e 0x90c2948203032a)) (q (w 0x9c10080051072 0x4cc06c424582f6 0xe9e20e899a848f 0x12bc21e830309f5) (w 0xf2181c44f0ffe 0xe2c1708033048e 0x80410282030606 0x2de429e883502ba))) (q (q (w 0x20e40028243074e 0x91429d817b004e 0xf420f80d8807b 0x141218245074e) (w 0x9c10082051072 0xf1c366403d82f6 0x34410082050d6e 0x5ec0138839007a)) (q (w 0x2ba412d826681b3 0x158c2b288010a46 0x187413d86b70d5a 0xffa121c195085e) (w 0x144b285630b9a 0x34406c82430932 0x80410280c301aa 0x9c41c803d0406)))) (q (q (q (w 0x14ec06c841d02f6 0xf653d87b8804f 0x171c5fe809f0ae9 0x80e01f842281b3) (w 0x16ba121c56b0ae1 0x6e2122cb73062a 0x14f43af41b98e76 0x96e29c879c848f)) (q (w 0x2df2133c2c70fad 0x8243ce8699070a 0x2e3402681eb0416 0x4c19b86810b6e) (w 0x174c3f888fa858f 0xb8615882b3107a 0x1c8a181c06710d5 0xac40dc82c705c2))) (q (q (w 0x6540a6801302a2 0xb1e07188fa8373 0x15f42e982e18236 0x5343c38a490d06) (w 0xabc3c3898f0372 0x15aa211c14d0562 0x41c5ee8801012e 0x175433780e3080a)) (q (w 0x23c443e828b0b1e 0x21a43048683096e 0x14dc0a0855702be 0x42430e40978566) (w 0x120c25441078516 0x1b4c1ac833b0f3a 0x1e9443e8405017a 0x1a0442e8923020e)))))) (q (q (q (q (q (w 0x182415d81950d06 0x21ac30c85370282 0x16434c843b012e 0x174c031805f0372) (w 0x18e0a68423066e 0x95c031886311f5 0x18e0a682c7029a 0x10a4426828110d1)) (q (w 0x23ec43e889501c6 0x18c38c8195029a 0x25e16288fa80c7 0x38c07885810c11) (w 0x20f438c819511f6 0xac41598063017b 0xacc05e4063829a 0x225205ec14d0562))) (q (q (w 0x46a083c87d0852 0x15f4170410981c6 0x2f42e980630d06 0x237c3414063829a) (w 0x11c428640bd85a6 0xa6417787d28283 0xd0c18d843e8373 0xaee34185fb06b6)) (q (w 0x1de2162c22314a9 0x4a15fc7bd057e 0x2d4400942c78c56 0xbbe039801285c3) (w 0x4a18dc5770add 0x82c3fc433b843e 0x7fc2f9830c8907 0x12660718ada83ff)))) (q (q (q (w 0x14de02180450499 0x4a0d5c1ab0025 0x122c5b645399256 0x163e3f987428b03) (w 0x15220c3c1870025 0x68c2b545f39306 0x182629b811a8347 0xd7c12586050a81)) (q (w 0x183c2fc85ab080e 0x19fc3408ab31036 0x46c02280bc8497 0xd7c5f0818300be) (w 0x166430785f90b56 0x1a04559881b018e 0xb4c49685690cfe 0x150655680128307))) (q (q (w 0x2b922d5c0e311b1 0x8cc2b5815304fa 0x166408e80c70bf3 0x3ac07686250bbe) (w 0x1a4c1b1881512d2 0x1d843898765076e 0x1dec38b81828c0b 0x60a307c777180e)) (q (w 0x3241f187db0f9a 0x186633f862f0292 0x3415880630971 0x183e30786f68c57) (w 0x1f6a0c2c2190309 0x60a10cc7ad0c2a 0x1c8e33f862f0292 0x19b239dc7531031))))) (q (q (q (q (w 0x1d5e2b480130c76 0x1e760a2814303dd 0xfd214dc8870535 0x1d941fa47a587c6) (w 0x9343b547b98ed2 0x1d6c44386048fe3 0x1d843b2824a8c0b 0x1fce1408bfc8497)) (q (w 0x2c9a3ffc3e70add 0x1794119830d003a 0x4dc34a430d82a6 0x205629e875a8bcb) (w 0x207e1e683851811 0x152241cc21d14a9 0x8142458931101e 0x13ee29284ff09f6))) (q (q (w 0x2034498894f0a91 0x154c33b86750bbe 0x149414084fb0976 0x84c1b7872689f7) (w 0x19de11985c28ceb 0x1c9e230846309e1 0x1802407c19f0031 0x3ac186483f80f2)) (q (w 0x1d0c34185fb01da 0x81c2b485bb0f3a 0x111a186c2bb146e 0xd02223c35b0816) (w 0x169406f83bb0772 0x19c21ddc425092e 0x1e1436c88b3081e 0x1ed43ea830c8b4b)))) (q (q (q (w 0x154c20584ca861b 0xc3414085250ce2 0x177c3ce825d040e 0x12dc33785690b76) (w 0x19443a983c6861b 0x1843d487210f6a 0x9442a9484180ca 0xa0429288458ce2)) (q (w 0x97418682070f86 0x16ec2ef88410f3a 0xc3625b866f0ad2 0x2112420c20d1335) (w 0x1d722c9c5931116 0xf1c3b84845840a 0x69c11985b09097 0x16c629e8604834f))) (q (q (w 0x1d8a186c30d146d 0x13622d8c53d0b62 0x303454b81f508fa 0x1d8451b8013043e) (w 0x266c1dc83ff01c6 0x18e410680df122a 0x454083842509a2 0x10e41f1850688fb)) (q (w 0x222c406885d0b9e 0x17662eb85d90bba 0x24c44f381c912bd 0x1dc414085250bb2) (w 0xc3423787650e26 0x21440a847d093e 0x1d84273853d0b62 0x21629e87630a7a)))))))) (q (q (q (q (q (q (q (w 0x844266854712b5 0xfa41f388470c92 0xd8430a843f096e 0x21424f853d0eda) (w 0x149c213430d8a96 0x15ac2b78801013a 0x239c2b885770ca2 0xdac030805d04fa)) (q (w 0x120c32587ef06ce 0x14f43b043678b16 0x1dc2186c30d084f 0x15143b28713038a) (w 0xfa41f386490cde 0x14f43b68615096e 0x23bc213830d010a 0x5bc02181ee810b))) (q (q (w 0x1e743288570861b 0x81c33085bb1782 0x1dcc25b8569018e 0xf8c032858f146e) (w 0x21604283ae884f 0x16aa23ec0650905 0x1fda266c04d06b2 0x13342e5458f809a)) (q (w 0xdf41068244899b 0x16c614087708b57 0x16c41f1885b0ee1 0x16c4083820c8b63) (w 0x45450585af080a 0x10022ecc3150672 0x101412285af099a 0x207c2d585b107c6)))) (q (q (q (w 0x14f408a875b0bb2 0x1d8c04283150672 0x162c3b644cd8a7a 0x16bc1ac8a0b0026) (w 0x1d8c18a87cf048a 0xebc042853d099a 0x13362688690810b 0x175c44585cf0ee1)) (q (w 0x22cc1bd82050546 0x106420f841d092a 0xfba1bdc405082a 0x2b9c54c84fd0152) (w 0xffc08689290272 0x113c1dc83c30722 0x133448a899b0aca 0x2a604b84d10242))) (q (q (w 0x46c455820f0b25 0x14941c883b70d26 0x1c4c0658771089e 0x139c45986d701ce) (w 0xdec40a80a9050e 0x4540428097093e 0x29dc3e540a98a7a 0x1b5c3b6827f021b)) (q (w 0x2a41bdc75b050e 0x2a61d780850a7a 0x27c21f7c3390231 0xa1a11fc415047e) (w 0xc5411f81010a7a 0x45404280970152 0xb641bf834e810b 0x1e041b0843e812f))))) (q (q (q (q (w 0x1d8a054c7770ef2 0x8fe25b861b1766 0x8fa16cc6710ee1 0x1c7211fc53d080a) (w 0x189c16c437f87ba 0xcf446942d99166 0xf4c3b0875b0dae 0x2b641cc859107c6)) (q (w 0x8fc3b182d9084a 0x14f434186110afa 0x1c4c4f342d9810a 0x1dc429282830eca) (w 0x2954098839287bb 0x187435a81f5040a 0xee40dc856304f6 0x274456c86970586))) (q (q (w 0xf7220fc107084a 0x19bc213859106c6 0x1d6c3b1884b096e 0xb6420f87610ed6) (w 0x21408a84e70a7a 0x2d34241423f847e 0x1184231895a85b3 0x8fc29e829a87bb)) (q (w 0x101c0e485ac847f 0xdfe223837e883f 0x18d40dc82e70925 0x166c36b81f50a46) (w 0x9f413f85330ac6 0x1c4c5e084e704f6 0x13740db899c85cf 0x187410284ff0a02)))) (q (q (q (w 0x1984237883905ce 0x12a2213c3cd096e 0x284430e83070e52 0x2d8c5d3871505ce) (w 0x4c59d83e10d26 0x15a4237854b084e 0x186c5d98405063e 0xf3425b86611782)) (q (w 0x1dac389859106b2 0x2d7c283442787c6 0x109c3b885250927 0x11bc2c88bb307c6) (w 0x12dc330861b09ce 0x24cc29e875b0ec6 0x109e11f80850fde 0x1164167839b07a5))) (q (q (w 0xd641b58bc106aa 0x16445d983e31162 0x184425b86610c36 0x24c4191839b8d06) (w 0x17542ad83a90df2 0x12dc33083e31782 0xf362c88359079a 0x13403984830025)) (q (w 0x1db433a8693079a 0x19841f18bc10e26 0x14f43ad8763096e 0x258a11fc23f084e) (w 0xc9c07183070a12 0xd061cc819f0682 0xb6211fc23f075d 0xb663db8725022a)))))) (q (q (q (q (q (w 0x1cd21e6c4991001 0x7d20a1c14303d2 0x15942b184dd0a5a 0x1b5c295810a884f) (w 0x42e13d827f0ac6 0x4a24ac3e30799 0x12660268acd0c66 0x9743ce86510ea5)) (q (w 0x3044316425d8236 0xeda280c0130416 0x1ad436b88d3026e 0x8fc341857d0eb6) (w 0x14f411f82870a7a 0x141e1a28770876f 0x1d94389809b0d49 0x1b5c07386170f22))) (q (q (w 0x15fc341857d1166 0xb3435a45098ad2 0x155c1db84250af2 0x1f2a295c53d047e) (w 0x1db4222827f0706 0x205414381810dae 0x8fc29e83b70a56 0x4e418782cc8303)) (q (w 0x6041d741018202 0xa1c284876a8303 0x2140c0823f0eb6 0x2fbc5fe40858a7a) (w 0x29140334181946e 0x1641b1865a847f 0xf1441a8695180e 0x1ddc3bc875b00ce)))) (q (q (q (w 0x18741768bee8707 0x1343198205043e 0x1a0c2be85fb106e 0x12cc1838085022a) (w 0x21433c878309a2 0x3d44e58062843f 0x10f4224821d0726 0x266c16183b907ca)) (q (w 0x87c21484cd122a 0x134455888db084a 0x3d604286790f06 0x213210ec27f0f25) (w 0xee413d844901c6 0x10a426689150aca 0xe0c07a821d0dae 0x236c2598195060e))) (q (q (w 0x21433c84d10f06 0x87e307877c81eb 0x362176c1150ef2 0x1b8410388e90542) (w 0x39c07687730dce 0x45451b8065118e 0x3662b485bb010a 0x4543d78a790301)) (q (w 0xf8c0c140d981b2 0x45446380e70dc2 0x46c026823e8303 0x1a0c2be81490302) (w 0x20ea0a4c67f0c5e 0x1af403383c501a2 0x15fc0a48bef14f2 0x52604281150ad2))))) (q (q (q (q (w 0xc8c469884908f5 0x1eec3d386df05a6 0x36400981491186 0x19fc31786830afa) (w 0x52604280f505da 0x60651b80e30c99 0x67c228891f0fad 0x19640c087af0f5a)) (q (w 0x60656c83990cfe 0x6e42b18a8508cd 0x274434b82c30772 0x4a0c1c42915b2) (w 0x52421481830302 0x3d41768115020e 0x279a0a4c085084a 0x39c10e81bd1316))) (q (q (w 0x15f436b80d90646 0x1c4c3b287610d06 0x1f5c12f86a481b3 0x158c2af827b0976) (w 0x1444285822b0a46 0x3642148ad90732 0x1d94389876b0b1a 0x196417681490ed2)) (q (w 0x21421280f50cfe 0xc5442b40d989ce 0x3d606c80850cf2 0x2f1c4928aa70879) (w 0x4c1108695070a 0x1c5c3bd8067065e 0x1fbc499875b0efe 0x36404287790a6a)))) (q (q (q (w 0x4c4573414981ea 0xf8c1e986c70732 0x2f1c1aa820d059e 0x884351838500da) (w 0x19c002832f0026 0x41c3b587c90e62 0x6063418611022a 0xf4c15b882705ad)) (q (w 0x17b41cc84170336 0x15cc1ff86130ae2 0x101407180e70ca2 0x15c40d184a88307) (w 0x60c352827d0866 0x2f041e680c7018a 0x16441f18bb3063e 0xcdc273854b1486))) (q (q (w 0x184425b86610c36 0x1c520c0c1810d06 0x10144b98a1100ce 0xc1c2c88bb306b2) (w 0x24cc25b861b0302 0x3d40a480850fde 0x39436f418181b2 0x4f2072c0e301ce)) (q (w 0x2c7c00580490226 0xcbc0db886b125e 0x190c26741839526 0x17a4126827d063a) (w 0x4c0cf8bfd157a 0x139c2a580c50306 0x1fbc49987250f7a 0x46c0268801022a))))))) (q (q (q (q (w 0x1d8c04286830afa 0x1fbc32c893301ca 0x60446187bd0cfe 0x36407a8149084a) (w 0xfa41fb40d9810a 0x2a430a864907ce 0x1ddc1b0877b096e 0x36424f854b0f02)) (q (w 0x2b42054c0850efa 0x19d4277869506b2 0x12cc25d84b70c92 0x12340548be7062a) (w 0x36433c87810efa 0x18643d840a9810a 0x17d435e40f5810a 0x19c30c8bb3080a))) (q (q (w 0x1ea439083668293 0xfda0c0c58b06c2 0x1854369843907ce 0x1d840c1c3dd06c2) (w 0x4c0a487690347 0x127c2a580f50302 0x12dc324861b01b2 0x2e720a4c0850152)) (q (w 0x242c19382cf1816 0xc540c5883f1606 0x19c1cb8b728303 0x6e607185a08317) (w 0x914039842917e5 0x12342778359157e 0x8740c0818b0ed2 0x12cc25c84bb032a)))) (q (q (q (w 0x18440a48be7062a 0x2a425b86830c92 0x36408a81070cf2 0x45c05e4073810a) (w 0x10041cc83070766 0x39c36f84290892 0x1fb2054c2d301c6 0x22413e863f06ba)) (q (w 0x212441d856b09be 0x46c06180c700be 0x22f40b480a91002 0x127c2a582d30cca) (w 0x19243dd848d0e4a 0x18442be8779096e 0x15fc33f862f0d06 0x1efc3b187a70ad2))) (q (q (w 0x2a6042807301b2 0xd6436f84290489 0x12ec0ca84ef043a 0x2a418a84b30972) (w 0x1efc25b848d0c92 0x19e403987790f76 0x15d2039c0d9010a 0x302c39140a98456)) (q (w 0x5263d887cd0fb6 0x204c081852708b1 0xc7c1b582191782 0x2ecc2c883e31532) (w 0x12c00281490f36 0x198430d854b022a 0x3640428073096e 0x293))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,76473192180276620386910322),(3,98967590600839),(5,98967590600851),(7,80274013601808),(9,1425454),(10,5517063027102662613042349071278094),(12,747746615026334872448526532642),(18,113812004331655),(19,1058469619772547207),(22,14161666199),(23,6125911694626787390532569165717521),(26,1008923428546789520),(28,7969898747490334834823),(29,8892123369431062618246),(30,8855274911783164182575),(32,1035951619621830684),(35,3689686616602887684139),(37,1080990366688133217),(41,117578587760863920896786449),(42,121509458231453),(49,11476811910),(51,126456119214177),(52,716157013214765191),(57,9335110970367250685983),(65,1080966727188471920),(66,15503671327),(68,1657386792527913008),(69,131956496031856),(70,62129319837744),(73,126458937524252),(75,1040445326933696657),(84,2332732150293357322966412684484618),(87,76171219020333936612565192),(88,1085481322938507406),(91,76473450479729096623521907),(92,8855491060922825105507),(93,34155991682703462462791694),(94,56630151036942),(95,534854176275425996681086386312),(96,1080987068153249904),(100,7584096335),(101,14564114547),(103,7600878292668575506474),(107,10552596069886031224863),(108,9335137991965014908959),(109,15034097846),(110,98968060395688),(111,116561924391106),(114,503678055741802454991081142448210638528539),(116,1080990368232030255),(119,7600882812768327278739),(121,102816485187731),(122,72543150073168878944133151),(124,842273747377578131),(128,4564086920030774952649828531929232),(131,139101308666014),(132,157240564899854),(133,5132046383321107820783635301638203),(134,123707272863804),(136,131951999737968),(137,1139510222064345228),(140,8892344072205311213762),(141,157232243359758),(142,157232243326990),(143,626468390340875618754145828978),(144,9335137998014409883763),(157,113813010571345),(160,111829918476949987696984103),(161,1360219032015683619),(164,626465367325197166844798836767),(165,106663836270726),(166,106664104706182),(167,106664641577094),(168,15234908294),(169,222108060057634),(170,106663970488454),(171,106664238923910),(172,106664775794822),(173,131952066846832),(175,123709152518301),(177,206722749595752),(178,70730646882077102843486305),(179,810744151738220686),(182,161631296610310),(183,161635054706694),(187,1135020363647705166),(190,3948053617577990176774),(193,911230258961467465012020518991),(194,8892366574258851537069),(195,1058448727105191982),(197,1058472370162294881),(200,128102769434758),(201,905332938320978086),(203,15100985503),(209,7464798306197866507230833546158177),(210,123705662611486),(211,262457192598933338477446643718),(212,10994736881380184383498),(213,102815948431406),(214,1085496718316134573),(217,76473450479738993033724076),(218,128654538801323),(219,128655344107691),(220,1058459724905824283),(221,222657816240204),(224,1657386792527913007),(225,901317066687058524539715969067),(226,63145794036037720617175310477638041634),(227,1080950781651681310),(233,1139534413333717165),(236,1657386792527724591),(237,1135037413930401981),(238,1585393527704830032),(244,1360149213027319846),(250,100067639132328),(254,792729752825872427),(255,32039338462675541940060166),(257,3911160128880882573327),(262,139103053611202),(266,13356005721448724906026),(267,6899906536868456743062),(270,32438411845661),(271,569520125518069660455543775290),(272,450385803542257681),(278,168229171781650),(279,4206308036809350012946),(281,1823976541990764550),(283,102816485367922),(285,842273747041992818),(286,102816350888050),(288,819754100241612915),(289,3689546991818420338694),(290,129207381917903),(291,1892547),(293,62266394888008864868532294),(294,58830449360938),(296,4132561623150680703010),(301,123708145270862),(302,6491118875394148622348106002972678),(307,307043890308155357140560953378),(321,14020088509751536082989),(322,563013181514407965),(323,15100985501),(326,37480390031619712386088988),(333,131956429406390),(338,1013426478418354370),(339,37782621648672199597858850),(340,37480722275698114616983586),(341,8670987630975894544551),(342,9335156013512968044752),(348,4169428075405744930830),(349,53331616178190),(350,9335137998014946844841),(351,70730425426523139070091278),(354,1085494517749325969),(355,1053944578527313966),(356,1013396787844857884),(357,1085491219483205826),(358,1013429226861772953),(364,8265069148673967251487),(366,8560329705973458714759),(368,1085460979356147758),(369,72846340956976084891861126),(370,8486439136441897910466),(371,4192884503126537123842881575225060091647991867),(373,13873563895874768879689),(375,113809185431598),(376,8892141388778314014750),(377,130305953980587),(378,932356186560479374),(380,128656887890123),(381,8855274911783164182546),(382,1058465223336886466),(384,932332544376094855),(385,1035951071879643270),(386,123705595396112),(389,4021741530075397111818),(390,747804643539458836346993467398),(392,1139539912234213546),(395,128656686547147),(397,3689727158896883499042),(401,3959816221),(403,1139526168003281090),(404,121510599155912),(405,123705258901520),(406,111611974123661),(407,8634008573885799587975),(408,9298240006267967496327),(409,343),(410,932341339932188702),(412,1085494517682487497),(413,132503030603822),(416,7342858734635231931292848553943087),(417,1504246261309063182),(418,563013182924087356),(419,1504245711217672206),(420,596758434119240261596547211430),(422,8892371099300633370793),(424,932356183070220359),(436,37782621648665600984367121),(438,1841990940500246534),(442,1058472919917772935),(443,1085484072456282306),(444,8892344074404938547394),(445,131956496351414),(446,9335137998013873119426),(447,15054128499942016950351),(451,12214190110),(452,8892393609601316421777),(454,9298240006267967611082),(455,1085494517279621265),(458,72543851162083700652507251),(459,1712225),(461,512550097706054259509972828188),(462,15503450158),(463,1058448728514551943),(464,14295916658),(466,14161174642),(467,1139543212648308917),(471,1892466),(472,1058448728716075162),(474,794716),(477,76473450479721400176427123),(478,11806997157955764715550),(479,1139539910891774067),(480,15090724700481619345418),(482,100617059360865),(483,8389091376),(484,827020116169976890161529176111),(487,68725987049532),(488,4169432588351825379375),(489,188022394601542),(490,842273747646120104),(491,1008893183855820830),(492,4612203994514123972650),(494,1657386792058101839),(495,8892393593657189851303),(496,15975330753636013957137),(498,98967590625448),(501,1441220607818981405),(502,1657386792259280913),(503,72846304040972138896244930),(504,76473450457213299792085186),(506,37480906774665699647037528),(509,6936818041063652671602),(516,123707273191440),(518,15052993577442286829597),(522,123709890822338),(525,14831853648),(527,2535578531972398459317551496757297),(528,1139534964834394226),(529,94018043166798),(530,139104395829363),(531,76473450412164107633754226),(533,9335133493865563725938),(534,1139543212312625357),(536,626461135863503558927926419470),(537,4575296993366718644258),(539,12987642848257789526113),(540,193520556695625),(541,129205704024239),(542,1085497268005109960),(543,6510313552),(544,43433863667734),(546,139103322177744),(547,1585335794821357645),(548,139102315061402),(549,842273747042107549),(550,8670902069730538381469),(553,194620672491619),(554,8671010159969348993138),(555,102816082452594),(556,37480390175749196260900892),(557,15705333875),(558,72846082621489861283414185),(563,70729023460508926341406892),(564,72844680538322124993282214),(565,1085466478256726191),(566,8338874180054748971122),(571,129206509035667),(572,8671010148973494280327),(574,4169414564054959407135),(576,76473450479741194674503874),(577,4169414546461900922894),(579,936862531476611143),(583,9297861658264031993935),(584,113643639252273256307785762),(585,511814922321583993191346826418778035388497),(586,6509813782),(587,1139543212648005808),(588,596758433860886741731230597135),(589,76171219020333934464827560),(590,131957033337000),(602,9298240006267967332527),(603,413),(613,4132561623149539852322),(615,13429788193594314162220),(617,270241818246070289),(618,1085496717980688557),(619,1139539912099848367),(620,1139539913509036205),(623,62129386946608),(624,1080994218401783980),(625,932341891634372743),(626,1824012830304206920),(628,1085491219147604110),(637,8892267460977691918395),(640,131956496252977),(642,1080966175620202557),(643,9297978731511298220092),(644,76169189644257959229218847),(647,63779392602162),(649,16443400306),(650,70730646661362233630933022),(651,132503030833198),(652,1085491220020134095),(653,15235178610),(654,14161436786),(655,124808731189362),(656,1099002567986659442),(660,131953543487632),(662,139104664068210),(663,134704470073458),(665,1139543209493766259),(666,8634112156672665083962),(667,58830448975883),(668,842268248410013742),(669,1499250),(671,15436529779),(672,1058470170803527726),(678,12215247007),(679,1139540460714754163),(680,139100771664029),(686,9335137998562622144688),(688,1139544862318485692),(692,432),(693,1751918947952836614),(694,1035941727305842822),(695,1837523629186318408),(696,213311967035426),(698,31133529415584817518624778),(699,224856839127074),(700,1139543211977146575),(701,1085481323139809415),(702,3514655),(703,3547451),(704,911196413060111146336152584222),(705,168229171781655),(706,842266599142613106),(708,3514641),(709,62128917184559),(710,1053968768856645731),(711,113813010128911),(712,794704),(714,3874280172425214001186),(715,1085463728604979342),(716,3547423),(717,216060746104866),(718,96768767647759),(719,220458792615970),(720,1058459724905922702),(721,3186983),(722,9297996768449930207290),(723,3186987),(725,9335137998013738844354),(727,1058466872604311686),(729,14942425704640249831496),(730,129206710821018),(731,3481903),(732,24181431311148993462222862),(733,3547439),(734,123155973906528),(735,3186995),(738,3350835),(739,481918149437308975),(740,32989308665882),(741,71032029692171177501450355),(742,134704335569011),(743,1711436585595797564),(744,270241818246037521),(745,86871217586206),(749,8302025743848804311234),(751,3547457),(752,8855364983771751915550),(753,3285329),(754,1013412181007876112),(755,15053106169082507141192),(756,14942074387581001416719),(757,1013395688333213712),(759,5534662808035803062311),(760,1053945129088696474),(761,7626473246915828768984949636587554),(762,76472675495787875253035143),(763,4132561623149539893282),(764,792311850465002674646610427910),(765,3514703),(768,131951194325104),(771,12282019937),(772,10552019549200142417931),(773,108207716328594867174817850),(774,3383639),(776,3514711),(778,62128917250127),(779,1414162721943052317),(782,491568),(783,37783212016548950112084002),(784,4169432588351825379376),(785,70729798241776068778418319),(789,129207784464518),(791,3449191),(792,3481959),(795,72846082657523057020125360),(796,1085497268072161425),(797,131951059410991),(798,1085497268005109959),(800,132506990485703),(803,123157785215034),(805,7583793199),(807,193522435891229),(808,14351832620417824284678),(809,120960574546067),(810,873778601589260334),(811,927848736225615887),(812,3449203),(814,873801144060657778),(815,15705358563),(817,1139534412796608626),(819,15637995687),(820,9298244509318174343337),(821,111229661915688235847770129),(822,130869909538296972991258638),(824,68727195009084),(825,70729318626425204192100466),(826,226506979418129),(827,1382623778508455942),(828,15436898419),(829,139104060350578),(830,68727195140188),(831,420),(832,424),(833,428),(834,63228496027733),(838,134704738500723),(839,563013732679909480),(840,1139540462862499955),(843,8634067134976150306931),(847,1139540461721395355),(850,264949393766436764474719551506),(851,111063224967282),(856,10201743494),(857,9335137998013269033148),(860,76473192009125538680750227),(865,98967590600856),(869,129207717437555),(874,1139540462862540915),(881,1139543212648308937),(885,9298240006267967496307),(888,9298244509318174744777),(889,7600932343567262728207),(897,810742502202261534),(901,1139540461721452699),(903,67707815594503091485016200),(904,76473413581726354863652979),(906,12215009414),(908,102264380375098),(911,100066229723152),(915,202317723639856),(916,4575283464424082759714),(917,1053958323832209555),(919,29058629680),(921,126457797533901),(923,175925820260381),(924,12483182650),(925,1747465381607759906),(927,131953609637935),(928,1612345298024800329),(929,2080555022),(930,936862535436583047),(931,138550679412765),(932,126458938384589),(933,123708951339123),(934,120958829617266),(935,6936818044912748806259),(936,2140052014824209596422),(937,1747451634289860642),(938,8389001245),(939,72541969292388725611028494),(940,562982392235900954),(942,819698566112337951),(947,8633913992795529773191),(951,76473450322095414023987315),(953,265738769448296462),(961,76473450479738993033724019),(964,13577366650333239574576),(966,76471457997162163891142791),(968,1288061931101593622),(971,1139543211977056371),(973,1053955572838318195),(974,166029410197518),(975,1103481976277581939),(976,6899902032168378056819),(977,70730646958599258543751206),(978,4575306002766809038945),(981,86440373038948906868924445),(985,9334894774494520754291),(988,69519949801193041363214424),(992,111061010366579),(995,626470506330017337229587062898),(997,100065222729788),(999,1810529),(1000,71031550081329411241590898),(1001,76473450412170705508991157),(1003,517973337956999210),(1006,13208386732862775025702),(1009,623992506535341893051163557906),(1011,247613398103517339262421909510),(1013,1360130521329647633),(1015,416),(1016,1053942374940098602),(1017,563008781253206042),(1018,196819561537571),(1020,3689565013364829315086),(1021,1612416773058781282),(1022,32438948806682),(1023,15052993577442018426952),(1024,2080587798),(1025,1711436585595928635),(1026,1035951067181686880),(1027,131952066830448),(1028,6510206993),(1029,103366643605651),(1030,3449209),(1031,6125552650302509554137453614694434),(1032,1080990368231456839),(1033,1693417239149863000),(1035,13429788193594314203180),(1036,1747465381607768098),(1037,6510280784),(1038,63779258556504),(1039,1085481322737418398),(1040,517972787932479526),(1041,63779392733266),(1042,68727060521007),(1043,517972787932512298),(1044,8855148803293056737310),(1045,8854941604723439501356),(1046,26391433527334),(1047,129207381934287),(1048,15839617219),(1049,1819509228327788578),(1050,1085463728604979335),(1053,94907429095759373452927002),(1054,115462278439071),(1056,9335137998013269033141),(1057,11142315338119512449038),(1058,819752444262473759),(1061,138550679396400),(1062,32989308600346),(1063,12987435652987310841948),(1064,1139543212648169641),(1065,914316493377355804),(1066,1058472370161959046),(1067,1139543212648317130),(1068,76170997447705630625464474),(1069,4612203985717024194620),(1070,3514721),(1071,12322861933837510909966),(1075,102816283967647),(1080,1630433364417462346),(1083,68725987016733),(1086,1802435),(1091,15033876569),(1093,3416445),(1094,932341340804694166),(1100,6241738779),(1101,1058448728581857446),(1103,1040445325121503367),(1104,139103322128538),(1107,121508719665298),(1108,8597218666330316988586),(1112,1855545175393804336),(1113,138550948626493),(1115,1035930179346415677),(1119,8633787858466026315806),(1120,86447494099215538185011214),(1121,8634112177563386011744),(1122,1085497268004847784),(1126,129206173802669),(1128,846779546028318867),(1129,1288061931101593614),(1130,1040445877024571527),(1133,1139543212648317098),(1134,936862535503962271),(1138,1666400589322141746),(1139,3416435),(1141,1080987069696835665),(1144,128656954998938),(1145,1134993975368638494),(1146,270242369075757070),(1151,1666400589322010674),(1152,120960373448863),(1154,15034163405),(1156,1139543212312363181),(1157,129206509420686),(1158,72846488503903778604712080),(1160,932356185352691847),(1162,1139544862318485724),(1168,120960373448851),(1169,3481963),(1172,851282596235452572),(1174,56630755057686),(1175,96218677321870),(1176,175930249535536),(1177,3416427),(1178,72846267066411499455242374),(1182,129206576603334),(1183,139104597319868),(1184,819734300173000719),(1189,13356005721448725102666),(1193,139103993348301),(1194,1139539913509298381),(1195,287),(1197,13577312604388730871887),(1200,1450044),(1201,481917599077490714),(1202,1548336),(1205,1085494515534741673),(1207,1053955575052951699),(1209,114363102478471),(1210,132503030800430),(1211,1085497268004839597),(1212,1612350795918622790),(1214,9298244509318174605513),(1215,1139535512979595432),(1218,1058469621786099919),(1220,13356433585953380851754),(1221,1288072926217846801),(1222,1630361895557636173),(1223,113813011087375),(1224,131956496130160),(1225,102816485294234),(1226,873795096142823470),(1228,93469629595694),(1230,1049465718582927530),(1232,139102516641946),(1233,1139539913106481325),(1236,21476286524),(1237,14315231909132372639788),(1240,534850549461060152197859377286),(1244,9335106446426121814170),(1246,139100771729565),(1247,1414190210337841178),(1248,213858098929670),(1251,91282533141757310917795854),(1253,792729753027223687),(1254,1058449279075868826),(1258,1058448727910498350),(1260,103366643761311),(1261,139104060448956),(1263,9335137999114122969294),(1264,107212048482320),(1266,8892380109248801398926),(1270,83572547788847),(1273,9335115471769533120691),(1274,8486322025257252274310),(1276,9298244509318241714379),(1281,1630397080533745738),(1284,1288055334031802385),(1286,8154375209170580439187),(1287,896312544523829383),(1288,14765605011),(1289,8633913992795529773222),(1291,936862535235526815),(1294,15637995688),(1296,1040428282691272873),(1297,369),(1300,123708883738702),(1302,1657386792527716369),(1306,1080994218401956011),(1307,43433863667738),(1311,106664641618054),(1312,83572547878959),(1316,113812541137055),(1317,8265082711149895884847),(1318,129207784562858),(1320,1085497266461343889),(1321,747788327911460538984306098190),(1323,4132561623150680743970),(1324,123155973406736),(1326,139101778206877),(1328,9298244509316563935374),(1330,9335137990316284944560),(1331,1040445877024710791),(1333,126458401448070),(1336,927828394320977935),(1337,1504258905759932430),(1339,15100985489),(1343,12683960337),(1346,1548465),(1348,1053969871657287846),(1349,842260551761551502),(1350,111063292403859),(1353,1139543212312354989),(1357,873798944500736151),(1359,100066229674119),(1361,1085468127255675049),(1362,12618608887593540714578),(1364,9335151511563211866284),(1367,96768768532615),(1369,6510313560),(1373,120960373448861),(1374,13355929156955920621615),(1375,129206576603278),(1377,131957033410728),(1378,76171219020333935337275560),(1379,15033630809),(1381,12215115921),(1383,128104850071694),(1385,1080977172481187921),(1386,927841589400035343),(1388,1053963273178300620),(1389,84668905619478),(1390,12215115933),(1391,13208386729564038815782),(1394,14316114608058978811921),(1397,1135033558256984169),(1398,1135033563760001095),(1399,6973693518111499796614),(1401,936862535235526801),(1402,215507366371334),(1403,1085481323139948679),(1404,7158160955549053804686),(1406,76473450479738993235148974),(1409,129206509445262),(1410,594282251513967602572738035854),(1412,842273747042099354),(1413,824246153319178382),(1415,1062978719843836079),(1416,1008885487811043375),(1420,1035951623917658314),(1422,1053955575053140115),(1423,1085463728873414798),(1425,139101778436253),(1427,12322780866295170981919),(1430,3689556004516642701318),(1431,14094123083),(1432,7158178970498392998043),(1433,1035941174596657182),(1434,1139513522210095258),(1435,175930249445405),(1436,927840490828922958),(1437,1053944579600277547),(1441,1630433370859986986),(1442,1085481323140030609),(1449,927828394523099279),(1457,1040445877024596103),(1458,26391433527310),(1460,129207381909651),(1463,932345739992227975),(1464,13577366650333239574575),(1465,129206576603271),(1466,131953073455164),(1469,9335137998015349260457),(1472,1013430876397707463),(1476,123709823778905),(1477,1085495068646301872),(1482,139104597016669),(1483,8782535928374583770026730609524770),(1484,936862535235256395),(1485,492749472607348386295151917373951203164194),(1486,188030649040966),(1488,138553498501209),(1490,7158187983745028841627),(1491,1085494517682217105),(1492,9298001285247925452954),(1497,23623114844),(1499,1842027227269840925),(1500,8633923006042299809964),(1501,1441251945980854319),(1502,23623114832),(1503,842273747377578119),(1504,25233760344),(1506,13208386732862775025743),(1507,1085481323139833991),(1508,1612345298024783910),(1509,6936818032266620067982),(1510,7464550728467797728579036809797680),(1511,1080950781651591198),(1513,9298244509318241558704),(1515,8855364983772758269967),(1516,8855491099955487432747),(1520,1540287703315791951),(1522,9298086840441269624910),(1523,1058470171139063982),(1525,9298212957725321977899),(1526,3911160130530284232714),(1528,100617260548135),(1530,851206721006551054),(1532,927841588460380186),(1533,32438747373585),(1534,481918149437284378),(1535,851274341038809102),(1538,873801144329461894),(1544,131956496015472),(1545,7158183480145871061126),(1547,932345738851205255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2578003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e4108801f1659 0x16343ee836109be 0x1fd43b587610eca 0x1da433f862f091a) (w 0x1cc0a480e90eda 0x9320a4c08501b2 0x192c02e81e70616 0x14d424181c10fba)) (q (w 0x1c5c3bf87810efa 0x18bc25b86490ef6 0x10ca0c0c0850cfe 0xc7420080e3137e) (w 0x10a412684a7060e 0x1f8401e8bd908a2 0x15fc2a587350fb6 0xf63f789330ad2))) (q (q (w 0x1f643e2872d101d 0x70c11587fc8433 0x15c432286510ad6 0x7043fa84630aee) (w 0x22c402e8219091a 0x192c105827d0ee6 0xcbc0098181007a 0x19242ea804b0022)) (q (w 0x16ec33f862f096e 0xcdc04281150ad2 0x93402e830a807b 0x1cfc24181c10303) (w 0xe5c57980131676 0x1a4c2c68979059e 0xcdc324876b0eca 0x12343fa84b70cea)))) (q (q (q (w 0x21433f862f0ed2 0x1cc0a4803d0eda 0x8140fe403d81b2 0xcfc00984f50956) (w 0x19243d382d9067a 0x192a0a4c04d096e 0x19240e0819f0302 0x52419b82c7096e)) (q (w 0x201408d8169009a 0x1efc07289790fba 0x1ef43bc87250f76 0x1964499803d1186) (w 0x19fc3f7857d0c5e 0x21406c80730d06 0x21408a821e807b 0x9540b48bc880e7))) (q (q (w 0x39640486a881b3 0x52603383c5106a 0x524009806504b9 0x16ec341857d0faa) (w 0x17542b480670022 0x107c2a94181896e 0x111c14083c70aaa 0x127c21c81810a4a)) (q (w 0x12dc337861b09ce 0x154c20585f68303 0xa041e3855503fb 0x60439087b502ee) (w 0x12dc33784e7093e 0x154c38985f68303 0x1dc429284470502 0x1cc0c087611096))))) (q (q (q (q (w 0x12dc337861b09ce 0x1ce042849f007a 0xf1c2aa8a570aa5 0x1c943e185250502) (w 0x19bc03981818ef2 0x139c24f803d096e 0x8660c5875a80e7 0x12cc25d88030ee1)) (q (w 0x19e410c83150316 0x60404284b70cde 0x127c01e84b70cde 0x2fb2039c07309ce) (w 0xfa40e24181807e 0x192433783e70317 0x1df429284b7103a 0x1dec38b87810f0a))) (q (q (w 0x60c37587b4838b 0x1fa425b861b0c92 0x86624f86790fbe 0x19bc2a984ed0b21) (w 0xcc407a84b7078e 0x1494140867900ce 0x1cc04281c50432 0x1c4c0c540f5807a)) (q (w 0x101c3b6881d0eca 0xf3c3b486490cde 0x3d42928281096e 0xf404281c50432) (w 0xeb424840f580e6 0x12dc33886610317 0x207424682810d1e 0x1eec3df87c30a4a)))) (q (q (q (w 0x1cc07a87790e4a 0xdca039c03d010a 0x19f421f84c306d2 0x178c2d9837f1032) (w 0x17042e185c50b7e 0xbac28680a3045a 0x2174330862f0cb2 0x208c25b867f09ce)) (q (w 0x14d40e285250d06 0x1c5c3bf87850efa 0x5243da40f58ef6 0x81c267414982ca) (w 0x19432887730c7e 0xe144b941c5946e 0xc7418381c50f6a 0x88455e824d0d52))) (q (q (w 0x440a4801317d6 0x1cf43ea84e700ce 0x24cc3ef87e508a2 0x1cc07a87710fde) (w 0x129a0a4c085007a 0x7f20e2c19b098a 0x12dc1e383cf0cde 0x59400941fd8502)) (q (w 0x7f639881fc82cb 0x8661e289771425 0x3b407581470485 0x8640098bfd0b8e) (w 0x12ec23181c903fa 0xf1c33782050aa6 0x139c0338011096e 0xbac18d40eb8502)))))) (q (q (q (q (q (w 0x16343b487650e26 0x18bc20584070506 0xf3c0fe86610cde 0x149414084b70cfe) (w 0x139c0a4852501d6 0x21401e807301ea 0xdc068803281d7 0x18543da86cd00da)) (q (w 0xb3c3b880671742 0x1f744bc86a902d2 0x1f943f484510cea 0x19fc31784b70fbe) (w 0x1f84398861e8067 0x51e22882ea80db 0x1b41a287db1056 0x154c20584070392))) (q (q (w 0xa041e38525079e 0x1984337862f0066 0x3d407584b70cfe 0xce039803d010a) (w 0xa0c4c683ab0635 0x18bc499867105d6 0xa0441186610cde 0x149425b867f0fde)) (q (w 0x1c943db87bb0f86 0xcc46187bd0ef2 0xce042803d00e6 0xf60cd81c9094d) (w 0x1a541d180590861 0xb2c1c587190eee 0x9c1ac83810722 0x1344418875b0902)))) (q (q (q (w 0x20c437186b280db 0x38c1dd407389a2 0x20c430e884d040a 0x3ae46d819509a2) (w 0x1e0c036807304f6 0x1b601980850cf2 0x1ce45981330d99 0x230410e81e30301)) (q (w 0x187436681330dda 0x454341857d00e6 0x38207ac7d50f0a 0x1b407a4149859a) (w 0xde2036c033093e 0x109420e89a1059a 0x15e207ac98b01c6 0x6061c0842d059a))) (q (q (w 0x4dc34a80f50eee 0x66e3ba86830afa 0x12ec3eb80470949 0x1dfc3bd8a1307be) (w 0x66c35b404783be 0x2a4c023419b84f6 0x1a54110820f0026 0x1d6c35b8205026e)) (q (w 0x1df429a819b0c3a 0x1b4019877b0e2e 0x11e04287ef1266 0x5b42a3801b1259) (w 0x1144169882108ea 0x1b0c08981588337 0x4d458c8aa3065a 0x1af419781b70a32))))) (q (q (q (q (w 0x166c21785a90336 0x1b0435786ab0d6a 0x19fc31786bb0d8e 0x7f654981df0126) (w 0x1a2407a81810db9 0x4cc07ac6db026e 0x214341857d03fa 0xcac09985ea8303)) (q (w 0x604009877300ae 0x9fc13d80330542 0xb0c3e9405784fa 0x7f626d842f0c6e) (w 0x1b84228819f1735 0x86637386e50da2 0x15e023806d00ad 0x39c30b822b0d49))) (q (q (w 0x1aac36386c10d5e 0x52210fc5690afe 0xf7c01d80c309b6 0x574124857100a6) (w 0xf434487671426 0x3d4228813708ce 0x1b6c36886e10dae 0x1a0c2be80930dce)) (q (w 0x234a01dca93040a 0x15f401d821d0b3a 0x87201dc2050d06 0x4c10382190f56) (w 0x15f4273821f0076 0x1a6201dc61d0d06 0xf7c0c081fd041e 0x2a4c2338a130532)))) (q (q (q (w 0xa1c0818205010a 0xc12029c033026a 0x4d402980130412 0x11c02b861d0076) (w 0xcc04287ef1266 0x8ac3f1403b80da 0x4cc37680e70c2e 0x15a42bf80730d9a)) (q (w 0xcc036803b0f0a 0x13d40e682a88077 0x11e24682a10112 0x1dec029c4b70c92) (w 0x1df401d87810e2e 0x179202bc49f010a 0x1b630e86b70426 0x1a5426082211659))) (q (q (w 0x1adc15081370112 0x1c5c3bd84b70c92 0x1f74305801f00da 0x1b402b877f0a6a) (w 0xec019877d0f02 0x15e042867f0c5e 0x1b0435780470d89 0x1b84023406d8d92)) (q (w 0x10409985050da2 0x9fc020c49f00da 0x234a036c4b70c92 0x1a0c2be821d0406) (w 0x1cc09a86aa80e7 0x84c10582110d0e 0x17aa07ac6c90d82 0x69a081c6e90426))))))) (q (q (q (q (q (q (w 0x6f401f80170456 0x234c30b814503c6 0x1a0c2be821d0f22 0x40a01fc5690afe) (w 0x187407a803f0266 0x21401d849f00da 0x2072036c0570066 0x12fc2b381bb0a46)) (q (w 0x2240a9842f0976 0x1b0435786c50d56 0x5b207ac6c70d92 0x7c34485a90442) (w 0x1f7409b859b12f2 0x1b9c36886e108a2 0x19fc3178505116e 0x192413d82a101ea))) (q (q (w 0xa8407a8133096e 0x9fc13d84b70c92 0x7c57a40f584fa 0xf4105859b12f2) (w 0x1abc36284510fba 0xf636386c90d82 0x1a940b487dd0f89 0x8ac00981f905f6)) (q (w 0x2ff40a28195009a 0x8744698617007e 0x15f408a810301ce 0x15fc33f862f0d06) (w 0x4cc30e82050ad2 0x1b407a861d007a 0x18bc01d803300ae 0x2143f789330cfe)))) (q (q (q (w 0x28dc0178370807b 0x194425f82e902da 0x22427a86030b52 0xa842bb859b0ae2) (w 0x15a42dd84b70c92 0x1f943f4873d0faa 0x1f743c2827d003e 0x1f7c3f2845112f2)) (q (w 0xbe3f4867f0c5e 0x187432582111659 0x1f744bc801f005e 0x2bac03687e508a2) (w 0x1f7c3ea873d0fd2 0x21433f862f007a 0x7e01d80330886 0x1acc49489090539))) (q (q (w 0x17da017c6e3074e 0x187433885530826 0x1adc09988b30db2 0x19bc273854b0e2e) (w 0x12dc019849f0a4a 0x122c3fa403b803e 0xc9404984fd0996 0x81401f84bb0392)) (q (w 0xa041e386710aa6 0x19bc31785250076 0x7c04284b70cfe 0xee24f803309ce) (w 0xb8c33381931439 0x12e40f98419082a 0xc5455f8245127a 0x2e2427d403d8702))))) (q (q (q (q (w 0x154c262859e807f 0x4cc11688b30b82 0x1c5c3bd854b0d6e 0x19bc32c850d0146) (w 0x14d425b867f1046 0x15ba02bc5250efe 0x11442bb82eb0d0a 0x198436386af0d8a)) (q (w 0x1b633f862f096e 0x58a044c7310995 0x3d6281844f0916 0x234c0498a730db9) (w 0x21408a85090932 0xd6434185fb0afa 0x22407a81330702 0x118c19281c900da))) (q (q (w 0x81420285530976 0xf1c33886610cde 0x1494273854b096e 0xcc01d80570502) (w 0x54a019c01f010a 0xee26384c90376 0x1e0440e848d0d1e 0x14943bd87170efa)) (q (w 0x54c0dd854880af 0x118c3ed872d09d6 0x1cd4265406d8392 0x204c3fa818a8113) (w 0x19840368089091a 0x19c4192867f0c5e 0x12dc33785530392 0x1b61e385250502)))) (q (q (q (w 0x208c17583ab1055 0x1b425e87db08a2 0x18bc2a983250392 0xf1c33886610cde) (w 0xa0429284b70cfe 0x7c042803300ae 0xce2728642803f 0x1f1a02bc2010025)) (q (w 0x11c325406d857a 0x24e00f87388113 0xdca07ac37706a9 0xf4c13e82d115ca) (w 0xe642ff857117c2 0x31c1ff87130ca2 0x2b6c5e08405063e 0x1da41f185911766))) (q (q (w 0x186c2ea80e30a76 0x1a0c30884b70cc2 0xa1c3b1410389ce 0x40c29d81358dae) (w 0x24c073801f010a 0x14ec3dc876c8207 0x40c042801f07c6 0x54e00f853a8207)) (q (w 0x24c0738103026a 0x15ec1ac843c8207 0x17e209ac067177a 0xcbc0094163809e) (w 0x10e41d587e682db 0x2ecc3b08aa500be 0x42c5a2842680bf 0x2afc3b586a504f6)))))) (q (q (q (q (q (w 0xd64202831f00be 0x1d8c44385911766 0x1c4c0b18693026e 0x186c35a80c50eca) (w 0x46c00b804d0c22 0x45408386830afa 0x200425b85d50eb6 0x21400f81530206)) (q (w 0x58c204876280bf 0x1d943b687130f4a 0x17c35a8769018a 0x12dc2ea801f0eb6) (w 0x1a0c2be811b002e 0x40c04281531002 0x91200bc1530ee2 0x2ecc5de840506b2))) (q (q (w 0xdfc008836c80bf 0x1ac009408580ce 0x40e5b7801280d7 0x172442680c5045d) (w 0x2bc27441079002 0x2062085c38114c2 0x1742f4856b1066 0xc6402281fe822b)) (q (w 0x31c0b1ca73068e 0x119423185528303 0x179c17483d28317 0x45c1ff83c10732) (w 0x2ecc2c88adb080a 0x1c4c1438763110e 0x38c07380ed0dae 0x1a0c308857d0c36)))) (q (q (q (w 0xa0425b866f0316 0x41c00b81530126 0xf1c25b866f0316 0x7c00b80930502) (w 0x16ec3ce866c802f 0x24e2fd8162803f 0x236c0d981cf092d 0x254c48640e795fa)) (q (w 0x283c4fa40ed89a2 0x221c3dc410786ae 0x54e004862a822f 0x191a0b1c74905f9) (w 0x62e34a878106de 0x16ac26886411279 0x17842c8419386fa 0x1ec58288dc834f))) (q (q (w 0x17841eb41b3862a 0x72624786bc8377 0x14441cc8b2f0499 0x213a0e6c67f0cb2) (w 0x73e35586cd081e 0x4a0b8c1710025 0x5ec00941b18362 0x1e603c801282f7)) (q (w 0x4a0bfc17f0025 0x1d4009417382e6 0x2060ef808080eb 0x4a03ec1df00f9) (w 0x77c0da41f983f6 0x7ee0ef8224836b 0x4a037c06f0025 0x1ec00941f783ee))))) (q (q (q (q (w 0x7ce0f9801280f7 0x4a0bac1750025 0x7c400941fd8436 0x7fe497801283e3) (w 0x4a100c1df0e55 0x27940094203933a 0x86644d80128423 0x4a10dc1df1371)) (q (w 0x2884009421f9492 0x8be5498012844b 0x4a11fc3350025 0x2be40094245911a) (w 0x97e58f801284bb 0x4a141caaf0025 0x285c00942999222 0xaa649a8012853b))) (q (q (w 0x4a15bcacf0025 0x2cc400942bd91a2 0xb2e0ef87828587 0x4a16bc1df17cd) (w 0x77c2e542e39546 0x39e0ef80e685d3 0x4a176c1df15dd 0xfec00940f981f2)) (q (w 0xc160ef85f085f7 0x4a185c1df0ce5 0x59c00943199152 0xc6e4e6801282cf) (w 0x1ae2192c3b10025 0x77c5dc432b83be 0xcbe2a68012865b 0x4a041c0830025)))) (q (q (q (w 0x13640094335961e 0xcfe22b8012867b 0x4a1a3c1df1639 0x227c009435d92d6) (w 0xda626b801286cf 0x4a1b6cbbf0025 0x11a40094371974a 0xdf6271801286e7)) (q (w 0x4a1c1c1df16e9 0x272c009438b88d6 0xd361a680128723 0x2da0d6c1ad0025) (w 0x165c00940b783be 0xec63e88012874f 0x4a1d9c4b50025 0xe7c00943b790b2))) (q (q (w 0xee62fa8012873f 0x4a1e0c4790025 0xf1400943cd8876 0x6160c28012878b) (w 0x3ba155c2ab0025 0x77c3ab40ef83be 0xf7e41a8012879f 0x1152013c0270025)) (q (w 0x77c40f43e783be 0x77e0ef850087d3 0x4a1fbcaf30025 0x41c009403d807a) (w 0x4e0d98012820f 0x176a0a9c2b502a5 0x18345ce41b38742 0x242c30d8327059e)))))))) (q (q (q (q (q (q (q (w 0xf8c18a805f1606 0x6ce0d9882e856b 0xc9e232845f0a19 0xc54198838d0b5d) (w 0xe3617783a68663 0xaa425984f70531 0xa6603d8315157e 0x1b2c18a82fd07dd)) (q (w 0xba603b82e88553 0xbf61c0812f016d 0x9121d3c20b09e1 0x60c3ec424581f6) (w 0x186c3de87e10f5e 0x1f6a0c1c4b70c92 0x5c47940b98172 0xfee1f6868687df))) (q (q (w 0xd0a0a1c1450285 0x28b402d83650942 0x13c30443438fd6 0x1872027c5690b32) (w 0x40c3248205008e 0x1c0437f804b096e 0x1bd438487050dde 0x2440814407802e)) (q (w 0xc540098abf0ada 0xcbc33c895500f6 0xcc424f854b080e 0x59437f40138cf2) (w 0xa72048c0170dea 0x123423a82cf072e 0x1db43b187690b1a 0x4c048867f0c5e)))) (q (q (q (w 0x1f740b482c682cb 0x12c3df87bb0f7a 0x24403d816502da 0x4e009867f0c5e) (w 0x4c00b853b0de9 0x59429d832e82cb 0x14f437a40138026 0xe74009801702cb)) (q (w 0x91432a40138026 0x1ee10f807b04ba 0x87430e81bd00e5 0x1d943ad849f04fe) (w 0xe1c00982870dae 0x4c013885480e7 0xc8c02041bd80e6 0xbbc5e783bd078e))) (q (q (w 0x12dc2ef8649037a 0x4c00b86f70ad2 0x4c013807a8083 0xe1a020c0730082) (w 0xb243564073802e 0xb1c17781c704fe 0x12343178adf02d2 0x1c1c38287090cfe)) (q (w 0x10400980170dee 0x5b60b6807a8027 0x14ec02080730026 0x14f4039401380e6) (w 0xad2009c0130083 0x6f603380790df6 0x6f438681b90eb1 0x1e44cc8205032a))))) (q (q (q (q (w 0x1cc03383c50206 0x40e00b86fb0dee 0x40c37f80270079 0x1cc00980170df6) (w 0x12ec31e403d8cf2 0x13a41aa8307094a 0x44c08041038702 0xb8c3818579083a)) (q (w 0x8bc2168049036e 0x8fc17783810df6 0x11443f789330206 0xf404887070e0a) (w 0x12600b801300e6 0xa043388405007d 0x1bdc1c080490e1a 0xf400980170122))) (q (q (w 0x19e414c8012807b 0xf4039816d007a 0x1cc29e80730a76 0x2094029873e8027) (w 0x1c4c3b2876d0ed2 0xf624f80130eb6 0x22201fc0530c95 0x19e416b4049904a)) (q (w 0x2542ba40538026 0x14e029853a8113 0x19d438f403d807a 0x1ad436b812d0ec6) (w 0x1bd439f84b704fe 0x4c00b875b0eda 0x1bfc09888288123 0xc8c35686cf0266)))) (q (q (q (w 0x1bdc382820b011a 0x40600980170e12 0x67c4138359090d 0x1ef4105808d12f2) (w 0x1de43df87bb1186 0x4c33f862f007a 0x1f8402487d88227 0x12dc32487c90efe)) (q (w 0x1262b485bb0286 0x1adc31d83230d55 0x5b6094812d025e 0x4c048804b0226) (w 0x22438c41b98202 0x210c0d0877b0efa 0x7ac1c18049037e 0x1340388a530c76))) (q (q (w 0x16ec080803d0372 0x62a044c0130ad2 0x7a20c5c6b70256 0xcc40b41b997e2) (w 0x2e43eb86850e82 0x9f411481b90fb6 0x67c13289630502 0x16445e0831f0316)) (q (w 0x5b408983e31766 0x1a0c42e803d0092 0x15fc2dd84b70cc2 0x4c33f862f0ad2) (w 0x35418080e300ee 0x14ec08080890122 0x5c0d240338122 0x12609b868a807b)))))) (q (q (q (q (q (w 0x9fc15186ad0412 0x1bdc009803d0d9e 0xf600b84b70baa 0x226341885d00bd) (w 0x24600b803d0dfe 0x40618388270a75 0x19c2c8835912e6 0x1bd4382803d0dfe)) (q (w 0x4c0488707033e 0x2eea01ec0170dee 0x2b7436b827f1596 0x4c25b85d50eb6) (w 0x14e0298091807a 0x200c338820704a1 0x44e3e182811262 0x24408185350a75))) (q (q (w 0x1ada0b6c0330efe 0xf40338779025a 0x4042b6418b8122 0x4063de87bb033e) (w 0x42c1aa8a6b0af1 0x19c01981010702 0x4c04880530316 0x69658882be8203)) (q (w 0x1c40d2812d138d 0x62c0338101009a 0x24401e85690b76 0x21c2080c01300a6) (w 0x217429d81350a6a 0x25cc183877f0d06 0x5b43bc859106b2 0x1fbc499803d00ee)))) (q (q (q (w 0xcc08080530122 0x3c41a08852826b 0x2bdc00483370a76 0x9fc4b987ef1266) (w 0x15a42bf80311076 0xf8c1e9830101c6 0x4d41cb8355059e 0x40403b803301aa)) (q (w 0x2443418611007a 0x25cc57b80af0026 0xcc01e8053072e 0x2a441640af8202) (w 0x67c4b1805104fa 0x1edc34e81a50c3a 0xe1452581dd0f7a 0xc0407183590702))) (q (q (w 0x404019803d01aa 0x14c048868310ba 0x14605781350026 0x1f4c36f868d0559) (w 0x20ec13d827f0ac6 0x10f41fc803101e2 0x14ec028897306aa 0xc040718af70012)) (q (w 0xcc01e807701aa 0x2442b4857f0202 0x1ef2018c0af026a 0xc408587c30fe6) (w 0xc040718135015e 0x1dc009805301aa 0x4040488033007a 0x137c19081c28063))))) (q (q (q (q (w 0x114c2868543074e 0x15dc12c86290c8a 0x19242dd86590032 0x15a433f827d0baa) (w 0x66105864b096e 0xc2019c28110b5 0x192a01ec01702ca 0x1461058569172e)) (q (w 0x1d9438980190eb5 0x4c24f846f07ce 0xc200cc0310eda 0x6600c80538a7a) (w 0x16bc3b884050065 0x4c17483150326 0xf8c01e875f0eb6 0x1d8c018801307ce))) (q (q (w 0x66018853d0032 0x194c5088b430d21 0x299c27d87710e2a 0x1db4202893306b2) (w 0x1441da87ef1036 0x1d94389875b08de 0x4c01883e3007a 0x2cec3b58031075e)) (q (w 0x14c00c80130ec6 0x4c0cb803c8027 0x1f2009c0310a7a 0x16bc1068b03012e) (w 0xd4a00cc153062a 0x69c37f403193f2 0x1162019c013002e 0x4ac35e403d875a)))) (q (q (q (w 0xcc009859111d6 0x201c47540518192 0xcc00980510b22 0x14e3358a5880a3) (w 0x19243d387630a7a 0x4c01987bf096e 0xd842c5403380a2 0x2462de86de80a3)) (q (w 0x1ab204bc37b0065 0x1a2c01980a9826e 0x192437e848d07da 0x1c240098705096e) (w 0x12341fd40af802e 0x4b4362812d0d7a 0x2bc25b86490066 0x2bc019812f0026))) (q (q (w 0xce01980af1322 0xce019853d012d 0x1bf453880bb0d15 0x2be1e283de812f) (w 0xa042e785b31065 0x4c435640bb878e 0xf8c1eb40c9802e 0x1bfc1b180170dfe)) (q (w 0x1a2c00986fd0266 0x5c35680170192 0x2be05780668193 0x2be05781370dfd) (w 0x1bdc075819b0e0d 0x1a0431887050dfa 0x2bc3458ae50b46 0x175438080330dea))))))) (q (q (q (q (q (q (w 0x4c35686ef096e 0x15ba075c679002e 0x104c20884cb028e 0x1c341f782850aa6) (w 0x222c38284e701d6 0x203434086310fde 0x1a2c10785770cfe 0xcc37a86ad015e)) (q (w 0x9fc38086ef0c3a 0x1bd429d80170dee 0x324367853d002e 0x1ffa057c0170dea) (w 0x103421f8ab306b6 0x15dc09b86ff0872 0x217410482070d16 0x1c0437786830c3a))) (q (q (w 0x5c37e86f704fe 0x32436786ad0026 0x1032057c017015e 0x3ec09140c98aee) (w 0x5ec1708a9b00c6 0x1bc02b812b0d6a 0x1be019833b015e 0x25d40b3869f0245)) (q (w 0x236c07681f31536 0x4c11784d110ae 0x154a075c033015e 0x104c292820f0996) (w 0x1f0c34e82a3050a 0x10dc3bc87250dbe 0x12dc2ea861b0cde 0x22cc01984e70026)))) (q (q (q (w 0x1d403340ed824a 0x3c456d80c30246 0x2b1c35f81c901f7 0x127c076832f0026) (w 0x1bc197867901d6 0x10141dc40eb815e 0x12dc30d8bb300ce 0x2b942d1819a8203)) (q (w 0x1eec3de869d04fe 0x1edc39287a70dbe 0x12dc2ea81010ef2 0x49400986810c62) (w 0x8a406c4101865e 0x3ee07d813e81b3 0x5ec03a81b71331 0x4c403386be8263))) (q (q (w 0xcbc019822f0202 0x40607580af00de 0x10dc0928ac701f5 0xcbc00984b70c36) (w 0x1a142ca847481f7 0xb4c2e781c5131a 0x1f0c46187bd0502 0x1de439287a70f76)) (q (w 0x18c425b866f01f6 0x40400986811246 0x1be057806f01d6 0x1b5c075c7290645) (w 0x12ac18e830714ba 0x16343b58b3b157a 0x10e405d87710596 0x1a0430d866f1246))))) (q (q (q (q (w 0x1d943b18761096e 0x19e4019875b0e26 0x21436640fb8026 0x5140ce822b17ca) (w 0x21341318bc11566 0x22cc35b80e307c6 0x19c06a812700d2 0x12dc330868310ba)) (q (w 0xcc07385690afe 0x21609580130cf2 0x139c3bc87250225 0x12dc33785d50066) (w 0x40404280ec8203 0x127c33c803301ce 0x3b6057806f01f6 0x8a4091802904a9))) (q (q (w 0xf2403388ff01aa 0x10041ff83070732 0x73c42780f1080a 0x1964080808501da) (w 0x1a0c33f85fb10ba 0x19e4019849f01ce 0x2bc03780fb0026 0x2ff413f86aa810b)) (q (w 0x1a407186c70d6e 0x4ac03380d5024e 0x297407586de81cf 0x3ae39287790a96) (w 0xbac41983ab09c9 0xf1c14085550a16 0xc2407587c30a4a 0x2af40cf84ab060e)))) (q (q (q (w 0x1e9c3dd88c30f7a 0x19843bc87b70e4a 0x248c31884b70cde 0x4c33f86590d02) (w 0x7b400a881a81d7 0x16c10483630fd6 0x1dec3bb8695002b 0x16ec34185890026)) (q (w 0x2fec37340ed8ad2 0x2fec36e41018d46 0x36413041138d36 0x1a84344845104fe) (w 0x4040cf81130fd6 0x18c42b4857f0b76 0x3b406cc0130d02 0x19c06a831714ba))) (q (q (w 0x3ec07580e70026 0x1ada076c033084a 0x1e6a080c5a5024a 0x35408080d901e2) (w 0x39c03380ed000a 0x3ec009808501d6 0x104037c0af00de 0xa8c44385f28083)) (q (w 0x157c2b2852304f6 0x139c2688639041a 0x1dc4330806f08de 0x1a0c42e84390176) (w 0x1d8425b866f0baa 0x1d943b180410026 0x216019875b0e26 0xa8c06cc4e51065)))))) (q (q (q (q (q (w 0xb1434b82e70752 0x2ecc1ac831f080a 0x1bc23788870b22 0x2ec3b884250cc2) (w 0x1754341885d0872 0x4c3b084b70cde 0x1c4c3b287630082 0x21604280330eb6)) (q (w 0x216042853d00dd 0x206c21f84390079 0x186c15d83c70e6e 0x16c10483630baa) (w 0x1d8c3b08693096e 0x14f4009875b0eca 0xf6020806f010a 0x10601e812f015d))) (q (q (w 0x2b6202dc129015d 0xcc009802f084a 0x2f842a3847480df 0x1af436282d308a2) (w 0xbc03786c70732 0x4a4009841d0a7a 0xf4019812d0d6a 0x18443408631015e)) (q (w 0x66c265402f8d06 0xa142d185530826 0x1b34572820f0a4a 0x1b1435786bd0d0e) (w 0x14f435b86ab0d82 0x18c401788b30c3a 0x12dc34085d50cde 0x4a402084e70026)))) (q (q (q (w 0xf4019812d0d6a 0x22cc5204033815e 0xcc02d8041005e 0xbe01e80af025a) (w 0x1f7c3f28aed1041 0x1d9400a86928067 0x15a42dd84b70b0e 0x1d8c0098761024e)) (q (w 0x32200ac073015e 0xd7c1918ab3040e 0x1d9438988871036 0x1d8c03980130ec2) (w 0x4e3ad80150dae 0x4e0098197015d 0x4e009802f0a75 0x181a00acac715b5))) (q (q (w 0x4c3c5875f0012 0xbc09686b0805f 0x2400b86fb001a 0x4bc04040138026) (w 0xbe12b8012802f 0x4c3d081090ba5 0x256c2a38614807b 0x19243b687610ec6)) (q (w 0x12e425d8315096e 0x4c0d88679066a 0x1d8c02f81a28083 0x186c24f854b0eda) (w 0xdc202dc4b70c92 0x9c413c827b12c2 0x1da2037c0130362 0x146c1d9405b80b6))))) (q (q (q (q (w 0x4c020806f00b6 0x150403c81508083 0x6c418a81070d4e 0x7f4475405b8026) (w 0x1bc32483d509e6 0x4c1028083096e 0xcf425d81f9062a 0xcd415583b30972)) (q (w 0x4c02081b10cf2 0x16a020c0410a76 0xc542a086790a76 0x1e7c554405b8026) (w 0x112417989f280df 0xa5c59189bd0852 0x1da2039c01301ee 0x1c32042c77107b2))) (q (q (w 0x8c400940af87b2 0x32611a80128177 0x4a073c2370025 0xa3c00940eb8522) (w 0x3c60d7801281db 0x4a07dc1b10025 0x3fc00941018cba 0x3de07b801281ff)) (q (w 0x4a07ec0fd0025 0x9ac009410784de 0x49e13880128227 0x4a098c2750025) (w 0x9cc009413584ee 0x51e14b8012828b 0x6a20b2c2790025 0xbc116416d805e)))) (q (q (q (w 0x65e0d580128317 0x4a0cdc23d0025 0x9a4009419d8472 0x68e14a8012833f) (w 0x4a0d2c2930025 0x188c00941a984da 0x6be10080128357 0x4a0d8c6a70025)) (q (w 0x108400941b79346 0x6fe4908012837b 0x4a0e1c5850025 0x86c00941c58432) (w 0x7264ec8012838f 0x4a0e7ca8b0025 0xbc2c141dd877e 0x8064ea801283d3))) (q (q (w 0x4a106c5390025 0x1544009420f9576 0x86e1ea80128433 0x4a10ec80b0025) (w 0x2cd4009421f951a 0x8b615e80128457 0x4a079c0f30025 0x1d3400942318586)) (q (w 0x8de017828c846b 0x4a11ccc130025 0xbec00940f981f2 0x8fe5d48012847b) (w 0x4a122c3050025 0x8ec00942518616 0x95e3a780128477 0x4a12cc31b0025))))))))) (q (q (q (q (q (q (q (q (w 0x2404009425d864a 0x98e4b7801284c3 0x4a132c44b0025 0x113400942698656) (w 0x9b6196801284d7 0x4a041c0830025 0xd1c009426f867e 0x9ce584801284e3)) (q (w 0x4a13ac3690025 0x25fc0094277907a 0x9f61b6801284f3 0x4a13fc3710025) (w 0x2f2c009428186e6 0xa363d08012850b 0x4a147c5410025 0x11b4009429189aa))) (q (q (w 0xa563d980128527 0x4a0e9c1d30025 0xbc3a842978762 0xa661d98012805f) (w 0x4a10bc2170025 0x94009429d876e 0xa8e1cf8012804b 0x4a156c3c10025)) (q (w 0xf3400942b59326 0xafe4338012857b 0x4a0c2c1850025 0xaac009415f82be) (w 0xb0e60280128557 0x4a0c3c1870025 0x7fc0b340138f1a 0x7fe3e5876c82cf)))) (q (q (q (w 0x26c04e858d0a21 0x59e1068166858b 0x152c08b420d856a 0x45e29f87630eda) (w 0x53408083a50525 0x1dc432786d6858f 0x1dc410a876a8593 0xd4a10ac6811246)) (q (w 0x1db410a830701b6 0x104137806300f2 0x36e08b81950a7e 0xa6a137c1fd0721) (w 0x1e410640db81b6 0x8d4164871501ee 0x186c3b18bb3080a 0x45c06d853f096e))) (q (q (w 0xb412a40db8536 0x5a41838403005b 0x201446187a3049a 0x12c16180ff0f7a) (w 0x20c29d8025029a 0x143cd4117832a 0x6ea165c04b0593 0x30c0688801158e)) (q (w 0xb2c071810704aa 0x6ee29d804b02f6 0x18c43de8bc50f75 0x6ec3d3853b0d02) (w 0x36c0418041022e 0xc0c07f8164822f 0x16420ddc0250586 0x5ec4cc806b11d6))))) (q (q (q (q (w 0x2f143de42cb8096 0x18c416587bb0f4e 0x6ec29d80830d02 0x10602080db022e) (w 0x2a9206dc97506f9 0x2994200411787c6 0x10941f2831712ea 0x142a165c0fb01d6)) (q (w 0xb5e2c687710a4a 0xb863418611022d 0xddc2bd873301bd 0x18c17082e780f2) (w 0xe641d283a10ec6 0x197c29f80410526 0x14bc290429381f6 0x36c17380070742))) (q (q (w 0x15742ac89de85c3 0xb9e29683e512ea 0x10dc19d826f0935 0x45c1cc852105ce) (w 0x12dc30d80f70352 0x18c17086830c22 0x197c29f829301fe 0x1d8c07d8041030a)) (q (w 0x2cc3e781be84df 0x2ce137814d0ec6 0x3ec0ca858d0fe1 0x2cc03c82f5060e) (w 0x732149c26f020e 0xb220e6c7bd1186 0x2cc14980fb020e 0x45c3b140b384de)))) (q (q (q (w 0x36c47883990666 0x67c0598101047a 0x10407d826f020e 0x9ec4b0827e8167) (w 0x236a06dc12702ca 0x25d40fa410184f2 0x8f65428230822f 0x3740fc817302a9)) (q (w 0x36c073819b0716 0x1040c280b30a7e 0x1f0c07287b48167 0xa0433c82aa81cb) (w 0x55607d825d0476 0x564151817b04a9 0x86c0938101053e 0x55407f82310a2e))) (q (q (w 0x40607d82e304ca 0xc1c3dd88270f79 0x25d45328a1100ce 0x14ec080822b0016) (w 0x65c0ca82390586 0x55601281bb00c6 0x7a402780c70ced 0x230c0e6869d0e86)) (q (w 0x19c37f87250f7a 0x941c68057009a 0x5c424d404f8a76 0x55404a8195009e) (w 0x940dd819700c6 0x258405980410202 0x2cc012823904f6 0xc5c10f879a809f)))))) (q (q (q (q (q (w 0x7e204ac4250596 0x404117809504e6 0x126c0b8825482ab 0x1e6c0ce826302e7) (w 0x66e0aa8101032e 0x8a446188e50f85 0x66c0b281f9078a 0x40433f865902aa)) (q (w 0x86c4b281448203 0x404102851712ea 0x10402781018a76 0x18c0dd404f8166) (w 0xa0c12a4155804a 0x2654083814d02f6 0x66e059804f01fe 0x30c06888010d59))) (q (q (w 0x38c0f8814d04aa 0x145c10d804f01fe 0x2cc020819b12ea 0x13c07f83030026) (w 0x2cc0cd89750a2e 0x186c21b40138082 0x1d5436f41bb896e 0xcec00980e50376)) (q (w 0x55407b819b040a 0x2cc020804f01fe 0x10606487108027 0x4c2027c5070ed9) (w 0x1dac02780b384f6 0x53c03c816681cb 0x5560e182b502ca 0xd520b3c3dd0f51)))) (q (q (q (w 0x8b2018c0310ff6 0x4a0cdc00b0346 0x192402941a3865e 0x20c02587a7096e) (w 0x9f407e807b0202 0x48a009c1a30026 0x862029c0d500ea 0x6941f2407380e6)) (q (w 0x37a03ac26501da 0xffa03dc2a50e8a 0x1ea080c4190742 0x197c163874900f2) (w 0x4c080805b02aa 0xa6428f815e8203 0x7e40eb838b053a 0xad433182970052))) (q (q (w 0x3ec0c3825d04b2 0x53c0b241558026 0x55432f82c70386 0xbe422741a38a7e) (w 0xe435a41a58802 0x184455283db0506 0x105445389610d06 0x184455283db034a)) (q (w 0x140a2827b0d06 0x4040aa88f10732 0x147429f81a30026 0x14fc080815511e2) (w 0x40618c8b8a8073 0x4320aac19f0e21 0x4363b6814504f6 0x2be38280af0e0d))))) (q (q (q (q (w 0x7fa027c04f0ed5 0x2cdc3b841a385de 0x8140ddc2870dae 0x1dac042876c8387) (w 0x2be0578708810b 0x6260c6818903f1 0x15920c6c529053d 0x6a420e8749146a)) (q (w 0xf940e1837c839b 0x1ec1d085210a5e 0x3fc3a4814d00f2 0x15a42ef81970cbe) (w 0x14fc02d81cd020e 0x53203dc0130072 0x41c0cb80ff05c2 0x197c29f803900f6))) (q (q (w 0xfdc09c407b80b6 0x37c08f82cd05ee 0xe2158003083a 0xc2b485df0375) (w 0x3dc1188749040a 0x1ec29f80390026 0x39c06d400380b6 0xc0c28101022e)) (q (w 0xe29f801300f6 0x80203dca7717f1 0x1bd2011c0210046 0xc071801300f6) (w 0x65409840038072 0xcbc001403984f6 0x9c161825c8007 0x1ac206dc0030026)))) (q (q (q (w 0x3fc32a807f026e 0x16c0018013004e 0x5c4016402781b6 0x8e4009807502be) (w 0xb600180250586 0x107445083a30d21 0xd545068b8080b7 0x7dc15280df05ea)) (q (w 0x1d2405a82550746 0x4c1618165029a 0xc01282390492 0x474026805680eb) (w 0xc03a80c304a6 0x2bc11f861d040a 0x65411c827b00b6 0x15f40098749146a))) (q (q (w 0xb0c0b2814d0d06 0xb4001853b004a 0x30c12a402d804e 0xe8c4ba845c80b7) (w 0x1d645080eb0336 0x42c0ed81f309fd 0x5943a4814d00ea 0xc01282390586)) (q (w 0x59203ac0130702 0x1d401640b58436 0x1b54289402d804e 0x10040d282f30abe) (w 0x1d64788013083a 0x4dc35483450d45 0x10541f981a481b7 0x1014338803281cf))))))) (q (q (q (q (q (q (w 0x36c07382c10d2e 0x1874109825502d2 0x98c16180830026 0x9ec478814d0746) (w 0xb1c03a80030472 0xce013802d0cbe 0xcc002879b0a75 0xce013802d0006)) (q (w 0x8ec0b2819d0f35 0xc013802d0066 0x20e0e980b48067 0x1d6013802d00e9) (w 0x6740b981f104a9 0x14ec478879b015a 0x126a056c1970006 0x2d60cb817103e2))) (q (q (w 0xb401980750159 0x814562402d804e 0x20c098827b0c3a 0xcc013802d05c6) (w 0x276a016c0030026 0x65c013800309c2 0xce009802d0352 0x5ec03ac05b1001)) (q (w 0x41c07180ff029a 0x65401980af005a 0xc29d80270006 0x17340128ad88067) (w 0x3fc20e893f029a 0x6a401380030026 0xcc29d8797005a 0x2b92041c0030026)))) (q (q (q (w 0x1a2c14588211382 0x1b3c3868b330e0e 0x1d437787010e0a 0x941ef85690bbe) (w 0x3dc07f814d0022 0xb429d810701c6 0x9c0198083016a 0x8f409340338006)) (q (w 0x1c4203ac02d0066 0x74c03a80bb0226 0xc013802d0026 0x2662009c0030a76) (w 0x1a0c2be811b009a 0x2b647985148107 0xcc071824f0105 0x1d411480ad005a))) (q (q (w 0x14ec00180270026 0xe2c4ca40138006 0x4c03a80bb033a 0x532009c0030066) (w 0x4c001805301f2 0xc02982c302ca 0xe00980fd0026 0x4e0ba89a900ad)) (q (w 0x4c1f2822b009d 0x65c2b485df0346 0x51413d825d0006 0xbfc15b849c8027) (w 0xb7c03c83550912 0x4c1d7402782fe 0x594086829b0006 0x5745618a888027))))) (q (q (q (q (w 0x5fc16f807911aa 0x3ec001814d0482 0x32407d8154805b 0xce0cb8013005a) (w 0x87c08883070429 0xcc07d8195009f 0xb6009819f005a 0x3ec0cf819700dd)) (q (w 0x3ec0cf81970082 0xcc027879a8067 0x65407d819f005a 0xb600183af0026) (w 0xc4409e81490271 0x8940c481fd16a6 0x61c00181470336 0x2ac05282b504b2))) (q (q (w 0xce009802d051a 0x62435a80cb01c1 0x12140e281d7044e 0x9640c382ef0532) (w 0x10614680ab014a 0x2c0eb848503f1 0xa6414682b504b2 0x13e001802d0066)) (q (w 0x1fc02781fd0449 0xa3400280330082 0xb40098003030e 0x83413d81a28067) (w 0x372020c02d0262 0x394027c295056a 0xce019802d0026 0x9044cc81fd16a5)))) (q (q (q (w 0xcc0ae8175044a 0xb400980030082 0xd52009c003075e 0xb7c03c84890422) (w 0x103c42d402d82fe 0x1dc436b88870ec6 0x13e423f83548067 0xbd418781db0692)) (q (w 0x3ec00181f303e2 0xf9407980328083 0x65c07d845b069a 0x76c27f405384f6) (w 0x10402983810e96 0x3ec22d802d029a 0x8ac0a280030026 0x116c001834d07ca))) (q (q (w 0x3240cb801301f6 0xd341f2802d029a 0x116c0cb80130006 0x25d4334404181f6) (w 0x15e07d879a80a7 0xf94076827b0065 0x1be0cb80fb00a6 0x1bc420a80cb06f1)) (q (w 0xb2c02b83a300de 0x65c009800311e2 0x1be0a280fb0082 0x3ec0cb80950025) (w 0x32402b40758082 0x1bc03a805307ca 0x65c00980030082 0x13c0b2404181f6)))))) (q (q (q (q (q (w 0xad40d680dc809f 0xc009835d04ba 0x1040b240538082 0xe2c1018bd280af) (w 0xd740278131056a 0x104001801300ae 0x4e00183af00a6 0xc01380ff0299)) (q (w 0x9e07d845b0026 0x1bd4020c07b0535 0x9e009802701c6 0xf7c027cbf90de9) (w 0x3fc0a6817f005a 0x116c00980e30006 0xc1d7802701f6 0x3fc0a8828e804f))) (q (q (w 0x75c0c6402d862a 0xc1b3802c80a7 0x1c52016c0270026 0x1d8a02bc01301fe) (w 0x522037c8eb177a 0x4e42af86910786 0x10741ca83fd095a 0x9ec397862500de)) (q (w 0x14a40c782570912 0x3dc14a8275044e 0x4c118820501fe 0xac01182a3055a) (w 0xc013817f1332 0x95a011c02d00ae 0xab401180530a52 0xc07b823100ae)))) (q (q (q (w 0x1c52011c0270026 0x1bcc01e402d86ce 0x2a242c086fc807b 0x2664015806b0082) (w 0x15f4324803d02fe 0x8140168683096e 0x38c00180ff0462 0x8e01180270026)) (q (w 0x8c40ac8157022d 0x4c001836701fe 0x13a015c0270046 0x4c07182310676) (w 0xebc01580270046 0x4e001853d0006 0xa011c0ff02b1 0x1cfc001c013073a))) (q (q (w 0x3a4001401384f6 0x7642c7801e804f 0x12ec257820b01d2 0x12dc32485690a9e) (w 0x239c0a28229064e 0x4c00186f50fde 0x754388402b8eda 0x4e01580130a9e)) (q (w 0x21433c8331004d 0x1cfa009c013032a 0x4e00980030166 0x9ec30e82050775) (w 0x9e00984d10a9e 0x153c13d87290c39 0x1f5c12684bb063a 0x78400f402b8a96))))) (q (q (q (q (w 0x740be402d83ce 0x78c3a182c5007b 0x11ec3b5867f0cb2 0x16342b48765005a) (w 0x1063b486810c62 0x19b43b0804d0161 0x11ec16780410eba 0xf84349802b005a)) (q (w 0x1d943b4858d0ed6 0x1a0431885690e26 0x9c37a80418006 0x15ac4d540138026) (w 0x1f5c126816b063a 0x9e34085b703de 0x11459385b50ec1 0x1163b2857508e6))) (q (q (w 0x1140f7804302d9 0x62c287850d0732 0x81c3a985a70b7e 0x1d0c08d801f0132) (w 0x15a43b28713093e 0x16dc34185fb0afa 0x11633f86590d02 0x13e02685a115a9)) (q (w 0x1bd43b88525008a 0x4c022c0030ed2 0x15e051802e80a7 0x15c0b5801d1041) (w 0x15f43a1811b0a6e 0x19fc32c850d0d06 0x18402e802e80af 0x1dac28680a300ae)))) (q (q (q (w 0xb5c3b8858d0a4a 0x196438987690dea 0x4c00180530cfe 0x1db402784828027) (w 0xc38987650dea 0xd645cc824c809f 0x25e404681e7059e 0x13434086310fba)) (q (w 0x120c1058ad500a7 0x1bd43b6858d0ed6 0x13c38987650ed2 0x190407a404f8006) (w 0x7ac359804d15aa 0x15840ca82050a62 0x3ac46d84d1092e 0xc34085b7008a))) (q (q (w 0x11602780130cf2 0x6840cc82c50ae9 0x16dc5b281ed0e86 0x17633f86590d02) (w 0xd4c1838a030569 0x13456a8941070a 0x1dac37a86811246 0xb5c292805680d7)) (q (w 0x19fc32c877100d6 0x163437a87690e26 0xb4410406b8ed6 0xd5418382cf0956) (w 0x2b544a0838506a6 0x248c2b4805d009a 0x1bd43b487650d02 0x11ea02ec76b0b1a)))))))) (q (q (q (q (q (w 0x14dc1198575003a 0x15f43a1811b058a 0x196434086310d06 0x78c133406f8cfe) (w 0x20cc037807583ca 0x1ac2a5805d040e 0x1da437a858d0ed6 0x13c02287130eca)) (q (w 0x2afa009c0130006 0x15f41c2811b009a 0x88434187610d26 0x1c4c3b286f5146e) (w 0x11600980e30006 0x1db4241833115a9 0x11438987650dea 0x2d92022c6790006))) (q (q (w 0x6a4385404f809a 0x17646d84d110ae 0x127c01f406b8cf2 0x1da43b287130a96) (w 0x114035876d0006 0x82c029403f8026 0x1dbc16d8022808b 0xe14020835501d6)) (q (w 0x1da42c680450eda 0x1d8450486930ed6 0x38c08d804d146e 0xc2b485990026) (w 0x11ea011c6f5007e 0x78c279830706a2 0x21425e894b03ce 0x18bc25b86490eda)))) (q (q (q (w 0x16343f789330cfe 0x1dc4026876b0ed2 0x1041c280308083 0x1a4c3b0804d0046) (w 0x1da45048a370236 0x1664317858d0dea 0xfc07185690cfe 0x2622009c0030026)) (q (w 0x2ecc202817d0e52 0x31c09b87630576 0x1a4c3a1854b0d6a 0x1d9400f87130442) (w 0x2e52011c0030ad2 0x37c5d980eb0a62 0x137426d876303ea 0x1ad45d38a51026e))) (q (q (w 0x38c04c80230ec2 0x1a4c102811b071e 0x7c499857d10ba 0x1a0c2b487430442) (w 0x1c4c37a80130fde 0x8e001876b0eca 0xc3b287130905 0x1bd401180318eda)) (q (w 0xe640df87148047 0xb3c5d983d3080a 0x11141aa8763110e 0x2504026838516c6) (w 0x184425b861b0dea 0x4c0118ad50d06 0x103201fc0030196 0x2ecc1b5839b176e))))) (q (q (q (q (w 0x1ad409b87630b16 0x82c3b287130a96 0xfc3b680030c96 0x2b544a084b70c36) (w 0xc37a8023009a 0x661ba80188047 0x2dec24b80eb03e9 0x2b5401881dd108a)) (q (w 0x8c37a80030ec2 0x120c001403f8026 0x1063b287130dea 0x8c02081930ed9) (w 0x13400c4041807e 0xc011803f0082 0x5f40f740198026 0x221c21c85f28047))) (q (q (w 0x1d7442e86610a4a 0x1c4c2378683096e 0x139c00187610ee2 0x884349403f8ec6) (w 0x1c4c35a803f026e 0x2b5401880030eca 0x6437a80130006 0x1b5a01fc0890063)) (q (w 0x1d8c020c28707d6 0xc2b485df007e 0x2eca01fc0190ee2 0x2dc4325836b054e) (w 0x12dc324868310ba 0x1db43b287130ec6 0xfc020876b0ee2 0xc3b685690bbe)))) (q (q (q (w 0xca01fc0190ee2 0xce413586d70516 0xce1548771062a 0x221c2c884931765) (w 0x462020c5250ec6 0x186c33080410de2 0xfc2738033096e 0x6406587710062)) (q (w 0x14f4009c01308de 0x11f402387ac8033 0x1924325820b0e4e 0x3140c04031896e) (w 0x1f6c3a1811b1022 0x50c0188bd70f62 0x15a42be85fb0b76 0x127c001854b0d06))) (q (q (w 0x1c9c23e40318032 0xce25b86490416 0xcc3ed88110301 0x1942208a370132) (w 0x204a01fc6830bf6 0x1ec40bb81c10076 0xfc3d687a90f6a 0x16ec32486610286)) (q (w 0xc0188569096e 0x69c018c019093e 0x1ab409b80968077 0x64382848d1666) (w 0x1bfc00187090416 0x18c0310076 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1589294),(3,98967590600839),(5,98967590600851),(7,80274013601808),(9,106664843001971),(10,1008890989127671830),(11,8301962662113308622895),(12,127006613422195),(15,15975330754186642186254),(17,747748126183604882185820160006),(18,13893034119),(19,11327920134627694021264090269067654552687088877578),(21,5131895322898580735234621720313890),(22,15975330753636618002463),(23,229702273901608966),(24,8855495614555734917235),(25,508950191756558367),(26,1008923428546789520),(28,10335264811),(30,32342455343287487286140946),(36,1013396787844857872),(37,1080990366688133217),(39,78618302996522),(40,62128917176367),(42,121509458231453),(43,19276138680936001962066074894573232142),(45,100617260679191),(46,1139543212648317083),(47,193529818767457),(49,11476811910),(51,126456119214177),(52,716157013214765191),(54,76473450479738443814740082),(57,16980230301),(58,307043890308155358240408092687),(62,711647915559403567),(64,927820697673187375),(69,131956496031856),(72,123155973406748),(73,71282001464423627721954625122872705030),(84,123705662513182),(86,76170960747862917508382750),(91,76473450479729094610018351),(92,8855491124144945102947),(93,12282405043),(94,56630151036942),(95,534854176275425996681086386312),(96,1080987068153249904),(103,7600878292668575506474),(107,10552596069886031224863),(108,30226244885683269959802914),(119,7600882804521855770671),(120,15772000427),(126,1302683),(127,1269907),(129,896341434709762798066277900386),(132,157240564899854),(138,309515234700982516813815472134),(141,157232243359758),(144,9335137998014409883763),(147,12617924778),(152,12617859226),(154,103366039781530),(157,113813010571345),(160,111829918476949987696984103),(161,166042362306595),(162,12617924762),(165,106663836270726),(166,106664104706182),(167,106664641577094),(168,15234908294),(169,1925315),(173,131952066846832),(177,8671005666267406917826),(178,11946770586),(179,1657437920154132577),(182,1342130966025822218),(183,161635054706694),(187,1135020363647705166),(190,3948053617577990176774),(192,454634856566601742182169956201848195137550),(193,72544183289055319975493738),(197,20535730194),(200,128102769434758),(201,1139543212648161474),(213,8634008572234921304207),(215,128657021624367),(216,13557194866),(217,71032693928103312482648178),(218,128654404575279),(219,139103993299117),(220,91280651690958685013925930),(222,139103389261938),(227,1139539360531824687),(228,12617859231),(231,87421443268750),(238,139103992914035),(239,131956495228975),(253,797231703320035375),(263,14765670557),(267,824253301084438678),(269,100617327837352),(270,12617703571),(271,13557530771),(272,450385803542257681),(277,139100369076378),(281,1823976541990764550),(282,14765154418),(283,4575242923780763566108),(284,873801694085070982),(287,1135006074090520730),(288,819754100241612915),(289,3689546991818420338694),(290,128654807089199),(291,1892547),(293,62266394888008864868532294),(296,8633950009495168892975),(301,123708145270862),(303,1085460978416599086),(304,14765670559),(308,9335106444225487724591),(310,1053945678844493871),(312,128656686080047),(315,14094516383),(322,846764151456030862),(323,15100985501),(326,819748601005752435),(328,132506923581613),(338,1013426478418354370),(348,4169428075405744930830),(349,53331616178190),(350,15772180526),(351,11946770591),(353,106664910282886),(364,8265069148673967251487),(366,8560329705973458714759),(370,8486439136441897910466),(374,6973693518109889052719),(375,113809185431598),(376,8892141388778314014750),(382,626470506330017338876505251887),(384,932332544376094855),(385,1035951071879643270),(390,747804643539458836346993467398),(403,203417369485362),(404,121510599155912),(417,911224825362320089969479507985),(447,15054128499942016950351),(449,131951059501103),(452,8892393609601316421777),(458,72543851162083700652507251),(464,14295916658),(471,1892466),(474,794716),(477,76473450479721400176427123),(487,72540862289556782375493646),(488,4169432588351825379375),(489,188022394601542),(496,15975330753636013957137),(498,98967590625448),(500,1085481322737287215),(504,76473450457213299792085186),(506,37480906774665699647037528),(525,14831853648),(529,94018043166798),(530,139104395829363),(539,12987642848257789526113),(540,193520556695625),(544,43433863667734),(571,129206509035667),(574,4169414564054959407135),(577,4169414546461900922894),(586,6509813782),(603,413),(617,270241818246070289),(647,63779392602162),(650,70730646661362233630933022),(665,1139543209493766259),(667,58830448975883),(669,1499250),(671,15436529779),(679,1139540460714754163),(692,432),(694,1035941727305842822),(698,31133529415584817518624778),(699,224856839127074),(702,3514655),(708,3514641),(709,62128917184559),(712,794704),(720,1058459724905922702),(721,3186983),(723,3186987),(729,14942425704640249831496),(730,129206710821018),(732,24181431311148993462222862),(733,3547439),(735,3186995),(742,134704335569011),(744,270241818246037521),(751,3547457),(752,8855364983771751915550),(759,5534662808035803062311),(765,3514703),(768,131951194325104),(776,3514711),(782,491568),(784,4169432588351825379376),(791,3449191),(796,1085497268072161425),(797,131951059410991),(805,7583793199),(811,927848736225615887),(812,3449203),(815,15705358563),(822,130869909538296972991258638),(828,15436898419),(829,139104060350578),(831,420),(833,428),(856,10201743494),(903,67707815594503091485016200),(906,12215009414),(915,202317723639856),(925,1747465381607759906),(927,131953609637935),(929,2080555022),(931,138550679412765),(937,1747451634289860642),(938,8389001245),(942,819698566112337951),(964,13577366650333239574576),(973,1053955572838318195),(974,166029410197518),(992,111061010366579),(1006,13208386732862775025702),(1015,416),(1020,3689565013364829315086),(1024,2080587798),(1040,517972787932479526),(1041,63779392733266),(1049,1819509228327788578),(1056,9335137998013269033141),(1064,1139543212648169641),(1067,1139543212648317130),(1070,3514721),(1071,12322861933837510909966),(1083,68725987016733),(1086,1802435),(1091,15033876569),(1100,6241738779),(1104,139103322128538),(1119,8633787858466026315806),(1122,1085497268004847784),(1126,129206173802669),(1133,1139543212648317098),(1146,270242369075757070),(1151,1666400589322010674),(1154,15034163405),(1162,1139544862318485724),(1177,3416427),(1183,139104597319868),(1195,287),(1209,114363102478471),(1214,9298244509318174605513),(1218,1058469621786099919),(1223,113813011087375),(1240,534850549461060152197859377286),(1264,107212048482320),(1270,83572547788847),(1276,9298244509318241714379),(1297,369),(1300,123708883738702),(1307,43433863667738),(1311,106664641618054),(1318,129207784562858),(1336,927828394320977935),(1343,12683960337),(1359,100066229674119),(1369,6510313560),(1385,1080977172481187921),(1386,927841589400035343),(1388,1053963273178300620),(1390,12215115933),(1391,13208386729564038815782),(1413,824246153319178382),(1416,1008885487811043375),(1427,12322780866295170981919),(1436,927840490828922958),(1442,1085481323140030609),(1458,26391433527310),(1460,129207381909651),(1465,129206576603271),(1501,1441251945980854319),(1506,13208386732862775025743),(1507,1085481323139833991),(1510,7464550728467797728579036809797680),(1515,8855364983772758269967),(1530,851206721006551054),(1535,851274341038809102),(1544,131956496015472),(1547,932345738851205255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2578003 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x34401b85ef08e9 0x29c422887dd091a 0x120c3d686bd009a 0x59c025814308fa) (w 0xb642dd86490c5e 0x60c2b484b70cfe 0xc400180130a7a 0x4412140378a96)) (q (w 0x14f405c804b0a6e 0x1d0c51b82070132 0x1ec43df87e10ff2 0xdc3e6873517ae) (w 0x4601880030026 0xcc5e6848d0f59 0x19240a1820b05b2 0x14f42b484b70b76))) (q (q (w 0x4401880030026 0x9c4071879a8023 0xc00887b1146e 0x28a434d40118062) (w 0x82c01987270442 0x12dc2dd86490286 0xce00880030ad2 0xf3a01bc0571045)) (q (w 0x1f3439a8bd71822 0x4600180110066 0x1c2437f85e10b15 0x122019c0030022) (w 0x17ec32486ad0686 0x15a434184b70b76 0xc438386fd0066 0x4600180110e12)))) (q (q (q (w 0x1d4c2d1816f0045 0x8cc2d1830c8047 0xc63ce88330ea6 0x2c9c0f784a30a19) (w 0x16fc00e801b0316 0x7ba00ec7530046 0x400d802382da 0x2643a980310b4e)) (q (w 0x17ec00e4001840e 0x1e7433f86590d06 0x6e03285690b76 0x454050809f11fd) (w 0x1964400874300c2 0x274287401d8cfe 0x18408a40318136 0x214410d81448067))) (q (q (w 0x16e447a835904f6 0xeec1838195040a 0xc42b88db00ba 0x149c06c403b8522) (w 0x31c0628092807f 0xb4c2208a370d06 0x19401d87df0e7a 0x10624f80030cf2)) (q (w 0x2ce4022c21b0455 0x153c5388bf4808f 0x814023815d0446 0x17426883bb032a) (w 0xa4402087b511b6 0x6433c80110026 0x9a43cd40418006 0x2082023ca3701c6))))) (q (q (q (q (w 0x9c2ba817d05aa 0xa024c537040e 0x11440244047808e 0x1f7c3ea87e50cda) (w 0x28dc3ce8099008e 0x16ec27380650882 0x2082023c0030ad2 0x81c01381e1007a)) (q (w 0x46c33680990a6e 0x1a0c2be85690e86 0xb456f402788a2 0x2ec286802b0a86) (w 0x9ec299826d0452 0x114401380750c3a 0x1ea439087b50f5e 0x18bc32c80470f5a))) (q (q (w 0x4c02085690cfe 0x64001801109ce 0x1f14000866c804f 0x602000c5bb0f3a) (w 0x17ec016c09905a6 0x16ec032879d0d06 0xf62208a370ad2 0x1d4c2ba85a70045)) (q (w 0x16ec3ce866d040e 0x28dc01e80008047 0xc2b480650882 0x11c42a44001893e) (w 0x62c47f850d0796 0x1d4c02185bf03de 0x15f408d866d0046 0x12dc33085bb0d06)))) (q (q (q (w 0xc42b4867f0cb2 0xc40198023803a 0x1ea43908177003a 0xc24f80010f5a) (w 0x6c33640018a96 0x1943ce87c50fb2 0x28dc04c85690b76 0x114401b401b8882)) (q (w 0x15a42dd879d0046 0x5ac01740238a4a 0x1f241938adf0a6e 0x6c011846108be) (w 0x28dc3ce80990a4a 0x15a42dd80650882 0x6e33f86590c5e 0x8c00e80310065))) (q (q (w 0x1eb43d4872102ee 0x9c2a580010036 0xbc2000c0030032 0xeec5388223008a) (w 0x1bf4009805d0076 0x19e414880030002 0x1bfa00dc0110032 0x15dc1bf801d8152)) (q (w 0x1bbc10382090d16 0xdfc37f40238e02 0xa2435681330aee 0x8c3aa861d0d9e) (w 0x1a0c42e801b0e1a 0xc37e87010dde 0xed437f401b8002 0xe6456c8405083a)))))) (q (q (q (q (q (w 0x8e38288bf1046 0x7421c82bb007d 0x1c0437782090d16 0x8c37e868310ba) (w 0x6400d8011084a 0x1bfa00ec0030002 0x158c49f84051566 0x7430e827b0a8a)) (q (w 0x6421280230a46 0x76008801b0002 0xac2a181e715bd 0x9b411480bb0a2a) (w 0x1d430e827b0a66 0x1bbc008870d003a 0x18bc45f87070026 0x1c14001801b0cfe))) (q (q (w 0x1cea008c0010032 0x208c051818b0b7e 0x442a58525015a 0x64382801b117e) (w 0xc00086ef0e02 0xc16182448003 0x6e04586008023 0x6540a6821d0371)) (q (w 0xc325827b024e 0x6c3df401d8586 0x15a42dd804b003a 0x4c0008019004a) (w 0xb945a2800a8037 0x1f410f838505da 0x35c526856d00c6 0x941488003062a)))) (q (q (q (w 0x1a0c2be86790036 0x2e00980010032 0x3fc400814b00b5 0x9400882c301c6) (w 0x2e00080130016 0x1c32008c0250039 0x2dc36782090eaa 0x1ab409b81330d16)) (q (w 0x9403386ff0702 0x15a42dd80110e12 0x2c00080030032 0x4dc03e40118026) (w 0x19c37f81030d5a 0x1fbc499801b004a 0x1c1c00c8705117e 0x4c000800b0022))) (q (q (w 0x53414640018006 0xafc5ff81448017 0xa140ca804e8023 0x5840da40138262) (w 0x66122828d0482 0x53c09a401b800a 0x1443b1401d8846 0x8e001876d0ec2)) (q (w 0x960958081039d 0x740ad820b0025 0x4001873f04f6 0xc02009c023066e) (w 0x40118013153e 0x8e1b786928027 0x4e00080fd0025 0xc325827b0471))))) (q (q (q (q (w 0x9e00980c10026 0x1341c1803916c9 0x35409180690c76 0x4c0008003004e) (w 0x9e29e83028027 0x4e00080fd0025 0x400580250d69 0x2104003402b8006)) (q (w 0xb72003c2230c72 0x7ec27c839302f2 0xeec29f8007016e 0xc4c07880130006) (w 0xa343e084af0962 0x30c00a4007800a 0x10da00ac0690256 0x54341885d15ba))) (q (q (w 0x640158001000e 0x1d8c01580050006 0x8fc0478850800f 0x744091813f07ca) (w 0x3bc01282bf05da 0x9c161823901a6 0xd405f40158006 0x77405b813f042e)) (q (w 0x4c00180730242 0x1a8405e869a804b 0xf8c0a08548805f 0x440bb87ad0452) (w 0xbc104885f03da 0x16ec33086590a7a 0x15a425b867f0bf6 0x8401480250d06)))) (q (q (q (w 0x1f040918307009a 0x5400280d500d2 0x1c00980010006 0x4c00a80008023) (w 0x1f0c3aa8090802b 0x840148209004a 0x35403481230d3a 0x440018015000a)) (q (w 0x1e6a003c0070002 0x1c001801184e2 0x24140ae89b0800f 0x64c21a829f0582) (w 0x29c466810f027e 0x2da410f80710746 0x16842da8477062a 0x400980070016))) (q (q (w 0x2c03b85a08017 0x71a005c0070002 0xc0388123147e 0x14cc0da8130802b) (w 0xc00a8bbb04f6 0x177c00980070002 0x91200ac00b0ad2 0x860058003147e)) (q (w 0x64419480550e1d 0xd2c29f89f912fa 0x6bc052827704c2 0x4c0018019048a) (w 0x48c03880150016 0x4e00080070042 0xc0078a7f0039 0x2c00d8012801f))))))) (q (q (q (q (q (q (w 0x34c013400b8006 0x19c58840138002 0x5940ca853d16ca 0x48c161804d00e2) (w 0x2c00080030026 0x1c0058c17000e 0x1e00080fd0002 0x48a005c001025e)) (q (w 0x5340b24013802e 0x20409140158586 0xac005801501a6 0x2d92005c0010006) (w 0xbb411f82fd0c76 0x4a40698195009a 0x8e400a81651616 0x2c09786b50586))) (q (q (w 0x2e00380010006 0x1b3435589ed0ea9 0x1ac40698012802b 0x1c00080030d6a) (w 0x4bc19b800e8027 0x3e00080070026 0x1ad400781ab1615 0x2e000800b0026)) (q (w 0x10742e689150729 0x4bc00280151142 0x1ad406a81290602 0xc00080070016) (w 0x1ad406a83010022 0x4b400080030016 0x407e80070002 0xeba002c53b0003)))) (q (q (q (w 0x14ec35a40078002 0x2b4c15c400b8002 0x1d843b48ad50416 0x1c00187630eda) (w 0x123409d83d0801f 0x221c3b687690e2a 0x3c18a81b10ec6 0x3e00380010006)) (q (w 0x81410483890d25 0x134433d875d0006 0x1dc2008c0010006 0x1da416980110496) (w 0x1bd43b188870ec2 0x4600780070002 0xe14009c3e10d25 0x1c5402f89730c4a))) (q (q (w 0x1bd438987650ec6 0x3c00883150362 0x429d80010006 0x1b40fd88c4801f) (w 0x4dc000800309a2 0x6ca008c0070016 0x1c20e800102c6 0x1d841b282b8802b)) (q (w 0x29c43b486930eda 0x1c00881df002a 0xc09b841d036e 0x2612008c00f0016) (w 0x17f401640158742 0x1a4c1f085d109a6 0x1d8436b828b026e 0x1dc4143876915aa))))) (q (q (q (q (w 0x2c00187130eca 0x18c0a88a4c802f 0x6c400a82a516e6 0x440038017062a) (w 0x1bd4007849f0002 0x28da007c0010a76 0x1d8455980bd1132 0x1da43b1800315aa)) (q (w 0x1c52008c887000e 0x8d40de83f1178e 0x1a4c1ac876d080a 0x8842c883f51566) (w 0x1d8c3b488870022 0x42a587130eca 0x1c00780030cbe 0xf4c16885b2801f))) (q (q (w 0x83c00f83991066 0x31420286d70066 0x15a455988770c22 0x1da44438683092a) (w 0x1c4c3b287630ee2 0x1bd40038003001e 0x1d94009400f800a 0x4dc2b480030e26)) (q (w 0x1437a800f0016 0x9440668300800b 0x14095800a801f 0xc07e800e8023) (w 0x2a007c00b0002 0x12343b44013824a 0x18ec01183e30c42 0x1c00180110ec6)))) (q (q (q (w 0xa8406740078eda 0xc2b485df1776 0x540ca81c8802b 0x15a42ef8bbb04f6) (w 0x560018011000a 0x1400780070326 0x1d1c36b4007802a 0x15a42ef8bbb0026)) (q (w 0x440028003000e 0x14ec002800b025a 0xe00480018002 0x2002c2b30001) (w 0x340004007855e 0x2e15880008013 0x2006c71b0001 0x24031400f8f1e))) (q (q (w 0x28dc37d40118006 0x14000840301c6 0x4e00087870016 0x120a00ac2470001) (w 0x180432b800d001e 0x2400080030df6 0x660a98000802f 0x43c5841b10f9)) (q (w 0x1d7c5e2853a8037 0xaf43cc867f0c5e 0x1e543008787002e 0xc0048001002a) (w 0x56002800b04ee 0x13402c825f13c1 0xc00080150f0e 0x42420140118022)))))) (q (q (q (w 0x1a0c2be80050016 0x437d80130022 0x46002800b04ee 0x120c37d4013866e) (w 0x56006800f0002 0x5e00883e90001 0x2400b80150c01 0x1c008898f0006)) (q (w 0x1413b40038016 0xe00180058016 0x2c00383570021 0x44003834e8013) (w 0x1bec00040078016 0x1e640004005800a 0x134004400b8032 0x4400182ee802b))) (q (q (w 0xd6400340038012 0xc34c8000800f 0x26003801a8007 0x24009825b0001) (w 0x262c486828003 0x4600082130005 0x544ab811b0009 0x540038086800b)) (q (w 0x2001c0090006 0x1c0058a230f12 0x3c00682368003 0x400181cb020a) (w 0x280110c3a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h28 h31 h32 h43 h55 h59 h60 h61 h69 h80 h95 h96 h107 h109 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2578003 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1180 u95 95) u119 119),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3692⟩,⟨(R Z349 u69 69),(R u32 Z1504 32),(R u123 Z2629 123),Z3884⟩,⟨(R Z665 u69 69),(R u98 Z1838 98),(R (R Z2910 u119 119) u128 128),Z3973⟩,⟨Z964,Z2045,Z3341,Z4061⟩⟩,⟨⟨(R u65 Z115 65),Z1224,(R u109 Z2361 109),Z3762⟩,⟨(R u1 Z424 1),(R u32 (R u28 Z1617 28) 32),Z2710,Z3912⟩,⟨(R u80 Z755 80),(R u34 Z1917 34),(R Z2963 u125 125),Z3993⟩,⟨Z1039,(R u109 Z2096 109),Z3493,Z4098⟩⟩,⟨⟨(R u1 Z207 1),Z1285,(R u63 Z2402 63),Z3813⟩,⟨(R Z511 u66 66),(R u98 Z1735 98),Z2757,(R Z3932 u12 12)⟩,⟨Z830,(R Z1979 u55 55),(R u60 Z3085 60),(R Z4017 u27 27)⟩,⟨(R u18 Z1082 18),(R u98 Z2161 98),Z3559,Z4138⟩⟩,⟨⟨Z317,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R Z615 u92 92),(R Z1793 u107 107),Z2802,Z3953⟩,⟨(R u82 Z910 82),Z2019,(R (R Z3225 u125 125) u128 128),(R Z4038 u27 27)⟩,⟨Z1130,(R u43 Z2228 43),Z3632,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1190 32),Z2342,Z3704⟩,⟨(R Z378 u16 16),(R u32 Z1515 32),(R Z2643 u119 119),Z3896⟩,⟨(R Z695 u16 16),Z1855,Z2932,Z3977⟩,⟨(R u82 Z999 82),Z2053,Z3397,Z4085⟩⟩,⟨⟨(R u65 Z126 65),Z1235,(R u109 Z2365 109),Z3774⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨(R u80 Z807 80),(R u98 Z1936 98),(R Z2990 u26 26),Z4002⟩,⟨Z1048,Z2117,Z3500,Z4106⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1331 82),(R (R Z2460 u16 16) u64 64),Z3826⟩,⟨Z539,(R u98 Z1740 98),Z2768,(R Z3936 u12 12)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1985,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4022⟩,⟨(R u18 Z1089 18),(R u43 Z2172 43),Z3591,Z4143⟩⟩,⟨⟨Z331,Z1478,(R u98 (R u82 Z2583 82) 98),Z3862⟩,⟨Z626,(R u34 Z1800 34),Z2871,Z3957⟩,⟨Z917,Z2026,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4044 u27 27)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u60 Z2240 60),Z3641,Z4164⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1197 32),Z2348,Z3722⟩,⟨(R u80 Z399 80),Z1533,(R u60 Z2664 60),Z3900⟩,⟨Z716,Z1881,(R (R Z2938 u59 59) u61 61),Z3982⟩,⟨(R u82 Z1012 82),Z2057,Z3460,Z4090⟩⟩,⟨⟨(R u65 Z130 65),Z1262,Z2374,Z3789⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1692 65) 98),Z2745,(R Z3921 u12 12)⟩,⟨(R u80 Z814 80),(R u98 Z1943 98),Z3010,Z4007⟩,⟨Z1064,(R u34 Z2132 34),Z3524,Z4110⟩⟩,⟨⟨Z303,(R u123 Z1383 123),Z2499,Z3831⟩,⟨Z546,(R u43 Z1754 43),Z2781,Z3941⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2006 u111 111),(R (R Z3198 u61 61) u64 64),Z4028⟩,⟨(R u82 Z1107 82),(R u43 Z2185 43),Z3602,Z4147⟩⟩,⟨⟨Z335,(R (R Z1495 u95 95) u125 125),Z2598,Z3874⟩,⟨(R u109 Z648 109),(R u34 Z1814 34),(R (R Z2881 u55 55) u64 64),Z3962⟩,⟨Z948,Z2033,Z3323,(R Z4049 u27 27)⟩,⟨Z1156,(R (R Z2272 u107 107) u124 124),Z3661,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1212,(R u109 Z2356 109),Z3756⟩,⟨(R u1 Z417 1),Z1545,Z2692,Z3905⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1906 34),(R u123 Z2952 123),Z3986⟩,⟨Z1027,Z2064,Z3467,Z4094⟩⟩,⟨⟨Z176,Z1273,(R u63 Z2390 63),Z3801⟩,⟨Z486,(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),(R Z3926 u12 12)⟩,⟨(R (R u80 Z824 80) u96 96),Z1959,(R u127 (R u123 Z3055 123) 127),Z4011⟩,⟨(R Z1075 u69 69),(R u98 Z2151 98),Z3542,Z4134⟩⟩,⟨⟨Z309,Z1452,Z2538,Z3837⟩,⟨(R Z561 u107 107),Z1778,Z2788,Z3945⟩,⟨(R u82 Z903 82),Z2011,Z3220,Z4033⟩,⟨(R u82 Z1115 82),(R (R u43 Z2196 43) u59 59),Z3616,Z4153⟩⟩,⟨⟨Z345,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨Z656,(R u98 Z1828 98),Z2904,Z3967⟩,⟨Z953,Z2041,Z3331,Z4056⟩,⟨(R Z1176 u95 95),(R u109 Z2311 109),Z3684,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1181 u95 95) u119 119),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3696⟩,⟨(R Z352 u69 69),Z1509,Z2630,Z3885⟩,⟨Z671,(R u98 Z1839 98),(R Z2911 u128 128),Z3974⟩,⟨Z966,Z2046,Z3357,Z4062⟩⟩,⟨⟨(R u65 Z117 65),Z1227,(R u109 Z2362 109),Z3763⟩,⟨(R u1 Z426 1),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2719,Z3913⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1918 34),Z2965,Z3994⟩,⟨Z1043,(R u109 Z2097 109),Z3495,Z4101⟩⟩,⟨⟨(R u1 Z211 1),Z1286,Z2435,Z3816⟩,⟨Z512,(R u98 Z1736 98),Z2761,(R Z3933 u12 12)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1982 u55 55),(R u60 (R u28 Z3086 28) 60),Z4018⟩,⟨(R u18 Z1083 18),(R u98 Z2163 98),Z3560,Z4140⟩⟩,⟨⟨Z318,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨Z618,Z1795,Z2804,Z3954⟩,⟨(R u82 Z912 82),Z2020,(R (R Z3226 u125 125) u128 128),(R Z4041 u27 27)⟩,⟨Z1132,(R u60 (R u43 Z2229 43) 60),Z3635,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1191 32),Z2343,Z3706⟩,⟨(R u80 Z384 80),(R u32 Z1516 32),Z2647,Z3897⟩,⟨(R Z697 u16 16),(R Z1874 u45 45),(R (R Z2933 u59 59) u61 61),Z3978⟩,⟨(R u82 Z1000 82),Z2054,Z3417,Z4086⟩⟩,⟨⟨(R u65 Z127 65),Z1254,Z2367,Z3784⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),(R Z3918 u12 12)⟩,⟨(R u80 Z808 80),(R u98 Z1937 98),Z2997,Z4003⟩,⟨Z1051,(R u34 Z2122 34),Z3503,Z4107⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1332 82),(R u80 Z2476 80),Z3828⟩,⟨Z541,(R u98 Z1742 98),Z2776,(R Z3937 u12 12)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1988,Z3177,Z4025⟩,⟨(R u18 Z1093 18),(R u43 Z2174 43),Z3593,Z4144⟩⟩,⟨⟨Z332,Z1479,(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z630,(R u34 Z1801 34),Z2872,Z3958⟩,⟨Z936,Z2028,Z3317,(R Z4045 u27 27)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2262,Z3642,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u32 Z1202 32),Z2349,Z3742⟩,⟨Z402,Z1534,(R Z2670 u20 20),(R Z3901 u27 27)⟩,⟨Z722,(R u109 Z1886 109),(R u123 Z2941 123),(R Z3983 u27 27)⟩,⟨(R Z1021 u92 92),Z2059,Z3462,Z4091⟩⟩,⟨⟨Z139,Z1264,Z2375,Z3793⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2747 u119 119) u125 125),(R Z3922 u12 12)⟩,⟨(R u80 Z816 80),(R u98 Z1948 98),(R Z3013 u124 124),Z4008⟩,⟨(R Z1070 u69 69),(R u34 Z2134 34),Z3536,Z4111⟩⟩,⟨⟨Z305,(R u123 Z1387 123),Z2511,Z3832⟩,⟨Z550,(R u43 Z1763 43),Z2782,Z3942⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),(R (R Z2008 u111 111) u119 119),(R (R Z3199 u61 61) u64 64),Z4029⟩,⟨(R u82 Z1108 82),(R (R u43 Z2191 43) u59 59),Z3613,Z4148⟩⟩,⟨⟨Z336,(R (R Z1496 u95 95) u125 125),Z2610,Z3875⟩,⟨Z650,Z1824,(R (R Z2883 u55 55) u64 64),Z3963⟩,⟨Z949,Z2034,Z3325,Z4051⟩,⟨Z1158,(R (R Z2273 u107 107) u124 124),Z3665,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,(R u109 Z2357 109),Z3758⟩,⟨(R u1 Z420 1),Z1546,(R Z2697 u124 124),Z3906⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1910 34),(R u123 Z2953 123),Z3990⟩,⟨Z1032,(R u43 Z2067 43),Z3488,Z4095⟩⟩,⟨⟨(R Z190 u66 66),Z1274,(R u63 Z2392 63),Z3803⟩,⟨Z488,(R u98 Z1730 98),Z2753,(R Z3927 u12 12)⟩,⟨(R u80 Z825 80),Z1962,(R u127 (R u123 Z3057 123) 127),Z4012⟩,⟨Z1076,(R u98 Z2154 98),Z3543,Z4135⟩⟩,⟨⟨Z310,Z1453,Z2539,Z3848⟩,⟨(R Z562 u107 107),Z1779,Z2793,Z3948⟩,⟨(R u82 Z906 82),Z2013,Z3222,(R Z4034 u27 27)⟩,⟨(R u82 Z1120 82),Z2223,Z3617,Z4154⟩⟩,⟨⟨Z346,Z1500,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R u109 Z657 109),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),Z3968⟩,⟨Z960,Z2042,Z3335,Z4057⟩,⟨(R (R Z1177 u95 95) u119 119),(R u109 Z2320 109),Z3686,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,Z2329,Z3697⟩,⟨Z353,Z1510,(R u123 Z2635 123),Z3886⟩,⟨Z679,(R u98 Z1841 98),Z2912,Z3975⟩,⟨Z967,Z2047,Z3385,Z4064⟩⟩,⟨⟨(R u65 Z118 65),(R Z1229 u96 96),(R u109 Z2363 109),Z3764⟩,⟨(R u65 Z440 65),Z1659,(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨(R u80 Z804 80),(R u34 Z1922 34),(R u60 Z2966 60),Z3999⟩,⟨Z1044,(R u109 Z2109 109),Z3496,Z4102⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1319 82),(R (R Z2458 u16 16) u64 64),Z3817⟩,⟨(R u43 Z525 43),(R u98 Z1737 98),Z2762,(R Z3934 u12 12)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1983 u55 55),(R u60 (R u28 Z3087 28) 60),Z4020⟩,⟨(R u18 Z1087 18),Z2166,Z3561,Z4141⟩⟩,⟨⟨Z320,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z620,(R Z1796 u107 107),Z2805,Z3955⟩,⟨(R u82 Z914 82),Z2021,(R (R Z3227 u125 125) u128 128),(R Z4042 u27 27)⟩,⟨Z1135,(R u60 (R u43 Z2231 43) 60),Z3637,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1192,Z2344,Z3716⟩,⟨(R u80 Z387 80),(R Z1525 u26 26),(R u60 Z2652 60),Z3898⟩,⟨(R u80 Z700 80),(R Z1877 u45 45),(R (R Z2934 u59 59) u61 61),Z3980⟩,⟨(R u82 Z1008 82),Z2055,Z3452,Z4088⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1256 u26 26) u27 27),Z2369,Z3786⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),Z2732,(R Z3919 u12 12)⟩,⟨(R u80 Z810 80),(R u98 Z1938 98),Z2998,Z4005⟩,⟨Z1053,(R u34 Z2128 34),Z3517,Z4108⟩⟩,⟨⟨Z300,Z1381,(R u80 Z2479 80),Z3829⟩,⟨Z543,(R u98 (R Z1745 u66 66) 98),Z2778,(R Z3939 u12 12)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1991,Z3194,Z4026⟩,⟨(R u18 Z1094 18),(R u43 Z2175 43),Z3594,Z4145⟩⟩,⟨⟨Z333,Z1481,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨Z632,(R u34 Z1810 34),Z2875,Z3960⟩,⟨(R (R Z938 u20 20) u27 27),Z2029,Z3318,(R Z4046 u27 27)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2267,Z3651,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1205 u20 20),(R Z2351 u45 45),Z3745⟩,⟨Z406,Z1535,Z2679,Z3902⟩,⟨Z724,(R u109 Z1892 109),(R u123 Z2942 123),(R Z3984 u27 27)⟩,⟨Z1023,Z2060,Z3464,Z4092⟩⟩,⟨⟨(R (R (R Z165 u2 2) u12 12) u20 20),Z1267,Z2381,Z3794⟩,⟨Z455,(R u98 (R u65 Z1695 65) 98),(R (R Z2748 u119 119) u125 125),(R (R Z3923 u12 12) u27 27)⟩,⟨(R u80 Z818 80),(R u98 Z1950 98),(R Z3015 u124 124),Z4009⟩,⟨(R Z1072 u69 69),(R u98 Z2145 98),Z3538,Z4113⟩⟩,⟨⟨Z307,(R (R Z1388 u92 92) u95 95),Z2525,Z3833⟩,⟨Z555,Z1765,Z2783,Z3943⟩,⟨(R u82 Z901 82),(R (R Z2009 u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4030⟩,⟨(R u82 Z1109 82),(R (R u43 Z2193 43) u59 59),Z3614,Z4151⟩⟩,⟨⟨Z343,(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3876⟩,⟨(R u109 Z651 109),(R u98 Z1826 98),(R (R Z2884 u55 55) u64 64),(R Z3964 u27 27)⟩,⟨Z950,Z2039,Z3327,Z4052⟩,⟨Z1161,(R (R Z2274 u107 107) u124 124),Z3668,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1215,(R u109 Z2358 109),Z3759⟩,⟨(R u1 Z421 1),(R Z1547 u96 96),(R Z2699 u124 124),Z3909⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1911 34),(R u123 Z2954 123),Z3991⟩,⟨Z1037,(R u43 Z2080 43),Z3489,Z4096⟩⟩,⟨⟨(R Z193 u66 66),Z1280,(R u63 (R u43 Z2399 43) 63),Z3806⟩,⟨Z489,(R u98 Z1731 98),Z2755,(R Z3928 u12 12)⟩,⟨(R (R u80 Z827 80) u96 96),Z1965,(R u127 (R u123 Z3062 123) 127),Z4015⟩,⟨(R u18 Z1077 18),(R u98 Z2157 98),Z3546,Z4136⟩⟩,⟨⟨Z314,Z1455,Z2541,Z3849⟩,⟨(R Z563 u107 107),Z1782,Z2794,Z3949⟩,⟨(R u82 Z907 82),Z2014,Z3223,(R Z4036 u27 27)⟩,⟨(R u82 Z1121 82),(R u43 Z2224 43),Z3618,Z4155⟩⟩,⟨⟨(R Z347 u69 69),(R u32 Z1502 32),(R u123 Z2622 123),Z3882⟩,⟨(R u109 Z660 109),(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),Z3969⟩,⟨Z961,Z2043,Z3337,Z4059⟩,⟨(R Z1178 u119 119),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3688,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1184 32),Z2341,Z3703⟩,⟨(R Z377 u16 16),(R u32 Z1514 32),(R u123 Z2640 123),(R Z3895 u12 12)⟩,⟨(R Z694 u16 16),Z1852,Z2920,Z3976⟩,⟨(R u82 Z997 82),Z2051,Z3392,Z4080⟩⟩,⟨⟨(R u65 Z125 65),(R Z1234 u96 96),(R u109 Z2364 109),Z3773⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R u80 Z805 80),(R u98 Z1932 98),(R u60 Z2968 60),Z4000⟩,⟨Z1046,(R Z2114 u107 107),Z3498,Z4105⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),(R (R Z2459 u16 16) u64 64),Z3823⟩,⟨(R u43 Z530 43),(R u98 Z1739 98),Z2767,(R Z3935 u12 12)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1984 u55 55),(R u60 (R u28 Z3091 28) 60),Z4021⟩,⟨(R u18 Z1088 18),(R u43 Z2171 43),Z3589,Z4142⟩⟩,⟨⟨Z323,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨Z621,Z1799,Z2859,Z3956⟩,⟨(R u82 (R Z916 u66 66) 82),Z2025,(R Z3228 u125 125),(R Z4043 u27 27)⟩,⟨Z1141,(R u60 Z2235 60),Z3639,Z4162⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u32 Z1196 32),Z2345,Z3719⟩,⟨(R u80 Z388 80),Z1532,(R u60 Z2655 60),Z3899⟩,⟨(R u80 Z713 80),(R u109 Z1880 109),(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨(R u82 Z1009 82),Z2056,Z3456,Z4089⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1259 u26 26) u27 27),Z2371,Z3787⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1689 65) 98),Z2736,(R Z3920 u12 12)⟩,⟨(R u80 Z812 80),(R u98 Z1942 98),Z3001,Z4006⟩,⟨Z1058,(R u34 Z2131 34),Z3521,Z4109⟩⟩,⟨⟨Z302,(R u123 Z1382 123),(R (R Z2482 u111 111) u128 128),Z3830⟩,⟨Z544,Z1746,Z2779,Z3940⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2005 u111 111) u119 119),Z3197,Z4027⟩,⟨(R u82 Z1103 82),(R u43 Z2181 43),Z3596,Z4146⟩⟩,⟨⟨Z334,Z1490,Z2594,Z3873⟩,⟨Z645,(R u34 Z1811 34),(R (R Z2880 u55 55) u64 64),Z3961⟩,⟨(R (R Z941 u20 20) u27 27),Z2031,Z3321,(R Z4047 u27 27)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2270 u107 107) u124 124),Z3654,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1211,(R Z2354 u45 45),Z3749⟩,⟨(R u1 Z408 1),Z1536,Z2680,Z3904⟩,⟨Z735,(R Z1901 u69 69),Z2948,Z3985⟩,⟨Z1025,Z2063,Z3465,Z4093⟩⟩,⟨⟨Z172,Z1268,(R u63 (R u43 Z2388 43) 63),Z3799⟩,⟨(R (R (R Z483 u2 2) u12 12) u26 26),(R u34 Z1720 34),(R (R Z2750 u119 119) u125 125),(R Z3924 u12 12)⟩,⟨(R u80 Z821 80),Z1958,(R Z3017 u124 124),Z4010⟩,⟨(R Z1074 u69 69),(R u98 Z2148 98),Z3540,Z4133⟩⟩,⟨⟨Z308,Z1447,Z2537,Z3835⟩,⟨(R Z560 u107 107),Z1769,Z2787,(R Z3944 u27 27)⟩,⟨(R u82 Z902 82),(R (R Z2010 u111 111) u119 119),(R (R Z3201 u61 61) u64 64),Z4031⟩,⟨(R u82 Z1113 82),(R (R u43 Z2195 43) u59 59),Z3615,Z4152⟩⟩,⟨⟨Z344,(R Z1498 u125 125),(R (R Z2616 u55 55) u59 59),Z3879⟩,⟨(R u109 Z654 109),(R u98 Z1827 98),Z2901,Z3965⟩,⟨Z951,Z2040,Z3328,Z4053⟩,⟨Z1167,(R u109 Z2307 109),Z3680,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1218,(R u109 Z2359 109),Z3760⟩,⟨(R u1 Z423 1),(R Z1552 u96 96),Z2700,Z3910⟩,⟨(R u80 Z752 80),(R u34 Z1916 34),Z2958,Z3992⟩,⟨Z1038,(R Z2089 u45 45),Z3491,Z4097⟩⟩,⟨⟨(R u1 Z206 1),Z1282,(R u63 (R u43 Z2401 43) 63),Z3810⟩,⟨(R Z510 u66 66),(R u98 Z1732 98),Z2756,(R Z3931 u12 12)⟩,⟨(R (R u80 Z829 80) u96 96),Z1971,(R (R u123 (R Z3068 u107 107) 123) u124 124),Z4016⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3553,Z4137⟩⟩,⟨⟨Z315,Z1464,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R Z564 u107 107),Z1791,Z2799,Z3952⟩,⟨(R u82 Z909 82),Z2016,(R (R Z3224 u125 125) u128 128),(R Z4037 u27 27)⟩,⟨Z1129,(R u60 (R u43 Z2226 43) 60),Z3619,Z4157⟩⟩,⟨⟨(R Z348 u69 69),(R u32 Z1503 32),(R u123 Z2628 123),Z3883⟩,⟨(R u109 Z663 109),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),Z3972⟩,⟨Z962,Z2044,Z3339,Z4060⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3689,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
