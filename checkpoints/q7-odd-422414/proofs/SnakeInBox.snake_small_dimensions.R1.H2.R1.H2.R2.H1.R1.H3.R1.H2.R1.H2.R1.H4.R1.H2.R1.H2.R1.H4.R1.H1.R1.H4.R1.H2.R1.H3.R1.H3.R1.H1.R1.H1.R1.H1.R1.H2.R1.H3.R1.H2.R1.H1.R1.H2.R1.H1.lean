import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2564807 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 14362001475) (lf 548875) (lf 548875)) (lf 12550856883) (lf 5973286937) (lf 3383707)) (node (lf 1252030384833748998) (lf 68723570860061) (lf 63229100089443) (lf 3244363)) (node (lf 270361) (lf 14564270217) (lf 129207851638955) (lf 3342709)) (node (lf 102266259734699) (lf 132505178579089) (lf 112434528969722038816768052) (lf 113260167282716))) (node (node (node (lf 5033385995) (lf 131955220676686) (lf 5033385995) (lf 5033385995)) (lf 16443220149) (lf 12765570287955625001034) (lf 3326247)) (node (lf 119309428072601) (lf 175925887369248) (lf 2007269) (lf 3539287)) (node (lf 1482925) (lf 119860593524939) (lf 110016382146554406048989228) (lf 3539325)) (node (lf 1433647) (lf 16309199059) (lf 206716307144808) (lf 14630469667))) (node (node (node (lf 13892722831) (lf 128657491050586) (lf 13892722831) (lf 13892722831)) (lf 136901614297241) (lf 8389369941) (lf 3408183)) (node (lf 12550643867) (lf 1630279) (lf 127008761233574) (lf 3309923)) (node (lf 127005875314855) (lf 15906611405) (lf 62129722499121) (lf 117657408552976)) (node (lf 3288719405) (lf 14295916693) (lf 68726792364093) (lf 126455514972206))) (node (node (node (lf 1466517) (lf 16913309820) (lf 1466517) (lf 1466517)) (lf 103916399583387) (lf 778327) (lf 3473729)) (node (lf 10805797007) (lf 126458200129735) (lf 132506789159081) (lf 3244397)) (node (lf 15637881001) (lf 1712209) (lf 1666395641519685682) (lf 113259898847256)) (node (lf 132503030849681) (lf 119311441748167) (lf 2072817) (lf 133053121708086)))) (node (node (node (node (lf 4764852231) (lf 15435874371) (lf 4764852231) (lf 4764852231)) (lf 1089973376620331187) (lf 119311441764505) (lf 3277079)) (node (lf 12282175639) (lf 8389107757) (lf 133606435250403) (lf 3440975)) (node (lf 10805780625) (lf 50033081294923) (lf 129758144315562) (lf 3424633)) (node (lf 3288703019) (lf 1728595) (lf 136905641320661) (lf 15369207836))) (node (node (node (lf 112711552868493) (lf 119861129461846) (lf 112711552868493) (lf 112711552868493)) (lf 170427993702438) (lf 121510733439179) (lf 3309867)) (node (lf 7969822190145161576596) (lf 680003) (lf 1612345848116297798) (lf 3440987)) (node (lf 1368103) (lf 5436448843) (lf 132507057873101) (lf 3441023)) (node (lf 25841409253391) (lf 16309248211) (lf 16712114409) (lf 16107044899))) (node (node (node (lf 1187857) (lf 138553095848026) (lf 1187857) (lf 1187857)) (lf 1116994424628740248) (lf 8389369885) (lf 3522871)) (node (lf 14698373275) (lf 47834057990151) (lf 62129454243881) (lf 3424615)) (node (lf 126456052383911) (lf 12322848423588720623686) (lf 1657386792527724592) (lf 126453501706256)) (node (lf 7583703087) (lf 16443482325) (lf 1711436585126035516) (lf 136351119769646))) (node (node (node (lf 1728663) (lf 136354877866086) (lf 1728663) (lf 1728663)) (lf 103366643826842) (lf 6376054863) (lf 3178821)) (node (lf 10738679958) (lf 7047028807) (lf 59930565173323) (lf 3441009)) (node (lf 58827026571307) (lf 5436465169) (lf 133605898215603) (lf 15369175064)) (node (lf 1466419) (lf 118761685926038) (lf 3187075) (lf 113262180548666)))) (node (node (node (node (lf 1122313) (lf 16643981379) (lf 1122313) (lf 1122313)) (lf 7852236853) (lf 136903762026649) (lf 3178789)) (node (lf 1761431) (lf 139100906021045) (lf 1876069) (lf 3162451)) (node (lf 352291) (lf 58829174300683) (lf 68727060930667) (lf 3539321)) (node (lf 7315365933) (lf 12470404365078758056002) (lf 134706483601589) (lf 133051376877596))) (node (node (node (lf 25839664226315) (lf 128657222615126) (lf 25839664226315) (lf 25839664226315)) (lf 101167352135846) (lf 120960977551514) (lf 3440943)) (node (lf 32437539397643) (lf 11953940565911115726914) (lf 128108608643271) (lf 3318163)) (node (lf 30239724199943) (lf 7315529805) (lf 130307900154029) (lf 83572547584016)) (node (lf 1360112928808026126) (lf 7852433491) (lf 16712016057) (lf 100067235512366))) (node (node (node (lf 97316511015049) (lf 15705350250) (lf 97316511015049) (lf 97316511015049)) (lf 33539064487979) (lf 139103053766861) (lf 3473723)) (node (lf 85837127663781805736280084) (lf 98531217785703672605851654) (lf 66528037642281) (lf 3211625)) (node (lf 11879653543) (lf 114912858300615) (lf 16175145169) (lf 136349106503696)) (node (lf 3288670225) (lf 48934106587207) (lf 16980484317) (lf 113261912113206))) (node (node (node (lf 945853788618670228) (lf 136355146301546) (lf 945853788618670228) (lf 945853788618670228)) (lf 1548349) (lf 6241787937) (lf 3293509)) (node (lf 1318945) (lf 14027399367) (lf 1630362445917470794) (lf 3359091)) (node (lf 58827026554891) (lf 7583965257) (lf 133605831098546) (lf 133051108442136)) (node (lf 63225878470707) (lf 5973401685) (lf 3293443) (lf 15369453626)))) (node (node (node (node (lf 1812062219) (lf 13825253454) (lf 1812062219) (lf 1812062219)) (lf 12685090997) (lf 1117012018962432152) (lf 3309861)) (node (lf 48930482233367) (lf 1135011022027194524) (lf 958565) (lf 3359063)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 68726792478765) (lf 3391869)) (node (lf 15906218155) (lf 133605092925651) (lf 9298276040562678857908) (lf 12214255651))) (node (node (node (lf 43433863536651) (lf 138552827412566) (lf 43433863536651) (lf 43433863536651)) (lf 101717107974297) (lf 6241869901) (lf 3211569)) (node (lf 1270064574820999178) (lf 1745101) (lf 127558852821190) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 15906480331) (lf 9298240007367613317292) (lf 100065222246416)) (node (lf 96768768688270) (lf 7852499029) (lf 2072701) (lf 117659421818926))) (node (node (node (lf 7674638256168252850312) (lf 16242221170) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1414163272303001626) (lf 995415378645057692) (lf 3350935)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 132506789404873) (lf 3391851)) (node (lf 12416589993) (lf 114363102478534) (lf 64329148555315) (lf 95667712540696)) (node (lf 97318524526737) (lf 12617996333166656897094) (lf 139104127525053) (lf 15369420854))) (node (node (node (lf 954862087519273109) (lf 138554572243056) (lf 954862087519273109) (lf 954862087519273109)) (lf 8389107771) (lf 1585318752055590944) (lf 3260743)) (node (lf 2214830097) (lf 14564335817) (lf 1630361895557480490) (lf 3539315)) (node (lf 102816082665643) (lf 114912858316945) (lf 66528306159669) (lf 95667980976156)) (node (lf 12282405043) (lf 66526426882073) (lf 3449251) (lf 133053390143546))))) (node (node (node (node (node (lf 1161964990027087878) (lf 14630469699) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 133603213631667) (lf 8120901657) (lf 3162383)) (node (lf 1253527) (lf 4094074909) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 270353) (lf 15638012041) (lf 129758144512202) (lf 3252619)) (node (lf 128654538801323) (lf 132505178546321) (lf 112434676543674628493180980) (lf 117658213859356))) (node (node (node (lf 5033517067) (lf 133054732320846) (lf 5033517067) (lf 5033517067)) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3162411)) (node (lf 119309428007049) (lf 21475229728) (lf 1892455) (lf 3211609)) (node (lf 1876141) (lf 128656686547147) (lf 110016824868412175078228012) (lf 3359103)) (node (lf 26941189349415) (lf 133605361377491) (lf 206716307144792) (lf 1876003))) (node (node (node (lf 113811198713999) (lf 131956025983066) (lf 113811198713999) (lf 113811198713999)) (lf 136901614280857) (lf 6241820701) (lf 3424567)) (node (lf 120409073885339) (lf 47834058006599) (lf 1908841) (lf 3342691)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 62129454063665) (lf 119856431841296)) (node (lf 3288719401) (lf 14832836821) (lf 1711436585663037532) (lf 128654538260526))) (node (node (node (lf 1728661) (lf 128658296356966) (lf 1728661) (lf 1728661)) (lf 102816351084699) (lf 778319) (lf 3506497)) (node (lf 10805764239) (lf 1646665) (lf 9150634525732254580904) (lf 3309933)) (node (lf 15637749897) (lf 5436465229) (lf 1666395090623021106) (lf 117657945423896)) (node (lf 132503030833297) (lf 119311441649815) (lf 2040049) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 15704342595) (lf 2617434119) (lf 2617434119)) (lf 1482805) (lf 136903762043081) (lf 3277083)) (node (lf 14429659287) (lf 8389107741) (lf 128658297356515) (lf 3457359)) (node (lf 88521223381137) (lf 58829174317131) (lf 1062978719843958954) (lf 3449251)) (node (lf 4094009387) (lf 50033618231379) (lf 136905641320629) (lf 126454307012636))) (node (node (node (lf 112161729937549) (lf 14362124374) (lf 112161729937549) (lf 112161729937549)) (lf 170427993702422) (lf 120960977617098) (lf 3326251)) (node (lf 7969822186296669536392) (lf 811075) (lf 1612345848116297766) (lf 3490139)) (node (lf 30239724216359) (lf 6241755211) (lf 132507057873069) (lf 3473791)) (node (lf 1360113478899417126) (lf 1744981) (lf 16712114393) (lf 16241279011))) (node (node (node (lf 44532435656719) (lf 15435874405) (lf 44532435656719) (lf 44532435656719)) (lf 1116994424628641944) (lf 105181121517887267174711324) (lf 3359035)) (node (lf 14698373275) (lf 56630151012359) (lf 66527500755017) (lf 3457383)) (node (lf 1384489) (lf 12322848423588720623630) (lf 1657386792259289136) (lf 128652524994576)) (node (lf 62125695688721) (lf 16443416725) (lf 16980549869) (lf 138550143057966))) (node (node (node (lf 1466523) (lf 138553901154406) (lf 1466523) (lf 1466523)) (lf 103366643761306) (lf 6376104025) (lf 3195205)) (node (lf 10738679950) (lf 5973352521) (lf 59930565173291) (lf 3457393)) (node (lf 58827831877675) (lf 62127843434513) (lf 134156727894226) (lf 126454038577176)) (node (lf 32439284441139) (lf 118761685827734) (lf 3195139) (lf 117660227125306)))) (node (node (node (node (lf 110511187435657) (lf 16912449603) (lf 110511187435657) (lf 110511187435657)) (lf 12416622771) (lf 136903761928345) (lf 3195173)) (node (lf 14429905047) (lf 103916399599773) (lf 827491) (lf 3277139)) (node (lf 417827) (lf 99739700883462732043010058) (lf 62129722712141) (lf 3187075)) (node (lf 11879686315) (lf 12470512451469814947906) (lf 9298276040563618513108) (lf 136349911810076))) (node (node (node (lf 25839664226311) (lf 131955757547606) (lf 25839664226311) (lf 25839664226311)) (lf 101167352135830) (lf 120410617757850) (lf 3457327)) (node (lf 50031738724379) (lf 1679561) (lf 128108608643239) (lf 3375457)) (node (lf 56628540203047) (lf 7315628109) (lf 9298240007368016167116) (lf 85771570872336)) (node (lf 97318524510375) (lf 5704933397) (lf 16711884985) (lf 102266258800686))) (node (node (node (lf 114909770817673) (lf 16107044965) (lf 114909770817673) (lf 114909770817673)) (lf 33539064487963) (lf 121510733389981) (lf 3506491)) (node (lf 103914386186389) (lf 98531217821732469624815622) (lf 108807456308923179341512744) (lf 3309929)) (node (lf 12416524455) (lf 114912858300559) (lf 16175145137) (lf 138548129792016)) (node (lf 7583703081) (lf 48934106587159) (lf 16980484285) (lf 117659958689846))) (node (node (node (lf 10537345173) (lf 138554169589866) (lf 10537345173) (lf 10537345173)) (lf 4094124085) (lf 5973352481) (lf 3342661)) (node (lf 2214830105) (lf 14564270279) (lf 1630362445917470762) (lf 3391859)) (node (lf 58827831861259) (lf 5436416017) (lf 2007157) (lf 136349643374616)) (node (lf 11289920813158069854242) (lf 5973401673) (lf 3326211) (lf 126456320278586)))) (node (node (node (node (lf 2885804043) (lf 15369617486) (lf 2885804043) (lf 2885804043)) (lf 12416622741) (lf 1117012018828214424) (lf 3326245)) (node (lf 119307817394327) (lf 4094042145) (lf 1876195) (lf 3424599)) (node (lf 1417385) (lf 129206509478091) (lf 68727060930637) (lf 3416479)) (node (lf 12685025453) (lf 14430150867) (lf 2039929) (lf 12482723875))) (node (node (node (lf 43433863536647) (lf 14630559834) (lf 43433863536647) (lf 43433863536647)) (lf 136901614297269) (lf 8389369947) (lf 3244337)) (node (lf 1286299) (lf 1876173) (lf 127558852821158) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 13758980237) (lf 1974385) (lf 102264245534736)) (node (lf 96768768655502) (lf 14564368595) (lf 68727329366109) (lf 119858445107246))) (node (node (node (lf 7674638256168252833928) (lf 16643981413) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1414163272302936090) (lf 1135028616763637916) (lf 3375425)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 132506789404841) (lf 3457387)) (node (lf 11879653513) (lf 114363102478478) (lf 64329148424243) (lf 100065759117336)) (node (lf 132503030849709) (lf 12617996333166656897046) (lf 1139544861982818492) (lf 126456051843126))) (node (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 33539064504349) (lf 1585318751787155488) (lf 3293511)) (node (lf 270365) (lf 15638077641) (lf 130307900334283) (lf 3178869)) (node (lf 129204361732267) (lf 132505178595529) (lf 68727329415221) (lf 100066027552796)) (node (lf 12550840499) (lf 8120901717) (lf 3482023) (lf 136351925076026))))) (node (node (node (node (node (lf 1543626759) (lf 827459) (lf 1543626759) (lf 1543626759)) (lf 16308953267) (lf 103972048106303450790821912) (lf 3211535)) (node (lf 12282175639) (lf 8389107765) (lf 106994141352965631956762658) (lf 3359055)) (node (lf 10805813401) (lf 8560262142083443769480) (lf 129758144512170) (lf 3375481)) (node (lf 128655344107691) (lf 941365585509941392) (lf 112434676557187076642734132) (lf 119857237147676))) (node (node (node (lf 1155085) (lf 136353267253326) (lf 1155085) (lf 1155085)) (lf 1499191) (lf 12765570287955624935450) (lf 3195179)) (node (lf 6789122479188201341064) (lf 581699) (lf 57731273482311) (lf 3359067)) (node (lf 1876149) (lf 128657491853515) (lf 110016824881924623227781164) (lf 3383707)) (node (lf 26941189349391) (lf 14698602707) (lf 206716307046488) (lf 15435874339))) (node (node (node (lf 13892968591) (lf 133055537627226) (lf 13892968591) (lf 13892968591)) (lf 136901614182553) (lf 8389369933) (lf 3473719)) (node (lf 1532059) (lf 56630151028807) (lf 66528037642343) (lf 3359079)) (node (lf 100067236446375) (lf 1695823) (lf 1657386792527921232) (lf 9664503824)) (node (lf 62125695688745) (lf 16443449557) (lf 1711436585663037500) (lf 131953073193006))) (node (node (node (lf 1269911) (lf 131956831289446) (lf 1269911) (lf 1269911)) (lf 846779546229620890) (lf 6376087639) (lf 3522881)) (node (lf 10403111055) (lf 5436416071) (lf 9150666052578913616040) (lf 3285391)) (node (lf 1400875) (lf 5436465225) (lf 134706483716307) (lf 119856968712216)) (node (lf 132503030800529) (lf 118211661586583) (lf 16913465584) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 4094074931) (lf 119311441666201) (lf 3326235)) (node (lf 118209782161559) (lf 95509714816837451367415836) (lf 133056343867619) (lf 3490127)) (node (lf 88521156264080) (lf 58829979639883) (lf 129207784521898) (lf 3473785)) (node (lf 4094042157) (lf 63228026200147) (lf 139104664576213) (lf 128653330300956))) (node (node (node (lf 112161730035853) (lf 15369683030) (lf 112161730035853) (lf 112161730035853)) (lf 170427993604118) (lf 990912328639266970) (lf 3359023)) (node (lf 7969822190145161576584) (lf 630857) (lf 1612345848116068390) (lf 3244381)) (node (lf 56628003282983) (lf 7315497035) (lf 139104127639757) (lf 3506559)) (node (lf 1360113478899417102) (lf 5973385299) (lf 136905641238745) (lf 16643981347))) (node (node (node (lf 82209907429036952849072140) (lf 15436914790) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1116994424494424216) (lf 139103053766869) (lf 3391803)) (node (lf 1286173) (lf 56630687883271) (lf 66527500754985) (lf 3506535)) (node (lf 3288670247) (lf 12322848423588720590862) (lf 16175177937) (lf 131951059927056)) (node (lf 3288702993) (lf 9003002018649834406036) (lf 16980549853) (lf 102266795671606))) (node (node (node (lf 1728667) (lf 131957099724906) (lf 1728667) (lf 1728667)) (lf 846779546229620890) (lf 6241853521) (lf 3227973)) (node (lf 10738647182) (lf 7047094345) (lf 59930564976683) (lf 3482023)) (node (lf 32438747488267) (lf 7583965261) (lf 134156727894194) (lf 128653061865496)) (node (lf 63225610018867) (lf 118211594469526) (lf 3260675) (lf 119859250413626)))) (node (node (node (node (lf 109962438246537) (lf 117661569302606) (lf 109962438246537) (lf 109962438246537)) (lf 12685058227) (lf 1117012018962530504) (lf 3227941)) (node (lf 14429905047) (lf 139100906021037) (lf 860261) (lf 3293523)) (node (lf 811043) (lf 99740291179273090748661770) (lf 62129722712109) (lf 3219847)) (node (lf 12684992683) (lf 12470512453668838203458) (lf 9150688575524852891828) (lf 138548935098396))) (node (node (node (lf 43431850270727) (lf 133055269191766) (lf 43431850270727) (lf 43431850270727)) (lf 101167352037526) (lf 1810525) (lf 3506479)) (node (lf 50031738707979) (lf 1745097) (lf 128108608413863) (lf 3408225)) (node (lf 56628003266567) (lf 14027432139) (lf 8855504637150434525356) (lf 9663963152)) (node (lf 96218744414351) (lf 6241853525) (lf 136904835801273) (lf 11677491246))) (node (node (node (lf 114910844559497) (lf 16108003440) (lf 114910844559497) (lf 114910844559497)) (lf 32439015923739) (lf 139103053766813) (lf 3522875)) (node (lf 103914654638229) (lf 118211393167559) (lf 108807751456828358694338600) (lf 3342697)) (node (lf 11342766217) (lf 114912858267791) (lf 1085497268139327664) (lf 85772107743256)) (node (lf 7583703057) (lf 48934106488855) (lf 16980353213) (lf 119858981978166))) (node (node (node (lf 12147990677) (lf 133057014022256) (lf 12147990677) (lf 12147990677)) (lf 4094124077) (lf 1585318752055656528) (lf 3162439)) (node (lf 2214830105) (lf 15638012103) (lf 1630362445917274154) (lf 3424627)) (node (lf 90067113590792198824411146) (lf 7583965201) (lf 68727597867123) (lf 138548666662936)) (node (lf 11289920815357093109794) (lf 8120901719) (lf 3350935) (lf 128655343566906)))) (node (node (node (node (lf 5033287691) (lf 126457662455886) (lf 5033287691) (lf 5033287691)) (lf 16443187381) (lf 1794139) (lf 3162407)) (node (lf 119307817394325) (lf 21475328048) (lf 1908965) (lf 3473751)) (node (lf 1482921) (lf 129207314784459) (lf 68727060930605) (lf 3441021)) (node (lf 15906250925) (lf 133605361361107) (lf 66528306077785) (lf 548899))) (node (node (node (lf 9961593089371192508422) (lf 15369715802) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 101717107875993) (lf 6241869853) (lf 3277107)) (node (lf 12550643867) (lf 1876181) (lf 1044962122311188646) (lf 3539297)) (node (lf 100617059377319) (lf 14832771277) (lf 62129722695761) (lf 9664225296)) (node (lf 96218677297294) (lf 14832804051) (lf 68727329366077) (lf 11677769774))) (node (node (node (lf 1237141) (lf 16644874360) (lf 1237141) (lf 1237141)) (lf 1414162721943142426) (lf 1135028616360984732) (lf 3408193)) (node (lf 8117414155484147122316) (lf 117661570236615) (lf 136904835915977) (lf 3539307)) (node (lf 15637815465) (lf 114363102445710) (lf 1666395641519816786) (lf 102264782405656)) (node (lf 97318524493969) (lf 12617996333166656798742) (lf 3129438) (lf 128655075131446))) (node (node (node (lf 47832447000599) (lf 138554706460786) (lf 47832447000599) (lf 47832447000599)) (lf 68723570860085) (lf 1585317652275527712) (lf 3342663)) (node (lf 2214797329) (lf 14027399305) (lf 130307900334251) (lf 3277173)) (node (lf 129205167038635) (lf 114912858284177) (lf 68727597867093) (lf 102265050841116)) (node (lf 133603213615283) (lf 5973385241) (lf 3514795) (lf 138550948364346))))) (node (node (node (node (node (lf 2617368583) (lf 1876035) (lf 2617368583) (lf 2617368583)) (lf 16308986035) (lf 136903762043093) (lf 3490065)) (node (lf 14429659287) (lf 4094009373) (lf 106994141370980030466244642) (lf 3408207)) (node (lf 10805813393) (lf 1663051) (lf 1062978719843958954) (lf 3408249)) (node (lf 1417261) (lf 1080978823225868432) (lf 139104933028083) (lf 10469810204))) (node (node (node (lf 95118293082253) (lf 138552290541646) (lf 95118293082253) (lf 95118293082253)) (lf 30239992635415) (lf 12765570287405265141786) (lf 3244331)) (node (lf 7969714099905612644488) (lf 614467) (lf 57731273482279) (lf 3391835)) (node (lf 125356406571176) (lf 1679437) (lf 139104396091627) (lf 3408255)) (node (lf 26941189316623) (lf 16309215443) (lf 1693419988130267224) (lf 15704342563))) (node (node (node (lf 113261375783055) (lf 136354072559706) (lf 113261375783055) (lf 113261375783055)) (lf 1116994424628740264) (lf 6241755165) (lf 3506487)) (node (lf 1794203) (lf 56630687948871) (lf 62129454243913) (lf 3408231)) (node (lf 126455515512999) (lf 44535523139655) (lf 1657386792527921200) (lf 15369109520)) (node (lf 3288719377) (lf 14564368533) (lf 1711436585662906428) (lf 133052584837166))) (node (node (node (lf 1466519) (lf 133056342933606) (lf 1466519) (lf 1466519)) (lf 103366643826858) (lf 6376087631) (lf 3547567)) (node (lf 87971266216078) (lf 5973286983) (lf 1925227) (lf 3375473)) (node (lf 32438747504683) (lf 7583965263) (lf 134706483716275) (lf 10201374744)) (node (lf 1080961228892078224) (lf 118761685926086) (lf 3162371) (lf 12482797626)))) (node (node (node (node (lf 4765048839) (lf 16241279043) (lf 4765048839) (lf 4765048839)) (lf 7852171315) (lf 136903762043033) (lf 3522845)) (node (lf 1499287) (lf 103916399665309) (lf 133056612303075) (lf 3539279)) (node (lf 319523) (lf 50033081278475) (lf 1941613) (lf 3506553)) (node (lf 7315267629) (lf 63228026216531) (lf 139104664576181) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 1396146124410372118) (lf 120960977617050) (lf 3408175)) (node (lf 1269787) (lf 696393) (lf 1612345298024710182) (lf 3342685)) (node (lf 56628540153895) (lf 6241787981) (lf 139104127639725) (lf 3539327)) (node (lf 1360113478899384334) (lf 6241820755) (lf 16712016089) (lf 16912449571))) (node (node (node (lf 82209907429036952849072136) (lf 15704342629) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1531963) (lf 121510733455517) (lf 3440955)) (node (lf 33537319477275) (lf 98530627489893313900199942) (lf 66528037642313) (lf 3539303)) (node (lf 7046832169) (lf 12322848423038629232654) (lf 16175177905) (lf 133050571571216)) (node (lf 7583703085) (lf 1761367) (lf 16980549821) (lf 12214362166))) (node (node (node (lf 1728691) (lf 133056611369066) (lf 1728691) (lf 1728691)) (lf 102816283967642) (lf 6241853473) (lf 3260741)) (node (lf 10335993998) (lf 7047159881) (lf 58830516477995) (lf 3506545)) (node (lf 58827831894059) (lf 5436448785) (lf 134156727763122) (lf 131951596797976)) (node (lf 63225878454323) (lf 1777753) (lf 3285391) (lf 12483076154)))) (node (node (node (node (lf 109962438312073) (lf 119860592590926) (lf 109962438312073) (lf 109962438312073)) (lf 16443154611) (lf 977398781112287384) (lf 3260709)) (node (lf 1253401) (lf 139100906021021) (lf 893029) (lf 3342675)) (node (lf 434217) (lf 99740291233316286277107722) (lf 68726792478797) (lf 3375485)) (node (lf 11611234445) (lf 120410953392339) (lf 9298262528114529304756) (lf 11677319203))) (node (node (node (lf 43433863553039) (lf 136353804124246) (lf 43433863553039) (lf 43433863553039)) (lf 100617260679318) (lf 6241869909) (lf 3522863)) (node (lf 1270046982634954762) (lf 1876169) (lf 127008828350631) (lf 3440993)) (node (lf 56628540137479) (lf 14832738507) (lf 9298226494919463764140) (lf 95667175669776)) (node (lf 96768768688294) (lf 7852466261) (lf 1121530463204868280) (lf 113261375242286))) (node (node (node (lf 7674638247921714299016) (lf 16241279077) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1414163272303001642) (lf 1135028616763703500) (lf 3277117)) (node (lf 121508719763613) (lf 127007486189767) (lf 136905372803303) (lf 3359083)) (node (lf 15637749927) (lf 113813078204559) (lf 1990771) (lf 10200834072)) (node (lf 91882494582086001678942224) (lf 47834326425623) (lf 139104664395965) (lf 12214640694))) (node (node (node (lf 117108525703317) (lf 136355548954736) (lf 117108525703317) (lf 117108525703317)) (lf 4094124061) (lf 1585318752055656480) (lf 3211591)) (node (lf 2214830097) (lf 13490512009) (lf 13355929156955920744490) (lf 3473779)) (node (lf 90068884532266470469812234) (lf 132505178595533) (lf 66528306159701) (lf 10469269532)) (node (lf 102816619602099) (lf 5973401625) (lf 3416479) (lf 131953878499386)))) (node (node (node (node (lf 2885902347) (lf 128656685744206) (lf 2885902347) (lf 2885902347)) (lf 12685058197) (lf 51133398278219) (lf 3309863)) (node (lf 119309428007061) (lf 21475328032) (lf 1941733) (lf 3490135)) (node (lf 1876137) (lf 129207314800843) (lf 68726792233005) (lf 3506557)) (node (lf 15906349229) (lf 14698586323) (lf 1693419988130267224) (lf 14362001443))) (node (node (node (lf 11745239183) (lf 126458467762266) (lf 11745239183) (lf 11745239183)) (lf 136901614297257) (lf 68725718605853) (lf 3359031)) (node (lf 14698127515) (lf 125358554317000) (lf 127558852591782) (lf 3162467)) (node (lf 127005338443943) (lf 15906513101) (lf 62129722695729) (lf 113259361976336)) (node (lf 1450033) (lf 16443416787) (lf 68727329235005) (lf 15369355310))) (node (node (node (lf 1269909) (lf 16912449637) (lf 1269909) (lf 1269909)) (lf 103916399648939) (lf 778331) (lf 3440961)) (node (lf 10805797015) (lf 126457663258823) (lf 136904835915945) (lf 3178861)) (node (lf 12416524425) (lf 113813011087502) (lf 1666395641519816754) (lf 10201096216)) (node (lf 132503030849705) (lf 12617996332616565440534) (lf 2072825) (lf 131953610063926))) (node (node (node (lf 47832446984199) (lf 138555109113976) (lf 47832446984199) (lf 47832446984199)) (lf 33539064438813) (lf 1859683) (lf 3162443)) (node (lf 2214797329) (lf 15638143177) (lf 130307900137643) (lf 3309941)) (node (lf 129205167055019) (lf 132505178595473) (lf 68727597867061) (lf 10469531676)) (node (lf 16308936883) (lf 8120901705) (lf 3547567) (lf 13825065027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148a440c3a307cd 0x72439b4883892e 0x118c1a4488583aa 0xafa444c367110f) (w 0xbc41ad488b85f2 0x7543a8488d86be 0x2246442854a911f 0xfa2449c7250d89)) (q (w 0x100c3b548958116 0x2266392865a912f 0x226e43b84030edd 0xd6a44ec06504d1) (w 0x199244fc04306f2 0x228615186658bfe 0xfa244bc89710d1 0x140c2b288a38122))) (q (q (w 0x128416a82bf0636 0x22961f7858d0b96 0x1c22453c0af04d1 0x22ae32f88a98e16) (w 0x22b6384870b0dd1 0xfbc45283a707cd 0x22be2ff8710914b 0x6b2458c4890971)) (q (w 0x103415f48b3910a 0x22de392862c916b 0x1c2445cc70b0d6d 0x168c45ec47b1177) (w 0x2306262859e917f 0xe9c1f680670ae1 0x231639685dc9187 0x231e30087230bb9)))) (q (q (q (w 0x1c9438248c98e0a 0x233604883ec9197 0x228a461c8c30aca 0x1c9435948cf8836) (w 0x1acc392872291a3 0x235623d88d38bba 0x1c1246bc84708be 0x230425488d99126)) (q (w 0x1c9432548db898a 0x96c46ec6b30c97 0x237e22f827708f6 0x238642187f70f1e) (w 0x1e2a46bc8db11ad 0x235c41f87f311be 0x3c408280af11c2 0xd8404580ed01de))) (q (q (w 0x235e2f085df06b6 0x237e43283750e91 0xd0c0cb80450301 0xb6c16088d706aa) (w 0x1ac430c419782ca 0xd0e15881190ce2 0x233a1aac8c90b45 0x14242ef8573032e)) (q (w 0x10ac2e5850308fe 0xb5415f831b0b9a 0x17ec36541978942 0x9a246bc4af119f) (w 0x173c0cb88e1818a 0x238e0a98232832f 0x54c093817b028d 0x65a472c2370466))))) (q (q (q (q (w 0xc6c28185650ace 0x229446182d5057e 0x65e2c685cb0942 0x512452c8c91181) (w 0x55c093817b040a 0x230e16b84c10972 0x6c431b88af0b4d 0xd740bd802f0f72)) (q (w 0x55c26182fb024e 0xb5c26084b90252 0x169e0b285730942 0x15cc2d388a5105d) (w 0x20cc2ef88370b1e 0xc6c15f85050bc2 0x20a422f84a10b1a 0x172c0cb8503063e))) (q (q (w 0x180438285a08b4f 0x1314457c5dd0e46 0x18b2474c57311cf 0x23ae151862d9132) (w 0x1ee4476c1c90362 0x29c0bd802f01e2 0xbec181812706ba 0x130425c812902ae)) (q (w 0x1a4474882f05ae 0x177c41b858f00c6 0x14140b285e11066 0x12842c6831b057e) (w 0x140c18f882908be 0x18fa474c5cb032e 0x239c41748cb9196 0x1d8c47485711186)))) (q (q (q (w 0x117c2d383ef0806 0xc7c18d8829057e 0x15cc25085030a0a 0x177c41b858f0b1a) (w 0x17842e581971066 0x23a618f842a8b4f 0x23a4414845f115d 0x12242b2882f098a)) (q (w 0x65c41b88330b4e 0x17342f085df0ae6 0x169e0ab84e4832f 0xbe4477c08b0835) (w 0x13142d048f186b2 0x23d61d1842a91e7 0x222a47bc06b085d 0x23e61ae888b866a))) (q (q (w 0x218a47dc06707d9 0x117c47d82db11ce 0x15cc2b888f71082 0x21c42f0886d0b9a) (w 0x239e0cb88310bbe 0x1c8c47dc7250dcd 0x20c41d388e691fb 0xacc19248e7832e)) (q (w 0x21c032841b085e 0xfb447883ed07ce 0x122c2b282db07ce 0x12840cb883111ce) (w 0x65e2c685cd0bbe 0x239e1bc837d057d 0x10ba478c0bb01d5 0x15cc1aa48ff818e)))))) (q (q (q (q (q (w 0x177c43883f51203 0xb82481c19708c2 0x1b82482c35f111a 0xac4291866d0e06) (w 0xfc421c81910a47 0xa8423d84790a92 0x118432d86b30dce 0x181e35d8606920f)) (q (w 0xdd440888c7120d 0x216c230810303aa 0x24260bf81bc920f 0x140a485c1330355) (w 0x172c18f842b0aca 0x80c13345658b9a 0x17bc3048080921b 0xa9400682d10cf2))) (q (q (w 0x11841fa83d907b6 0x18260e482a28103 0x19e6421843d0f1d 0x1c1430086990101) (w 0x23b43e440818b42 0x29c078808110ee 0x894119824d012e 0xd740bd802f028a)) (q (w 0xe240348063024e 0xbec18182ff0252 0x13042b884c302ae 0xb8c16b88c30972) (w 0x1224281831b057e 0xd142b984a10946 0x163c2c685e10bbe 0x2392040c1650b96)))) (q (q (q (w 0x21a204bc205011e 0x11841fa85df1202 0x230e04085df10d2 0x23962ee85ff0e5d) (w 0x11402088b30f91 0x9dc3c948b3805e 0x3bc05780bb04b6 0x17ec32686331166)) (q (w 0x1774393872b0bee 0x177c2f0887708c2 0x17dc47087fa8bef 0x23b62ef81650106) (w 0x22cc1ee82c106bd 0x140434d863307ee 0x15c42fc85fb0ee6 0x1a4394872b0106))) (q (q (w 0x17dc2ee807b00ce 0x178443b846102ca 0x23ac0d545f78bbe 0x1dcc0e481330202) (w 0x81c0bf88ed0f92 0x25c3f185f70ff6 0x5942f085df10ee 0x17de13b878e812f)) (q (w 0x3aa459c4610bb9 0x22ca475c0ed00ca 0x168c38286010e46 0x128404b88ed87ea) (w 0x2042c785cf0ae6 0x81c47040819186 0x230e1fa8354812f 0x6e448381d90ea1))))) (q (q (q (q (w 0x54c0938147008a 0x1d42480c233046e 0xb041ae890706fa 0x4cc0d784af005e) (w 0x522483c2e30392 0x243e0dc81bd02a2 0x241c3e48911808a 0x2402483c8690fc6)) (q (w 0x1b243198907011e 0x1ca439585f90bf6 0x128447688470bba 0x240623082e30ae6) (w 0x118448088c310ed 0x17842ef85b90ae6 0xafc2e5850508fe 0x142424485670636))) (q (q (w 0x163425080810a0a 0x15942e581970b1e 0x1140dd40819206 0x117c2308828832f) (w 0x159e47c835e8acb 0x6b2448c4c51121 0x196c15148c382de 0x20a416d883e91f3)) (q (w 0x240e04a80ee9203 0x241e17a84b509c5 0x1662489c2790539 0x9f42e24915843a) (w 0x13442a349178afe 0xbe41f541c5838a 0x23ec362491985e2 0xddc15f46c58a8a)))) (q (q (q (w 0x229a48dc2f105be 0x192c32d48a784e2 0x1e0418f878c923b 0xeec445491f8f0a) (w 0x24860a184ba9117 0x1ad2491c5870add 0x3a2492c7190e36 0x24a63dc89278116)) (q (w 0x3a4044808b0fa5 0x24b602280ea9257 0x24be3d880450fa1 0x1ae2498c6010e2d) (w 0x24d633189338d76 0x1bb4345493788f2 0x1a3635d868c9273 0x17e4321493b8c6a))) (q (q (w 0x1c6438d865c8bf3 0x24f639286a48c87 0x17f4329493f8d66 0x194e38d864c8bfb) (w 0x19ca2fec5fd0d55 0x250630d82b10bea 0x17724a1c2db06b1 0x239432449458e52)) (q (w 0x114418c843091cb 0x22d620488b4928f 0x25263dd8045102d 0x6bc4a5c5fb0c65) (w 0x1143dc494d8cc2 0x1ee24a7c461102a 0x117c41e495188c2 0x255622f884892a7))))))) (q (q (q (q (q (q (w 0x168a4abc7250c7d 0x255c32d49599156 0x2576385869a92b7 0x1caa4afc7250d31) (w 0x177431989618dda 0x18da4b1c1af0c67 0x50c11b46378bfe 0x259e22882be92cb)) (q (w 0x1f4c4b4c3f50fc5 0x25b64af86b292d7 0x8ca4b7c71b0e31 0x1140dc49718482) (w 0x7d42f7863c92e7 0x20b409341f58c2e 0x25d633482b08bdf 0x186a4bbc861024d))) (q (q (w 0x99a2fac1190bea 0x5e430dc26b00d6 0x25ee04180e892f3 0x12842b6497d818a) (w 0xa824c0c49b12ff 0x3240774983926a 0x261e23087ea930b 0x3ba4c4c3a507d1)) (q (w 0x161c2b6498b808a 0x263e2448504931b 0x11e24c8c0c701d1 0x1c94342499388c2) (w 0xd344cbc6b3132b 0x1a9a4cdc4791333 0x12242b8499d8e36 0x4fc26d84be933f)))) (q (q (q (w 0x268e0a181bc9343 0x269613c82770f29 0x177415088990e45 0x1e4413b87f89133) (w 0x1de414587ca934f 0x26ae26284ac9353 0x26b624d84a10ad5 0xc6c0bd85310a0d)) (q (w 0x26be1cd83e88a0f 0x1aec39649b18812 0x26ce10082328e5b 0x17ec37549b5810a) (w 0x1ee41fa87c8936f 0x6540cf85089373 0xad415c83869377 0x1b5e39286d6937b))) (q (q (w 0x926125811d0491 0xa8a125c1c70545 0x10ca4dfc1c7129a 0x1bd24e0c3070712) (w 0xcd419246f58e16 0x271639286f09387 0x22c4e3c10501d1 0x46c09082469393)) (q (w 0x10cc19b8322848f 0x273602289cb885e 0x1d0a4e7c20104d1 0x25240208133137e) (w 0xbc231845f102e 0x171c321829e93a3 0x2756224828b13a7 0x275e3ea8133107d))))) (q (q (q (q (w 0x27524ecc133137d 0x7a413349d581f6 0x1bc649886f093b7 0x1692498c0bb01d1) (w 0x192c38249dd8e0a 0x14de24f853693bf 0x2786109821904d1 0x9624f1c65b053d)) (q (w 0x279e14f89e5923a 0x1faa4f4c103137d 0x1c4c2f349eb84de 0x464001861113db) (w 0x27c60b4817113df 0x1cea4f9c4c30b41 0x168a4fac7e90082 0x9c413449f78806))) (q (q (w 0x1bce38d86f293f3 0x524fdc16f0361 0x18b415049fd8602 0x71c13c862d835a) (w 0x17a42f3800293ff 0x17a632986c68bcf 0x1692500c5750ac1 0x612465c22d1196)) (q (w 0xef422e4a038326 0x247648e825a940b 0x15d423189d50f01 0x281e231882293ab) (w 0x2092504c4630fa1 0x118c4134a0b88c6 0x283e064842e941b 0x284622f8463102d)))) (q (q (q (w 0x972509c37b057d 0x4cc0d84a1583e2 0x17fe2ff8654942f 0x140a50cc5750b8d) (w 0x1ec0774a1b863e 0x4cc2574a1d845a 0x123624d848c943f 0xc7c510c4611029)) (q (w 0x2772511c4630aca 0x72c2a549dd898a 0x13142d24a2586ea 0x23ee47d8684944f) (w 0x279a2fdc5fb0cc1 0x5fc0dc49e784ee 0x17ee2fd86ea9453 0x158a4f3c1f113cd))) (q (q (w 0x11344b34a2b83e2 0x10ca516c42b12cf 0x118c5104a2f818e 0x32c1d284329443) (w 0x28ce03480e89463 0x8aa51ac3c50b29 0x1b6a51bc29f12b6 0x28e632886db8dda)) (q (w 0x28ee0ca819b0371 0x285251ec1510371 0x4cc0b784af0bd2 0x7c412c45e98902) (w 0x29060b784f4947f 0x13ca36cc71b0db1 0x13e251cc25b1472 0x17fc12b4a438902)))))) (q (q (q (q (q (w 0x291e22f87ec948b 0x20fa524c0c7018a 0x117c4204a4b88be 0x1a463898690949b) (w 0x1c4c33f4a4f8cd2 0xac418986690cff 0x294606388468627 0x294e3e281c70e99)) (q (w 0x294a52ac1a10392 0x4a41164a53910a 0x296628885c894af 0xb7a52dc95f0dcd) (w 0x29761f683e905e6 0x152252fc3a30865 0x1c2c3644a618a22 0x238e471814694c7))) (q (q (w 0xafa532c2db06bd 0x1141ad4a678786 0x29ae19b842e94d3 0x79a536c0c701dd) (w 0x222c1f54a6f8242 0x29c608d824c9117 0x13d2539c1e904dd 0x1141af4a758db6)) (q (w 0x29e60a9814694ef 0x1ac53dc8e3046d 0x29fe0478a7d81d2 0x180630087170b91) (w 0xac400189ed0cd1 0x2a060f589ee93db 0x9ba541c47f0ad9 0x277c5134a858406)))) (q (q (q (w 0x1edc23487b893bf 0x1ee423287ba950f 0x122e24d848a9513 0xb72545c4630f6d) (w 0x260c23b4a8d85e6 0x2a3e1ba847a9307 0xfa2377c6bb0ddd 0xf242b54a918746)) (q (w 0xd62549c39d085e 0x256c1514a95863e 0x7d408c495b8456 0xfa41e2859883eb) (w 0x29ac2194a978ade 0x7e60fc823294d7 0x11da54cc57506a9 0x26743934a9b91a6))) (q (q (w 0x2a7e2ee8421153b 0x27b2550c45f0876 0x12fa551c309061e 0x15aa552c2fb05e2) (w 0xc8c2154aa78912 0x2aae145829e9553 0x9a24acc959053d 0x18043524aad8192)) (q (w 0x15cc2cf46018842 0x1a9625c856b0986 0x13c2557c50104dd 0xbdc00b4ab18a22) (w 0x25b423d415f82be 0xe2c4f64ab387ba 0x12a42648138956b 0x22f42d24ab7895e))))) (q (q (q (q (w 0x23aa45ec4c50806 0xb6c1f64ab9820e 0x2af621d84249577 0x6f255fc0810add) (w 0x1c9c2ee4a3d947a 0x2b0e2ba85a29583 0x24fe211893f08ed 0xc542f986590d05)) (q (w 0x14b428146838006 0xd72563c31b158b 0x2b2e1608ac98082 0x104566c10901d9) (w 0x1bbe37786b8959f 0xdd40818a8f1122 0x20c56748918e6e 0x2b460e98546959f))) (q (q (w 0x1ac430c81190992 0x84414482b10ce2 0x1c5c2e185c9076e 0x80c2b64ad38dce) (w 0x2b5e142829e95ab 0x3ba56cc08f01dd 0x2b760638adb8122 0x2b7e23087b90082)) (q (w 0x2b8623c829b0b91 0x2b8e26383710a89 0x41c572c0bd01d5 0x74c1514ae78082) (w 0x1eea575c65b15d3 0x250256fc45f15be 0x2bac23b8119076e 0x1acc3de87970f6a)))) (q (q (q (w 0x2b924a0c37106da 0x170a572c0f10082 0x2b7c38b87cb1282 0xd9c3db83750e6e) (w 0x4642688ad09283 0xac433886b10c32 0x25042ef87c907f6 0x1b9c3de87970f6a)) (q (w 0x1acc23b837106da 0x1edc1ba873715be 0x2fc075494186ce 0x26a456fc10715a3) (w 0x2a2c2e487bb0082 0x1722575c7cb08be 0x2bac23c8941050a 0x1acc3e588f9110a))) (q (q (w 0x239411549418e2e 0x11ec4cb834891cb 0x2bb6081873695d7 0x1bb4577c72b0bb9) (w 0x10f43bc4af18d16 0x1f1429387ca95e7 0x1a6c45c847695eb 0x2bde1b385449173)) (q (w 0x12ea57cc0fb0ef1 0x11ea57dc14109b6 0xd9c3e24afd86ca 0x1f2c359852708f6) (w 0x2a6c391843b0e4a 0x10d454d4aff8bba 0x1b0424384a89603 0x1774396869e9607)))))))) (q (q (q (q (q (q (q (w 0x2c162248a9a8e5b 0x1c64583c71b1581 0x2a6a585c5c31613 0x1c6c3934b0d8876) (w 0x19cc1584b0f8e32 0x1c6c38385a28ce7 0x1f2c21d85c30e32 0x2bd2588c5730b1a)) (q (w 0x11dc23d843b06ce 0x2c4e04a83e895eb 0x12a42ee89610d95 0xfa2365c7c5098a) (w 0x2c562b7896180ce 0x1d6258bc589080e 0x1c1c4fb8b198116 0x10ec2e187190e36))) (q (q (w 0x16343e585730a1e 0x169258dc3c507d2 0x1f1426284a911b2 0x234431f4b1d8f82) (w 0x172231fc22b08ee 0x9e4080829f0c86 0x1f2c21d82070f66 0xfb41608b1d0a4e)) (q (w 0x10243ac80670a1e 0x15ac23f856f07de 0x100c58c46439636 0x15bc3218960963f) (w 0x1eec58b87c91636 0x1b1636284a88c87 0xae402085e3070d 0x2c6e0208386962f)))) (q (q (q (w 0xb841ac8b1706bd 0x11d449285c2962f 0x15cc2c687cb0876 0x2c8e13c87b29643) (w 0x1aec38f85c9040e 0x1f2c21d84750d72 0xd842878b1b0a4e 0x2c8415c856f1372)) (q (w 0x1c7e28783611372 0x2c8613882671645 0xb841ac871f06bd 0x1eec3218a89162e) (w 0x119c0808afe8c87 0xf9c1f784090eb2 0x2c5e07880e88e3f 0x1b9c38b8ae10a91))) (q (q (w 0x177439187250d66 0xd9c2ef87cb0876 0x178c233850f0f8a 0x1c8c468847495c3) (w 0x1b12468c5dd0876 0x1a7a362c4c506ce 0x2bc55e4b258d76 0x1fc1b280e91546)) (q (w 0x1ae41ee847500f6 0x1aec078869f0d56 0x1ed43d888c515fe 0x10ec23387bd0f2e) (w 0x1b143e285270f96 0x172234fc50f058e 0x9e457fc5dd161e 0x10ec34f82030f66))))) (q (q (q (q (w 0x1b143e285270f96 0xeac2b5856f08fe 0x143c23382c71622 0x2b843e487b91372) (w 0x190c3db82df0e3e 0x1cba321c7c10f76 0x9762ee825d0bfe 0x2c42321ca2f0c85)) (q (w 0x15ac2c487c90a1e 0x16244dc87bb09f6 0x258447b84fb0ad6 0x15ac2b883c50792) (w 0x2aaa321c64309f6 0x11dc3bc86bd0cca 0x1a7e07480f1020a 0x2392324c6670c91))) (q (q (w 0x40454d471f80fa 0x2c3e2ef89b895c3 0x1f2c2b9843b1615 0x1bbc23a4b278b1a) (w 0x22e41ee46ef8a8a 0x15c41e289609173 0x190c2448b298ad6 0x2cac4dc8b109657)) (q (w 0x16243e4850f0f76 0x2c4632184890ad6 0x2c44595c06b1525 0x190e32184890ae2) (w 0x1cda16fc2df07cd 0x2cb61ba8b118082 0x1c8c39286b308ea 0x2b8c5694b2f8bba)))) (q (q (q (w 0x1c8c39286e71663 0x1e5c3da85dd165e 0xd6c3e087c50f7a 0x1b9c5988474965f) (w 0x177439187250d66 0x1f143de87970f6a 0x2cc63db83670f82 0xd62597c7c5165e)) (q (w 0x2541f64b3385c2 0x10ec22f8b2e966b 0x2cde2b98b0a965f 0xce4193850f165d) (w 0x14b43e58529067e 0x2cbe3df8643057e 0x60259cc3670a91 0x4740a34b3b840e))) (q (q (w 0x10ac3dd41478462 0xafc1a08339165e 0x1432597c7bf0c86 0x2cbc24485711676) (w 0x190c15f83390a62 0xe9c59945318f7e 0x1f14298850f1662 0x2cbe03482328c87)) (q (w 0xcfc3e5843b0c85 0x190e22f83270a5a 0x14342b48b2115fd 0x1f2c29c843b0332) (w 0x143c3df86430bbe 0x1792590c45f0a62 0x296c1ec4b318a5a 0x296e1b382c70a8a)))))) (q (q (q (q (q (w 0x1bac376870d0b49 0x1edc59983610a8a 0xe643dc89b914b6 0x1f242628643057e) (w 0x143c3df87c51642 0x117c3e085310712 0x33c06d87788c87 0x33e0788271015e)) (q (w 0x1aa457a85c90846 0x1c9438586b30e2e 0xb1c1ec86990d36 0x26e42a68b330f6e) (w 0xf041de87b90bc6 0x1f2c15f843b0732 0x1efc32185270a52 0x1f0429883890a1e))) (q (q (w 0xe8415f43c188be 0x14c43df83390c87 0xea43dd43c18782 0xf0629883c10dd7) (w 0x177252dc0bf0ef1 0x1c4c33448fd91fa 0x12a2334c2b10d7e 0x50425d4af5898a)) (q (w 0x2cee037856c9643 0x2cda336c66d0561 0x1f2c21d845f0a1e 0x1bc2984b378bbe) (w 0xf042448b370ada 0xafa1e0c5310dd6 0xf061e087bf1662 0xf02375c2dd0971)))) (q (q (q (w 0x13021e0c5310742 0x19322d3c4b90b4e 0x2c1e12d864d960e 0x1efc1e085290c85) (w 0x9e412b43c18a62 0xdd4588835a8a63 0x1c94359847506c2 0x1f1421d85dd0e46)) (q (w 0x177c3e54b3188be 0x2cc618d8b31166f 0x2cc659883ef1145 0x234259ec8d308e9) (w 0x1f143db836708be 0x2cc459b82df07de 0x29aa468c7bf057e 0x2344598c7bb018e))) (q (q (w 0x264a468c7bf057e 0x1cdc39281030d66 0x17741b083790e46 0x1ee4230831b1666) (w 0x12bc09b8aa2967f 0x19c435886c1090e 0x22241f983f10562 0x1acc364868b08ea)) (q (w 0x1cac392870b0dda 0xb1c23087230e52 0x1edc5a0c5dd06ce 0x1ef43cb87b5167e) (w 0x1efc15f832709ce 0x11843d887c10f8a 0xafc598843b0f72 0x2bc2124b318f7e))))) (q (q (q (q (w 0x2cc25a1caa301d2 0x2cc659b88d10aae 0x12ba4c9c8d31325 0x187c2438ab7000e) (w 0xac433886b10d82 0x11d41a683f307e2 0x1bb435986c90d16 0x1ca439587250e16)) (q (w 0x1ef43cb87b50e46 0x2ade1b382c708c2 0x17c426386b11605 0xc3c0028003156a) (w 0x22241a683d907ba 0x1c9436686850d32 0x11d435c86b30d76 0x2c0e1b382c708c2))) (q (q (w 0x2cfc3db8ab70bb9 0x1f1419384e70aae 0x1ee423082250f82 0x22cc3dc4b3f8876) (w 0xcf459987b7156e 0x1eec18e842b086a 0xc9c2738557167e 0x23443dc87bf057e)) (q (w 0x2cc411287c10f8a 0x2d043d848b3966e 0x23463de87970f6a 0x2ade1ee896d08e9) (w 0xb041f388ef07d9 0x1ca438586c90952 0xc6c281847f0bba 0x23be1e087bf057e)))) (q (q (q (w 0xf9c1f6808d0835 0x23be22f88ee9663 0x166259bc7c9098a 0x1ac0c0856f0242) (w 0x2cdc3dd8a6b0196 0xafc1e0831b0a12 0xac259bc5b90f7e 0x1c3c2d24b3f8ce2)) (q (w 0x131423a86b90d76 0xc742154b4186ce 0x2d0421a843b0f76 0x1edc54582df07de) (w 0x1efc15f87c1166e 0x2cde45987c90f8a 0x12a42b9847f0ad5 0x1c2c38286c91182))) (q (q (w 0x131439187290e4a 0x15c410b85989183 0xd8459e4b458ad6 0x1edc18d8b33168f) (w 0x1f244dc843b1682 0xafc3dc84650f82 0x2cdc3df88b30f8a 0x2a1c4dc8b409693)) (q (w 0x10d419e8b330f6e 0x2d243dd831d0856 0x1efc15f87c1166e 0x2cde45987c90f8a) (w 0x117c3e088c10bb9 0x22c1f648c18f8a 0xfbc20d88c10582 0x1f2426288ef05be))))))) (q (q (q (q (q (q (w 0x23be3e087c51166 0x22425a4c31d1459 0x1f0418d8b3306f2 0x230616388c09697) (w 0x1f044dc8b4b0f6e 0x1ee43dd87c90f8a 0x1efc3e58b491512 0x1f2c5a487bb11de)) (q (w 0x22cc3df82bf166e 0x23be0c785229167 0x1d6259bc8bb0b3d 0x2d2e1f7840f15c2) (w 0x2c425a6c5e31165 0x2c641f44b118206 0x1a7a5a7c3ef0806 0x138c2aa4b51818a))) (q (q (w 0x2d440c0811b0326 0x2d3c04883e90836 0xc6c1bb85091666 0x22cc3df82bf0782) (w 0x10ec22f8b4d0f92 0x24a405d877889c7 0x2d461e780f101f6 0xb7c1f7841b1536)) (q (w 0x1ec0058b4296a7 0xf7425783650716 0x1a6c364847507b2 0x1c6c38586b30d4e) (w 0x1c9c39480f10e4a 0x1ed42ee8a9b0e46 0xb1c22f87bd0f2e 0x2d4c3dc8b439372)))) (q (q (q (w 0x117c21d84e30f6e 0x2d345a2847f0f82 0x1f2a271c7bf0b72 0x22cc2718b4d8bc2) (w 0x2c1c58aa289c7 0x12bc1a483d90996 0x1b3434286990952 0x1ae435986bb0e4a)) (q (w 0x2ade1638475156e 0x1940c08121152d 0x2d242f180cb00d6 0x22cc1e0850914d6) (w 0x1eec3df82bf063a 0x293c1584a9789c6 0xecc5a9c395149f 0x12a406883d90996))) (q (q (w 0x1c94366860f0d32 0x1af435986bb0cce 0x1edc23b82c70d72 0x1ee45998a871372) (w 0x1de414580fb152e 0x10d4229833d0f96 0x29ac2158b49015e 0xc9c2ab87bd0f6a)) (q (w 0x1f2418e850308fe 0x22cc27187bb0bc6 0x1f041e087bf057e 0xece4cc847a81a3) (w 0x1ec2271c40712c1 0x1aec355460f8456 0x1ecc57287788d33 0x195423c853101f6))))) (q (q (q (q (w 0x1cbc39286670d66 0x1f2c21d85dd0e46 0x2ccc1b083870bbe 0x1aae2f1841d1512) (w 0xb1c444830911a1 0x1ecc10186ab0f6e 0x155c28481650a62 0x1f140f483c109ce)) (q (w 0x1cbc33386550876 0x177439586ed0d16 0x177c3e587c10f72 0x14c620e8a890bc6) (w 0xdb4254853d15a5 0x2a6c23c83f307a2 0x1b2439187250d66 0x19562ee87290e16))) (q (q (w 0x1cdc3ac8acf0641 0x108432a81030202 0x1c6c3538531060e 0x1f1421d85dd0e4e) (w 0x1ed42ef85e30f96 0x2a2415c87bd0f2e 0x138c3e087b9083a 0x16242b7856b08fe)) (q (w 0x9743d9453181a2 0x594057865584c6 0x199e0f485090866 0x1edc1638af11111) (w 0x15bc3338307063e 0x138c3dc84610b12 0x14c43dd85e30f8a 0x16242b787c10782)))) (q (q (q (w 0x22943e244e381a2 0x10ec28d8b028a63 0x1a9e36587c08a37 0x962298c5310f81) (w 0x10ec5a1464d8c9a 0xd7a355c7b90f82 0x2cca35ccb331636 0x237423a46bb86c2)) (q (w 0x2ccc0b2836104ae 0x2ec34f46cb8a12 0x18fa34fc7590106 0x1ec434f807d0202) (w 0x7a43dc845b040a 0x3ec586445b8b72 0x404586463f8ef2 0x18fc03b869f8eb2))) (q (q (w 0x10ec4dc845b079a 0x107427180d10572 0x23043e040778ade 0xd8408088bc88b7) (w 0x2b3c160835d0eb2 0x1f144488b1d0082 0x116c3db85e10f82 0x1dc3e585e11372)) (q (w 0x138c3e4856b08fe 0xc8428140778f72 0x130c383859e8c7f 0x79438c85550e36) (w 0x61c0c881270b8e 0x19c435886e30a42 0xd8c1b482b10e6e 0x1f1455b836106ca)))))) (q (q (q (q (q (w 0x1edc31f851b08fe 0x1efc3de87970f6a 0x61e21d841d09ce 0x11dc55e80cf0b8d) (w 0x10ec35b86a90e3a 0x1c2c38485a2819f 0x1aea338c0cf0a37 0x1adc0678475060e)) (q (w 0x2c9c0c3851b0876 0xf2c1e487cb1372 0x1dc2b985910b1a 0xeac15c83c10aae) (w 0x1f0427187c901a2 0x40c58640778f72 0x1edc20c8acf0e6e 0x1eda0c3c3ef0d56))) (q (q (w 0x1064448845b159e 0x61c3e585e10f8a 0xfbc1e2856b08fe 0x1f2406887b900ee) (w 0x1a7a03bc7c109c6 0x1efc58a83ef116a 0x61e03b80d10572 0xd8420ccb1106b5)) (q (w 0x33c23a8477060e 0x168c384870b0d6e 0xf2416f83e9163e 0x61c2b983c50796) (w 0x138c3e480d10876 0xb0435340cf80ee 0x1f242f0807707ce 0x16342b5847f09c6)))) (q (q (q (w 0x61e06880cf0f96 0x4042d288ab053d 0x22d42ed875904e2 0x13140c383ef0786) (w 0x1f2c2f0858d0f8a 0xf043df8077019e 0x138c3e480d10572 0x16ec46d40778f82)) (q (w 0x33e1638b410d8a 0xc7c58e82c10d71 0x1f0415c80cf0f6e 0x1ee44dc856b08fe) (w 0x3443e480770f76 0x2baa067c7c509c6 0xb1c1b3877901f6 0x176c18387b701a6))) (q (q (w 0xf34215842f11d2 0x1f1406787cb089a 0x1ee44dc87c10782 0x138c06880770f76) (w 0x132c1b18b52819f 0x1a2c1ec84a90692 0x1c2c376869b0d92 0x177416387290e56)) (q (w 0x1ed4333830701a7 0x1eec1d585570f7a 0x98c36587b2830f 0x113c28484331352) (w 0x1edc474831f086a 0x26e406785e1030e 0x15ac2b7847f03d2 0x138c3e480d10782))))) (q (q (q (q (w 0x1ee403b87bb0f82 0x1ef43da80d2819f 0x1f2406883ab0aae 0x1dc3e0830709c6) (w 0x7a40b2865481a7 0x34c23f85710a0a 0x23a405787b71372 0x33c1e4842b085e)) (q (w 0x1eec27180d10782 0x1eda067c7b900ee 0x15bc474847f030e 0xfbc1e283c30ad6) (w 0x1f041e087b9019e 0x1eec27187c901a2 0x23a416f40cf80ee 0xb7c1e188f681a7))) (q (q (w 0x34403b87bb019e 0xc7c51741878ade 0x1dc3dd818704c7 0xf141e480d2830f) (w 0x1dc3dd80cf030e 0x98c3dd407781a2 0x1de03b8a8b08be 0x108a067c8d308f1)) (q (w 0xd22068c5dd153a 0xb1c44440d3858e 0x97c0ca8180830f 0xb7e261859e84bf) (w 0xeae3e486eb1372 0xae41908b2b0ae1 0x15cc4dc8670879b 0x116e22f87c90ad6)))) (q (q (q (w 0x116c271c2db07cd 0x1f2c1e6831f0f76 0x16341e583c90b12 0x140c183856b078a) (w 0xf2e03b83c10912 0x18423a80dd15e5 0x1c141d58b4f00d6 0x222434287250d66)) (q (w 0x1efc3e485a70582 0xeae3db87c506ce 0x16ac2d489610dd5 0x97c2b585730756) (w 0x178c5a2425f8ae2 0x1eec545825f0bc2 0xc7419b831b0676 0xc1c3df83cb057e))) (q (q (w 0x1dc4c784890a06 0x11c07740778782 0xeae160834c84bf 0x164a1e5c155002d) (w 0x12842ca43cd8942 0x146e250859688b7 0x24522c9c49d120d 0x12842cc45958942)) (q (w 0x14d624f85348b2f 0x14e2272c49d09c9 0x127c2994539893e 0x16662508a348a67) (w 0x160a269c49509a5 0xa9416945838932 0xc5e153831685a7 0x5da18ac2a70629))))))))) (q (q (q (q (q (q (q (q (w 0x125426a41778222 0x161624c858489ab 0x7ca2c0c4990b01 0x43c09c41f38226) (w 0x149624b85248273 0xe52290c4970a41 0xaa41c843958552 0xe4e15483928723)) (q (w 0x4ea0bac11102e9 0xa94168413b821e 0xb3e15282ce85a3 0x120a242c1150909) (w 0x4542434483822a 0x16a604389b0890f 0x1a0a32ac45f1579 0x4444f84667854e))) (q (q (w 0x1a0e2308ab28ce3 0x2baa342c2a71545 0x117c586468b88c6 0x1a7e1548ab48d37) (w 0xa354c45f127d 0x17cc00145f18be2 0x17ae2f580028be7 0x462001c5ed0005)) (q (w 0x184c08c45ed8c22 0x184e30a81188c23 0x46230ac6170231 0x19ac15841198c32) (w 0xac633782b08c2f 0x1afa2eec72f0bb9 0x1c4c33a46198e26 0x180e38986028cd7)))) (q (q (q (w 0x188a30ec7130c39 0x1c5431246238e26 0x17ae38a85ea8c4b 0x185a308c7150c21) (w 0x1c0c30946178e2a 0x19b6381866c8c27 0x1852001c6e50005 0x1b9415846158dca)) (q (w 0x19be358867a8563 0x17c233ac6b10d29 0x1ac459f45f18d62 0x183632c860c8cf7) (w 0x18aa310c6590c41 0x19642f9462b8cb2 0x121615584848be7 0x121a241c2ab0905))) (q (q (w 0x124c24244878556 0x120e2498482890b 0x123a243c493090d 0x55c2c9448f8936) (w 0x1966231894e8b27 0x34a34ac2c106b1 0x9dc14f40d3861a 0x1ac60df82a08d57)) (q (w 0x1ae626584cd0685 0xa6235dc06914f5 0x6540c146bf832a 0x1b2613782690d8b) (w 0x231c32d46cb80da 0x171c45384228dcb 0x231c5608717133a 0x1c0e47e85488ddb))))) (q (q (q (q (w 0x15c2383c0190d3d 0x15221dfc56d077e 0xc941ac470983aa 0x2ac436d8aee8e17) (w 0x27b2389c7c30f8a 0x6c16482c30666 0xd2427884f90842 0x24e436d86990696)) (q (w 0x1ed43de8aef118a 0x9a238ac30d0f2e 0xa242fa4719817a 0xb2416189ec8e37) (w 0x1c8e47e85448e3b 0x1b0a392c6e50545 0x2bc41a547278be6 0xc344a187b68e53))) (q (q (w 0x22ac2d2472b860e 0x4a425f472f8546 0x1ec07348918986 0x229e0f48a82914b) (w 0x1f0c3e2851115fd 0x81404782329157 0x1c0e28887029167 0x1de413c80c30f65)) (q (w 0x10ba460caab053e 0xd32468c0af0712 0xd2201ac0350596 0x25bc36342cb8582) (w 0x236e332829e8d8f 0x1b3246ecb090b8d 0x1b9414f46cd8d32 0x23f62ad85c691ef)))) (q (q (q (w 0x1bb437981e90ac1 0xb2c1f346ed9582 0x14e2165c389083e 0x140c28689078332) (w 0x24fe03e83da922b 0x1b8a4a7c67b0da5 0x26660c885210cf6 0x26c630886d109a5)) (q (w 0x10bc4f6c06507d1 0x231c32d88c093e3 0x28d600a80aa9183 0x3a2541c07b01d9) (w 0x2562543c0af00f6 0x14442a24a8984f2 0x2a5e183842a9517 0x1a341ef83490712))) (q (q (w 0x2a764a288c512ba 0xfa248ac31f1229 0x9e444c4aa38712 0xa8c2fd854a9567) (w 0x1aee03786ba956b 0x2a7a55bc9950691 0x6c34f4a9f861a 0x13e4444834b0592)) (q (w 0x1e5c3de830d0e2a 0x1a3456086d906ce 0xe241f34715918a 0x2b3e07d8982957b) (w 0xf64210834708e9 0x23144ae899d1266 0xb4a572c9451582 0xd2c44482d38012)))))) (q (q (q (q (q (w 0xd9c59e4aeb86ce 0x2bce1c78ae495e3 0x2a7c57fc3891129 0x2c365a884789607) (w 0x11fc2b14b1586ce 0x2c761c484209637 0xe2428183070841 0x151258fc0770912)) (q (w 0x13c45758889094a 0x231c36c868d0dce 0x1f0c1868ac1118a 0xfd41ff850f0782) (w 0xd2433b82d295d7 0xffc23686170696 0x2cae080829e964f 0x1d6259fc5751615))) (q (q (w 0x26e42018b4196a2 0xd9c3e48af108f2 0xf6c03d89309687 0x1d645a887b9071e) (w 0xa7a5a4c47b0202 0x4642bc8561041a 0x19ec47c81cf03a6 0x26e41ff846f0596)) (q (w 0x10f43bc8b4907de 0xd9c5a18439086e 0x24cc592868d118e 0x1bd42ee8665118a) (w 0x1ed43cb87c9128a 0x221447c42cb8f7a 0x100c3bc87590216 0x3c423c847b087a)))) (q (q (q (w 0x24cc46382cb1693 0xb2e3e48367118a 0xf9a5a9c14d0231 0x14825aac3eb00d2) (w 0x14862e185c70322 0x11e41b481090e6d 0xd8c4cc4b5781e2 0x15d423c85c30b8e)) (q (w 0x1ef42f087cb16a2 0x2b044b787c50f6a 0x1d641fd83ff1372 0x12e25a8c7c90806) (w 0x2d425acc2d909b2 0x26e420187591606 0x231449982cb07de 0x2b0c3e54b518f92))) (q (q (w 0x22a45a88ac38bc2 0xb2c3e287c9128a 0x2d060808b4096a3 0x1f145a8843b1699) (w 0x22c1f542cb8596 0x2c525adc2c116a3 0x100c3ac88c51266 0x2c563e489b90f8a)) (q (w 0xf045acc48916b1 0x2d7e0df82a296bb 0xd221c9c3930841 0x12a2169c34b05a6) (w 0x1b041c98487068e 0xd8c158867b0d26 0x24cc2e184790b3a 0x2314531899d12de))))) (q (q (q (q (w 0x2d743e089451582 0x1f1c3da87bd0a1e 0x100c3ac8b030f86 0xfbc1ff83f507f6) (w 0x130c5af855496bb 0xd845afc3470952 0x24cc58f84790f82 0x2a843328a63133a)) (q (w 0x17744a28ac1118a 0x1b0424380770712 0xe6415f83270cf6 0x1ed43de87bf00ee) (w 0x1d6458187c30f8e 0xfbc1ff83fb0806 0x2d7c1c94b1f96ba 0xd841b182b10d26))) (q (q (w 0x298c4ce893308f2 0x251456088c50cca 0x18fc3e0847f0bba 0x2d7458f82b316b2) (w 0x1ed43de8b030f86 0xfbc3e3841d068a 0x1d641fd83f507fe 0x17843e58b410806)) (q (w 0xb2c3e489b9162a 0x2a6a581caf10727 0x2c7e1c98b159682 0xd3a5aec4891689) (w 0x1a142f384250032 0x121c1ee84af0016 0xd8c33d89750d82 0x2674346893308ea)))) (q (q (q (w 0x2b04462895d14c6 0xb1c572838b128a 0x2d745b0c7c116bf 0x149c1e082b505c6) (w 0x1ed43de87bf09ce 0x1f1416587c70f2e 0x1ee457283891606 0xd3a581c393163e)) (q (w 0x2d8e16483dd000a 0x7c1b283630d3e 0x24cc21284f508ea 0x25744ce86d90d1a) (w 0xc344a28ac1118a 0x1ef42878b030f86 0x2c7c3dc8ae50f2e 0x12243e04b038726))) (q (q (w 0xacc171863f16be 0x1ed43de84e700ee 0x1f1c20e83450f2e 0x12125afcae50712) (w 0x2d961a784f9058e 0x2d8c2f38019003e 0xd8c33d89750d82 0x24cc212847506ca)) (q (w 0x25744ce86d90d1a 0xc344a28ac1118a 0xe2c5818b5f0f86 0x1ef458f87b915ca) (w 0xe4c16587970f6a 0x2c0e45887c28727 0x1f0459382d9061a 0x26dc2a284c3098a))))))) (q (q (q (q (q (q (w 0x2bac4628aef0d1a 0x185c33b846d07ea 0x10e43da87bd07fe 0x39a575c50f086e) (w 0x2bc0828b1f8116 0xd2c0178aff084e 0x2b04462899d0d1a 0x1f1429387c3061a)) (q (w 0x1de421d87cb15d6 0x1d6423683ef087a 0x122428145278806 0xc1c18687c315d7) (w 0x1ed43de87c1164e 0x2d7e1fa84370872 0x2bfc21380af163d 0x220c186834b005e))) (q (q (w 0x13142a2854b031e 0x24cc4db8b4916be 0x2bbc463899d0d1a 0xfbc21d8ac1118a) (w 0x1b84201875908da 0x1ed43de83ff0cda 0x1f1c29384370872 0x2c7e2f087c48a4f)) (q (w 0x26e421d87cb0a4e 0x149e1c987c90596 0x24cc5a4cb4108f5 0x149c3e28367118a) (w 0x16341cc856a96bf 0x1f2c2f08b5e8b1b 0x22225afc3930876 0x2c0a5b3c3d9083e)))) (q (q (q (w 0x1f1c3e084850e2a 0x1ed43de867b0d82 0xb0c2d284c3058e 0x22a43468b670582) (w 0x10e44a288c512ba 0x2d7c3dc8b1f086e 0xe4c21d87cb0f92 0xfaa165c5270596)) (q (w 0x163c2b64393811a 0x1c56138829e8a4f 0x1ef415884cb0b49 0xd22581c8a90f6a) (w 0x17ca5afc32f0656 0xd341a4801d000a 0x178454c87ca96cf 0x2c0c349839516d3))) (q (q (w 0x1a341ec83af16be 0xb1c4a288c512ba 0x26e43dc82cb0f92 0x45c2c183549607) (w 0x1b4437f85a509a6 0x251445486170cf6 0x1b461ca83d8822f 0x19b41618b6707b9)) (q (w 0x1abe22586ad0d5e 0x1f0425c84c30b49 0x2fc0734b6b88fe 0xe545b3869696db) (w 0x13c21cac3d907ba 0x1a9424487c3152e 0x1b644a288a90712 0xb043e387bb1582))))) (q (q (q (q (w 0xf0426c88b08d2f 0xd9416183948d4b 0x2dbe05f842e952f 0x16fc14f4b718712) (w 0x1774332847106aa 0x3c40178b6c96e7 0x2fc2184b6d80f6 0xf6c5b6834b060e)) (q (w 0xd542dd869716eb 0x1b443bc8b7308f6 0x1b043488449090a 0x1ef433d8975022e) (w 0x24cc3e0853b086a 0x23143468a970f76 0x1ed43cb894512ba 0x2dac34b83da822f))) (q (q (w 0x11ec1a582c116da 0xcbc1958b5f0ef2 0x1eec08b84470666 0x22a44ae87c1086a) (w 0x2314499868d128a 0x1ee416587c916d2 0x2d3208bcb031372 0x1b4208bc1170882)) (q (w 0xb8c1584697949e 0x1b441c4869300ee 0x1f1c3da87bd07b2 0xafc1ce80768d27) (w 0x28cc2174b038f7e 0x15142dd859e96d7 0x1a4c16088b096e7 0x25144ae8a990f8e)))) (q (q (q (w 0x245c0ba4b778f82 0x13cc18881890232 0x152454c84850e26 0x1ef45bb87c30a22) (w 0x2b044b786d90f2e 0x1b043e28aef136e 0x19b433d8627098a 0x2dcc26184d1099e)) (q (w 0x1ed43de84450882 0x2bbc4db89451152 0x1aba313c7c506ce 0x1e5c3da87bd01f6) (w 0x2db45b883da8d5f 0x111c19587790696 0x25743dd86af086a 0x24cc23d868d128a))) (q (q (w 0x189c3e28367118a 0x1f243dc89b9022e 0x1ab422546278596 0x31c218444b8cda) (w 0x1de2357c3070d5b 0x189c22183af16ea 0x2574346893308f6 0x1f141b38945118a)) (q (w 0x1eec3dc89b9022e 0x157208bc4350596 0x22d44f643918722 0x1efc215842f063a) (w 0x14a418e85028c4f 0x27b61d2842a922f 0x1f1c5b6c3a316dd 0x45c21a87c91532)))))) (q (q (q (q (q (w 0x11243bc82cb0f76 0xd2400e831696e3 0x10d45b64317869a 0x2d325b6c4490ef2) (w 0xd9c5a44b7196e2 0x24cc08b8b710f8a 0x2d343e24b49918a 0x2c9c18389ec96e3)) (q (w 0xfec1e787b50f7a 0xe9431349ed886a 0x27b424087c30c4f 0x1eec21a84030eb2) (w 0x1bd43468391088a 0x25d43488945118a 0x1ed43de84450aea 0x2c9e1fd83ff079e))) (q (q (w 0x1eec20186270eb1 0x1a344f64627886a 0x7bc0ba49ed918a 0x6242b086250232) (w 0x134433b866f0036 0xb4c27a83890b3a 0x2aa42a285490696 0x27b419383330656)) (q (w 0x17843e286270f86 0xf3c1a287970f7a 0x251437a846d07fe 0x23143468ac10db2) (w 0x2c9c3e58aef136e 0x10d408b87c91692 0x23ba0c4c2cb0f76 0x13142a2854b0666)))) (q (q (q (w 0x1ef42738b1f0c4b 0x189e3e587c90f6a 0x23be199832b09e1 0x15142a5851516a5) (w 0x167425585e10f8a 0x25d434883910af2 0x1f0c24088ef0cf6 0x1b644db81890c4e)) (q (w 0x2b045778a630dea 0x1ef459387cb128a 0x45c1e787970f6a 0x11b41fd83ff0596) (w 0x27c20c4c7c91692 0x6243e346278746 0x45c5a483ef0c4e 0x45e16587bb086a))) (q (q (w 0x2bc43e28b690f91 0x168c3e44189822e 0x27c618e8b0293db 0x22c435284d915d6) (w 0xb042be86928d4b 0x1eec3e486a513da 0x1f143e087c70f72 0x16940a7829c8d4b)) (q (w 0x13c42de85190232 0x1a4424286d1068e 0x15f433d89750d82 0x1a943e183550afe) (w 0x1f243cb87b50f7a 0x62457887b90596 0x22a44ae85dd0cca 0xd9456086d9128a))))) (q (q (q (q (w 0x2314499847506c6 0x15f434b4347822e 0x1ef41a382c706aa 0x1ee416587c90f6a) (w 0xd944a2895d0312 0x2314499847506c6 0x2bc45b84189822e 0x2c520c4c1170312)) (q (w 0x11da0c4c189022e 0x11da1a3c5c7124a 0xe4234bc29f126a 0x1a4424185210de2) (w 0x19ec4ba86c10dc6 0xafc16c8b508d4b 0x2d3c1cb86a5064e 0x1ed43de87bf09ce))) (q (q (w 0xfec1fa83ff07de 0x14ec20187590f76 0x2c8a193c4a30aea 0x15840f488c104d2) (w 0x1bd42ba8b4f0712 0xb4c2398271128a 0x19dc348839109d2 0x171c28b861712ea)) (q (w 0x1bd44b7868d0b86 0x1f0c4a28ac1118a 0x1ed43de84a3064e 0xfec1fa83ff0f76) (w 0x1482193c7c70aea 0x2c32290c67b0dc6 0x1ef4273852106c6 0x1d641fd83ff0f6a)))) (q (q (q (w 0x14862ba853b0806 0x120428b8a4f0721 0x24cc2e185210f86 0x2b0446286f512de) (w 0x15d419387c1128a 0xffc3da87bd0f8e 0x2d3a193c3fb07ea 0x26e408b83270746)) (q (w 0x1f240c482cb0f76 0x24cc5a14189969a 0x6243e28117118a 0x62610b845a822f) (w 0xf040cc82b30a71 0x85e2448aeb0a1a 0xb2e26082f50975 0x60e13782950305))) (q (q (w 0xc9e2b785d704d1 0x165a1c8c277159d 0x1b4218445b8442 0x148603582328a2f) (w 0xb1c1ec45d780ca 0x1a961c483d88d23 0x171a378c06f0d95 0xb1c1ee48c184e2)) (q (w 0x293e45887c093db 0x2d52554c95f0d49 0x1ec4f64acf85b2 0x112452d80e693db) (w 0x1ec1a68479005e 0x231454e89391266 0x45a52dc2c715de 0x11143394a9d8bc6)))))))) (q (q (q (q (q (q (q (w 0x15240a784d4961b 0xe242ae85bb0a8a 0x1b4c52d842f0906 0x19ec08280bf0c32) (w 0x11143ac877912ea 0xfdc1f883f30892 0x26dc499847b08f2 0x251457788c50dea)) (q (w 0x1ef454e87c506ce 0x139c08b859b0f6a 0x39a52dc7c70f96 0xc1c1a5802f00d2) (w 0x1de405f842f0862 0x2bbc49c80f101f6 0x2a7458ac7c506ce 0xd9c4c94a5b94b6))) (q (q (w 0xafa4c9ca9d0f8a 0x25ea229c453089e 0x3c407d8779017e 0x14341a08906963f) (w 0x2c7c3ac49078a06 0x2a743e28af107ee 0x264e52d84351326 0x2fc52dc3a5085d)) (q (w 0x11e42248779163f 0x1f141b388c51266 0x2c52591c7cb153a 0x2c5608b8b230bc6) (w 0x2a743e28367019d 0x1ee458a84351647 0x2440744b159326 0x2d0e07887b9164f)))) (q (q (q (w 0x264e4c98b15018e 0x25d258ac5df022d 0xcac5a4c3170cfe 0xd9c0c383f3058e) (w 0x2c544c94b4d876a 0x253c26a49938f76 0xbbc2208445129f 0x152423c847b029e)) (q (w 0x23144db89330a8a 0x23ec2a44b4f95de 0x41c01788850696 0x10c407480ef060e) (w 0x14445a748fb817e 0x178c3e2836716a3 0x166c3da87bd0946 0x2d4e3e587c3022e))) (q (q (w 0x2daa2ddc5bb09e1 0x15725b4c0bf020e 0x10c41c483070b76 0x11243bc80bf085e) (w 0xd9c54e87c48b77 0x1b6449985bb08f2 0x251456088c50dea 0x1eec5a987c10902)) (q (w 0x1d6254ec7cb0f86 0x24404187b907ee 0x2a743e34b5381d2 0x2da43bc4a9d9326) (w 0x2da61b4873701f6 0x2fc47d8069085d 0x1f0c3e2851115f2 0x2da43e581170bc6))))) (q (q (q (q (w 0x2be6017834c91f7 0x12e405f82c101d6 0x3c407d84d70ef2 0x31c01780ea96d3) (w 0x130c25c82c1069a 0x2da43e285110a8a 0x2da60788939136e 0x264c3dd88fb1539)) (q (w 0x2a760a284ba91f7 0x23ee08b85df11f5 0xd9c5b5c5e30f89 0x24cc5b4847896e3) (w 0x45c3e18aef118a 0x1f2c21a811716e2 0x2d0c4f680e896d3 0x11cc07d8779017e))) (q (q (w 0xb1c57c49ed81e2 0x31c0788b4301d6 0x257449c8b2313da 0x2da43e0894515de) (w 0x123c47d8b15086a 0xeaa47dc7bb1326 0xeae07783eb005e 0xafa294c5290a05)) (q (w 0x12e24c9c40b080e 0xfc423a49ed89ba 0xbcc3754af98882 0x104415f4b238972) (w 0x73c2fa4b438826 0x15142a486730992 0x1ed43de8ae315ae 0x9e414f4b698f2e)))) (q (q (q (w 0x253e0a7894e96e3 0x2dce2a2854905de 0x2b125bac2790541 0xb402b4ac5863a) (w 0x17b4311817496ef 0x251437a855c82eb 0x108c0578b5296f3 0x2314359869916ae)) (q (w 0x2bcc1fb8759118e 0x1f2c21d87c7071e 0x80411b4af391f6 0xd9c5a080ce96af) (w 0x2bcc3dc85e30f8a 0x23ec3e5843b022e 0xc1c28548fb962a 0x2bce080869a8a17))) (q (q (w 0x260a5bdc40f0eb2 0xe3c3484b7d84f2 0xf8403b46918e5a 0x22c424482f31646) (w 0x13744f882168e5b 0x2c8e1d4857093e3 0x2dfe2c082af09a9 0x2bca5c0c33d057d)) (q (w 0x2bce207875907de 0x2dee1f78b7b022d 0xd3c1b283630e0d 0xc3423a8b630caa) (w 0x1a345928699058e 0x23143e087c30d66 0xbfc26b8077118e 0x23ec08b87970f7a)))))) (q (q (q (q (q (w 0x2b941c48af10f8a 0xfbc21d8b7b0f72 0x1cb41718b608e0f 0x1ed43de84e700ee) (w 0x23ec2ab83450f2e 0x2d861f78ae50712 0x7c00c86c116c9 0xd941b1869f0cf6)) (q (w 0x1b6423a8b630caa 0x1acc3468b250d32 0xc3446388c51582 0xe2c3838b610f86) (w 0x10ec5bd87b915ca 0x155c3cb87b50f7a 0x2b82383c3ef11f6 0x45c207875916da))) (q (q (w 0x23ec38387bb07de 0x12a423f850295cb 0xb1c1ec869d119e 0xe2418e8aeb0f82) (w 0x1eec03b83c11606 0x1a761b38a8a8783 0x122c16386a50ad5 0x1a743e284d70f82)) (q (w 0x231c46286e7164a 0xbfc2d683c10f86 0x1c1c1f781170986 0xf0657287b911f6) (w 0x1a3459284410729 0xd9c16388c515e2 0x155c3cb87b5072b 0x1cb43e0870707de)))) (q (q (q (w 0x1ee41a288fb0782 0x7f42b743c195ca 0xf045b545ad8b16 0x2a5c4a743c1822e) (w 0x2bc457c8549088a 0xd9c288869d072a 0x1a3446386e70d66 0x2dac352c8c5164a)) (q (w 0x2b943dc83c10f86 0x1ed43de87cb0e0e 0x23ec2ab859b0f2e 0xf0658a83ef022e) (w 0x3ec3bc80bb16a5 0xd9c578847901e2 0x1acc08b85e30f8a 0x1c1e3e5843b118e))) (q (q (w 0x3ec3bc80bf16a5 0xb1c527472d81e2 0x1cb423c494f8582 0x1c1c3dd836715e2) (w 0x45c5b588c70d66 0x1f045a683948e5b 0x14ec34e87c313e2 0x155c3cb87b50f7a)) (q (w 0x1a3446386e70f96 0x10d431387b9118a 0x1c1c3dd81170e5a 0x2dac26183c111f6) (w 0xfcc3364395822e 0x253c18b86930d02 0x155c3da87bd09ce 0x2dcc2378b68862f))))) (q (q (q (q (w 0xc5c3e185110d4a 0x1e5c3da87bd06ce 0x1b9c32d85570b36 0x2314592868d118e) (w 0x1ee43e584450882 0x45c39684350c4e 0xf0447d87070f76 0xc5e08b8b6b072a)) (q (w 0x3aa1cac669090d 0x3c407d87790186 0x45c2ef83168783 0xc5e59d856a822f) (w 0x19a624386190bd9 0xf64340c3070d29 0x3aa349c38f1542 0x108234ac041020e))) (q (q (w 0x257c49e83d90d02 0x1a7648386ac8d03 0x1a641ed8a870845 0x2314352c0f1164a) (w 0x1c1e3dc838f0d36 0x104415f83190831 0x11d41b086928e5b 0x231c46286b3164a)) (q (w 0x23ee16d84b88d27 0x1c1e1f78af30e0d 0x1cdc05f804101d5 0x3c407a80ff0ef2) (w 0x1d64209872c920f 0x45c3db87bf120e 0x1acc23a83611536 0x1f2c38387bb118e)))) (q (q (q (w 0xc4a383c3ef0f8e 0xfbc57043138046 0x1a9454d472d8eb2 0x1ee4352c38f118a) (w 0x241e1f787c71696 0x259c15f83190d59 0x1eec39684130822 0x45c3db87bf120e)) (q (w 0xab416844118e0e 0x842f986670cfa 0xf642108423001a 0x2444d742ad87b6) (w 0x199e0cc81808827 0xd0a33ec5a9057d 0x184431c4707829a 0x150c151463983ae))) (q (q (w 0x241e16d8b548e5b 0xc564ba867f0629 0x15742b1820f0b09 0x3c458880ea8cff) (w 0x42c01380d8929f 0x3661fb893e804f 0x1ee425482c116a9 0x26be0338268927f)) (q (w 0x10941c480af07d2 0x9c42de83070dda 0x2dd415085030f66 0x143c28885410f86) (w 0x11e41b8836d15a6 0x231c4ce86650d66 0x123456085dd0d36 0x1ef45a089070f82))))))) (q (q (q (q (w 0x45c3db87970f6a 0x1f2c2f187c50822 0x10463dd87c70bbe 0x8423c836d0629) (w 0x1acc18384230832 0x2a844ce83f307e2 0x1ef45608693118e 0xe3c08b87b70f6a)) (q (w 0x1de455c8736862b 0x1a4e58880fb0206 0x178c3e284e70629 0x250218ac5df0f96) (w 0x2a8414483070832 0x1f0c4558511118e 0x1f1408b87b7062a 0xe3c2ef87cb0bc6))) (q (q (w 0x11e4057894e862b 0x231c4ce86b30846 0xd8408b87b71582 0x10443dc838f062a) (w 0x33a18ac7c70f76 0x2cb423c441186c2 0x1edc1ad88c70d66 0xc7c34e4419822e)) (q (w 0xc7c34984188ddb 0x178c3e281170f6e 0x250458883c08833 0x231c13c82890f66) (w 0x1edc3e188ab0a22 0xf063e587c5022e 0xf0434984110831 0x1edc2f185df062a)))) (q (q (w 0x114c2184315822e 0x10841c488cc8783 0x40423b86b3127a 0xc1c18d88b50eb2) (w 0x1edc3df82db1286 0xb4220cc3ef022e 0x361ed83d9001a 0x2d52156c38f0559)) (q (w 0x106448342d185aa 0xfaa20cc1170f6e 0x23361f784031632 0x10641b08941967a) (w 0x1f2408b87b705b6 0x4a7c7bb062a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(6,6937391252185562137352696987500616),(19,56825896802486888877424785),(26,100949106390483070995275783),(59,8966176081197418266670),(64,1139545412208287850),(75,16308994235),(103,51683221176352),(104,423388948615282714),(105,826976288808761382545797021775),(108,12617996332616565317657),(139,95663820496942),(140,14905419600110310195234),(156,10846928735012546469894),(157,10847144907794660253702),(163,8486331036855292018862),(175,109413823348873),(186,2028384577127457100133599765872650),(187,10994736881380184383498),(193,76473192018134937227346074),(195,12322934004626561294410),(196,1117027414004367539),(203,113811266068646),(226,13577348635934796931113),(249,1378164161762459699),(250,282280554242613596177798856738),(252,101167352160406),(267,623995230898868875571689275438),(291,136351858475181),(292,136351858475160),(293,175925014822929),(302,423370803921633306),(303,927837191085932688),(305,129207314825423),(342,31608786491257227466326270552290127688827178336290),(344,14794739153262386675778),(357,127008761258150),(359,12027664488512367419398),(360,118761685901513),(361,6775131975356348764950071230414920),(367,1693481561117065304),(393,2028463814962558657141726528421931),(394,9187568515481000968238),(395,16376553698),(403,76473524203656097062863002),(417,2028448957264014187371642338213922),(419,37783211930971210739318816),(426,66528238878808),(456,3468402265405585227805),(457,972895730301067417),(458,282282369181081207639739269186),(469,827009236169686802115452338255),(473,28413003748232164083499022),(479,133605831123122),(480,8412701696994047139994),(485,109962371203209),(486,1135043461982863572),(520,114905274089504),(521,14497276117),(524,4766938250143729828813607145267246),(549,2515266406971510306941989988876316),(553,1026942225773822109),(557,1135043461982617789),(577,194620672491619),(578,194621209362531),(579,194621209395299),(581,15705358563),(582,16242229475),(583,16242262243),(617,13282160193960348811304),(618,13282196222757367775272),(625,1040450275608510671),(626,1117024664621220008),(643,8670987641972487217325),(645,1062978719843696715),(651,120960977625290),(653,1135041812513849524),(656,101167351947414),(657,2515288693821595292415957181939756),(658,13429788193594314162220),(659,1139544311555596466),(660,1085496717980836042),(664,594280738511622310112944390190),(665,1135039063399416012),(666,1080994218401956012),(667,1135037413930401964),(668,1135039063399170220),(690,14631485535),(691,8412692695292820635790),(704,13724918087124272185396),(705,13724936101522781667380),(706,13724936103172250435636),(710,1139544311555875029),(713,136355079839911),(714,1135043461982617785),(715,1135043461982617780),(716,1117027414004408500),(723,74962256293719262832951494),(724,14430150809),(726,1121529911972421813),(733,503678055072470576502503163324879822626862),(747,12349530267),(750,3539038),(755,1751936541212622854),(756,284758551601656718154589921306),(757,1769950939722104838),(758,14315123789751604543522),(759,963869287847886934),(760,1823994135250550790),(761,1842008533760032774),(762,15089887040847405711394),(763,1080949679992578107),(764,3449143),(765,3023169),(766,2842939),(767,3547451),(768,309517654286876930768894509116),(769,3186959),(771,3514641),(772,175929444130848),(774,3350811),(775,11437801076492970868758),(776,14499591230488700059682),(777,14647165183078376472610),(778,14794739135668052885538),(779,14499591248083033849922),(780,3187043),(781,12617998506),(782,3186983),(784,3350823),(785,3186987),(786,4103505916690493054526937070523963172245274690),(787,1094495670428696791),(789,3350827),(790,2213825487468602064910),(793,2482270),(795,3547439),(796,2271877479334687806636249575604240),(799,8707921672962785788108),(801,1094500067938238664),(804,3547447),(805,3383611),(806,423371354281492506),(809,3416379),(810,1558314196654440474),(812,117657341517870),(818,3547457),(819,130304611565739),(820,282282369181081190045405478946),(821,3187015),(822,14647165200672710262850),(823,3318087),(824,264949393987766175309473579014),(825,15052993570294320398402),(826,3318099),(828,1080983767806247005),(829,14942313105852063088706),(830,1026938926232305817),(831,921139219441970303187357958226),(832,8377150211929862170608689406992466),(833,3247018814125625311254),(834,247615514018881117783834509318),(837,3246987288378746650656),(838,3514703),(840,34760417766588171598618703),(841,113811130794017),(842,113809990828177),(843,423388948413775904),(844,3514715),(845,68725584363552),(846,9298240006267967594698),(847,2028466291749516060052333485178886),(850,4243174525901812203607),(851,594280738511622300217339592750),(852,3394610785512663023642),(853,175925820129309),(854,14765744330),(855,14765744203),(856,175933739204640),(860,20106703344301110340738612848971055138),(861,126457998663854),(863,1135011022027186332),(866,128655545450667),(867,3121511),(868,1053945129088696474),(869,1053958323832242350),(870,2941275),(872,6937420966373282454330931436748870),(875,3383659),(876,3416427),(877,3481963),(882,2629726),(885,8560329705974331457736),(886,9298240006267967594703),(887,34156139369259239916372048),(888,128657021952174),(889,3416435),(890,3449203),(897,4612194984015461744688),(899,16617053857906804222948496783695994914),(900,1657386792527724561),(901,8634058125577939419334),(905,594281947437459929245023813678),(906,21476384800),(908,103366643826845),(909,123617277192007761833295906),(910,2028456387322359838346025126608906),(911,423386197420032025),(913,508966138500857936),(914,6308626464),(915,1598814153882025990),(916,423382350740144142),(917,571993285587279193149851394094),(918,1441214010212622368),(919,544992735422447648),(1088,1094495120471548102),(1089,13429788191944845393964),(1090,95667176218673),(1091,1504246261309063238),(1092,1504264403250921542),(1093,68916704768359992030445718),(1094,113813011112078),(1095,1116971880479072305),(1096,127006881423399),(1097,3383655),(1098,118761685926041),(1099,1117019161626460249),(1100,51681073430560),(1101,1117024659184681049),(1102,103366643826839),(1103,932357836364963985),(1104,29058531360),(1105,14497276114),(1106,87971266150423),(1107,134156726853683),(1108,3449209),(1109,594281947437459927045866225710),(1110,3088753),(1111,66528238960734),(1112,1094503917638443206),(1113,16308961463),(1114,1026940026482163865),(1115,3383599),(1116,28413151358217948825387030),(1117,3088737),(1118,36574175471425634928164889),(1119,4464634535077439209504),(1120,1711471770639171676),(1121,11142315338119512449038),(1122,3506270),(1123,3383390),(1124,3088478),(1125,4464580488581160943638),(1126,7932991760086959071278),(1127,3481959),(1128,120960976576539),(1129,2891870),(1130,51682952740896),(1131,1914086473058533414),(1132,3088743),(1133,29058629664),(1134,563013731404709948),(1135,1080990364070625361),(1136,12617998514),(1137,8486326530506415726742),(1138,51680737902614),(1139,1026937277300465809),(1140,1058466873409683663),(1141,1310862),(1142,8121122903),(1143,1630361895557636173),(1144,10738704526),(1145,1693419988130340967),(1146,1094495670428688586),(1147,6308724768),(1148,27649245216),(1149,1044962122311327951),(1150,114852565067372739238002739),(1151,14765744338),(1152,8043712770668483002454),(1153,118209782169742),(1154,1035945575932575886),(1155,127008090284239),(1156,1058448728514674830),(1157,11142297321521979711530),(1158,1094478076094898346),(1159,1035927981598785678),(1160,1035941725963935914),(1161,175930249535536),(1162,76171182131347190535807180),(1163,1085496717980950733),(1164,118211527385238),(1165,8892366596800853450951),(1166,1445688469694529562),(1167,7490080713748104462364),(1168,1044962122311065775),(1169,1139547611231568050),(1170,3121505),(1171,118208238665881),(1172,6420187598263966941230),(1173,720660613042978870),(1174,113811198836890),(1175,819733752497750062),(1176,10738704534),(1177,3514721),(1178,2892097),(1179,1445707163607105568),(1180,3481935),(1181,2744623),(1182,3383643),(1183,886430356542526835446803775534),(1184,532374065140796367239828340782),(1185,1040449725382910154),(1186,3440734),(1187,1139531116141191322),(1188,981863339888590894),(1189,3481903),(1190,1445681871819423758),(1191,4908925025725678202854993308647470),(1192,117659421892654),(1193,15369715807),(1194,138553095848031),(1195,3383607),(1196,544999332492312608),(1197,247725470517559318),(1198,3449175),(1199,3383639),(1200,118761685926067),(1201,423364756406321166),(1202,1040432131183337622),(1203,1139536064883155144),(1204,1116992769119412278),(1205,1117010367546597430),(1206,2892119),(1207,3416445),(1208,1121496924475826326),(1209,113811266068650),(1210,14315123807345938333762),(1211,1135006073687965820),(1212,103366643802285),(1213,10738679961),(1214,12550668441),(1215,133606032556210),(1216,16309330098),(1217,3468402265405652336672),(1218,120409073827982),(1219,117660227199034),(1220,120411020517526),(1221,113811198787734),(1222,1139547611231699122),(1223,1094504467595583658),(1224,14698152086),(1225,1121521666105204940),(1226,3383631),(1227,2892111),(1228,2271899778577775247328590166507581),(1229,28413151322184753759911950),(1230,3416411),(1231,1094503917571162290),(1232,1085494517078286505),(1233,1040432130981970062),(1234,138548934582331),(1235,1089973374874959933),(1236,1135002774078464046),(1237,13208413754460270542886),(1238,16309330130),(1239,103366643630231),(1240,2271889873848535090615370251567138),(1241,102816686727318),(1242,102816686727321),(1243,3481969),(1244,1117010367009726510),(1245,129206173802669),(1246,131955691233424),(1247,211690075354963982),(1248,120406858686539),(1249,128657491894475),(1250,3383667),(1251,86321998798998),(1252,118208037339289),(1253,1053962723422486682),(1254,8634062630274930524303),(1255,103366643867802),(1256,8043424487515303108640),(1257,563013731270230048),(1258,7600761188637802913887),(1259,8486484158686758821927),(1260,3800277003004343885838),(1261,103366643761203),(1262,1855549574514270296),(1263,1418700410659332184),(1264,102816753819802),(1265,27649343520),(1266,1445688469694595098),(1267,4243016879569929216026),(1268,25841073528846),(1269,7896008197750183870522),(1270,1121523315976511686),(1271,247607957051759260403119505414),(1273,206723823378548),(1274,837748151007264784),(1275,206716307144729),(1276,102816283836477),(1277,11142315338119445266446),(1278,119308287082633),(1279,37781108790450133814878222),(1280,13651153631026661179442),(1281,128655344148651),(1282,1135028616293875868),(1283,133054732320863),(1284,113261912252470),(1285,136353267253343),(1286,138552290541663),(1287,120960977617083),(1288,14631419999),(1289,8892357580805304344780),(1290,11585073224686030372890),(1291,11142297321521912561678),(1292,14020088512500852293692),(1293,1062978719844098255),(1294,1396200556410101798),(1295,13208332681418425950255),(1296,14362984543),(1297,129206979223647),(1298,1657386792259018769),(1299,1693419987928932440),(1300,1058448728581857422),(1301,13651108582383788974135),(1302,9335079442422691348680),(1303,14698561738),(1304,120410953302203),(1305,14161281178),(1306,534850550051423518200377278608),(1307,270246217567698966),(1308,32644945174212514352021530),(1309,103915594293390),(1310,96218677321870),(1311,11585073225236054728730),(1312,13355929156954310008879),(1313,13355960682153647882282),(1314,1950091627960090666),(1315,119859250454586),(1316,10402652218),(1317,126458467762271),(1318,128657491050591),(1320,136349844701274),(1321,131953073455153),(1322,131951059410991),(1323,170435509936150),(1324,14020088508102268911676),(1325,120960977658010),(1326,1035946125889749142),(1327,1094495120404332698),(1328,13577366650333239574576),(1329,3449191),(1330,1040449725315760270),(1331,1026942225639637192),(1332,114363102478511),(1333,120410617782426),(1334,14698070158),(1335,1080963428250878096),(1336,1116994424494465176),(1337,102815746965555),(1338,1914089222441615402),(1339,113813011087535),(1340,126456253759655),(1341,1035928531555958934),(1342,1035928531287408790),(1343,126456119541920),(1344,16616688732438838669006218255830958086),(1345,10738581527),(1346,1094477526070542490),(1347,10737639447),(1348,4612231017759880208416),(1350,119311374598343),(1351,12987016786332369551377),(1352,1094495120471548054),(1353,1094498968963555482),(1354,1058466322915647686),(1356,563016481593081944),(1357,51683221241888),(1358,8560329705972183711912),(1359,3948026620722459328591),(1360,68725584314442),(1361,118761685434451),(1362,127007620407462),(1363,1099011915513651410),(1364,15237960916088417607750),(1365,175930249314333),(1366,120409141239986),(1367,8670992143371883397274),(1368,13356005721448725102666),(1369,563001634427633696),(1370,508963937866612768),(1371,15237433987234829779014),(1372,10537279630),(1373,1040449725517127830),(1374,118761685827667),(1375,9335146991469098057834),(1376,3407966),(1377,113647919158111533760446510),(1378,1139539913509396685),(1379,1139539913509298381),(1380,114363102445713),(1381,114363102011463),(1382,84122707042446),(1383,127008090284233),(1384,120407261945998),(1386,1099011914909311159),(1387,175930249486368),(1388,12282183822),(1389,14429667470),(1390,14698602638),(1391,120407060521102),(1392,51683221241881),(1393,1657386792527913033),(1395,113812004118673),(1396,175929444081696),(1397,1094504467595583690),(1398,95667175669793),(1399,3473502),(1400,508958441114107983),(1402,13208413754460270772294),(1403,1657386792527921231),(1404,12987070829527831322704),(1405,1085494518957400233),(1406,12986931214640310984736),(1407,118761685459027),(1408,121502343823392),(1410,563001636373659677),(1411,423371354281426970),(1412,3121246),(1413,563013732344250460),(1414,123315045737121698873409602),(1415,1139528365146578990),(1416,932340789974253601),(1417,118761685926071),(1419,10335993889),(1421,1666456664415027250),(1422,12766097210211606159434),(1423,120960977658013),(1424,1044962122311065769),(1425,133605831172274),(1426,3514711),(1427,14429716634),(1428,1094498968695120082),(1429,21475328025),(1431,116010826260658),(1432,74961333870937287085834423),(1433,8486466158589753508040),(1434,118211594469559),(1435,1589837196700745816),(1436,1657386792527716400),(1439,4612231017211466858588),(1440,118209177305121),(1441,1121521666105114777),(1442,76171477315282266889027794),(1443,114905274089560),(1444,3724368744495445259213762556098501381221564482),(1447,20771621603098842353784598783855181856),(1448,20771621603098540122329695126561505312),(1450,14497276102),(1451,102816619479190),(1452,8966203116541158547657),(1453,118761685459015),(1454,623996742166823858302160109778),(1455,12322848430735546228806),(1457,846851935645522180025751257095),(1459,8296332500252484433236495423520791),(1463,120960977617053),(1464,175930249535520),(1466,1441220604195110944),(1467,515044718053547159299254501512),(1468,522480785271013458),(1470,37782400265222567294795808),(1471,7545947725658798511526516850327592),(1472,1026942225304133832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564807,get4 s2564807 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564807 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0426285750b41 0x27c646387050f8a 0x100c168867d0eb1 0x2b1c5a0847707de) (w 0x1edc3df89f10f96 0x2314499848d022e 0xc543e4894f0f8e 0x2d042088418929f)) (q (w 0x14a618d85288833 0x100c16887590cfa 0x10642468a9b07de 0x1efc3dd894f1682) (w 0xc543e481170f6e 0xc544a087c88833 0xc7c4a1836105b6 0x19f608b87b70832))) (q (q (w 0x6024a0c3a511d1 0x140c28681991462 0x106433e848d063e 0x11da20cc1170f6e) (w 0xe3c34086b30d26 0x23a233ec1170f6e 0xd1a28bc31f0a2e 0x1f2c2ba8b111352)) (q (w 0xb5c28b896708a6 0x1eec18f835906b6 0x1edc3e387bf0cfa 0xd1e5a387b9022e) (w 0x2aa433ec7051585 0xb0406586ed0866 0x145c1ac81810ba2 0x14340cc87b90f8e)))) (q (q (q (w 0x1bba340c31f0a06 0xd842a687c5098a 0xc7c281850f0d02 0x1f0424686a50f76) (w 0x10643dc89b9068e 0x1f243e381170f6e 0x24c55d4347862a 0xc6415f8145072e)) (q (w 0x1efc483894305fe 0x24f458e441982ae 0x51433e82b91662 0x1cac17f85a7064a) (w 0x1f0c3df89071286 0x130447d8157119a 0x1a063dd87c905b6 0x1a962a882fb0b4d))) (q (q (w 0x130435284190d01 0x10663df82db11f6 0x45c3db86931535 0x1a9645d84768d03) (w 0x1064340c9b90d01 0x123c18a81170f6e 0xb3a20cc7c7068e 0x12ac30b800f0cee)) (q (w 0x13141b8836d0aee 0x1ef43e286a70a62 0x298c3e081170f6a 0x289c3e24531928a) (w 0x1bbe3e088c70e0a 0x1acc23a867d0a61 0x185c33b4531918e 0x1f14262893e8e57))))) (q (q (q (q (w 0xfbc4a28a630f82 0x15d457f855c927f 0x1d6449f85e10f96 0xf3c29883ef0806) (w 0x1bba298c9450dea 0x231c29889b90cfa 0x1f0c20c87c10902 0x1f1c18a87c9068e)) (q (w 0x73c0e985f4862b 0x133409784aa868f 0x14c6183835a8833 0x1da33ec2d500ed) (w 0x190e3df82d70c86 0x3ec5888ab90ef1 0x11dc49fc1170f6e 0x1f1423a83750e6e))) (q (q (w 0x1c045bf494f91a6 0x53c0c685f50daa 0x26a610885450a92 0x27c633d86ff0b01) (w 0x1692518c31f042d 0x3c454148919122 0x8441b689f0949f 0x2a824d4c5c31352)) (q (w 0x22c426e80770712 0xc1c18d87bb0c86 0x85e3e582171462 0x231c37387171351) (w 0x85c3e185111156 0x155c3cb87b50f7a 0xfc41f984a30f8a 0x1f243e589070f72)))) (q (q (q (w 0x85e08b87b707de 0x190e10883b713e1 0x15aa4d4c3a71625 0x190c2e145898b12) (w 0x19f41f346438b92 0x1edc3dc83e7874e 0x253c1f78315022e 0xc7c55087ba8cfb)) (q (w 0xb041e88359060e 0x14f436084870952 0xd841b686430cf6 0xfcc27387b50f7a) (w 0x20c0534a3187e2 0x4c07d877900e6 0x2a2e081873701e2 0xafc18383791665))) (q (q (w 0x1dc1c483a11542 0x40c39b87bf1516 0x1da1bcc1170f6e 0xde43dd83a91516) (w 0x1c5c5318a3108f2 0x1f142ab88c7128a 0x45c3db87c107de 0x1de1fb8759079e)) (q (w 0xde61d480cb0865 0x85c46980770cf9 0x1de18a894f0f96 0x1bf4264818d0c29) (w 0xdb42c085450a92 0x170c32183b70422 0x22ac373871715c6 0x1dc3e18511118e)))))) (q (q (q (q (q (w 0x1ef43e582170f82 0xc542ab87970f6a 0x1f242ef894f0f8a 0x85e1d3889480ef) (w 0x166c4dc84030eb2 0xc544a7807707de 0x19f62b988c080ef 0x284a455c31b06b1)) (q (w 0xe9c1f4437786ee 0x1f242f180769183 0x253e45086bc80ef 0x2543d888910459) (w 0x224616d8abb00f6 0x105615982b90829 0x284e2e4850f0aa9 0x1edc34983ef1535))) (q (q (w 0x7a43074693822e 0xfa42b8807b011a 0x11dc2018759074e 0x1acc4a285f90916) (w 0x1edc48383e7118e 0x171a1f3cb41022e 0x166c340460f84f2 0x28c6103826e8d03)) (q (w 0xc5434983e70d01 0x23242d2407780ee 0x257c49e82ac862b 0x15ba156c4770d66) (w 0xc4a1f3c2690cfa 0x1b644db84f315c6 0x12045608aef0e26 0x144408b87b50f7a)))) (q (q (q (w 0x11ea189c7c30f8a 0x135c47d467d87ea 0xfb41ab842c89af 0x1a0616d88cc885b) (w 0x11243bc8435163d 0x1dc3e5843b0f76 0x1c4e21a85168d27 0x232608b87b700ee)) (q (w 0x135e26b86810f91 0x10ba340c7050b45 0xfd45a74a8b873e 0x231c3598375151e) (w 0x1ef43e283130a22 0x13e2189c7c30f6a 0x22941ed417382e6 0x1cdc5928041020e))) (q (q (w 0x45c3db8313118a 0x1eca189c7bb017e 0x15840f486cb1512 0x1f242ba8681138a) (w 0x1a4c3dc83130bc6 0x10c418f842f0712 0x1edc3dd8435017e 0x11243bc87c7022e)) (q (w 0x1dc21d8441088a 0x1bcc2dd43138f96 0x1f0c2408ac10db2 0x1de405f8431063e) (w 0x10ec3dd84350892 0x16ee08b87b700ee 0x26e42f18b510f89 0x16ec189846d07ea))))) (q (q (q (q (w 0xc7c3e186930f72 0x1ef43e380bf0862 0x11243bc84350f6a 0x1dc3e5843b0f76) (w 0x2dba189c1170f6e 0x1eec3bc83130752 0x10d43e5843b0892 0xeec448431380ee)) (q (w 0x1af432487bf0ace 0xb6c3e486b71152 0x221413882a08b77 0x13ec2ae85730bb6) (w 0xafc17f88fb08fe 0x24455d83890776 0x241c1ae831b0082 0x1dc21a87bf1286))) (q (q (w 0x1edc16d87c70626 0x1a42714681822e 0x106c082892889c7 0xbe42dd8041137a) (w 0x271434085df120e 0x1f1435e86b30cca 0x1ee403b843d0ef2 0xc4c3dd81170f6e)) (q (w 0xd8456487368b77 0x1f142dd847b151e 0x45c3db87b905b6 0x1a062ef85a68b77) (w 0x123c25c890705fe 0xb6c18987bf0b76 0x17843dc81170f6e 0x19455d45bb8626)))) (q (q (q (w 0x1ee42dd869380da 0x1f222ddc1170f6e 0x1f0418985df144e 0x1b2e3e288c70e0a) (w 0x1b2a3d9c5df0f91 0x16ee18985bb0bc2 0xb6c2ef88cd0f91 0x11b41ff86248d97)) (q (w 0x1f1446386e70f66 0x139c36587c10bc2 0x10dc2dc87b50f7a 0x45c3db80770f76) (w 0x2b3c26b868088db 0x135e1f787bf05b6 0x120418986a70f65 0x2af433f46818f82))) (q (q (w 0xb3c00784ab098a 0x25d433d866b0dfe 0x1f1434082c105ce 0xc4c2dc87b50f7a) (w 0x1ee403b84370872 0x1bcc24083ef022e 0x1f044a28a631582 0x1f0c24784d70bc2)) (q (w 0x1edc3dc85bb08da 0x1eec3e38313022e 0x12e417f85a688db 0x16ee59b847a89af) (w 0x3233fc5df0625 0x1cda340c9750cd6 0x2a3c1ec83611596 0x23143598b2508f6))))))) (q (q (q (q (q (q (w 0x1edc2f087c5118e 0x11b41c78313022e 0x1a02365c7bb0f8e 0x1acc592847b06e2) (w 0x1ef43e288c7118a 0x26e2340c1170f6a 0x11b41e786cb0cfe 0x1dc21a894088db)) (q (w 0x51233fc1170f6e 0x55c1d28abb012a 0x19fc24788fb0982 0x45c3db846d05b6) (w 0x1b2e464846c8cff 0x23fa37fc2d713d9 0x11b403b84350712 0x12e42bb82de8e6f))) (q (q (w 0xf6419782c10d02 0x1acc3828b2508f6 0x17843e488c7118a 0xc4c03b87370bbe) (w 0x123c33f87b90946 0x19fc58787c70d96 0x1bbc3e442df8626 0xb7c18985df0bc2)) (q (w 0x1b2e19f82be8cff 0x1bbe08b87130f6d 0x120435382c11199 0x1f244dc86ef0f86) (w 0x11b43e385df0bc2 0x19fc16f87c10626 0x1cb42d242df80ee 0x24cc454865b08f6)))) (q (q (q (w 0x11b64628945118e 0x17843e285df0f92 0x1edc16d88cd0626 0xc4c2ef87c9022e) (w 0x122404083168cff 0x14f427846a789ce 0x25d430c84850b4a 0x22a436c847b06e2)) (q (w 0x2514560841f1266 0x1a9c3e18681118a 0x128c33f87b91372 0x45c3db87b50f7a) (w 0x10dc21c82df0aae 0x177c3e480770f76 0x45e18985e10f8a 0xa7c29ec2110b41))) (q (q (w 0x23e40e781d30bea 0x251446388a90cb6 0x10dc21c83ff0ce6 0x1f042628315098a) (w 0x17843e487c5022e 0x1ed43de87bb0bbe 0x45e18980770f2e 0x10d4189c3a911fd)) (q (w 0x1de08b82df00ee 0x39a08bc38f07b5 0xe3c1ec42df8176 0x2bb449f80768cff) (w 0x15d44ac407780ee 0x1a9e10382688d03 0x2772377c08f01d1 0xc6c247472d918e))))) (q (q (q (q (w 0x1cde15985a706b2 0x22023cbc50f1615 0xc1c0c347b385aa 0x1ef604480ec8f6f) (w 0x13ca3dfc04101d9 0x2cc21147c182ca 0x1f1622485c88f87 0x1f2e08080830eb5)) (q (w 0xc24187869f07b5 0xb2418384330faa 0x257c1a6834b0586 0x1e6423d86b3132a) (w 0x2c0421748858fae 0x17843f2869b0faa 0xfdc44283670fbe 0x24404187d30eb6))) (q (q (w 0x1043e88a0900d2 0x1f2c03d802f01ca 0x224613587cc910b 0x10ec5be48c984e2) (w 0x9dc46d86bc919b 0x1f9410789d29253 0x18f41c785df03e6 0x225415887d312d6)) (q (w 0x108c1948389075a 0x192c49e8259084a 0xbac1f787d70f9e 0x1f920f9c0b313c6) (w 0x1f2c49842b18bc2 0xbae07880fb0ef6 0xeb61508b751191 0x41431ec0bb12f5)))) (q (q (q (w 0x23260b281ac8f97 0xeb63328637075a 0x177249fc4690bb9 0x71c3924941875a) (w 0x26f617584611373 0xa824eec2771131 0x11a42ee866501f6 0xbac34d4a2784ee)) (q (w 0x17842f1896b0fca 0x1f3451381c90fbe 0x31c062877b0faa 0x1dea513c3cf0176) (w 0x2a5e0838a89960a 0x1f94175888501d2 0xf3c2f085e312d6 0x2aa602087d108d2))) (q (q (w 0x9c413b81651121 0x199431b82a1035a 0x1dec1fb847b0d7a 0x3a408481070eb6) (w 0x11a4175888506ce 0x289c55487df0392 0x1ce401780410fa2 0x11244c14885937a)) (q (w 0xbac46a48918516 0x25aa4dec46906d2 0xa2c3bd4a278bbe 0x1d6c33287cb0542) (w 0x75417583f7127e 0x1f944b485e30fbe 0x24bc1e789bd144e 0x22143d8803f0e72)))))) (q (q (q (q (q (w 0x9e413487cc910b 0x31c4a0493f84e2 0x71c017869b0faa 0x3a405d877a9283) (w 0x10ca4b4c0f101f2 0x26f61d283ed06ae 0x250422f87d5018e 0x684024804712d2)) (q (w 0x250644287d30122 0x2a5c07480bb1511 0x1ce40208a0905d6 0x22143e980911282) (w 0xd9c4a7847a9283 0x28260e487d11412 0x253e0e4894f151d 0xfa41f682f312cd))) (q (q (w 0x1f5406383a5085a 0x10439c894f08be 0x17843ef82eb1412 0x2443ec89410fca) (w 0x1ce2216c8850fa6 0x1f5422f80f11372 0xfa403680e9074a 0x22143e9809107de)) (q (w 0x1af423c4941885a 0x1f940e48367075a 0x1f8c2f185df0fbe 0x1d6c3bd8403087a) (w 0x10408481070fa2 0x1f54078845f1282 0xfa403683a501d2 0x244017842d07de)))) (q (q (q (w 0x1d6a1d6c8850fa6 0xb044cd442d8116 0x1dec3ea83ed087a 0xbc05d80c700da) (w 0x25a4497836908c6 0x1ce444287d30122 0x25061d687b1007e 0xfb41f782c10765)) (q (w 0x9ba1d9c46307d2 0x1f743e6894f82fe 0xd2c211830d0166 0x11e43598995127a) (w 0x234a49ec463087a 0x234e1d6892f08c6 0x266e3f185df0fc9 0x11ec23c84030876))) (q (q (w 0x1dec3e5875b11a6 0x1bc1d287d5127a 0x25a44a083b30712 0x24bc017846306d2) (w 0x1ec4048803f0e72 0xeb644287d3075a 0x221621d893716e9 0x1f8c4b584030859)) (q (w 0x234e244850c885b 0x6e2497c6e51225 0x1ec449bc25b02ca 0x9dc07888da8f63) (w 0x3b4083877b0f9a 0x24f639c83ad00ca 0x11e420184491335 0x15043e2494188f6))))) (q (q (q (q (w 0x178c2ef87df0fca 0x41c3bd87cd04ee 0x1ce41d6806501da 0x1f8a390c93d0e42) (w 0x250423b87210806 0x10f4062893d0d7a 0x3c406387d508be 0x41c3bd81090eb6)) (q (w 0x1ce41d6806501da 0xfdc1f487d28e43 0x117c21e839107de 0x31403687d50f9a) (w 0x1dec084875b018e 0xeb403280ed020e 0x1f8a390c7210e72 0x31c3ea47c58bc6))) (q (q (w 0x17fc3d8493d88be 0xe4435e81bf038e 0x11e21c8c27708ee 0x9dc1c881f31252) (w 0x4343ea87cd087a 0x2ec06380c50ef6 0x1c8402480af075a 0x1261d688eb127a)) (q (w 0x12405d80f70ef5 0x2443e940498e42 0x23fc3ea41f388c2 0x1a421a843b0723) (w 0x1c861d6804901de 0x3ac078807b1172 0x2443e983f708c2 0x12407780830eb6)))) (q (q (q (w 0x10f41c847b1875a 0x41c23b877b086a 0xdd44af87390d66 0x17843ef868307ba) (w 0x11841fb87b10fca 0x1a4048875b0fa6 0x3c4077807b0106 0xd74160804901d6)) (q (w 0x183c3e64391875a 0x1242b783e70ae6 0x1ec6024893e87cf 0x14442ba87c50fbd) (w 0x1f743d885c90b8e 0xe3c1af87d5063e 0x1f8434183db0582 0x1f4c4af896f07ce))) (q (q (w 0x24439086b30d6a 0x1ec23d806900ce 0x12407580f101de 0xf9e1c88361075a) (w 0x2443ad83f70fa5 0x3bc1f386b58106 0x3ba1f3c3ad0092 0x7ce1d6804903e6)) (q (w 0x123c1c7831f0fa9 0xd7c2b784b90fc2 0xb0426185730fb6 0xf6c2d285a3117a) (w 0x1f4c4af88a90d06 0x24435986b70eb6 0x11ec041806900ce 0x17843f1842d0fbe)))))))) (q (q (q (q (q (q (q (w 0xd841f387e50bbe 0x3c4077807b0722 0x7cc1d6804901d6 0xf9e1b388d48723) (w 0x3ac07885e10fbe 0x1ad41c887d103e6 0xe461d6804901de 0xe443f287211535)) (q (w 0x3ac07880ef0d6a 0x1260f983ad0092 0x2a6a0f9c5fb14c1 0x100c34b43918806) (w 0x7040e185ec885b 0x1a5e139829e8bf7 0x1ad60e081c30231 0x9ba390c31b113d))) (q (q (w 0x15723d8c26b042a 0x10f435447c58aea 0xf141dd856a913f 0x22f60bf826a9173) (w 0x6e245cc4891171 0x20c077492983b6 0x280c0de493d818e 0x4fc25d493f8376)) (q (w 0x25a6022835c9283 0x266e28283390641 0x10c0dd4a038a1a 0x724262872e9413) (w 0x169446c84ac8e5f 0x522513c4c511b3 0x162c2b64a8982ae 0x4fc0db4a8f83fa)))) (q (q (q (w 0xd5c1a98304952f 0x259c22884330646 0xb5c15f4305885e 0x10ba554c94708a3) (w 0xf0c2174ab992ce 0xdec1ac4abd857e 0x130c09488ca86f7 0x6f2465c4b90982)) (q (w 0x18dc0d64ac38252 0x9dc48e82a09597 0x6ec0de81bf02ca 0x85414c491d81e2) (w 0x10c41de8b80959f 0x2b961788ad38866 0x524576c11b0309 0xd72579c93f121e))) (q (q (w 0xd724e1ca771386 0x2b74508488b9116 0x2642580ca2115ff 0x28845088b038122) (w 0x2c461d28a5c961f 0x27ba58ac3a30ae1 0x103c5054b198316 0x118c40a810d13aa)) (q (w 0x114c21749d588c2 0x2ae45068a0713aa 0xbcc231881b1422 0x38c1d283ed07d2) (w 0x2054580803f01c2 0x2c3c508846108c6 0x281e1798abc93ab 0x282e1f683e914d6))))) (q (q (q (q (w 0x2441f68a0707d1 0x27541d1881b14d6 0x118423188151422 0x281e0638a1093ab) (w 0x2dd2506ca6b1579 0x27520f9c1d503e6 0x50c11a49d5940e 0x2af60228ad8940f)) (q (w 0x9a43f54b0193aa 0x13e258ec27104f2 0xc1c2e388310ab2 0x10cc21a816502fe) (w 0x1b5c4b78a0f04de 0x7c432d865d0fd6 0x28de58e8a37053e 0x2bcc20182d71195))) (q (q (w 0xc7c1348837091e 0x10cc21785d50bbe 0x3c451b88391572 0x2c043e9807b01d6) (w 0x1d8c0348067105a 0x275402280ef0106 0x274a2eac461106a 0x173421a8839163a)) (q (w 0x17542b7842f0ae6 0x3bc230806700d2 0x275402280eb01e2 0x31c4ea804515ba) (w 0x289c0f088428bab 0x16cc0508a51021a 0x1ac48781b90466 0xfb416086931496)))) (q (q (q (w 0x4a403683e907de 0x3143f680ed123a 0x118441480bb0f0a 0x3bc057845f0baa) (w 0x2dda465c9d5008a 0x93408682b90242 0x16cc050815f0836 0x28520afc233027a)) (q (w 0x2944422884313be 0x13fc4c985710aaa 0x2bcc544831b0a02 0x5940d9815f0faa) (w 0x2bc076891d1196 0x292c03580c50fda 0xd4405d87850d26 0xfa41f783ed05aa))) (q (q (w 0x114077883d00da 0x117c2ea882913aa 0xdfc421415f88c2 0x29a4076810d144e) (w 0x57c53b89010582 0x1b41f483ef0176 0x20a44ea804501de 0x29442ea845f08c2)) (q (w 0x15142628a508367 0x15344db89931086 0x140c328850f067e 0x20f4422848d142a) (w 0xd8406287ed015e 0xf142d585968ca3 0x474328856f157e 0x1f54579814909ce)))))) (q (q (q (q (q (w 0xb6c53480c5008a 0x1946036806b14ee 0x8cc2d980a10365 0x232c09481650ca2) (w 0x1b43c283e9123a 0x2bc07680bb00d6 0x11407780c50fda 0x57c53b89011052)) (q (w 0x275422f85d508c2 0x6ce2b8884482bf 0x1754414809102bd 0x3a20afc46108be) (w 0x159450880910d26 0x13040ab81448bab 0x1c9c24341458972 0x5bc0b6800503e2))) (q (q (w 0x6bc1168229095e 0x22dc4ab88930356 0x194609982a30cb6 0x22c44a806d01cd) (w 0x4043a187650082 0x24407647278206 0xf8c3df48cb93a2 0x232c08187270e86)) (q (w 0x232c080876487c7 0x1b41f647278116 0x28441f1872701d2 0xf8e2ea8a4b0aca) (w 0x15940af809514f9 0xf8c3ea45d58baa 0xa821f1c45f0baa 0x19422eac27701ee)))) (q (q (q (w 0x13e2328c1c701fa 0x199c281472788fe 0x2443b146678a1a 0x5940b789ea8f7f) (w 0x20c432d88b7035a 0x10cc0e3831f0546 0x24403486590e82 0x10401784610202)) (q (w 0x2c3c1f180e500ce 0x39404187be81cb 0x11543c140e588c2 0x27fc316883904ee) (w 0x10bc18f883102de 0xf8a32cc1c70866 0xd6a072c0e51322 0x3aa3dfc35f15ca))) (q (q (w 0x3961f180e5018e 0x6aa1f1c2db0289 0x1b1c2e348cb8392 0x15bc23f8573095e) (w 0x279c42246c78ae2 0x17e41144901957e 0x21140f882590c9e 0x255422482810d8e)) (q (w 0x39405780f11202 0x57c22f87bb0266 0x17a424581b28c9f 0x1e143ea864f09ce) (w 0xfb4160845f0f76 0x1ac0368a4b14f6 0x31c3498a490176 0x39406f80af02be))))) (q (q (q (q (w 0x6ce0e5873a81bf 0x29ca2f4c50f0a11 0x1cac167464f82ca 0xcf41c34693854a) (w 0x1cae37985608d8f 0x1d0a480c6370355 0x117c3dd491d88be 0x26460f882288f77)) (q (w 0x213206fc0df15b5 0x23ee24d849d11f6 0x2aea3ddc15f0f75 0x222e16d8a651116) (w 0xf861dd83e10acd 0x211a2b3c45f1085 0x124c4f749d188be 0xb6c25f49d58556))) (q (q (w 0x279e231881a93bf 0x27ae17f82f507d5 0x2bfa4f7c2810f1d 0x27042b140df81be) (w 0x18bc36c86f309f2 0x2c42317c481142e 0x284406f80e501c6 0x28560cf85389383)) (q (w 0x2802317c16f0c5d 0x283250bc38903d2 0x28361f683e905b2 0xb641f54a27874a) (w 0x279c51389c0946f 0x37c07180e11422 0x9c431649c181ca 0x14242ed89e782ca)))) (q (q (q (w 0xc6c2968599067a 0xafc08e87bb0e6e 0x12244f584e5074a 0xfac26084bf0776) (w 0x128c16d8abb11f6 0x177c071802f01e2 0x17840af804114a6 0xcf607280df1382)) (q (w 0xafc1c38a9512a5 0xfb41dd89c10082 0x39406f80e307d6 0x2b1c1d3848c8b33) (w 0x1cbc52547379382 0x2a543dd856713a2 0xfbc39b85991232 0x38c07883ed07d6))) (q (q (w 0x39406f89c10bc2 0xfbc39745998bbe 0x3c41cd872f87d2 0x37c3dd80e501c6) (w 0x59456586ce8e6f 0x14b423f85090952 0x131439b82bf158e 0x1eec2b389d11496)) (q (w 0x294c2ef802f12a6 0xb042f0815f0082 0xcf42cc835705aa 0x3844de80df1382) (w 0x37c4e080e501c6 0x16661d3848e867b 0x169e16d8abb0b4e 0x39401780f113b1))))))) (q (q (q (q (q (q (w 0x2704020891d0f76 0x1bc397473781be 0x292c39b83ad14f6 0x1eec2b389d10b4e) (w 0x17842ef89bd12a6 0x38c07080f102be 0xcf406f89c101ca 0xb544de870a8acf)) (q (w 0xcf42b382b31232 0x39406f80e301c2 0x7c4317433d9382 0x38c07089bc8acf) (w 0x169e06f89c101ca 0xd5c333462f8e6e 0x814037848d07da 0x18bc1d68a7b0402))) (q (q (w 0x394071815f1496 0x1c2e06f85a71382 0xafc45585510bc9 0x12fc1dd89eb0b5e) (w 0x1c2c16d8abb120e 0x254c4e080e501c6 0x154619e85a701be 0xb6c55d85990981)) (q (w 0x291c0b789fe8b33 0x18bc1d68a7b0402 0x154452685991496 0x169c3dd891d12aa) (w 0x38c01780f102be 0x37c4e0804101ca 0x81453d433d867a 0x15460e38b74875b)))) (q (q (q (w 0x166613789e704d1 0x4a401780f1137d 0x24743dd80e5067a 0x26f406f89c10082) (w 0x37c07080e31382 0x57c4a840df81ca 0x17a42a4433d81be 0x20c44db8a230b4f)) (q (w 0x27fc0f9866102ca 0x37c07280f10aa2 0xdd4230833d0396 0x18be106834283e7) (w 0x1c2e063806901dd 0x1964397c06301b9 0x13405f8455004a 0x9c413b86070f06))) (q (q (w 0x5bc0d6862d0c6a 0x96078831f1062 0x13605f84550861 0x5bc4db85a71061) (w 0x1754316866102ca 0x94026878304ee 0x3c44c381f31072 0x37c2b28a2101ca)) (q (w 0xdd419e81cb08c2 0x6b4327822a83e7 0xa8c32d88b712ae 0x394078808f0fa6) (w 0x3bc03d833d0396 0x169e06f85650192 0x7ca327c06704dd 0x26fa0f9c4610b4e))))) (q (q (q (q (w 0x10cc03782370252 0x8043f545a781e2 0x6b4094816f046e 0x9c44e74737835e) (w 0x20e401282a10fd6 0x22dc32d86e714c2 0x169c18f88310e6e 0x38c07081cb01e2)) (q (w 0x38e0c18268804b 0xc1421a83ef08f9 0x20e4071806f085e 0x289453080110986) (w 0x181c49986e7009e 0x72c4168635116e 0x46230883106ea 0x123c21983570981))) (q (q (w 0x20bc1378a3100de 0x6b4094813302ca 0x72c2308011035e 0x10cc03785988023) (w 0x38407880111446 0x7cc0e580250fa6 0x28842b2833d06ea 0x37c230815f01ca)) (q (w 0x15240b285e88023 0x1bdc31b89b7035a 0x20d40f885630df2 0x10cc23f83890752) (w 0x15940af8a230cce 0x13e06f8987067a 0x159c4178aa90289 0xe7c1d48835091e)))) (q (q (q (w 0x196441887d3105a 0x22dc3738a611072 0x13c418816f035a 0x943e98011130e) (w 0x72c1ba81f301c2 0x288407280f102be 0x118419e80df0aca 0x961b085488023)) (q (w 0x288c284835b0a1e 0x5940b789b71062 0x9dc150862d0cc2 0x37c51080e501e2) (w 0x1efa027c33d0392 0x20b4070ca211446 0x38e06f85650192 0x7a445b88c904dd))) (q (q (w 0x724304895b0cb6 0x7ce0b2862c8307 0x1ec0c1808f0fa5 0x13c3f580c901de) (w 0x1d0402081070f06 0x288407280f10022 0x118419e80df0aca 0x3bc36289ae8023)) (q (w 0x324077864f0192 0xbc23080e302be 0x13e06f85650022 0x38e06f80c70ac9) (w 0x38606f80e10ac9 0x129c26184bd105d 0x13e42a5812908fe 0x22dc36b89b70356)))))) (q (q (q (q (q (w 0xd44151865b0cc2 0x20c40b780f106c2 0x4401780e301c2 0x7240278987105a) (w 0xc1c072833d08c2 0x2aa20c1c0df1442 0x10bc328882f073e 0x41c22a87630e82)) (q (w 0x9e43c18839020a 0x20043cf882d04ee 0xc1656c87d30582 0x640f5851513a9) (w 0x13d427c80070256 0x1b5c0d5825b04ae 0xa8432d88b70c96 0xd7456c87d3060a))) (q (q (w 0x3c43df83070306 0x5bc3cf85651442 0xbc07180e11062 0x13c4c3882d0022) (w 0x39419e84610392 0x19c118400781be 0x9ba027c2350023 0x1b14137418383e6)) (q (w 0x118441941f38192 0x15ba003c00701be 0x15cc41a823180d2 0x11244e9868100ce) (w 0x3bc3b187830806 0x3c40208109020e 0x178c41b85e11072 0x4ac0f585ec860b)))) (q (q (q (w 0x14643e983518bce 0x6ac12b84f515b2 0x22dc32586d7060e 0xc4019865b0f7e) (w 0x71c4ff8551005e 0x9e40b783050e82 0x20043cf882d01e2 0xc62f088391056)) (q (w 0x8ac0f481f304d1 0x1f4c151865b12ae 0x3c40778ad900f6 0x6b40b28a308067) (w 0x196c26088b7091e 0x27641518129105e 0x7ce0e387d313d2 0x7cc1008b1d0305))) (q (q (w 0x3c4019802f06ae 0x1bc42194183838e 0xc14145878283e7 0xc162f08839020e) (w 0x6b401780e10065 0x594151865b116e 0x9c413c87eb04d6 0x20e441680f102be)) (q (w 0xc143a081c70bc2 0x1184072856501c6 0xcf406f8a21000e 0x3860c181f28067) (w 0x57c0708a2306f1 0x1d042f08839067a 0x159400380e3060a 0x37c23080e51442))))) (q (q (q (q (w 0x288c1d4843281c3 0x3844c380311062 0xcf42b28a2101ca 0x38c06f8461000e) (w 0x286423589588063 0x25bc01888350aea 0x71c01982a10cba 0x20dc07183050e82)) (q (w 0x17842f184611072 0x1c19e80e501e2 0x6aa003c0df1442 0x9f412b40318252) (w 0xce4286403383d6 0xb1c1a640df8a0a 0x38e1b5854a81c3 0x1da072c6330361))) (q (q (w 0x40c3a6415f800e 0x7ce29585048307 0x9aa13ec3670695 0x285413543058192) (w 0x177219ec0df0a0a 0x11f613c846b948a 0x25ea25ec0c904dd 0xefc2ca4565818e)) (q (w 0x31407745678ada 0x8da2f4c0830b4f 0x284076460780d6 0x1a942d1462d912a) (w 0x18d603784328c67 0x12fa327c2cb05b9 0x1302328c30305ee 0x122425d46598912)))) (q (q (q (w 0x1b1610c82668d4b 0x6da37bc06d0add 0x130239bc15902a6 0xa5430d47bb8582) (w 0x14be29785049193 0x28ec135491982f6 0x84c362491d82f2 0xda41ba88208d8b)) (q (w 0x10ec21e879492a3 0xe56265839492a7 0x49a265c0890c59 0x100c3aa462d8fe2) (w 0x100c3b249558f26 0x10f43be495b908e 0x26f63618484930f 0xc341a449bf8bea))) (q (q (w 0x270605d8b268693 0x2c9a4e8c3a714b9 0x273456e49d9818a 0x27360bf80c9074a) (w 0x254c3c284491091 0x1ebc35c886a92a7 0x279e24a85750af2 0x27a63a985750e9d)) (q (w 0x1a7a4f5c4810fb5 0x280a4ffc30f0612 0x24e44444a0382fe 0x28560bf850c9423) (w 0xade15b849d0dd5 0x7ca510ca331395 0xae41c24a2382f6 0x28961b38478870b))))))))) (q (q (q (q (q (q (q (q (w 0x1ca2519c4c50a8d 0x6e2394c467061a 0xca43834a45805e 0x291e061842e8e0f) (w 0x2332391c5110e45 0xbcc45848cd800e 0x137c25d4a4985fe 0x5ec2728a9c9497)) (q (w 0x5740dd4a4d8236 0x6ba532c13f0976 0x1c042c14a739276 0x2aa618f835a94fb) (w 0x2bba563c1010e49 0x1dca46bc48111ae 0x1d8a565c3f507ee 0x181c3774ae58806))) (q (q (w 0x2b9441b4607811e 0xc344394ae59596 0x1d841fb881495e7 0x2c061fb876c95ff) (w 0x6ea587c48b0ae1 0x22320abc15d02ae 0x26ca192c2b3064a 0x7ec1344b1d811e)) (q (w 0x2c9e1638682963f 0x2cb621a842f12a5 0x105a59bc2f70029 0x45a20bc2b30572) (w 0x5ec494411788ca 0x34e23380d29253 0x275257cc46115f1 0x26b45a249d5822a)))) (q (q (q (w 0x27c624c89f09677 0x2242348c4670d21 0x31c510489181f6 0x2cf62348b629443) (w 0x1ae2442c45f1109 0x15dc4f346b9892a 0xab622f82ac93cf 0x19fa06cc46101b1)) (q (w 0x102c168467f88ca 0x9f6231827c85a3 0x2bc2205c4631449 0x119c54f4a2588c6) (w 0x10b6080842c953f 0x14d2578c0451385 0x165c2b64b418332 0x10d42174597877e))) (q (q (w 0x2d1e24084aa968b 0x1d4a09cc00f0271 0x1e025a5c82706d2 0x8ca5a6c73306d2) (w 0xb1c4354215842a 0x2ec3774b4f904e 0x2d4e036857096a3 0x2d860478205046d)) (q (w 0x2bc4192c32505c1 0x12ec16584e495e3 0x21ac262887e96c7 0x23c29086ee96cb) (w 0x2da604480e88a43 0x14e25b5c1810a09 0x21ea5b6c50501be 0x21c25b9c867098a))))) (q (q (q (q (w 0x49a5bbc863098a 0x193c2604b7b90ba 0x23c2eb898a8c9f 0x20d42ba883896fb) (w 0x2e0618684f896ff 0x186a593c369164d 0x5ec0db4b8382fe 0x15e0218056970b)) (q (w 0x15725c3c08d0465 0x15d44304b89871e 0x2e2e093885d10b2 0x49a5c6c49b024d) (w 0x62c0ba4b8f83ee 0x185432b40238046 0x195e2ba87e282eb 0x18d6065863504d1))) (q (q (w 0x10c25c8c3a30ad5 0xd1c3394b938186 0x2c362fa8b0c972b 0xfa41f682f314cd) (w 0x2db40ce850494cf 0x2e660498232972f 0x2e3a5cdc3891689 0x8d611982350282)) (q (w 0x28625cecb091431 0x281a492c477124a 0x7c41154b9f812a 0x1b1439b8b8c9743) (w 0x58400882348e6f 0x9a211ac1410976 0x253414e4ba38522 0x2e96378856e929b)))) (q (q (q (w 0xe4600383910eb9 0x3e607c80f50e61 0xd2a5d3c84d024d 0x13d25d4c1ad1276) (w 0x24042ee4bab860e 0x1f8c09988689203 0x282e1d18a0a975b 0xbd617a82ff1101)) (q (w 0xbc617882f91101 0xafc1e480670add 0x10bc5358a0b05ea 0x6c58c42f58746) (w 0x229a17fc1af0356 0x168411484ab0ae6 0x220645485f914c6 0x14ba453c1fd0a4d))) (q (q (w 0xf142ca452f82fa 0x155258cc56f078b 0x153c5cb4baf86fe 0x19c118454f8a0a) (w 0xb1c18688628463 0x25825cbc34d0696 0x484538496180de 0x2ec600388c694e3)) (q (w 0x742cb820b13a9 0x140f481c30382 0x8b411481ab0362 0x166c23f87d30266) (w 0x159c0a385969767 0x80c23e87ea828f 0x19245d9814703d2 0x166c00385dd0c6e)))))) (q (q (q (q (q (w 0x684277847f1072 0x51e24088350946 0x143c27485031061 0x8a2277c30708fe) (w 0x7a438885678c92 0x15fc2cb85a11767 0x121c36185f50416 0x22ba5dac47f0aae)) (q (w 0x1e7c4158bb516fe 0x178441c8007106e 0xe042b2863e915f 0x1c3cb8baf0aaa) (w 0x20c423f85e11072 0x1ae43728ad68703 0x1e5e1fd844508de 0x196c40a8361156d))) (q (q (w 0x13bc5558baf0aaa 0x42c58587830a1e 0x2b943cb838101e2 0x20dc3cf88010b3a) (w 0x130c2f08839000e 0x2ecc2d14381894a 0x17d4105857f0b2e 0x2a6441a84870d86)) (q (w 0x1f4c09988af0702 0x20dc23f879f1056 0x12962f08839000e 0x2cfa3cbc5bd11ed) (w 0x186433d84870662 0x2b5c23c85ed0232 0x231449985dd0cca 0x29fa457c3ff07f6)))) (q (q (q (w 0x2c3445748f781e2 0xfec1ff88f715ae 0x20dc3cf882b1002 0x17842ee86651072) (w 0x23dc54d4ab7800e 0x15d42434b3f800e 0x17b435c86190b3e 0x2ebc2bf8354975f)) (q (w 0x2adc59f84450882 0x1d0425289451152 0x6840e181c1038e 0x128c3cf882b1002) (w 0x178441c8007106e 0x2b543f544a5837e 0x168413c857316fe 0x251433288a9053e))) (q (q (w 0x178441c80070bba 0x2cfe11c8520956f 0x7a42b9856d16fd 0x192445482290b42) (w 0x1c2f085dd128a 0x2cfc0788ab6975f 0x5340938baf0fa6 0x20dc416814b099a)) (q (w 0x15fc3344b3f9446 0x2e0c3f546698aea 0x20e45d9c27104f2 0x63c3344bb58bc2) (w 0xa7a5dbc5c70b92 0x19944b78bb708de 0x20ac59f85dd1582 0x20e400388370f3e))))) (q (q (q (q (w 0x178425287b9176a 0x20cc572847f1062 0x2eee3328b2a9773 0x2cfc2d287630e22) (w 0x2cfe5da8837099a 0xe525dec4410cf5 0x111422085a51532 0x25144b788a9176e)) (q (w 0x20ac4008b3f1582 0x20e400388370f3e 0x178425287b9176a 0x20cc5dc847f1062) (w 0x111428f85c8872b 0x19a424386c10cf6 0x12961ff83fb0aea 0xa84252846f0b8d))) (q (q (w 0x1774332829c894b 0x20c40038bb50a3f 0x2dfa59fc3951066 0x16840b28271121a) (w 0x1f4c3f581ab053a 0x24bc4a586651152 0x2bbc2ee8945175e 0x13342f08839000e)) (q (w 0x20cc41b847f025a 0x4b659f87b9072a 0x40c3a083810b41 0x46433d8445115e) (w 0x129414282890cd2 0x2514332896f1152 0x20ac40085dd1582 0x178441c80070f3e)))) (q (q (q (w 0xffc1fd812d072a 0x1c6a1c0c8371066 0x129c2d0471b850a 0x59414481ab0cd2) (w 0x20041c0854f094a 0x20dc23f879f1056 0xe542f088391062 0x1994577894b025a)) (q (w 0x22a4560896f0bba 0x1ee44198007128a 0x19a41aa4381967e 0x19941c0829d0512) (w 0x1e7c415812d0bba 0x178441c8007106e 0x1792096c3951066 0x4b41c0c53b0b72))) (q (q (w 0x1296003851e872b 0x10dc210838d090d 0x1b8441486190cda 0x140c441831f0dbe) (w 0x143c2778191102a 0x151c1b8836d06ce 0x23144db86990a96 0x11fc415880115de)) (q (w 0x23aa1c6c0071062 0x40c3a084ef807e 0xe34252451f81e2 0x20dc09684c5072a) (w 0x19b65d8865a872b 0x2f4370c9af01d1 0x177428f88da9107 0x189423c48af800e))))))) (q (q (q (q (q (q (w 0xfec1ff867306da 0x72445787b8967f 0x17d25dbc12d072a 0x16942d08b3f0422) (w 0x25144db89331152 0x2ecc0038aef118a 0x20ac4008bb70536 0x20dc26288310f3e)) (q (w 0x7243dc81d3039e 0x186a096c12d072a 0xe560bf85050ba6 0x2cfe1fd83ff0cf5) (w 0x14145b6819f0c35 0x2b545bf4bb782fe 0xe543dc4bb98ae6 0x2efe4418782872b))) (q (q (w 0x17925e0c03f0371 0x8a43e94bc38a76 0xd6c0b28baa978b 0x16925d5c0430372) (w 0x152c1518bc788e6 0x26dc41b84c51793 0x22a42ee866515de 0x1c025e5c007128a)) (q (w 0x8442c18bcd868e 0xa7c2d285a107f6 0x23542898b3e979f 0x2cfe57789b70a8a) (w 0x7243dc851f179d 0x251433288a91796 0x12043cf882b0bba 0x16e441b84c5025a)))) (q (q (q (w 0x2efa5e5cbc3000e 0xa8c13880f101f6 0x244c3f58bbf853a 0x2f4e2f0883917a3) (w 0x96c0998a870459 0x1ee447b816f0fa6 0x9e414f80f10a3e 0x1c1c5d74a878946)) (q (w 0x16fc3e984f5019e 0x2adc1fd83ff0f2e 0x20ac40085a50b42 0x22a457786db0f3e) (w 0xa7c0c68ad7128a 0x178441c85dd0cca 0x10442aa4707800e 0x1046003850f0b82))) (q (q (w 0x33c1fd84450d71 0xacc599479791aa 0xda42aa88150a6e 0x13d4183879706c2) (w 0x184c31d81d70822 0x5e438384c3099a 0x9c40c6861b02ca 0x68428f8ad7053e)) (q (w 0x128c3cf882b1002 0x6fc57786db09ce 0x19242ff8a870fd6 0x20e400385dd0cca) (w 0x2eba0ebc8330bc2 0x16845dc87d30266 0x1c4a288a90bc2 0x1d8c078897c8c27))))) (q (q (q (q (w 0x2f1231dcb2b053e 0x594133890d03d2 0xa6c208814709ea 0x130c253863b04e2) (w 0x1fac0eb87b90c26 0x2bbc36d8837150e 0x2f4c0df85ff0c92 0x178441c85dd0cca)) (q (w 0x20d45e58833000e 0x4b623f812d0902 0x23aa0a3c01b02ed 0x19b45e841d7805e) (w 0x4b42ef8839094f 0x1c1e336829e8c27 0x7243dc8bb3115d 0x20e42f188330c26))) (q (q (w 0x1e5e418812d0bbe 0x9e45ba847114b1 0x1b9c53087170cb6 0x11142208672915f) (w 0xdb41db89f0921b 0x24340678b0b1536 0x2b8c14f8285068e 0x1444463865b0dce)) (q (w 0x20541b08baa93e3 0x1ee428f89f0950f 0x1e5c24086130392 0x166c3cf882b1002) (w 0x20cc2ef8839000e 0x2db2096c12d0bc6 0x51c0d7461382ca 0xffc57e41478356)))) (q (q (q (w 0x27c62228bbc8f2f 0x171c21d85651051 0x2bf60958228956f 0x3c4080897d0ec5) (w 0x2edc0e487b89667 0xffc2694bab9066 0x147c14f4baf8b42 0x7245dcc7b91767)) (q (w 0x9e42f18833177b 0x460088a06978b 0x9e45dc4bcb8286 0x2c2455b4bd38cda) (w 0x1c0788b2b0ec6 0x7042fd866915ae 0x2f1441b8bd30386 0x18643cf882b04f2))) (q (q (w 0x19b4253812d0906 0x1ee45da829e8cd3 0x2eac5998ad70bf6 0x20ac33686690fd6) (w 0x20c42dc847f0f3e 0x129c09684830c32 0x15d42bf89be8cd3 0x19a45d888ae937f)) (q (w 0x2d8c57681b6915f 0x20cc5de88ae956f 0x22be3f582790cda 0x121430c85fb1771) (w 0x1e7c41585750afe 0x24aa576c837025a 0x71c3a0810b03e2 0x17d2085c4490f06)))))) (q (q (q (q (q (w 0x12142cb86c30416 0x1ee40e1810b106a 0x7a412d80af1766 0x63c2ee847d0bfe) (w 0x20ac2e285c709d6 0x16e4096847f0f3e 0x244c57680070cd2 0x22bc2f18b2b0ec6)) (q (w 0x2c2433687eb04f2 0x46c11a410b800e 0x18ea11ac14316c6 0x11e2275c10b0cda) (w 0x20a22cbc40b150e 0x165c21a843b1726 0x186c0b284f5060e 0x7240ea87b90e82))) (q (q (w 0x2bbc36d8bd1037e 0x20cc3598b330a22 0x22be2f18bb1000e 0x9c414587830bca) (w 0x16e4336810b09d6 0x136c4a0492b8cd2 0x2bb60608b1e950f 0x186c0bc8a870bde)) (q (w 0x2c26096882f08fe 0x1c141aa86d5175d 0x70c46389bf0bea 0x14ec0038b090f72) (w 0x22bc41b84a71256 0xa1414582890f06 0x19b408584eb04e2 0x19a4096879f1056)))) (q (q (q (w 0x2d8c0b080108217 0x11fc008c9210286 0x177c2f0812d105e 0x13ae33682a2894f) (w 0x2c09d46698a3e 0x255c114822b115f 0x9cc0f5829f0cb6 0x188433481d3068e)) (q (w 0x1e7c41584830d86 0x6842f08833025a 0x20e425387d30a3e 0x26444de46218216) (w 0x2adc1398129068e 0x17e432d81bf053e 0x139c4a288c70e4a 0x147c25387d30c42))) (q (q (w 0x20bc23f879f1056 0x17844198007025a 0x1fac08588390bbe 0x1ee40e484a4894f) (w 0x20e42f08833094e 0x13441c646218216 0x188413a82730bea 0x1e7c41584830d86)) (q (w 0x1fac2ef8837025a 0x20cc25387b90392 0xe3608588390bc2 0x4a425d84c31791) (w 0x1b9c38286370356 0x5bc46385dd0cb6 0x129c3dc81c9071a 0x4b4417847f0fd6))))) (q (q (q (q (w 0x20dc2f08833000e 0xe3608588390bbe 0x129e5d8865b177d 0x7241ca4621871a) (w 0x20cc23f88310c42 0xe3408588390bc2 0x8ac30e88ae872b 0x1564392c5ed0452)) (q (w 0x73c5e785a10422 0x8a2457c1d30392 0x4a419583fb0c5e 0x12ec2cb84f511aa) (w 0x130c267853f0a86 0x2bbc32486db115e 0x1e7c41588010bba 0x73c1ca8b33000e))) (q (q (w 0x1c1435987d303a6 0x18ec138861b02ca 0x8d441b8bb10cb6 0x20b423f812d105e) (w 0x6fc0ea87410bbe 0x18840e487b9071a 0x42c41c85e11066 0x12ec0ab8b628217)) (q (w 0x55e1fd867a825b 0x1d8a11ac0bd04d5 0x3ec08087830c7a 0x2ec432d860901e2) (w 0xd6a1c6c6690f72 0x1d0402189a30a02 0xd9c40a836106ea 0x18860448a06872b)))) (q (q (q (w 0x2f12317c3a9141d 0x20e400385dd0cca 0x2f02334c38d0bbe 0x6fc33487eb02fe) (w 0x7543a081c90f72 0x3aa334c831071a 0x24ae05788af807e 0x4e425549bd81e2)) (q (w 0x2f0a09cc4c515ea 0xfc0dd49bf8cd2 0x4a45048814956f 0x42c57a84ab058a) (w 0x187409d4a09898a 0x2644139800b0bda 0x23943328649053e 0x2052005c1f10bba))) (q (q (w 0x7a45af856d0102 0x4a41fd82290ce6 0x12ec46a80cf0582 0x150c26783470972) (w 0xa7c5e782730986 0x199432489391152 0x20042ee8aef128a 0x2c41a85b9106e)) (q (w 0x14ec33480110fa6 0x1c3dc851f0946 0x73c0e481d3137e 0x4ee415879f071a) (w 0xfec199c3330a45 0x2bdc20588d50a47 0x6ec021881506ce 0x233c2558a090252)))))))) (q (q (q (q (q (q (w 0x231c57786b30dce 0x6fc085882b1002 0x16e40ea8741039e 0x1ee44df851f000e) (w 0x20dc262838d0392 0x148c23c461d8cd2 0x24cc50485a50a8a 0x198c44988a9136e)) (q (w 0x200432d865f0cc2 0x20ba291c4c51056 0x4ee09d861d8c3a 0x2054339832b04f9) (w 0xbc02183fb07fe 0xd1c0dd88d5019e 0x1f4c1398143072a 0x20ac400800b053e))) (q (q (w 0x74c0e781bf0f3e 0x1ee428f81d50e82 0x1994251838d0392 0x20d457789390bba) (w 0xb3a1cac8370912 0xe5430e42cf86ce 0x20c433480070276 0x20bc291863a8277)) (q (w 0x17bc40a813f06ce 0x9c414a82910086 0x5fc30d81b70372 0x1c28f813b0fd6) (w 0x19a441b89bf0b72 0x7243dc81cf037e 0x20c41c681d50e82 0x130402182dc8277)))) (q (q (q (w 0x8a1cac1bb0596 0x2ac4279828504f2 0x2bbc32d86db177a 0x1c41c85111762) (w 0x42c3cf882b0bbe 0x4ec1c681d30392 0x2cfa1c0c3810047 0x3c30f866f059e)) (q (w 0x2bd450481390956 0x1c577851f119e 0x6fc085882b1002 0x4ec0ea874103a6) (w 0x4441784c5044a 0x14ec1c681c90f72 0x236a09cc023106e 0x13cc51c86dd137a))) (q (q (w 0x9e401f81b902ca 0x1ee40df810b0a22 0xe340ea87410392 0x14fc27942cf8276) (w 0xa7c1148bcf04a2 0x192436d88a90016 0x2bbc4a2851f0cca 0x4a416780070bba)) (q (w 0x1e7c415882f072a 0x74c0e781bf0216 0x7543a081c90f72 0x4e43e98837071a) (w 0x2cfa005c13b0046 0xd1c08c867306da 0x168413982cf8aee 0x22a414f8a09179e))))) (q (q (q (q (w 0x251428f8665119e 0xe0400385dd15de 0x20ac400800b098a 0x74c0e781bf0f3e) (w 0x7543a081c90f72 0x8c41b813b071a 0x148e21e80ce8017 0x13cc3c188290a82)) (q (w 0x9a40b280c10196 0x8a413881e90c36 0x199432486db0c76 0x4ec08585dd15de) (w 0x2c3f581390fa6 0x7543a083950252 0x1ee428f8007037e 0xb3a005c38d0392))) (q (q (w 0x28245e785a10af2 0x251433288cf1152 0x20ac40085dd15de 0x74c0e781bf0f3e) (w 0x131409d81d50e82 0x8c41b800b105e 0x1ee41c0851f000e 0x55a005c38d0392)) (q (w 0x4642cb88d511de 0x9cc29f8543099e 0x20ac400829f179e 0x73c0df810b0f3e) (w 0x20dc0ea874103a6 0x2c24785570046 0x7243dc851f09ce 0x1b6c2ee8665071a)))) (q (q (q (w 0x24cc4a288a915de 0x4ec1c08007118a 0x14fc3e0861a8273 0x20ac31d8bcf04e2) (w 0x8c41b810b0f3e 0x139c005848f0aae 0x1ee428f81390fd6 0x1774332838d0392)) (q (w 0x25144548aef0db6 0x2e1c080070276 0xa2c13480c10f05 0x1b6c279402384e2) (w 0x4e6003892e8217 0x2c41985e11072 0x1c1a09dc4a70fd6 0x18f43c1415784f2))) (q (q (w 0x1d8c14f80f101f6 0x9e4167c66d1656 0x20cc2f088390fd6 0x81c01143818016) (w 0xb3c1c085e11072 0x1042011c00b1066 0x231c38285bd13e6 0x53c08c438d800e)) (q (w 0x1c1458589f10b42 0xd54463838d07fe 0x2dfc16782850512 0x6fc1c08b330046) (w 0x1e7c41588010276 0x20dc2f08839000e 0x2e00588330bc6 0x8e0a1808f16ad)))))) (q (q (q (w 0x292a09dc0c504dd 0xe0624482cf827e 0xe36288810b15dd 0x262a1cac1bf1225) (w 0xd845344411815e 0x147e5d88716894f 0xb7a2bbc5110b8a 0x13b421242df8106)) (q (w 0x4a411444ed8b92 0x18761b68b948b2f 0x187e0b28129036d 0x161231dc43d0f85) (w 0x1c2ee45858762 0x1986003864c8bbb 0x7c43264669815e 0x196c3258a3e8c9b))) (q (q (w 0x9fe13f85ec8cdf 0x1b1e44686c706b5 0xd4236ec1c91565 0xd460b3816d0262) (w 0x2292235c16f08d5 0x16142b14741805e 0x186438084830abe 0x157a2c2c5ed0bea)) (w 0x1b0408c84830af2 0x907 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741068806),(3,95),(5,1753174),(6,6937391252185562137352696987500616),(8,9150666051479267631279),(17,127006143865007),(18,1657439569421631536),(19,56825896802486888877424785),(24,1360178899908419626),(25,11585118260682304167978),(26,100949106390483070995275783),(36,1490998),(38,139102919409821),(39,12349530278),(43,62871780364736984255660168),(59,11677712430),(64,1139545412208287850),(75,16308994235),(103,51683221176352),(104,423388948615282714),(105,100949254004974105169363023),(108,1540278906819895321),(111,129207784546474),(112,100949106390486919353589774),(113,13577312602188029493265),(114,423364206314962958),(124,83572547657757),(133,1914089222441812010),(139,12618090910408166268950),(140,14905419600110310195234),(150,74962256293718159898493070),(156,8389091376),(157,12550815914),(162,1040455772025569454),(163,747805852612901954708832616486),(171,8389091360),(175,1425454),(185,13355924648406880313355),(186,11695686131284848214050),(187,10994736881380184383498),(193,131951059927073),(195,12322934004626561294410),(196,1117027414004367539),(203,113811266068646),(217,6862837375892594237487),(226,13577348635934796931113),(235,1310735),(249,1085496717980573866),(250,282280554242613596177798856738),(252,101167352160406),(266,851281496925184150),(267,133605160050841),(280,16376553623),(282,103366643761309),(291,136351858475181),(292,136351858475160),(293,175925014822929),(302,423370803921633306),(303,927837191085932688),(305,129207314825423),(318,1504264403250921486),(319,960671695881713977011655163933),(342,156547503123609431374476603121202731696160),(344,132503365976118),(347,1040457423172321486),(357,127008761258150),(359,1121523315976298665),(360,136903627759817),(361,6775131975356348764950071230414920),(367,87971467567246),(373,12214255649),(376,1094495120404390089),(378,8966167083895043580058),(383,411077715929231053555777641852316439298054),(386,120409141239978),(393,16309256411),(394,66527433572440),(395,16376553698),(402,70730646931632093518160014),(403,76473524203656097062863002),(409,2515288693821595332952751874785324),(414,76171182131347188388020378),(417,2028448957264014187371642338213922),(419,15089945614031377539106),(420,100949253964441708053258310),(424,2028404386284037923464322595741730),(426,66528238878808),(443,1085492868750647503),(444,133605361270971),(445,1085481323207401670),(448,9187573052624927580329),(450,959381633421082768),(454,4612194984015730294826),(456,6862873409089941487648),(457,972895730301067417),(458,175933739737147),(469,827009236169686802115452338255),(470,1094501165570572438),(473,64987511112381206024683534),(479,133605831123122),(480,8412701696994047139994),(482,1135043461982658745),(485,109962371203209),(486,1135043461982863572),(496,8412692696942356586638),(497,8523413693780991590574),(499,508958440845598752),(517,1585329197416046624),(520,113811198754843),(521,14497276117),(522,136354006221005),(523,119311374590104),(524,13208413748962376736809),(534,544987238132842521),(549,2515266406971510306941989988876316),(552,8523422699330979070151),(553,1026942225773822109),(557,1135043461982617789),(565,3948026603128125538351),(566,544997683627753504),(574,563001634427650090),(577,549957784193497929607120731413282958934050),(578,194621209362531),(579,194621209395299),(581,15705358563),(582,16242229475),(583,16242262243),(594,491568),(595,113813010899025),(606,120409074057386),(613,7933045809333962743950),(617,13282160193960348811304),(618,13282196222757367775272),(619,74962256293719262833090758),(625,1040450275608486039),(626,1117024664621220008),(629,393248),(630,63145347823023719496319548222385512474),(631,11745362065),(643,8670987641972487217325),(645,1062978719843696715),(651,129207382008015),(653,1135041812513849524),(655,381),(656,12349530272),(657,423388398120861725),(658,13429788193594314162220),(659,1139544311555596466),(660,1085496717980852429),(663,1139539913509134509),(664,114363101986891),(665,1135039063399416012),(666,1080994218401956012),(667,1135037413930401964),(668,1135039063399170220),(670,1693419987324608565),(679,1135036313881682090),(680,11806479189566281744401),(690,14698152089),(691,238047958810662),(699,563013732679901244),(704,13724918087124272185396),(705,13724936101522781667380),(706,4125806661722910743014263376384913609589063714),(708,1121529913046376658),(710,1139544311555875029),(713,136355079839911),(714,1135043461982617785),(715,170435509936178),(716,56523849801454888566390798),(723,12550586510),(724,14430150809),(726,1121529911972421813),(733,36574286156393677350109216),(746,1441184319573041169),(747,12349530267),(750,432),(755,1751936541212622854),(756,12550611086),(757,1769950939722104838),(758,14315123789751604543522),(759,963869287847886934),(760,1823994135250550790),(761,1842008533760032774),(762,15089887040847405711394),(763,1080949679992578107),(764,3449143),(765,14315123789751940145186),(766,2842939),(767,3547451),(768,309517654286876930768894509116),(769,3186959),(771,12282282144),(772,175929444130848),(774,3350811),(775,1711436585662906427),(776,14499591230488700059682),(777,9298240006267967209515),(778,14794739135668052885538),(779,14499591248083033849922),(780,3187043),(781,12617998506),(782,2292159898610926742703633380810786),(783,96768767647783),(784,1040432681274695833),(785,3186987),(786,4103505916690493054526937070523963172245274690),(787,1094495670428696791),(789,3350827),(790,837768498281513018),(791,133605428519099),(793,4464634535077707710496),(794,120410080772283),(795,3547439),(796,2271877479334687806636249575604240),(797,12765570287405265018909),(798,10738704537),(799,8707921672962785788108),(801,517249969341432039186687935647780430217282),(804,3547447),(805,3383611),(806,4243174508307478405146),(807,1040455773099507878),(808,127007083249801),(809,3416379),(810,1558314196654440474),(811,9150404784419448447030),(812,1094503917571063974),(816,32989308665882),(818,3547457),(819,1058470170803519662),(820,85216178167858),(821,3187015),(822,321),(823,11843327642267988451354),(824,264949393987766175309473579014),(825,15052993570294320398402),(826,3318099),(828,1080983767806247005),(829,14942313105852063088706),(830,12987052815129321799712),(831,12618090910408166268998),(832,4612231017210124402720),(833,3247018814125625311254),(834,247615514018881117783834509318),(837,3246987288378746650656),(838,3514703),(840,4243215057748501389391),(841,247614002861602096447494873094),(842,113809990828177),(843,175925820301344),(844,3514715),(845,68725584363552),(846,9298240006267967594698),(847,2028466291749516060052333485178886),(850,1094503917638443174),(851,133603280773274),(852,3394610785512663023642),(853,175925820129309),(854,14765744330),(855,14765744203),(856,175933739204640),(858,14905419600110645796898),(860,2454431560583041301546289728946210),(861,126457998663854),(863,1135011022027186332),(866,102816753819818),(867,8855432564711244300430),(868,1053945129088696474),(869,1067478470241165512),(870,2941275),(872,6937420966373282454330931436748870),(875,3383659),(876,3416427),(877,3481963),(878,4612194976866287083552),(880,103366643679386),(882,2629726),(885,8560329705974331457736),(886,9298240006267967594703),(887,12282232986),(888,128657021952174),(889,3416435),(890,3449203),(891,134156727500955),(895,1121523315976560841),(897,4612194984015461744688),(899,491552),(900,1657386792527724561),(901,14698569870),(905,129207314800733),(906,21476384800),(908,103366643826845),(909,15089999657227509891106),(910,2028456387322359838346025126608906),(911,423386197420032025),(912,1058459725644292241),(913,4612194984016132948048),(914,51509653890049695051188111275354030114),(915,1630427866859126826),(916,481935193277063182),(917,1878064824006098994),(918,544997684231782488),(919,8117517755318208249996),(923,8375664084311025746090),(928,87971265175567),(971,12987052815128784871456),(984,102816485294234),(985,8966104026902922125513),(987,12323339334091656585295),(989,127008760971335),(990,100616052613262),(991,8412701699742960402574),(994,13651153631026661310546),(997,1286297),(1088,127248408177052279909048358),(1089,103366643679389),(1090,4612095889977903546400),(1091,1504246261309063238),(1092,1504264403250921542),(1093,8523422700980246069390),(1094,113813011112078),(1095,1116971880479072305),(1096,563001636373790749),(1097,3383655),(1098,118761685926041),(1099,1117019161626460249),(1100,51681073430560),(1101,1117024659184681049),(1102,103366643826839),(1103,3357703783264471457818),(1104,29058531360),(1105,14497276114),(1107,1139544311555645621),(1108,3449209),(1109,1058460275534569670),(1110,3088753),(1111,96218006110353),(1112,1094503917638443206),(1113,16308961463),(1114,1026940026482163865),(1115,3383599),(1116,1094503917571219669),(1117,3088737),(1118,1058449279075868826),(1119,4464634535077439209504),(1120,133605160050838),(1121,11142315338119512449038),(1122,3506270),(1123,3383390),(1124,139100771688618),(1125,1360149213027319846),(1126,4612095894375950057504),(1127,3481959),(1128,120960976576539),(1129,1094503917571096746),(1130,51682952740896),(1131,4243233078744483151910),(1132,4464580496829713006630),(1133,29058629664),(1134,563013731404709948),(1135,1080990364070625361),(1136,12617998514),(1137,8486326530506415726742),(1138,51680737902614),(1139,1026937277300465809),(1140,1058466873409683663),(1141,1310862),(1142,8121122903),(1143,1630361895557636173),(1144,10738704526),(1145,1693419988130340967),(1146,1094495670428688586),(1147,126456119541793),(1148,27649245216),(1149,125908511481958),(1150,114852565067372739238002739),(1151,14765744338),(1152,423364756406353958),(1153,118209782169742),(1154,1035945575932575886),(1155,127008090284239),(1156,1058448728514674830),(1157,11142297321521979711530),(1158,15053106169082238533698),(1159,1035927981598785678),(1160,1035941725963935914),(1161,175930249535536),(1162,76171182131347190535807180),(1163,1085496717980950733),(1164,1139539913509036205),(1165,8892366596800853450951),(1166,842269349196808334),(1167,7490080713748104462364),(1168,1044962122311065775),(1169,1139547611231568050),(1170,309521584070562937158926565408),(1171,118208238665881),(1172,1085496714558021774),(1173,96218006036507),(1174,113811198836890),(1176,10738704534),(1177,3514721),(1178,2892097),(1179,94907170881870340119027738),(1180,3481935),(1181,2744623),(1182,14698094734),(1183,1053944579131490446),(1184,1044962122311000233),(1185,1040449725382910154),(1186,3440734),(1187,1139531116141191322),(1188,981863339888590894),(1189,3481903),(1190,270242369075724302),(1191,1058448728716075162),(1192,131955220422673),(1193,138553096110173),(1194,1116978479696125980),(1195,3383607),(1196,544999332492312608),(1197,1117012564556595289),(1198,3449175),(1199,3383639),(1200,14497276083),(1201,423364756406321166),(1202,1040432131183337622),(1203,1139536064883155144),(1204,114363102445743),(1205,1117010367546597430),(1206,2892119),(1207,3416445),(1208,1121496924475826326),(1209,113811266068650),(1210,14315123807345938333762),(1211,1135006073687965820),(1212,103366643802285),(1213,10738679961),(1214,12550668441),(1215,133606032556210),(1216,16309330098),(1217,3468402265405652336672),(1218,120409073827982),(1219,837755298839748666),(1220,120411020517526),(1221,113811198787734),(1222,1139547611231699122),(1223,1094504467595583658),(1224,1396179110363324454),(1225,1121521666105204940),(1226,3383631),(1227,2892111),(1228,2271899778577775247328590166507581),(1229,8670987648019868508330),(1230,3416411),(1231,1094503917571162290),(1232,1085494517078286505),(1233,1040432130981970062),(1234,138548934582331),(1235,1089973374874959933),(1236,133605160050871),(1237,13208413754460270542886),(1238,16309330130),(1239,103366643630231),(1240,2271889873848535090615370251567138),(1241,102816686727318),(1242,102816686727321),(1243,3481969),(1244,51680200884241),(1245,129206173802669),(1248,14429716637),(1249,8634058125027579388046),(1250,3383667),(1251,86321998798998),(1252,118208037339289),(1253,1053962723422486682),(1254,986406528444915883),(1255,103366643867802),(1256,1094501167718318230),(1257,563013731270230048),(1258,3652689537967054733318),(1259,8486484158686758821927),(1260,14429937824),(1261,103366643761203),(1262,423370803787333661),(1263,1044962121573064870),(1264,102816753819802),(1265,27649343520),(1266,1445688469694595098),(1267,5111736709112615321188628100038700),(1268,9298248963432396005392),(1269,8486321992267675230262),(1270,1121523315976511686),(1271,8855139785649448001595),(1272,14942425704639981224002),(1274,837748151007264784),(1275,206716307144729),(1276,102816283836477),(1277,11142315338119445266446),(1278,119308287082633),(1279,2028466291749516073564784185065478),(1280,13651153631026661179442),(1281,8670987648019868377263),(1282,1135028616293875868),(1283,1040432681274695830),(1285,8966144560948835467414),(1286,69823878784448976383066262),(1287,120960977617083),(1288,1914091969341636678),(1289,940907276197746886020248076348),(1290,1058470170803527855),(1291,13651540972481123655795),(1292,14020088512500852293692),(1293,1062978719844098255),(1294,1396200556410101798),(1295,13208332681418425950255),(1296,128657558978720),(1297,1085496717980590253),(1298,62128581705807),(1299,8523422703179806228630),(1300,1058448728581857422),(1301,13651108582383788974135),(1302,9335079442422691348680),(1303,14698561738),(1304,133603213525146),(1305,13577348635934797389872),(1306,534850550051423518200377278608),(1307,1040450275608436886),(1309,103915594293390),(1310,96218677321870),(1311,11585073225236054728730),(1312,13355929156954310008879),(1313,13355960682153647882282),(1314,96768768688143),(1315,990912328639144093),(1316,1094503917571219657),(1318,5030631863957386563715866889134251),(1319,9529729047),(1320,136349844701274),(1321,131953073455153),(1322,131951059410991),(1323,170435509936150),(1324,14020088508102268911676),(1325,120960977658010),(1326,1035946125889749142),(1327,1094495120404332698),(1328,13577366650333239574576),(1329,3449191),(1330,1040455770481959054),(1331,8412710711340798935190),(1332,114363102478511),(1333,120410617782426),(1334,14698070158),(1335,1080963428250878096),(1336,136351858401432),(1337,1508732266602610702),(1338,1914089222441615402),(1339,113813011087535),(1340,126456253759655),(1341,1035928531555958934),(1342,15053101674829869383732),(1343,126456119541920),(1344,16616688732438838669006218255830958086),(1345,10738581527),(1346,1094477526070542490),(1347,1085494518957334697),(1348,128108541165735),(1349,120960977641626),(1350,119311374598343),(1351,1121529913046163637),(1352,1094495120471548054),(1353,1094498968963555482),(1354,1058466322915647686),(1355,1040428282691272873),(1356,563016481593081944),(1357,51683221241888),(1358,8560329705972183711912),(1359,481935743771099215),(1360,68725584314442),(1361,118761685434451),(1362,127007620407462),(1363,1099011915513651410),(1364,1058466322915647630),(1365,175930249314333),(1366,120409141239986),(1367,8670992143371883397274),(1368,13356005721448725102666),(1369,563001634427633696),(1370,508963937866612768),(1371,96768768655505),(1372,9335079442422691332250),(1373,1040449725517127830),(1374,113811735830682),(1375,9335146991469098057834),(1376,3407966),(1377,96218677100583),(1378,1139539913509396685),(1379,6308626457),(1380,114363102445713),(1381,136349643120727),(1382,84122707042446),(1383,1135011021960085660),(1384,120407261945998),(1385,8412701700842472407194),(1386,1099011914909311159),(1387,175930249486368),(1388,12282183822),(1389,14429667470),(1390,14698602638),(1391,120407060521102),(1392,51683221241881),(1393,1657386792527913033),(1394,136353804386393),(1395,113812004118673),(1396,175929444081696),(1397,1094504467595583690),(1398,103366643851421),(1399,3473502),(1400,70730646931632093517963406),(1401,9298212923638247186507),(1402,13208413754460270772294),(1403,1657386792527921231),(1404,1585335794150318160),(1405,1085494518957400233),(1406,1396146124410445865),(1407,963883580156223566),(1408,1053925882802675799),(1409,14698602656),(1410,563001636373659677),(1411,423371354281426970),(1413,563013732344250460),(1414,20771215905381913087085431165752246306),(1415,1094503367748239538),(1416,1035948325248549014),(1417,118761685926071),(1418,1094498968963571890),(1419,10335993889),(1420,76171477315276218501111986),(1421,1666456664415027250),(1422,12550865079),(1424,1044962122311065769),(1425,133605831172274),(1426,3514711),(1427,31133086873890274567962641),(1428,1094498968695120082),(1429,21475328025),(1430,1135022565288525917),(1431,116010826260658),(1432,74961333870937287085834423),(1434,118211594469559),(1435,109412682432649),(1436,1657386792527716400),(1437,9298276039463033012434),(1438,103375480398456633684475911),(1440,1080994218401956011),(1441,1121521666105114777),(1442,120410617364573),(1443,13208386729564038815782),(1444,3724368744495445259213762556098501381221564482),(1445,1135020365459718225),(1446,927827294809628700),(1447,9298194954321929101383),(1448,12282232989),(1449,133605830836379),(1450,14497276102),(1451,102816619479190),(1452,8966203116541158547657),(1453,118761685459015),(1454,623996742166823858302160109778),(1455,12322848430735546228806),(1456,16308953254),(1457,9150666051479267508390),(1458,9298276032309361516649),(1459,8296332500252484433236495423520791),(1460,100616052621465),(1461,8707921672960638042284),(1462,9298240006267967209642),(1463,120960977617053),(1464,175930249535520),(1465,9150675058121249792105),(1466,1441220604195110944),(1467,9150639029324163661929),(1468,522480785271013458),(1469,1116991675178483832),(1470,113811803005103),(1472,13355924648408021327914),(1473,129205234262191),(1474,1058442681200779430),(1475,968375087236792473),(1476,13651113095330339184727),(1477,76171477310752275358351477),(1478,124806650757288),(1479,8412557571359201657000),(1480,1099011914909573335),(1483,6774904233074746505169469876854798),(1484,118209849516210),(1485,120406858768467),(1486,4612231017210527318076),(1487,1040449723772100783),(1488,1396179110363324438),(1489,1139513522210095258),(1490,9003105611335123484846),(1491,1035926881885814886),(1492,232756908816962640674497576974),(1494,9150620988537844391975),(1496,413),(1499,9298240006267967332527),(1501,29058629657),(1507,1693419987324772385),(1509,127005942538415),(1510,13761780040724289822754)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564807 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc360c07b162d 0x185c35184048f3f 0x64c0ce8508880b 0x185e0b78256833b) (w 0x158a351c0071565 0x58459047b98902 0x1b9637286088f83 0x16842d283b70b05)) (q (w 0x2b0436c84f88f87 0xc3452047d38902 0x24be09e804e914b 0x26f63c885750f29) (w 0x1f524dfc38f1401 0x10ec42349f38d36 0x16fc2d14a0190fe 0x2092504c705053e))) (q (q (w 0x11dc23c83f506d2 0x9a435f826e9473 0xa9415483de8d7f 0x69c0dd80769483) (w 0x69e0df802f0252 0xa32525c1d10545 0xe3c068417582ea 0x2ace1638a1e851b)) (q (w 0x5fc1358acf04dd 0xfcc1b28682959f 0xfd43a846838586 0x19f251cca3908ee) (w 0x19f2584c793169a 0x2c24224887f1696 0xc0c00a467d9472 0x1cfc1b3874c9473)))) (q (q (q (w 0x137c25f495192a2 0x2c7e32d824a9613 0x10ec590c369102d 0x2372599c47708f6) (w 0x7640dc48dd8876 0x1f925bfc179167f 0x5f40f949f393e6 0x77409e81ba83e7)) (q (w 0x2e560e488989727 0x49a4b1c13312c5 0x1e3a0f1c1e303ca 0x26b442c4bab8392) (w 0x2ebe42c8126935b 0x1d0a59cc1c91671 0x21e25d9c7530876 0x18225dac78f0516))) (q (q (w 0x19ca5dcc40b126a 0xa7a5dec4470886 0xe42f34bbf8506 0x29cc0704bc18076) (w 0x5040274a738266 0x126424a859e809f 0x171c19889989787 0xca421249998b86)) (q (w 0x10e456080cf133a 0xa7c3048bb4978b 0x2f2638d890c976b 0x2f3e07d81030e65) (w 0x1e4c43d843d0519 0xfd42d2428d906e 0x2f4e16384ae97a3 0x2f5640f85111041))))) (q (q (q (q (w 0x27725ebc3f50f05 0xd9446a49dd81f6 0x3ec3c04bd987e6 0x7c41c7856297b7) (w 0x214c406834297bb 0x10ec42043438f52 0x5540564bdf90e6 0x64e0c9812697c3)) (q (w 0x1fea5f1c133168d 0x2f963f987f711e6 0x2f9e3fd816f10e1 0x2fa63fb816f10d9) (w 0x1dba0d9c1b30fed 0x21540934beb8202 0x1d84201882497db 0x2fc620187fa97df))) (q (q (w 0x1d445f9c4030e61 0x11dc23c8bef06d2 0x2fde3a3812697eb 0x3e43aa80ff0e65) (w 0x1dd4201887e81f3 0x2fc65f8875c97f3 0x2fee3c08449104d 0x11ec23b843b1695)) (q (w 0x2fd421d8bf897fb 0x1dd41fb883897ff 0x2ff65ff8bfc9803 0x11e45f783671135) (w 0xfdc3b54bff88ee 0x1d8407a87809807 0x1dbc07a878e980b 0x21244ad8b3281eb)))) (q (q (q (w 0x2cce5fa8bfd1766 0x106a5fec4d707d5 0x2a6443a4c078572 0x23ec5fe4c0990f2) (w 0x5bc4394bfd85b6 0x135c2714c0b8ffa 0x135e25182db11f6 0x21da271c4a317f9)) (q (w 0xbcc20d4bfd9812 0x1fb2604c3e907da 0xd9c3b04987930e 0x7e604281f8981b) (w 0x2c2a607c37514c1 0x1e240934c118a22 0x2d2c2248b4c9827 0x1dbc1fb88329697))) (q (q (w 0x1ccc1ba878e982b 0x2c065808830982f 0x30663ae83f70fd5 0x306e3aa83f70f05) (w 0x2a6c07a8a251809 0x30761c887fa980b 0xbd260fc0c70ddd 0xa3c57642f5893a)) (q (w 0x38623480e095db 0x18ea1a4c4670691 0x41416f446788be 0x11a6033889c85bf) (w 0x852231c4630f2d 0x81c5d242158432 0xcce24b83328c77 0x2e5a1a8c11306a1)))))) (q (q (q (q (q (w 0x44c540446588ca 0x1186230867c8f2f 0x2c1222fc45f11b9 0xda41a5467d81f6) (w 0x23761b480e0913b 0x210a1c2c2b50709 0x10f43994a339466 0x6640934a818e86)) (q (w 0x227e059889e8333 0x5bc5f481cb0e95 0x2c1605987948397 0x2d9618a8a9916c9) (w 0x45c5cbc2c7107d 0xdac0704ba587ba 0x1fae1fa87ea9843 0x2ff418a8b6516e5))) (q (q (w 0x2ff61fa883896cb 0x3e255800f0d25 0x138a349c3751765 0xfbc55144d789ae) (w 0x20fc519884689c7 0x2a8e0b282569467 0x308e2f783f516f5 0x309643b83f51065)) (q (w 0x211a613c7eb0ff5 0x4a44d54c29887a 0x5e409349ab8582 0x30b61028b989857) (w 0x3824c4c0931311 0x254c54d4c2f86ce 0x30ce080875c9863 0x29ea61ac1070ddd)))) (q (q (q (w 0x29e45ab4c378126 0x25f253cc085136a 0xfc5664c398212 0x30ee0378236959b) (w 0x2d5a61ec0410f79 0x432471c20111c6 0x1b9403b4c3f807e 0xb544a382be9883)) (q (w 0x311614b88829887 0x3c407d81010eaa 0x1662623c5e51882 0x224077802f0402) (w 0x31462380770392 0x3c45b48c469893 0x10ba623c0c51892 0x10b421a86790d76))) (q (q (w 0x10b453c876e885b 0x17944e78271052e 0x1bba216c0c5188e 0xc7c3334a7981e2) (w 0xfd41f4800a988f 0x23dc6204c4987de 0x30d4125874c9883 0x2954084876e9897)) (q (w 0x1e3c13b89dd1656 0x231c32d86ef1896 0x2ec33c4c4b8fee 0x1b46248a9b018e) (w 0x1dc6258c4d80ca 0x1e3a03bcc41085a 0x10b607880fb16a2 0x1f0a03bcc4100ee))))) (q (q (q (q (w 0x1c544e74bcd979a 0x30ea38ac8c70cb6 0x24c62483eb1356 0x1cb41f783f50016) (w 0x262a4d5c94514c6 0xd7416083dd00f6 0xd8446f881d0086 0x231446a83e7164a)) (q (w 0x262c40e48df8016 0x237e46f809307ce 0x75413880270e91 0xa8c14f8ba70f16) (w 0x196c34c823908ce 0x231409e8b99107e 0x18c03783a5118e 0x2346248c3b0712))) (q (q (w 0x237c1fa88970016 0x1dc38a89ab0fe6 0x1b4624846c804f 0x10ba013c02700ca) (w 0x29e401348df88aa 0x3ec08087549357 0x2a44fe80a49883 0x27f61fa872c8153)) (q (w 0x3b4036804514b9 0x1e2a625c00b011e 0x312c4fe80fb16a2 0x1dc01389ab01e2) (w 0xfbc1d58c24804f 0x254446288d50d1a 0x3bc4c5803f1042 0x1de0138077011e)))) (q (q (q (w 0x1da49bc5ff126d 0x1ae203bc027189a 0x2cac34b831504ea 0x1da4d5c8c70cb6) (w 0x1f22013c027085a 0x1de01388770dca 0x10b6463865b0d55 0xf7a4fecabd00ed)) (q (w 0xfc420f8685000a 0xb1c07081870816 0x20941b383e717b2 0x216c3d6884713fa) (w 0x1a3446386b3106e 0x21dc43488c5164a 0x8145914c4b804e 0x2b94017893c9647))) (q (q (w 0x20941b383e701c2 0x23143468c4b13fa 0x9c43b8869106e 0x2a6c271842293fb) (w 0x932271c8c50d32 0x1c409e821b013e 0xe9c61689a9046e 0xeaa04fc093040a)) (q (w 0x20941b383e707de 0x24c462868d157a 0x9c43b807713fa 0x138e04a84e280ef) (w 0x1e4a4fec0c500ed 0x1dc3fd842d0176 0x1e4a03bc02713fa 0x27f607880fb16a2))))))) (q (q (q (q (q (q (w 0x2da2013c02700ee 0x23c4714077820a 0x1ee61c787b89897 0x279c151818d053d) (w 0x196c21c887d1026 0x2a6c34d831506aa 0x178442449e7918e 0x26ac03b8774989b)) (q (w 0x1ebc40989ab92a6 0x10e421b83f50ffa 0xfd454d869b0bc2 0x17844354c4f8016) (w 0x2c1fa869b189e 0x31462f08026989f 0x2c04a86bb1891 0x279e1fa89e698a7))) (q (q (w 0x10e43fe87af1355 0x21ac4098a9b086e 0x279c62949ab8d36 0x1c542f089ab0bc2) (w 0x313c01349e7804e 0x81461b8c4f8e2a 0x262c5a749e793ce 0x21f408b867f00f6)) (q (w 0xfd4462869b164a 0x279c01385e10016 0x1c5462889aa986f 0x76c29585549357) (w 0x235c11c87f50c5a 0x1fcc3fc8bf11236 0x1ae2316c2c10fe2 0xa7c0c68253178a)))) (q (q (q (w 0xaac2b081ef0546 0x12b4257859d022a 0x298c463865b07f6 0x21aa256c9450dea) (w 0x231c32d84ad16e2 0x24c1f783eb0582 0x76c4b78a12895b 0x8e414f8baf0cba)) (q (w 0x1dc448d843b04f2 0x9c256885910fa 0x24c1f783eb0806 0x4f42c9862d0bc2) (w 0x1bc61d8b990252 0x31241f583890736 0x30dc04989ab07de 0xe6e01389e70e2a))) (q (q (w 0x313a256c69b0ff9 0x27e4f3839b013e 0xe6e0ef813d036d 0x1586463865b16e1) (w 0x27c3f68027189a 0x2d3c1ec409f8e2a 0x10d452d45939072 0x21664c4800a8c5b)) (q (w 0x1fe248dc3ef07ea 0xa7a2b0ca990ac2 0xc1c2b184f904a2 0x10d421784310712) (w 0x120432d86f50db2 0x231c4a28ac11536 0x21ac43e87fd10e6 0xda439d49ab8ac2))))) (q (q (q (q (w 0xc7c1d2859293cf 0x10d421784310712 0x15844628a9b164a 0x1bc59745619356) (w 0x27c38a85608b27 0x9c2f0809f1236 0xbcc17b80aa8ac3 0x15841d4842e8e2b)) (q (w 0xe8c589491b813e 0x2a6c1f783f50016 0x246c21a809f0ac2 0x15bc1e48594813f) (w 0x30c22b0c2051166 0x31222cac09f0176 0x27c2ca806500da 0x1d0a04fc09f018e))) (q (q (w 0x178404f45959642 0x1ac5a9409f804e 0x26ae1b085549237 0x284e08181010e61) (w 0x27a52dca79013d 0x3c460f48f791ee 0x3b401f8bce9627 0x296c07880650176)) (q (w 0x21fa04fc8f7013e 0x1fec3e485510bc2 0x2cc271828c8aa3 0x1d440838793087a) (w 0x196c47187fb0aa2 0x211c53c8027118e 0xeb404f808f0dde 0xb9c342428d811e)))) (q (q (q (w 0x10dc44e8035069a 0x231406788d50d1a 0x27c434885b0f5a 0xfc412875106d2) (w 0x3bc017828d157a 0x29e404f8847011e 0x2f645de8a9a851b 0x216c408883715ca)) (q (w 0x7040e185f51622 0x1e4c41289dd0d2e 0x1d4408381090082 0x1fec463865b0aa2) (w 0x216c3d680271896 0x3bc1468c1f14f2 0xb9e04f87c9011e 0x1a341f780e110b1))) (q (q (w 0xa3453c88c511aa 0x1d441b48869005e 0x209404780ef007e 0xa3604f82e7157a) (w 0xa7a173c0931415 0x2b4c54a43ad8cc6 0xc7c3df44e3863e 0x6f40ac8c2a8aa3)) (q (w 0x269430b47c98376 0x231e04a8a5c90b3 0x238e10283a70ae1 0x1ab247bc0c71515) (w 0x25458843398672 0x2a2e1d28a0e94b7 0x2b32027c7c1009d 0x24446047c18116)))))) (q (q (q (q (q (w 0x1d3407e876e95a7 0x2c8603380e89623 0x1cfa582cb051091 0x40c3a14b2f8206) (w 0x2d4e080876c969f 0x396003813301c9 0x1c8a5ccc1d50e95 0xd9c5128c110b3a)) (q (w 0x9045c3459d800e 0x2ebe5dd86bc970f 0x2eee40b83671085 0x2ef6462893317fd) (w 0x6ea5e2c0fb0f09 0x72414e4bd983c2 0x30c607d878e97ff 0x226261bc36717d5))) (q (q (w 0x4cc39c4899800e 0x7f46154c4b8e92 0x1b220fec26b04d2 0x2f44e44c2b840e) (w 0x313e1b3886c989b 0x209c40f8bd509e5 0x2c2609f8b0897ab 0x313a060c0c10d4d)) (q (w 0x1c1a7834d061a 0x27e003809e989f 0x186a628c47f0ccd 0x1f7a629c29f04e2) (w 0x2ee262ac8650266 0x1c4a24c578202 0x316607d878c928b 0x2762493c9270ed1)))) (q (q (q (w 0x1c5de4c5b81e2 0x30614b80c0977b 0x3ba068c00701a1 0x18ca61fc0e9187e) (w 0x1c1ec4633800e 0x11ee003847a87b3 0x109223bc00708ed 0x1c2114425800e)) (q (w 0x108600384208847 0x11d223cc00708f1 0x1c1ee4475800e 0xf7e00383de87bb) (w 0x109a1edc00707b5 0x1c1a54427800e 0xd36003834c8697 0x18021a7c007069d))) (q (q (w 0x1c54d4601800e 0x260e00389829537 0x239254cc0071531 0x1c38f48e5800e) (w 0xd5600383548e3f 0x2312560c0071581 0x1c57748c5800e 0xb4e00382d295df)) (q (w 0x9725b3c00716cd 0x1c368425d800e 0xd600380348da3 0xeaa5afc00716bd) (w 0x1c5a443ab800e 0x36003800c9693 0x11f246ac00711a9 0x1c448447d800e))))) (q (q (q (q (w 0x1c8e00387229123 0x2de246bc00711ad 0x1c2dd4b79800e 0x22fe00388be8b77) (w 0x2b1a570c00715c1 0x1c0674ac7800e 0x2ea60038ba8819f 0x2e72585c0071615)) (q (w 0x1c1c64b9d800e 0x13b600384ec871b 0x1c0a235c00708d5 0x1c36e4703800e) (w 0x148e00385228dbb 0x24023e9c0070fa5 0x1c4b14901800e 0x29ce0038a7292c7))) (q (q (w 0x69a33ec0070cf9 0x1c58341a7800e 0x29060038a40960f 0x27725fac00717e9) (w 0x1c37249dd800e 0x2e560038b948dcb 0x1cb2326c0070c99 0x1c5b2472d800e)) (q (w 0x30460038c1096cb 0x22725d2c0071749 0x1c599489d800e 0xc5600383149667) (w 0x2492602c0071809 0x1c4dc4925800e 0x9e00380269373 0x11b21f3c00707cd)))) (q (q (q (w 0x1c216446d800e 0x1e003828c885b 0x57a146c0af084d 0x2c941ee4c5d8372) (w 0xc5c2c5812698bf 0x2a2654481b698c3 0x119618684651061 0x20c61fe84010ce5)) (q (w 0x11ea631c2c10699 0x2f2c0af4c65926a 0xd8c21c84789797 0x31a621a8a5898cf) (w 0x31ae331893308ed 0x11e2636c3a51575 0x31941254c6f932e 0x2f408380e898cb))) (q (q (w 0x464139829c98e3 0x4c40b3816d0be2 0x18dc0d781ad0256 0x2ec43594c738cca) (w 0x1e4263bc47518eb 0x20c07880fb1262 0x31da498c1010ee2 0xcfc2844c7787ea)) (q (w 0x31e613884a4867f 0x62263dc16504c9 0x5a0c4c5db0bbe 0x5bc12e40178602) (w 0x11ec4cb834c8603 0x3ec2164c7d86ce 0xbe41798a9498ff 0xbe621d842085e7)))))))) (q (q (q (q (q (q (q (w 0x272a640c9c50ac5 0x31a2641c0cb00d2 0x32043594c6984e2 0x11e44cb889c9903) (w 0x50c260499786d2 0x1414295833c990b 0x14ae1c780d0867b 0x49a643c38f084d)) (q (w 0x90c09349299252 0x99c3fb4c89848a 0x32360f887f69917 0x108a647c1cd0be9) (w 0xe3c1ef4423871e 0x324e0e389629923 0x23de15f896711ed 0x1b9a64ac6f51289))) (q (q (w 0x314a64bc54b1762 0x2c944624c9982fe 0x327664a85629937 0x2cfa64fc1f111c9) (w 0x11fc25d4b3f82f6 0x2c941ef4ca18252 0x329632485dc9947 0x2b02232c4650695)) (q (w 0x24e4577472b8e56 0x32a618f8432994f 0x11da53aca7515dd 0x1b6c5774cab8876) (w 0xbc63184be995b 0x4fc54b81bd02ba 0x32be138870698c7 0x2bba658c149036d)))) (q (q (q (w 0xc642284cb3919e 0xc66473835b06ba 0x8a4228c20d03e9 0x73c3328649053e) (w 0x32d627585dd03a6 0x31c265bc36708f5 0x7546074cb980f6 0x26c60a789b0981f)) (q (w 0x29d22cbc1e90b2d 0xa3c0934a75861a 0x147c2e44cbb8526 0x6c40e581b2997b) (w 0xfcc33941b3835e 0x329c06941cb87e2 0x32fe033894e81a7 0x2262660c449019d))) (q (q (w 0x9dc44c4cc383aa 0x317c46240f781ee 0x32f2662c2c718bf 0x1a7c1ec4cbd84f2) (w 0xdbc1b98974998f 0x121c09a84ae9993 0x332e2408864826b 0x2e3c5f682190465)) (q (w 0x32ba5c7c13d10aa 0x273c5c782931862 0x2e3e0478b57018a 0x5bc656ccad09f1) (w 0x9760f8825c999b 0x1602667c1df152d 0x9e465e85c50772 0x272a668cbb10e2e))))) (q (q (q (q (w 0x2422065c0cb0de2 0x334e0bf81b902a2 0x280a11ac2970469 0x7740218a97091a) (w 0x1c6266accd302fe 0x7dc1194719852e 0x281421941f78472 0x76c0934a058862)) (q (w 0x33661b3870299af 0x207c40e87b91029 0x1cc240ac8171046 0x2e6c1ed4cdb87ee) (w 0x2e6e4a2895d1536 0xcfa648c2c71921 0x2cb454d433f866a 0x2e965d2881699bb))) (q (q (w 0x1412606c1011819 0xd9c57f4cdf82fe 0x27840934ce1982a 0x50c3274ce382a6) (w 0xfdc03e83dc99cb 0x24b403280ec99cf 0x5045ab4ce9808a 0xd7c19a835c99d7)) (q (w 0xb6c1d38b34866b 0x25fe5c6897e966b 0x80c542819519c6 0x8cc062821902a6) (w 0x23c04b8203046e 0x2d044648534812f 0x8661fa84768407 0x8ce15a83971571)))) (q (q (q (w 0x3ba29ac10901d1 0x127c0cc4a8588d2 0x25fe4bf81268333 0x7e25a0c5870ad5) (w 0x2ec61a41f98472 0xce61a083388473 0x26c2119c2bd0465 0x80c29949b1892a)) (q (w 0x14ce0228af08407 0xcf204fc59b013d 0x166c5b2433d82fe 0x2d960cf853695e3) (w 0x18ca4e3c0bf138d 0xa445c64c3587ea 0x7044d84ced852a 0x2234365835a99df))) (q (q (w 0x22362b983548d97 0x11941a68b971051 0x20a601b874c88cb 0x23546008cc11835) (w 0x30866538c20972f 0x2d2e46a8b4b1535 0xfdc600843b0ec9 0x33c61e7847b08f2)) (q (w 0x1dd231fc5390c7d 0x2a5a4fbc87f13ee 0x15c24a0c94102ba 0x2122679c3a7040e) (w 0x7542754af395e6 0x20941f3887699eb 0x33e621d882699ef 0x26943be828b0ff9)))))) (q (q (q (q (q (w 0x33e667c881699f7 0x335a67ec6b91361 0xb1c1ec4cd783be 0x340601780e499ff) (w 0x66628181990a19 0x24b207fc0ff11a9 0x11d204dc98b0136 0x1daa61bc477186e)) (q (w 0x33fc1ed87db00fa 0x34161b387f69a07 0x221c19582a71691 0x34260828ad09a0f) (w 0x2432685ca531131 0x343623b847b06ca 0x2c3a687cc9b022d 0x2c3e10283a7166a))) (q (q (w 0x29a688c5fd147d 0x3da10dc0ad0436 0x5bc5834d13838e 0x345e1b587089a2b) (w 0x210c43687b910c9 0x152268cc83310ea 0x3c2544d1b8392 0x34760818750801f)) (q (w 0x23545a6843d0b29 0x1f466245959536 0x1e4c08387509a3f 0x5b401c80e49a43) (w 0xca419884f09a47 0xcc6244891a8653 0x1dca1ccc3991651 0x3ec3aa44f19656)))) (q (q (q (w 0x1fd424087f29653 0x1f764f587dc9a4b 0x242a4f5c3f511a9 0x20c5664d2782de) (w 0x9bc0be8ce29a53 0x34b6103894e9a57 0x34be0788ad1179d 0xd463308351160d)) (q (w 0xafa51cc1631471 0x31da45cc8b91492 0x114c5b74a498876 0xda407f4b6f873e) (w 0x215c5c4882a81ff 0x20ae24c84931076 0x1d4a5c4c3f507b1 0x26fe3a18751137e))) (q (q (w 0x594698c1bf1201 0x34d618d86669a67 0x3da69bc47d10f1 0x33ac24640f783aa) (w 0x1a40328ca899d7 0x30b42d989a89a73 0x33ec4bc815e8b67 0x25e614f8bb504e2)) (q (w 0x1a8c06785411979 0x1e542f1878f1353 0x29e42ef8b1d0efa 0x175c2c985df165a) (w 0x177c35187948baf 0x96c0578a1c94f3 0xa7c32d89570c96 0x6ec0dc812902ca))))) (q (q (q (q (w 0x7540af8733007e 0x178c3c781bf0392 0x1e5413c85d70ef6 0x1772325ca790bbe) (w 0x57c0e48a1d98e6 0x2f3c475802f007e 0x1ddc3c3864b01e2 0x1dec2f1878f0efe)) (q (w 0x25f459445d78bae 0x31aa325c0f10202 0x1a453cc29f165a 0x276407482711836) (w 0x192c06285df0dc2 0x1a41388a78963b 0x1b940af4a7988d2 0x1e3c60d8a79187e))) (q (q (w 0x192c06285df0bc6 0x166403783b294f3 0x57c3c081c906ce 0x3bc61f802f0082) (w 0x2c740868a790122 0x192c06285e30f1e 0x9a41388cc28767 0x29e659680ce8b33)) (q (w 0x1ccc60b859900de 0x31432583b31872 0xece2ef85e30f1e 0x2cb22ccc5d70efa) (w 0x1e022ebc9530746 0x24cc2058479094e 0x1e3c2ef89790cc6 0x2c72253c64b0bc6)))) (q (q (q (w 0x54c3e4803f021a 0x16643c48c13048a 0x91406289e0848b 0x1e32122c599094e) (w 0x9c414c89bb14b2 0xbc0d681650c36 0x24cc23c836106b6 0x197433188b712de)) (q (w 0x2ee430487810cb6 0x57c0e485df0f2a 0x192c2f1878f048a 0x1e2c4ef8c1a894f) (w 0x232c48584770252 0x198c3c088b71266 0x4043048c570cb6 0x90c0b2877b0eaa))) (q (q (w 0x72425386c50476 0x178c3c7824502be 0x57a121c5990b62 0x5940178043035a) (w 0x305c2a0850906b6 0x1e34287878106c2 0x29642e4840b08f2 0x198c45b896f1266)) (q (w 0x1e3c14f865b0cba 0x90c67d87950bc6 0xd444a642458bbe 0x3a40af80af0392) (w 0x23ac041802f007e 0x2f3c59482410ef6 0x1df412280f10202 0x1dfc3c3824319f6))))))) (q (q (q (q (q (q (w 0x16642f1878f0bbe 0x177c35689528487 0x1c1a121c243086a 0x9f43c0424599f6) (w 0x23021a8c02f0082 0x177c12244a78462 0x72463945b18766 0xbc1a8815f0d1e)) (q (w 0x2ca404188eb159a 0x16c40788101179e 0x1dfc3bb87870ef6 0x90c18385e30f1e) (w 0x2caa121c3b30efa 0x90c12087550cda 0xecc2ef8cfb0b32 0xd4608e8a6e8487))) (q (q (w 0x12ea1d9c0270291 0x173459d45538aa6 0xea4549856b085e 0x258400545999236) (w 0x15cc1aa83ef07ea 0x23b22b5c56b0ae2 0xe9c2b687830ae6 0x90c3c9856b00de)) (q (w 0x12ec0b08b628ad7 0xc0c0b184e48b63 0x10d42ce879489cb 0x1e1418388f5145a) (w 0x2bbc49c8349110e 0xd9c12187930f12 0xbdc16d8781074e 0x122425f878d0582)))) (q (q (q (w 0x90c272878f0ad6 0x173604889d08b3b 0x20425383ef0e59 0x1e2c3c787930b9a) (w 0x17942b5848b09ce 0x5a040c59d0486 0x5545aa83ed010e 0x5c25b83b2802f)) (q (w 0x90c0408155074e 0x27c0a440178ad6 0x175c54d408182aa 0x15cc2b7806b162e) (w 0x1e4c1f483ef06aa 0x22321d9c3a70486 0xecc043823112aa 0x90c3c980170bc2))) (q (q (w 0xece0578b16802f 0x96a253ccb31565 0x33ec0b78b710766 0x15cc118863b0efa) (w 0x2b041aa865b0ca6 0x1e543c687791762 0x5c3c183f50bc2 0x12fa1d9c2430f26)) (q (w 0x6ec51c81df166e 0x15ac24483b317b2 0x32b402a85308b3b 0x6f40ad8165002a) (w 0x15dc3ca40558376 0x186c2b982710b9e 0x5940b7877d0c76 0x23aa298c7790f1a))))) (q (q (q (q (w 0x2f3c37245cd80a6 0x32b4183835b0b9a 0xb7402a87790a62 0x1e3c27284bf05ee) (w 0x90c00b847f0b3a 0x1562b584890f1a 0xfd42368041179d 0xb7412187830f26)) (q (w 0x15429d84e5097e 0xb722cec243002e 0xc5426184bf008a 0x16743c783b307ea) (w 0x90c00b87830f26 0x15602a856b0912 0x24e43c789ab01c1 0x1e0427e8aef1842))) (q (q (w 0x324c3bc8045036e 0x122c3c580170f06 0x2d843bd856b00aa 0x56c51c8733005e) (w 0x129c3bc459d802a 0x1674020803f0f02 0x5c3c1856b08fe 0x2d843bd80550f16)) (q (w 0x255468f8780894f 0x14c084835d0eaa 0x6ec3bc40538486 0x1ccc00a89b902b6) (w 0x129c47580f100a6 0x154170878b0f06 0x14e5b0877b002e 0x34c202ac2070275)))) (q (q (q (w 0x13f43bc85550266 0x179402a816502fe 0x122c3c5830305fa 0x194404f877b0ad6) (w 0x156121879300a6 0x1de455f806d129d 0x12ac16381330f02 0x2f44382889315ea)) (q (w 0x1542f0878f098a 0x139c3c5847f040e 0x5c3c1856b0916 0x14c328809f0ef6) (w 0x1cb202ac2430f26 0x4c3aa413b87ea 0x3314383807d179e 0x1445e788cc8027))) (q (q (w 0x247c27d8555037e 0x4c3c0837b06ba 0x1e3c2f0879519f6 0x1dec02a877d0276) (w 0xbdc3c983f5013e 0x139c3c5830305fa 0x14c328856b0916 0x4e00b87830486)) (q (w 0x2b344c58b170b29 0x15bc3aa806d0752 0x8b411881e900fa 0xd542fc85730452) (w 0x1e0c1fa8129128a 0x2040a1877b002e 0x5e00982430f26 0x1e3c4a585311195)))))) (q (q (q (q (q (w 0x5c3bc83b315de 0x4c09480810912 0x4e121856b0f26 0x15f41aa83b50b85) (w 0x196c14e871b0ce6 0x151c2678bb10e2e 0x33d200bcbb10dce 0x2a028c733179e)) (q (w 0xfbc1fa8955042e 0x1bda029c2430f26 0x3c411880e900d6 0x14c1aa846d0ae6) (w 0x23aa02ac2430f26 0x2c64053415b81e2 0x1ac02f806d014a 0x3c40808b170eaa))) (q (q (w 0x1e3c2f080130486 0x18bc67d401380aa 0x18cc4ac843512a6 0x14c036856f0ae6) (w 0x1e3c12185e10f26 0x13dc3c6405f80aa 0x99c183850102ca 0x170413886d70856)) (q (w 0x2564382843512a6 0x11fc3c985a30c66 0x90c2f087950ad6 0x15bc2b980550f1e) (w 0x1e144a986a8814f 0x1543c785e10192 0x17a10bc389015e 0x27e4122405f8026)))) (q (q (q (w 0x1543c785e10e0e 0x337202fc05f0026 0x15a462480130bc2 0x1543c7856b00be) (w 0x2dc2133c2430f26 0x3243be8cfb13ca 0x99c0578a9b12a6 0x7a400985e10f2a)) (q (w 0x15ac02f85691892 0x90c3c980550f1e 0x282202fc0670027 0x99e350895f0cca) (w 0x33ec1348217014d 0x1543c785e104e2 0xf6c3c140a780be 0x1e544a982670746))) (q (q (w 0xe24009807b0bc2 0x29c4ac85730ade 0x1543c782430f26 0x198c499847700be) (w 0x1d5202ac0a7053e 0x4e00981010106 0x4e009805300a9 0x274c138826919f5)) (q (w 0x17843ca89bd12a6 0xe9403682430f26 0x1f0402840538026 0x14c3c786e50ef2) (w 0x2c0438c4912c2 0x90c3c983f512aa 0x1b458b405187de 0x1441f7808707d2))))) (q (q (q (q (w 0x2554121879317ae 0x338c5ab40518486 0x14e4d98a71018a 0x304c100817904dd) (w 0x7dc4d9823d018a 0x34ac3644055811e 0x31410089b516ae 0x156047878900aa)) (q (w 0x17e3048935196d 0x90c3c4805500a5 0x23c61f4053811e 0x1ac4b2809e80ab) (w 0x90c3c98055010f 0x21c3c94055811e 0x22fa043c08f0486 0x2d343c785e1137a))) (q (q (w 0x3a43c080f107ce 0x15456680871316 0x23c02882430f26 0x33ec34040558026) (w 0x1b943c785e10f2a 0x1e4402882430f26 0x2eac0d740878026 0x17743ca86370bc2)) (q (w 0x1e4c30381291532 0x4c3c880510486 0x21c07880ed005e 0x23c02980550ef2) (w 0x192c50e877c80a7 0x724372815b005e 0x2a643ca85e10f1e 0x1e4c3bf87770f0e)))) (q (q (q (w 0x1dec02880130f22 0x2f3a029c24300a6 0x14c3bc80f109de 0x271450b842e80a7) (w 0x10d44a98aad0192 0x18cc1388cfb0e0a 0x1e544de86810b46 0x14c236878f0bc2)) (q (w 0x1443c980130f22 0x10444540138486 0x14e2d58aa680a3 0x221a02ac335057d) (w 0x152043c6b3132a 0x1fea02ac2db11f6 0xbc1a640a7813e 0xd1c3808cd082b7))) (q (q (w 0x3f4041877283ef 0x1f1a10bc899162e 0x33f2121c1010dca 0x8440c683b905da) (w 0x1c1c2758355062a 0x31d423b847b065e 0x100c080880f0f56 0x1b82121c7710486)) (q (w 0x21f2133c0c3020e 0x178c43d42e18bc2 0x1b9443a42438486 0x1dc408087c70486) (w 0xbde2f088748487 0x19ca17ec5e310e9 0x2a6c46a843706ca 0x23144998c671062))))))))) (q (q (q (q (q (q (q (q (w 0xece0e184ea8607 0x129e080840318c9 0xc1c21a8c6f0695 0x21ea255c433085e) (w 0x42431e44f78bbe 0x4242b245318486 0x1e4408288828ad3 0x9c413c828b0ff2)) (q (w 0xb8449887070486 0x1f1c4988b9510ea 0x14c44be89a685c3 0x90e17082430212) (w 0x1d3c49889b90f8d 0x24c467a42438486 0x14c643a82e18e9e 0x13be29884ef0485))) (q (q (w 0x21d44d3810705c1 0x9c41218b8309de 0x215c3d58bcc85c3 0x17b40a787c289df) (w 0x22a40c6827904e6 0x1eac4a284eb0e0e 0x3302298c6fb10ae 0x1f2c3b8456b86ce)) (q (w 0x16ae5b9854a8b3b 0x25922e0c41f110d 0x100c27b45c38426 0x21f446a87cb0ee2) (w 0x33c21e87910876 0x2d6c25444f79262 0x2d6c44444a989d2 0x219c5b98af70952)))) (q (q (q (w 0x2ec4373894514c6 0x20d41f78aef1272 0x21ec201877107ea 0x32d2254c93111aa) (w 0x9f433581a70a62 0x24e442b87ab05a6 0x23541ff83f515de 0x1abc5d8893111f2)) (q (w 0x12a425180110fc2 0x14ec06784350486 0x13dc422886f091e 0x4649885df10f6) (w 0x19ec2258bbf0231 0x15140e781d30a26 0x208c26b85ab16e6 0xfd41ff88350022))) (q (q (w 0x203c3d585df10f6 0x2ec4373865b10ae 0x24c446a80cf076a 0x21bc24784f70a76) (w 0x1c6c38340118b72 0x2354177890d034f 0x1c8c0a7880f019e 0x21f45d886e714c2)) (q (w 0x215c498886f0022 0xb8438340118f56 0x46008853b1262 0x90c64c8b710ff1) (w 0x4417b42d39262 0x4600882fc85c3 0x4443d84030b39 0xb8443e8cc10f22))))) (q (q (q (q (w 0x13aa008c93111aa 0xbb44d842e19262 0x14f42a184ee85ef 0xa7c2f088750a86) (w 0x196c4a288a91262 0x16e417080111762 0x90a17ec5df10f6 0xfec54d44a9807e)) (q (w 0xdbc08c89f10cf6 0x2b5c52581cd06e6 0x27a1b7cbb10cb6 0x32e43fc44e98286) (w 0x2aac5b8822d0f22 0x6ec09484e90fc2 0x6fc4a285f90952 0x1d3c5d8865b0486))) (q (q (w 0x21f42f1887b06de 0x24c400882e105fa 0xdbe3d5880f10ae 0x59427a82d310dd) (w 0x10c1ad81b9060e 0xdd42a088230e9e 0x21f41b7887506ce 0x90c17081bf05fa)) (q (w 0x2bbc36d8bb10cb6 0xdea008c01106c2 0x54425f424385ae 0x329c1a442d382ba) (w 0xbf6022864e85c3 0x5942188c6904d5 0x144455884f3060e 0x14942f386de86df)))) (q (q (q (w 0x74004818f0a7e 0x18dc5a381b11202 0xcb457788cf0bba 0x95a004c481195a) (w 0x19242ff89910c3e 0x1964008432d83e2 0x11cc4ff888686f7 0xb1c66283df07e6)) (q (w 0x12a64628b250d1a 0x12fe583829b1201 0x72c05bc60d016d 0x11bc2108309061e) (w 0xd32274c38f01f6 0x1084342803b0592 0xfcc23983f108de 0x10dc21c897489df))) (q (q (w 0x21e043847489ef 0x12a2298c4ef19fd 0x11cc1e980e10076 0x1a3459286990a62) (w 0x170423a43d3918a 0xc3409a89fe8953 0x25d430c8bc1069e 0x233c254836506c6)) (q (w 0xe3c4628aef1266 0x22ba09ac2c70716 0x284c59485318176 0x1a3409a453d81e2) (w 0x1d5c29e8759118a 0x1d8a09ac7670ebe 0x2ca409a85419382 0xf4c2a0413581e2)))))) (q (q (q (q (q (w 0x1d5c09a853d0eb2 0x4d60788b290ece 0xf4e07889c11651 0x2d4639829b160d) (w 0x11d229ec03902da 0x267a2a0c43906c6 0x30cc05e8c2b040e 0x1d7c3ab81a10a7a)) (q (w 0x14c43ac40bd8ece 0xf442a0869f017a 0x1d9c3ab82c30592 0xe3c008838901e2) (w 0x11c400c8424817b 0x10961878887069e 0xd8c2398b3d198d 0x1dd2298c88706ca))) (q (q (w 0x143c2b985cb1616 0x107c3b68aeb154e 0x10942988307061a 0x1a345928699017a) (w 0x17745d888c50d66 0x2ca43b387570eb6 0x4d43b583891426 0xf4c3b1838f0022)) (q (w 0x1a6427783da817b 0x1ec462868d164a 0x1d5c4e080e90ec6 0x3c445787590ece) (w 0x2ca45a880bd0176 0x1a5205ec0f11426 0x2ca405e87610176 0x2fc34a40bd9426)))) (q (q (q (w 0x284c59480bd0eca 0x26440d18256826b 0x33143b541a383e2 0x2b2c54c8011133e) (w 0x30ca1e9c7750ee6 0x1a3c0b28c7304de 0x30340e4827d1752 0xc1c1e985e30ede)) (q (w 0x1a446f8a210866 0x3a4017806700f6 0x1d9c3af875715a2 0x2fc45787590eb6) (w 0x2d443b180bd0eca 0x1d845098b2901e2 0x3c459489c1026a 0xf4e58a8010826b))) (q (q (w 0x7c412e88d10e55 0x109645c8626883f 0x1f7a277c68f0699 0x211a298c76f00fa) (w 0xf7c1c7876507f2 0x15c400843f987ba 0x138627085548a7b 0x422a1c79704ad)) (q (w 0x19c4c545459246 0x1676062826f0ae3 0x16ae4388729108d 0x1ee441b859d14b9) (w 0x44434806f00ce 0x7a44a286f51462 0x17044e588468b83 0x17062ce806f10e2))))) (q (q (q (q (w 0x10d42ec85c910fd 0xd3c16388371516 0x67c5bd8cd3005e 0x280c66f83070a1e) (w 0x1a3438b85c1142a 0x21a441288c51762 0x7ec518848d0b3a 0x1706137861b04e2)) (q (w 0x1ec4135829516f5 0x7a42b385dc852b 0x50c3f1812904de 0x2dec135819b036e) (w 0x1a3463145678b82 0x172e43b836b118a 0x159c66a8ccf0ea2 0x17043d8859d104a))) (q (q (w 0x333c2e5456782fe 0x5fc2e0859d104a 0x11741c285548b97 0x12cc0378a0f0bca) (w 0x67c149831d036e 0x16745bd89bb0336 0x159c3d8826f04d6 0x172c0bf85c10912)) (q (w 0xfc077419b8ea2 0x334c48e8b7a833f 0x66a259c17f0f62 0xa545bd833d007e) (w 0x66e259817f0f62 0x9bc0338b171131 0x2a5c0df826b04e2 0x3140bf819b0b82)))) (q (q (q (w 0x21dc54388688337 0x16ac5c0836b0902 0x7ec09389cb108e 0x2bbc36d826900de) (w 0x21743538011091e 0x5e40b2882510e2 0x20c4e3879286d7 0x40c27885ab1982)) (q (w 0x196c2f0887f06d2 0x85c0ea88771762 0x314017836b04e2 0x1d440cd8045104a) (w 0x1bc25e4217807e 0xda42d5436b9396 0x314017821706d6 0x1d440cd8045104a))) (q (q (w 0x28c4008419b807e 0x12ce4e88010842f 0xefc35385cf08b5 0x116e103891b0ada) (w 0x23f22b3cc4908ed 0x2ec433080d10e2e 0x167603e813481a3 0x1fda2d5c1010269)) (q (w 0x1ff43fa87e919b2 0x17365bb886c8b97 0x2e322ebc57516f1 0x1644553460d851e) (w 0x76c5c2459196ba 0x18be41488208c3f 0x4231dc98f0021 0x7fc00843a38746))))))) (q (q (q (q (q (q (w 0x162e2c5801083ff 0x422c7c58f0021 0x15bc008456d8ada 0x122624480108adf) (w 0x146a1e6c5570799 0x81c008451b8aae 0x123e2ab848e840f 0x422c3c5870021)) (q (w 0xe84008439d873a 0xea61d480108743 0x8221d3c3a70021 0x81400842098aae) (w 0x192e52f8010840b 0x42246c5570919 0x2cec00846519526 0x197655f80108cb3))) (q (q (w 0x42331cb5d0021 0x2d64008458d8b1a 0x1a3e45880108cdb 0x4234fc8b30021) (w 0x2bac00843bf877e 0xc5e18b80108d53 0x421bcc3790021 0x1ecc0084327864e)) (q (w 0x1b1654780108d5f 0x42353c6a70021 0x155c4f446d7931a 0x1bde5c880108dbf) (w 0x4237dc5571715 0x149c008472995aa 0x16b62d680108a4f 0x4217ac2f50021)))) (q (q (q (w 0x282c00842f185e2 0x1d5e45380108e9f 0x42118c2310021 0xe04008475991a6) (w 0x1d8e2ab8af08703 0x423b3caa70021 0x238c00845618ac2 0x1dc659180108edb)) (q (w 0x42173c2e70021 0x7f400847779236 0x1de6440801083fb 0x423c1cad30021) (w 0x318400843138626 0x1e465a080108f0f 0x420c4c5570311 0x1a9400847ab933e))) (q (q (w 0x25e04b80108d4b 0x423d9c5571029 0x260400847c792fe 0x1f8659a80108f93) (w 0x34622c4c5890021 0x30400847f98aae 0x189e31380108183 0x42407cb0f0021)) (q (w 0xcc4008481599e6 0x208e45c80108663 0x33aa414c5571055 0x34b400845578aae) (w 0xe661cc80109057 0x42418ca910021 0x166400845b38b66 0x14e02980108b33))))) (q (q (q (q (w 0x4241acb610021 0x116c0084425884a 0x462c8801088b7 0x232a2c8c5f70fed) (w 0x1fb4421884102de 0x20de05d8bce8bef 0x1c1a422c0451115 0x9c44ec885781e2)) (q (w 0x32bc30d48678c36 0x2a1c1608c4e90df 0x207c0178a5d07da 0x3bc4c588c50d1a) (w 0x210424780c50122 0x5e40fd8127139a 0x219e433817f10a2 0x3541f4809d0219))) (q (q (w 0x219c134887580e2 0x244077803f13b2 0x32bc1344867818a 0x3c4433887b80de) (w 0x21d2433c0c513b2 0x219c10386a7074e 0x244077803f13b2 0x87c03c4867818a)) (q (w 0x1c404e83c701aa 0x22743a9407187d2 0x9a203cc82715e6 0x196c629407180e2) (w 0x4a40da822912ae 0x7a4103848f0976 0x262c43d8a5d00e2 0x219c27389d901e2)))) (q (q (q (w 0x1c6062809101de 0x3144ec80f110f5 0x16bc18a819a813b 0x130c07783e907de) (w 0x244038809d018a 0x6d4657826480e3 0x3c4024820116ae 0x1c404889d901de)) (q (w 0x13b412d4071818a 0x276059843f0502 0x11e206ac0c7144d 0x24dc35e421f86c2) (w 0x9964c18477037e 0x42e57784810215 0x17721e3c3f5108d 0x1d406e443f8c6e))) (q (q (w 0x1fd446b87f280eb 0x185c108872a89db 0x16be2ee85ff03de 0x57a30bc4670f25) (w 0x17de09481430bee 0x1fd43f98be30f99 0x18761b8861c90cf 0x2a6a05ec1010179)) (q (w 0xf9c3f44875930e 0x327c3ef487b8fee 0xc060f8830090fb 0x1f7a440c2b3180d) (w 0x77455b488387ce 0x12245db41dd827e 0x227621d80ce911b 0x1e4a453c9ab110d)))))) (q (q (q (q (q (w 0x3ec3be48b181f6 0x1fec69388689167 0x1fec3f588749173 0x46c0bc8cb09183) (w 0x234607d878a919b 0xf4c3bb80670e9d 0x234e1c7800c87a7 0x9740b28ac30451)) (q (w 0x238e0f889450bf2 0x254c4a88bcf019d 0x33c6708a9a91d7 0xbac44187d091db) (w 0x212454c88469107 0x1dca47ac07d1a1e 0x13a23b9c7751532 0x2274560852b133a))) (q (q (w 0x13a621d8367144a 0x177432d83950659 0x123a196c2791762 0x126c15b43959212) (w 0x119e6888466856f 0x193a47ecc1910f5 0x30cc47e491b891e 0x23b64a988ec91fb)) (q (w 0x4b248fc38f01b1 0x1cdc38a42fd85fa 0x33b41698c3f05ba 0x8d4022806700c2) (w 0x24244a788bd036e 0x31417e848f02fe 0x1c560af85df0bc2 0x308c5f680fb08d9)))) (q (q (q (w 0x8d43d882950026 0x2dea11ac0c50bbe 0xa440788bed08da 0x17a454280eb15ca) (w 0x177c0628235036a 0x57c2f08715027e 0x186c0da8a84846b 0x6fc2754291818a)) (q (w 0x1140dd8ce901e2 0xa7c1388aac852b 0x255c592865b07f2 0x1ec078822d0c8e) (w 0x3bc07581fb0bd2 0x1143f180c516f6 0x16dc1f78c5e87f3 0x191e35f89e10442))) (q (q (w 0x32ec3a381d517d9 0x22643238107051e 0x178c14880f104e2 0x2312323c0c5027e) (w 0x19c32347159946 0x31467480ef00f6 0xfe425a82c1008a 0xa5409f81290582)) (q (w 0x2dbc0788b96852b 0xafc4e185e919d2 0xcd424e82fb06c2 0x123c14a84b912d2) (w 0x3143d84295808a 0x334c2a78b8d05f7 0x11414a817f1452 0x6ec2a9812c852b))))) (q (q (q (q (w 0x278a096c48f008a 0x2a14116827112ae 0x166c09681290092 0x32fc03d8ce901e2) (w 0xa5402280c501de 0x246a011c0230016 0x146c2db412d82fe 0x2a3416e85e5056a)) (q (w 0x2e3466b815d05a6 0x193c06287370f62 0x8d40db8023056e 0x4b611a8023025a) (w 0xadc14ac2fb024d 0x8c096813f036a 0x215c075412d846a 0x98613881b904c2))) (q (q (w 0x9c413081bf0949 0xb4e148890884c3 0x17e42d0822d0fc5 0x1bac26189451152) (w 0x88c2b983cd056a 0x17a40fd805d0492 0xb4c24785a700f6 0x1eec62f405d8252)) (q (w 0x123c00585e915ca 0x3c415141fb85a6 0x88e2ee866501da 0x6fc111807b03f5) (w 0x2a6202ec05d0376 0x29944bb8b7b1846 0x984169848f00ba 0x17611a812d0046)))) (q (q (q (w 0x7ee24780230c9d 0xa3c475810911d9 0x272c2f180f10522 0x169c062806901d6) (w 0x123c167812703f6 0xa520fdc023056e 0xadc0fd817f19a6 0x4b411a802300ba)) (q (w 0x50c1ca8ce483f7 0x8d4011812d03f6 0x147c52c402382be 0xa7c49a8218825b) (w 0x88e288810a83f7 0x57a11ac4350bb5 0x986428824999be 0xa4624f849b1435))) (q (q (w 0x1ec03e89c70ed1 0x19f43c48ca50456 0x1f240f485e31846 0x49409186f70bde) (w 0x128439487d9023e 0x262461142958936 0x47c0928a9907de 0xa542f1885d0246)) (q (w 0x494091811f12ee 0x2a640388c22856b 0xa540918125023e 0x47c092897710ba) (w 0x229c40d42b78246 0x6641488d33060e 0xb0446b88510a0a 0x308c116807b07d6)))))))) (q (q (q (q (q (q (q (w 0x4cc2fc893907de 0x2e9c4a28aef1532 0x217415b815f153a 0x1f6424f849d0936) (w 0x47c4bb8295056a 0xa462f181250246 0xa563b48c4d0f11 0x2e742018c230516)) (q (w 0x48c092811f1532 0x20f42f1885d0876 0x48c08f89770522 0x128424d8317024a) (w 0x1f2403789ac8523 0xade04f87d8856b 0x2e7421a84a3083e 0xb4e13c845f107a))) (q (q (w 0x12042af81f1056d 0xb4c0b2850510a2 0xad437d89450dea 0xa443f8849f0936) (w 0x494091811f12ee 0xade2f1885d0946 0x7bc1fd83ff1619 0x7042b68a99173a)) (q (w 0x11ac48081e90386 0x1e8c24884a10936 0x21440b78279100e 0x1fc424f815f16d6) (w 0x48c08f89770522 0x4a42f1885d024a 0x127415b884d0976 0xcb415a41ef8936)))) (q (q (q (w 0x21340f789210fb2 0x1fc424e849b056e 0x48c08f89770522 0x1dc3b441ef824a) (w 0x7c405781010fb2 0x11ac68a88990f12 0x7ba148c15f13ba 0xfd423641ef8bc2)) (q (w 0x2fdc05f88ae856f 0x3c407d81030f12 0xb4e0918125023e 0x9dc2ed84550f11) (w 0x1284169870704e2 0x33a17dc7f1093e 0x10d4275832d8c3a 0xfec13882730bb6))) (q (q (w 0x1244250846d0e0e 0x215440387a3093e 0x2fda19ac85d03de 0x47c08180bd0f82) (w 0xcd21cac123024a 0x10d420543358bbe 0x20b41ca8334879b 0xcd617d883d0fe2)) (q (w 0x215415b85df10b9 0xfc16f439583de 0x40c05e878917ee 0x49408f839501f6) (w 0xcd417d883d0246 0x1ee4129852a85bf 0x10d422a8ba7107a 0x1bd409485db0976))))) (q (q (q (q (w 0x2514480878904e2 0x128424d89dd0522 0x47c0e4849f093a 0x7bc42a8123024a) (w 0x9a129c15f02de 0x240409987d90bbe 0x7bc42a81c90946 0xd2217dc15f02de)) (q (w 0xb041b388cb1276 0x12ec25c881b0252 0x20f417d884d11f6 0x7bc42a849d0936) (w 0x94c416815f02de 0x9c422a85da84a7 0x94c4ee82910f12 0x57c5b581c910a2))) (q (q (w 0x127c250849b05be 0x1fc40f788550246 0x272405e4253856a 0x31fc4d480af0f12) (w 0x25dc13c843b01a2 0x47c09187f104a6 0xb7e0f78855024a 0xbee0788101124d)) (q (w 0x25dc17d862d1351 0x1fc40928123023e 0xbee0f7825310aa 0x7a45c38b2b0ed1) (w 0x2bc32686610fb2 0x25dc13c85e505f6 0x48c092811f04a6 0x7bc3f88bb10cb6)))) (q (q (q (w 0x243216fc2df107a 0x124428881a715c6 0x21540e988070f46 0x1edc40d42fb83de) (w 0xbec42889150332 0x26a45ba843b107a 0x1a343f882bb0936 0x25dc0f78855118a)) (q (w 0x494091811f04a6 0x10ec49580d08333 0x9e401f8d09107a 0x1da4078825312ee) (w 0x2fdc07d87890202 0xb7c2f781990206 0x1fc45d8865b0dce 0x494091811f174e))) (q (q (w 0x48c24d8b6a81a3 0xa444288199893e 0x2154068815f0392 0x94c4bb827903de) (w 0x1fc40918125023e 0x7bc309847c81a3 0x47c12989770fe2 0x7c424d81250246)) (q (w 0x126c0cc89210fb2 0x66606887f1093a 0x12ec3ec81291321 0x34424e849b1242) (w 0x3463f885dd0c92 0x3440af81c90521 0x7bc42a819910a2 0x47c129897704f2)))))) (q (q (q (q (q (w 0xad43f88123024a 0x40407d829481a3 0x1c4068419981a2 0x57c0cc86e484a7) (w 0x6660f7885504a6 0x1e2442e80fb056d 0x12842ed82970bbe 0x3440f78855093e)) (q (w 0x49409181990bde 0xb4c3834253823e 0x94c4bb843b107a 0x494091811f086a) (w 0x4042b287688523 0x57c5ca829581e2 0x20f40f788550522 0x10d412989770876))) (q (q (w 0xa460928123023e 0x99c507802b0e5d 0x99e06182bb0246 0x99a14bc3750e11) (w 0x20f43c4829104e2 0x94c4bb843b0892 0x49409180d1086a 0x18742754267823e)) (q (w 0x33c32d83f115ae 0x1e8c2488bb11536 0x17bc0f78855100e 0x47c09281230332) (w 0x177c611429184ce 0x664091811f024a 0xa444308a9b056b 0xc5a148c29504ce)))) (q (q (q (w 0x289415a897709d2 0x1244250849b1036 0x93c0f78855100e 0x48c0cc85ef01a2) (w 0x20f4133811f024a 0x2e5413041998522 0x94c4bb828b025a 0x126c3c4845901f6)) (q (w 0x47c24f82bd0576 0x7bc42a8123024a 0x47e148826701a2 0x48e0818375019d) (w 0x66408f8ae70e8e 0x7bc42a80d104ce 0x47e37287f681a3 0x21fa092ca530541))) (q (q (w 0x2ecc23c419997fa 0xf941ef800a83df 0x94e1c4807b0582 0x16842d285750331) (w 0x23d417589f284c3 0xc7435642678ee6 0xa5606882be8523 0x259a15ac0d11169)) (q (w 0x34433142bb81a2 0x49e0688126857b 0x114a15fc0d11325 0x3445a142d381a2) (w 0xbee068888a85bf 0x28b219ac0d10f7d 0x34455c434981a2 0xf7e0688a0c872b))))) (q (q (q (q (w 0xdda1f0c0d107c1 0x344533437781a2 0x107e068874e87f3 0xb9a1e0c0d10781) (w 0x34427142e781a2 0x11660688c4288a7 0x78a0fec0d103f9 0x34449441e381a2)) (q (w 0x126e0688c888923 0x23da24ec0d10f0d 0x34465d449f81a2 0x64e06881928943) (w 0x1b2a25ac0d111cd 0x34466b44b981a2 0xc6606883188977 0x208a271c0d10aa1))) (q (q (w 0x34402844e981a2 0x1096068842480a3 0x2112008c0d10021 0x34406a454f81a2) (w 0x34606883d281ab 0x11ac2f3827b04fd 0x4c418081f10162 0xaac3e240b18256)) (q (w 0x33340af427b8552 0x9fe3f382ab054e 0xd3a1e9c0910a9d 0x32b43468165148a) (w 0xaac15382a5118a 0x15462f188108a9f 0xd3c443804b09d5 0xa9c15288c50d1a)))) (q (q (q (w 0x153c0df81e10e7a 0x13ac527822c8a9f 0xd3c01781a50352 0x1774656868d0c92) (w 0xaac15382a5118a 0x6963ff854f02be 0x241a2a7c9071001 0x2a844014553857e)) (q (w 0x12f42f7c8130b4f 0xa9c65681650bc2 0x18b610382a90556 0x168c1f783f50a9d) (w 0x15d413d89c50e0a 0x178c2f088111026 0x154213dc62d034a 0x1dfc401889f07ea))) (q (q (w 0x1d7c0788105018e 0x1ec03e898b01da 0x9fc02287e70552 0x24fa2a7c1a504f6) (w 0x2904350864914ae 0x9fc27380450a9e 0x20022a7c1a504f6 0x9ec13f854f07a6)) (q (w 0xaac51541a5834a 0xf24212427b8552 0x19b448b86f7052a 0x165c2b643d38912) (w 0x168c26185730d4a 0x257c324870517a2 0x20441fa83d90d42 0x122415482a50bc6))))))) (q (q (q (q (q (w 0x109640081a51016 0x10941e985e10bdd 0x69440582a9054e 0x9ee64a827a834b) (w 0x178440885d71025 0xaa415581a50bc6 0xaa415585d6834b 0x22c41885a687a7)) (q (w 0x178440982a9054e 0x2044201875f07de 0xa9c17c44258bc6 0xda439e42f98552) (w 0x1ec42aa808703c6 0x196428084fb0ffe 0xbd43258ca905e2 0x30c21a82d3089e))) (q (q (w 0xe8c15382a5148e 0x2fc4e4875e810f 0x1f9c13c87070202 0xa9c5508803010e) (w 0x204c33e877f0552 0x21e2f085e3084a 0x122c55080d11005 0x204c15482a7010e)) (q (w 0x326c1ec40878bc2 0x21c40083f50187 0x1784408881307a6 0x69415482a50bc6) (w 0xa9c2088426810f 0x32cc25741a58552 0xaac152813303c7 0xa9450f42f19012)))) (q (q (q (w 0x276c11442f58556 0x1b84146880287a7 0x9c415482a7060a 0x59437280f1094a) (w 0xa9c4628cad0d32 0x21c40681c90556 0x158c0f488e0851b 0xaa415589450dea)) (q (w 0x21c40681c918f2 0x5941e943058f6a 0x19245ff890b04e2 0x2bd436786650c6e) (w 0x72415582a50266 0x1682208c087101a 0x130c1088547115a 0x4a409586a50bda))) (q (q (w 0x21c406879d100a 0x5440aa8058884b 0x130c39e86a5153a 0x15242a383610096) (w 0x6bc322802f136e 0x20340e4822507a6 0x143c0788489010e 0x1ed420888090c76)) (q (w 0x8a40e2845082a3 0x18c445b85f90dce 0x143c311842502a2 0x5940c5863b02ee) (w 0x93c000879d100a 0x2024043880d0392 0x9c43da880b0822 0x1d7c0a98be08003))))) (q (q (q (q (w 0xfbc04c86a5153a 0x15cc2d085a30986 0x8a403d81e90ada 0x3c42448225045a) (w 0x152a0a8c5f91152 0x4a435284c3178e 0x22dc45486e702a2 0x716043880d0c62)) (q (w 0x2b411580990ebd 0x1d9c2b6825303d2 0x16842d2857307de 0x122445485f912ba) (w 0x16439e409981e2 0x1ba42a583610096 0x130c272815d0132 0xdec3528b630b62))) (q (q (w 0x6ac0d68129005e 0x20340e48001038a 0x10444048489010e 0x3c440587b51022) (w 0x130c27280988003 0x4a41bd86a50b62 0x414e865f02a2 0x1224043880d0392)) (q (w 0x1ed440884111012 0x20342cd86e51016 0x49a000c7b5010e 0x151c287863b02fa) (w 0x122436284c309be 0x46c30989008097 0x12c3528a9d0252 0x1b9c00088110bbe)))) (q (q (w 0x1ed40e482251762 0x202c2448087101a 0x1ed4146830505e2 0xa945088aee8003) (w 0x21c406804b854e 0x413d87e68133 0xaa41528b8882a3 0x177c62385ee82bb)) (w 0x298c17a88090912 0x1ed415482a7128a 0x202c0a880990ffe 0xd5c00104fe)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,102816014688311),(1,1805979736741068806),(3,136354878382234),(4,168799163856272483142405535100312119197730),(5,1753174),(6,846849518089030855946956030024),(7,59485062437019639940397353020015870024),(8,76171477279255118063509618),(9,1277980),(11,20771641885508445931559944649900884002),(17,8523359635189950996526),(18,1657439569421631536),(19,136355549855927),(24,1360178899908419626),(25,11585118260682304167978),(26,12322888955985366491143),(36,1490998),(37,7583948867),(38,139102919409821),(39,127008761110697),(40,1040449725315334289),(41,9187537021627946123378),(42,69823399137573463825432678),(43,62871780364736984255660168),(46,5030609574688195362243500925935662),(47,508955141706473504),(56,14429937839),(58,8117414168678488031372),(59,100615851294873),(60,827020117203327869744820748302),(64,126455045496953),(67,16173785143),(75,12550856818),(76,5302149175),(77,977394930338185369),(78,940939013525403961419945697309),(79,15436537977),(83,1117019163908825146),(84,55616786528941771532173456),(88,19109822904843713711790809726998298653),(91,1842004135311007754),(94,10201292833),(96,139100771557490),(97,48384350765126),(101,1053962723153895598),(103,6174670880),(104,124259512541298),(105,3948067152569081397327),(106,127008291610774),(108,1540278906819895321),(111,129207784546474),(112,12322888959833724805134),(113,13577312602188029493265),(114,463901001343385614),(122,1080949682677350433),(123,62126366629905),(124,85772108693537),(127,48383813427217),(133,517973337956999210),(139,12618090910408166268950),(140,14905419600110310195234),(143,1080966169043001376),(145,7584055313),(146,11806997166751857737760),(147,12081004712),(150,563012083009683516),(154,10200817688),(156,8389091376),(157,66528037625943),(162,1040455772025569454),(163,747805852612901954708832616486),(168,95665229684791),(171,8389091360),(173,1504280895992488006),(174,188024609235011),(175,1425454),(185,13355924648406880313355),(186,2515266397298923014271456770277404),(187,10994736881380184383498),(193,131951059927073),(195,12322934004626561294410),(196,76473265944736565080514675),(201,98967926169768),(203,113811266068646),(204,1135043459901522009),(205,1116995523670302840),(206,129206173704365),(207,96217603424401),(209,777520040665260331767813251119),(210,12766079240347209916483),(211,15089999657226100555808),(213,136900875149367),(217,747788327911460538984306098190),(229,15052993573043837698114),(235,1310735),(238,127005338443921),(241,56631426072614),(247,106394770266964405961097232),(249,1085496717980688557),(250,282280554242613596177798856738),(251,20771621605576233810990787261303758882),(252,12282405017),(253,544986138285670432),(254,6936818041063652671602),(255,12148170866),(257,1080994218401956027),(258,12282388594),(259,12550824050),(260,837769598330101875),(266,103916131229846),(267,102815746965618),(268,1585333595462623264),(269,7969808679346279465096),(271,193528072994848),(273,4612203994514123972650),(280,16375799922),(281,1139531116678127770),(282,1139544861982556253),(284,12282208401),(289,1085494517682487497),(290,138550948626464),(291,136351858475181),(292,1062978719843835950),(293,175925014822929),(302,517946396431958042),(303,927837191085932688),(304,113648325319798655489564776),(305,129207314825423),(306,433321934011076674869470167066),(307,623996741244247920398138277975),(318,1504264403250921486),(319,102266259202115),(328,129207382008013),(330,14228750536),(331,202317723697169),(342,156547503123609431374476603121202731696160),(344,132503365976118),(346,119311441690777),(347,66528037494816),(349,139103053766856),(350,76171477279255118197964914),(351,136903762043084),(357,127008761258150),(359,1121523315976298665),(360,136903627759817),(361,121510733349021),(367,136903761952921),(368,481935193277063238),(371,986406528176308338),(373,12214255649),(376,126448333938735),(377,1058466323519627465),(379,277330306866190676790396420130),(380,190223900958787),(381,1040449725315334286),(382,74962256293718162515812518),(383,411077715929231053555777641852316439298054),(384,4243233054552609906714),(385,123314123359377918959812633),(393,14765744242),(394,8121024600),(395,16376414322),(396,8523382166934332252302),(402,70730646931632093518160014),(403,76472712497364612953620594),(404,1630361895557537869),(406,2292159901028889035368039440465952),(408,129208119681138),(409,307042076882487431396084695084),(410,986402131404865678),(412,15906595021),(414,76170997623352613364146330),(415,129206643695786),(417,594245071879327059109264850984),(419,15089945614031377539106),(420,1139531116342493384),(421,1504246261309063182),(422,1504246261309030414),(423,1504245711217672206),(424,131953543487632),(426,8121122904),(437,8634062628076712706202),(439,7708211984171665776226566818062434),(443,132505379938511),(444,120410080764018),(448,9187537021625127215218),(450,117112015798416),(454,563012083009732650),(456,6862873409089941487648),(457,972895730301067417),(458,1139531116342476954),(460,124259244089458),(461,1085468127255675049),(462,120410819158130),(464,14295916658),(465,120410953375858),(467,14430134386),(468,14698569842),(469,100953275899619970961244239),(470,28723085344),(473,3154452512),(479,124259109585010),(480,986399382491603098),(482,1135043461982658745),(483,1117012560395837527),(485,109962371203209),(486,1585388572453232672),(492,1540279456911474758),(493,1540279456911474710),(494,1540279456911376406),(495,8523382168583801094294),(496,977399330801049742),(497,8523413693780991590574),(499,62128313196576),(508,995413729243398294),(514,2434136767347830231678982132613144),(517,1585329197416046624),(521,14497276117),(522,136354006221005),(523,119311374590104),(524,13208413748962376736809),(527,986406526230118514),(528,1558296054712647754),(529,12765664863547799822362),(531,1558295504352788506),(534,3959685149),(543,303),(549,2515266406971510306941989988876316),(553,8670956116774760267930),(556,76472638732920062094139546),(557,136354609979506),(559,68727262109756),(560,871585959134056323021737222176),(561,1585333594590093344),(562,827014676889565655717609332750),(563,284753715123569972545816076314),(564,12617998487),(565,481918149437308975),(566,66528037503008),(570,193520221225040),(571,193520221224992),(572,193520221159456),(573,193519952724000),(574,68723436568618),(577,549957784193497929607120731413282958934050),(578,194621209362531),(579,194621209395299),(580,129208120270962),(581,15705358563),(582,15436898419),(583,15705333875),(584,8892389088408227872910),(589,136901614207129),(590,1121520563573293170),(591,139102919426248),(592,103916399558813),(594,491568),(595,544979538531262481),(596,871610736320549318882520326214),(597,66196436950010233708871694),(598,9297996732713990045728),(601,1035946125620854898),(602,116562259992721),(604,1067469673812541582),(605,132503232192687),(606,120409074057386),(607,2176927492972508094490),(613,7933045809333962743950),(617,13282160193960348811304),(618,13282196222757367775272),(619,9150666051479267893455),(624,8892393607402762928297),(625,1058466322848104590),(626,136355549880457),(628,1058472920589369458),(629,393248),(630,70730646787462470421659686),(631,1945599024791339022),(632,1441288230401933372),(635,14315123812294747291714),(643,8670987641972487217325),(645,1062978719843696715),(651,129207382008015),(653,1135041810500321395),(655,381),(656,12349530272),(657,50033148035101),(658,13429788193594314162220),(659,1139534962686836850),(660,1085496717980852429),(661,517964540790104090),(663,1139539913509134509),(664,8855256894083166822423),(665,8634112174271495790767),(666,84672664223889),(667,1135037413930401964),(668,1135039063399170220),(670,124258908258418),(672,1585317102519705677),(673,427411269541433626037819477481425268195334),(674,1139547609016713330),(680,16174219331),(681,1121523315238363340),(683,8375664083211111284851),(688,9298276027367331127410),(690,14698152089),(691,12987453666284765151264),(692,14698094737),(693,563012081130143773),(694,134155586650226),(695,134154512908402),(696,113811467395226),(699,563013732679901244),(704,13724918087124272185396),(705,13724936101522781667380),(706,4125806661722910743014263376384913609589063714),(707,139104933027954),(708,1121520566325100658),(709,136905640812658),(710,1139534964968824946),(711,139104664068210),(712,1080966175620202557),(713,14161477815),(714,8043708243432174190624),(716,136354610241650),(718,684594975807381527),(724,14430150809),(725,1245217),(726,1121511768487010418),(727,4243233067197262110767),(728,9150666051479267647654),(729,136903627563122),(733,4464634540574997348384),(736,74961887160650264221007992),(737,8523229028602338467990),(741,76171182126832593576345648),(742,9150666053128802877545),(746,1441184319573041169),(750,432),(755,1751936541212622854),(756,12550611086),(757,1769950939722104838),(758,14315123789751604543522),(760,1823994135250550790),(761,1842008533760032774),(762,15089887040847405711394),(763,6125881982252345275668867631603802),(764,3449143),(765,14315123789751940145186),(766,2842939),(767,3547451),(768,37782916774058281973399612),(769,3186959),(771,12282282144),(772,175929444130848),(774,8375673092609590755485),(775,1711436585662906427),(776,14499591230488700059682),(778,14794739135668052885538),(779,104581233684353502224728123),(780,3187043),(781,12617998506),(782,279804675123404140096965189666),(783,1085496714558021798),(784,1040432681274695833),(786,4103505916690493054526937070523963172245274690),(787,990912329042026610),(789,3350827),(791,8855364976076176875535),(793,544999332760977440),(794,120410080772283),(795,3547439),(796,2271877479334687806636249575604240),(798,10738704537),(799,623994324019996184319509495980),(801,517249969341432039186687935647780430217282),(804,3547447),(806,517946946456313882),(807,1040455773099507878),(808,1017933926604423282),(809,3416379),(810,1558314196654440474),(811,9150404784419448447030),(814,9334998371030180708458),(816,32989308665882),(818,3547457),(819,1058470170803519662),(820,85216178167858),(821,3187015),(823,11843327642267988451354),(824,264949393987766175309473579014),(825,15052993570294320398402),(826,3318099),(828,1080983767806247005),(829,14942313105852063088706),(831,12618090910408166268998),(832,4612231017210124402720),(833,391856603189739542),(834,247615514018881117783834509318),(837,3246987288378746650656),(838,3514703),(839,1058473471284658290),(840,4243215057748501389391),(841,9298140877040802046033),(842,113809990828177),(843,175925820301344),(844,3514715),(845,68725584363552),(846,9298240006267967594698),(847,12349530226),(849,68723436552224),(850,1058473471284396146),(851,103366643630194),(852,1062978720179503218),(853,175925820129309),(854,14765744330),(855,8080646800015688802418),(856,175933739204640),(858,14905419600110645796898),(860,2454431560583041301546289728946210),(861,126457998663854),(863,9298001285247925452954),(864,10335035415),(866,1121520564580032626),(867,8855432564711244300430),(868,1053945129088696474),(870,2941275),(872,846853145309220565352855535686),(875,1139547610090455154),(876,3416427),(877,3481963),(878,563012079788089376),(879,9297807598024261525520),(882,7583686688),(886,9298240006267967594703),(887,12282232986),(888,128657021952174),(889,3416435),(890,3449203),(895,1121523315976560841),(897,563012083009585200),(899,491552),(901,14698569870),(905,129207314800733),(906,47834259308566),(908,139100771729565),(909,15089999657227509891106),(910,2028456387322359838346025126608906),(911,47832447205401),(912,1058459725644292241),(913,563012083009781840),(914,51509653890049695051188111275354030114),(915,1630427866859126826),(917,63779392602162),(918,66528037625944),(928,87971265175567),(939,1139534963089514610),(940,1058472919582457970),(945,9298240003512141242456),(947,1099007517198532722),(950,124259243843698),(952,124259512279154),(955,15167873138),(956,127243907139973097386860582),(961,14497276018),(968,1139547610090717298),(971,2028404386284037923462673126735878),(975,2214813719),(981,1058472920119394418),(984,102816485294234),(985,7505070978810781986970028349177906),(990,100616052613262),(992,118209245290641),(993,113652751979878864227467316),(995,810745801005662322),(997,1286297),(1001,517972787932512298),(1006,8634112154473641828406),(1008,1040449725315604594),(1013,963872582959571002),(1020,7505085835300621971024521898885170),(1031,1053960524197716082),(1034,124259243876466),(1044,1666451723256750181),(1045,1058448728514576498),(1048,986407080079573106),(1050,12282282098),(1051,10403053601),(1068,94909974701381909530165295),(1075,7261682063565781206096727329161263),(1079,12550750240),(1082,8043618171435868438560),(1085,8855364999164310536224),(1086,8855256873742201479190),(1088,136354006147224),(1089,1080977172481114166),(1090,4612095889977903546400),(1091,1504246261309063238),(1092,1504264403250921542),(1094,76171182131349937167130738),(1095,1116971880479072305),(1096,68725382709277),(1097,3383655),(1098,118761685926041),(1099,1117019161626460249),(1100,4026925088),(1101,1117024659184681049),(1102,68725584298016),(1104,29058531360),(1105,14497276114),(1106,109411771653779054783848495),(1108,3449209),(1109,1058460275534569670),(1111,96218006110353),(1112,136349911810081),(1113,102265050841121),(1116,6125901788082387373775800200724527),(1117,3088737),(1118,1058449279075868826),(1119,544999332492476448),(1120,74961444560395731504414752),(1121,11142315338119512449038),(1122,428),(1123,1035946125889749175),(1124,139100771688618),(1125,1360149213027319846),(1126,8486344547104082747565),(1127,3481959),(1128,126454307012641),(1129,6937391256114866212516770131591240),(1130,5906235424),(1132,4464580496829713006630),(1133,29058629664),(1134,12322888959833657188366),(1135,1139531116342124698),(1137,6457000000171308146714),(1138,3691397142),(1140,1058466873409683663),(1143,1630361895557636173),(1144,10738704526),(1145,1693419988130340967),(1146,623996741243946144036853047321),(1148,27649245216),(1150,8855401038963023216698),(1151,14765744338),(1152,26391433527334),(1153,118209782169742),(1154,1035945575932575886),(1155,127008090284239),(1156,1058448728514674830),(1157,11142297321521979711530),(1158,15053106169082238533698),(1159,1035927981598785678),(1160,1035941725963935914),(1161,175930249535536),(1163,1085496717980950733),(1164,1139539913509036205),(1166,842269349196808334),(1167,12618090910408098897945),(1168,1044962122311065775),(1170,37783396492987540009615392),(1174,113811198836890),(1175,101167352111273),(1177,3514721),(1178,2892097),(1182,14698094734),(1183,1053944579131490446),(1184,1040455770481967273),(1185,1040449725382910154),(1186,420),(1187,1139531116141191322),(1188,981863339888590894),(1189,3481903),(1191,1058448728716075162),(1192,131955220938833),(1193,138553096110173),(1194,1116978479696125980),(1195,3383607),(1197,1117012564556595289),(1198,3449175),(1199,3383639),(1200,14497276083),(1201,463901001410535438),(1202,1040432131183337622),(1205,1117010367546597430),(1206,2892119),(1207,3416445),(1208,1121496924475826326),(1209,113811266068650),(1210,14315123807345938333762),(1213,10738679961),(1214,12550668441),(1218,120409073827982),(1219,981886983817895994),(1221,113811198787734),(1224,1396179110363324454),(1227,3394556734617197617166),(1228,517249969260297448407461202620828797698114),(1229,8670987648019868508330),(1230,3416411),(1232,1085494517078286505),(1233,1040432130981970062),(1234,138548934582331),(1236,563012082002780192),(1239,103366643630231),(1240,277330306866150144393750085666),(1243,3481969),(1244,3154378769),(1245,129206173802669),(1247,7505115550092362133623752429551632),(1248,14429716637),(1249,8634058125027579388046),(1251,120407060586646),(1252,118208037339289),(1253,1053962723422486682),(1255,103366643867802),(1257,563013731270230048),(1258,3652689537967054733318),(1259,8486484158686758821927),(1260,14429937824),(1262,3959816221),(1264,102816753819802),(1267,837748700964577338),(1269,66526292607008),(1270,1121523315976511686),(1271,8855139785649448001595),(1272,14942425704639981224002),(1274,837748151007264784),(1275,13873086586885323587700),(1277,11142315338119445266446),(1278,136351723749409),(1279,2028466291749516073564784185065478),(1280,1135043460169924701),(1281,8670987648019868377263),(1282,9298145413631751454874),(1283,1040432681274695830),(1287,120960977617083),(1289,10201727009),(1290,1058470170803527855),(1292,14020088512500852293692),(1295,13208332681418425950255),(1296,128657558978720),(1297,1085496717980590253),(1298,62128581705807),(1303,14698561738),(1305,911198831170329092483483123760),(1306,534850550051423518200377278608),(1307,1040450275608436886),(1309,103915594293390),(1310,96218677321870),(1311,11585073225236054728730),(1313,13355960682153647882282),(1316,563016479982411856),(1317,175924612169745),(1318,5030631863957386563715866889134251),(1320,136349844701274),(1321,131953073455153),(1322,131951059410991),(1323,170435509936150),(1325,1035948325248549047),(1326,1035946125889749142),(1329,3449191),(1332,114363102478511),(1333,120410617782426),(1334,14698070158),(1336,136351858401432),(1337,255041945181199821217651351566),(1338,486447589735653418),(1339,113813011087535),(1340,9298104854843604205600),(1341,1035928531555958934),(1342,15053101674829869383732),(1343,126456119541920),(1344,981870490338172944),(1345,10738581527),(1346,103366643630222),(1347,1085494518957334697),(1348,8597218666330316988586),(1349,120960977658043),(1354,1058466322915647686),(1356,68727597850712),(1357,6174736416),(1358,8560329705972183711912),(1359,481935743771099215),(1360,68725584314442),(1361,1414224295265525810),(1362,127007620407462),(1364,1058466322915647630),(1365,175930249314333),(1366,120409141239986),(1367,8670992143371883397274),(1368,13356005721448725102666),(1369,108202661326189092844003375),(1370,508963937866612768),(1373,1040449725517127830),(1374,113811735830682),(1376,416),(1378,1139539913509396685),(1379,393241),(1380,114363102445713),(1382,96217536315537),(1383,76170997447705630625464474),(1384,120407261945998),(1387,175930249486368),(1388,12282183822),(1389,14429667470),(1390,14698602638),(1391,120407060521102),(1392,6174736409),(1393,1657386792527913033),(1394,136353804386393),(1396,175929444081696),(1398,12550840477),(1399,424),(1401,9298212975317508284491),(1402,13208413754460270772294),(1403,1657386792527921231),(1404,1585335794150318160),(1405,1085494518957400233),(1406,1396146124410445865),(1407,963883580156223566),(1408,1053959970750283865),(1409,14698602656),(1410,9298140883638609731611),(1411,32989308600346),(1412,1121523314097250473),(1416,1080947483117223969),(1417,14698340385),(1419,10335993889),(1421,1666456664415027250),(1423,226502549700625),(1424,12013797530),(1426,3514711),(1427,31133086873890274567962641),(1431,113259361976353),(1432,74961333870937287085834423),(1433,871585959134110393705593700384),(1436,1657386792527716399),(1439,1058442131310518414),(1442,120410617364573),(1444,454634856505781752285016908601761049657410),(1445,9298086840444423700512),(1447,119856431841313),(1448,12282232989),(1449,128653061865505),(1450,14497276102),(1455,1504253408134668358),(1457,9150666051479267508390),(1458,1135037413930401981),(1459,1012735900393213761054998544407),(1460,100616052621465),(1461,8707921672960638042284),(1462,9298240006267967209642),(1464,175930249535520),(1466,1441220604195110944),(1468,63779392733266),(1470,113811803005103),(1471,842269349196734606),(1472,13355924648408021327914),(1478,124806650757288),(1479,1080966727188471920),(1481,824254950418817166),(1482,62126433886240),(1483,9298122869241979469856),(1484,1053921485226065969),(1485,8080367507011749019670),(1486,563016481593065532),(1487,1040449723772100783),(1488,1396179110363324438),(1489,1139513522210095258),(1490,6937153602761000305435512970862614),(1494,9150620988537844391975),(1495,23689920537),(1496,413),(1497,1135026962529230864),(1501,1080983771161509969),(1502,9150666037730405482528),(1504,14351922710003631538191),(1505,206716307021912),(1506,119857237147681),(1508,309515236398254127625273671714),(1509,127005942538286),(1511,10470162465),(1512,206716307046487),(1513,13208332681419566997542),(1514,896344759624742151614636867626),(1516,1085463728604979342),(1517,113260167282721),(1518,111829881506892948957519927),(1519,1135035763588415581),(1522,113648177709826069249294394),(1523,9150639005135377129515),(1524,8855491099955487432747),(1525,131951596797985),(1527,1117005967486820430),(1528,1116994972370542650),(1529,684626316318416912),(1530,106394622638973023098208288),(1532,1135043455740772441),(1533,1135020366264770638),(1535,175929444237359),(1536,1135024764043100249),(1537,1035911484024758359),(1538,8855364982675931365464),(1540,9150553451042148909206),(1541,9298212957725321977899),(1543,1657393389933256721),(1544,563013732679901276),(1546,1080981568514555993),(1548,963872585039945786),(1550,9150422813659686715424),(1551,14698340512),(1554,1117024663345430617),(1555,1117010367815032890),(1556,1117012562409136157),(1559,12322934004626561294350),(1560,131951865233441),(1561,102264782405665),(1562,544999332760969248),(1563,12987588775371151704143),(1564,12550611089),(1565,116010759012502),(1566,932345738918305937),(1568,10470228001),(1570,139100771582109),(1571,8670987648569691291822),(1572,115458788237401),(1573,8486322008206566809616),(1576,1058456975590146147),(1578,8855473083357954695207),(1580,128653330300961),(1581,14429937697),(1582,96768432914478),(1587,1585317101915709472),(1590,1040451924875927702),(1591,184174372323360),(1592,102814874517649),(1593,8782530966338483356790589680271374),(1594,353),(1595,66526628208720),(1597,846779546229489707),(1598,4169360520860974448654),(1599,483357),(1600,1589833896957722674),(1601,1053962723153895575),(1602,1040455772025577647),(1603,12765664862997775466522),(1605,8855283929978474725434),(1606,8855274888140710928435),(1607,123616354638624696366809105),(1608,103367400792108542871592982),(1611,62129386946608),(1613,343),(1614,63228495937586),(1615,63225878470678),(1616,127558851780647),(1619,335),(1620,1058466323049865370),(1621,1585335794418778144),(1622,58830449360938),(1623,1548320),(1627,1585329197147611168),(1632,68724845707293),(1635,465522895143708307142464802077541291606022),(1636,14315123807346273828881),(1637,8855473046524315656291),(1641,1058448728514699406),(1644,563012083009577008),(1645,684626314170916880),(1650,8523413693231168676015),(1651,1540278906014588953),(1652,13892968608),(1655,277330306866150144393750110242),(1656,106394770266968804477763616),(1658,7583563793),(1659,9150666037728257966112),(1660,1135026966689980494),(1661,138550948626493),(1663,12618036865563303231567),(1664,644071375254183978),(1665,846820506821127387566534443087),(1666,1080966170586767418),(1667,55497419007054343473973257905663180870),(1669,1080959577744703520),(1670,1010265462141132818458998226976),(1671,517963990832963606),(1673,32438747373585),(1674,481918149437284378),(1675,1657386792527716369),(1677,1657386792527724591),(1678,136349106503713),(1680,1116981226327212048),(1681,3800385095994014294027),(1682,8634112156672665083962),(1683,91277847448039477437923375),(1684,11745304721),(1687,120406188081185),(1690,8670987641972487307438),(1691,9298239938636793921578),(1692,129207314800791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564807 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2004178848907c5 0x202c0d5881102ba 0x89413f81511936 0x2643ff80010f6a) (w 0xd2417986ae8003 0x69204cc3a3063e 0x200c46286990122 0x546000804515ba)) (q (w 0x1c5434c807b0349 0x200c15482a5118a 0x69600081511002 0xa944c5807b0e29) (w 0x40a888010552 0x3b407886aa8357 0x177438a866500f6 0x2fc064877f0fce))) (q (q (w 0xa9402281a50356 0x54440080010552 0x402587fe8003 0x31ba000c087101a) (w 0x1dfc444836701f6 0xa9c152843508aa 0x14bc4a08126810f 0x1224446817f0eae)) (q (w 0x6962ef881082a3 0x262c03480670f55 0x71624480d08357 0x30e15482a50185) (w 0x25c2129c5df1025 0x20443af827b840a 0x1ec1ec815d07ee 0xa944a2871512ba)))) (q (q (q (w 0x200400087cf0552 0xa36244877084ff 0x231a14ec0010f9e 0x9fc00087cf0746) (w 0x2ac412942f1868a 0xaac178829d1016 0xa9c44486870db2 0x23fa129c2a5101a)) (q (w 0x202c5588813010e 0xa9c44486870db2 0xe8c155880d054a 0x2bd4404828d04fe) (w 0x1a2453182531022 0xaac15382a51112 0x21e40680010f9e 0x1ffc13f83a304c5))) (q (q (w 0x21c3ff880f010e 0x21e00087cf04fe 0x107a129c5e11025 0x43e78095018e) (w 0xa3604489c684c7 0x3ec080877f0ebe 0x86214ec0010f9e 0xa742a8815d12da)) (q (w 0x20040438313086a 0x77c0dd408784c6 0xaa41538aa082bb 0x21c40185e11026) (w 0x177c17c881284c7 0x21c4018ac1133a 0x8143f08a7a853b 0x43e78095008a))))) (q (q (q (q (w 0x2bd2178c27f0ffe 0x2bc40484270d9a 0xa9404a890305f6 0x1f3c15482ab054e) (w 0x200c131880d0002 0x204413f87ff010e 0x203402582f1053a 0xe94401404b84c6)) (q (w 0xfa40d288130876 0xda44cb868b07de 0xbc07881070e7a 0xa9c152890301d2) (w 0x21e00087cf012a 0x21c1b484030d15 0x27243af82a7054a 0x3a4083873d01e2))) (q (q (w 0x43e780950176 0x1144dc87b4810f 0x3c448180870ffe 0x2ec07481070e7a) (w 0x21e00087cf012a 0x6960008b510f9d 0x1d7c59283f707b1 0xa940d28105118a)) (q (w 0x21e04388010552 0x12c15482ab1939 0x2244b8804b83d2 0xfd41fb88110ebe) (w 0x30e00087cf0186 0x69615582a503c5 0x1b9414582531019 0x20244b287b50e0e)))) (q (q (q (w 0x12c11b8129034a 0x3ec0618801012a 0x43e780870efe 0x12e09f815c8003) (w 0x3b2043c60d03f9 0x15e44d840c3820e 0x5220aec5a50b46 0x49a0d2c90919a6)) (q (w 0x5fc669891d0f62 0x115c1de83f883c7 0x98e2018a9a84a7 0x1a6c54d869310f1) (w 0x9fe5d886b308f6 0x33c460a837519b5 0x9fe5d886b304fe 0xa76000829b0659))) (q (q (w 0x73c0e98175087a 0xf8c0498c6c854b 0x2ec11c825e854f 0x3cc355425f811e) (w 0x3f607e824a81e7 0x12244188ac509d1 0xa542748a368553 0xbc61d383e88557)) (q (w 0x29345b5813f024d 0x178452642f38bc2 0x10f42b342f58566 0x16ec3878bbb1266) (w 0x3740098cf70b3e 0x58405280f10b9e 0xbd409384db02c6 0x15cc17986a50986)))))) (q (q (q (q (q (w 0x14f43b381ff00c2 0x1ddc1d388150eda 0x177c178888107de 0x1aa418d833b066e) (w 0xaac15980df0a5a 0x296244858d0552 0x12241d383990579 0x21e45b887f681bb)) (q (w 0xbc41d3805282c3 0x2082029c0a501ba 0x45e040a58dca 0x5941288c8a81bb) (w 0x8342fd80dd0362 0x315411484eb03d2 0x1b9442987a90fbe 0x252c4a285f9014a))) (q (q (w 0x296383827115de 0x20d20b1c08f01d9 0x8fc497420d8286 0x442c78766847f) (w 0x7a42b9856c8023 0x4545e987a48553 0x300c41742ab821e 0x2d2c1b48cda85e3)) (q (w 0xfd423d42f3972e 0xbe61fb847a85eb 0x14da17dc0010e39 0x46c0ef85550bc2) (w 0xa4c0be861a860b 0x18bc52981ac865b 0x1644383433782be 0xdee5c786c88677)))) (q (q (q (w 0xe660638091083d 0x2e6a1d1c60f10f1 0x20cc0638531182a 0x7a469b43bd8732) (w 0x32b423f853d0f22 0x262c436815f17d2 0x25421e9c7f71952 0x20c06783d30a6a)) (q (w 0x10bc21a8433060e 0xef61d480c7077a 0xf4e2b9851f0b8d 0x10d42b985870745) (w 0xe8e1d480c7085e 0x25bc1d18b210add 0x1fdc06383a91582 0x16421d1c3bd01e2))) (q (q (w 0x5840fd83bd91be 0x21dc10c86bd0cca 0xea4063842f086a 0x30c41d183991066) (w 0x5861d480c711be 0x1c1c078856517d5 0x1fdc0b0887904f2 0x15bc13c83d282c3)) (q (w 0x1fdc43c83a9040a 0x15146128a9a83f7 0xb9c217843503f6 0xea40b08205018e) (w 0x14f20b0c1611626 0x10cc0b08207155e 0x1f1a0fdc0c70752 0x179411081951612))))) (q (q (q (q (w 0x2ab436484bd064e 0x15bc1e4829505ae 0x122c4e58a6b085e 0x81c1d4853d03f6) (w 0x2faa0b0c0c702c2 0x134a0cac0f112fa 0x254425541fb8daa 0x3bc0788109005e)) (q (w 0x1bc03380c7183e 0x12ac41042219042 0x3c40778951005e 0x18456680c70152) (w 0x84c08e806f00ce 0x14d2173c1610412 0x1e3a193c067018e 0x2a40828a550baa))) (q (q (w 0x2ec432d83270e9a 0x47410982e702be 0x19c03082210412 0x30da030c1610fee) (w 0x10bc21a80a9982a 0x1bc0638bb10d66 0x296a030c0611042 0xf7c52e420987be)) (q (w 0x1bc0338061018e 0x29ac1fc842e80c3 0x1bc06380670443 0xc9e4c5815e85cf) (w 0xef41ccc27910f1 0x21b43fb846b0747 0x32a403381e9064e 0x18603780c700c2)))) (q (q (q (w 0x1d321dec0c70ae1 0x2c5c4c280411372 0x18403383bd02be 0x2c5c43743bd818e) (w 0xf26063806700c2 0xcdc07481090151 0x231457789331296 0x19c1e4816502fe)) (q (w 0x272c4108a0f086a 0x184063806f077a 0x60c10f406185ce 0x60e16b8a9506fa) (w 0x142414085ff1545 0x1e3c19c88790df2 0xf0414a82bb0ac6 0x1fdc623818308fe))) (q (q (w 0xe7c1c4843502c2 0x21e20c1c0c70852 0x8422a84f50b7a 0x4c405889d50f1e) (w 0x27ec2b1818d0256 0x252c36d86f31186 0x2bbc560872b0b5e 0x21b45f4830108d6)) (q (w 0x10a419a802f0306 0x31c42987a90712 0x57c0b087f703e2 0x123c0a240b18002) (w 0x10cc1ab81611952 0x8041bd4281818e 0x4a44fd87f70577 0xbc1ab82810982))))))) (q (q (q (q (q (q (w 0x123c436843302be 0x31c6548aef1296 0x15642e3428182c2 0x113c43c8cfb10b2) (w 0xb9e3fb8435089a 0xc641658a530061 0x252c32982e7052a 0x2bbc5608cad0e2e)) (q (w 0x57c1408be91762 0x10cc183842f14d6 0xaec0b0848f10da 0x57a018c0c71952) (w 0x12046568be9157a 0x31c654886d10ca 0xd5c49f42cb82c2 0xb2c0188c850286))) (q (q (w 0x123c21983070576 0xc60b080c71952 0xe5416989ef10f1 0x21dc1b08c768577) (w 0xaec16b86ff06ba 0x31c21784350502 0xa0615388330fee 0x143c2de85db10f1)) (q (w 0x10c42b9830709ea 0xa041c480b10e56 0x2bbc13886b30db6 0x123c5f4846b1762) (w 0x1fdc0f880c710da 0x3202058c15f02c2 0x311c1c4818308fe 0x31c05885171952)))) (q (q (q (w 0x2c60b087f703e2 0x60e03480c71315 0x1bc55682711a16 0x1a402089848503) (w 0xa9c58b8280854f 0x2c5a140c069018e 0x258c43242a7818e 0xa040c1815f0162)) (q (w 0xb2e017870a8577 0x57c436843f1185 0x92c49a821e85cf 0xa9c11b84b7152a) (w 0xaec24684350fbe 0x29541738c470a2e 0x60c0af806f00d2 0x1d340b082810fee))) (q (q (w 0xbc4fd421f8596 0x1aec0948319054f 0x1bc1cf8069046e 0x1fdc436821f02be) (w 0xa040c18aef1296 0x2c466585628577 0x1bcc15d87df03e2 0x60c1c4886d1582)) (q (w 0x2c60b082810fee 0x87c058804109c5 0x60e01880b1818e 0x31c05888df1a6d) (w 0x1f7c0f8846b0b22 0x5840af8be90306 0x31c0588ca910da 0x1ac40dc41838fee))))) (q (q (q (q (w 0xe8c078825702ca 0x19044ab86530cb6 0x1ec49f8129045e 0x32a4496898b008a) (w 0x7c40c180c70162 0x1f7a0c1c1610fee 0xc605881830062 0x9c438380f119d1)) (q (w 0xef401880c704d2 0xc403086c88307 0x31c0588ca90306 0x31c03082688063) (w 0xd840df805a80c3 0x654657806080b7 0x1dbc60a80fe80c3 0xe7c14a40b18e9a))) (q (q (w 0x60e169842f0522 0xc406380930411 0x115406d4093874a 0x9c4039810510f2) (w 0x196c383833b16e2 0x31c03087f71762 0x1ce0638083162e 0x111c0e083650685)) (q (w 0x2a44ee82f90886 0x57c12f83b30f1e 0x1a5c35980311042 0x2ec432d8c1f01e2) (w 0x1cc3b780610fee 0xbe2054c0931066 0x20cc054819f12a2 0x23c60f80f10126)))) (q (q (q (w 0x2ec43598031018e 0xeaa049c0730ede 0x3fc41980a987de 0x1d344a8807b0a62) (w 0x1a34410810710fa 0x13aa06dc76f118a 0x36c581419594aa 0x14c407988330f1e)) (q (w 0x1cc3b7809310fa 0xc40638bb10cb6 0xc60b080610fee 0x25142fc8c550459) (w 0x10407340618fbe 0x2c7c0af40738212 0x25ec0788bb10e9a 0x1642049c08300e6))) (q (q (w 0x41409280470bd2 0x196c07480f10212 0x24e04180931762 0x4144a88679019d) (w 0x262c56680e901e2 0x24e04180310126 0x31405d8c310675 0x24402940938126)) (q (w 0x19e407a847680a7 0x3d608388ae81b7 0xf12092c3891635 0x15bc27385b30cba) (w 0x1e0c34f8205101e 0x3c44e04161874e 0x1dbc079878e8373 0x8265d8865b0126)))))) (q (q (q (q (q (w 0x1a5407480f10329 0x82405d898b02be 0x57c0df8196843f 0x1d3458880fd0546) (w 0x8b43c781290d2a 0x36a079c76f01e6 0x24c07940db982a 0x2ec432d806500f6)) (q (w 0x23c3ef85dd0c92 0x6442924065843e 0x22943718655160e 0x2fa433d8685016a) (w 0xb0c16482fb10da 0x45c2a087ab0716 0x305403080d919ce 0x93c3b788530f52))) (q (q (w 0x2c945d886b31042 0x2bbc36d88c50d32 0x411288330a62 0x22bc034806702be) (w 0x210c05d806501d2 0x2c404989c10062 0x19441080931382 0x1a5c6478302816b)) (q (w 0x41c3a68ac71496 0x2ec432d80b501e2 0x24c3b788530f52 0x19441080311086) (w 0x3c45a840b58002 0x24c11c80b081e7 0x2d43ef80651042 0x254405488d48163)))) (q (q (q (w 0x1a3407980b10472 0x2d43ef808f118a 0x82403288210176 0xa0c143834280cb) (w 0x1c1c1fe840106c6 0x19e460280cf0766 0x20840238c710f1e 0x3bc01880930ede)) (q (w 0x1c40af8091018a 0x1943fb89d901e2 0x2a402081948153 0x57c04880c501de) (w 0x1fdc4ec80f100e2 0x31ec0d840a980ca 0x1774383863704e2 0x21e438c86788163))) (q (q (w 0x8045f5869b1536 0x1943fb80311086 0x2d604980a9182a 0x1c6443c8beb0d35) (w 0x3cc5d780da81e7 0x343c10386a704e2 0x20cc60a80b50a62 0x1dbc01888430152)) (q (w 0x1943fb80c50126 0x216042827a80cb 0xa049c0010ce1 0x42f840038002) (w 0x2d600085f28153 0x112a06dc0010c49 0x433d40f38002 0x45e000897481fb))))) (q (q (q (q (w 0x179a0cbc0010ce5 0x42f541b18002 0x87e0008b668413 0x2d22127c0010c85) (w 0x4156427b8002 0xa0e00086b88503 0xbfa143c00113e1 0x448642918002)) (q (w 0xaee0008796855b 0x2662161c0010665 0x463942c98002 0xb9e00084048597) (w 0x33220e5c0010395 0x430e42ff8002 0xcce0008d0c8633 0x5a181c0010605))) (q (q (w 0x400440178002 0xcde0008bc88013 0x13da19cc0010a85 0x6fc0dd40018002) (w 0x1c40af436582be 0xe2e06286a686f7 0x17219ec9190679 0x46c0a4405d80e2)) (q (w 0x52622489d280e3 0xe564398b710fe9 0x33a1d1c3e710f1 0x24f4600432b8656) (w 0x72a1d3caf311aa 0xc2446a83ab843e 0x221c0178a6d1092 0x217c03d8ca701c2)))) (q (q (q (w 0x20e416383690f5e 0x9ec27383a68767 0x221c5af89ff005e 0x33c38a80e1006a) (w 0x1a0c59383f1194e 0x1ebc42f82c70766 0x72a01ac3691072 0x87e1ea821f16be)) (q (w 0x9ee2d1855b0455 0xe9e04781610965 0x9620b9c31102e5 0xa82188c257003e) (w 0x6c42f643b38cde 0x30e04180c2877b 0x96e12d85fd0845 0x29d21e0c07b045d))) (q (q (w 0x2408543c58a22 0x614038893e8013 0x42e145870680e3 0x1f7a06ac09101a9) (w 0x170c5034185991a 0x1fec5f886328517 0xf4e4d885a08793 0x1a341b1832b0695)) (q (w 0x53431c432b918a 0x13ac114827304ea 0x84c2b7434b853e 0x12642f64213843a) (w 0x59c0b6855f0362 0xaea0d8c11103e2 0x964583816702da 0x2a7210ec5dd0bfe)))))))) (q (q (q (q (q (q (q (w 0x4a411742598912 0xb6616c829487ab 0x1d4a1ecc2870231 0x40c3a443df8206) (w 0xff649f815e87f3 0x6ec0de81590325 0x10160788b028803 0x120c05481310451)) (q (w 0x2f0c52e8afd0946 0x1c141f7840f1162 0x1bd42ee86491762 0x59c0b6815f128a) (w 0x9740f883010222 0x57c03680af0116 0xd3402d81ae82cf 0x23142ee868d0c6e))) (q (q (w 0x28c16081270052 0x29fc59881290282 0xbac0fc86070a42 0x57c45980f102ce) (w 0x2f6c017808b159a 0x103415a8409081e 0x2f3c0368041112a 0xc3462c40299882)) (q (w 0xb04462868d069e 0xa4259833107da 0x2f3c017804117b6 0x2f140368c410116) (w 0x33ec3264029880a 0x3c401480ec80b7 0x3c40748c410116 0x241a014cc410116)))) (q (q (q (w 0x6e401440a387de 0x59e021815e8053 0x57a0b6c5f5032d 0x316c01441b983c2) (w 0x78608389c08053 0x7e61f583e107d9 0x2d4c07d863d0f19 0x33a40af42b581e2)) (q (w 0xd3e1d288a2869b 0x32b2115c6490455 0x212200fc01f0042 0x57a010c7851122) (w 0x2c240af417982f2 0x1f5434887da87c3 0x9e434044058fa2 0xd542df87068813))) (q (q (w 0x78c0af440d9536 0x21c14981fc83c7 0x257413d83da810f 0x57a13dc8a90bf2) (w 0x19ac000415182a2 0x2c9433f82e511a6 0x64628a9b11aa 0x2e92172cce502bd)) (q (w 0x1f44ae83db9a1e 0x57a202c405128a 0xe3c3f6440f942a 0x10462af855d03e2) (w 0x12b220fc2b71085 0x1182212c7ed184e 0x76c466442798ea 0x20741f3886483b7))))) (q (q (q (q (w 0x21c418681868853 0xfd461283c7104a 0x1bcc0c287f88863 0xdc446a41859582) (w 0x110e4b58882887f 0x281a223cc2710f5 0xadc43444018802 0x113615982dc8897)) (q (w 0x21a4438836701a5 0x34e412884710ee 0x113e67f82c70951 0x211c43b886906ce) (w 0x113c5a74451904a 0x254446a83f9165e 0x2c943468bb10d66 0x2a7c41243f9918a))) (q (q (w 0x11561208620889f 0x115e20582191049 0x2d624380b50d85 0x216a241c1e90451) (w 0xa2c20044a99786 0x7c41a544018286 0xf4e14483d28697 0x2360468c3b1891)) (q (w 0x12ae423895b0d01 0x209a051c0a30015 0x1ff2257c7e916e2 0x2fba26fc7fb1532) (w 0x1a3a046c825011a 0xefc14a82d709b2 0x8162448529040a 0xa9a1dfcc271955)))) (q (q (q (w 0xa9e260835d0252 0x23e20aec2ed02b9 0x241c61344f783aa 0x241c00544fb87de) (w 0x1fea28fc3ef07ea 0x14a627d852588da 0x1fda200c40102bd 0x111423c45298a52)) (q (w 0x11245ce436386c6 0x11e63fe877d19f6 0xf4a296c0a90c51 0x1c1c38283ff050a) (w 0x15d43cd8bb109be 0x2a1e9c7fb0ffa 0x11b441283f5011a 0x23641288210286))) (q (q (w 0x9d413981d30e49 0x122419886508a5f 0xb5c1be83588a63 0x86422b887685af) (w 0xf961f28c3a8a6b 0xd2a1e9c3d309d5 0xd2e3f287af10be 0x14de24a849715ed)) (q (w 0xcca297c52f053d 0xd8c231819707f6 0xcce4d88314832f 0x150608788cb0f51) (w 0x236a2a1c6dd104d 0x1b4003454584f2 0x15e4152454794ba 0x13ac14f8be507f6)))))) (q (q (q (q (q (w 0xffc06d42a58a4a 0x36a2a4c6e707f6 0xf9c205846307f6 0x1fb22a7c53706ce) (w 0x1e6c3fd87f7054a 0x2ec4382865b0fde 0x13ac372852e854b 0x212c3d287db03e2)) (q (w 0x17e45d8865b10ca 0xffc164452f928a 0x10ec44e869b07f6 0x13ca164cbb10e2e) (w 0x13ca1fdc16b0a32 0x2ad20b5c16b031e 0x1f0a0c7c37503aa 0x49a1bac5f50e02))) (q (q (w 0x189a28ccb3f1726 0x32dc20583ef086a 0x156638982188aa3 0x125e24c84970b89) (w 0x2ec41f38549019d 0x21a464888468a93 0x2bd40218c508ab7 0x10e1ac835b0582)) (q (w 0x159e3f6889d0ff9 0x1ff22b7cd050fd1 0x1fb42b7889d0bbe 0x161e1f284c08ae3) (w 0x21aa2c6c15710e5 0xe343d7458f88fa 0xe3608881150f4e 0x164623d8cab1775)))) (q (q (q (w 0xfa41f5839705b1 0x241c203805485b3 0x105427440558946 0x1a4033853c872f) (w 0x101e46182b487d7 0x2d2127c36d049d 0xffc21f40b5822a 0xdf41ce8348822b)) (q (w 0x1acc4498043096a 0x22021c31f0ab2 0xb3404940098446 0x13b426481ed0012) (w 0x1fbc0998867045e 0x1fd43e687f30f36 0x264a28a630bf2 0x7b601e82090c09))) (q (q (w 0xb3600c8209800a 0xd263f684fb0959 0x24cc54d82190145 0x15d416440a3918a) (w 0xdf61c78aa08593 0xe763f683bf0ff9 0x25421dfc4350625 0x10fe5de80cf0f82)) (q (w 0x102c16385371a0d 0x12b61f983f106ce 0x159a25acbf110f5 0x16441d144e98ade) (w 0x14d467c8a0107ea 0x10dc08a800e8747 0x209424084c50872 0x207440c88171042))))) (q (q (q (q (w 0x2a007c94514c6 0x30a408ac551095a 0x1b9c34684e70a46 0x24cc20583671762) (w 0x33e410c44ed918a 0x2743c744fb904a 0x102c2b78bbb10f2 0x24cc34c8953019e)) (q (w 0x1c5c2ee85ff118a 0x2fc443a409d9762 0x11436386ac8a47 0x241c44b4551863e) (w 0xb4402a455987de 0xb46534815e80ab 0x21222b3c5a50ff5 0x2bfa2c8c775123e))) (q (q (w 0x1e02179cb4b05e6 0x1d54399895501fe 0x364681876081ff 0x1fa41b48cc08b2f) (w 0x167e3fe873b0efa 0x3fc5fc844917e9 0x156457240ff9696 0x156603f80b48893)) (q (w 0x57a285c50f0a15 0x5ec0af413d827a 0x5fe0bf815e82f7 0x57a023c1a1008d) (w 0x6ec0af41b7836e 0x77e0ef815e8377 0x57a0c0c1a10301 0x50c0af41bd837a)))) (q (q (q (w 0xfe01f815e8287 0x57a0dac1b502bd 0x4fc0af4045808a 0x7660ec815e827f) (w 0x57a283c50702bd 0x28ec0af45a194ee 0x169e51e815e8b4b 0x2a722d7c1a10de1)) (q (w 0x26840af45b38342 0x16f6390815e8b77 0x199a2e1c90f02bd 0x6840a245c58342) (w 0xf8e0d083e2828b 0x57a2e3ca0302bd 0x2df40af45cf9446 0x15e02b815e8baf))) (q (q (w 0x57a2edc9a302bd 0x24840af45338a66 0x17ae5cf815e8bcf 0x2daa2f7ca8702bd) (w 0xe040af45f18342 0x17ce5bf815e8703 0x311a2fcc1a114fd 0xe6c0af45fd8342)) (q (w 0x7f60fe815e8737 0x1b22167c2cf02bd 0x12440af46058342 0x1836544815e8923) (w 0x57a307c8af02bd 0x253c0af4613917a 0x18764e1815e8c37 0x57a19ec33d02bd))))))) (q (q (q (q (q (q (w 0x24b40af462192e6 0x189648c815e8c47 0x57a065c1a10195 0x2b340af46278f82) (w 0x26e04d815e8c53 0x57a25dc4bb02bd 0x34a40af462d9222 0x18c65ec815e8c5f)) (q (w 0x34d2319c82b02bd 0x2b3c0af463b8342 0x17062e0815e8c83 0x57a0cdc19b02bd) (w 0x187c0af419f833e 0xbf617e815e8c3f 0x57a321c8e302bd 0x7740af426584ca))) (q (q (w 0x76e0ed815e83bb 0x57a02ec05d02bd 0x12c0af41ab8356 0x21e043815e8097) (w 0x97a0d2c1a502bd 0xc140af425f8342 0x836106815e860b 0x57a07ac0f502bd)) (q (w 0x1c40af445588aa 0xa2e145815e80e3 0x57a0d0c1a104b1 0x10fc0af42598aa2) (w 0x146628c815e887f 0x57a11fc23f02bd 0xa4005408d811a 0x3c40eb80e082bf)))) (q (q (q (w 0x348c2ac40e182be 0x49447441d79566 0xb5c16941258bfa 0x23d2092c125063e) (w 0x7410442d387ee 0x11fc5ee848885af 0x51422683208aa3 0x57c2a443218b8a)) (q (w 0x1744356444d8276 0x1566246831f0a06 0x4a409980450375 0x14bc32481bf0452) (w 0x7c411285dd09d6 0x4ec3fb42a5854a 0x321c51945d18fe6 0x1414286850f060e))) (q (q (w 0x97451f81650536 0x17fc03d8b17015e 0x177447286e70d32 0x57c2468bb1118a) (w 0x57c2e8864583e2 0xa962ac85b9054a 0x2644275812906c9 0xd321b2c5dd0c92)) (q (w 0x1141b24647820a 0x2ec432d86090c97 0x8bc00d82088ca3 0x72409989631216) (w 0x194408180bd0c8e 0x17743c986370c92 0x21dc43481f118fe 0xa943fd87ad108e))))) (q (q (q (q (w 0x1fa2152c3450ab2 0x1fcc3fb856f089a 0x36c14e444d8fde 0x23cc17183b70932) (w 0x2544018849f0e5a 0x9cc5628365007e 0x294275829f0a5e 0x12342dc84e7044a)) (q (w 0x2ec438286e70cb6 0x17743248229021e 0x3c42b240db83e2 0x239406d815f0b3a) (w 0x152439f40db83e2 0x19447981d50932 0x14bc1b2803f12a2 0x139c11280a509d6))) (q (q (w 0x19145d887050b72 0x16e4273844d01b6 0xfc3a840db854a 0xa76275836503aa) (w 0xb8e43b8225014a 0x11442ad83090755 0xb1c183804d108e 0xb8c0af88b1030e)) (q (w 0x2314359868d164a 0x21dc4348bb106ce 0x1fec3d6885b104a 0x36e2f082a501b6) (w 0x1b94152c6270e75 0x57c00584f717e2 0x1fcc2e88bb10e5a 0x2a171c7fb0fee)))) (q (q (q (w 0x11da021c0990086 0x261c5f885671176 0x16204cc1e10c4e 0xd840dd81070102) (w 0x11dc17a81bf130e 0x1c3c33289330546 0x2c3f58bd10e22 0x63c39d80430132)) (q (w 0x1fcc3fd84c501b6 0x3c41a64043808a 0x197a021c04300b3 0x1fec26286090ef2) (w 0xd842a540818266 0x1c3416089b706ba 0x1fac5e889f511b2 0x204014815f0206))) (q (q (w 0x131402181330392 0x36c3f987f70ff6 0x1e0c0054043868a 0x19423682b707de) (w 0xdd204cc0db0103 0x1c140e981cf04e6 0x63e5d884eb0e0e 0x2a0a1bac0590131)) (q (w 0xcec0308041020e 0x65611286e5032a 0xec400643ab86ea 0x184437e86770b06) (w 0x9d4139844d8c2a 0x133c2688bff0f4a 0x4ee24a83f50276 0xd54592865b00ca)))))) (q (q (q (q (q (w 0xd144628bb1062a 0x16e4228c15f07ea 0x10c06d83750756 0x754690834c86eb) (w 0x2ec432d84eb0d56 0xdd443b804300b2 0xeae37288768087 0x40402080c30269)) (q (w 0x10c1d58d1d1162 0x1a34070404386ea 0x18a41fc40e1918a 0x4d41bac0830aca) (w 0x57c078810107ea 0x183a04cc0430132 0x1e4c3a88d210176 0x11de0c882c287f3))) (q (q (w 0x38c68b8707098e 0x13b41da83f903aa 0x2ec467b80cf0dce 0x21dc412836709ce) (w 0x10c43480db0b72 0x21a41b380e10132 0x10c04c882510ee 0x38611280a48133)) (q (w 0xb0a071c0990086 0x9d459c8a250772 0xfd42678bff0276 0x20840eb80608587) (w 0x1b9c53182c310ca 0xc541aa8b250cb6 0xb8c4628bb1128a 0x16e40ebc3f5044a)))) (q (q (q (w 0x10c04c80e302be 0x2aca071c4e701b6 0xe44a28a63016a 0x3840af8a730076) (w 0x21dc43483670392 0x10c04c80e3104a 0x2f3a01cc0db09ce 0x4d4317803b8c7a)) (q (w 0x1882021c0f10202 0xe204cc165037e 0x9c444c40398bc2 0x1141b28080816b) (w 0xe64383408185c6 0xb8c070c6e501b7 0x21aa040c0390102 0x1b9c43c88270a9e))) (q (q (w 0x1c1c5d882790d66 0xe4273808105c6 0x9e45ff80648103 0x57c1fa876308a2) (w 0xb8c02c8bb10cb6 0x2a202cc0810072 0x18408c8d2300fe 0x70c3d488651042)) (q (w 0x244c2bf8bff0382 0x2f0c1ba81d704f2 0xfd409a876306aa 0x3c427382250202) (w 0xb8c01c808102be 0x1645d887050cb6 0x1860ab887e80b3 0x30a040c0410185))))) (q (q (q (q (w 0x209461780a9805e 0x347407d87930102 0x1a34278806102be 0x2ec446282790cb6) (w 0x1fec43b887f10d2 0xc9a02cc03900b2 0x8b403d80e38176 0x192467d81bb0252)) (q (w 0x13ac2ee8707037e 0x99208cc0450072 0x1e0c4d2895307de 0xc9c05780bb018e) (w 0x287a0ebc0450122 0x264416086c3090e 0x298c139835d0bea 0x1040e081c30c92))) (q (q (w 0x17744a2870706fe 0x26e4099875309d6 0x1ff43d7885f10d6 0x2aa40f0839c8587) (w 0x1c1c1bf86b319f6 0x26e439d89f51762 0x4641618157068a 0x46602c803909ce)) (q (w 0x1cec18a81e1184d 0x65c0d381d1099a 0x2ec438386b319f6 0x1fcc3fe87e909d6) (w 0x2fe2161c79b0fde 0xd44e088d5020a 0x196c112834b06d2 0xd2e2ee86491762)))) (q (q (q (w 0x18e21aec0910965 0x2c01a8bd1099a 0x33ec139834b06ba 0x2ec4383818d0e0a) (w 0x217c413886b09d6 0xb0c02c853b0f5e 0xb0c0ab80390232 0xaea1aec0390232)) (q (w 0x8b4114800b00fe 0x1d4c691813303c2 0x9e4257885f10d6 0x70c32d864919f6) (w 0x2ec42ee87070382 0xb0c1ae89b909d6 0x39a08cc1190072 0x95605782551a02))) (q (q (w 0x95425f82510439 0x8a4116807b00fe 0x177418a8649099a 0x1ff442f886b0266) (w 0x1292128c15f01e2 0x8a40fa82890382 0xd5432484cd0afe 0x4cc2ee83151532)) (q (w 0xa263cd87ef0fe6 0x1fc10ec2550439 0x4cc114822d00f6 0x12940e185dd0c92) (w 0x19d452486d084ab 0x26c435a82e905da 0x15fc0e082550f4a 0x129459284950afa))))))))) (q (q (q (q (q (q (q (q (w 0x231418a8a9906aa 0xa2415dc27907ea 0x3c429d803904a2 0x464021815f07ea) (w 0x1843fd405980b2 0x164021803900c3 0xc7c2a685028233 0x872144c0451552)) (q (w 0x8a403d807f0386 0x1774324822d094a 0x2a60548962843b 0x55c078821d02bd) (w 0x21a413c8119175a 0x1643fd885b10fe 0x8a201cc2250072 0x177c01c40598552))) (q (q (w 0x1f4314875c8233 0x1cec094822d00f6 0x13ac0df81d50376 0x157a10ec5dd0c92) (w 0x5da154c4990926 0x14088818b0a5a 0x242c4c8822d0036 0x1612002c13312c6)) (q (w 0x9d44c882730256 0x143f987a503e2 0x2ffa00dc1c917fe 0x1cea002c1c9000a) (w 0x13ac10e81d5007e 0x7c4154801a82ef 0x8760f0873a8037 0x13ac3be800b03aa)))) (q (q (q (w 0x2ec432d8aab02ee 0xd763fe87f70587 0xfc3a943758232 0x21e4275836503aa) (w 0xe661ba811902ae 0x47a1fccb7110f1 0x4641cc80e181c2 0x10ae1c4842a8733)) (q (w 0x1cec228c0bb01e9 0x190a243c8b30206 0x3c40228623015e 0x1e5401f80c28927) (w 0x2bc4bd40c387be 0x4d406182790c9a 0xf7e07880fb0202 0x183c07480831425))) (q (q (w 0x4641ef8486892b 0x2a439d43df8732 0x22cc3fb81030392 0xf7c1cc87f31866) (w 0x196c00d88788153 0x177432486371762 0x239200dc9450dea 0x9e432680af0d82)) (q (w 0xf7c05481f10036 0xe42cd84e70732 0x4541f3401b8232 0x21ac43c88270153) (w 0x2ec437386b309ce 0x45620e88c50d1a 0xe6602280c709c5 0x1fcc3fb80a90fd1))))) (q (q (q (q (w 0x2ec437386b309ce 0x2dc420e88c50d1a 0x6c08c8399022a 0x9fa054cbb10cb6) (w 0x4c1a68647020e 0x21240eb8c7f0016 0xfac2808904820f 0x2c1c05783270122)) (q (w 0x1a8c0df862102ca 0x1141ba810704f2 0x6e054801b0232 0x78456381d51765) (w 0x254c3e58c010eea 0x21e4413840b07ce 0x41e5b88bb10d66 0x196c054801b0ae2))) (q (q (w 0x6e01c81191762 0x6a054c6e510f1 0x2b4200dc11901c2 0x15945098c41007e) (w 0x30c05e411581e2 0x4d205ec84918fe 0x3ec08080130f96 0x180200dc01b0187)) (q (w 0x143428283070a1e 0x1a8403e822a8233 0x119a03ec5910eea 0x191c67d8795160a) (w 0x7c4424838f00fa 0xdf43f6407d8ffa 0x18a42cf422b8ffa 0x55c413427f938e)))) (q (q (q (w 0x6c2f1803886eb 0x9d409785f48037 0xc0c38386971322 0x17743248bb10cb6) (w 0x7c44a286f50552 0x1a8c56387748073 0x2e4001860a825f 0x2394330831100fe)) (q (w 0x1fa2001c5dd0bfe 0x211a05cc7f31566 0x192c2944303883e 0x33d415243118036) (w 0xdf63fb84b5088e 0x2fca1ccc1051381 0x13ac44d829d03aa 0x25440f088d50732))) (q (q (w 0x3dc00943df83c2 0x254406786791502 0xd9601f836481ef 0xdf406a83df01ee) (w 0x21da07bc01b0622 0xc441be89eb053a 0xdf41b2831112a2 0x3de07b800b0622)) (q (w 0x9cc0a6810f0e49 0x1c1c275899104ea 0x1bd415485dd0c92 0x20da0a6c1f1128a) (w 0x4d403d86c10c52 0x57c38f88e5053b 0x3dc188c48703e2 0x1fb428b87e881ef)))))) (q (q (q (q (q (w 0x22fc21a843b06d2 0x1cec1cc8bf10792 0x279a1b2c7fb03c2 0x145c05f87e901ea) (w 0x22fc21a843b0fda 0xd940058c27186a 0x5243be43658ff6 0x1ff42ba836519f6)) (q (w 0x53407b87fb0bc2 0x310207bc01b0946 0x3da0a4cbcf0c5e 0x1b9403240f78086) (w 0x1fb21e4c0f706cb 0x11c416681250a56 0x2ce468d81ad0fd2 0xa440c8818b044e))) (q (q (w 0x844268807f02ea 0x1b9c31b86f504f6 0x129439d8355062a 0x3ec5d885dd128a) (w 0x22cc0e48a990206 0x1e6c3f787f7184e 0x57c01480f70036 0x6a416541258792)) (q (w 0x2bc330825d0536 0x2644154810f162e 0x239432486f500f6 0x62e0f885dd128a) (w 0x4961e480f7024a 0x19242ff81a31225 0x1fea0c8c2790cca 0x3dc1e481250316)))) (q (q (q (w 0x128c2f083d2824b 0x27aa0d1c53b0036 0x2c0cc826102ba 0x33ec3d7875303c2) (w 0xa7c5b8824b0382 0x3dc25184eb0bc2 0x2ec4382865b0a76 0x21fa0aec01b0346)) (q (w 0x196c0ae85e116e2 0x57609281a31762 0x137a0d1c37f1591 0x6a60148c270bc2) (w 0x89e03f8131045d 0x49407b818b0351 0x6c02980f782ba 0x440378526824b))) (q (q (w 0x189417e813f024e 0x6c02984890bc2 0x1bc2b6415d81ee 0x22a42d185730ece) (w 0x1824092865f184e 0x12240ae85e10fee 0xcca092c01b01ee 0x1ea461281c104e6)) (q (w 0x6a637284eb0e0e 0x30944f582ed0629 0x6a600586e50352 0x57402985e10946) (w 0x496092801b01ee 0x4940ae85e10755 0x6d44cd8758824b 0x44327806901de))))) (q (q (q (q (w 0xcc42cc81270356 0x12242e785ef00a6 0x17c3f440118bca 0x2c1fa81a90fee) (w 0x17f40d4834880bf 0x14c24484a300be 0x49400d80f70022 0x21dc36e887e80bf)) (q (w 0x494008805f0ff6 0xaf202fc01b01ee 0x2f420d5c5310752 0x9cc3d789eb05ee) (w 0x1c1c0e0839d04f2 0x2ec427586b30e0a 0x44029800b0946 0x3dc02f81ab0a76))) (q (q (w 0x49403081250036 0xd54324805880a7 0x130c35240598bba 0x122402c83150252) (w 0x1a940aa85b280b3 0x49a02fc48909ca 0x2b410d824702a6 0x17c02980f10106)) (q (w 0x6c07b815d0bc2 0x20c0564061844a 0x14c07880610b62 0x57424485e100be) (w 0x4d4112801b01ee 0x14c01483970202 0x16202fc01b01ee 0x3dc029815f07ea)))) (q (q (q (w 0x15cc18b40538036 0x21fc423827908be 0x12240d580530ff6 0x14e02f801b01ee) (w 0x1664a286f50821 0xb6202fc5df00a5 0x72a030c2bf0122 0x1fa42758363068e)) (q (w 0x1fbc3fb87fd10f6 0x2b65d886b30f36 0x221c16089ed0305 0x2bc67d80f512a2) (w 0x7c412e837504ae 0x82c0b286ed015a 0x178c5b682cf024e 0x17fc005805f0036))) (q (q (w 0x14c462868d0bba 0x1842818307022a 0x17c2f185390be2 0x1a72030c01b00a6) (w 0x17c0308917063a 0x2b606a801a80c3 0x34e4063819f04b1 0x4960bb87f681ef)) (q (w 0xe2447f83cd0061 0x4940f883750ac6 0x11fc02f80f7022a 0x251437a8bb10d66) (w 0xc7c0c0850881ef 0x13ac0178d2e824b 0x1fa40e4827d0ad2 0x231434687f711fa))))))) (q (q (q (q (q (q (w 0x22241e88cb682a7 0x5762a1882082ab 0x2dd423e81c30361 0x5740aa88790af6) (w 0x1a345d886b30cb6 0x17743248227118a 0x1bd40f885630abe 0xc1c0a9818b128a)) (q (w 0x3dc09281810a12 0x2c030847f00be 0x3de063832680c3 0x14e4030c0ad00c1) (w 0x2b602985e300be 0xc7403083410d59 0x18602985e3015a 0xe1a056c4930c95))) (q (q (w 0x12c41ac835f02ce 0x1642b985b709ba 0x1d7423f82df0936 0xe3c18380d90a06) (w 0x2c9405687ed0456 0x17c29c8061118a 0x14c00d85530016 0x327c03d83e880b3)) (q (w 0x11fc2b18389057e 0x2b64a286f503e2 0x2c1c781571091 0x17c23f8563015a) (w 0x14c0f889450dea 0x184274805f0c7e 0x166061805900be 0x1fb439d843b0245)))) (q (q (q (w 0x82056c7f70ffa 0x2bc67d895304b6 0xfbc20b809b0c8e 0xd440ac851b0b6e) (w 0x12dc0dd81bf03ce 0xcfc28181650962 0x15416885a10b7a 0xc6c15c80450972)) (q (w 0x2b402280550016 0x16f4030805f00a6 0x13a2010c01b00b2 0x17c00d84a3029a) (w 0x2d3c33480f48137 0x48e4248bc504f2 0x2f423e816501bd 0x251437a81230aa2))) (q (q (w 0x26c24381f102be 0x17c00d80590042 0x17c070402180c2 0x1ec160871480b3) (w 0x2bc18380e706be 0xe3c4fa852b0456 0x1ff43f681030876 0x62c0af80f1068a)) (q (w 0x2a202cc05f00b2 0x177402f84e90322 0x4ac26a40df80b2 0x3f431586d3028e) (w 0xc2428e83f30396 0x2ce457c8475192e 0x15bc11581c90876 0x1fdc3fe87ed0fd2))))) (q (q (q (q (w 0xa40af88290316 0x1b9c31b86f501be 0x2ec42ee89450d66 0x128c273802100b2) (w 0x17c029859b0036 0x8602985e300c2 0x5ec18f819d0c41 0x76431040618042)) (q (w 0x840bd805f015a 0x11402a40ad80c2 0xc9a02ac0530036 0x196c05789570782) (w 0x6fc0948b750766 0x1f431081bd04f2 0x7c402a800b008a 0x17c0bd8061015a))) (q (q (w 0x1b7405440558042 0x15402c811f0062 0x15602985e300be 0x75405f80f50e75) (w 0x15ac275877d0392 0x1863fb87fd0fd2 0x1f643c86e50299 0x1f2056c4a30299)) (q (w 0x154251806102ae 0x26a030c01b00be 0x178c02a806101be 0x15a439d405580a6) (w 0x452030cc330206 0x18602a80610316 0x1f602a8493090d 0x14c03e85e300b1)))) (q (q (q (w 0x1544285405980c2 0x10ec1c785c90842 0x1c5c34c86f504f2 0x23144a280bd0246) (w 0x121c0f8815f1762 0x8402f801b02f6 0x72a010c06100aa 0xc241878423016e)) (q (w 0x8ac07d843b08ea 0x1ff43f687e90ade 0x1a6437a818b1052 0x2ec446289450d66) (w 0x57c014805f0042 0x178c02c806100aa 0xe842c4402180a6 0x1274283829480ab))) (q (q (w 0x122437f838100aa 0x14c2ef80e100b3 0x1ff202fc0210036 0x1fdc02985df0586) (w 0x30042b4875280c3 0x209c47c8cb703aa 0x7145b886b310f2 0x41c5d8865b0bbe)) (q (w 0x1842ef8bb10cb6 0x17c010801b00a6 0x17e02985df01c2 0x15602a863b0529) (w 0x162030c5390be1 0x15624486ff00aa 0x8400d83310929 0x18202cc05f01e2)))))) (q (q (q (q (q (w 0xa5426e81a10236 0x177c29885c5063a 0x122419040618912 0xa402a805900c2) (w 0x89400d805300be 0x6e02985e30042 0xb8a010cae307b1 0xfc2e140538bbe)) (q (w 0x303c111873b02ca 0x1fd43fb80530ffa 0x2ec437382250fe6 0x9dc00940538036) (w 0x15605780bf0c9a 0x2bc193807b1741 0x894316816504ba 0x218a02cc5dd0c92))) (q (q (w 0x21b4438881f0a9e 0x17e5d886e70d66 0x2a02ac055085d 0x152030c43f0a6a) (w 0x251437a85630712 0x10d4030405583e2 0x17c297848100aa 0x16e45d886b3044a)) (q (w 0x177c00d805300b2 0x73c13983bc80ab 0x13ac383810f026e 0xaa42ee86491322) (w 0x2ba44a286f503e2 0x3c0b98bb10cb6 0x14bc2408ac10db2 0xadc069400f844a)))) (q (q (q (w 0x5ac1a1400f801e 0x208420c857908c6 0x23bc007887709d6 0x298c5d886b300c2) (w 0x158c1d88ac10db2 0x89429784810abe 0x17c0f889450dea 0x17e0f08950801f)) (q (w 0x16402a85df001d 0x3e029801b0b72 0x15605780bf00b5 0xc9c1fe807b07a9) (w 0x102a02cc01b008a 0xe245d886b3168a 0x251437a84810ac6 0x15ec010405b83e2))) (q (q (w 0x209c1fd85111352 0x1b9c240855f00b6 0x7c41548ac10db2 0x196c57489450dea) (w 0x16341c6814d1762 0x1645d8865b07f2 0x7c402a85dd0c92 0x86029801b001e)) (q (w 0x89402280710c59 0x1f2c3ba40558036 0x209c424809d0072 0xe600d858d10d6) (w 0x19344a980af01e9 0x303c13c89a91766 0x2ec4373838d0072 0x3c01080550b1a))))) (q (q (q (q (w 0x227201cc0530036 0x2084421809d00be 0x89401c818510f2 0x3c01080550b1a) (w 0x327a007c0530036 0x3c4510402180f6 0x3c401080ec8073 0xfc4a884648043)) (q (w 0x1a343d98021005e 0xa44a286f5118a 0x121c1a6803903e2 0x3e00d800f01e2) (w 0x4cc4c84021823e 0x894010852f0073 0x8600785dd0c92 0x24c2b1820f16f1))) (q (q (w 0x132403f88cb07ae 0x1fdc0048133143e 0x1fcc69288670fea 0x177431b82250fde) (w 0x6c4a286f514c6 0x144314009801e 0x18dc5d8865b10da 0x3c00d85dd0c92)) (q (w 0xc043cf8c9e800b 0x57c004800500a7 0x163a002c00f0042 0x260f8816f0072) (w 0x5dc00584d706f9 0x1fdc002801b091e 0x3e00280ad0bbe 0x86078803b1425)))) (q (q (q (w 0xc440074039807e 0x2b4002400f86ba 0x1502007c311001e 0x47c007403b8222) (w 0x6a40f08a5480b3 0x1b943c7887709d6 0x177c251870704ee 0x1602c800f000a)) (q (w 0x7c40b7847d0151 0x6c02c80050b1a 0x2ce416b4005801e 0x24c28a81ad09ea) (w 0x13442bc807f02ea 0x2f445ff85a304f6 0x196c4a287fb184e 0x18dc5d887050dce))) (q (q (w 0x1fbc56086d90bba 0x177c0e4801b0fea 0x57c01480fb0206 0xec00287f70b72) (w 0x16600785dd0c6e 0x9cc13a812b0779 0xc0423580191196 0x18dc15a840702de)) (q (w 0x89c4a286f50552 0x6c2ee864903e2 0x21b200cc1c902be 0xec02c801900a6) (w 0x6c00785dd0c6e 0x20439d4059800a 0x30cc45981030b96 0x3c02c81c9000a)))))))) (q (q (q (q (q (q (w 0x34da02dc7f70036 0x1415a801902de 0x177431b803b00b2 0x16c0f8800f0036) (w 0x309c1528bf0800b 0x3e5d8852509ee 0x160200cc7f70bbe 0x1666088a9b076e)) (q (w 0xdc446a82ef0e45 0x1c6c3808059066e 0x3c2cd8707050a 0x196c57487ef0f36) (w 0x643fe80051762 0x1b9400d87f50fee 0x295c1fe400f8fee 0x121c007401980f6))) (q (q (w 0x3364104822c80b3 0x24042ef8c0b02e2 0x1fcc09982e312c6 0x1fdc02c81c90f36) (w 0x1fd42ee86490206 0x13ca02dc00f0036 0x5a428a88cb1942 0x5a02fc5b902ea)) (q (w 0x1ff4288870306da 0x130c268821100be 0x309c5e884a506aa 0xa43f7879b0ff6) (w 0x3ec3fb80590392 0x177431b8bb10e0a 0x6c3fa8ac10db2 0x5e02d800f02be)))) (q (q (q (w 0x2ec1ee807b00e5 0xd842398ac90582 0x177c3fe85cb0e06 0x1cec4628b25002e) (w 0x1fd461988b30206 0x724007815f0036 0x63a007c7f700b2 0x63c4384017898a)) (q (w 0x16642787a70b9a 0x1d243a28735002d 0x1cb200bc4eb03aa 0x189c0f0878b12aa) (w 0x2ec432d86ab002e 0xb9c0ea8ac6802f 0xb840f082c50ea2 0xd9c63384370f26))) (q (q (w 0x211c412843f18fe 0x5c42d886919ee 0x1acc00580d100aa 0x16e424580591762) (w 0x5e00d8005001e 0x33469081d50545 0x16e216879280b3 0x196c1a682b700b2)) (q (w 0x1c5202fc00f1762 0x10d410f83070856 0x1841b382c7030e 0x1eb467b88250862) (w 0x17c15b885b10d2 0x2ec43598017079e 0x5e00d88c50d1a 0x1d342318a4b0685))))) (q (q (q (q (w 0x210c4108439086e 0x34402a843f03c2 0xcec359848b000a 0xa7c13984eb031a) (w 0x6c5d8865b10ee 0xa0a02ac017001e 0xd5402fc32f0772 0x309410c82f517a2)) (q (w 0x63413980550016 0x219443b84eb053e 0x196c00780170f52 0x5e5d887050d66) (w 0x89400b81950149 0x8d202ac043002f 0x9c459c8a250a1e 0xd545ff85730276))) (q (q (w 0x72445c8bd107ea 0x1b9c32d85b9000a 0x177431b8bb10e0a 0x1540af88c5164a) (w 0x6c00b82b5001e 0x95414d8d2680c3 0x154030885310ca 0x5c078815f056a)) (q (w 0x6c00785dd0c6e 0x1cc4201846c802f 0x2a02ac39903c2 0x7540098055056e) (w 0x2ec432d84eb0d56 0x78444782a280ab 0x1865d8865b00b6 0x166022805911e1)))) (q (q (q (w 0x16467b87cb15c9 0x196c02a806100b6 0x194372800f1762 0x3ca021c04300ab) (w 0x5bc45284f50616 0x45c06e88c280b3 0xee402c85130a7e 0x18dc18a8355099e)) (q (w 0x16656086d90bba 0x12a41aa84cf0899 0x2ec438283f517a2 0x232c09588c5164a) (w 0x9cc2ee863702de 0x2ec432d8bff04ea 0x14dc02c8a2480c3 0x1845d886e707ea))) (q (q (w 0x16e401d8bff04ee 0x2ec432d815f0946 0xee15a85dd0c6e 0x13401e8b81108d) (w 0x121427c8307003a 0x17d42f686c30c06 0x1eb442d827304ea 0x230c095813117fe)) (q (w 0x22c40e488cb0206 0x1b64021816f0076 0x1774560865b0c6e 0x5c251800f1762) (w 0x6c02a82b5000a 0x179400bc5df00ca 0xe400c80ec803b 0x75a00cc0f10036)))))) (q (q (q (q (w 0xee00b800f000a 0x33ec3a981d50541 0xc6201ec1050212 0x1a5c06c82f9075e) (w 0x4bc3ba8c0115c2 0xd3401d800b007a 0x2ec4359865b001e 0x217c3d788c5164a)) (q (w 0x91201dc01710f2 0x87c116403d83c2 0x6ec094803d0016 0x6fc0ea8753007e) (w 0xf9c1b388f90816 0x1924346803b104e 0x2ec42ee88c50d66 0x5c3d7885f10f2))) (q (q (w 0x36c372800f02ae 0x1e5201dc017001e 0x7ac001403d8f96 0x11c421d870303ee) (w 0x3ec1c68511025a 0x2ec438b8279092e 0x4d401e806502be 0x166c15a810101f6)) (q (w 0x140078017003a 0x8b2001c03b0036 0xa002c07f0262 0xb040d1400f8bc2) (w 0x40c50f80b90e76 0x240200bc7f31a4a 0x1fc0fa80930382 0x1334114822d041e)))) (q (q (w 0x309c5e8813306aa 0x1c143cd87ef0fe6 0x762ee86491762 0x309c5f8839908f1) (w 0xee00787fb09be 0x21ac1a5864b104d 0xec383827919f6 0xee00780030a76)) (q (w 0x92c613821d08f1 0x2400787fb09be 0x2ec432d83950076 0x6c00785dd0c92) (w 0x1dc0030bc6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,284757040333796326963105349664),(1,16107651127),(2,1396163716932034567),(3,136354878382234),(4,767598995169591738766836817967),(5,1753174),(6,846849518089030855946956030024),(7,16980066359),(8,9298276035065321242670),(9,1277980),(11,487324397170810256162079574222360352776225),(12,1396218142757601313),(13,15772106807),(14,337598327631345977537297610136602464935983),(15,58830448975883),(16,1179681),(17,8523359635189950996526),(18,1657439569421631536),(19,136355549855927),(20,1761313),(24,16107921520),(25,11585118260682304167978),(26,76170222400688169639215121),(28,9596944417),(29,1035930176594567200),(31,9731956782),(34,13892706350),(35,113259362508847),(36,1490998),(37,1085494515131858990),(39,127008761110697),(40,1040449725315334289),(41,4243233054552609906721),(43,62871780364720491245666350),(45,1116978477548396576),(46,74961924054142260064706606),(47,2454461271749148113324442860748834),(50,1966192),(58,8117414168678488031372),(59,100615851294873),(60,827020117203327869744820748302),(66,136901479833714),(67,68613440102104832433602606),(70,614090803558049098288047964192),(75,12550856818),(76,113802742186027),(79,15436537977),(81,1040445321496985632),(83,1117019163908825146),(88,56523849801454338206597134),(90,12683968544),(96,139100771557490),(97,33),(101,1053962723153895471),(103,6174670880),(105,614090803668837668371406192727),(106,15503941847),(108,1540278906819895321),(113,113809990795310),(114,463901001343385614),(121,307039356319764441765379637276),(123,120410416005166),(124,85772108693537),(127,871585959134056323022274560032),(133,8388870173),(140,581900129045392941349270601788),(147,12081004712),(154,10200817688),(156,8389091376),(158,100616656707630),(159,127004935774254),(161,127005875298350),(162,1040455772025569327),(164,10469359649),(168,8855495628299160141870),(173,1504280895992488006),(175,704545),(176,118211393020018),(177,12282232974),(179,113809185431598),(182,247613398103517349159771635746),(188,102815948431406),(189,129204227498030),(191,129205167022126),(193,1058466322378367130),(196,76473265944736565080514675),(197,517946396431999009),(201,98967926169768),(203,123323420671536547930693664),(204,1135043459901522009),(205,1116995521522630702),(207,84672462856238),(210,8671005645374336647214),(211,15089999657226100555808),(217,747788327911460538984306098190),(219,96768433111086),(220,132503030603822),(221,96768164479022),(237,8892366574258851520558),(238,127004935594030),(239,132503030800430),(240,14429692049),(241,1058448727105191982),(246,2877845206683120386054),(247,106394770266964405961097232),(249,1085496717980688557),(252,968387732626915470),(253,15053047625036465766440),(254,6936818037214422122542),(255,12148170866),(257,1080994218401956027),(258,8892389116447921987698),(259,12550824050),(262,127005874864174),(265,115461137539186),(266,103916131229846),(267,102815746965618),(268,1585333595462623264),(272,986406529988247702),(273,4612203994514123972650),(280,16375799922),(281,1139531116678127770),(284,12282208401),(287,136901479964718),(289,1085494517682487497),(290,138550948626464),(292,1062978719843835950),(293,175925014822929),(295,517249969341432040698140394101693410320456),(296,5111736728757918171355634628681761),(297,9298154428528460398742),(298,396171946100917425567768698927),(301,284754017687187867269845041178),(303,113261979869231),(305,66526627758105),(306,351602779697796339931573125146),(307,623996741244247920398138277975),(317,127243907144467899847467030),(319,5111709500123970531477145843515424),(320,19109802627393729415829663466943430688),(323,1824026575273435208),(324,8892389113699948421166),(325,1040432131384459310),(326,120408805449881),(330,14228750536),(331,202317723697169),(334,25290982227991),(339,6125859696912937899834266526113839),(341,1612415116274950179),(342,1837537374155546696),(344,132503365976118),(346,15704342561),(347,66528037494816),(349,4665350387435851998669825917771823),(356,309521584070644009649606189088),(359,1121523315976249390),(361,76171477202630144468377625),(370,8523413693231168675886),(373,12214255649),(376,1035945572240769113),(377,623986464931942244692758552608),(379,277330306866190676790396420130),(380,1585314902959194137),(381,247614305093061503704348508170),(383,1747451636638949393),(385,9150666044323314458656),(386,72846414752957380297039918),(392,837732756300873761),(393,14765744242),(394,8121024600),(402,70730646931632093518160014),(403,113809789468718),(404,1630361895557537869),(405,43435876941838),(406,129205167038621),(408,129208119681138),(410,986402131404865678),(412,52174227224088951577941800193437548550),(414,8670987630975223283758),(420,623996741724025426142506205216),(422,13892845614),(423,14698610903),(426,8121122904),(434,16106512416),(437,8634062628076712706202),(439,7708211984171665776226566818062434),(443,132505379938511),(444,120410080764018),(445,14429937710),(450,117112015798416),(453,12617998450),(456,6862873409089941487648),(457,972895730301067417),(461,1085468126920122414),(465,871585959134209479498089029664),(467,126458267099250),(468,14698569842),(469,1117024657036664864),(470,28723085344),(479,14697775197),(482,4612194984015260409898),(483,1117012560395837527),(485,109962371203209),(493,846820508149536170096974290966),(496,1121523314097201198),(497,8523413693780991590447),(498,968389931717550246),(499,62128313196576),(501,15167840370),(512,1040432129304018990),(514,569518312129322200471960215577),(516,4612231017210124394528),(517,1585329197416046624),(518,68727597629472),(519,1058470170803527726),(521,14497276117),(522,136354006221005),(524,13208413748962376736809),(530,76171477202684576937754656),(531,76171477148609492753768480),(532,8855473096551423475744),(534,3959685149),(545,9150666042132076609590),(548,1117006517242740825),(549,9150620950603485601824),(551,74961001415156162498355282),(552,10537279534),(553,8670956116774760267930),(554,1121523313090437166),(555,106394622638951579131764768),(556,76472638732920062094139546),(557,136354609979506),(560,871585959134056323021737222176),(561,1585333594590093344),(564,12617998487),(565,481918149437308975),(571,37480722275694266527842365),(573,193519952724000),(574,68723436568618),(577,170436315242534),(578,194621209362531),(579,102258474074145),(581,15705358563),(582,15436898419),(583,15705333875),(584,8892389088407757897774),(586,87971265364001),(587,208915598712892),(589,136901614207129),(592,103916399558813),(594,491568),(595,544979538531262481),(596,206724829847640),(597,614084151551090825229070991392),(598,500954136914040568625366261630482141274144),(605,132503232192558),(606,120409074057386),(613,7933045809333962743950),(617,13282160193960348811304),(619,9150666051479267893455),(623,9298276008119501520954),(624,8892393607402762928297),(625,1058466322848104590),(629,393248),(631,1945599024791339022),(635,226506978885649),(637,871585959134110393701231083552),(651,129207382008015),(652,8670793972341076508718),(655,127007485534297),(656,12349530272),(657,74961444434278448995188768),(661,517964540790104090),(665,8634112174271495790638),(667,202317723639887),(670,124258908258418),(674,238052656504864),(675,9150621006685558726806),(683,8375664083211111284851),(688,9298276027367331127410),(694,134155586650226),(695,1080977172749492282),(699,563013732679901244),(705,13724936101522781667380),(707,8523413693781260034214),(709,136905640812658),(712,846827157241300861127171432503),(713,14161477815),(714,8043708243432174190624),(715,6937153599133337569508174022197303),(722,103915459821614),(723,93469830922286),(724,14430150809),(725,1245217),(726,1121511768487010418),(727,128657021952047),(729,8560329705972183662639),(733,1085494517078237230),(736,74961887160647514367918126),(737,1035927981263011886),(739,8670987648019868377134),(746,1441184319573041169),(747,113811803004974),(749,1040432130646196270),(750,432),(755,1044962122311065646),(756,12550611086),(757,1040449723772100654),(761,842268247806033966),(762,15089887040847405711394),(763,6125881982252345275668867631603802),(764,126456119427119),(765,14315123789751940145186),(766,8670987648569691291695),(767,3547451),(770,1053945129088532527),(771,12282282144),(774,8597218666330316947502),(775,87971266175022),(777,1058449279075696686),(779,104581233684353502224728123),(780,3187043),(781,1058448728715903022),(782,8634058125027579117614),(783,1085496714423746606),(785,113810192154670),(787,118207768829998),(788,84122707042350),(791,10268844078),(792,1085458779393343534),(793,1058448727104962606),(794,120410080772283),(795,3547439),(800,76170997447703980284264494),(804,3547447),(811,9150404784419448447030),(818,3547457),(821,3187015),(826,3318099),(838,3514703),(840,4243215057748501389391),(842,113809990828177),(844,3514715),(845,68725584363552),(849,68723436552224),(851,103366643630194),(853,175925820129309),(858,14905419600110645796898),(863,9298001285247925452954),(866,1121520564580032626),(872,846853145309220565352855535686),(875,1139547610090455154),(876,3416427),(877,3481963),(879,9297807598024261525520),(882,7583686688),(886,9298240006267967594703),(887,12282232986),(890,3449203),(899,491552),(901,14698569870),(909,15089999657227509891106),(915,1630427866859126826),(928,87971265175567),(984,102816485294234),(990,100616052613262),(997,1286297),(1001,517972787932512298),(1006,8634112154473641828406),(1013,963872582959571002),(1031,1053960524197716082),(1044,1666451723256750181),(1050,12282282098),(1082,8043618171435868438560),(1089,1080977172481114166),(1090,4612095889977903546400),(1100,4026925088),(1102,68725584298016),(1104,29058531360),(1109,1058460275534569670),(1113,102265050841121),(1120,74961444560395731504414752),(1122,428),(1124,139100771688618),(1127,3481959),(1128,126454307012641),(1130,5906235424),(1134,12322888959833657188366),(1151,14765744338),(1152,26391433527334),(1153,118209782169742),(1155,127008090284239),(1163,1085496717980950733),(1170,37783396492987540009615392),(1177,3514721),(1182,14698094734),(1185,1040449725382910154),(1186,420),(1187,1139531116141191322),(1188,981863339888590894),(1189,3481903),(1192,131955220938833),(1193,138553096110173),(1194,1116978479696125980),(1198,3449175),(1199,3383639),(1200,14497276083),(1201,463901001410535438),(1214,12550668441),(1236,563012082002780192),(1239,103366643630231),(1240,277330306866150144393750085666),(1244,3154378769),(1245,129206173802669),(1247,7505115550092362133623752429551632),(1251,120407060586646),(1253,1053962723422486682),(1255,103366643867802),(1259,8486484158686758821927),(1264,102816753819802),(1269,66526292607008),(1275,13873086586885323587700),(1278,136351723749409),(1280,1135043460169924701),(1282,9298145413631751454874),(1287,120960977617083),(1289,10201727009),(1292,14020088512500852293692),(1296,128657558978720),(1303,14698561738),(1306,534850550051423518200377278608),(1313,13355960682153647882282),(1316,563016479982411856),(1320,136349844701274),(1325,1035948325248549047),(1326,1035946125889749142),(1329,3449191),(1333,120410617782426),(1336,136351858401432),(1340,9298104854843604205600),(1342,15053101674829869383732),(1346,103366643630222),(1349,120960977658043),(1357,6174736416),(1359,481935743771099215),(1360,68725584314442),(1362,127007620407462),(1365,175930249314333),(1366,120409141239986),(1368,13356005721448725102666),(1373,1040449725517127830),(1376,416),(1387,175930249486368),(1388,12282183822),(1389,14429667470),(1391,120407060521102),(1393,1657386792527913033),(1394,136353804386393),(1398,12550840477),(1399,424),(1405,1085494518957400233),(1407,963883580156223566),(1408,1053959970750283865),(1411,32989308600346),(1426,3514711),(1433,871585959134110393705593700384),(1445,9298086840444423700512),(1448,12282232989),(1450,14497276102),(1457,9150666051479267508390),(1458,1135037413930401981),(1460,100616052621465),(1462,9298240006267967209642),(1464,175930249535520),(1478,124806650757288),(1482,62126433886240),(1484,1053921485226065969),(1485,8080367507011749019670),(1489,1139513522210095258),(1496,413),(1497,1135026962529230864),(1506,119857237147681),(1509,127005942538286),(1511,10470162465),(1512,206716307046487),(1514,896344759624742151614636867626),(1517,113260167282721),(1519,1135035763588415581),(1523,9150639005135377129515),(1528,1116994972370542650),(1532,1135043455740772441),(1533,1135020366264770638),(1536,1135024764043100249),(1537,1035911484024758359),(1540,9150553451042148909206),(1543,1657393389933256721),(1548,963872585039945786),(1550,9150422813659686715424),(1551,14698340512),(1554,1117024663345430617),(1555,1117010367815032890),(1564,12550611089),(1565,116010759012502),(1566,932345738918305937),(1568,10470228001),(1570,139100771582109),(1573,8486322008206566809616),(1582,96768432914478),(1595,66526628208720),(1598,4169360520860974448654),(1601,1053962723153895575),(1608,103367400792108542871592982),(1620,1058466323049865370),(1621,1585335794418778144),(1623,1548320),(1632,68724845707293),(1635,465522895143708307142464802077541291606022),(1644,563012083009577008),(1655,277330306866150144393750110242),(1660,1135026966689980494),(1661,138550948626493),(1673,32438747373585),(1674,481918149437284378),(1680,1116981226327212048),(1682,8634112156672665083962),(1692,129207314800791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2564807 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x57c0018017090d 0x6c4a28a630076 0x24188803a802f 0x3c2ee8649002e) (w 0x2600d803b056a 0x2fc41c885bf06a9 0x1fec14f8cfb0f96 0x3c3fe8bb10cb6)) (q (w 0xee00185e3002f 0xc5446a805f1535 0x9cc3e58bf913ee 0x21fc14f827519f6) (w 0x1c1432d87af10d6 0x2dc401d800f1762 0x178c01d8bb10cb6 0x743fd403b8006))) (q (q (w 0x57c0148009090e 0x2601d801b056a 0x177400cc6490031 0x664128401d8076) (w 0xf6014800f10fe 0x10e0af80f104a9 0x125c02182bb10d1 0x2400e803d04f2)) (q (w 0x2ec438b80030a76 0x178c01d815f01e2 0xbdc18a40098006 0x9cc3e58bf911aa) (w 0xa7c275827519f6 0x128c29d87af10fe 0xc5d8865b0012 0x196c5b88017001e)))) (q (q (q (w 0x6400bc0171762 0x53c48040198bba 0x1b4200ec12b062a 0x1ad44d8867505d2) (w 0x1c6c0fd403b8382 0x8b43a081ae807b 0x31dc176803d0256 0x2fc01d84a50b7e)) (q (w 0x17743248637083a 0x15fc5e888c5164a 0x2ec438285a30afa 0x331c17d81ec8077) (w 0x5c423f807f0652 0x742d9822d035e 0x129401e814b0256 0x1fb452482ed19de))) (q (q (w 0x130c2bf857d0076 0x40c5e884df0b46 0x1fbc3fe88b30fd6 0x128c29d82250f36) (w 0x18dc5d887050012 0x231459285dd0c92 0x3c0018ac10db2 0x640af802901e2)) (q (w 0xee00b801b056a 0x33bc2fa82af14f9 0x11ac25281eb0382 0x134c1578582807b) (w 0x9cc2fa86d50e02 0x168c00e803d04ea 0x1ebc42f819917a2 0x760b78bb10e0a))))) (q (q (q (q (w 0x121400f80050671 0x44c2fa86c3000b 0x7040e18d15092e 0x4e413c847d0066) (w 0xec0b7818b003a 0x1c5c00484a30a76 0x17742ff86491762 0x57c014800f0006)) (q (w 0x5c00d82b50032 0x345430c8004803b 0x14c2fd81c10386 0x2f9c09c82790066) (w 0x1fec42d887f0f5a 0x2425182b5003a 0x3c2ee85ff0c92 0x6400b815f0036))) (q (q (w 0x26a2001c0030bc6 0x1f7c3f287d50876 0x122002c0030f9a 0x122004c003004e) (w 0x23c200400f8006 0x2400bc045001e 0x6e2ef86ec8033 0x6400d85df0009)) (q (w 0x14640864005891a 0x175c120801b8476 0x1404780ed01c6 0x92002c019008a) (w 0x59c62e835b037e 0x303c0b283070e76 0x349428882231562 0x1fd43fb87f30ffa)))) (q (q (q (w 0x2b0436c8bb10dce 0x226404c8b06803b 0x240c07180af19f6 0x3da00fc045012a) (w 0x7c2994025811e 0x9400285df003a 0x93a002c00f0032 0x10ec44e869b15c6)) (q (w 0x1fcc3fe87ed0a22 0x1b9c3f787f50fee 0x6a00ecbb10e2e 0x2142eb834d01c6) (w 0x14ca00dc045011e 0x3c012801b02c2 0x2f2a002c019000a 0x176c0dd81930476))) (q (q (w 0x3c00dc143047e 0x1600c8005008a 0xbac078803902c5 0x1600180050033) (w 0x187200fc04502c5 0x59408c4033864a 0xee2f080048073 0x15a01ec2890009)) (q (w 0x43401681b906fe 0x2ec11b83cb14e2 0x7c2eb806b0b52 0x7e416a8295064e) (w 0x96a00fc045011e 0x21fc423838f0072 0x2ec67d8953013e 0x2c0478327015e)))))) (q (q (q (q (q (w 0xec246803d084a 0x106c1f4402d801e 0xb5403682b90996 0xb40fc801f0bae) (w 0x23c1938045000a 0x2ec122401f801e 0x7c01280331206 0x178c022800f0076)) (q (w 0x203c019401f800a 0x84c09e8490805b 0xc9c2eb806d106a 0xb201cc045011e) (w 0x1140028039004a 0x6400b800f003e 0x29c00740058006 0x1c05d805a802f))) (q (q (w 0x5e00b8019813e 0x71c0d6401f801e 0x27f2012cbe70ea2 0xc00f82eb013e) (w 0xb613c8924803f 0x250c15383070e4d 0x1201cc16f05b6 0x12dc61d403b86ca)) (q (w 0x90c06384531952 0x142fe831f011e 0x85403a403d803e 0x434538824d0056) (w 0x3a445580a104a6 0x164c03683770282 0x2aec1dd80511876 0x178416d8907012a)))) (q (q (q (w 0x32015c03d003e 0xbfc32d866b12be 0x71c25382a306e6 0x8e403b8bb30eea) (w 0xe3c21b89530176 0x1ebc42f88490502 0x139c2518005068a 0xac005803d0bc2)) (q (w 0xec007801f0a3e 0x178401584250812 0x3c00f851f007a 0x2ec03b400d8076) (w 0x185c34c83ac8087 0x9e414084490086 0x1eb443f8a01071e 0x2c212800d108e))) (q (q (w 0x128c1a2803d0056 0x3c01d85e109ce 0x81400f400d803e 0x3601d800f001a) (w 0x18dc01780410365 0x177409480c715b2 0x123c027800516c6 0x10343a9402b803e)) (q (w 0x2b6402088a1038e 0xac2f085dd018e 0x7c00680050a3e 0x18dc012402b801e) (w 0x2b642ee802f0082 0x1420e802b14a2 0x2015c00f001a 0x18dc38285f70952))))) (q (q (q (q (w 0x2d8c2ee8bb10016 0x13c251834509ae 0xac007800d091e 0x21ca01ec01f0a3e) (w 0x1fd42f08bdf005a 0x34015803d0a3e 0x178401e402d803e 0x9e43e584aa807b)) (q (w 0xe400580011092 0x12a401e89530692 0x18dc38286d906c2 0x28c5d88ac111aa) (w 0xd1428f802d0bba 0xac00f84a3000a 0x940178ad88003 0x1e4c31b80bb0d2a))) (q (q (w 0x43fd842d0bba 0x6007800d000a 0x7c00083bf0145 0xea42b08312801b) (w 0xeaa015c5e1004b 0x3c002802b001a 0x26e45d940018002 0x178405189530472)) (q (w 0x3c00f80050076 0x151443f40018002 0x177437288770bc2 0x600280010ff6) (w 0x3c45e78c3d1881 0x1617580f116a2 0xec2f180030002 0x400180048003)))) (q (q (q (w 0x161da80f28003 0x100c39c86270eb5 0x110c5d8888309ee 0x400187df0fc6) (w 0xb0463e808c801b 0xfa41f6806507de 0x50c2008c3b005e 0x7e0008027012a)) (q (w 0x34000808d004d 0x1a8c23b88988057 0x18a43a881d5052e 0x309c1f883f30112) (w 0xd9c1f389eb15ca 0x1acc37384570056 0x7c00580011762 0x9a015c4e7001a))) (q (q (w 0x9e000848f05ca 0x7c013802b00c9 0x296c0f7400d801a 0x13ac67d81d50472) (w 0x45d886b30e0e 0x3c006801f8bbe 0x209c4428948804f 0x6dc63e81bf0fd2)) (q (w 0xfb40bd83ef0582 0xbc09380d507d2 0x50c00d828b1876 0x177c11f8001004e) (w 0x6e0078095001a 0x209c11c810b0f01 0x400d836712a2 0x6e007800d0bbe))))))) (q (q (q (q (q (q (w 0x2bfc67c828d17f5 0x2243148752804f 0xae4358775006a 0x12b43c587cb1805) (w 0x9c015889d1982 0x1acc46a80cf05f2 0x23143468bb10dce 0x33e456f8bfa805b)) (q (w 0x254441389a9007e 0xd600083670ade 0xe66008b711831 0xd446a802d08aa) (w 0x2c0008bb10cb6 0x139c2ef801b0077 0x7a00dc00f001a 0x1b4481803f12a2))) (q (q (w 0x254000800d14ba 0x16d41f4401f801e 0x50c2f585e70b0e 0x340078095003e) (w 0x9a00fc01b091e 0x446a80cf0bbe 0x1360448628807b 0x3c01e85df0069)) (q (w 0x69a01ec00d003e 0xac66c82ad03a6 0xbe41f985df005a 0xaac1f3840b0a6e) (w 0x1b9c531803d06ce 0xb945d889450d66 0x6c247801f0016 0x194007800d0002)))) (q (q (q (w 0x2284277400d8dca 0x3600680648037 0x83400683a7001d 0x3a00fc00d001e) (w 0x260068009041a 0x242ef84e70075 0x1d72016c01f001e 0x9c0158b7104fe)) (q (w 0x1acc46a80cf05f2 0x2c5d880350cb6 0x3c00485df0002 0x2dc4015403b803e) (w 0x235406782f9004e 0xd400e865b0d66 0x42cd800b1762 0x7c00780090bbe))) (q (q (w 0x7601d802d001a 0xd432d803911a9 0x7c00485df1762 0x834007801d0112) (w 0x194372800d001e 0x360008a5a8013 0x310200ec6ab0e65 0x3c4026860f0176)) (q (w 0x4a40e481ae803f 0x3c43de802f0c0e 0x2bbc4a5800305d6 0x8e400f8c410012) (w 0x7e001800905d6 0xbac0788b51179d 0x19400f80030012 0x16ac12085208013))))) (q (q (q (q (w 0xa1c35a401f81e2 0x1a8c56b82791432 0xae2f18008804f 0x67a016c5e10011) (w 0x307201ac0c7011e 0x114401a89530032 0x66317800f005a 0x2a01ac001084d)) (q (w 0x10c00080350a8e 0x348201ac00f0112 0x3a404f882506d2 0x33423d8b9b00f6) (w 0xbcc5d886b3017e 0x4006800b15ca 0x2cca006c035001e 0x2ec401cc0010d66))) (q (q (w 0x640168035001a 0x118c01382b0801b 0x2ec432d86b30e2e 0x1e643eb87d10fc6) (w 0x400480030f9a 0x1cea006c00d002e 0x344c3c040179372 0x10b43e640198e7e)) (q (w 0x18c422881430ef6 0x9e0048003007e 0x2b5c22083ff02d9 0x19940e881cd088a) (w 0x13ac3f288d5019e 0x1ce42f083690bba 0x1e643eb87d10fc6 0xd600480010006)))) (q (q (q (w 0x2e3421985010735 0x31c1458c3b05ca 0x430f808f01aa 0x93201dc1430012) (w 0x181c1a7803d8142 0xb9404a85eb0516 0x50c01d848f15f6 0x340008027006a)) (q (w 0x2cc13240278012 0x1dec2018277087a 0x1f343f187d50eb6 0x18bc22886310286) (w 0xd60048003007e 0xe145528c0905b9 0x8f457d84fd0aaa 0x12ec1cd85bb09b6))) (q (q (w 0x23c1458c3b024e 0x24000861f1796 0xf4303403b8286 0x17ac1f283e90516) (w 0x2bec26082e5012a 0x3c0a1803b091e 0x340008027006a 0x8e4122400d8012)) (q (w 0x9e004800f0bc2 0x1201ac109183d 0x175446a80cf08c6 0x196c359832b0d46) (w 0x2ec401b81c706d2 0x1f5c3e887e30e72 0x1600080030f9a 0xee04489c70489)))))) (q (q (q (q (q (w 0x1acc01d825f01fd 0x107400280011762 0x3401380090bc2 0xfa403680e8800b) (w 0x21d404a810907de 0x2552013c8c10a46 0x1aac009403b885a 0x8e40138bb10cb6)) (q (w 0x97a009c005001e 0x3c00680278002 0x71c1b4801a807b 0xe4c00e82c1006e) (w 0x196c1fa803b0016 0x5c00c83ef1762 0x5c02d80010b2a 0x3c002800d007a))) (q (q (w 0x2d4417540018026 0x524002c0f10006 0xbac0138001001b 0x2f12009c0030002) (w 0xd42f089530a56 0x2bc5e7815f0012 0xbac0788c4116d2 0xac00980010006)) (q (w 0x1cc446e876a8003 0x32443b540138ec2 0xf6a00bc7610eca 0x3a00cc8c5164a) (w 0x6e0168001004a 0x8e45d880430071 0x3c00d80090bc2 0x3e00485e1048a)))) (q (q (q (w 0x345415a4005800a 0x17e42f0833119f6 0x31044598b69015e 0x3c4004800d000a) (w 0xc00782eb0002 0xde2000c0090bc6 0x103c2468001063e 0x2d52001c001063e)) (q (w 0x62421a8a9b07de 0x1164383827104d2 0x21c2002c0010466 0xc1c21a87d30432) (w 0x431a806f141e 0x112c00082690016 0x80c002800b195e 0x5945d886b3128e))) (q (q (w 0xdac00040058002 0x3614780008013 0x2007c17d0001 0x81c000401b82fe) (w 0x960648000803b 0x2013c0c50001 0x9b4000402b84d6 0xd61348000805b)) (q (w 0x201bc26f0001 0xa4c000403982f2 0xf64be80008077 0x2021c5af0001) (w 0x1b14000404d842e 0x1462f48000809f 0x2029c5c70001 0x26bc000405593c2))))) (q (q (q (q (w 0x166234800080af 0x202dc6350001 0x2e8c000405f8b5a 0x1ae576800080c3) (w 0x2036c5f30001 0x30e40004071939e 0x1d60fe800080e7 0x203bc6bf0001)) (q (w 0x184c000407d8c0a 0x20630d800080ff 0x2042c33d0001 0x128400040899906) (w 0x24e1248000811b 0x204ac0cb0001 0x25c00040999516 0x26e5428000812f))) (q (q (w 0x204ec1f30001 0x2324000409f955a 0x28e2ab80008143 0x2052c6330001) (w 0xdbc00040a78c82 0x2b622d80008153 0x2057c5c10001 0x66c00040b38f62)) (q (w 0x2e66228000816f 0x205dc4bd0001 0x76c00040bd8182 0x3063538000817f) (w 0x2062c37b0001 0x8c000405d80ba 0x31e0a880008047 0x2064c2010001)))) (q (q (q (w 0x6940004087810e 0x3360f180008197 0x2068c32d0001 0xe2c00040b18162) (w 0x36e2d381268003 0x1f743f286570ab9 0x37e3e9887081bb 0x29ac30683530609)) (q (w 0x12ec09380db0866 0x24059803700de 0x123402940b3817e 0x65c20c871a80a7) (w 0x2104424829f0902 0x211c3d0883b107e 0x177433287d5102e 0x2bbc4678bb10d66))) (q (q (w 0x207c5ef840a817f 0x3a406b80a681b7 0x1bc03385d311fe 0x214040809300fe) (w 0x1405740a7804a 0x1ec5cd8c2507ea 0x1784012800b064e 0x1624680c5014e)) (q (w 0xc438582b7016d 0x2c2f080051396 0x123406280a7004a 0xc606f8868800b) (w 0xfd410c827b0d6d 0x179405981650062 0x124183842f086a 0xc9c19a807b00d2)))))))) (q (q (q (q (q (q (w 0x29c012800b008a 0xc6002848d018a 0x11841fa87cb0b2d 0x1acc0cf80b701ba) (w 0x1a4385895d0dea 0x272c4a28bb10712 0x9400580050062 0x1624680c5014e)) (q (w 0x1407886231441 0x162468025014e 0xc602980450195 0x29e06280050a66) (w 0xc0c21486911041 0x178406983f5056e 0x2be06280310016 0x2ce43882c910e5))) (q (q (w 0x2a844a987cb0b21 0x374059830d153e 0xe8c29d80bf071e 0x257400580af09f6) (w 0x1bd44148bb10d66 0x29c0628031128a 0x31429940a7800a 0x2f141fa8690815f)) (q (w 0x2e406988d117b6 0x62059c0f10bc2 0x2c17582d3053a 0x660628031015e) (w 0xfd4237838f089d 0x2c0598019078e 0xc405380af056a 0x292002c005018a)))) (q (q (q (w 0x2b200cc005004e 0x1600c848b000a 0x1a00cc0f10929 0xbc2002c005004e) (w 0x2e6c36d8b011486 0x24f429e800b15de 0x3142e1806702ca 0xc1c03d80030916)) (q (w 0xc9c0348045066a 0x178c5b64003804a 0x214049842f0bb2 0x20403f848d00de) (w 0x94002801b014a 0xc62ef80048037 0x5415983231409 0x2d2c08e83ef0156))) (q (q (w 0x271c24d803100ee 0xbc02480d90026 0x1bc031870b033e 0xe44e580890712) (w 0x9400580050012 0x3144628b250d1a 0xca001c0030036 0x560628045019a)) (q (w 0x6e00a80530149 0x1012012c5e312a1 0x94067403387ee 0xfc009810512a6) (w 0x1407480ef005e 0x5401988c50d1a 0xc4062800b0006 0x1ec04180168027))))) (q (q (q (q (w 0x2c9400580330026 0xc00a80c5118a 0x15cc2bb80da8027 0x1b5c2b6807900ca) (w 0x3bc00e802f007e 0xfac06082710bc6 0x2314359868d0026 0x6c24580051762)) (q (w 0x33a001c003002a 0x9c001401392a6 0x1c2001c0270032 0x9c001870704e2) (w 0xe0028003003e 0x1d0a002c1ff00c1 0x1d4c5cc873f078a 0x563a9874b0152))) (q (q (w 0x179200bcb650aa9 0xc01c805d017a 0x6c5e787068037 0x49c0ee80c104e2) (w 0x6e001803900ba 0xaa00ec08d0055 0x179200fc0450b4a 0x6c06280230142)) (q (w 0x183c5e740258006 0x94026403181e2 0x1a4193401b8036 0x17400285e4804b) (w 0x9c001801b0242 0xfc4a88a78800b 0x20406880cd00de 0x8c01c801f0bbe)))) (q (q (q (w 0xfc036401b818a 0x744a880128067 0x142ef801b0012 0xe4013801f0236) (w 0xc06280230066 0x2d2004c0270032 0xc9c0dd8057037e 0x4e001813f008a)) (q (w 0x6fc5ea815b0375 0x2bbc44c868d0db6 0x25440b28271118a 0xa643e58a130026) (w 0x4fc23f82c10182 0x49c16783e103ba 0x2406380050bbe 0x3ba009c0390006))) (q (q (w 0x5200cc03f0462 0x1b6c5d8871703aa 0x5600c806515de 0x9c400a80311131) (w 0x1d423f8087004a 0x474027805f0b16 0x142ef81650026 0x1340018009018e)) (q (w 0xaa002c0270012 0x3140118039195e 0xac01d80f88013 0xcc00480f1007a) (w 0xc0118039004e 0x5c0004009818a 0x11416e82b3154a 0x12c26d81df0b76)))))) (q (q (q (q (q (w 0x31401c8127027e 0x242f085e30022 0x132001c0050006 0xe0048003004e) (w 0xc08e8caf00e9 0x1d400680310012 0x9c001811d0012 0xc00480968007)) (q (w 0x2bbc4a581ac8007 0x1f2004c02f000b 0x21fa006c0030192 0x1552008c8471956) (w 0x11c075401383ca 0x26c0b28008802b 0x5e13880098056 0xc03281c9172a))) (q (q (w 0x5e00b88988033 0x310200cc0270031 0x3c405c8bcf00e6 0x6606180188037) (w 0x76039804700a1 0x255200fc5e30031 0x254c54d8bf91556 0x23144998b3303c2)) (q (w 0x1784011c5dd0cca 0xf0c209402581aa 0x8c04c891708ba 0x10c52e40238bc2) (w 0x9424680910046 0x3bc00e804703c2 0x1bc04f40238122 0x10d414f88ff04e2)))) (q (q (q (w 0x2b942ee8a9b0cca 0x7400f80190046 0x178413340258006 0x8c572800b004a) (w 0xc00e801f0032 0x962f080188047 0xae0058ae504cd 0x97c10a85e100ed)) (q (w 0xc0648071011e 0x28d2011c0230032 0x178c20a811d00aa 0x178422e82990566) (w 0x3a44dd80d7021a 0x1041d2839f00c6 0x34e418f851700b6 0x162018c4e31952))) (q (q (w 0x92c36f4033995e 0x11fc1c480110aba 0xb6c0a28abb07de 0x24cc0488003120e) (w 0x1bd42ee8665118a 0x4600c85e3128a 0x71c0f48c4b0451 0xa7c1388009006a)) (q (w 0x262ee86490cca 0x1f8c3f282c90fa9 0x178c00880090fae 0xc04880ef0082) (w 0x8c01884e70a76 0x1d0a008c0250032 0x1043a887530592 0xcc00b80ef038e))))) (q (q (q (q (w 0x251437a8829003e 0xc01880250022 0x139c01180190a76 0xc60208ada8023) (w 0xc02180910441 0x1cc45d982628067 0x22c00f89b90ea2 0xc2f080310066)) (q (w 0xd601180110032 0x12434d896310d5 0x275c016896107de 0x140d7827102ca) (w 0x162ee86371132 0x1ce462584830161 0x142ee8649038e 0xcc01a80ef005e))) (q (q (w 0xc1f185e10062 0x4424780190046 0xc033807c800b 0x514001402d8022) (w 0xc400480488063 0xc0218a2f06ae 0x3bc0208011091e 0x26fa004c023005a)) (q (w 0x1f400b81e9038e 0x3bc02089450dea 0x940168009003e 0x8c00180050016) (w 0x2bec00340058022 0xdc00781270146 0x23c03880c9042a 0x1400680190bc6)))) (q (q (q (w 0x4c0934005804e 0x60c035838309b2 0x3104517800f09fe 0x19c00e80690176) (w 0x3a400c8003002a 0xaa003c00501e2 0xa4001801b003a 0x1c00c85e3000a)) (q (w 0x1e00280f10dde 0x60c27f838309c1 0x300a004c1e5145e 0x49c004840501ca) (w 0x1a4620813500d6 0x59404782eb003a 0x27400a8067006e 0x640018007091a))) (q (q (w 0x3a4075802f02be 0xaa003c00501e2 0x6400d85e30106 0x3c4003809501d2) (w 0x1bbc00180050052 0xe013800501e2 0x3c407580410041 0xe0028003004e)) (q (w 0xc38382710001 0x186 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h48 h55 h59 h61 h67 h69 h73 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564807 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4081,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u73 Z1273 73),(R u48 Z2241 48),Z3341⟩,⟨(R (R Z533 u9 9) u15 15),Z1510,Z2499,Z3665⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1840 98),Z2745,Z3849⟩,⟨(R (R Z1070 u69 69) u81 81),Z2053,Z2989,Z3949⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4110,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3506⟩,⟨Z610,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3724⟩,⟨(R u82 Z910 82),(R (R Z1900 u69 69) u97 97),Z2776,Z3879⟩,⟨Z1129,(R u73 Z2100 73),(R (R (R Z3093 u28 28) u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4128,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1430,(R u48 Z2341 48),Z3574⟩,⟨(R u73 Z650 73),Z1746,(R (R Z2646 u119 119) u123 123),Z3773⟩,⟨Z952,(R u98 Z1948 98),Z2875,Z3907⟩,⟨(R u32 Z1184 32),(R u98 Z2152 98),Z3197,Z4028⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z4152,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,Z1481,(R u63 (R u48 Z2388 48) 63),Z3617⟩,⟨(R u79 Z752 79),(R (R Z1796 u67 67) u97 97),Z2692,Z3813⟩,⟨(R u82 Z1011 82),Z2011,(R (R Z2935 u59 59) u61 61),Z3928⟩,⟨Z1218,Z2198,(R u128 (R u127 Z3292 127) 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4091,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1283 u81 81),Z2253,Z3427⟩,⟨(R u79 Z544 79),(R u32 Z1515 32),Z2525,Z3683⟩,⟨(R u79 Z808 79),Z1854,(R (R Z2750 u119 119) u125 125),Z3860⟩,⟨(R u18 Z1077 18),Z2064,Z2994,Z3954⟩⟩,⟨⟨⟨Z289,Z4114,Z289,Z289⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2307,Z3524⟩,⟨Z614,(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3737⟩,⟨Z917,(R u34 Z1906 34),Z2782,Z3883⟩,⟨Z1141,(R u73 Z2109 73),(R u128 Z3108 128),Z4009⟩⟩,⟨⟨⟨Z353,Z4132,Z353,Z353⟩,(R Z1443 u96 96),(R u48 Z2345 48),Z3579⟩,⟨(R u79 Z660 79),Z1764,Z2654,Z3787⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1979 u55 55),(R (R Z2883 u55 55) u64 64),Z3912⟩,⟨(R u32 Z1191 32),(R u98 Z2160 98),(R (R Z3201 u61 61) u64 64),Z4032⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z4156,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R (R Z1496 u95 95) u125 125),(R u63 Z2399 63),Z3632⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1802 34),Z2706,Z3828⟩,⟨Z1027,(R u48 Z2020 48),Z2958,Z3933⟩,⟨Z1235,(R (R Z2219 u111 111) u123 123),Z3318,Z4053⟩⟩⟩,⟨⟨⟨⟨Z141,Z4099,Z141,Z141⟩,(R u18 Z1306 18),Z2265,Z3488⟩,⟨(R u79 (R u73 Z551 73) 79),Z1533,Z2541,Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,Z2755,Z3864⟩,⟨(R u18 Z1094 18),(R Z2086 u9 9),Z3001,Z3958⟩⟩,⟨⟨⟨Z303,Z4119,Z303,Z303⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3539⟩,⟨Z626,(R u34 (R Z1729 u2 2) 34),Z2623,Z3756⟩,⟨Z934,(R u34 Z1917 34),Z2789,Z3895⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),(R u128 Z3115 128),Z4017⟩⟩,⟨⟨⟨Z385,Z4144,Z385,Z385⟩,Z1452,Z2363,Z3594⟩,⟨Z694,Z1769,Z2665,Z3794⟩,⟨(R u82 Z997 82),Z1985,(R u128 Z2902 128),Z3916⟩,⟨(R u32 Z1199 32),Z2172,(R u128 Z3217 128),Z4038⟩⟩,⟨⟨⟨(R u73 Z455 73),Z4160,(R u73 Z455 73),(R u73 Z455 73)⟩,Z1500,(R u48 Z2450 48),Z3639⟩,⟨Z777,(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3833⟩,⟨Z1039,(R u48 Z2028 48),(R (R Z2964 u123 123) u125 125),Z3937⟩,⟨Z1248,(R u48 Z2224 48),Z3325,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4106,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1325 82),(R Z2274 u112 112),Z3495⟩,⟨Z572,(R Z1552 u96 96),(R u34 (R u18 Z2561 18) 34),Z3716⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,Z2762,Z3874⟩,⟨(R u82 Z1109 82),Z2093,Z3017,Z3983⟩⟩,⟨⟨⟨Z316,Z4123,Z316,Z316⟩,Z1423,(R u48 Z2331 48),Z3546⟩,⟨(R (R Z640 u9 9) u15 15),(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3762⟩,⟨Z938,(R u98 Z1937 98),Z2805,Z3901⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3177,Z4023⟩⟩,⟨⟨⟨Z404,Z4148,Z404,Z404⟩,(R (R Z1470 u31 31) u61 61),(R Z2377 u112 112),Z3613⟩,⟨Z718,Z1780,Z2679,Z3803⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z2921,Z3922⟩,⟨Z1211,(R Z2191 u59 59),Z3223,Z4043⟩⟩,⟨⟨⟨(R Z511 u66 66),Z4164,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u32 Z1504 32),(R (R u48 Z2459 48) u64 64),Z3647⟩,⟨(R u48 Z792 48),(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3841⟩,⟨Z1051,Z2041,Z2969,Z3943⟩,⟨(R u73 Z1264 73),Z2233,Z3333,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4083,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1274,(R u48 Z2242 48),Z3382⟩,⟨(R u79 (R u73 Z539 73) 79),(R u32 Z1512 32),Z2511,Z3670⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1841 98),(R (R Z2747 u119 119) u125 125),Z3854⟩,⟨(R (R Z1072 u69 69) u81 81),Z2056,Z2990,Z3950⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4111,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1337,(R Z2299 u61 61),Z3517⟩,⟨Z611,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2594,Z3726⟩,⟨(R u82 Z912 82),(R (R Z1901 u69 69) u97 97),Z2778,Z3880⟩,⟨Z1130,Z2102,(R (R (R Z3094 u28 28) u59 59) u64 64),Z4002⟩⟩,⟨⟨⟨Z336,Z4129,Z336,Z336⟩,Z1436,(R u48 Z2342 48),Z3575⟩,⟨Z654,Z1751,Z2647,Z3774⟩,⟨Z961,Z1955,Z2878,Z3908⟩,⟨(R u32 Z1187 32),(R u98 Z2154 98),(R (R Z3198 u61 61) u64 64),Z4029⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z4153,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,Z1490,(R u63 (R u48 Z2390 48) 63),Z3618⟩,⟨(R u79 Z755 79),Z1799,Z2697,Z3816⟩,⟨(R u82 Z1012 82),(R u48 Z2013 48),(R (R Z2938 u59 59) u61 61),Z3929⟩,⟨Z1224,Z2205,(R u128 (R u127 Z3295 127) 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1288,Z2257,Z3446⟩,⟨(R u79 Z545 79),(R u32 Z1516 32),(R (R Z2537 u81 81) u97 97),Z3684⟩,⟨Z814,Z1855,(R Z2751 u125 125),Z3861⟩,⟨(R u18 Z1081 18),Z2065,Z2995,Z3955⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4116,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3525⟩,⟨Z615,(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨Z922,(R u34 Z1910 34),Z2783,Z3884⟩,⟨(R (R Z1151 u31 31) u55 55),Z2117,(R u128 Z3109 128),Z4011⟩⟩,⟨⟨⟨Z362,Z4141,Z362,Z362⟩,(R Z1445 u96 96),Z2354,Z3589⟩,⟨(R u73 Z663 73),Z1765,Z2655,Z3789⟩,⟨Z970,(R Z1982 u55 55),(R (R Z2884 u55 55) u64 64),Z3913⟩,⟨Z1192,(R u98 Z2163 98),(R u128 Z3214 128),Z4033⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z4157,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R (R Z1497 u95 95) u125 125),(R u48 Z2436 48),Z3633⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 Z1810 34),Z2707,Z3829⟩,⟨Z1032,Z2021,(R (R Z2959 u123 123) u125 125),Z3934⟩,⟨Z1236,(R (R Z2221 u111 111) u123 123),Z3319,Z4054⟩⟩⟩,⟨⟨⟨⟨Z185,Z4101,Z185,Z185⟩,(R u82 Z1316 82),Z2269,Z3489⟩,⟨(R u73 Z554 73),Z1534,(R u34 (R u18 Z2551 18) 34),Z3703⟩,⟨(R u18 (R u1 Z838 1) 18),Z1874,Z2756,Z3866⟩,⟨(R u82 Z1103 82),(R Z2088 u9 9),Z3012,Z3959⟩⟩,⟨⟨⟨Z306,Z4120,Z306,Z306⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3540⟩,⟨Z628,(R u98 Z1735 98),Z2624,Z3758⟩,⟨Z935,(R u34 Z1922 34),Z2800,Z3896⟩,⟨Z1156,(R u34 Z2126 34),(R u128 Z3116 128),Z4018⟩⟩,⟨⟨⟨Z397,Z4145,Z397,Z397⟩,Z1453,Z2364,Z3595⟩,⟨Z703,Z1770,Z2670,Z3799⟩,⟨(R u82 Z998 82),Z1988,(R u128 Z2903 128),Z3917⟩,⟨(R u32 Z1200 32),Z2174,(R u128 Z3218 128),Z4039⟩⟩,⟨⟨⟨(R u73 Z486 73),Z4161,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u32 Z1501 32),(R u48 Z2453 48),Z3641⟩,⟨(R u32 Z789 32),(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3835⟩,⟨Z1043,(R u48 Z2029 48),Z2965,Z3938⟩,⟨(R Z1259 u9 9),(R u48 Z2228 48),Z3327,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4107,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1328 82),(R Z2275 u112 112),Z3496⟩,⟨Z598,(R u32 Z1620 32),(R u98 (R u82 Z2577 82) 98),Z3719⟩,⟨(R u82 Z906 82),Z1881,Z2767,Z3875⟩,⟨(R u82 Z1113 82),(R u73 Z2094 73),Z3071,Z3985⟩⟩,⟨⟨⟨Z319,Z4125,Z319,Z319⟩,Z1424,(R u48 Z2332 48),Z3547⟩,⟨(R u79 (R u73 Z645 73) 79),(R u98 Z1740 98),(R (R Z2642 u119 119) u123 123),Z3763⟩,⟨Z940,(R u98 Z1938 98),Z2859,Z3902⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3194,Z4024⟩⟩,⟨⟨⟨Z405,Z4149,Z405,Z405⟩,(R (R Z1471 u31 31) u61 61),(R Z2379 u112 112),Z3614⟩,⟨Z720,Z1789,Z2680,Z3806⟩,⟨(R u82 Z1008 82),(R (R Z2008 u111 111) u119 119),Z2922,Z3923⟩,⟨Z1212,(R Z2193 u59 59),(R Z3228 u125 125),Z4044⟩⟩,⟨⟨⟨Z512,Z4165,Z512,Z512⟩,Z1506,(R (R u48 Z2460 48) u64 64),Z3649⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1837 98),Z2732,Z3842⟩,⟨Z1053,Z2043,Z2972,Z3944⟩,⟨(R u73 Z1267 73),(R u48 Z2235 48),Z3335,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4087,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u73 Z1277 73),Z2247,Z3384⟩,⟨(R u73 Z541 73),(R u32 Z1513 32),Z2512,Z3680⟩,⟨(R u79 Z804 79),Z1850,(R (R Z2748 u119 119) u125 125),Z3858⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2059 u112 112),Z2991,Z3951⟩⟩,⟨⟨⟨Z247,Z4112,Z247,Z247⟩,Z1341,(R Z2300 u61 61),Z3519⟩,⟨Z612,(R u34 (R u1 Z1663 1) 34),Z2597,Z3733⟩,⟨(R u82 Z914 82),(R (R Z1903 u69 69) u97 97),Z2779,Z3881⟩,⟨Z1132,(R u73 Z2103 73),(R (R (R Z3096 u28 28) u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4130,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1440,(R u48 Z2343 48),Z3577⟩,⟨(R u79 (R u73 Z656 73) 79),Z1752,Z2652,Z3784⟩,⟨(R (R Z964 u67 67) u81 81),Z1958,(R (R Z2880 u55 55) u64 64),Z3910⟩,⟨Z1189,(R u98 Z2157 98),(R (R Z3199 u61 61) u64 64),Z4030⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z4154,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R Z1494 u95 95),(R u63 Z2394 63),Z3619⟩,⟨(R u79 Z761 79),(R u34 Z1800 34),Z2699,Z3823⟩,⟨Z1023,(R u48 Z2016 48),Z2946,Z3930⟩,⟨Z1227,Z2211,(R u128 (R (R Z3316 u96 96) u112 112) 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1293 18),Z2258,Z3449⟩,⟨Z548,Z1525,(R (R Z2538 u81 81) u97 97),Z3686⟩,⟨(R (R Z829 u96 96) u112 112),Z1866,(R (R Z2752 u119 119) u125 125),Z3862⟩,⟨(R u18 Z1087 18),Z2070,Z2997,Z3956⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4117,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2324 u111 111),Z3536⟩,⟨Z616,(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),Z3745⟩,⟨Z924,(R u34 Z1911 34),Z2787,Z3885⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),Z3111,Z4013⟩⟩,⟨⟨⟨Z377,Z4142,Z377,Z377⟩,(R Z1446 u96 96),Z2361,Z3591⟩,⟨Z671,Z1766,Z2656,Z3791⟩,⟨(R u18 Z971 18),(R Z1983 u55 55),(R u128 Z2899 128),Z3914⟩,⟨(R u32 Z1196 32),Z2166,(R u128 Z3215 128),Z4034⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),Z4158,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R Z1498 u125 125),(R u48 Z2446 48),Z3635⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u34 Z1811 34),Z2710,Z3830⟩,⟨Z1037,(R u48 Z2025 48),(R (R Z2960 u123 123) u125 125),Z3935⟩,⟨Z1239,(R (R Z2222 u111 111) u123 123),Z3323,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4103,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1319 82),(R Z2270 u112 112),Z3491⟩,⟨(R u79 Z557 79),Z1535,(R u34 (R u18 Z2557 18) 34),Z3704⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,Z2757,Z3868⟩,⟨(R u82 Z1107 82),(R Z2089 u9 9),Z3015,Z3960⟩⟩,⟨⟨⟨Z307,Z4121,Z307,Z307⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3542⟩,⟨Z638,(R u98 Z1736 98),Z2630,Z3759⟩,⟨Z936,(R u98 Z1932 98),Z2802,Z3898⟩,⟨Z1167,(R u34 Z2128 34),Z3117,Z4020⟩⟩,⟨⟨⟨Z398,Z4146,Z398,Z398⟩,Z1464,Z2365,Z3596⟩,⟨Z709,Z1777,Z2671,Z3800⟩,⟨(R u82 Z999 82),Z1991,(R Z2908 u119 119),Z3918⟩,⟨(R u32 Z1202 32),Z2179,(R u128 Z3219 128),Z4040⟩⟩,⟨⟨⟨(R u73 Z491 73),Z4162,(R u73 Z491 73),(R u73 Z491 73)⟩,(R u32 Z1502 32),(R (R u48 Z2456 48) u64 64),Z3642⟩,⟨(R u48 Z790 48),(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3837⟩,⟨Z1044,(R u48 Z2031 48),Z2966,Z3939⟩,⟨(R Z1260 u9 9),(R u48 Z2229 48),Z3328,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4108,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1329 82),Z2276,Z3498⟩,⟨Z604,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3721⟩,⟨(R u82 Z907 82),Z1886,Z2768,Z3876⟩,⟨(R u82 Z1115 82),Z2096,Z3085,Z3989⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4126,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1428,(R u48 Z2333 48),Z3559⟩,⟨(R u79 Z647 79),(R u98 Z1742 98),(R Z2644 u123 123),Z3764⟩,⟨Z948,(R u98 Z1942 98),Z2871,Z3904⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3195,Z4026⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4150,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R (R Z1473 u31 31) u61 61),(R Z2381 u112 112),Z3615⟩,⟨Z722,(R (R Z1794 u67 67) u97 97),Z2681,Z3809⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3924⟩,⟨Z1214,(R Z2195 u59 59),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4045⟩⟩,⟨⟨⟨Z522,Z4166,Z522,Z522⟩,Z1507,(R (R u48 Z2461 48) u64 64),Z3651⟩,⟨(R u32 Z794 32),(R u98 Z1838 98),Z2733,Z3847⟩,⟨Z1058,Z2044,Z2977,Z3945⟩,⟨Z1268,(R u48 Z2236 48),Z3337,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u73 Z1280 73),Z2252,Z3397⟩,⟨(R u73 Z542 73),(R u32 Z1514 32),Z2513,Z3682⟩,⟨(R u79 Z805 79),Z1852,(R Z2749 u119 119),Z3859⟩,⟨Z1076,(R Z2063 u112 112),Z2992,Z3953⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,Z1355,(R Z2302 u61 61),Z3521⟩,⟨Z613,(R u34 (R u1 Z1666 1) 34),Z2598,Z3735⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1905,Z2781,Z3882⟩,⟨Z1135,(R u73 Z2106 73),(R (R Z3097 u28 28) u64 64),Z4007⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4131,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R Z1442 u96 96),(R u48 Z2344 48),Z3578⟩,⟨(R u79 (R u73 Z657 73) 79),Z1763,Z2653,Z3786⟩,⟨(R (R Z966 u67 67) u81 81),Z1959,(R (R Z2881 u55 55) u64 64),Z3911⟩,⟨(R u32 Z1190 32),(R u98 Z2158 98),(R (R Z3200 u61 61) u64 64),Z4031⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z4155,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R (R Z1495 u95 95) u125 125),(R u63 Z2396 63),Z3620⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 Z1801 34),Z2700,Z3826⟩,⟨Z1025,(R u48 Z2019 48),Z2947,Z3932⟩,⟨(R Z1234 u96 96),(R (R Z2217 u111 111) u123 123),Z3317,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4097,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1297 18),Z2259,Z3458⟩,⟨(R u79 (R u73 Z550 73) 79),Z1532,(R (R Z2539 u81 81) u97 97),Z3688⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,Z2753,Z3863⟩,⟨(R u18 Z1089 18),Z2076,Z2998,Z3957⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3538⟩,⟨Z618,(R u34 Z1720 34),(R (R Z2620 u55 55) u59 59),Z3749⟩,⟨Z926,(R u34 Z1916 34),Z2788,Z3886⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),(R u128 Z3114 128),Z4015⟩⟩,⟨⟨⟨Z378,Z4143,Z378,Z378⟩,Z1447,Z2362,Z3593⟩,⟨Z674,Z1768,Z2664,Z3792⟩,⟨(R u18 Z983 18),(R Z1984 u55 55),(R u128 Z2900 128),Z3915⟩,⟨(R u32 Z1197 32),Z2170,(R u128 Z3216 128),Z4036⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),Z4159,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R (R Z1499 u95 95) u125 125),(R u48 Z2448 48),Z3637⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1813 34),Z2719,Z3831⟩,⟨Z1038,(R u48 Z2026 48),(R (R Z2961 u123 123) u125 125),Z3936⟩,⟨Z1242,Z2223,Z3324,Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4104,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1323 82),(R Z2271 u112 112),Z3493⟩,⟨Z565,Z1536,(R u34 (R u18 Z2560 18) 34),Z3706⟩,⟨(R u18 Z891 18),Z1877,Z2761,Z3873⟩,⟨(R u82 Z1108 82),Z2091,Z3016,Z3981⟩⟩,⟨⟨⟨Z310,Z4122,Z310,Z310⟩,(R (R Z1393 u95 95) u123 123),(R u48 Z2330 48),Z3543⟩,⟨(R (R Z639 u9 9) u15 15),(R u98 Z1737 98),Z2636,Z3760⟩,⟨Z937,(R u98 Z1936 98),Z2804,Z3900⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),(R Z3121 u123 123),Z4022⟩⟩,⟨⟨⟨Z402,Z4147,Z402,Z402⟩,(R (R Z1469 u31 31) u61 61),(R Z2376 u112 112),Z3602⟩,⟨Z713,Z1778,Z2678,Z3801⟩,⟨(R u82 Z1000 82),Z1997,Z2912,Z3920⟩,⟨Z1205,Z2185,Z3222,Z4042⟩⟩,⟨⟨⟨Z498,Z4163,Z498,Z498⟩,(R u32 Z1503 32),(R (R u48 Z2458 48) u64 64),Z3644⟩,⟨(R u32 Z791 32),(R u98 Z1829 98),(R Z2725 u61 61),Z3839⟩,⟨Z1048,Z2040,Z2968,Z3941⟩,⟨Z1262,(R u48 Z2230 48),Z3331,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4109,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1331 82),Z2281,Z3505⟩,⟨Z607,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3722⟩,⟨(R u82 Z909 82),Z1892,Z2773,Z3878⟩,⟨(R u82 Z1120 82),(R u73 Z2097 73),(R (R Z3092 u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4127,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1429,Z2339,Z3572⟩,⟨(R u79 Z648 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2645 u119 119) u123 123),Z3765⟩,⟨Z950,(R u98 Z1943 98),Z2872,Z3906⟩,⟨Z1182,(R u98 Z2151 98),Z3196,Z4027⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),Z4151,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,Z1478,(R u63 (R u48 Z2385 48) 63),Z3616⟩,⟨(R u79 Z751 79),(R (R Z1795 u67 67) u97 97),Z2682,Z3810⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3926⟩,⟨Z1215,(R Z2196 u59 59),(R u128 (R u127 Z3291 127) 128),Z4046⟩⟩,⟨⟨⟨Z532,Z4167,Z532,Z532⟩,Z1508,Z2488,Z3661⟩,⟨(R u48 Z795 48),(R u98 Z1839 98),Z2736,Z3848⟩,⟨Z1064,Z2047,Z2978,Z3947⟩,⟨(R u73 Z1271 73),(R u48 Z2240 48),Z3339,Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
