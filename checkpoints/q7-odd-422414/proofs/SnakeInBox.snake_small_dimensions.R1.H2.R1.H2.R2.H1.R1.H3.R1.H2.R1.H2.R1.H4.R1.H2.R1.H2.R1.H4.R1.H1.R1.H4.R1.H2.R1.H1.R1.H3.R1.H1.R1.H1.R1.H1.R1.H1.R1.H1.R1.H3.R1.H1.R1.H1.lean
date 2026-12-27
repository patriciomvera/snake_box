import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (lf 155655) (lf 63225610018867) (lf 136904298930389) (lf 3162419)) (node (lf 113811198697611) (lf 101717107974297) (lf 106994141352965631956762658) (lf 3449251)) (node (lf 119307280490633) (lf 5302181895) (lf 1135037413930598572) (lf 12214255646)) (node (lf 1417379) (lf 113813078204559) (lf 1153058409375531192) (lf 1835075))) (node (node (lf 11208302727) (lf 133603213631667) (lf 14966939803) (lf 3522881)) (node (lf 1204243) (lf 1414163272302936090) (lf 57731273482311) (lf 1179678)) (node (lf 102814874558611) (lf 15638012103) (lf 134706483585203) (lf 12482723875)) (node (lf 100616656707719) (lf 1008921229322190992) (lf 1139544861982818492) (lf 1876192))) (node (node (lf 1138699) (lf 12685090997) (lf 16980353237) (lf 3539287)) (node (lf 14161436819) (lf 8389107741) (lf 7047274569) (lf 10200793112)) (node (lf 8117414157133615939724) (lf 13758980235) (lf 112434676557187076642734132) (lf 12215238710)) (node (lf 1400875) (lf 7852466261) (lf 3350935) (lf 128658296356966))) (node (node (lf 95117487743115) (lf 100617327796375) (lf 6375989279) (lf 3359083)) (node (lf 2080563219) (lf 581699) (lf 130307900137643) (lf 11678220316)) (node (lf 88521223381137) (lf 13758980237) (lf 66527500640313) (lf 12214640694)) (node (lf 8633913990596238000266) (lf 6376071191) (lf 3440927) (lf 8633913990596238000266)))) (node (node (node (lf 1335431) (lf 63225610002451) (lf 123709622395033) (lf 3408183)) (node (lf 927837190347636870) (lf 136901614297241) (lf 1089997568963535010) (lf 3375485)) (node (lf 7969714099905612644488) (lf 127007486173319) (lf 893009) (lf 1835038)) (node (lf 1876137) (lf 999912930287337614) (lf 1711436585662906428) (lf 16241279043))) (node (node (lf 13355835527) (lf 8929043885775664726162) (lf 122060556353690) (lf 3293509)) (node (lf 3422773267) (lf 103366643826858) (lf 1612345298024710182) (lf 12214992950)) (node (lf 12550643867) (lf 15638143177) (lf 134156727763122) (lf 1835043)) (node (lf 127005875364007) (lf 7718199315) (lf 17249050873) (lf 16644833400))) (node (node (lf 2885902347) (lf 16443220149) (lf 16980353181) (lf 3318163)) (node (lf 99516071190675) (lf 103916399599773) (lf 136904835915945) (lf 100065759117336)) (node (lf 18144022454287) (lf 15772246155) (lf 139104664576213) (lf 1835182)) (node (lf 102816082665643) (lf 16443416787) (lf 3514795) (lf 133056611369066))) (node (node (lf 774704907479523466) (lf 101167352037526) (lf 141302345474265) (lf 3285391)) (node (lf 3691241495) (lf 630857) (lf 129758144315562) (lf 113260167282716)) (node (lf 88521156264080) (lf 15906611405) (lf 1693419987324829752) (lf 133053121708086)) (node (lf 15906349229) (lf 1540282755513466950) (lf 3195173) (lf 15906349229)))) (node (node (node (lf 89070240874630) (lf 92487031319405306755432466) (lf 1117012018828214424) (lf 3211577)) (node (lf 114908697059465) (lf 1116994424628740264) (lf 860261) (lf 3383707)) (node (lf 7969822190145161560200) (lf 1646665) (lf 64329148555347) (lf 15704342558)) (node (lf 1026919682631073954) (lf 123709085573325) (lf 139104664527069) (lf 13825253454))) (node (node (lf 145140366778374) (lf 4094074931) (lf 1810525) (lf 3359055)) (node (lf 10403094675) (lf 1548349) (lf 127008828350631) (lf 1179749)) (node (lf 1286173) (lf 1663051) (lf 66528306159701) (lf 15436374118)) (node (lf 8486285992611741450374) (lf 133604958691475) (lf 3162371) (lf 15704342629))) (node (node (lf 10403045515) (lf 31339772796951) (lf 123709890863261) (lf 3309923)) (node (lf 954862087250813074) (lf 139100905906333) (lf 1117020815994978472) (lf 126454038577176)) (node (lf 10551960966121102983182) (lf 6241755211) (lf 139104933028021) (lf 15704899690)) (node (lf 129205167038635) (lf 16443482325) (lf 3244303) (lf 138554706460786))) (node (node (lf 43432789794827) (lf 66524279136309) (lf 8302034753247350751392) (lf 3359091)) (node (lf 83573018345606) (lf 1876169) (lf 8389501035) (lf 126454307012636)) (node (lf 417827) (lf 44535523139655) (lf 136905641238713) (lf 15033909306)) (node (lf 96218677297294) (lf 1777753) (lf 3326245) (lf 96218677297294)))) (node (node (node (lf 2617368583) (lf 102816485367955) (lf 14832787611) (lf 3350935)) (node (lf 936828446616682632) (lf 33539064422427) (lf 1908965) (lf 3506559)) (node (lf 32437673615379) (lf 5973352521) (lf 1666395641519816754) (lf 1425443)) (node (lf 1324114368157466630) (lf 123709085573265) (lf 1153060609204256988) (lf 133054732320846))) (node (node (lf 92919001391241) (lf 12416622771) (lf 15101305045) (lf 3342675)) (node (lf 12013723795) (lf 68723570860085) (lf 127558852591782) (lf 16241524850)) (node (lf 121506572181645) (lf 12175328511995280900106) (lf 68727597867093) (lf 16643981347)) (node (lf 12416524425) (lf 5973385299) (lf 3260675) (lf 16643981413))) (node (node (lf 13624369291) (lf 1396146124410372118) (lf 9298167940976408625308) (lf 3424615)) (node (lf 30238650343447) (lf 4094107681) (lf 1630362445917274154) (lf 138548666662936)) (node (lf 18144022470681) (lf 7315628109) (lf 9298276040562678857908) (lf 102266795671606)) (node (lf 129204361715851) (lf 6376071251) (lf 3522841) (lf 129204361715851))) (node (node (lf 113809185431691) (lf 3825639449) (lf 9445746396616225063072) (lf 3252619)) (node (lf 84628054252200188107210772) (lf 125358554317000) (lf 139104127639725) (lf 138548935098396)) (node (lf 1466531) (lf 12322848423588720590862) (lf 1153058410180968664) (lf 128655343566906)) (node (lf 11745411214) (lf 5973286937) (lf 3309863) (lf 11745411214))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225878454323) (lf 123709622493337) (lf 3277107)) (node (lf 113811198697607) (lf 136901614297269) (lf 106994141370980030466244642) (lf 3473785)) (node (lf 101715631349897) (lf 127007486189767) (lf 1067481769849749676) (lf 12482723870)) (node (lf 1482915) (lf 999913480378728646) (lf 2072701) (lf 1876035))) (node (node (lf 13355786375) (lf 133602945163411) (lf 14161633435) (lf 3547567)) (node (lf 1812111379) (lf 103916399648939) (lf 1612345848116297798) (lf 1179683)) (node (lf 10537361555) (lf 13490512009) (lf 133605898215603) (lf 12483584058)) (node (lf 127005875314855) (lf 1008921229322158224) (lf 3129438) (lf 15436873830))) (node (node (lf 1812062219) (lf 12416622741) (lf 14832803997) (lf 3244381)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 8121032777) (lf 10200834072)) (node (lf 8117414155484147122316) (lf 15772278987) (lf 139104933028083) (lf 12483674170)) (node (lf 58827831861259) (lf 7852499029) (lf 3416479) (lf 133056342933606))) (node (node (lf 95118293082253) (lf 828762948696850582) (lf 1843423) (lf 3391851)) (node (lf 3691175955) (lf 614467) (lf 129207851638955) (lf 100066027552796)) (node (lf 123705863938201) (lf 14832771277) (lf 1693419988130267224) (lf 15369420854)) (node (lf 12684992683) (lf 6376022087) (lf 3490079) (lf 12684992683)))) (node (node (node (lf 1204363) (lf 63225878437907) (lf 136904298930329) (lf 3424567)) (node (lf 79724190736521) (lf 136901614280857) (lf 1089999767986790562) (lf 3391869)) (node (lf 7969822190145161576596) (lf 113263121064070) (lf 860241) (lf 827422)) (node (lf 1482925) (lf 1712209) (lf 1711436585126035516) (lf 16643981379))) (node (node (lf 11208417415) (lf 8929061900174174208146) (lf 122060556288154) (lf 3342661)) (node (lf 5570256915) (lf 103366643826842) (lf 128108608643271) (lf 12483428410)) (node (lf 12550627475) (lf 14564270217) (lf 133605831098546) (lf 1835171)) (node (lf 127005338427527) (lf 12470512450370236071954) (lf 17249050849) (lf 16913268860))) (node (node (lf 5033385995) (lf 9002857885867424759956) (lf 139103322218709) (lf 3514795)) (node (lf 117108257235091) (lf 139100906021037) (lf 136904835670185) (lf 102264782405656)) (node (lf 18144022421519) (lf 1053955576194228362) (lf 139104664576181) (lf 1425509)) (node (lf 96218878664843) (lf 14295916693) (lf 3547567) (lf 136355146301546))) (node (node (lf 918828891648401546) (lf 100617260679318) (lf 141302345474209) (lf 3375473)) (node (lf 3691175943) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 15033663516)) (node (lf 123156108116112) (lf 15906480269) (lf 141303956283609) (lf 136351656640566)) (node (lf 15906218125) (lf 1540282755513466902) (lf 3227941) (lf 15906218125)))) (node (node (node (lf 1105927) (lf 102816619602099) (lf 14967087315) (lf 3359035)) (node (lf 114908697043081) (lf 1116994424494424216) (lf 893029) (lf 3408255)) (node (lf 1269787) (lf 5436416071) (lf 64329148555315) (lf 16241279006)) (node (lf 1368103) (lf 114912858316945) (lf 139104664527037) (lf 15369617486))) (node (node (lf 84122371432583) (lf 4094107701) (lf 68725718556701) (lf 3440975)) (node (lf 12013707411) (lf 4094124085) (lf 127558852821190) (lf 1876112)) (node (lf 51129505521691) (lf 58829174317131) (lf 66528306159669) (lf 15704342563)) (node (lf 8486322021408760414342) (lf 16309182611) (lf 3187075) (lf 15705350250))) (node (node (lf 11476787339) (lf 1396146674501828646) (lf 139103322218653) (lf 3342691)) (node (lf 954862087519248530) (lf 1135011022429913260) (lf 1925227) (lf 128653061865496)) (node (lf 10551960966121102950414) (lf 7315497035) (lf 9298276040563618513076) (lf 16241770610)) (node (lf 129204227498123) (lf 14832803989) (lf 3277077) (lf 138555109113976))) (node (node (lf 43432789794823) (lf 3825655833) (lf 9445746397716005191840) (lf 3391859)) (node (lf 100065692762246) (lf 1745101) (lf 7315742797) (lf 128653330300956)) (node (lf 811043) (lf 44535523139599) (lf 141303956185305) (lf 12483076154)) (node (lf 11745444006) (lf 8120901717) (lf 3162407) (lf 11745444006)))) (node (node (node (lf 4764852231) (lf 133603213615283) (lf 14832722075) (lf 3375425)) (node (lf 936836693155233932) (lf 32439015923739) (lf 1941733) (lf 3539327)) (node (lf 32437673615371) (lf 7047159881) (lf 1666395641519685682) (lf 1425571)) (node (lf 100617059377319) (lf 123709085556881) (lf 1153060609204256956) (lf 136353267253326))) (node (node (lf 110511187435657) (lf 12685058227) (lf 15101305037) (lf 3359063)) (node (lf 14161207443) (lf 68723570860061) (lf 127008761233574) (lf 16644178040)) (node (lf 6936696433977169445004) (lf 13893214411) (lf 68727597867061) (lf 16644333688)) (node (lf 15637881001) (lf 6241820755) (lf 3285391) (lf 16644874360))) (node (node (lf 13624500363) (lf 101717107957927) (lf 1826911) (lf 3457383)) (node (lf 2080579607) (lf 499745) (lf 1630361895557480490) (lf 10469228572)) (node (lf 2214846493) (lf 14027432139) (lf 2039929) (lf 12214362166)) (node (lf 129205167022219) (lf 5973368903) (lf 3244315) (lf 129205167022219))) (node (node (lf 96216999387271) (lf 8120639541) (lf 1859683) (lf 3375481)) (node (lf 84628054252200188107210760) (lf 1630279) (lf 130307900154029) (lf 286750)) (node (lf 1859747) (lf 12322848423038629232654) (lf 1153058410180968632) (lf 133053390143546)) (node (lf 96218677297294) (lf 8120901657) (lf 3162411) (lf 96218677297294))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 136903762026649) (lf 3309875)) (node (lf 783705509597364358) (lf 101717107875993) (lf 133606435250403) (lf 3187075)) (node (lf 119309428007049) (lf 113812943986823) (lf 1135037413527748780) (lf 548894)) (node (lf 1417385) (lf 999913480378728590) (lf 1711436585663037532) (lf 15435874371))) (node (node (lf 10134610055) (lf 133603213598867) (lf 122060556353738) (lf 3178821)) (node (lf 1812127763) (lf 103916399583387) (lf 1612345848116297766) (lf 1335440)) (node (lf 102814874558603) (lf 14564335817) (lf 134156727894226) (lf 13825064995)) (node (lf 127004935774343) (lf 1728595) (lf 2105567) (lf 15705309290))) (node (node (lf 2885804043) (lf 16443187381) (lf 16980353229) (lf 3293533)) (node (lf 10182981059645553156114) (lf 103916399665309) (lf 13282196222757368004680) (lf 10939990040)) (node (lf 8117414157133615890572) (lf 13893197963) (lf 136905641320661) (lf 1425475)) (node (lf 1342104577679573002) (lf 14564368595) (lf 3449251) (lf 136354877866086))) (node (node (lf 112710479126669) (lf 101167352135846) (lf 15101321423) (lf 3457387)) (node (lf 30238650327047) (lf 680003) (lf 129758144512202) (lf 102265050841116)) (node (lf 123705863938193) (lf 15906513101) (lf 1693419988130267192) (lf 126456051843126)) (node (lf 15906218155) (lf 6376022039) (lf 3522847) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 92484965266054652776169490) (lf 136903761928345) (lf 3506487)) (node (lf 114908697059469) (lf 136901614182553) (lf 1876069) (lf 3416479)) (node (lf 7969822186296669536392) (lf 126457260597382) (lf 202317388120144) (lf 1875998)) (node (lf 1876141) (lf 5436465229) (lf 141304224719069) (lf 16912449603))) (node (node (lf 13355901063) (lf 1482805) (lf 120960373571738) (lf 3244363)) (node (lf 5570453523) (lf 103366643761306) (lf 128108608643239) (lf 13825605710)) (node (lf 12550627467) (lf 15638012041) (lf 2007157) (lf 1876003)) (node (lf 127005875298439) (lf 16309199059) (lf 17249018081) (lf 15435874405))) (node (node (lf 5033517067) (lf 1499191) (lf 123709890928797) (lf 3162467)) (node (lf 99516339658901) (lf 139100906021021) (lf 1117020816129425576) (lf 113259898847256)) (node (lf 17044242358287) (lf 1679437) (lf 134706483601589) (lf 1876142)) (node (lf 129204361732267) (lf 14832836821) (lf 3383707) (lf 138554169589866))) (node (node (lf 918828892453707914) (lf 1515577) (lf 141302345441489) (lf 3457393)) (node (lf 100615582834835) (lf 1679561) (lf 129207784521898) (lf 10469810204)) (node (lf 319523) (lf 8707854109071898132620) (lf 141303956283577) (lf 138550679928886)) (node (lf 1062952877763674252) (lf 1540282755513368598) (lf 3260709) (lf 1062952877763674252)))) (node (node (node (lf 1006706695) (lf 100617462112403) (lf 14967087307) (lf 3391803)) (node (lf 720655664502898824) (lf 1531963) (lf 958565) (lf 3441023)) (node (lf 17044376608787) (lf 5973286983) (lf 64329148424243) (lf 16643981342)) (node (lf 56628540137479) (lf 123709085573321) (lf 139104664395965) (lf 126457662455886))) (node (node (lf 92919001325703) (lf 7852204085) (lf 68725718491165) (lf 3457359)) (node (lf 14161191059) (lf 4094124061) (lf 127558852821158) (lf 15436218470)) (node (lf 103914386186389) (lf 58829174300683) (lf 68727329415253) (lf 16241279011)) (node (lf 12416524455) (lf 133055135768722) (lf 3195139) (lf 16241279077))) (node (node (lf 13624270987) (lf 1396146674501828630) (lf 139103053717661) (lf 3359079)) (node (lf 1237015) (lf 1135011022027194524) (lf 1630362445917470794) (lf 133051108442136)) (node (lf 10551960965571011592206) (lf 6241787981) (lf 9150688575524852891828) (lf 16644423800)) (node (lf 102816082649227) (lf 16443416725) (lf 3375385) (lf 102816082649227))) (node (node (lf 1216014781350232070) (lf 8120639543) (lf 9445746397716005126304) (lf 3424627)) (node (lf 48930482233367) (lf 1876173) (lf 8389501005) (lf 133051376877596)) (node (lf 1368227) (lf 44535523106831) (lf 141303956185273) (lf 15369453626)) (node (lf 96218677297294) (lf 5973385241) (lf 3211559) (lf 96218677297294)))) (node (node (node (lf 4765048839) (lf 133602810945683) (lf 14967005387) (lf 3408193)) (node (lf 936836693155233928) (lf 1414163272303001642) (lf 2007269) (lf 10201727000)) (node (lf 10404098780955983101962) (lf 14027399367) (lf 1666395090623021106) (lf 12214255651)) (node (lf 96218610196615) (lf 123709085524113) (lf 1153060609204125884) (lf 138552290541646))) (node (node (lf 756688309946753158) (lf 12148170901) (lf 16980386013) (lf 3424599)) (node (lf 12013756563) (lf 4094074909) (lf 1908841) (lf 16912613500)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 112434528969722038816768052) (lf 16912449571)) (node (lf 15637749897) (lf 7852433491) (lf 3293443) (lf 16912449637))) (node (node (lf 7453250302387237781643) (lf 101717107957911) (lf 778319) (lf 3506535)) (node (lf 3691192343) (lf 466977) (lf 130307900334283) (lf 10469269532)) (node (lf 2214846489) (lf 14832738507) (lf 66528306077753) (lf 113261912113206)) (node (lf 6862972516324592599178) (lf 5973368855) (lf 3277083) (lf 6862972516324592599178))) (node (node (lf 113809185431687) (lf 8120639513) (lf 63229100089443) (lf 3408249)) (node (lf 101715094462613) (lf 5302198343) (lf 139104127393965) (lf 1335326)) (node (lf 160535408967714) (lf 114912858300615) (lf 1153058410180837560) (lf 136351925076026)) (node (lf 1466419) (lf 66526426865689) (lf 3244331) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 136904298930377) (lf 3359031)) (node (lf 927820697673220230) (lf 136901614297257) (lf 1053968771944571042) (lf 3219847)) (node (lf 6789122479188201341064) (lf 127007083520135) (lf 893033) (lf 13825064990)) (node (lf 1482921) (lf 999913480378695822) (lf 1711436585663037500) (lf 15704342595))) (node (node (lf 11208351879) (lf 6863008549520194945170) (lf 999920077649821850) (lf 3227973)) (node (lf 3422740499) (lf 102816351084699) (lf 1612345848116068390) (lf 1425552)) (node (lf 10537361547) (lf 15638077641) (lf 134156727894194) (lf 13825761358)) (node (lf 100617059360903) (lf 7718215763) (lf 2097374) (lf 16242180210))) (node (node (lf 5033287691) (lf 12685058197) (lf 14832738461) (lf 3342685)) (node (lf 86321931657363) (lf 139100906021045) (lf 136904835915977) (lf 11678187544)) (node (lf 18144022454295) (lf 129206509461643) (lf 136905641320629) (lf 13825851470)) (node (lf 1342130965958639626) (lf 14832804051) (lf 3482023) (lf 138553901154406))) (node (node (lf 112711552868493) (lf 101167352135830) (lf 1827023) (lf 3539307)) (node (lf 2080563207) (lf 811075) (lf 129758144512170) (lf 10469531676)) (node (lf 123705863905425) (lf 14027432077) (lf 1693419988130136120) (lf 128655075131446)) (node (lf 12684992653) (lf 5570617367) (lf 3178789) (lf 12684992653)))) (node (node (node (lf 1335443) (lf 92487031301390908245950482) (lf 1008925627771322520) (lf 3522871)) (node (lf 88520417992841) (lf 833265998702641304) (lf 827491) (lf 3359103)) (node (lf 7969822190145161576584) (lf 126457663250566) (lf 1990771) (lf 15435874334)) (node (lf 1876149) (lf 5436465225) (lf 141304224719037) (lf 15034073166))) (node (node (lf 13356032135) (lf 3825639475) (lf 122059885199514) (lf 3342667)) (node (lf 10134659219) (lf 102816283967642) (lf 128108608413863) (lf 1835152)) (node (lf 837755303000948874) (lf 8560262142083443769480) (lf 68727597867123) (lf 15435874339)) (node (lf 6715398561535624495238) (lf 14295916691) (lf 141304157634784) (lf 15436914790))) (node (node (lf 13624254603) (lf 31339772796967) (lf 139103322218701) (lf 3228003)) (node (lf 117108525703317) (lf 139100905971869) (lf 1049465172316979368) (lf 15033630744)) (node (lf 10551960966121102983190) (lf 5436448843) (lf 139104933028053) (lf 15436464230)) (node (lf 102815948431499) (lf 16443449557) (lf 3211529) (lf 136355683172466))) (node (node (lf 1171471) (lf 3825655861) (lf 9445746397716005191888) (lf 3482023)) (node (lf 100615582834823) (lf 1745097) (lf 1941613) (lf 15369207836)) (node (lf 352291) (lf 1695823) (lf 136905641238745) (lf 113262180548666)) (node (lf 96218744414351) (lf 1540282755110715414) (lf 3309861) (lf 96218744414351)))) (node (node (node (lf 1543626759) (lf 133602945179827) (lf 14832787659) (lf 3522875)) (node (lf 7674566190327676371080) (lf 33539064487963) (lf 1876195) (lf 3473791)) (node (lf 32437673631771) (lf 7047028807) (lf 1666395641519816786) (lf 16912449566)) (node (lf 1324087979878400006) (lf 114912858284177) (lf 139104127525053) (lf 128656685744206))) (node (node (lf 110511187370119) (lf 4094074901) (lf 1567303803253391388) (lf 3490127)) (node (lf 10403111059) (lf 8389107771) (lf 1044962122311188646) (lf 15704653930)) (node (lf 121506572230805) (lf 12175202411205714526218) (lf 68727329415221) (lf 16241680498)) (node (lf 15637749927) (lf 1744981) (lf 3227907) (lf 16242221170))) (node (node (lf 11476885643) (lf 1396146674501730326) (lf 139103053652125) (lf 3408231)) (node (lf 17044108140563) (lf 499769) (lf 1630362445917470762) (lf 136349643374616)) (node (lf 1318945) (lf 7315529805) (lf 9298262528114529304756) (lf 16912859260)) (node (lf 129205167055019) (lf 9003002018649834406036) (lf 3490073) (lf 129205167055019))) (node (node (lf 96216999387275) (lf 66524279136281) (lf 9445746397715736690848) (lf 3342709)) (node (lf 84628054144109948558278664) (lf 1876181) (lf 139104127639757) (lf 136349911810076)) (node (lf 1400995) (lf 12322848423588720623686) (lf 136904835801273) (lf 126456320278586)) (node (lf 11745443982) (lf 8120901705) (lf 3227943) (lf 11745443982)))) (node (node (node (lf 9597689991) (lf 102816619585683) (lf 14967005339) (lf 3440961)) (node (lf 936836693155217544) (lf 1414163272303001626) (lf 1892455) (lf 10470162460)) (node (lf 10404224881745549475850) (lf 14564270279) (lf 134706483716275) (lf 12215148598)) (node (lf 127005338443943) (lf 941365585509941392) (lf 1153060608667254972) (lf 1835109))) (node (node (lf 900812294115631238) (lf 16443154611) (lf 15101304989) (lf 3490135)) (node (lf 14161240211) (lf 8389107765) (lf 8121032807) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 15772262603) (lf 112434676543674628493180980) (lf 16912769148)) (node (lf 1044936279962468488) (lf 6241853525) (lf 3326211) (lf 16913309820))) (node (node (lf 86321394720907) (lf 101717107859607) (lf 778271) (lf 3342697)) (node (lf 30238650327059) (lf 175925887434784) (lf 130307900334251) (lf 10940022812)) (node (lf 2214830105) (lf 15906480331) (lf 66528305946681) (lf 15033876534)) (node (lf 8633859947400709554314) (lf 6376071239) (lf 3359007) (lf 8633859947400709554314))) (node (node (lf 113811198713999) (lf 11511308765289750364184) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 101715631349909) (lf 6912860231) (lf 1135037413930598604) (lf 1425438)) (node (lf 1384611) (lf 114912858267791) (lf 1121530463204868280) (lf 138550948364346)) (node (lf 32439284441139) (lf 66526426767385) (lf 3309867) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f560b681730949 0xe123ebc32505f1 0x16943ecc389063a 0x195634886548fb7) (w 0x186c2efc6910bbd 0x1e8c25f87a88fbb 0x1f8605b82aa8fbf 0x1fc3f1c3930709)) (q (w 0x15942e386828fcb 0x172c31046838cb6 0x1f9e08982aa8c43 0x187c33fc6810cfd) (w 0x1fae24284b28fd3 0x1fb6041807d0d4d 0x168a3f7c4bf0ac5 0x178c2e487f18d32))) (q (q (w 0x168a3fac1530fe7 0x19ec3fbc5cd0d1e 0x1fee348867a8ff3 0x19ea3fec6910d1d) (w 0x12fc3f784a30caa 0x184e34886128fff 0x196a400c7f90acd 0x200e254865b8b8e)) (q (w 0x19ea402c2230021 0x1fe43f747fd8ffa 0x1fee3fd8606900f 0x1292404c3430849) (w 0x6dc26846838d06 0x1f5e1ad87d69017 0x1a44335480d870e 0xe5c17c480f8d1e)))) (q (q (q (w 0x88c13343938726 0x12c4135481181da 0x17962e585e49027 0x7ea40ac1c109cd) (w 0x69c134481783ae 0x884154481981de 0x168c2e5869a9037 0x207e17d83e8903b)) (q (w 0x208637f81d70e05 0x99a411c0ed04cd 0x64c135482581aa 0x20341c448278952) (w 0x992414c5a5101b 0x20ae0d184b90376 0x20b60bc82250021 0x1694417c399070d))) (q (q (w 0x180634286009063 0x20ce0be820f0bce 0x156241ac27504a5 0xae42c34837848a) (w 0xac43f348398a76 0x20ee11c82268fcf 0x20f60f181e50b35 0x1f5a41fc6130c35)) (q (w 0x10a42398475078a 0x189a420c4630856 0x10dc17586430cf2 0x190e0d484b48c4f) (w 0xaaa421c5430a51 0xa140834845859a 0x212614d8258908f 0x182a31bc64b0c6d))))) (q (q (q (q (w 0x1a3430e484b8b8a 0x49c008484d8d16 0x1a3430a484f8246 0x1dc416687aa90a3) (w 0x4a4391884e90a7 0x215622487aa909f 0x4242bc73f0021 0x1c8c008472b8e56)) (q (w 0xbac2e0862a8e47 0xe5417c48598be2 0x11dc227844b10b7 0x216a42ec5ab08e6) (w 0x1a542d1485b8876 0x113c1c8847490bf 0x2174204840305f2 0x183a430c5ab08ca))) (q (q (w 0x112c17c481d903a 0xcec215444f889e 0x6a40f94863888a 0x219e1c882f890cb) (w 0x1c1a434c45f0e2d 0x181a435c45d08be 0x1fec12b46078d22 0x1fa63f4856690db)) (q (w 0xa7a437c6070c35 0x1724306487183fa 0x126c24e85988c1b 0x11d421287d710e7) (w 0x18f243ac463087a 0x1a4431d463d8d02 0x21e642585e090ef 0x18362f1860d04b1)))) (q (q (q (w 0x4243dc0b701e5 0x72c0fb471f8e3e 0x21f60d4826a8397 0x1a2a43fc44505f1) (w 0x17242f148818d1a 0x1d7c13a87a88b93 0x184434385e88bc7 0x16ec301461182fa)) (q (w 0xbaa2ddc5ed0422 0x12742cd45ed8c4a 0x1cfc0c848838936 0x17042f8473f8f7e) (w 0x16ac2d345c182fa 0x22162a1857c8be3 0x149a443c45f0e11 0x222e24b8889893a))) (q (q (w 0x223615580570551 0x13a2447c1d703e5 0x150c293489183ae 0x225624284e69127) (w 0x7e244bc4650b4d 0x1a4431848998352 0x226e2a185788c63 0x1c3244ec45f0dfd)) (q (w 0x118437f489f88be 0xd1421244618e8e 0x228e0d484b89143 0x1be2452c1a903f5) (w 0x1d5a453c2b7056a 0x129a454c6e10582 0x117c38a48ab897e 0x1ee4308827e915b)))))) (q (q (q (q (q (w 0x184638d801084ff 0x2c41e9813701a5 0xf4e3938010826f 0x1c4c393c47d0e21) (w 0x22c623e87a4915f 0x1492459c23d01a5 0x7da45ac497093a 0x22e604088b783aa)) (q (w 0x1bc20d8c1750361 0x22ee3bb870f022e 0x15ea34cc64b0d31 0x99a45ec499093a) (w 0x19b245fc0ed043e 0x1a4433045c78b8e 0xe1a336c67b0cc3 0x1a0433a48c18612))) (q (q (w 0x230e34886708ceb 0x23160c2818b0521 0x162a463c07f0d41 0x213416f48c989e2) (w 0x233616085891197 0x233e26a86610d11 0x234611c82410555 0x15942c288810cf9)) (q (w 0x23560e481f691a7 0x179c46bc6850b61 0x159246cc17d0006 0x14bc38a48db897a) (w 0x237e346867291bb 0x18242b383e104a9 0x19cc2e685c30cf6 0x1fec2b343e18ce2)))) (q (q (q (w 0x146c1f283d904aa 0x64c25443e187c2 0x19cc346865687cb 0x173613a87ca8b87) (w 0xa338c8dd0e2d 0xc322d8c5b30b62 0x14b42c345b3863a 0x1fee297851a8ce7)) (q (w 0x16ce1c485b30709 0x1b5a46ec4f10b0d 0x1d02470c27304ea 0x13c42c248e384ea) (w 0x239e27884d491cb 0x16222e5c5cb0c2d 0x9d43cd46178a5e 0x5ec24b848891d3))) (q (q (w 0x23ae1a183888913 0x23b6029805509d9 0x81c1f0c52f07c1 0x23c625f856891df) (w 0x7da479c1c103f5 0xac42ce48f583ae 0x110443f48f78a5a 0x23e61e7855490ff)) (q (w 0x199247dc12b0851 0x9242cc46658cde 0x78c0fb48fd8b3e 0x2406103829e91ff) (w 0x1824331c68d0cc5 0x240e2e5829c8c13 0x7f42e2860b04a5 0x182e21c885a8b8b))))) (q (q (q (q (w 0x216e1918321037d 0x1962482c2450525 0x10ec17c49078d02 0x21b643685649213) (w 0xbe2485c3cd05f1 0x614149490d880e 0x16041228556921f 0x10e448449118af2)) (q (w 0x244e1fd85669213 0x15e42be81bb099d 0x233e467858a922b 0x12d248bc66509b1) (w 0xe544334919835e 0x246e0da81b090cf 0x1892362c6c50021 0x235e175800311ae))) (q (q (w 0x24760ff820511b1 0x247e2ca82490ab1 0x149a0bfc17f0021 0x884135492188f6) (w 0x11dc1b184729247 0x249e11082ae924b 0x14e442cc85902f9 0xc9423949298a76)) (q (w 0xf3c2cc492b88ea 0x121e24b8486925b 0x1492497c31f0615 0xeb4214893187a2) (w 0x24d61a183829267 0x1d3c17f874710ce 0x118c17d874d090a 0x24e621e859c926f)))) (q (q (q (w 0x24ee2bc81bb0af9 0x10a22ddc5bb02f9 0x53a49ec42f06ba 0x14aa49fc45f01b6) (w 0x85413349418442 0x251629788009287 0x251e193831d0971 0xd2a4a4c4850a49)) (q (w 0x252e214842500b2 0x15524a6c2c105bd 0xb7a4a7c23f0a42 0x5941cf47e98fd2) (w 0xbcc177846f08e6 0x136c14d851c92a3 0x102420182f892a7 0x2436200890c92ab))) (q (q (w 0x255e11f82490551 0x1ea24acc117029d 0xb524adc7ab0b52 0x1441c2495d8b56) (w 0x13dc272495f80b2 0x169419d87e292c3 0x17be2f7817c92c7 0xb7a4b2c2210a4d)) (q (w 0xafc2c382bf046a 0x25a62a284d092cf 0x53a40ec81d04a9 0x59c353496b8fe6) (w 0x25be33d88f092db 0x128a43cc87904a9 0x118c3a44971897e 0x1a0432c897092e7))))))) (q (q (q (q (q (q (w 0x18fa32cc5a30d2a 0x1a061f685a30d32 0x1a3434ac6930b45 0x16144bac68b0d33) (w 0x684142826892ef 0x1a2c346869292f3 0x18ae31582ea8d17 0x1a3634886890b0d)) (q (w 0x12cc349c02f0969 0x1524282818512d2 0x25ee17984850a4a 0x1a9a4bec0790d4d) (w 0x192c31f497f8732 0x168c345858a9303 0x1a0607486809307 0x1a324c2c1db1059))) (q (q (w 0x1a362d1868f056e 0x169a307c6230c1d 0xa41c1468f8b5e 0x16a42d34987870a) (w 0x168c3fe85649313 0x1a2c2c347fd91c6 0x1a343a1468b8b46 0x1a3625f87fd0442)) (q (w 0x10943fec4390e91 0x1184346498b92e6 0x15142a487550eae 0xd0c292852b0a5a) (w 0x1d3c277898b09ba 0x1a5e34b85a28d1b 0xa9c0ee466f8cde 0x263615487429317)))) (q (q (q (w 0xc2c0d783471009 0x25a427684b3096a 0x1414242818503ca 0x1c6c3a6897b05e6) (w 0x121429285490a56 0x261c186468d8d1a 0x16b42d348058706 0x99c01581b092d3)) (q (w 0x15c4c5497b84ca 0xd7c4b984249317 0x1d3434682f906d2 0xac415b898c8d1b) (w 0x263e074814e931b 0x10424c8c9690e91 0x203c2d1499392da 0x26560b386c6901f))) (q (q (w 0x15a44cbc6a704fa 0x1a1431249998cf6 0x14e424182eb0c9a 0x14343f784a3071e) (w 0x192c335867b0cba 0xfa431d863f0d22 0x1b1a312c2ff097e 0xfec238863b92da)) (q (w 0x1d1c230862507e2 0xda41b28757100a 0x1d141a6835f09ee 0x134c287874b0e32) (w 0x1d2434683a509de 0x18963a789910eaa 0x189431fc3ad05f1 0x18964b9868d0e9a))))) (q (q (q (q (w 0x160232ec0bb04cd 0x1a4626484b5036a 0x151c17c84fb0321 0x68c25a499b8792) (w 0x149a4cfc4c9133b 0x10aa4d0c547042e 0xda427d84ed1316 0x12141d682f906be)) (q (w 0x12d40d280109317 0x13b421584c900ae 0x149c1af83691336 0xeb41d9898b05f2) (w 0x1214346874d0e36 0xc2a4cdc9730c4a 0x12cc4d1c4b5005e 0x269e18484ba934b))) (q (q (w 0x202e259880b0975 0xa8430ac6990c29 0x26a612482aa8d33 0x61c00884d10d25) (w 0x13b4215855900ae 0xd7c27b83690a4e 0xecc23182f91316 0x266c4058749075a)) (q (w 0x1214346874d0e36 0xfec31d46258c4a 0x1a3645482de8c77 0x1a4e2d485430b31) (w 0xbe4433833d1009 0x266e45485889317 0x26ae19f843b0849 0x16224d6c1b7099d)))) (q (q (q (w 0x59435349af8a5a 0x26ce1cd86a69363 0x85c29449b588de 0x25cc4c849b78a8e) (w 0xbae31482ea9323 0x1562314c33f0849 0x26e6292852b047e 0xcfc212843b0e91)) (q (w 0xb7a4ddc74d05f2 0x26ea4dec27d02be 0x4b421749bb92e6 0x18d63378634937f) (w 0x1d3a337c0e904a9 0x33c1eb46598cb2 0x270e2c185ae9383 0x196230ac615053d))) (q (q (w 0x1d1c17f852508f6 0x1d243a784391012 0x26444dd8755138b 0xe2c4b68470938f) (w 0x18d631a83769393 0xfec13e88a90fd1 0x1a9c363815702ca 0x18d41c589c908e2)) (q (w 0x1d1c3a4874f05fe 0xf4421288090662 0x26ec4e3852d0a92 0x271231ac9910eaa) (w 0x1d544dd8635079e 0x1ff440446359322 0x18d64dd863508c2 0x1d523fec44b0b31)))))) (q (q (q (q (q (w 0x25cc31a49918cb2 0x11d41e684768c6b 0x61426889a49377 0x118c21482a703ba) (w 0x134448c49c580b6 0x440ee8223030a 0x202c4e28309105a 0x14ac29283d10a8a)) (q (w 0x1c6e3a6871b00b6 0xbe248cc5ab0b3d 0x1d3438d89c5867e 0x18d444a848509ca) (w 0x99231ac7490c4a 0x264238dc2670056 0x22ca4c8c5a70b5a 0x5ec24348b38166))) (q (q (w 0x8ae0bc822a890f 0x15520d7c175035d 0x12742ab4555893a 0x122e0bd848a8aaf) (w 0x772114c1790451 0x5dc0f041dd82ee 0x77e0bb81de83c3 0x154a0d9c1750365)) (q (w 0x5e41134553893a 0x20de24e8836844f 0x140a2acc49d0ab1 0x126426645038936) (w 0x133e24c84ce899b 0x1412268c49909a1 0x126c27f45058936 0x140624d850089ff)))) (q (q (q (w 0x20ea431c46710c5 0x127447c483b82f2 0x253e24e894e91f3 0x71a48fc3d1123d) (w 0x125429f41c782de 0xce617183388a7f 0x131219bc2e3066d 0x12542a044c58922)) (q (w 0x14f624a853c8a83 0x83a108c1710421 0x5c4106420f82e2 0x65e0b68196841b) (w 0x7121d5c2e50755 0x5b40cc41c582de 0x12060b984808333 0x120a23fc17308fd))) (q (q (w 0x119c450448382e6 0x25e607789789143 0x2172404c4671011 0x5c4419485d88ca) (w 0x21d62d588749067 0x254213fc73904fd 0x16f40014951889a 0x16fe2df80028b7b)) (q (w 0xa2dac5b50005 0x16e400145b78b6e 0x16e62f3817c8007 0x5f22f3c5e902f9) (w 0x1a6c2d1417d8bd6 0x175e32585d68b47 0x19322ecc6230bb1 0x1a142f945e98d0a))))) (q (q (q (q (w 0x17ce34285fa8bd7 0x179a2dac6870b69 0x19e432745e78d0e 0x17de33c85f68bf7) (w 0x5f22dbc6790b6d 0x19a4001417d8cf2 0x188e32486448007 0xbaa2dec6490b79)) (q (w 0x18642df42eb8c92 0x5d60ba80108b7f 0x420c1c1830021 0x5dc008417b82f6) (w 0x5e60bc801082ef 0x420c0c1810021 0x1cc400846198dfa 0x192639b80108c8b))) (q (q (w 0x42325c6df0021 0x1a94008464d8e76 0x2600481908023 0x642006c00d0321) (w 0xb9c240400f801e 0x11fe173847e8323 0x642240c2e70905 0x123c23f4191891e)) (q (w 0x1206247848088ff 0x253a241c4970915 0x127448f448b8792 0x19a62d589388c9f) (w 0x1a0233cc45f131d 0x18fc31a468188be 0xfcc17546858e9a 0x118c4c8468787ee)))) (q (q (q (w 0x118419f84e508f6 0xcfc4c584e5126e 0xbcc312874d08c6 0xcfc31f46858d0a) (w 0x121427286350e9a 0x159231ac6850c4a 0x19ec2c3863f85ae 0x1a1634a87f71102)) (q (w 0x1d5427884bf113a 0x14b42a485450eae 0x1d3417c83ad0a4a 0x18d43a8874f090e) (w 0x3400481788d37 0x1b7e3fb896e8d4b 0x216237ec2b505bd 0x78c16a43198632))) (q (q (w 0xaac0f181de8e63 0x1cde00580bf055e 0x181239dc7f70c35 0x1a1c2f746058b7a) (w 0x1a144cc853b123f 0x1c643a2874b0fee 0x253e19d88049273 0x260423883f107d1)) (q (w 0x118417f87f11272 0x12fc4d9894f0e8e 0x26e43aa84f1074a 0x169c2d585ad0eae) (w 0x1a6c179834d0876 0x1d443a784870e9a 0x183c12a44618c6a 0x24c61e389308d37)))))))) (q (q (q (q (q (q (q (w 0xf2629383c90a55 0x239a230c46308c1 0x140a49cc6970cca 0x262e2ce896f83d2) (w 0x24e43a847fd8ffa 0x252a4c7c7571273 0x18d43a682f90872 0x26463a682f9075a)) (q (w 0x10c422688a91305 0x3842df49998eae 0x194a4e3c15301ce 0x1d2c0c889670b82) (w 0x1a2430d850f0e32 0xcc421249678fee 0x55c4b3898f931e 0x266424f897f08e2))) (q (q (w 0x16ac3a8875709e2 0x149423d898e92cf 0x13c44cc8967079e 0xeb43a885ab0eae) (w 0x1d3417c84611322 0x259e44e85a70c6a 0x263e18082fd11ad 0x259a407c80f0a19)) (q (w 0x22340ef496788c6 0x26660b284749323 0x207a4e4c4510736 0x11ec4dc880b074a) (w 0x272e032809a903f 0x12e24e6c5bf0c71 0x273e17d84bd0326 0x24824e8c9b312cd)))) (q (q (q (w 0x13c44c1492183fa 0x12b413249838ea2 0xbcc4c949d38af6 0x118c21d846f08ea) (w 0xcda4c9c96713a2 0xe3c26a84d7009a 0x194c317862b0322 0x10cc2ae850d0b82)) (q (w 0x25342c5858704f6 0x1d143a586e11152 0x27563ab84f10e32 0x7044c689290b0d) (w 0x11ec29182fd09ae 0xbec1c1880b0e8e 0x1d3421283a507d2 0x1d5438c87450e96))) (q (q (w 0x207c49c492989e2 0x198c3a689290662 0x1fc44c086951102 0x275240fc7510eae) (w 0x11c4363815702c6 0x19ac40f83f107f6 0x1fdc33188810c36 0x118424f850f0d2a)) (q (w 0x10ec231834d05e6 0x16ac4e8875512ce 0x118631a87511326 0x1b8415b81290e85) (w 0x1bfa31ac94d05be 0x9f431a881f82ba 0x24a623d89388c6b 0xfac08983a50851))))) (q (q (q (q (w 0x1bfc06d893f131b 0x118c3f885c91302 0x11bc1f8847502ae 0x102c36384630876) (w 0x10ec23189b308de 0x1fcc49f49938b5a 0x259c4c984608fe7 0x18843464461913a)) (q (w 0x259e31082de8d1b 0xbe2426c84d1299 0xb7a4c9c74d0872 0xb342ce49d18e76) (w 0x275e0f2850493ab 0x276e27289d989da 0x1d3a4eec80b0e9d 0x9c0ba49df934a))) (q (q (w 0x20960fe882493c3 0x159a4f1c27d1289 0x188433d82df11ee 0x239a4f2c64110ee) (w 0x14bc23e87ef0cda 0x279e39d86348cdb 0xfac32089e50d19 0x1fcc0898429074a)) (q (w 0x1bfc36380db04fa 0xbe41cf895102ce 0x11bc31d81570e9a 0x25fc4c9846308e6) (w 0x18ee231899308de 0x99405b80ef02e9 0x251413688e304ce 0x145c28c83db03fa)))) (q (q (q (w 0xbfc3a7880b08f6 0x279c1bb86c705f6 0x1094214833100b2 0x217c33a852f0e9a) (w 0xf6e3aa87f10c6e 0xcc3a080ef0211 0x49c3a18611040e 0x13943a8468d8252)) (q (w 0x22a42c384ef09e2 0x1a363ab84230d1a 0x1d3417d82ff13b9 0x10ac34686c68e87) (w 0xddc1f4833107f6 0x146c28b847b0e86 0xf6c1d283cb075e 0x1a2431e86750c6e))) (q (q (w 0xe7c3fb885f0fe2 0x14bc3a682f90e8e 0x25fc1c587550eae 0x11843a9863b0b56) (w 0x118c4c984710eaa 0x1b844cb894c87b7 0x1d543fb861b1362 0x261c308451b82ae)) (q (w 0x1a2a346c42312be 0xf6a345c75109e2 0x18ec2d587570a36 0x207c4e843db8eaa) (w 0x279c3ab86690562 0x1b1c231842904fa 0xf6c1e28403079e 0x1d544c9874d05f2)))))) (q (q (q (q (q (w 0x13d442c43db913a 0x18ee278850c8a37 0x153c3a1c98b0b31 0x118c4b483da903f) (w 0x25461a189da87b7 0x15524bfc9b307b5 0x7f415545558492 0x1b1a4c9c1131317)) (q (w 0x15542cf499793c6 0x115c17c45558b32 0xf34496445588aa 0x12144dc492d8aaa) (w 0x276e24284e49367 0x85c4eec54b0a4d 0x27a60d1826893cf 0x27ae1aa835106ed))) (q (q (w 0xce24f6c35f0695 0x27be1bc8377008e 0x135204bc361012d 0x197a1a8c35906a2) (w 0x14bc472465f8b82 0x794176850493e3 0x12144ed84ed0c4a 0x12ec19084b48c4b)) (q (w 0x27d609482aa93e7 0x8a24fbc2490ab1 0xabc15689f98476 0x27f60fe825493f7) (w 0x27fe2a5821b0a4d 0x30a500c1250559 0x2fc1da4a03818e 0xcfc4d58a058856)))) (q (q (q (w 0x281e23182f30876 0x11bc504c39d0d4d 0x28364ba85889417 0x21c2507c2fb0965) (w 0x21c621485290226 0x146a508c5070ac9 0x1624509c53b0a72 0x10fc4cd4a158b16)) (q (w 0x30439b499b8862 0x12f425f89de8e6f 0x1d4424184f10d0a 0xf6c50387530a5e) (w 0x1d243aa875706de 0xfc4204899693bf 0x285e5048748932f 0x11c24f1c3fb13c5))) (q (q (w 0x1b1c4b68997142e 0x266c3a4875513c6 0x1d4c29786951102 0x277c3a487550eae) (w 0x1b8445489bc92db 0x26563538995132f 0x12ca4cdc7eb0e9d 0xcc43a787eb1252)) (q (w 0x18d42b4842b097e 0xc7c19486c704fa 0x18d623083f10812 0x11c2494ca0908c1) (w 0x18843ab87550c6a 0x1d2442f867f0b46 0x26f60e885048c6b 0x10c450a843f1151))))) (q (q (q (q (w 0x1d5438c87450e96 0xc4434a88810eae 0x277e3a4896d08c2 0x18d44cac9b11329) (w 0x1d544b6892913be 0x118c2d186210e92 0x105c4d946358e92 0x1392494c74d0c4a)) (q (w 0x14324b6c4ed137a 0x28324d8c38d09ea 0x10aa4dec43f1152 0xbcc2aa49df8662) (w 0x24ac23a83db06ca 0x1d2431a843d0b56 0x2816502842493c7 0x16ac2aa8a0d86be))) (q (q (w 0xf6c17987490c6a 0x16ac5054a178e92 0x285c3a48a198c6a 0x28761a5842a9437) (w 0x252c1da800b017e 0x14b41588668943f 0x188413e880105be 0x18d43a487550b46)) (q (w 0x26343f94a2182ae 0x9f44f286ff01b6 0x1b1c31a85ab02ae 0xfc43a48a170812) (w 0x10f43aa89e31436 0x1d2423187490c6a 0x16ac21e892a8fe7 0x18d43a487f308c2)))) (q (q (q (w 0x278e1108264931b 0x26363a484631319 0x43c08880af01a5 0x200447b82de93cb) (w 0x1fcc50c846091ef 0x1b1a50bc74908c6 0x285c1f884091442 0x26343a487f308c2)) (q (w 0x26362318a0a8fe7 0x18d43a4843d0fe5 0x1fce2e086768c6b 0x111e223844305f1) (w 0x1394276836913ad 0x5f42fe81c693af 0x12cc01781ae9417 0x8e41154a17896a))) (q (q (w 0xfba50cc26b04d2 0x77250dc3a901c2 0x139427684fb00ae 0x288e26384b29443) (w 0x2896259831f1349 0x289e206840505f1 0xb7a514c4c71221 0x48c2144a2b856e)) (q (w 0x258619f8960945b 0x16a42a882c70b39 0x28c62fa8198945f 0xaa415680bd0451) (w 0xbbc19389109467 0x11bc3a6897f146b 0x18d43a484630b5a 0xb04284858a92ff))))))) (q (q (q (q (q (q (w 0x18ba51bc7f70d12 0x27bc03880730b7e 0x28dc17f8a1b06f2 0x1d1448884bd1362) (w 0x1b8421887570e32 0x18dc3fb866b087e 0x1d3c3a987f11302 0x10e421d83db1452)) (q (w 0x18d43a485ad12fe 0x244637f84d30e9a 0x28de2dc85f30389 0xb0c15d833509ae) (w 0x1d2c4c1893909e2 0x1b8421887570e32 0x11f434a8663087e 0x28a43a787530ea2))) (q (q (w 0x25fc21c843b07b6 0x1d3431a87490b5a 0x16b44da42c39222 0x118c161843d0c6a) (w 0x28241ed49118e92 0x18d42d6846f1222 0x1d2423182c3087a 0x217c33a85168587)) (q (w 0x44c1d2893c9223 0x1bfc06d814f07d6 0x28143eb847502ae 0x10041f884630b5a) (w 0x172420586c70876 0x1d3448687f11302 0xb0e3a486350586 0x9aa49cc4bd0965)))) (q (q (q (w 0xa0c2be497f843e 0x28261248556936b 0x28a627c82d10b3d 0xf6a51cc039021d) (w 0x167a51dc2ef05e6 0xb449744fd89fa 0x26d62a389b4947b 0x53a51fc3b30a55)) (q (w 0xd7c2124a4181b2 0xd8c17c4a4386d2 0x291611082aa86c7 0x291e2a3821b0a51) (w 0x266e17d82ff1335 0x252524c2bf0b81 0x186c4a64a4b80c6 0x55c21f86e10fee))) (q (q (w 0x1d5c231847708de 0x16b42be826d064e 0xb0c3a48461080e 0x26f42374a4d8c6a) (w 0x16b4526852d08c6 0x11841938757080e 0x26f631a82c30e92 0x16fc11880e31039)) (q (w 0x12a400c817d032e 0x17ec2fb874f0902 0x11c316862f0c4a 0xddc1bc89ef0662) (w 0x13d427887511336 0x18dc48385850b12 0x1fdc3f8885f0d12 0x143c38c87450e96))))) (q (q (q (q (w 0x9b42bc852d0eae 0x118420389bd0b02 0x18d416187490b5a 0x1a24284858482fb) (w 0x15e429687570fee 0x16b42308407137a 0x5f431a82c30e92 0x10c42d6898c82fb)) (q (w 0xb0c230840702fa 0x11ba0bec6350e92 0x150c2bc8327087a 0x11842d6840702fa) (w 0x25cc31a82c30e92 0x275c1798a0482fb 0xf1450242c392a2 0xc7c40245099012))) (q (q (w 0xcec50245f78706 0x18960f281dc8bf7 0x153e177854f1229 0x184603e80790c21) (w 0x17ea31ac81f05f1 0x2e4155471985e6 0xb0e1a182c28e97 0x10aa3a7c23f1351)) (q (w 0x14c1c24751888e 0x24561a384ed103f 0x16824c6c3030705 0x2fc346448b8916) (w 0x1a361a188090856 0xbe24cdc0e902a5 0xd7448549bd8762 0x293e3f9853c949b)))) (q (q (q (w 0x10ba528c5450a49 0x662529c3b30256 0x295612a825301d6 0xe0a3f1c33d0fc5) (w 0x14b42944a57867a 0x296e11282ae94b3 0xe223fcc7f90ad1 0x70c26d4a5d8612)) (q (w 0x29861d98a2c94bf 0x1602531c3090971 0x288a532c4c9051a 0x119c2d34a238606) (w 0x29a60be874714cf 0x16742cc836512dd 0x19405e813c92df 0x3b44aa80c704ce))) (q (q (w 0x9b413e88e30d8e 0xf6a471c1650e9a 0x258e4188963063e 0x298447189450ea5) (w 0x11c41f889630c22 0x1d1c51d886708ca 0x5943ab874d02fa 0x1d2453485ad0eaa)) (q (w 0x258e41682aa91c7 0x238a535c6891429 0x238e3538749087e 0x275c1ed83030911) (w 0x1a341a1843b0706 0x1d54454852f0d16 0x11942878a690b5a 0x1d1c3a48a3b10ce)))))) (q (q (q (q (q (w 0x238c3ab874d02fa 0x5f444b874687b7 0x11ec49b86588d17 0x265a32cc92912a2) (w 0x238c20486c70e76 0x1d541ed875308c2 0x1b1e3a48a690b5a 0x219c23286590d19)) (q (w 0x1d54176874d1476 0x1d242308a690b5a 0x5f43a383db0ea6 0x18844ca847087b7) (w 0xf6c4c185a30862 0x28ec43384650d8e 0x1d5c3a6817d0e8e 0x29a445485ad0eaa))) (q (q (w 0x1a2a0bec8e30e92 0x5f63a4817d0b56 0x15f21edc5ab112d 0x101c22746598aa2) (w 0x166a345c47708ea 0xe44486468d8a96 0x1cee242880a8d8f 0x1d1e01580bb02e9)) (q (w 0x75c0fc81ab090d 0x1d360ea82ac8e93 0x1daa3aac3b3085d 0x75c157475784fa) (w 0x22a624284ec9017 0x146a471c2bb0b15 0x46c2df49298986 0xafc16f49378232)))) (q (q (q (w 0x8d42c4498384f6 0xbe24cac2bf05be 0x11bc4cbc451089a 0xacc13c82de9477) (w 0xab411d82ae84f3 0x3c006871e94d3 0x4a41564a6d8ec6 0x1d0403f86a894df)) (q (w 0x29ce05e852894e3 0x1492536c00914d9 0x7e253ac3cf078a 0x76402e4a7780f6) (w 0x29e60eb82ac80bb 0x29d253dc3990d51 0x2041c44a7d890a 0x2a0611d859c94ff))) (q (q (w 0x1092541c3430a11 0x7e2542c42b017e 0x1d8c5364a878056 0x2a261cc847494db) (w 0x4fa545c2250555 0x512546c2cd0242 0x2762547c1410162 0xbe24ecc9db090a)) (q (w 0x121453e8a250652 0x86c2a385269523 0x2a560cf81f29527 0x2a5e15680bd0551) (w 0x4f409f81e700d5 0x2a6618182f880d7 0x64c0fa4a9b90c6 0x2a7e15d86da953b))))) (q (q (q (q (w 0x12ea550c87f0851 0x81c28c4aa38326 0x170e2e18516954b 0x7e2553c8e70f55) (w 0x2e40bc4aa98326 0x10ac1e383629557 0x89a1b1c31d085e 0x2ab62958525047e)) (q (w 0x27ea557c67f0ac9 0x7640fb4ab183aa 0x2ad60d381f89567 0x7ea55bc1a904d1) (w 0x6ba55cc17702ea 0x6be25984bb036e 0x1896276862509c9 0x15ea55dc3290971))) (q (q (w 0xd8c1c24abd899e 0x11f428b43638712 0x2b0645e87ba957f 0x2362561c20704a5) (w 0x2822562c2e7091e 0x7a428245958b2a 0x9c01484ba9413 0x2b262978564958f)) (q (w 0x14a2565c3c70769 0xeb45504acd8176 0xae414e4aa185f2 0xc0c55d42b983fe) (w 0x11cc3638474959f 0xc32568c88708b6 0x150c4b24ad3863e 0x13ac151822695ab)))) (q (q (q (w 0x16642cd835d0476 0xa8c275435d89ee 0x2b5e2cc859b082e 0x167256cc41d0b4d) (w 0x13b415185a70826 0xca42bd883b15b2 0x1494060835d05f2 0x29d42d485430a4e)) (q (w 0x126c56b822686bb 0x1494060835d031e 0xd762d485430a4e 0x1a9427c82cb0b35) (w 0x15e441d82390932 0xd742d4857d1276 0x150c29385250182 0x139c1af84ec86bb))) (q (q (w 0x5f4230888695af 0x61c11381d70652 0x14940608329099e 0x2b5c17c44618a4e) (w 0x133e24c8a750652 0x133a56dc0e907d5 0x116c2d3446188c2 0xcfc21d842a899f)) (q (w 0x118c2d34add88c6 0x13ec0e884ea95bf 0xcfc207828d0d4a 0x13ae11c82ed05ea) (w 0x2b7c2758ad912d9 0x15ec41d8a7506ba 0x149c29280c108c2 0x1449781ae88c3))))))))) (q (q (q (q (q (q (q (q (w 0x6ac0fc44eb83ba 0x5e4570cac712db 0x1a9410d84eb03b2 0x289424d84fb0992) (w 0x119c4ed89d909da 0x3041ae85a7083a 0x118623085270a4a 0x7442768ad90a49)) (q (w 0x15f411c86a51076 0x11842bc84991276 0x118629385250182 0x13ae153842309d9) (w 0x2b5c2738a090559 0xadc48185a29413 0x14942758a089207 0x17fa275c35d0a4e))) (q (q (w 0x19220e2c1c50b7a 0x2b663db800d0012 0x240bb817503e5 0x1444f04ae3801a) (w 0x2a5c4f0c1f703e6 0x2b8e0078ae295cb 0x724572cae50559 0x2ba63868ae315cf)) (q (w 0x1c34004800d0c31 0x9aa575c70d001e 0x20da576c1a701de 0xaaa577c5270792) (w 0x10ba578c2af03c6 0x27cc1854af38182 0xcb419184b895eb 0x2bde24284ba8647)))) (q (q (q (w 0x14a257cc4850969 0x6d40f94afb817e 0x2bfe1658a3295fb 0x16742cd83690a05) (w 0x2c060f285028b37 0x734581c4f909cd 0x72447f82ac960b 0x2c260da81f0960f)) (q (w 0x2c2e2e086530321 0xd2a586c1ef055d 0xaaa587c42f127a 0x1d72588c8d10452) (w 0x11f43b24b1385fe 0x2741b3806c962b 0x6d40fc4b17812a 0x2c6e0eb84ec9633))) (q (q (w 0x2a2a58ec1d715f9 0x13c43884afb95f6 0x2c860ce8a76963f 0x7240ea817715d6) (w 0x1ec03b81749647 0x2c8e59181f703e6 0x2c9638684311081 0x2c9e03d80770c31)) (q (w 0x674594c07b03e1 0xe6c1ce82f89657 0x2a1e0128a86965b 0x2aaa597c1e515d5) (w 0x9a41328b31950e 0x6140c58ae89667 0x4ac4f04ae983d2 0x15f419489ac966b))))) (q (q (q (q (w 0x26b42c04b378af6 0x2cdc2ab83cf05de 0x8cc1aa83188aaf 0xc662c385850a1a) (w 0x26b61a481270855 0xe861d082ed0745 0x9244ab80570555 0x7940f943a3847e)) (q (w 0x7e402981e092af 0x6d40c28afd1673 0x2cf601d81089677 0x167a537c2cd14dd) (w 0x4a42144b3f90fe 0x170e2e184a29683 0x1672407c4f1101d 0xc7c3f54b43859e))) (q (q (w 0x2c3124b458652 0x2bac0d1819f044e 0x14942958547130a 0x67c37f4b47890a) (w 0x12d25a5caeb1693 0x151c57584c91692 0x119c48a4b49890a 0x276c2428365122b)) (q (w 0x267c5754b4d868e 0x2d344ec835d042e 0x149c0608619068e 0x2d2618484851692) (w 0x276c30c833d1379 0x1c345a481e503a6 0x18624dec3030612 0x2b5c1a382f90762)))) (q (q (q (w 0x121438689bd09da 0x12d24dec3030612 0x2d1c5758b498992 0x2b5c19e89db09f6) (w 0x14942a2854705f2 0xc24242870d137a 0x245430c44fb8606 0xd9427b89b90766)) (q (w 0x1c34179833d13b6 0x76437f433d890a 0xd1c4dec4ed122b 0xec624283b10c32) (w 0x6140e684d1142d 0x24c41d88808968f 0xc0c27d833d05f2 0xcf6242870d0612))) (q (q (w 0x2bac0ee819f15e9 0xec602d833d090a 0x73450b8321168d 0x87411183b1030a) (w 0x9a21d8c485000e 0x50c54f44fb8376 0x2bac0e686fe9263 0x153411384fb153f)) (q (w 0xcfc17c83ad0a4a 0xc1c017802d134a 0x121438683b10c32 0x20821d8c05b067a) (w 0x18621d8c3b1052a 0xf244e283070766 0x1c3402d83b10a56 0xd2430c43b1890a)))))) (q (q (q (q (q (w 0x13e45a544fb8766 0x149429589b9047e 0xbbc18389f309f6 0x12141d884e70e1a) (w 0x26940c284d0968f 0xeb429285490a0a 0x2d1c17c84e7067a 0x121438683b115ae)) (q (w 0x26f624289bd0763 0xeb429285490a09 0x2643504b4785e6 0xbe41b583650133) (w 0xc2c5638023168e 0x276c0f2833d0e1a 0x8e24283b109da 0x26e405e85910859))) (q (q (w 0x18641d985250a56 0x8c1778307137a 0x121438683b113b6 0xc1c27d89d88047) (w 0x132459743b185da 0x27144d28ad713b6 0x121438683b105f2 0x8c2a38545067a)) (q (w 0x67c4c281dc8763 0x2bac26484b5005e 0x18622c8c023090a 0x12d450b802f0446) (w 0xb41348226937b 0x12bc2b8830b000e 0x6140e881cd137a 0x1c3417c8ad70b22)))) (q (q (q (w 0x8c2a38545067a 0x24c22b8c4850a56 0x1a242c285870862 0x1fdc27781eb03d2) (w 0x6144de81cd09ce 0x14142734931890a 0x2cc38189310b22 0x21ac30c882d017a)) (q (w 0x15c417684c7060e 0x14b42a383b10a56 0x1c5c011833d090a 0x11842d687088763) (w 0x121429382170ae3 0x24c62ba82688b23 0x7e42d3841d0c49 0x149c06082271262))) (q (q (w 0x26f624289a50a4a 0x26f411081d109d5 0x2694264859115d6 0xc1c563802f005a) (w 0x149429380c10c32 0x8c19e84850762 0x13e441e8894867b 0x149c10b899f15d6)) (q (w 0x12142a1835d0b52 0x23b40fb86fe8763 0x8c1d8833d03a6 0x85c4cf8aeb090a) (w 0x2822275c4850046 0x89c4c284ed00b2 0x2c00284850a8e 0x13ac01183b1067a))))) (q (q (q (q (w 0x8c24284eb0ae2 0x1427d84ec89d7 0x14ac01183b1067a 0xcf448a848509d6) (w 0x2762011c0230762 0xcf62a584d105da 0x2bac10b85270a8e 0x16c0ec81d3035e)) (q (w 0x121425d81b7000a 0x18620d7c0230fd6 0x149c0ee80c10356 0x74e2a38a930a4a) (w 0x86c30c81ab03b9 0x13ae29285270182 0x138457581d3067a 0x121425d81b703ca))) (q (q (w 0xcf60d780230fd6 0x13ea2b8c6010b71 0x152c4dc86ff0356 0x62c0e984eb0a9a) (w 0x8c24284bb0e1a 0x2a7c19e89db035e 0x1fac24284bb036e 0x13c04c41af8046)) (q (w 0x1bfc0d5861911da 0xec42688327065a 0x8c3f584bb036e 0x26624281af09da) (w 0x62c0d48ae9044d 0x156429381d38dfe 0x12ec0db84d105de 0x14140c580230fd6)))) (q (q (q (w 0x6bc273809915ae 0x74c1e4433d890a 0x141419e84c705f2 0x8c25d87eb0e1a) (w 0x12140d78ad709ce 0x151439d40998132 0x131c17c41d385de 0x2bac27c81d31372)) (q (w 0x1c34060821d0a4a 0x8c3f584bb036e 0x12140d78ad709ce 0x13e42ac40998132) (w 0x152c28241d395d6 0xbe426381d30316 0x2b5c04c85270792 0x12ec0db81af09ce))) (q (q (w 0x1c3424280230fd6 0x2661a183848047 0x11941cc807f0709 0x11f44018696835f) (w 0x1df41fd86ca83a7 0x1dac1fd86c8843b 0xec619384d0867b 0x13ae3d483fb0d9d)) (q (w 0x13ee17782f3073d 0x8aa2c8c05303e5 0x180613482650172 0x1c4a2c8c59103f1) (w 0x6dc0fc46ff8046 0x5660ac8a40836f 0x13aa39dc2190555 0x2aaa401c3f10b02))))))) (q (q (q (q (q (q (w 0x20f615582ad03aa 0x50244ac4310851 0x13c036491586c2 0x26f621f8840930b) (w 0x103a4e2c0cd0221 0x16524edc2ed05e6 0x1fc308459587a2 0x1a9600786a48c23)) (q (w 0x286a504c45f15b5 0x117c4cd4a1788be 0x286e0b98ac49337 0x153a45ac8b51371) (w 0x16a4345454f85ee 0x7160b781c48d17 0x253a4dcc8bd166d 0x124c28d494f85da))) (q (q (w 0x24a624889288a37 0xd8a509c4931425 0x117c4e3436388ce 0x18d62d48634938f) (w 0x24d24d5c4631355 0x89457d493588ce 0x153e2d4854e9483 0x253a54fc00b1561)) (q (w 0x119c161494f88ce 0x1ff62d587fc8587 0x1d62db85d100e9 0x17461e485590a4d) (w 0x4ba558c1a71431 0x6ba097c005000e 0xb425c4ac58686 0x1fac24289a295b7)))) (q (q (q (w 0x268e23e84a48fd7 0x6c2574c34306c5 0x1f1a0d8c22b000e 0x134257dc79d05fe) (w 0x1f4a597c4b513e6 0x122259bc7c7097e 0x16c0ee4b478a46 0x65a0eec4e709ca)) (q (w 0x197c2624b4b8bea 0x197e24184b2898b 0x2d3604180810c31 0x2d3e2738ad70a09) (w 0x2d463e184bf0f9d 0x2d4e3e084bf0f95 0x19325aac00f1571 0x1eec004800d001e))) (q (q (w 0x2bd657a84ba96af 0x2d6600283470b65 0x2bba5adc4630855 0x14bc3df4b5d8442) (w 0x5ea5afc7bb0f6e 0x125c004800d001e 0x2d8e10986a496c3 0x345b2c00f02e9)) (q (w 0x2da6297876a96cf 0x4ac47d80c10555 0x2db625f856496d7 0x2bce0958af30555) (w 0x2b9252ec08314b9 0x119c2174b6f83ae 0x2dce094842a96e3 0x1c4a5bac2c11191))))) (q (q (q (q (w 0x26bc2be4b778a52 0xab41648b62935f 0xac1334b79855e 0x99a5bdc22113c6) (w 0x2df601581a116c6 0x18625bfc1c903e5 0x14430c4b8180f6 0x1b6a5c1c025016e)) (q (w 0x1444524b858252 0x9c0128268970f 0xc9c19285809713 0xabc02888fe9717) (w 0x2dc1574b8d8552 0x2d2e2f38b4a971f 0x7e25c8c331085d 0x9925c9c1a71712))) (q (q (w 0x68c57a4b958352 0x25d64ba8616972f 0x1c425ccc2ff0e0d 0x158a5cdc7130046) (w 0x2e7628d892907ee 0x2d825cfc20704a9 0xaaa5d0c283050e 0x26a44b24ba3858e)) (q (w 0xa140cd82689353 0x2e9e0e48a96974b 0x2ea6007800902ed 0x3c006800907a5) (w 0x8541324bab8f26 0x3c004872a842b 0x240084bad801a 0x1c0a5d7c00d001e)))) (q (q (q (w 0x1b225d8c6cb01b6 0x2eb25d9c0e901b6 0x243224bad8f42 0x19163d7800d001e) (w 0x136256cc00f15b1 0x3a412b4bb58662 0x2ee608b8158976f 0xaba306c0e90c19)) (q (w 0x4b40ed84ed168e 0x24820edc5a5137e 0x159441a84a50a5a 0x248633f884b120e) (w 0x1b3a4dfc1d11605 0x15b44b24b03917e 0x57416f4b4796ba 0x1240e34bbb84e6))) (q (q (w 0x99a5dec29d053e 0x2b325dfc223159a 0xdac2824acd9556 0x125411a85ee86d7) (w 0xe8c3f081749783 0x994133802b0492 0x1c221d1c23f048a 0x12642bc47e181d2)) (q (w 0x5743874bc3893a 0x8842944bc58da2 0x2f2617f8378978f 0x262487c18b121d) (w 0x7ac04d409988ce 0x2f360ce81f89797 0x29ba5e7c60f1069 0x7045da4bd183ae)))))) (q (q (q (q (q (w 0x1fc5e9c1f7070a 0x89451f4bd58b4a 0x2f6611a8a4e97af 0x2c2a5edc50f0c01) (w 0x269a5eec52f0a76 0x48439d49a78356 0x12d40db8b2e8e77 0x23ce47984d697bf)) (q (w 0x2aaa5c6c1d51719 0x164455b82650052 0x12ec59781bb036e 0x8325f0c6430352) (w 0x1f4460420d8ae2 0x2f8e1aa850c8ae3 0x662508ca110b0d 0x2aca5f2c5b90bd6))) (q (q (w 0x17c02e4be791da 0x176093834900ee 0x22da5f4c07f10d5 0x1dc0e548b780ee) (w 0x2fb633284d697d7 0x2fbe0ec808103ed 0x2bd25f8c3431509 0xd240ed4bf3958e)) (q (w 0x2fd604181f883b7 0x16c25fbc343130d 0x102c2be4bf98236 0x2d260cf8b4897f7) (w 0x2ff62788bed0d2d 0x21aa585cb0b09ad 0x141c2c34bff8686 0x11941cc84769803)))) (q (q (q (w 0x11cc2268b2c9807 0x27244aa8c0588ee 0x302603781f8980f 0x17ea605c391129d) (w 0x17ee23182f30876 0x96454ec06f1539 0x303e5968476981b 0x30460b3840b0215)) (q (w 0x2552609c0e50b61 0xd944aa4c158722 0xef61de8540982f 0x167a2a0c5eb0b71) (w 0x118c2144c1983ca 0x307621e88869837 0x11cc23a84031659 0x30862a1859c983f))) (q (q (w 0x2fe246dc67f11b5 0x308e2dc8bf98232 0x11da06fc0df1825 0x11444338c13921a) (w 0x11444864c25889a 0x1472613c47508ee 0x19dc23f8519077a 0x16e42e085e9077b)) (q (w 0xd76242835c9853 0x17bc23f85330a31 0x3041134c2b8ca2 0xef632983bc985b) (w 0x11d42398c171259 0x2b8457a4c17887a 0x2bbe5778266985f 0xd8a618c48515e9))))) (q (q (q (q (w 0x23b627688ed00ae 0x2adc13285911661 0x16445994b318352 0x26760dd899c9667) (w 0x14fa619c03b0219 0x14fe2b285690782 0x11f434a866309b5 0x8ec12082648ad3)) (q (w 0x266621f8998986b 0x18fa61bc223147d 0x7340f94c39897e 0x30f60cd86009877) (w 0x243261fc90d08e5 0x59c60f4c418736 0x1bd429786f8983f 0x311613a82de9887))) (q (q (w 0x842623c2750dc5 0xb2453642118c0a 0x7545004605858a 0x340ba826a9403) (w 0x31265b1800f0012 0x1cc61558731055d 0x47e2db85db023d 0x176e0f481e50559)) (q (w 0x2e72625c1a915e9 0x5f2626c5870866 0x313e037819303f2 0x8460b880a90421) (w 0x25b2628c1f702f9 0x21e433c496d8106 0x3a4354487981d2 0x315613785b898a7)))) (q (q (q (w 0x315e0388073023d 0x160262cc1d71651 0x132425c4c5b8996 0xf34194840e98bb) (w 0x1b22207c57d0af6 0x1b023abc8e10eae 0x7e2470cbb301ba 0x345d44c5f8336)) (q (w 0xa141408c489753 0x26441544c4984ce 0x2b663db8ad89323 0x318635d82750d51) (w 0x138602d84e113d9 0x344f6c17504c9 0x2d8c6244c638012 0x31960d186009893))) (q (q (w 0x319e24a84910ac5 0x1c54380827513a1 0x31ae031814098d3 0x31b62ed81d109cd) (w 0x31be0068b631745 0x7b2638c23f0d49 0x19409e4c738562 0x31ae1688c6a98eb)) (q (w 0xb442d2845709f9 0x13f63528c6288af 0x318e06682cf027d 0x31de093812307a5) (w 0x28e24f6c17913d9 0xa144f44a39850a 0x494090872a93d3 0x31ee1428bac98f3)))))))) (q (q (q (q (q (q (q (w 0x186263ec2070c29 0x151c2be4c7f81da 0xbfc2544c818516 0x320e02285bc8953) (w 0x321616482c515d5 0x1bda643c4f10f2d 0x23a43ae4c47988e 0x29b413a8b5691d3)) (q (w 0x322e06781109913 0x34004800f0c95 0x1014067810a991b 0xb4c0f3813c880b) (w 0x149c060883a991f 0x30b42934c918a4a 0xa440874c2d8a4a 0x32560f484e69927))) (q (q (w 0x325e19884310859 0x5e264cc3a711ad 0x2db43be4c9b8446 0xac0844c9d8eee) (w 0x8ec1248526993f 0x13f600784fc9943 0x99438d80ed02e9 0x152c2cd4ca384ce)) (q (w 0x27f2652c5a50316 0xa0c32c49fd81d2 0x2ebe3598bae8cb3 0x3da068c0b301a1) (w 0x321c3ce40318062 0x321e1a1862481ef 0x248a653c6a51125 0x61c6324ca9804a)))) (q (q (q (w 0x340048b6498cb 0x26e62a189b896cb 0x250a115c23f0455 0x155c300494381da) (w 0x6c43004557917a 0x13c44bb41b192f6 0x25ee0bb84ec8c03 0x2f2a646c6ef1919)) (q (w 0x2f2e28084ff06ca 0x2f021b5c1eb06d5 0x118c3f04bc182da 0x1cee162873a8fc3) (w 0x2212610c5a91841 0x93447048858b52 0x23ae23388ea91c3 0x2fea22ec45d1791))) (q (q (w 0x84c4d44bc98b5a 0x2b360038acc9353 0x28d2225c44b0ff9 0x124426247fd85e2) (w 0x13160b78a368923 0x309a51ac17317b9 0x5846034a378b5a 0x2fee2328c2497bb)) (q (w 0x305a48ec1711239 0x15242254c0788c6 0x1ff619287fc8897 0x26e251ac4951469) (w 0x16b45fd49b98b52 0x301e2d58c0697f7 0xed41e382f31439 0x7945d44a1d961e))))) (q (q (q (q (w 0x305e27887a483cb 0x10425cccb990e1d 0x2cda4ddc4771376 0x2812612c7f9128a) (w 0x2d3a3ebc4750fae 0x5d457a4c2783d2 0x32ae004800d001e 0x21ca656c43d08e9)) (q (w 0x66c4474873887a 0x32c610f8178995f 0x2d42659c1a9165d 0x2d62612c7f9184a) (w 0x1dc0f84b598102 0x32de0e681f6996b 0xc6261ec1871879 0x45c14f43198a36))) (q (q (w 0x7ca65dc2bb1973 0x1dc5594b399672 0x32f60bb8b4e9567 0x32fe0bd8b5d13d9) (w 0x330613580c11431 0x330e15682cb18dd 0x73e66181cf18dd 0xab4155821f02ed)) (q (w 0x4fc167800e98df 0xe401d845518d6 0x1fcc29f4cc3818e 0x1fce13d85b88a7f) (w 0x33160eb821f055d 0x12744bf819b1751 0x331e4a089650176 0x64c136847b0d05)))) (q (q (q (w 0x9ac133852b0a5a 0x112421446838a52 0x1a0e25f86829993 0x320e2f780171905) (w 0x7da665c3430b65 0x207a666c05700a2 0x5e4157481f80b6 0xa82662ccc503ae)) (q (w 0x186c47b4ccf8386 0x1d3463748f78fee 0x1976060865c8e9b 0x16ca540c23f1501) (w 0x14aa668c05900a2 0xc32669c0bd017e 0xea464c4cd58076 0xd1404085b29933))) (q (q (w 0x221c2d684ce99af 0x336e1d6886699b3 0x243266ec45f0e21 0xf141da4cdf8676) (w 0x338e0d38bf499c3 0x170a672c86b113a 0x2dea1ecc3d907be 0x116c2f843df96ba)) (q (w 0x219c4c345c3910e 0x28fa5aec88708b6 0x117c66b86191556 0x121c672845b113a) (w 0x16b464d8aee947f 0x227466b88970b86 0x121c672888708b6 0x7541574a3f947e)))))) (q (q (q (q (q (w 0x28fe51f886a9937 0x117c0bd8b830ea9 0x221c22d83db12a2 0x22723aacce50686) (w 0x332c3aa8b838102 0x28fc605845b19ca 0xecc3414755910e 0x117c0bd870f0446)) (q (w 0xf6c2d68951115a 0x28fc6058ce5112e 0x332c5c18755110e 0x21ac51f8ce508b6) (w 0x1d562d688968d07 0x1c4a040c08112f9 0x19b622f870f0cda 0x1c3a4bec45f0c31))) (q (q (w 0x230c55f4a3f88be 0x1fbc3ff867b07c6 0x1c4c457867107b2 0xf66456845f097e) (w 0x221c44b85c30b5a 0x337451f886b0d06 0xb0c60e8a8487c7 0x116c4be83e30686)) (q (w 0x21ac341848919ca 0xf661ec8cdc87c7 0x10bc21584390769 0xd14668888708b6) (w 0x33941f186830016 0x14121f1c86b08b6 0x1acc4334683887a 0x64c2c847ff8732)))) (q (q (q (w 0x2d6c02b84ec9187 0x2e0e22f86a0957f 0x62c0f488f90cd1 0x23e621e85ab125a) (w 0x24b447c8a830a05 0x17ec21e85ab08b6 0xbcc50648f9910e 0xd04096842a941b)) (q (w 0xd144af842a9507 0x9ac0d4889c92bf 0xf8c21480b7017a 0x2f8444e4c1d88b6) (w 0x30741d984831997 0x257c4be8a8517fe 0x221c22d84cf0b5a 0x30761f1886b19ca))) (q (q (w 0xb04467847b1995 0x133c2d6845f0db6 0xe0c66e833109e2 0x21a417c8303126a) (w 0x10f421d8439087e 0x221c22d8c1d0862 0xf8e1f1886b113e 0x30764a583490849)) (q (w 0x2e0a665c45f0e05 0xf8c4358cd18732 0x267463243e3910e 0x232e4658586933b) (w 0x117c380827511dd 0x117c38048ef87c6 0x117c3894c6587c6 0x2304041889c99cb))))) (q (q (q (q (w 0xf6451f48c188b6 0x17ec486897d1182 0x21ac4508887113e 0x117c477871287b3) (w 0x23ec1ec48c19996 0x243445688691182 0x221c43585fb08b6 0x2c3439b43d9913e)) (q (w 0x2fc06084b7070e 0xcc4336831f0652 0xf141da8a050822 0x25541f888c107b2) (w 0x17ec22d890d115a 0x21a444f888710d6 0x14221ecccdd0906 0x1426435845b17fe))) (q (q (w 0x243428488f907b1 0x221c43585fb113e 0xb045c282aa87b3 0x24a455745098562) (w 0x1fa416f83f30c3e 0x7f410085091196 0x1bec389867107c2 0x117c46082750e0a)) (q (w 0x16b40ab8869115a 0xf6423784710b56 0x806443845b18ca 0xf66434852f19c9) (w 0x21ac4438cd10401 0xf8613a8c648403 0x257c542898712f9 0x1352284c45b10d6)))) (q (q (q (w 0x64c23d82570c12 0xca418f8acf0966 0x7f434d86668c13 0xf3c23d852909aa) (w 0x2e0a30fc3ad14ea 0x121c45a83b30c22 0xbe418f86091052 0xcec4aa88e10c3e)) (q (w 0x13c413a85090662 0x21ac1008887099e 0x22b466e8c65113e 0x11b4267460990d2) (w 0x1b6a304c8870c12 0x221c4a68b8302ca 0x2f545c1461182ae 0x184430d8661113a))) (q (q (w 0x21ac278845b08e2 0x221c13a845f10d2 0x133c6688c65115a 0x221c4358cdd0c12) (w 0x112c43344cf8b86 0x337c28443918722 0x227c22d886b08de 0x170e44384cf0b5a)) (q (w 0x14a411c80ff051d 0x15142be893b07ae 0x170c43386c7075a 0x16b4435889f15a2) (w 0x8041f18887099e 0x202466d850881ff 0x3fc435889f17fe 0x239207fc201110e))))))) (q (q (q (q (q (q (w 0x1b6a100c67d1102 0x3fc443843f08be 0x15941008cdc87c7 0x28fc24484bf0586) (w 0xf64434886b0862 0x80607f8887087a 0x12cc27884bd11a5 0xc0c49a848319ba)) (q (w 0x10c41ec83e10402 0x21ac305843d10d2 0x10e421d889f05f2 0x22b2100c88701fe) (w 0x233a100c20119b2 0x105c45a847b0582 0x116c18183830662 0xbe4435860b0862))) (q (q (w 0xf8c21c843b113e 0x10f443484f10402 0x22721ecc0ff110e 0x116c182897d19ae) (w 0x10ec44f82f910d6 0x117e44380ff0872 0x22d420b83b30706 0x116c66e83d9090e)) (q (w 0x227c305843d0872 0x804443886b01fe 0x238c5298cca87b3 0x21a4218845b08be) (w 0xf8c07f8887087a 0x29cc5b8445f8402 0x13a440f897d0766 0x1594296845f09de)))) (q (q (q (w 0x195c32a88810cf6 0xbec51f8971097e 0x24d45ae89d908f6 0x116c1ec834312a2) (w 0x182c21c843b087a 0x221c43580ff113e 0x80645683e10402 0x9b4296884d0b09)) (q (w 0x21a421885810af2 0x11dc0ab83e3087a 0x804486845b0b5a 0x3fc44f860b0876) (w 0x2e0a1ecc86b110e 0x116c1c3889d17d2 0x13c41ec83210c16 0x10f44348cdd10d6))) (q (q (w 0x10e421d889f05f2 0x23321ecc88701fe 0x16042bc826d0a5a 0x55c1ec89350642) (w 0x8042d6890d08ee 0x21a430582f907c6 0x10ec21c886b113e 0x10c4443845b087a)) (q (w 0xeb44a540ff81fe 0x60465e420185e6 0xa3c45e432182f6 0x1362147c18f0312) (w 0xd6c1a543d989e2 0xf8e484820087c3 0x424087824301a5 0x116e1b284e481a7))))) (q (q (q (q (w 0x31a222fc0ff18a1 0x56c34f44cf81fe 0x16160b286aa8a13 0x20ca2e1c15d0d9d) (w 0x57435f4609814e 0x187e13689ae8c23 0x149232ac27d1455 0x1842255c5790956)) (q (w 0x59c23b457982b6 0x56c3844611873a 0x25c438746578dd6 0x89c41d89c48cc3) (w 0x3fc3ab89d0844f 0x1b040af86da8ccf 0x56c381466d8af2 0x1a6e0ad86f88cfb))) (q (q (w 0x1a9234ac0ff0d29 0x258a39bc21b0392 0x1cdc155481f9402 0x6ac53b4737855a) (w 0x4840bb89e09053 0x3fc0be483b824a 0x21360e481ec82fb 0xaa2433c19f18b9)) (q (w 0x207c416812102ee 0x305c3d5481f9402 0x21ae0ea817690d3 0x221e16f82b115c9) (w 0x1c2244ec2751241 0x2d8465345c38b86 0x291402b881a913f 0x142628486a0915b)))) (q (q (q (w 0x183c0a98a9d04ad 0x53a460c0ff0bca 0x3fc0a9414f81fe 0xfa607f83e882a7) (w 0x5520a8c0ff02a1 0x3fc1f6415581fe 0xfbe07f83ee87db 0xde21f5c0ff07d5)) (q (w 0x3fc1bb437981fe 0xdee07f837a86ef 0x25123fac0ff0fe9 0x3fc4ac48cb81fe) (w 0x207607f881c919b 0x20023fbc0ff0fed 0x3fc342480181fe 0x168e07f85a28d0b))) (q (q (w 0x1fc242fc0ff10bd 0x3fc34b47f181fe 0x233e07f89ee8d2f 0x27aa469c0ff12d5) (w 0x3fc48148e381fe 0x203e07f880e91cb 0x24420e9c0ff03a5 0x3fc40348ef81fe)) (q (w 0x56607f8158900f 0x25d247cc0ff12ed 0x3fc30a490381fe 0x244607f8bb88c2b) (w 0x15a2490c0ff17f9 0x3fc627456981fe 0x1a6607f8698926b 0x30924a2c0ff18f9)))))) (q (q (q (q (q (w 0x3fc36f495981fe 0x180607f86008dbf 0x23da3fcc0ff0ff1 0x66c2c840ff81fe) (w 0x258e0fc817c91ef 0x1c024b5c98107d9 0xfba4bacbb311c2 0x9c0d94977874a)) (q (w 0x7d60fa817c8367 0x1ae24bec05f0279 0x28ac3bd498782ca 0x2716598817c935f) (w 0x2cc43b449d184da 0x27464e882de93b3 0x7cc57a81cd0905 0xe7435c49eb9052))) (q (q (w 0x28fe59686b893df 0x213616480631099 0x23222a8c5510b35 0xb0437a4a738862) (w 0x7ac0a14a758fa2 0x29de08b81508287 0x3c254ec12916f1 0x235a557c0050016)) (q (w 0x53a1ddc3bb0156 0x28e06b80f90146 0x168a06bc1bb15b1 0x184435c48d78bca) (w 0x1edc2d5844f0812 0x1fdc5354ad18f4e 0xb6c50a4a6b856e 0xc443e787f70d12)))) (q (q (q (w 0x1bd45ee89970b5a 0x1ed43db871302b6 0x10c43d387350f12 0x2b4635c8ad10fa2) (w 0x1922586c8810d29 0x24408480b7004a 0x1dec15b869896bb 0x1f445a781290382)) (q (w 0x6ec1d84b4f8226 0x23145a784890972 0x1924077802b005a 0x2d3e0888109016e) (w 0x42c1eb82410aa5 0x19240a280b7017e 0x33c5a780330126 0x1dec414883a87af))) (q (q (w 0x704407869916a2 0x2d741eb81f70f92 0x1c4c0ad86f5019e 0x55c1c5846d165a) (w 0xb6c2d587d10b5a 0x307c0be8ccd0226 0xf5e3db8ad10f4e 0x168c0c9860f176d)) (q (w 0x134455b84b90ed2 0x1fc01c8105125e 0x1bd4032809b013e 0x192405b871302b6) (w 0x102436f87c31052 0xf5c23883f112aa 0x16b43e78157199a 0x2b4460f817d05ba))))) (q (q (q (q (w 0x27a1ebc7a70f6e 0x1942a9c13d0202 0x2d762388955169f 0x90456c808d1631) (w 0x4fc04980630222 0x11b459680cf027a 0x1c4c0ad86f516ba 0x1edc60f817d07ae)) (q (w 0x1ae456887a702ae 0x2b460e0869887af 0xf5c36a815d0e25 0x17844258bb687af) (w 0x2d7603b88d48bc3 0x2c3a5bcc21f171d 0x2e160958b838176 0x2e3e0ea826103e5))) (q (q (w 0x5d2539c2b114e5 0x9a413381a7043e 0x14a42b685a69773 0x2ff6297891297d3) (w 0x258a5ffc28104cd 0x45c43c4c2580de 0x313e1c5837690f3 0x2d52628c1e7013d)) (q (w 0x2ea2006c00d0012 0x11ca5aac28d0516 0x5f262ec45302ca 0x16a432c4c65902e) (w 0xa1c0cd8b328cb3 0x269418e84b298d3 0xfec06d83ea8967 0x2fcc0db84b498fb)))) (q (q (q (w 0x81c40e4ca7965e 0x332e49a8bb6997b 0x1fc2668c15d127d 0x33661f78cd79302) (w 0x179416f87e719a1 0x161a3f3c15d0c42 0x3a44694cdb961a 0x27cc12d858099bb)) (q (w 0x14a2672c5a5098e 0x3252673c2490476 0x28f42c04c95839a 0x259c2d14a3d84d2) (w 0x2dc61a18b7099d3 0x1ec675c0330139 0x245e48b869699db 0x27a228c45118e9))) (q (q (w 0x3bc4234c75965a 0x9b46744035806a 0xac4218813e908f 0x291c05f818299df) (w 0x33ce332869699e3 0x95a66dc4f119b5 0x107c2954cf5926a 0x33de10d8ca10556)) (q (w 0x7ca67cc1e916dd 0x1a5a0d9c1f70366 0x33f62528cfb8cb6 0xe141c3833b1531) (w 0x3041144a998726 0x1846204861099ff 0x16ea680cc1f089e 0x95c15f8d03814e)))))))))) (q (q (q (q (q (w 0x188430782df04a6 0x8c46814d058b46 0x183c16f825304ae 0x16ea681c5a30c42) (w 0x75c44345bb8462 0x13dc19f88909a0f 0x1c66233871889ef 0x20722a8c18b0aa1)) (q (w 0x14b461c489192ea 0xb241628ae29873 0x342e586858a9a13 0xa82686c90908e5) (w 0x172446981511906 0xa8634a88510fe2 0x23c63b588f10ec9 0xe3e1c7838d0c55))) (q (q (w 0xbfc4b5c96b0fe1 0x5411b88d89907 0x54c07d80a301f2 0x236615b8d0a8147) (w 0x2932685c52f11f1 0x343e1c28387063e 0x23c00f81030079 0xcbc25c8387036a)) (q (w 0x131c18184770b02 0x7e23285ad080e 0xb7a01ec15b0df9 0x14415740a38146) (w 0x2502081c1d51612 0x278c0d48747090e 0x136a37ec1d503ae 0x56c37944db99e6)))) (q (q (q (w 0x344613a877c9613 0x266a689c15b0ded 0x34563b4871307ae 0x25142c48a590f4d) (w 0x5f252cc1170576 0x2dd43d28d179016 0x1a544408a590ee2 0x2dc05c85a5112a)) (q (w 0x24d412c4a598176 0x345c3b88d19840e 0x346e2d1860f0fea 0x347630782dd173d) (w 0xe4088893d144d 0x1cec1648ba916aa 0x34743b882ab055e 0x55c357815d0d9e))) (q (q (w 0x3543d085a51a36 0x2ec05780b70172 0x1e9c2d18a590dd6 0xac444a88c894b3) (w 0x2dc05c85a50556 0x1e9434a88810176 0x236268dc55b12b6 0x1dc268ec5a5112a)) (q (w 0x2e468b4d1b9a36 0x22542c44d1f816e 0x1c2452c85290a5a 0x2ec05b80b90b4a) (w 0x22042ad895b056e 0x225668f87710d2a 0x17bc3c780730b79 0x46c3fa827916e2))))) (q (q (q (q (w 0x1b3c3848cd102ba 0x179444a875f01da 0x347c3b885a30c42 0x3543cf87290f02) (w 0x225605d80b70142 0x225460b8d1d1a35 0x2ec05b855b12b6 0x9f458185e2912b)) (q (w 0x168c4b387a904da 0x2dc15582b1112a 0x22544e149678172 0x22544298656912b) (w 0x2dc3b882ab12ce 0x70447248958172 0x2e7c4378a2a92cf 0xfbc1dc83aa90df))) (q (q (w 0xf0c29e49c387da 0x1a2415b88d90b0e 0x9bc337453d8fee 0xacc2dc4a598b72) (w 0x2c0e0a680df053e 0x234c40e8bf918a9 0x168c2e5891d1606 0x23b61a188ec9607)) (q (w 0x1d2a04bc35b012d 0x11245b9474b816e 0x2cf60b08b3c982f 0x5f262ac9e102f9) (w 0x16ac4954d1b83e6 0x34761a187d89257 0x340268fc06f11e9 0xcac4854d018b56)))) (q (q (q (w 0x42a195c1070216 0x1642047c10d011e 0x2e4c658410d84c2 0x1e8a12ec17d04ba) (w 0x59461f48b19162 0x242e2d689971392 0x1a2a4c2c3611309 0x972345c85d0d8e)) (q (w 0x1fd2086c17d021a 0x1194345425d80de 0x1b1e0eb84e68d17 0x149242ec67f10bd) (w 0x85c5ff4c3f8826 0x16b45e18c0e97ff 0x34864ca85b8981f 0x348e0da88d11751))) (q (q (w 0x239a37ec6fd02f9 0x21f40be4d258662 0x118c1cc8a369a4f 0x6a46174d2982ca) (w 0xc4c18b850c985f 0x2b8c0cd8b388627 0x1c5c46e87109a57 0x23763fb87f50d12)) (q (w 0x34b61c4835b070d 0x1852697c1130279 0x9a2698c8d3104a 0xe941f4410d821a) (w 0x2efc691826a9a67 0x249c0f18221159a 0x2efe5e380bf148a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,80274013634694),(15,9187519003930297753801),(17,133606435250206),(24,5679728347962234906287766564405254),(26,6752269527285920596103),(30,1441184320109928477),(46,1058442130236776587),(53,544755278406032920444406988938),(58,23576488605835282509545478),(64,13892706443),(71,65288783350142316842197135),(75,7564079388915934544008),(76,129206576603278),(81,29233222134314316329596796922178171858345584148490),(104,954862089062776981),(105,534854175943384603354314457224),(107,8929273572105506881650),(111,117570471175457090184601610),(123,1135035762783133774),(127,77380587498696008595341344),(129,6899915547366716153995),(134,842274297670426790),(143,163425615864559321056148537350),(151,102265051635847),(155,121508115734677),(161,71636972226331059042861204),(167,1288047087694594070),(168,1288047087694594062),(169,1288047087694561294),(170,1288046537603203086),(172,10551785325185745502233),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,174),(191,92918531571846),(192,95117554827398),(193,99515601338502),(200,194621209362531),(203,161631833481222),(204,161635054706694),(215,1013423729169260689),(216,599232499111769452597506064552),(217,1035927981598785704),(219,128104850071694),(226,2435231450148756340742),(227,163834346430474),(229,96218878427275),(231,76472970648196653763477643),(233,517972787932479526),(237,1157554312287051915),(238,8707921672960638042284),(239,1053937981860438154),(240,1053944578930204810),(242,1067478468093370536),(250,11409866894),(256,8966171584196203159758),(262,30225285555901250278801426),(263,11289920813158069854226),(264,282270278373146871828672757766),(266,828762948898177171),(270,1116994972370542650),(275,4381461043096104420541146531512456),(276,1089971177462849682),(277,1103514962096447634),(302,78617229123606),(316,1441184319908610073),(319,9150125523854927757336),(327,1153058409173926040),(336,16616688734915927710245041187701604370),(348,11585118260682304167978),(353,1135040162776760527),(373,14942313105852063088706),(393,202317387866183),(396,34714767393885933318021884050347961804440849514530),(400,1135036308512653446),(401,127007083249801),(405,564567458592767445992035500180),(411,1486230763086635018),(412,1486246156249423882),(414,1116992773347287094),(424,1630361895557636173),(430,9335174031210683621558),(433,1026934528051200142),(437,16913375373),(443,1504246261309063238),(444,1504246261309030414),(445,1504245711217672206),(455,15052993570294656000066),(456,76473524262212790373720271),(457,1026937277300465809),(464,123159329751184),(465,134702725259445),(469,1522279351851835410),(472,136355079921832),(477,16617236416925606785221221818539524102),(478,8276139231400080858977336694308914),(484,133605831123122),(489,927821796849270862),(491,133055806062625),(492,1630371791766110250),(493,16980385999),(495,76171477315281164759916679),(496,1053957225595887754),(497,601709589665870998995495141576),(498,1612380482732572742),(500,188022394601542),(501,188022394601494),(502,188022394503190),(503,188021991850006),(514,75263491412736369298186390),(519,77380440032886443751178392),(547,125359158263965),(549,9335147004664445837516),(551,1139536065151606984),(552,68009641239055374371422353),(554,1139536064882999453),(555,1139533315029967005),(557,1058470171273437386),(558,1504258905759932430),(559,1392782),(560,77380440032896890051510454),(575,194620672491619),(576,194621209395299),(577,16242262243),(579,15705358563),(580,16242229475),(581,76473708738656327737770163),(584,4427691511731091570722),(596,1612345298024783910),(597,633900564749491321102279524551),(601,1044962122311278798),(610,450391852064268298),(614,136355080093864),(615,1116992767172804638),(616,136355079848104),(621,58830449360938),(624,130305953980587),(629,136354475475033),(635,1139539912099848367),(637,117112015798416),(638,8412544060560386654376),(639,138554371817676),(640,138554371817644),(641,130307833036972),(642,138554371571884),(644,10470162465),(653,37782953631507185939152930),(670,112434713450673575331061812),(671,7626493056676983223133020365422626),(672,162184676409378),(679,1139547610359202005),(680,9445872513349917835445),(681,4462667441650463633521819805425804),(682,77380587624863328548651220),(683,5192920855579188991261568262398132),(684,1135043461982617780),(692,517972787932512298),(696,8523395675534191108231),(700,85772107784223),(706,1013412181545558074),(712,11745411211),(714,134706416558269),(717,9445872510601138765996),(721,432),(728,14351864145614343323654),(729,8486502186836680622214),(730,14499438098204019736582),(731,14647012050793696149510),(732,213311967100962),(733,34458075482583139919085586),(734,14942159955973048975366),(735,15089733908562725388294),(736,224856839192610),(737,15033630753),(738,1896113853172211750),(739,3481969),(740,3514655),(741,3547451),(742,1117021357562339383),(744,9298276039463032750258),(747,3514649),(748,3547417),(749,130304678666394),(751,3383583),(752,1292563883072208927),(753,136354475720761),(754,3547423),(755,216060746170402),(756,3187043),(757,3186983),(758,14315123807345938333762),(759,222108060123170),(760,16980386014),(761,3186987),(763,8486502192334641946826),(765,133056008151245),(768,68727262240860),(770,6973711533059362496566),(771,3383607),(772,4206308038458818846743),(773,1026944424931369167),(774,1292563332980850719),(775,3547447),(776,9445746397714729607313),(777,3383611),(778,32989308665882),(779,14020088512500852293692),(780,80273610948638),(783,940911810296795740143035580473),(784,3547457),(785,3318109),(786,8670987639222433071242),(787,30226576963107594317611036),(788,1058467972988420301),(789,15052993570294320398402),(792,3383631),(794,76473745623141674552754376),(795,3514703),(797,1657393389530579024),(798,3449175),(799,1693419988130267197),(801,1044962122311065775),(802,1035926881885814886),(804,1089951383434608754),(805,702641815480746012),(806,1116972981198831736),(807,136355885326525),(810,11806479223651947511833),(811,15033663521),(812,1139547609419407541),(813,3481959),(814,116010826260627),(815,1089999768255258822),(816,13208904651217364893726),(817,3416427),(818,3481963),(819,1116992773347049504),(820,139104597319868),(822,10470228001),(823,1396146674501828639),(824,1135043453391888414),(825,1711502556964683836),(826,3449203),(828,1288059732145463322),(830,102258473967645),(831,3449209),(832,48383209693215),(833,1067476821577662636),(834,563016481660305512),(835,14942407690241203339330),(837,9335174022963675127968),(838,9445872510051517169845),(839,138555109933278),(840,9445854489055267061929),(841,1139547611231781084),(842,416),(843,424),(844,32989308600346),(845,1134992876326101023),(850,1026919683100868776),(866,684627416971264024),(867,1062978719843836079),(879,66527366414392),(894,8965959894120512446615),(895,129208119345182),(908,133055672606925),(909,101167352135815),(911,819735405792378934),(913,837749804301860922),(915,1053905541636317214),(917,123155101335686),(920,9298001285247925452954),(923,73450656103665879947215002),(925,102816485187731),(927,1135006073687965820),(929,9445872510601139028172),(931,116009685147786),(932,8375664078813198925959),(933,103366643605651),(934,6936818045462168944774),(935,134702725243034),(936,8412715207792929251482),(938,16711950543),(939,136351656902713),(1002,196819561537571),(1003,5192896090430915505370657881489568),(1004,999912930287362190),(1005,1157538917245329550),(1006,2629919),(1007,136354878718057),(1008,14965727255),(1009,8670969627573977489550),(1010,8191286726563405881489),(1011,15975722638823083204633),(1012,4464634531777025081376),(1013,8966176093294126809288),(1014,13892706439),(1015,1693419988130259032),(1016,428),(1017,1747463182584586274),(1018,17594266599438),(1019,413),(1020,66527433523256),(1021,13651153631026661179442),(1022,9445868009750827507913),(1023,123709286916303),(1024,66528238829624),(1025,9445777924010491969625),(1026,8486502187386772472008),(1027,66528238952536),(1028,129207381934287),(1029,1058448728716075162),(1030,68916963049800271264268430),(1031,68726658236496),(1032,1094475876802961555),(1033,8523418188582915293334),(1034,129758144512043),(1035,1058448728514674830),(1036,828762948495417479),(1037,1094478076094898346),(1038,30790016974870),(1039,8965964399368870273158),(1040,129204092354590),(1041,828762948696744083),(1042,101167351095319),(1043,108205613165563492789141574),(1044,127005338247303),(1045,1040440377856114857),(1046,1094477525801844870),(1047,8302034746099316695182),(1048,9482639877615610110094),(1049,4206308038458818846738),(1050,1396182408629731366),(1051,1135043461982617785),(1052,14020088512500382261301),(1053,842269348123074694),(1054,6936818041062713122950),(1055,2629947),(1056,9445759910164154286234),(1057,1139547611231568050),(1058,1139513522008596634),(1059,12415631392),(1060,93693927983656080322551830),(1061,3449143),(1062,8707705472140105195665),(1063,86322065752122),(1064,3416379),(1065,1008910230916923450),(1066,123160134656124),(1067,1134987379708313724),(1068,30226244885683271100694562),(1069,905332938857848998),(1070,377),(1071,420),(1072,9335079445721024561305),(1073,139102114128026),(1074,127005875364010),(1075,1121523314097250473),(1076,138554170409069),(1077,842269349062525062),(1078,36574286156372784414244886),(1079,37783174879837282938126358),(1080,777500098112332844916797833275),(1081,140754468774113),(1082,9335065930524431892640),(1083,3383639),(1084,17833722122377505240506397),(1085,100065961238662),(1086,1040432131183337622),(1087,139103523545288),(1088,3416445),(1089,140754468774076),(1090,1139547611231617208),(1091,11806758476523107713056),(1092,133606032556210),(1093,16309330098),(1094,103366643826827),(1095,129205167055014),(1096,819738698823688242),(1097,1139547611231699122),(1098,1157548259671171130),(1099,17181712591),(1100,127005875363982),(1101,9445872513350522175704),(1102,127248408177052279909048358),(1103,76473745663674068514472104),(1104,120960373612683),(1105,1044962120432017583),(1106,1040432130981970062),(1107,138548934582331),(1108,1094503917571096746),(1109,1612355193964904486),(1110,1094478076094898315),(1111,1089999759597133854),(1112,1053968771675218019),(1113,116560246309013),(1114,9298276039463033012434),(1115,102816082436235),(1116,113812004266123),(1117,1035930179346415643),(1118,140754200338616),(1119,842274297670213779),(1120,1072108970797892674968132771862),(1121,11745189927),(1122,136351858475181),(1123,113811198697502),(1124,1711436585058926652),(1125,563016481593032760),(1126,10551803340134145040406),(1127,100957481266335730660638790),(1128,102816753819802),(1129,17594266632214),(1130,102816082665614),(1131,287),(1132,68726725247035),(1133,1896143544348737592),(1134,76170960234398678348120078),(1135,3416435),(1136,10200997911),(1137,1504253408134668358),(1138,68723436568618),(1139,1630371791766306890),(1140,1117005969499996217),(1141,129206509420686),(1142,1058471271925932171),(1143,63779392733266),(1144,113648177664763678119362614),(1145,109414243783225349371682914),(1146,129205167054990),(1147,100617059377291),(1148,68727262249052),(1149,999920077649698963),(1150,1153060608667254965),(1151,103915594293390),(1152,11585073225236054728730),(1153,563016481593065532),(1154,1117027410178801816),(1155,3449191),(1156,125359426871496),(1157,75264044999740253053100177),(1158,1121521666642092236),(1159,136351858401432),(1160,10551803352778528759833),(1161,1693419988129873945),(1162,66498484158208914712928410),(1163,59380809154602),(1164,1139540463198109884),(1165,1035929630799093894),(1166,30225580726326077035724806),(1167,36573695793019427152625698),(1168,68726658187306),(1169,1094477526070509718),(1170,9445746397715736666272),(1171,1094477526070542490),(1172,309521583849251543470790049826),(1173,9335065933273747759264),(1174,77380587624863328548651225),(1175,119310837670022),(1176,9482747978299311702166),(1177,1094498969164882074),(1178,319503),(1179,123615100291544634567647238),(1180,127008761233513),(1181,1153058410180837545),(1182,122059885224090),(1183,1288047087694594073),(1184,1094498968359362743),(1185,828762948898070675),(1186,517946946456313882),(1187,127007620407462),(1188,1099011915513651410),(1189,8634076146573720010956),(1190,1441220603993653277),(1191,126457797533901),(1192,1135036313881927884),(1193,7505387856700126030729720984199195),(1194,1026944424662892697),(1195,130303873360038),(1196,76171477310779759725838392),(1197,141302277570680),(1198,9482639867718797721756),(1199,999920077515645067),(1200,139103993348301),(1201,1360014),(1202,1099011914909311159),(1203,94016633266226),(1204,16711950558),(1205,5906153494),(1206,127007485976711),(1207,9445872510601139028177),(1208,1612355193965133894),(1209,1826990),(1210,12215058455),(1211,188030648893462),(1212,100616656593031),(1213,8670987639219748421766),(1214,66496823744058005491163275),(1215,842273746773524627),(1216,3514711),(1217,1441220608355901472),(1218,111611974221965),(1219,1089994815687598194),(1220,16980582622),(1221,103366643630131),(1222,8523395675534191575241),(1223,2028448958170856148560897942634506),(1224,8633923006042299809964),(1225,103366642786331),(1226,14020966716625668972576),(1227,1026944424931295389),(1228,9445746397715199402129),(1229,1288059732145463310),(1230,8929264587446643253417),(1231,1121523315976364201),(1232,1121529913046130869),(1233,13208386729564038815782),(1234,1044962122311254216),(1235,1040455772629491847),(1236,8966135536155247419546),(1237,129207717478605),(1238,1058467972987986059),(1239,96722994631040267217993760),(1240,1657393389329047629),(1241,623996742166823858302160109778),(1242,9445854495651665469621),(1243,1121529911972389045),(1244,9335174031210347692199),(1245,633900261816965554406390235288),(1246,9445759910160127729818),(1247,1139539913509134509),(1248,73752592536779443454320793),(1249,12619095225768245116946),(1250,15503655095),(1251,1012721392766666868564733050890),(1252,9445746397714998075537),(1253,7674768860558251925646),(1254,12507189738243388162054),(1255,127000640020519),(1256,1441278886632980512),(1257,633900564749437275705580118194),(1258,9445872510600199233693),(1259,1135036313882042570),(1260,8929264564356160307254),(1261,123159866613912),(1262,1139544311555596466),(1263,122060555894859),(1264,96218677207186),(1265,1094477526137757862),(1266,534854176828936409132123234440),(1267,1139544311555612853),(1268,1040432130579177622),(1269,73148535410284860999516305),(1270,828762946549137542),(1271,1089994818909184114),(1272,14020088512500852416604),(1273,127008761258150),(1274,103366643826845),(1275,1135043461982617789),(1276,1089975025887764626),(1277,8929066404872709161106),(1278,1396214294534086687),(1279,1139544311555645621),(1280,846779546028187787),(1281,63475173277808086433841299),(1282,1089993170380030154),(1283,133056679387341),(1284,1540279456575709215),(1285,3911160132179350274058),(1286,1090001416851521741),(1287,127558852821063),(1288,114861825377949682839814200),(1289,37783396502004084039499810),(1290,7707625170971151912696707281289250),(1291,1540294299177181203),(1292,8929061901822569136274),(1293,445884951620042758),(1294,73148646162823938449752202),(1295,73148646162831638923952332),(1296,71032730754029767500349595),(1297,1121523315976560841),(1298,1044962122311344334),(1299,1121521666105114777),(1300,9445872505652396794013),(1301,1441220604195176480),(1302,999920077649453203),(1303,1139547609687875765),(1304,215511124467718),(1305,8929070911221921120426),(1306,563016481727365219),(1307,75264044999740253589995677),(1308,65288746528717261354746001),(1309,633894217187867485659100414109),(1310,633900564306602812552703828134),(1311,8929251076099750371442),(1312,1099011912359174291),(1313,130307027779789),(1314,1094478076094898330),(1315,1121529911972421813),(1316,1842040973782655010),(1317,6383294111765278867592),(1318,1026942225639629000),(1319,36272091640017462015459362),(1320,1121529913046376658),(1321,1094496768799236243),(1322,11438305440069220491314),(1323,8670969628123868012742),(1324,117277241934334932531036191),(1325,1094477525197996179),(1326,8523395674984099995783),(1327,13355924648406880313355),(1328,1094496770006950035),(1329,1044962121035858055),(1330,9445854489054595588249),(1331,2097359),(1332,102816485294234),(1333,309521583517151596751792594978),(1334,819754099772031030),(1335,139100771664029),(1336,113811668459574),(1337,1711489367120257131),(1338,1135040157474242621),(1339,10551803340134145040398),(1340,1058449279075868826),(1341,1013424829016490038),(1342,1094503917571219669),(1343,8191286724913870004363),(1344,1153060607593193651),(1345,999920077314154635),(1346,122060556288147),(1347,11745288327),(1348,77379554490089513927573649),(1349,1094478076094660755),(1350,76472675500278829288685715),(1351,8117414157133615882380),(1352,73450914551760238665121996),(1353,1121529913046163637),(1354,127005338452137),(1355,103366643761299),(1356,69823878797958125796335758),(1357,76473081513324626279194778),(1358,8412557571358597644445),(1359,8929066404873044705419),(1360,76473524235187892665254042),(1361,127008761233447),(1362,13651113095330338922551),(1363,13356577739624296497226),(1364,11745214503),(1365,98416425255046),(1366,8966135548799832473746),(1367,10201784459),(1368,73146875099735434166681735),(1369,129204361502859),(1370,100617059156103),(1371,1040432681274695830),(1372,788210208669253766),(1373,1040450824424702118),(1374,77380440032889740876775592),(1375,8670987651869098721419),(1376,140752857792632),(1377,11437499272096421175334),(1378,1058469621383159953),(1379,127008760782983),(1380,13872514559911175979064),(1381,133055739748498),(1382,1099011909875818634),(1383,1040450824827379878),(1384,94012271190042),(1385,126458401448070),(1386,9335174031210079281335),(1387,129207784546474),(1388,1089970077414260850),(1389,1044962118284271751),(1390,129207717437594),(1391,2097377),(1392,127008761045127),(1393,1026919682832433320),(1394,103366643802282),(1395,103366643802285),(1396,1058471270650429582),(1397,98967590600734),(1398,824256600088977543),(1399,76171477315281164491440278),(1400,102816283992218),(1401,999910180568653971),(1402,1040455772562309254),(1403,1094503917571063974),(1404,1094503917638443174),(1405,1135033563760001095),(1406,101716571013289),(1407,76473487157030168680571050),(1408,130307833036971),(1409,16616688732438838041762871605100363782),(1410,1139539913509036205),(1411,842269349196808334),(1412,1053928081825472543),(1413,7342514559495806952420484590157858),(1414,381),(1415,8634076141075893010570),(1416,73146948904731627220058258),(1417,927841585709244470),(1418,8486321992267675230262),(1419,51989713904173907562283144),(1420,101716571005070),(1421,1058470170803527855),(1422,1058448729185837225),(1423,128651249950750),(1424,96218610016391),(1425,6899893027717365506078),(1426,9445746363626714538014),(1427,788210208870621214),(1428,788223404419457159),(1429,788223404620783751),(1430,1026944424327389329),(1431,1117019716348870822),(1432,127005942538415),(1433,101167352111270),(1434,102816082641051),(1435,1135043460975263849),(1436,1053944579131539622),(1437,1053944579802652841),(1438,65289410557456870878118033),(1439,9445872506202689700028),(1440,999920077649698973),(1441,9445872510600199184541),(1442,1094503917571219657),(1443,77682782163752040904728759),(1444,1121523315976298665),(1445,3689592037711708176390),(1446,932341339932188702),(1447,4462667441652123854000901881798801),(1448,1117025763930816617),(1449,1117021365884239977),(1450,9187505471138766872729),(1451,1116991675178483832),(1452,8671005664617468125323),(1453,123709823729818),(1454,842269349196734603),(1455,1135043461781430389),(1456,124806650757288),(1457,8412557571359201657000),(1458,1026919682631073959),(1459,8412526040113757872262),(1460,9150404784419448447030),(1461,999920076173303955),(1462,1693419988130259000),(1463,129205234262191),(1464,129206710821018),(1465,999920077112828061),(1466,1711436585058926621),(1467,1098993769745629214),(1468,842273747041968275),(1469,1094477526137757831),(1470,68915671629080378624761991),(1471,102816082665638),(1472,6457018031068129869854),(1473,70730351729650729529532554),(1474,70730351729668871471390858),(1475,8523220017004298854539),(1476,101167351849095),(1477,1153058407831904440),(1478,842270998598623371),(1479,6899906540717217079435),(1480,122059884806219),(1481,101167352111239),(1482,1040432681274720431),(1483,8523413688831578546310),(1484,126457662201886),(1485,127001244287006),(1486,7626495532557135603379067716796450),(1487,11437499272096421175318),(1488,1121521114201645228),(1489,1139513522210095258),(1490,824254950418882710),(1491,846779546028318867),(1492,1026919682631098536),(1493,927840490828922958),(1494,123157383315624),(1495,98967590600848),(1496,102264782405655),(1497,100065758928919),(1498,1630414672786972714),(1499,1396146674501730335),(1500,6899911046515867697290),(1501,1441184869798633497),(1502,11585897409256698110002),(1503,73753441141035734158958730),(1504,222109201014823),(1505,140754200338648),(1506,126454038577185),(1508,1121530462734844057),(1509,9298226494914899878030),(1510,96218609991815),(1511,1950125162796302374),(1512,1139539910891790493),(1513,896335691500381806948999069803),(1514,896346269601303434954479075435),(1515,133605830910099),(1516,36272091640017462015500322),(1517,6863017558368784269427),(1518,77379665184065851223122065),(1519,9150625516330419536014),(1520,1117019716348993711),(1521,1657384043480326221),(1522,3763586179589405425670),(1523,129207784300683),(1524,9187573045476692795570),(1525,96218878451851),(1526,1914089222441812010),(1527,129206509232267),(1528,1058467972988395667),(1529,1040455772562309263),(1530,113811198886023),(1531,1058467972183089287),(1532,117570471193471488694116358),(1533,75264044999739703767072925),(1534,13872514559911175585817),(1535,1094475326912929942),(1536,1711436585663012924),(1537,9445746394416597434513),(1538,633894217187867485655878836369),(1539,76473708765682324487798937),(1540,11745411087),(1541,126458938384589),(1542,93698208146201735961165839),(1543,75263934305761714184126609),(1544,75263934134590289566924945),(1545,633900564159114441001941958816),(1546,8412728726838752960665),(1547,1139532765072941213),(1548,9445872497403912102059),(1549,123709823795354),(1550,8191345276107609440395),(1551,77379665184065855450980497),(1552,1139547611231649980),(1553,247607957310049702933336121350),(1554,1359887),(1555,9298226495469085237418),(1556,61479310120983581885907998329176211490),(1557,8195009592078595304595242908794914),(1558,9003105606937009897652),(1559,1040455772562448559),(1560,8966176092742692946054),(1561,65289410679054060817121425),(1562,103916131229862),(1563,133605830877331),(1564,1693488158186725437),(1565,129204361732262),(1566,8929061902373466005673),(1567,1099011914909606109),(1568,9187505493132019638417),(1569,9298248970029465772060),(1570,1441218405239021600),(1571,1116992773615460380),(1572,68915671624570731414888598),(1573,8523413688831578595462),(1574,517291673971229172518601907740573144727581),(1575,1504317179809054790),(1576,7674696810111240904840),(1577,100065222058007),(1578,11409776786),(1579,1602473784304346536324238242103311),(1580,8670811983992216232071),(1581,9445854480807251869865),(1582,77380587521269540660158609),(1583,100617059377294),(1584,136351656837177),(1585,76472675473257231524511897),(1586,129205166981262),(1587,206716307021912),(1588,136901480013993),(1589,76472675437228434505547921),(1590,1058470169796780186),(1591,6936818045460759527558),(1592,1103507265045233832),(1593,1062944631224893501),(1594,68917073707718123921178760),(1595,927827845304074318),(1596,1008909131405549702),(1597,8264974611570337611929),(1598,1540297598517370905),(1599,6752197464743073595422),(1600,9445854495651665453209),(1601,56630755057686),(1602,851283145185796126),(1603,8670987641971212140682),(1604,9150404814659709632569),(1605,65289853400915678606860424),(1606,810742502202245148),(1607,5111711970866114490478215791067284),(1608,9003105606937009922230),(1609,5030572426815351926442546225660040),(1610,1058470169931014317),(1611,115459056443467),(1612,2332724717515814161207132285911046),(1613,842270998598467723),(1614,113648177664765879021682744),(1615,65288156192370657376403591),(1616,133605830926517),(1617,828762948696744074),(1618,9335147004664311414965),(1619,9150625516332499984550),(1620,8965959893569615552647),(1621,69823878815969223959216296),(1622,9445872500154973159584),(1623,1058448729051619497),(1624,842273747645841542),(1625,9150625516330956480680),(1626,788223404419457163),(1627,129204361732238),(1628,11584825526706189361181),(1629,11585118260681968443421),(1630,517946396499173398),(1631,623996742166607659126263726214),(1632,8929174493463661822102),(1633,5132014178744612506526785484234889),(1634,71031291808897980798419078),(1635,4929185139109147290962479818301587),(1636,1139532765609566362),(1637,1396146674501672975),(1638,11745321099),(1639,11585037196439035527179),(1640,157232243359769),(1641,133605830647955),(1642,8486398574354611904646),(1643,343),(1644,5503500310),(1645,68727262240828),(1646,30238717501466),(1647,9187505493132019622091),(1648,133055471313042),(1649,113811735830663),(1650,616563963369134864528970277043),(1651,133604757184693),(1652,4026990624),(1653,7674566194725924225159),(1654,7674633752569162375303),(1655,5903665253400881897533),(1656,75264598230903135491145862),(1657,363),(1658,1396146674501599247),(1659,1094498969231777973),(1660,1067482316853862573),(1661,359),(1662,57181517660198),(1663,1089987120515678387),(1664,9335079445722031136913),(1665,282280554242631612774928891936),(1666,2535583481010701434606181339643936),(1667,11806974655902626807840),(1668,8412566580757211185309),(1669,563016481593196636),(1670,77379665184065855182930080),(1671,68916963067817418620002446),(1672,1116994966062047287),(1673,1116978477548183583),(1674,10552627603329692614670),(1675,129205167079578),(1676,11437499272096353796111),(1677,1392806),(1678,1058467972115931278),(1679,129205167054863),(1680,960756330244797695202607513632),(1681,68915671633577930871070874),(1682,1630414673927823458),(1683,127005875388566),(1684,9187505493131348123793),(1685,70730573000523566361731244),(1686,999912930488664206),(1687,8117288054694178029595),(1688,55617339480852335115362330),(1689,188030649040966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f1e017802d1245 0x12e44a3857509a1 0x163c522482b9056 0x25042938b470846) (w 0x23ac5bd8221090e 0x941c383891056 0x2f1c5bd82210056 0x251e0d3817c9057)) (q (w 0x20ae415822104d6 0x2642654c0271951 0x15b42c7890f03f2 0x26461108527168e) (w 0x15d43cd83fb0ff1 0x264424384b9097a 0x3bc63286cd04da 0x32a45bd8bc71246))) (q (q (w 0x33f22bac82b128e 0x12fc2d58b4708f6 0x20ae3ca879b0f1e 0x2d9c5c68bbf0301) (w 0x246c41582830ada 0x64c3c985750442 0x88412f8d27036a 0x2de40f1874a9057)) (q (w 0x2de462a82ae9323 0x99c37e8b7b8442 0xf4a415c2211056 0x1fa2446c88d0e96) (w 0x1c1c296815d07f6 0xac43c983d3177e 0xf4e3cd8221111a 0x1b341e9810302f9)))) (q (q (q (w 0x78c5d58285050e 0x9b4446824116f6 0x884415892313c6 0x2e844b241038aea) (w 0x12d418643d38ada 0x2abc1428b6109a2 0x16c1c487db07a6 0x30d44f181e300a6)) (q (w 0x1440fa43d3915a 0xf4e11083d3055e 0x2d9a3edcccd02f9 0x12c429389a9093a) (w 0x16c1c485b30346 0x1f6c49381e300a6 0x14e456822107a6 0x78c6918b611111))) (q (q (w 0x9040da8221124e 0x149c2c78b4683c7 0x2e3448d43d38442 0xe241e984b116c2) (w 0x9040f1805900a2 0x14c1358267036a 0x78a029c221115a 0x99c029817b0256)) (q (w 0x5f202cc22104d6 0x2d8402c84b1974e 0x125c0bd8bbf048a 0x9ac13381b500a6) (w 0x334c0ba40598442 0x99c02c83d3148a 0x166029822104d6 0x1d2e40d874b02ed))))) (q (q (q (q (w 0x25041e9874713c5 0x5ec37e8b7887a7 0x14c02c874b07a6 0x20141cc80848dfb) (w 0x77c24284e30b66 0x1ac0ab88dc810b 0x7e40eb807f00de 0x16bc17782f3010a)) (q (w 0x97c2b6864f0ab2 0x9242c787310dfa 0x2dc05789910a5a 0x125c0bd8bbf16f2) (w 0x3543a582b107a6 0x15d4081805300b2 0x78c52240538442 0x166110826704d6))) (q (q (w 0x5f2029c0530b4d 0x111438c408583aa 0x40e1528b34815f 0x19220efc18b15fd) (w 0x77c28141e3825a 0x6ac4f9425f9602 0x15d6671817c87a7 0x9920f1c12b03c5)) (q (w 0xbfc699410d821a 0x1bf62318d008c9f 0x6860d082870219 0x1d2e23983cf0fad) (w 0x7923ebcae702f9 0xeb429441e58936 0x332432b45498a92 0x201616689f48fd3)))) (q (q (q (w 0x31fa415c00b1599 0x16a444d488981de 0x7e1ca801e911b 0x250a225c2f30895) (w 0x16ac62e489b8502 0x23762318cac915b 0x2832228c16508a1 0x119c4af436986d2)) (q (w 0x22864508c1c9237 0x1b1a4a1c00b1709 0x16a42a8495f99f2 0x220e4418b3e8aa3) (w 0x282a4c8c1c9198d 0x97c27f49a982de 0xeee17283ba84bf 0x326227fc161169d))) (q (q (w 0x16ac46e4a0b85ca 0x21ce2d5887291bb 0x266a4acc55b12b1 0x2f3208fc11f0086) (w 0xb1c5b040838106 0x4b464d4a0d8596 0x1e8c2f18b6c825b 0x2b3613a8700955f)) (q (w 0xaf402180190421 0x266c33c8bb70cde 0x18842f2860f05be 0x179c5188252857b) (w 0x28c61988c4e8bcf 0x1c543878b991155 0x1e9c4588cfc95ff 0x15142554b3f8f46)))))) (q (q (q (q (q (w 0x2d1e647813e8957 0x2d3e365827d0ef9 0x5f25b3c2cd103d 0x2dee25d8b798352) (w 0x2cba5c2c86502f9 0x7340d94b8d8376 0x2efe0cd817c9757 0x3076003800b010d)) (q (w 0x336a61ac22f0421 0x50432b4c4f856e 0x2abc3d44c5d82ae 0x31965668714955f) (w 0x1c5263fcd110eb1 0x1562647c70f16da 0x7a434943cf879e 0x9d451541e99842))) (q (q (w 0x83e1078bbc9933 0x1bc64dc89902f9 0x1b94160877e995b 0x152c5a148a7914e) (w 0x331e17f83e89687 0x2b2e2158acb085d 0x13b223cc5a508f1 0x27b267cc4e503ca)) (q (w 0x33f6140889b1032 0x34463b280e90e1d 0x28a699c06f08bd 0x1a4467c4d358086) (w 0x26842304d37890a 0x2f44214d398a8e 0x2c4c6884d3b817e 0x2e641f583e91412)))) (q (q (q (w 0x1244d44b1387d2 0x1c52688c29f053a 0x19b269ec6c104fa 0x4a44de4d3f859a) (w 0xaac1ea80d09a83 0x48459140d1827e 0x16ac22989d501a2 0x55c69f85c30cda)) (q (w 0xa8c57e810681a3 0x1bf24eac0b90166 0x11245464d438e1a 0x350c32b8b23018e) (w 0x2dd2068c15701a2 0x18444844a8d961a 0x1c342318b75983e 0x14b43388b769a87))) (q (q (w 0x255408480bb19b6 0x31c40584510e22 0xac416a89d50242 0xe438b81850e1a) (w 0x2ed457949d59646 0x2c7c0e086950cc6 0x27545b78ae50e22 0x2c8c6a185a50b5a)) (q (w 0x34438b81570e12 0x1c04139889081a3 0x1b041558c6f03fa 0x1c33681210016) (w 0x202c2e2885e9123 0x1c0441d819304e6 0x2084657807b03e6 0x95a2e2c29511ea))))) (q (q (q (q (w 0x9cc42f884b12ea 0x32140c9819b0e02 0x16b46a048218d82 0x135a4eac70d1077) (w 0x1c5458f8cdb146a 0x1c4438b849f13aa 0x1a5433181f30382 0x2dde1ac862695cb)) (q (w 0x185c26b83ff07fa 0x1c1438988af1196 0x320a1fec7110e16 0xff44c8897507f6) (w 0xff60e086c104fa 0x121c1fe883b0e29 0x198c4408ae50e1e 0x7e403f87070d2a))) (q (q (w 0x17144108b2303e6 0x19b40af82c5190a 0xac469f87170b86 0xff6360870d02ae) (w 0xffe51b839d1215 0x9dc12b80f50dbd 0x7e40c981a70e02 0x275438a885f1096)) (q (w 0x55c448861900f6 0xff4500870f0d82 0x224430c40f58b86 0xff407a8829116e) (w 0x196c57f40f58cda 0x64c46281a90d2e 0x7f4095873084ef 0x319442f884b04a6)))) (q (q (q (w 0x64c13b88bf0e02 0x2c8c46a81f300fe 0x2c8a13bc1c90b5a 0x102c38a43fd8256) (w 0x2e40598903011e 0x2c9452d82af0e26 0x2c8c38b81c907fa 0x11da047caeb11aa)) (q (w 0x314408283fd88c6 0x21ec05c82ae8b8b 0x100c06581091112 0x23c2e28b2d0122) (w 0x22dc59188d5000e 0xb2c0e482b10e1a 0x2c34464408f95d6 0xb2c13b808e8197))) (q (q (w 0x55c07a865715d6 0x307c3088a4c811f 0x9de23281af1806 0x10c42158331122d) (w 0x40c15781c10196 0x1c5c1588711163e 0x202a2e2cd430b4a 0x26a2e2c5c50206)) (q (w 0xb1c2e24821930a 0x3d432b808f0476 0x1fc46a8820811f 0xd2a11dc399035e) (w 0x1864c2806700c2 0x242430c846316d5 0x27c04d803b00ee 0xd2a033c70d19da))))))) (q (q (q (q (q (q (w 0x184033839b116e 0x140a030cb6f0476 0x2dbc2d5888315ce 0x336a033c39b073a) (w 0x11cc38985ad0ce2 0x1c4423189090402 0x1c5c3868b2d073a 0x100c03387170582)) (q (w 0x19e5b7870d165a 0x118c57988b70c31 0x23c030806719da 0x3d432b823b0db6) (w 0x61c068406182ae 0x242423a406781ea 0x182047c4630c22 0xb7412a406180ce))) (q (q (w 0xcc425810701aa 0x8e4380861910be 0x55c0fe82130432 0x321450089f5019a) (w 0x34607a806100ce 0x7b45d38b811795 0x34457581c900c6 0x32145b781571402)) (q (w 0x1fe2068c06100ce 0x42425f826d07e2 0x20a4543870f020e 0x1c5439d86190066) (w 0x2dbc0668a010aa2 0xcc52541ed990a 0x2e9c30c821380f6 0x34450081ed15d6)))) (q (q (q (w 0x3d40338061190a 0x2d340be406182ae 0x346463817c80cf 0x2f2207ac70d1211) (w 0x1b1c0be41ed8512 0xb1e683817c8477 0xe6e386815b0ddd 0x140e17f847d12e1)) (q (w 0x90e08782430211 0x154622986ef089d 0x5f207ac0f502b6 0x131c22745c5995e) (w 0x20ee2a1893a9043 0x34c2187c30f065d 0x314c469488384da 0x22be0db817c9123))) (q (q (w 0x5f2463c7f500de 0x2f1c185491783ae 0x278c0dd84b89277 0x201c37849858346) (w 0xc044e149918dee 0x1c545cc866093ab 0x27d62d58ade8cc3 0x3122500cb3502f9)) (q (w 0x9f435f4a4b974a 0xd3c1ab84d4949b 0x5744aa869c86af 0x1ace35086b30d5e) (w 0x20ec5e18241113d 0x20ee2d48c21110a 0x221611180b710f9 0x15f244fc48519a5))))) (q (q (q (q (w 0x11f43bb4ae59922 0x2c543b34ae78ef2 0x2c3631b837a95e7 0x20ea58ac82d1015) (w 0xe54238483b83d2 0x2d1417c43958812 0x111c5164a7d94fa 0x327a516c5a5075e)) (q (w 0x111c4044b238066 0xbbc57483ad025e 0x2d161e28108964b 0x2a9e3d288b1154d) (w 0x10fc2388ce11835 0x2dae3388c8e969b 0x9a413581bb16c5 0x57438a4b818932))) (q (q (w 0x26041f54bb58dae 0x2f2e5fa817c978f 0xb7a558c0071561 0xf2c5a24bf598e6) (w 0xc1401b832e968b 0x2fde2338bf6806f 0x5f253fca7f02f9 0x2dc5b84bef97de)) (q (w 0x13341874c038176 0x217a044c0890352 0x2241c0832f11b6 0x27429483d70a5e) (w 0x2c05a826b085e 0x4dc1368837000e 0x34c34d8d131166 0x11c4084810f0486)))) (q (q (q (w 0xec6808c0f1472 0x195c0ab82ef0812 0x2261cd85090cda 0x11c2069c07f02f9) (w 0x195c04481571212 0x22448441378736 0xe6c32b80ed0732 0x2bba121c5090cda)) (q (w 0xc3438c82231026 0x14240038d0101da 0xc3e32b839b0cda 0x204445f865f0361) (w 0x27c01c810509a2 0x20c452b836100fe 0x307c44d830f0706 0x22412189550816))) (q (q (w 0x19b40ab80ed026e 0x142432b83990736 0x4160ad864a8113 0x4de1cc807d19d5) (w 0x1e404d804f0709 0xe640448137020a 0x1424336865702ae 0x118c3088d0c8113)) (q (w 0x90e13b817c8363 0x1b40c588c513c9 0xec04f809d00f2 0x11a448484390876) (w 0x1b62d686ef0732 0x192c4aa833b1509 0xe64036891b08e2 0x14240ab86ef026e)))))) (q (q (q (q (q (w 0x195c23180890af2 0x55c12186e90db6 0x195c2bc86ef0a12 0x229a036c6e90db6) (w 0x1e616f82b10fae 0x5f2121c5ad0dd5 0x11f4490430f80ee 0xe0617d868086c3)) (q (w 0x33621c2c82902f9 0x15422f446981d2 0x5f202dc05b099b 0x39448e4579960e) (w 0x1b6c0c9883504ae 0x1a7c45b85910dca 0x311c2d1860f02fa 0x1bdc37386ed0dc6))) (q (q (w 0x1362020c0410486 0x704278850d06e2 0x117c37984bf1156 0x6a403b8ab30de2) (w 0x1bdc2c8869f0326 0x198c3fb866b0486 0x1be434b865b0d2a 0x1baa020c17d0082)) (q (w 0x10602083718b56 0x117a32fc8b902f9 0x1ba238cc36300ae 0x1bbc38c80410102) (w 0x10602d80410dd2 0x1494214858d1169 0x334c2d283b31266 0x1ec34f405b8486)))) (q (q (q (w 0x16c3258ab50b1b 0x227442f47198082 0x1bdc25f89630326 0x90c38c858d0dc6) (w 0x1c66020805b0c96 0x1bc43ebc1ab17bd 0x16c325858d0e32 0x1f5a02dc2430082)) (q (w 0x2e3425a458d958e 0x16e02d817c8e33 0x6f619681bd09a1 0x90c1368269188d) (w 0x183c665899a865b 0x1fc37447d78bca 0x39448e81c49027 0x28441a82570db6))) (q (q (w 0x6a432586e3188e 0x346c0c986e10356 0x90c37b86e70dda 0x217c42581c10082) (w 0x199426b88e7009a 0x134c24384f10d2e 0x204a0e2c05b08f6 0x1704370869f071e)) (q (w 0x1b74376850d12c6 0x90c37b84bf0dce 0xf0418a853b0a36 0x1b9c36e86df16da) (w 0x19ec33582430dee 0x3bc32548138fee 0x311c1968811106b 0x64c409826d149a))))) (q (q (q (q (w 0x217c4838971094a 0x1bcc24286f1097e 0x10412186f7038a 0x1be202dc05b08f6) (w 0x33a202dc05b06e2 0x190450441c5914e 0xdc60158962865b 0x1b8c2d187d70db5)) (q (w 0x161a252c243188e 0x1b9c36e88a70a36 0x1be412186f71886 0x1e4646464180b6) (w 0x25fc45f81b504da 0x186c34489830c82 0x129444d80ed0fee 0x1afc1f983f70df2))) (q (q (w 0x1bdc37585ab07f6 0x235458b40798486 0x1b840b3803300f6 0x1bdc1fd86bf0d3e) (w 0x1e432586eb0486 0x9ec32040798082 0x1bdc3fb81c50d12 0xfdc1f980790486)) (q (w 0x90c37b86eb0b56 0x9ec2b0831880f3 0x159416d8c00894b 0x1a241fb83f3094a) (w 0x310c3fb866b0cf6 0x1b7437685ab0df2 0x90c37b805b0dce 0x1e603c865700f2)))) (q (q (q (w 0x1bac2d588cb0df1 0x90c37b805b0dea 0x20d45dc42db80f2 0x2ac22b0c041117e) (w 0x310c4c8464181de 0x3b455b86eb0b56 0x311c2b086410c96 0x1bdc16d826d149a)) (q (w 0x1e402d80410486 0x8c461540418dc2 0x14bc2b28b6d1252 0x19d427a82eb094a) (w 0x240c685866b0d12 0x1b7437687f710be 0x16e29786010dce 0x194c23f83a711dd))) (q (q (w 0x342c11989290b82 0x1b9c36e86ed1206 0x159c2b1852f0c02 0x1bdc42e852f100e) (w 0x8ce261863e80f3 0x19ec11983f300b5 0x14bc03c87f71206 0x307c34f405b8dee)) (q (w 0x10c423180410dde 0x1afa02dc6eb00b6 0x16c52688cb07f6 0x309c273405b8dee) (w 0x11d460a847280f3 0x90e33b853c8467 0x135c47285c10a26 0x1a5c33284f10572)))))))) (q (q (q (q (q (q (q (w 0xadc66d85a30b96 0x90e2e0824285b7 0x28ac30a814704a9 0x183c310826f03fe) (w 0x10da175c2b70b46 0x90c32382071976 0xd542d185cb0b82 0xfa2289c2eb11b2)) (q (w 0xfb229ec9810a22 0xcdc2de8379002e 0x14f428e88e70156 0x1ce431583170636) (w 0x260431b87b90f16 0x237c34b86650fe2 0xadc66d83c30d2a 0x1df40e184f111b2))) (q (q (w 0x11f424841c38c5e 0x142c0e182e906a2 0x170446c86970cca 0x17bc3be84f10486) (w 0x1c520e1c7b90e72 0x24040e1880f0a26 0x1ce416d8243040e 0xf0c2d185cb0f72)) (q (w 0x13c446c82b719b6 0x1c520e1c77d0f96 0x70e3be81c305d6 0x341216dc07b0d75) (w 0x1da40c982751456 0x2d443a98643096a 0x1ed439a880f097a 0x18843e784d30906)))) (q (q (q (w 0xe3c3cc42e98b46 0x1ae43428bd50a72 0x1cd428585c10ea6 0xe2c27887b50f12) (w 0x1edc1ff86b885d7 0xcde13c8c228637 0x12460eb807916dd 0x4f2289c8ed190d)) (q (w 0x42459e808b088e 0x154a29ec161018e 0xa5c108455382c2 0x9540218237002a) (w 0x345433c80f901f6 0x1e242f285d90c1e 0x1c4c3b480e907ae 0x169c2d587a6802b))) (q (q (w 0x561fd801481f3 0x1ed439a82d70a7d 0x2dbc3bd40fb8566 0xac43a984bf01f6) (w 0x234c14b825481f7 0x8462d1860f01b2 0x27ea11bcaab1015 0x754005880b171e)) (q (w 0x22dc35c45618ea6 0x2a1c3a945d98ea6 0xac01288168c03 0x2aac05b880a8c7f) (w 0x15843a9863f0c92 0x78e3a9863f03c6 0xf5c08988d30e25 0x32d435c456181aa))))) (q (q (q (q (w 0x75454f82af04c2 0x33a20eac5610ea6 0x23243e8426184e6 0x1a2460d8431087a) (w 0x2ec0f187c90fee 0x192405b883d0562 0x18043a987a703aa 0x78e3fa871283ab)) (q (w 0xf5c0e084d906e6 0x192405b8b8286e7 0x1dc1b981f68ac3 0x199406a87530d72) (w 0x1e643e884f10d2e 0x18fe13a825686e7 0x164432181930ed2 0x1d4c31d84bd16a2))) (q (q (w 0x120c34b85c70f9e 0x183c06a83730f92 0x15843e887c90b46 0x19945e943738c02) (w 0x1d4c3e884f10d2e 0x78e03781e28ac3 0x12fc0fb81c11615 0x78c2b0838b0c76)) (q (w 0x1f24278883906e6 0xf5c3a987b50e6a 0x19942e387cf01aa 0x1fdc34487d10d2e) (w 0x18fa1b9c1d50ef6 0x195436a456181aa 0x19242b0876901da 0x7dc0fc81d90326)))) (q (q (q (w 0x186c3e883d7150e 0x1dec2d1860f0fee 0xdcc0f1875303aa 0x78e3e780d507ae) (w 0x33a4136827513b1 0x1dec3e882b70ea6 0x7e40e48d2286e7 0x44c3a987b703ee)) (q (w 0x3944c985e68ac3 0x1cd42b0806f0fea 0x183c136849f0f6a 0x35c25a45618b46) (w 0x94c0c98b11174e 0x44c2b0822d0462 0x33a430782b119ba 0x1d4c24187690b46))) (q (q (w 0x2b440fb40d784da 0x1c4c08b82bb0ea6 0x8c63bd87d10dea 0x8c403788d714ed) (w 0x1dec37a81570e26 0x94e4198d108463 0x542125c28b0495 0x15862d185e51a3e)) (q (w 0x179e2328d0f08ed 0x92a118c9870461 0x34cc0a8424b819a 0x1e9a300c7f10b92) (w 0x8e443e463f88c6 0x336c11a8ce88473 0x26ba325c5c11492 0x18fc1eb87531a0e)))))) (q (q (q (q (q (w 0x50a33bc2750cab 0x18fc07c43d587aa 0x18fc1eb83728dc3 0x281c3d343738f9e) (w 0x8c611887a68dcf 0xbe41e888470af9 0x8c423984770ffa 0x1dec31f83d7056e)) (q (w 0x1e9c3db890d0b5a 0x1b9c31f89890fa2 0x1e9c31f85f106e6 0xdce31f85f08463) (w 0x3452373c63f0b4d 0x177c47a863f00de 0x16b43e786770c36 0x1f443d387690dce))) (q (q (w 0x219411887530dc2 0x8c63a9823103ae 0x1da431f83d704c1 0x1ff62968cda8f33) (w 0x9b413a87cf1792 0x1b543fb861b1456 0x18fc1eb87690f32 0xadc11887c90f4e)) (q (w 0x1e644238b308f33 0x1d4c31f83d7056e 0x1e641b987d08f33 0xa5c40e43738f4e) (w 0x33d23ccc8d319d2 0x1da468a80e904ea 0x168c30785e50c7e 0x190c5bf8b809027)))) (q (q (q (w 0x32460848178352 0x340c32482730daa 0x7240c981ab15b2 0x7dc0fc8b490d72) (w 0x204c03787cf0bb2 0x205c3b480d71a2a 0x1dec0ea85a30bca 0xf5c3da873506e6)) (q (w 0x120c3a987a70c7e 0x270a064c7130462 0x265c53a40d78c72 0x7563d387b7089e) (w 0x33a41db8275149d 0x75417c89950b12 0x1cd423989250862 0x18fc1eb87b70f6a))) (q (q (w 0x1fdc344861b0f4e 0xf5c2d682e883ab 0x1ae2118c7a70c7e 0x1edc31d8b511882) (w 0x7541c580c90f4e 0x19ac1c587c90462 0x1d5c3fc41d58fee 0x100420187cf16a2)) (q (w 0x28fc1f880c90f4e 0x1f442d5844f08e6 0x1e9c31f87b703aa 0xac44c941d5849a) (w 0x24445dd881d0ef6 0x1b5406c815904e6 0x5940b387130dea 0x17943fb861b0f4e))))) (q (q (q (q (w 0x7541b9c6b90b46 0x1bd454687d083ab 0x28ec218844f076f 0x1e9c31f87b708de) (w 0xeda2ecc1d50f92 0x1edc218844f132e 0x34d21dbc7c90f4e 0x3640ac815304e6)) (q (w 0x1bd40b387130daa 0x17542f289870d72 0x11d43fb85a30c36 0x1cd42ec83f1076e) (w 0x18fc1eb87b50f12 0xbaa0acc1d50f4e 0xba413a8b6d0a76 0x1f443e7867b0cca))) (q (q (w 0x16ac2d687f70d2e 0x18fc1eb815903ab 0x1f2406487c30f4e 0x18fc1eb81d482b3) (w 0x1f2406487c30f4e 0xc6c00a87ce83ab 0x1f444a686f502ca 0x1b541398ce913ea)) (q (w 0x1e9c31f83d70c22 0x168c0ea8159049a 0x5635c87f70c36 0x304a0acc9ef0f4d) (w 0x3ec67441d58b5a 0x19ec13a80fb8cee 0x1f0c1eb87f70c36 0x7543e780c9002a)))) (q (q (q (w 0x1e9c176815906e6 0x3ea0acc7b70c7e 0xf5c3fb861b0cf6 0x5406487c30c7e) (w 0x59c35c40fb84ea 0x1edc68642e98f4e 0xba43d385ad0c7e 0x1e9c13986d50816)) (q (w 0x3ee07d87cf02b2 0x3ec32a80f90fa1 0x5431f87f70c36 0x9f41fd80fe802b) (w 0x3ee175823081f3 0x99c2f981fd177a 0xadc515826d0b72 0x168c2e587b50e6a))) (q (q (w 0x260c0f186970cca 0x1f443d385ad0f9e 0x186c31f83d70dc2 0x5600a87690fee) (w 0x1dec24880fb0f91 0x16b43e78983002a 0x1e9c31f83d70ea6 0x186c37087d10912)) (q (w 0x32434b86650fee 0x3b448740158dce 0x2412064c1e10302 0x3ee53385290ada) (w 0xe94215833112a5 0xab20acccc90892 0xcc40e0842b14e6 0x78627888e709ae))))))) (q (q (q (q (q (q (w 0x336a08fc11f029d 0x208444641e38a5e 0x114c23942319076 0xbae16e856485d3) (w 0xc6e15b861f1455 0x5215dc2bb0c29 0xede17d837395ee 0x306a1ebc49d18e1)) (q (w 0x14ac00a45d5887a 0xf8e1f180148a57 0x2f1a2ecc3011435 0x210c00a461f874a) (w 0x192603f86ba8c7f 0x22dc35d465583ee 0x183c60687f48cef 0xb6c0f846b98b46))) (q (q (w 0x1c5407486b883e3 0x249c15781fd0ed6 0x1aec5958b5685b7 0x29a416d8d130592) (w 0x19dc4168715055a 0x69c0f842db855e 0xab400382db13f2 0x19de23187a883e3)) (q (w 0x7c432680c1161e 0xbfc1bd41f18caa 0x2c6c19888f500de 0x1e6c3f8863703e2) (w 0xb6c24486550f8a 0x1eec47b81ce83e3 0x232464b88e6839f 0xe940e787d30d73)))) (q (q (q (w 0x19d434486650a3a 0x11f442f87f70d2e 0x2a7c1588be70f96 0x1f140fe81f1055a) (w 0xabc16d8489002a 0x344c0898560839f 0x18344cd41f18e2a 0x6a43b587151a26)) (q (w 0x2d5c16481f30326 0x7f453482ad039e 0x23d403781d7055e 0x73e0eb81cf152a) (w 0x1ec326812103e1 0x7c60e780510d76 0x266c13682630ed5 0x255429e42db85be))) (q (q (w 0x344c5da87a908a2 0x7bc30d85c905b6 0xabc3fb87f10562 0x250c06080b50556) (w 0x4ac60e8677161e 0x1c543dd806f0016 0x1dc32641f183e2 0x7c60f886bb00f6)) (q (w 0x27da16dca5b0029 0xf24545853d8b1e 0x8961128cd30a4e 0x6c20f8c64903e1) (w 0x19b41cd85ad0816 0xf260ab86570a12 0x6f426881bb0221 0x19b40d88656837b))))) (q (q (q (q (w 0x6c60ab839b0a12 0xfdc2b0c2dd0ff1 0x2cb4047460d8986 0x100c284839b02ae) (w 0x23e33686570362 0x1020d8c4c30ac1 0xfa22b0c08f02b6 0x17dc1d28b9919ae)) (q (w 0x169401189ab067e 0x255423683f10ac2 0x19b432b808f0736 0x14ec0d888588bef) (w 0x17dc3888cdb0a72 0xe6c1f88955069a 0x1bec382870b0cda 0x1c5c16083c90e2a))) (q (q (w 0x10432b85ab0ac2 0x130c28641b1811e 0x10d423888590716 0x19ac34488c90862) (w 0x336c3fb85390a76 0x1c143858711163e 0xe6e38b82c10df6 0x10cc42c853b05d5)) (q (w 0x1a243068a15086a 0x1c2c42f87f70cfe 0x12fc16086fb0e0a 0x6c41cd80230e1e) (w 0xf2438a85a502ae 0x195c2d585610e2e 0x2752011c08f0082 0x6dc2c040018002)))) (q (q (q (w 0x220c674408f851a 0x64c42481548363 0x7040fb81f300de 0x7de0e6817c836f) (w 0x1a721cdc8ff02f9 0x23ba219c6a102ba 0xd4c47c44358a5e 0x16fc31788cf11c6)) (q (w 0xddc1bc804700e6 0x2d82023c7f10c6e 0x15344a44353858a 0x9bc68843799366) (w 0x121469c454d840e 0x85e10b80148ac3 0x5210dc21b0029 0x152c00a45478a8e))) (q (q (w 0x149e29380148a97 0x52292c5250029 0x121400a45298a52 0x17de4168014890b) (w 0x52241c50f0905 0x148c00a451f8a3e 0x8a628782288a47 0x522a1c5430029)) (q (w 0x143c1da43ad875a 0xece1d98014876b 0x52290c5210029 0x151400a42218442) (w 0x88e11180148a8b 0x52244c50f0911 0x24cc00a462f9282 0x19de45a80148c93)))))) (q (q (q (q (q (w 0x52349c6930029 0x26dc00a46d59246 0x112e22580148dc3 0x1552373c9b30029) (w 0x143c50f45558a1e 0x1c4e43880148deb 0x5239ac50f1409 0x294c00a4753936a)) (q (w 0x1dee2878a068ed3 0xb0a3c4c50f1259 0x298400a42c38a1e 0x1ed62878a188f4f) (w 0x523dbcad50029 0x2a4c00a446188c2 0x1f2655080148f87 0x16523e7c50f153d))) (q (q (w 0x2a4400a45958a1e 0x204e54580148fa3 0x5240bca410029 0x174400a48219126) (w 0x1fae3f580148ba3 0x52416c50f16bd 0x206c00a483592ca 0x20de4f180149037)) (q (w 0x5241cc9dd0029 0x2ab400a483d948e 0x21264ff80149087 0x5242ecbd70029) (w 0x143c603482b9056 0x220e4d0801490e3 0x52449c9e70029 0x143c2fd435d86ba)))) (q (q (q (w 0x227645480148bf7 0x52454caef0029 0x143c51948119022 0x22d661680149167) (w 0x5245ccca10029 0x143c4ac48cf994a 0x155e287855691b7 0x52476c9490029)) (q (w 0x143c61e48f79372 0x23fe61b801491f3 0x33021b4c50f06d1 0xf7c00a49058a1e) (w 0x243e65f801487bf 0x52488c50f1339 0x207c00a491b99a6 0x8061008014903f))) (q (q (w 0x5239bc7370029 0x143c50e491d924e 0x249e5f480149247 0x27aa446c88d0029) (w 0x33c400a49298a1e 0x24ce67b8014925b 0x524a0caf90029 0x339c00a4949948a)) (q (w 0x97e287825e92a7 0x52029c0530029 0x16400a4959987e 0x2be28780ae80b3) (w 0x1d2a4b2c50f13f5 0x143c59f474b8a1e 0x15262a48014930f 0x524c4cca90029))))) (q (q (q (q (w 0x12ac00a488b9116 0x77e28781de8957 0x2b2a4c8ca510029 0x7a400a49938a1e) (w 0x267669d801483d3 0x524c2c9850029 0x34dc00a49a196ce 0x26be5a180149357)) (q (w 0x5249dc93b0029 0x29f400a489f913e 0x26d62878b4c9367 0x52320c50f0c81) (w 0x2c5400a483b9076 0x22164428014936f 0x33fa115c50f0455 0x2b9400a450f8a1e))) (q (q (w 0xe461c880149373 0x524eacb250029 0x3ec00a49d99862 0x8c6118801481f7) (w 0x52346c68d0029 0x320400a4225844a 0x278e5ff801493bb 0x52011c0230029)) (q (w 0x158400a437986f2 0x15862318472802b 0x30ca238c47908e1 0x163c2934479881a) (w 0x21ac156458f941a 0xfc42bf48139026 0x1a5c23e8bec93cb 0x27ae3ca879713cf)))) (q (q (q (w 0x5f24f7c4bf1345 0x1cc0aa49f99676 0xcfc222873493f7 0x1bf4354444585e6) (w 0x28163af876313ff 0xf1439a4a0792ea 0x25543644a15884a 0x1dac3c480f906d2)) (q (w 0x10f42d584630ec6 0x102c4ba40f98ebe 0x1b8c0af80f89433 0x1e241b489550d92) (w 0x1d7c231843d0b56 0x283c3b240f98ec6 0x120c641856f12d6 0xda4222875d0b32))) (q (q (w 0x281c07c890d19be 0x118c2d5843d142a 0x3e61f887630ebe 0x306c08988d30e01) (w 0x1b240af83eb074a 0x1d8c486843b0816 0x1b8c1f887f11302 0x28643af415f8ebe)) (q (w 0x313430b415f82be 0x1d6c38e82c104f6 0x1fdc33d86890dc6 0x57c3b588cb16d2) (w 0x3e61f880f90eda 0x16c45fc8ccf08fd 0x83415b85b90bd2 0xf9c3fd88ef0942))))))))) (q (q (q (q (q (q (q (q (w 0x19d43ad871d0ec2 0x158c2d185cb10be 0x9ec29787f70cf6 0x38407383f11196) (w 0x1d9c627875882bf 0x118c3bd83a51682 0x2924481420d87d2 0xfac1d3862b0c4e)) (q (w 0xd34106831702be 0x1d842048955132e 0x4c43b1875b0e3a 0x1fc44c0870101f2) (w 0x14bc3fb867b0ac6 0x2ddc2c3415f87e2 0x1d5a106c52f0c2e 0xfc42ad88cb02be))) (q (q (w 0xc5e48586a882bf 0x57c3b5840708c6 0xc5a0afc0f90ec6 0x118c07c8763080e) (w 0x10a40898cd0862f 0x17244c08c7d074a 0x118c22987010fe2 0x1db418b876b0d92)) (q (w 0x1db44ff80f902be 0x1d7c07cc76302be 0x1d8c37e875e82bf 0x1b240ae8700862f) (w 0xc5e354831706d3 0x1c021f3c463183d 0x2721f4c6e302b6 0x322c596440782ae)))) (q (q (q (w 0x1d8c1b3875f12aa 0x322a1b3c3e902ae 0x10ee5ee8b2d08da 0x55c20383670129) (w 0xfa421d875e86cf 0x1c7a203c76302ae 0x11444aa443b804a 0x1d8c38f80b70ebe)) (q (w 0x41c012811107d2 0x3ca222c36702ae 0x41c01284450016 0x27a005c36702ae) (w 0x55c1f4840700be 0x1c7c03d8740880f 0xd9c00580c7080e 0x2f4294400b87d2))) (q (q (w 0x1d8c63a4367817e 0x101e3af82f302ae 0x101c222c9550ebd 0x19422244078ec6) (w 0x101e1f48763080e 0x4e4222cb2d08e1 0x10fc2384139819e 0x1d8c1f48b2d08a3)) (q (w 0x6d44b1447f82ae 0x270409f824914da 0x4241f480bb016e 0xdc438f41b582ae) (w 0x1134238808d036a 0x1d7c09c810908fe 0x55c3b1805f00c6 0x17e203800b07d2))))) (q (q (q (q (w 0xb4c092843b0129 0x4f40a280b70482 0x1d8c1ff844d118a 0x1d7c1f4831702ae) (w 0x2e00580fd00be 0x2363b18c750ebd 0x2e02f800b02ae 0x424067805f0119)) (q (w 0xfa420381570016 0x27dc1b3871e8017 0x154c201814500a2 0x265c238810102be) (w 0x244045875f07fe 0xfa418b81570ec6 0x14600580330076 0x1d0202fc2410521))) (q (q (w 0x42c05b871f199a 0x17c0ab809b08da 0x14401c8033026a 0x2f74005815707fe) (w 0x1112028c76307d2 0xec4cb80cf0202 0x24c4aa84708117 0x23601d899700ca)) (q (w 0x2340a280510279 0x55c3b189970116 0x1d7c005803b07d2 0x2e3af84630d52) (w 0x1944aa81390211 0x22e0fe852880a3 0x2562005c00b06d1 0xe942924095890a)))) (q (q (q (w 0x2de0b28c048137 0x1fdc33d875711e1 0x3f44d983e281fb 0x2cb41cc80f90ec6) (w 0x2f7419e89c9064a 0x118c05b816507fe 0x10fc23a40fd8ec6 0x3f6231816501fa)) (q (w 0x1db4080c2b719d1 0x1aa209cc7590016 0x6d62d6815f81fa 0x260c34284f5123d) (w 0x1dac5b484bf0fde 0x1d6c38e8761036a 0x1fdc33d861b0016 0x59435442418eca))) (q (q (w 0x906120876c8523 0x90423188ad0d51 0xa44238424181f2 0x232a148c43f01f2) (w 0x1dac3b68757067a 0x1d04414871e862f 0x6f44d28483135a 0xe745168317019e)) (q (w 0x3f445683ff165a 0x3e43b186a902ca 0xa44231843f0482 0xe52148ca7b01fb) (w 0x1fd44ba8163087e 0x2c181838700de 0xa4412084650e02 0x1d5c5fe40fd81fa)))))) (q (q (q (q (q (w 0x265c23881630d92 0x1dac3fb867b01fa 0x57c2d585ad0eda 0x3e607c87630522) (w 0x3f621f833116b5 0x1aa43a0807f1395 0x58c3b1846d12aa 0x265c1888a6a8483)) (q (w 0x58c1cc84710862 0x1c743b082410d52 0x1dac3ac87630eb6 0x6d40af85ab0eda) (w 0x1d6415b800b0cce 0x6d40af85ab0eda 0xa460e0845e8483 0x308a18bc2b70d32))) (q (q (w 0x1cc09c831704f6 0x1d6c38e876100de 0x6d43b587590e02 0x9062c182410eba) (w 0x39c5fc87f30271 0x1d84120815302a2 0x1c04005875b0e3a 0x160c0da876b0eb2)) (q (w 0x16ac0af41b591ae 0x12420dac1b50eda 0x67c4b14241890a 0x23ca18bc1b50c0a) (w 0x1ec2c681ab08f6 0x1d741c7850c864b 0x1fc32585390aba 0xac418b8ce919b6)))) (q (q (q (w 0x1d9c2788325103e 0x1d6c38e87610482 0x16b43b5876d0016 0x1fdc33587650d52) (w 0x57c2d586950cc6 0xc5e3a080f9036a 0xe2c43580210139 0x1d9c243880f044a)) (q (w 0x1db422f896311ea 0x89440584868043 0x54438f85f70226 0x84037807700f6) (w 0x12fc3f885c90e82 0x1c040058317093e 0x57c2d585ad0ed6 0x1aa40b280f9036a))) (q (q (w 0x57e2a885a08043 0x6d65db8ac30e05 0x2aea18bc4c71119 0x114c2e1431f863e) (w 0x184407a433d8cda 0x142419e85ab08c6 0x17543f440f58cae 0x22e296808a867b)) (q (w 0xd9e3b18b750d51 0xaec09c827b1065 0x16ac2d6876d0ed6 0x84371811706ce) (w 0x1d643b0875f08c6 0x23ba15dc0e112ea 0x8a21b3c3a70786 0xaac09f823d0166))))) (q (q (q (q (w 0xbc424c89a4847b 0x2fcc0e6848286d3 0x6a457181f903e6 0xda21f1c28506e3) (w 0xdc61b88369892e 0x7e40eb848317e5 0x2e8465543e983e6 0xda61b482870506)) (q (w 0xfcc1fb82710631 0x1cb4246880716da 0x220433f84bf0f06 0x217c34b85c70d2a) (w 0xad40af87be84e3 0x127417882b1056e 0x16b445e415f8936 0x6240c7826d1912))) (q (q (w 0x102c5e142f1831a 0x33a2147c5ad051e 0x934178877502be 0x3a44c5881c8633) (w 0xb04377812915d6 0x21cc39f8ce90562 0x63412682f10632 0x78218cc189031e)) (q (w 0xb0433186ef0252 0x1fdc67486950d12 0x1b1c32287b308fa 0x118c24d84990c86) (w 0x127441a88730e7e 0x63c18c8763092e 0x100e0be818d0312 0xed617b865d0769)))) (q (q (q (w 0x101e231843f1681 0x27b42ba823b0de9 0xbdc17a88fb1142 0x127441a83b50936) (w 0x32c3d942f7892e 0xbdc218817d0d8e 0xed420386ef0582 0x21cc39f840304da)) (q (w 0x126c24e8497106a 0x6240c7818d08c6 0x2b0217bc3190ec6 0x1e4a1dac7bb0b5a) (w 0x22ac3d982ff158a 0x64c5d783b513de 0x217c136890717b6 0x125c321864519d2))) (q (q (w 0x57c18c87630932 0x6240c7818d0eea 0x10da201c17d05ee 0x336c32383550a72) (w 0x32ec2e0863b0196 0x2bac13d84bf0f66 0x171c0e083b509ce 0x1a5c472826d10a2)) (q (w 0x190c3228ce90d2a 0x222c39f81fd02fa 0x1dd40af840310e6 0x125c18c876305ee) (w 0x1cb424d8499091a 0xbde0c6818f0312 0x13c0bc8ce30695 0x4cc21586ef0282))))))) (q (q (q (q (q (q (w 0x44c0ab82f50862 0x7f40af88d90c2a 0x23fc445877505a6 0xbdc24e8497106a) (w 0x21cc39f87b309e2 0x118c0c7818d0312 0x9ec1f98b9c809f 0x1cb42b288070d0a)) (q (w 0x12fc42f867f0f06 0x7f44b384e68267 0x20d4445804f0eea 0x16b43dd8133105a) (w 0x125c439873f15be 0x63c0c6849b093a 0x14bc138404f8312 0x7f4337870c8267))) (q (q (w 0x1d8c42f884b1116 0xbc414787bb0266 0x21cc39f804f0ec6 0x13e0c4818f031a) (w 0x12d40c98bb70e19 0x1ebc321876305e2 0x212c24c8497009e 0x13e3d0817d10be)) (q (w 0x118c4cc41338dfa 0x62605d806682bf 0xe640b3883108ed 0xbec1f583f10d42) (w 0xe9442f863d07de 0x626384818901aa 0x6240c6c57501e1 0x2ec0c641898176)))) (q (q (q (w 0x6262338188831b 0x2ae20c7cab902f9 0x634077817d04ba 0x6360c480bb01aa) (w 0x94418839902bd 0x3c42e1866d0866 0x108c4da40f18176 0xffc1cc85d10706)) (q (w 0x1cac00884650dfa 0x5ec5558183020a 0x6340ab80f101de 0x3c602781890176) (w 0x3c4233834514fd 0x4161d28cd881e3 0x3c607880d505f6 0x11c20afc16112f9))) (q (q (w 0x2f2a0c4c39902ce 0x3c405d80f30056 0x1c545668c8e8057 0x3c62d583208177) (w 0x1cd20c6c9f70a51 0xbe212ec2f3067e 0x13c4304271809e 0xb4e027844e851f)) (q (w 0x21fa178c04f1081 0x13c40642f5809e 0xbe6027890c85ef 0x1b9a18cc04f12a9) (w 0x13c0074355809e 0x260278008801f 0x111a1dac04f0c69 0x13c5134403809e))))) (q (q (q (q (w 0x11160278a3a8877 0xd8a223c04f08a9 0x13c3524363809e 0x115602787c8889f) (w 0x2a6a236c04f0fa1 0x13c596447f809e 0x125e027860a891b 0x2df224cc04f16c5)) (q (w 0x13c438449b809e 0x12860278bfa893b 0x28da2a8c04f183d 0x13c5ee4553809e) (w 0x15960278ba88abb 0x1d4227ec04f09f9 0x13c39b456f809e 0x181602789088bd3))) (q (q (w 0x2d52305c04f132d 0x13c0064611809e 0xf9e02783e6801b 0x342230bc04f1539) (w 0x13c6874635809e 0xcae027832a8c77 0x34a21c9c04f0725 0x13c6954647809e)) (q (w 0x1a960278b648ccf 0x26f2363c04f1a45 0x13c3a546c9809e 0x1a2e027868a8dcf) (w 0x3502377c04f1495 0x13c1ff46f5809e 0x1bf60278a9887ff 0x2ba213bc04f04ed)))) (q (q (q (w 0x13c2f3470d809e 0x1cb602789b28bcf 0xe42119c04f0465 0x13c2894391809e) (w 0x1cde0278a2c8a27 0x8c23a0c04f13a9 0x13c5ba4231809e 0x75602781d48e97)) (q (w 0x330a1bcc04f06f1 0x13c0464751809e 0x1460278050811b 0xf8a05bc04f016d) (w 0x11ec490404f809e 0x1d8e43484d487c7 0xee405589cd0755 0x1cc17f8c8319b2))) (q (q (w 0x2ae3fa88d30086 0xac416c89fd0555 0x1e0e2f1866e8eeb 0x32c67483c317b1) (w 0x1f74466479399b6 0x1e860ad80e9007a 0x4323d7c0610a11 0x126e0c582830936)) (q (w 0x2eec66882970cdd 0xb9c21a47b384e6 0x11a4382443585ca 0x2cba172c2e505c2) (w 0x21244df8a950d4a 0x121412081d706ba 0x11a61a48abe8483 0x12143c38cf311cd)))))) (q (q (q (q (q (w 0x27d44b4878d17c2 0x1d6c17382e30e8a 0x25c2171c46305ca 0xb844b4878b19f6) (w 0xb8c3c2846305ce 0x11041da42e18f02 0xb9615a8cb885c7 0xb9e2f28c0902a5)) (q (w 0x1e02220c1a91811 0x2444659470595be 0x1e2c21a878c8e8b 0xb8438285ad0b56) (w 0x4ac0ba42e18f02 0x10d60d38be7198a 0x1c1624d81a10ac9 0x1faa0d5c1ab02f9))) (q (q (w 0x13440178175068e 0x12142828185165e 0x7be0f7817c805f 0xd1e0c384c90ab1) (w 0x1416453802319d1 0x221a9c3530bd1 0x334436641a18342 0xd0c22d8bf68eb7)) (q (w 0x1bc0c7445b92a2 0x8a654082288f03 0x30d23c2c1851755 0x266c12c8bb70086) (w 0xb842f2860f0cf2 0x68c51e84b88f0f 0x68e26485a5050e 0x1a423c5c86702f9)))) (q (q (q (w 0x2b5c1384691890a 0x68624d81a08f1b 0x23b224dc2cb0559 0x1cba1bcc3790a96) (w 0x12a60b681730952 0x2cc27381430a09 0x6040e68c9504da 0xf4c1eb85810bee)) (q (w 0x1514138852b098e 0xcfc20a841d0842 0x12144d5846117ce 0x1aba0a1c5a506ba) (w 0x13c47c43d388c6 0x13e0c3897308ce 0xf5e15a81170361 0x17240e08d3314ed))) (q (q (w 0xad408b87f10d32 0x235462f856488c3 0x1416037817d1a66 0x2f6a2c0c2e1131d) (w 0x347c4cd4215842a 0xb240e888b28f77 0x1efe27181f283a3 0x9645e081950b79)) (q (w 0x1f2617080e90cde 0x182a028c08d00a1 0x1ffa046c2330812 0x23423b8473089a) (w 0x1194544408d82c6 0x11de17086868467 0xa2dbc2e10b6d 0xb842de400385c2))))) (q (q (q (q (w 0x16fe17085be8b7b 0x17b2343c2e1138d 0xb8431545ed85c2 0x16c617085b08c57) (w 0x189a2dac2e10b69 0xb8428d462785c2 0x1f461708a128a37 0x2e723eec2e1126d)) (q (w 0xb8406f47e985c2 0x1fae1708bf881bf 0x29aa3f9c2e118ad 0xb84150480d85c2) (w 0x20b61708b028543 0xe3a051c2e10145 0xb8403a438f85c2 0xaf617082bc80eb))) (q (q (w 0xcda252c2e10949 0xb8408f433785c2 0x20d61708858823f 0x832023c2e1008d) (w 0xb84055420d85c2 0x2004045881c8157 0xb8623188ac8117 0x3472420c4631255)) (q (w 0x11941ca484988ce 0x1196231874a872b 0x1ed20e8c18b03a1 0xd141b1474b835a) (w 0x45c34c43458102 0xd163ed834490b3 0x195c28482770cd9 0x318416f427782ae)))) (q (q (q (w 0x21c62d1862110c3 0xd142338bf112f5 0x119c542834502f6 0x21fe1448b3090e7) (w 0x6a4173488b92e6 0x228623187aa85cf 0x1a6a2f6c5b10bd9 0x55c35e848d08a2)) (q (w 0x2fc09e48ad8632 0x1af4019809310ae 0x2d141e584710d36 0x1c5c0ab88ad078e) (w 0xe6c39f40938632 0x9140a281b90122 0x144085810908e2 0x1a6c067844d1382))) (q (q (w 0x24c18c871702ae 0x14404f40918d7a 0x1af4246803b0d36 0x24e38b815704e2) (w 0x33c22687db02bd 0x24c04887170d36 0x57436c40918d7a 0x268a048c7170122)) (q (w 0x23d40be409399f6 0x159c28a8254813f 0x102c3d5413d84ea 0x25ac038858082bf) (w 0x1cf43de834d0fea 0x1e741d483a707e2 0x6e466b83ea8373 0x1b640ae87ab05f2)))))))) (q (q (q (q (q (q (q (w 0x5f20afc15f07e2 0x2ad40be41b99642 0x1aac47286bc848b 0x25e41498afd0382) (w 0x7f40d38c3b0012 0x2e2413585ab042e 0x69c23185a712d2 0x1ed2149c07b004a)) (q (w 0x1c1498025034e 0xbfc45d8150804b 0x1ba2149c37b1732 0xa4c3b7870714ee) (w 0x69c44780248527 0xbfc50b87f2804b 0x69c01281f88737 0x209a1e3c17d004b))) (q (q (w 0x23fc11183cb88f6 0x11ec1f281fa889b 0x1e040eccbe703b2 0x22a20fdc06f089a) (w 0x3c411183cb8796 0x26a1f2c5a703b2 0x26e3f78cc70a5a 0xa7a2b3c33514bd)) (q (w 0x234a14fc29d0092 0x26a22c0c61504a2 0x16c42dc473f808a 0x2fdc1a188728f03) (w 0x215e2428842904f 0x22a603182d10289 0xa72456cb6119f1 0x212c2e58b9f05b2)))) (q (q (q (w 0xa76103885f0b46 0x22f617f8b0d0fe1 0x1d211cc239156d 0x20fc62248c5808a) (w 0x44c578483f9202 0x183c68c48d791a6 0x33c13848ed8b46 0x23ce4b6817c91e3)) (q (w 0x3a02dc05b0df1 0x15ba454c0c71152 0x5e42e843418682 0xadc35e490182f6) (w 0x22be45783b09213 0xfc4485c2dd0dbd 0x244615881e2921b 0x1b9248fc69b0e2d))) (q (q (w 0x70c3e9467d8cfa 0x251416c8cbc8387 0x1b962c8817c85b3 0xba2495c15b00b5) (w 0xb1409d42e98b56 0x10c448140cd819a 0x1f3e3e7817c8277 0x2402030c06102f9)) (q (w 0x18b419c49378306 0x1cc3ee43398b6e 0x254610382588c5b 0xe8e14183a30af9) (w 0x1c243af87990ee1 0x1bc58c880292ab 0x16943fa88c702fa 0x2c7462d82709007))))) (q (q (q (q (w 0xe8a27bc5a509ee 0x7240be43a38b4a 0x107c468857c918f 0x259e2d2883d0a8e) (w 0x34ca4bdc5e902f9 0x11245d682d11832 0x1e8a32cc5a50cb2 0x9b44718b3105fe)) (q (w 0x19644508a2b0636 0x1cc0be85bf0c56 0x1a24375811b0232 0x234c3fa86370c36) (w 0x1dc43f887f708c2 0x1ca427583f10b4a 0x1e3c1fa83f90f3e 0x1b3c38480db08ce))) (q (q (w 0x36c28287f48637 0xc6c1d186cf0e12 0x1c221d1c3f109d6 0xfd63af82730fce) (w 0x1dc41fcc8ed0fe9 0xfd2282c70901ba 0x3742d1881d03fa 0x1d7c282875f04e6)) (q (w 0x200a06ec6cf0746 0x1b3c06e870901b6 0x1bc2bc40dd8b86 0x131c17a43a38226) (w 0x54a17ac83b111a 0xfd630d85df195a 0x172430d860f0f65 0x1c243f887f70b46)))) (q (q (q (w 0x200c18d45058ee2 0x1c2406d85050ebe 0xe8c3fa431b8d9e 0x36c5d683a391a6) (w 0xc6c4b386cf0e12 0x3761f884eb01ba 0x37218dc5a50d21 0x1b3c38480db1006)) (q (w 0x1d3c2be40dd8b86 0x982282c5a511a2 0x118c06e4579856e 0x15f653c817c81bb) (w 0x175c13e87290145 0x319c30d87f10b92 0x1ea402187f70cf6 0x1c2406d893f0fea))) (q (q (w 0x5f232cc7f10b92 0x37432c41cf839e 0x121465346598b86 0x1d3e2c6817c8d23) (w 0x5f23d9c4490dd5 0x187c04547e7910e 0x64c1db408b8fe2 0xd4c16485e8876f)) (q (w 0x1b3c231865886a7 0x18f409e83ea8bd3 0x17a209ec67f1096 0x9040be45e988c6) (w 0x187e5ca817c8483 0x174c2e780c50061 0x16d417e846104f2 0x1ca43c787710006)))))) (q (q (q (q (q (w 0x10c1f583a9074e 0x175c4c0861b0036 0x1fdc4b588d30fea 0x37406d84670fe2) (w 0x6842418c4a8063 0x320c1d188f50f46 0x1fd4037878f02fa 0x37423384630062)) (q (w 0x28a018c0db0bd2 0x1ca43cf875f04e6 0x175c2e4861b0086 0x1fc43fb88d30fea) (w 0x374018846301b6 0x220c10b89d28063 0x16941b484fd0a8e 0xeb419482708147))) (q (q (w 0x1b8414189db0af6 0x28c32287530a8e 0x118c23385e90b4a 0x31667282708147) (w 0x68603b807b02f5 0x1dc415b83f513a1 0x85e450846301b6 0x1e3a13cc19f02f9)) (q (w 0x37405183299906 0x28e231846701b6 0x68c194c3290f45 0x119c2f480dd0146) (w 0x28e01880db08c6 0x18fc207825b12c5 0x85c1d2854303d2 0xca44c0806f07d6)))) (q (q (q (w 0x3742d287f10fea 0x36c23184670bd2 0x235a10bc0a30062 0xc405182170442) (w 0x9cc4aa40a381b6 0x2eb210bc0db0ebe 0x26041f583a5107a 0x17a406e825b8fe2)) (q (w 0x64c3c3436988c6 0xbec00d84b90ebe 0xca44c084c907da 0x3743f885a30fea) (w 0x289418d40dd8bd2 0xda218dc4c9090a 0xa5406d803101ba 0x28c2338463042e))) (q (q (w 0xc406d83a28063 0xc60518463042e 0x264429580c50285 0x33e419f841d0e5a) (w 0x28e233831b090a 0x1c22062c23902f9 0x170a018c03108c6 0x5f2018c03108c6)) (q (w 0xc436740dd9636 0x178c665403188c6 0x17244cd85a30c1e 0x341a0a1c75f0fe2) (w 0x1eec2ef861b0bc6 0x27a411c8370842f 0xc44b982e701aa 0x3a43af42398b46))))) (q (q (q (q (w 0x1c2411c814285cf 0x222c018423988ce 0x17e2194c2390637 0x321b4c1990b7a) (w 0x2eb21b8c505160e 0x1dc446a83f58a0a 0x19e403788ed0226 0x25cc3af80e91336)) (q (w 0x299419487f10b92 0xc411c85a507e2 0xd3421d8370881f 0x23b44338a0b0ee2) (w 0x1d7c17d830105fa 0x10c394879f0f1e 0x25ac1f5811300de 0xc44b988d30fea))) (q (q (w 0xca43f889810472 0x119c19482e7081e 0xbf616b854c8473 0x8e43844301973e) (w 0x33f402e84828473 0x13c3208bad15ea 0xc44b981a91252 0x13e4b981a907d2)) (q (w 0x4a43d587750419 0x1dc41fb83f3100a 0x20745cf813d03fa 0x13c00585e301d2) (w 0x195c09886af0f3e 0x183c3fb868910be 0x1c2411c87a90b46 0x25cc0db829c80bb)))) (q (q (q (w 0x168c30787f10b92 0x176c426413d81d2 0x169453283f4853b 0x219c5d643298062) (w 0x1a0403282fb019a 0xa7419483f10876 0x2c09e87710252 0x55c0188973009e)) (q (w 0x17411c86af0cae 0x1fc44c404f8e12 0x13e233804e80bb 0x6a4018859119f9) (w 0x336074895080cb 0x1bbc2108c59046d 0xc44af8b1b086a 0x25cc3b8823797ce))) (q (q (w 0x85c3af42398912 0x13c4b982390ee2 0x73427342178d5e 0x2e940c9800f12ae) (w 0x33f417f80ed1156 0x1ea43c787a30e56 0x25cc2448be70c82 0x50c42f89070062)) (q (w 0x85e0278217052a 0x23e42ab8b05089d 0x16941448cfd1946 0xc0211cc4890062) (w 0x1e7c3b8875f01d2 0x168c307869510a2 0x2f9c10b84d30472 0x8e6027848912e6))))))) (q (q (q (q (q (w 0x202c2a784f7089d 0x108420a8a2f0876 0x257c58d849115ae 0x25cc10b823903ae) (w 0x1c2402784890062 0xc414288f883af 0x75e23381d6842f 0x8e63f083f90e11)) (q (w 0x1fd4089806f06e1 0xa763f885c9029e 0x9942bd823f17b5 0x1ea40c984bd0512) (w 0xbfc28181d30946 0x1e3a11fc0310b4a 0x241c11f830188ce 0xa24086423f90be))) (q (q (w 0x140c0e987a90326 0x22c411f830105fe 0x8fe01887a50f46 0x75c027885f120e) (w 0x1d7c11c87708653 0x1bc04742398652 0x1694074899b053a 0x23e3f885c90062)) (q (w 0x1c2414ec68107e2 0x25cc28182ff0f52 0x1e9411c885f120e 0x1d7c02787a303ae) (w 0x2a3a0ebc3010652 0x1cac20a8c9500c6 0x190410b8cf9175a 0x25cc5f3823719fa)))) (q (q (q (w 0x55c02784890062 0x8fc0eb86af0cae 0x18e027885f120e 0x18c005813d0e11) (w 0x2f44248413d83ae 0x195c027848912e6 0x112411e421783ae 0x22c435c88a110a6)) (q (w 0x4a410b87750f4a 0x33641d2813d0ee2 0x1e8c0ab878f05fe 0x1a5433187f70d12) (w 0x195c02785a30c1e 0x18c005870901d2 0x28aa027c46703ae 0x21443fb861b05fa))) (q (q (w 0x118c02740638d2a 0x243528af4809f 0x178c3d086ea827b 0x103455e41d78ebe) (w 0xa2c4ee82178a8e 0x8e613a8798846f 0xb3c2a58095119d 0x25602785a5135e)) (q (w 0xc5a11ec4df0365 0x7a422b84470876 0x1e4a0f4c04f0062 0x1eac3d2823f856e) (w 0x152c4ac859c8517 0xb3e02788b90b4a 0x13c0c383531265 0x22742c681768603))))) (w 0xde45f3841d0766 0xc5e4b9804f090a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12619095225768849096711),(1,1805962143481282566),(4,98967590600839),(5,12214255649),(6,810744151738220686),(7,98967590600851),(8,80274013634694),(10,9445854491254625575026),(15,1121523315909451977),(16,123707273224246),(17,10469916705),(18,1058469619772547207),(21,14161666199),(23,343045836731688281270044910182389402189938),(24,1826968),(26,6752269527285920596103),(27,70125667467950870095929479),(30,1441184320109928477),(32,17248256028),(35,2535588434585059065879505416740882),(39,1826931),(40,68007981018575742337949837),(41,999901933895303246),(44,842273745968218226),(45,1135043456009134108),(46,1040445325658415249),(47,1116996623853338792),(48,102814068252702),(49,37783175091530654948974624),(50,1040454121751486639),(51,113809252540446),(53,544755278406032920444406988938),(54,85767141728284),(58,2877845207782632013830),(60,1135036313881780394),(64,13892706443),(65,113811198910599),(66,12550758539),(68,8191286714465689804831),(69,4464625524577501896726),(70,9445746397715132293273),(71,616561545148398601660056993823),(72,9298172435226025754657),(73,517972787999858726),(74,1139537714284503197),(75,7564079388915934544008),(76,129206576603278),(77,931034281038656337069283672143),(79,15772115086),(81,75264303281179431164829810),(85,34458186244099180054437910),(87,139102114127987),(91,9445746397715736273041),(93,13873068562593222656030),(98,127005875413142),(100,5030616993865876554747850454548614),(101,68726658138172),(102,11437499272096353927199),(104,13892706334),(105,13892722831),(107,15054083457896415412242),(110,129207784521915),(111,14351814606019314769930),(120,9482684923503998746758),(122,139103053250593),(123,1135035762783133774),(124,1013409982253522998),(125,63476243315078346300391538),(126,123705595478091),(127,77380587498696008595341344),(128,68723436617760),(129,103916399616155),(130,14160543766),(134,102816686727334),(143,47521077365251435624785493632984694790),(150,102816284008587),(151,102265051635847),(153,139103321661585),(155,8301967166263362986119),(156,1135009372893020214),(157,995364245246730300),(158,8523413688831377244328),(161,1117015865104269343),(167,1288047087694594070),(168,1288047087694594062),(169,1288047087694561294),(170,1288046537603203086),(172,503678055741797515926379177390889671024667),(175,623997043438917406905906487318),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,174),(191,92918531571846),(192,95117554827398),(193,99515601338502),(196,8302025743848468324497),(198,76171477175660780352585842),(199,80273879416966),(200,194621209362531),(203,161631833481222),(204,161635054706694),(208,1022413332479615119),(209,9187519002830651711657),(213,15503515783),(215,1013423729169260689),(216,6751778579393078878234),(217,1035927981598785704),(218,11437819058456290058278),(219,767609269009664384839262134294),(220,11342585991),(222,74961997971732838896312468),(225,9298276034512545579063),(226,1135009371148189728),(227,163834346430474),(229,96218878427275),(231,1117021912754765944),(232,8670811987840976789619),(233,517972787932479526),(234,9187491980683266064544),(235,9150593966942496186399),(236,108207531613431964069847110),(237,1157554312287051915),(238,8707921672960638042284),(239,9334894774494520754291),(240,940943845834760759391789342818),(241,563016481593188412),(242,130304208887976),(244,9335174024612808073373),(246,1121530462734835865),(247,11476983951),(248,1116995523670302840),(250,11409866894),(251,15772000427),(253,59487719630770793872679081333079195663),(256,8634076146573921337458),(262,7707625170971705351054313059221532),(263,52178405989743387133549807789538705426),(264,18438295717155610491609113),(265,52896887902251792209158279),(266,6863017558367844589683),(267,5192913422195633091438412098117746),(269,102816485367922),(270,1116994972370542650),(272,102816619585650),(273,100617327632498),(274,9482743470851661914226),(275,4381461043096104420541146531512456),(276,77380587498729549807632499),(277,1103484175300837491),(280,9335174024612942643314),(281,9445746396615620690065),(283,77380439969812405910970482),(284,4464377808454443851798),(285,129758144512187),(286,71637525817834143170814120),(287,309521281802273096545469743136),(288,1058472918575923314),(289,309521281802277600145097261090),(290,12282085511),(293,75264635128894884081279129),(297,6368958897915805418672945803722770),(301,616561846309874791203455303702),(302,1058467972988379251),(303,8744810645413869043827),(304,32989040082969),(312,14228750536),(315,1153035315805650977),(316,15503532199),(319,9150125523854927757336),(325,5111746643762880135265621251473440),(327,1139534414675706009),(328,1163307),(329,6775032978842964683270467673653262),(334,616561544078433344465014095903),(335,1414163272303001611),(336,2028389531003455741867140741021714),(348,11585118260682304167978),(349,6863008513227921547287),(350,1072090530547072879362278940701),(353,1135036313881927795),(355,1441281085924638752),(359,139103389343925),(361,139103322218696),(364,4243016879569996300310),(365,842266599142613106),(368,1139534415279661201),(369,9335174026261404680392),(370,1414162721943052317),(371,123157516378135),(372,9335065933273478987933),(373,1693419988130267169),(376,1153045214430232730),(378,1139547610426310770),(379,8191331766408306016398),(380,136904298930380),(382,94904920068321883453857847),(384,8228090129522325954714),(391,9731956875),(393,202317387866183),(395,1117021915708121269),(396,123709622419609),(397,136904701632695),(399,127008157278374),(400,1135036308512653446),(401,127007083249801),(402,896343550366615397748053999723),(405,66800678634040638034854036),(406,1945603423039053855),(411,6490618679009301973763125131026438),(412,32039338462675541940060166),(414,1139532765609541665),(416,8191277716612352000139),(418,1695883),(419,9298262523166928306345),(424,1630361895557636173),(426,76171477279255118197964914),(427,1630361895557537869),(430,9335174026812368273522),(432,563013182521401386),(433,113813010727054),(435,63228496027733),(436,3763311450115121692678),(437,16913375373),(441,1058472919313989746),(443,1504246261309063238),(445,1504245711217672206),(448,109407312994335),(450,15503335559),(455,1837523629186359375),(456,9335106467318923386994),(457,116562259992721),(458,8302025738900263403673),(461,56826829551949100026437683298250743823),(464,123159329751184),(465,842268240221822998),(469,1522279351851835410),(470,14295916658),(472,136355079921832),(473,14161174642),(474,9335174026261874442440),(475,1058472913676066855),(477,2028471242300489109506482273075206),(478,8276139231400080858977336694308914),(483,129207717257351),(484,16711385121),(485,7261726634847250969592856341962822),(487,1135043461982658740),(489,1826960),(490,606662256222175263997708968090),(491,824191169549557789),(492,1630371791766110250),(493,16980385999),(495,76171477238698530349047922),(496,1053957225595887754),(497,124802959237162),(498,267910425532605450447767804361483745741613515720679494),(499,1153045214430175377),(501,188022394601494),(502,188022394503190),(503,188021991850006),(510,1153045214162190496),(511,9187491980680044454033),(513,14832697501),(514,75263491412736369298186390),(515,123709152518301),(537,10201727009),(538,8670987630975894544551),(541,136903761952921),(544,127005875363855),(546,77379554490087314971754653),(549,1139539363686424690),(550,108205613039461054693564486),(551,98968060395688),(552,1013428677374115997),(554,9335052412577918435442),(557,1135036313881927815),(558,1504258905759932430),(559,1392782),(560,32437740757021),(562,140752589103249),(564,1058470172347302027),(566,8671010165468249555058),(568,1013430876934635680),(571,1824024376250146892),(572,75263048690874751508447377),(575,9335092949373081411738),(576,194621209395299),(577,15705333875),(578,129208120270962),(579,15705358563),(580,15436898419),(581,76473708738656327737770163),(582,123709286916241),(584,1135036313881764015),(587,123709890896079),(588,842273747646120104),(589,1139513521673158810),(590,9335169517710417797235),(592,9187491980133442781341),(594,517290344743233387602987361946531709526050),(596,196828017057827),(597,633900564269754368099884785778),(600,103366643785875),(601,1044962122311278798),(610,450391852064268298),(614,13624492171),(615,1116992767172804638),(616,136355079848104),(621,58830449360938),(624,130305953980587),(629,136354475475033),(637,117112015798416),(639,544759209186050273497125691537),(640,138554371817644),(641,13208413755560050876495),(644,10470162465),(647,950359589014364275),(649,1058470171139063982),(653,4612176956971091918882),(655,134705409581170),(656,134704335839346),(657,124808731189362),(658,134155586912370),(659,134155586650226),(660,134154512908402),(661,124258908258418),(670,1157561460119470269),(671,7626493056676983223133020365422626),(672,162184676409378),(673,139104933027954),(674,136905641074802),(675,136905640812658),(676,139102516559986),(680,9445746397716004675729),(681,9187491980683265704093),(682,77380587624860028939960435),(684,1135043461982617780),(686,9445746397711776817297),(688,1153045214430691488),(690,98967590625448),(691,13355924648407215857675),(692,517972787932512298),(695,999910181373714586),(696,8523395675534191108231),(698,13893034119),(700,562982392705581081),(702,129205234262170),(704,18136064266755552825303066),(706,1013412181545558074),(710,1117019716348928135),(711,77682818814024367364964466),(712,11745411211),(714,134705007009907),(717,9445872510601138765996),(721,432),(728,1751918947952836614),(729,8486502186836680622214),(730,1769933346462318598),(731,1787947744971800582),(732,213311967100962),(733,34458075482583139919085586),(734,1823976541990764550),(735,1841990940500246534),(736,224856839192610),(737,15033630753),(738,129205167120553),(739,3481969),(740,3514655),(741,3547451),(742,1117021357562339383),(744,9298276030114096889970),(746,139103322128538),(748,3652811150001206083594),(751,3383583),(752,1292563883072208927),(753,136354475720761),(754,3547423),(755,77379554485579317230436494),(757,3186983),(758,247613398103517339262421909510),(759,222108060123170),(760,16980386014),(761,3186987),(763,842271545871089778),(765,123708951339123),(768,93460636098586),(770,15101305032),(771,3383607),(772,4206308038458818846743),(773,123709890822301),(774,8120770593),(775,3547447),(776,1121498023584948377),(777,3383611),(778,32989308665882),(779,842273747042107549),(780,80273610948638),(783,127005942538418),(784,3547457),(785,3318109),(786,8670987639222433071242),(787,3689767695691845009436),(788,1058467972988420301),(789,1837523629186318408),(790,123615579906890551015989263),(791,1017928977057505394),(792,3383631),(794,851283145655648413),(795,3514703),(797,8191349783555661750414),(798,3449175),(800,6863013050369298194547),(801,1044962122311065775),(803,1121520016166199441),(804,1017935575871864946),(805,15089999661078417784864),(806,1116972981198831736),(807,1540347077950373967),(810,1117006518786801784),(811,15033663521),(813,3481959),(814,116010826260627),(815,13893066891),(816,13208985775941289263134),(817,3416427),(818,3481963),(819,8633913996644156039340),(820,139104597319868),(822,10470228001),(823,1396146674501828639),(824,1135043453391888414),(825,1711502556964683836),(826,3449203),(827,9298276030116244635762),(828,1288059732145463322),(830,102265050841121),(832,48383209693215),(833,1067476821577662636),(834,563016481660305512),(835,123623216746345976574361610),(837,1139547610023583904),(838,9445872506200005189746),(839,138555109933278),(840,74962071826266427686699122),(841,1139547610761887858),(842,416),(843,424),(844,32989308600346),(845,1134992876326101023),(857,119310703001633),(866,684627416971264024),(867,6899915544067912818842),(868,1153045210403676314),(874,842273746773524594),(879,66527366414392),(882,1360011),(883,77380292373364361575792755),(890,1153045212215640221),(894,8523395677733214363790),(895,129208119345182),(898,9187320822454533054599),(902,129206509060238),(905,777500097337560581117741334587),(908,1117019716349010086),(909,101167352135815),(911,819735405792378934),(913,837749804301860922),(915,1053905541636317214),(917,123155101335686),(918,1058472920589369458),(920,9298001285247925452954),(922,999920077784039539),(923,1157542215645634707),(925,102816485187731),(927,477436539572674575),(928,71032251147682251260616818),(929,9445872510601139028172),(930,74961924229784845294100595),(931,116009685147786),(932,8375664078813198925959),(933,69822329095781459772366963),(934,6936818045462168944774),(935,136354945843335),(936,626446022704158281875865084041),(937,9445854480806043885682),(938,16711950543),(939,136351656902713),(941,10552465435253220302874),(945,109417084888102555213381706),(948,999910180501217394),(954,93698650796005209822994463),(957,129207717437555),(960,3689583020615439302662),(961,93700901614100696757846047),(962,1058472368484507821),(964,77380587624860028940001395),(965,136904701427881),(966,1058470171474722986),(969,309521281802273096545536852000),(972,2176968032515577339926),(979,999920074092601458),(983,842269348054966302),(985,139103255109660),(986,6863013045421294633075),(987,9335174021861613166706),(991,1058470720626352294),(993,1121520564580032626),(996,6287836686233079832531458739814410),(999,842273196212314227),(1000,4612231018311045414946),(1002,196819561537571),(1003,1950089428668252191),(1004,999912930287362190),(1005,1269899),(1006,15089702383366206349318),(1007,136354878718057),(1008,14965727255),(1009,8670969627573977489550),(1010,8191286726563405881489),(1011,1441254696504721440),(1012,930968692939103467209358737442),(1013,14351832620417824284678),(1014,13892706439),(1015,1693419988130259032),(1016,428),(1017,195612056885992719552767737871),(1018,17594266599438),(1019,413),(1020,66527433523256),(1021,13651153631026661179442),(1022,134698563887164),(1023,123709286916303),(1024,66528238829624),(1026,139100771729565),(1027,66528238952536),(1028,129207381934287),(1030,37783396425433544525307938),(1031,68726658236496),(1032,828762947018973298),(1033,6936818041062712983666),(1034,129758144512043),(1035,1098981675721973874),(1036,828762948495417479),(1037,846779546565165170),(1038,30790016974870),(1039,6936818041062914310258),(1040,1139547610090455154),(1041,828762948696744083),(1042,101167351095319),(1043,129207381917903),(1044,127005338247303),(1045,134150553231474),(1046,2028387053913787259697558139781126),(1047,8302034746099316695182),(1048,9482639877615610110094),(1049,4206308038458818846738),(1050,3689727158896883564578),(1051,842274297670320242),(1052,1139534962686836850),(1054,1121511768487010418),(1055,36574249064727902658232346),(1056,1139534415548457120),(1057,8338874179505261527154),(1058,1139513522008596634),(1059,12415631392),(1060,129206509445262),(1061,3449143),(1063,86322065752122),(1066,123160134656124),(1067,71032915243979706371031154),(1068,270248416054075421),(1069,905332938857848998),(1070,124257364500594),(1071,420),(1072,11807033199946923212832),(1073,139102114128026),(1074,127005875364010),(1075,1121523314097250473),(1076,138554170409069),(1077,842269349062525062),(1078,36574286156372784414244886),(1079,37783174879837282938126358),(1080,1116992772810178592),(1081,1058466872604311686),(1082,9335065930524431892640),(1083,3383639),(1084,17833722122377505240506397),(1085,100065961238662),(1086,1040432131183337622),(1087,1121523313090617497),(1088,3416445),(1089,1121520564311597170),(1090,8523220017003292156018),(1092,824242854582894622),(1095,129205167055014),(1096,819734299166367770),(1097,1139534962821079154),(1098,1157548259671171130),(1099,17181712591),(1100,127005875363982),(1101,100617461899411),(1102,1058472919582457970),(1103,1058472916428152946),(1104,16913260668),(1105,1044962120432017583),(1106,1040432130981970062),(1107,138550948626493),(1108,5131994377749018893908951772061841),(1109,1612355193964904486),(1110,1058456975187476648),(1111,136355079921806),(1112,1053968771675218019),(1113,6936818044912748806259),(1114,9003029023752843591794),(1115,102816082436235),(1117,1035930179346415643),(1118,56630151036942),(1119,842274297670213779),(1120,1072108970797892674968132771862),(1121,11745189927),(1122,2877885748975572738054),(1123,12550774955),(1124,1711436585058926652),(1125,563016481593032760),(1126,10551803340134145040406),(1128,102816753819802),(1129,17594266632214),(1130,102816082665614),(1132,68726725247035),(1133,9298194907592080949304),(1134,139103322112160),(1135,3416435),(1136,10200997911),(1138,68723436568618),(1139,1630371791766306890),(1140,1117005969499996217),(1141,129206509420686),(1143,63779392733266),(1144,918844285683703957),(1145,15503843463),(1147,9335174024060434964594),(1148,6863017558368448749683),(1149,999920077649698963),(1150,1153060608667254965),(1151,124257096065138),(1152,76171477031510404481728626),(1153,563016481593065532),(1154,7785363769252576936051),(1155,3449191),(1156,138548129275963),(1157,66527366414369),(1158,119305132630049),(1159,623996740100554288130782445682),(1160,851249057170874475),(1161,1693419988129873945),(1162,66498484158208914712928410),(1163,15772115115),(1164,1139540463198109884),(1165,124255217016946),(1166,842273747041992818),(1167,138548935098401),(1168,68726658187306),(1169,70730351729650729193914483),(1170,9445746397715736666272),(1171,9187478463285770469490),(1172,69823066929528256861446259),(1173,9298275991626826653727),(1174,75262532168530987465097330),(1175,119310837670022),(1176,9482747978299311702166),(1178,319503),(1179,9298275986130812846194),(1180,127008761233513),(1181,7600959387707767185522),(1182,122059885224090),(1183,1288047087694594073),(1184,1058473471284396146),(1185,8634076138875594662035),(1186,517946946456313882),(1187,12282290311),(1188,846779546565034098),(1189,8634076146573720010956),(1190,1441220603993653277),(1191,126457797533901),(1193,115461405974642),(1197,141302277570680),(1198,9482639867718797721756),(1200,139103993348301),(1201,1360014),(1202,6899902032168378056819),(1204,16711950558),(1206,127007485976711),(1207,9445872510601139028177),(1208,1612355193965133894),(1209,1826990),(1210,12215058455),(1211,188030648893462),(1212,100616656593031),(1213,846779545558401138),(1215,842273746773524627),(1216,3514711),(1217,1441220608355901472),(1218,8523287577596651708530),(1219,8634112177563386052646),(1220,842273745229897842),(1222,8523395675534191575241),(1225,999910178286616691),(1226,14020966716625668972576),(1229,1288059732145463310),(1230,1139547605325471858),(1231,1121523315976364201),(1232,9334894770645156020338),(1235,1040455772629491847),(1236,477436539572674570),(1238,1058467972987986059),(1239,9445872497403442208882),(1240,1657393389329047629),(1243,71031291772857637833588850),(1244,633900564749414751660263522418),(1245,633900261816965554406390235288),(1249,12619095225768245116946),(1250,15503655095),(1252,9445746397714998075537),(1255,127000640020519),(1256,1441278886632980512),(1259,1135036313882042570),(1260,8671010159418250674290),(1262,9445854480805909438578),(1263,122060555894859),(1264,96218677207186),(1265,824258247879999602),(1266,1121530463204606041),(1267,517973337956999210),(1269,70730646877534465519370282),(1270,828762946549137542),(1271,13208413755560050876454),(1272,14020088512500852416604),(1273,127008761258150),(1274,2072801),(1275,1135043461982617789),(1276,128655344214185),(1277,10551893411576601034759),(1280,12550750363),(1281,63475173277808086433841299),(1282,139100435980342),(1284,1540279456575709215),(1286,1139535512979595432),(1288,114861825377949682839814200),(1290,999920078119583859),(1291,1540294299177181203),(1292,1121520016837492759),(1296,71032730754029767500349595),(1297,1121523315976560841),(1298,1044962122311344334),(1300,9445872505652396794013),(1301,1441220604195176480),(1304,1504317188130594886),(1306,563016481727365219),(1313,130307027779789),(1316,1842040973782655010),(1322,11438305440069220491314),(1324,117277241934334932531036191),(1326,8523395674984099995783),(1329,1044962121035858055),(1330,9445854489054595588249),(1332,102816485294234),(1335,139100771664029),(1336,113811668459574),(1339,10551803340134145040398),(1345,999920077314154635),(1346,122060556288147),(1354,127005338452137),(1355,103366643761299),(1361,127008761233447),(1362,13651113095330338922551),(1363,109417084888105861600141386),(1364,11745214503),(1365,98416425255046),(1367,13873068562596041769076),(1369,129204361502859),(1370,100617059156103),(1377,11437499272096421175334),(1378,1058469621383159953),(1380,13872514559911175979064),(1382,100063678767134),(1383,1040450824827379878),(1385,126458401448070),(1389,1044962118284271751),(1390,129207717437594),(1392,127008761045127),(1395,8634112156672665083962),(1398,824256600088977543),(1400,102816283992218),(1401,8634112154473641828406),(1402,1040455772562309254),(1405,1135033563760001095),(1406,101716571013289),(1407,13208985775941288771614),(1408,130307833036971),(1410,1139539913509036205),(1412,1053928081825472543),(1415,8634076141075893010570),(1417,12618608887593540714578),(1419,51989713904173907562283144),(1423,128651249950750),(1424,96218610016391),(1425,65288156192370657376477319),(1427,788210208870621214),(1428,788223404419457159),(1429,788223404620783751),(1431,1117019716348870822),(1433,101167352111270),(1434,102816082641051),(1435,1135043460975263849),(1436,1053944579131539622),(1438,65289410557456870878118033),(1442,7859263322892843270280),(1443,623988277582909994478114914452),(1444,1121523315976298665),(1445,3689592037711708176390),(1447,1116994972370288697),(1449,1117021365884239977),(1452,8671005664617468125323),(1453,123709823729818),(1454,842269349196734603),(1456,124806650757288),(1460,9150404784419448447030),(1461,113648325319807451179450398),(1462,1693419988130259000),(1464,129206710821018),(1465,999920077112828061),(1468,15503646887),(1469,127008761233591),(1474,15503646890),(1475,8523220017004298854539),(1477,1153058407831904440),(1480,122059884806219),(1481,101167352111239),(1483,8523413688831578546310),(1484,126457662201886),(1485,127001244287006),(1487,11437499272096421175318),(1489,1139513522210095258),(1490,824254950418882710),(1494,123157383315624),(1496,102264782405655),(1497,100065758928919),(1498,136349643374625),(1499,1396146674501730335),(1501,1441184869798633497),(1503,12282306727),(1506,126454038577185),(1508,1121530462734844057),(1510,96218609991815),(1511,1950125162796302374),(1514,896346269601303434954479075435),(1520,1117019716348993711),(1521,1657384043480326221),(1522,3763586179589405425670),(1523,129207784300683),(1525,96218878451851),(1527,15772278923),(1528,1058467972988395667),(1530,96722773211589328304013344),(1537,129206509035667),(1541,126458938384589),(1543,75263934305761714184126609),(1547,1139532765072941213),(1549,123709823795354),(1550,113259563843727),(1554,1359887),(1556,61479310120983581885907998329176211490),(1559,1040455772562448559),(1564,1693488158186725437),(1570,1441218405239021600),(1571,1116992773615460380),(1575,68727262240827),(1577,100065222058007),(1578,11409776786),(1582,8265132240304329556001),(1583,100617059377294),(1584,136351656837177),(1585,76472675473257231524511897),(1586,136351656124446),(1588,136901480013993),(1589,76472675437228434505547921),(1590,1058470169796780186),(1595,927827845304074318),(1596,1008909131405549702),(1597,8264974611570337611929),(1598,1540297598517370905),(1599,1116994974383554617),(1601,56630755057686),(1607,13873068562588792979486),(1609,5030572426815351926442546225660040),(1610,1058470169931014317),(1612,11806479223651947700256),(1613,15503646862),(1614,113648177664765879021682744),(1617,828762948696744074),(1619,9150625516332499984550),(1624,842273747645841542),(1625,9150625516330956480680),(1627,129204361732238),(1630,517946396499173398),(1635,1540287703315791951),(1636,1139532765609566362),(1642,8486398574354611904646),(1644,5503500310),(1645,68727262240828),(1646,30238717501466),(1649,113811735830663),(1652,4026990624),(1655,5903665253400881897533),(1660,1058470170803470504),(1662,824258249356419210),(1665,282280554242631612774928891936),(1672,94904587999884968685109298),(1673,1116978477548183583),(1675,129205167079578),(1677,1392806),(1680,960756330244797695202607513632),(1682,1630414673927823458),(1683,127005875388566),(1686,999912930488664206),(1687,8117288054694178029595),(1689,1392655),(1694,136349642858526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x604064822310f9 0x164459988651052 0x13c0d48cb316c2 0x4f65b0813c8193) (w 0x67c59089d91671 0x119c4b9804f030a 0x13c01184608653 0xd3637587090ee2)) (q (w 0x183c5db81931671 0x62c2f183170b46 0x25cc032875f0e12 0x21a412188a080cb) (w 0x1942ad8015012a 0x8b4394879f0ee2 0x561a6804f0b4a 0x108420a83d50ab1))) (q (q (w 0x22d464a8b0509ce 0x121467c81cd185e 0x119c09e8973009e 0x22a44f0814080cb) (w 0x167c0f2803102c2 0x167c0f586af0b4a 0x25cc2d2844905a2 0x25cc06486ae812b)) (q (w 0x3261a6801500ca 0x64c10983e315e9 0x2edc0ab86af036e 0x178c0a188a10fc2) (w 0x183c06480950ebe 0x1c243f885a30b92 0x25cc03287a50ee2 0x5409e834d0062)))) (q (q (q (w 0x8fc3b3406588ce 0x2563b0871d0eb2 0x6dc43482b90485 0x168c2e4860f0b96) (w 0x1c243af80e90fe2 0x2284394879f0ee2 0x156c051831b03d2 0x13c00a813d00ca)) (q (w 0x561a6846712e6 0x1962d284490b31 0x67c233804f0d21 0x67c0c28b3912e6) (w 0x1c22051c01512e6 0xbec1f886a90d02 0x28c0d1886714ca 0x25cc2d280150652))) (q (q (w 0x5ea00ac4670062 0x226c44988191566 0xc44b9804f0502 0x22b420e852a8147) (w 0x3260278b61089e 0x186c2ef86310525 0x328c0f3826d17ea 0xcc420a82230b3e)) (q (w 0x13a4037807b02f6 0x2c1427c8cb71566 0x8c05180c9039a 0x25cc02785a507a6) (w 0x28e00a84670062 0x11244d78a290191 0x28e02785a50146 0x25cc559817703e5))))) (q (q (q (q (w 0x66c07683d30283 0x25cc0518ba512f2 0x2acc67e40a38062 0x328a0d1c03112e6) (w 0x1ec4808223108e 0x68c0648cb71566 0x25cc1e98023114e 0x73602780a30062)) (q (w 0x88c07681231405 0x2acc10989010766 0x1abc0b081a30192 0x28c0188973039a) (w 0x50435740a3809e 0x2e944bc819b01da 0x28e01889730146 0x25ca0a0c0e90575))) (q (q (w 0x8f4346419b8f0a 0xb3c2d2841312a6 0x28c4b9819b0192 0x23f20d1c015009e) (w 0xb3c4b985a5047a 0x28c0d1819b0192 0x75c384419b802a 0x22d20d1c0a30ee2)) (q (w 0x736027859309ba 0x21b4318893506f5 0x1f7c33d814105fe 0x1e3c3d4875f0bc6) (w 0x14b455787090f46 0x10b419881cd00ca 0x58409180c7027e 0x5fc1d981a30892)))) (q (q (q (w 0x66c0c38b211566 0x119c01889730d5e 0x19602780a3002a 0x18e434c81950fb9) (w 0xfcc1d581b704ae 0x336410285c90c1e 0x20743f885a30116 0x178c15b814105fe)) (q (w 0x1e8c3c787a90ebe 0x228439487710e12 0x25cc02780a300ca 0x1d4a032c01508ce) (w 0x13c2d28187042e 0x328a045c0310512 0x13c55981810446 0x322051c0311032))) (q (q (w 0x25cc04580a318d2 0x5435780310512 0x61c11b408b80ca 0x28e02780310b4a) (w 0x2acc39580c70221 0x2eb45908039051a 0x1abc1f880a30f0a 0x2ac64181570046)) (q (w 0x1c243d1878f0282 0x13c032808b0e52 0x54233803112e6 0x60446188aa80cb) (w 0x2eb435781610426 0x3544838ba513c6 0xbfc055885f0dd6 0x1e8c3c787a907ae)))))) (q (q (q (q (q (w 0xc44b987290ee2 0x19424388ff08ce 0x2cca045c04f002a 0x22ac5b6819304da) (w 0x121c4b985250a5a 0x17b2051c2ff009e 0x22f422e8335069e 0x38407383f307ee)) (q (w 0xe9466c8cc70296 0x241c254879f0146 0x217c31b89810cf6 0x1e9417f87f10fee) (w 0x22c3d4878f0f46 0x1c2400a846700ca 0x28e0a187088117 0xe9429540c98116))) (q (q (w 0x1f8440e8cd903fa 0x1e3c3d182ff0bc6 0x13c04580c90016 0x542338065090e) (w 0x317c0e5800c8117 0x1cac357807780ee 0xa2444188ff1032 0x121c0188973009e)) (q (w 0x326045801500ca 0x1e3c3af87e10155 0x4fe39487090f46 0x54233804f0192) (w 0x206403b89ec8193 0x13c144888311fe 0x22d203bc03112e6 0x50e0278543059e)))) (q (q (q (w 0x31c2c48431168d 0x26e4421852d1236 0x33641f883a513ba 0x1c243f082b70d02) (w 0x1dc00581431142 0x1e8c17f87f70d12 0x8c35787710f1e 0x121c04580c902ae)) (q (w 0xc42d2801500ca 0x247200ac467009e 0x5ec0bb862f083e 0x4ac02c4065809e) (w 0x4b4576806501da 0xc44b9804f0442 0x1662a08a548063 0x19600a80310145))) (q (q (w 0x2bc203bc08f12e5 0x235403d8b350bee 0x25cc02781c916ba 0xbec433825a8117) (w 0x1dc14e83a307e2 0x194384875f0fc2 0x540188973009e 0xc4233804f027e)) (q (w 0xac43fe4031802a 0x1e941d985291142 0x1cac2fb89a1103e 0x67c59088b7111e) (w 0x1abc0458467027a 0xc401181290602 0x1964b98015009e 0x26dc1d984870a55))))) (q (q (q (q (w 0x2c8445b872b0bee 0x22c1808065175a 0xc401186af0252 0x564b9804f002a) (w 0x52018c5e11335 0x16fc329401588c6 0x11040a8404f8902 0x1ed2032c7f10b92)) (q (w 0xadc41f4077983a 0x23e09986aa8117 0x1e6c3ae8c990f39 0x232c3bf40a38ede) (w 0x5f2064c77d18fe 0x37c2dc413d80ca 0x4fe23b85ee81bf 0x229202ec05d02f9))) (q (q (w 0x1fc241814389c6 0x5860be81af0e8a 0x1aba0bfc2751979 0x12145f0405d80ba) (w 0x6f20cfc17d0337 0x12144a089f311e2 0x114c11941a38e5a 0x1dc44c41b78b56)) (q (w 0x16f42ff40778352 0x50c3a241c9838e 0x33a20a1c06f02fa 0x237c17e8c290566) (w 0x81c2d186950b96 0x72e3dc87390ed6 0x1f4a0e6c0150d1d 0x75e3dc876b00c6)))) (q (q (q (w 0x5f20f2c2b300b1 0x7a623d81e78e8a 0x1bac66483a50a3a 0xad408982970f56) (w 0x186c4e8813d056e 0x31120f5c0150fee 0x178c10381e583ca 0x183c46f81eb0ebe)) (q (w 0x1fdc2d186950c36 0x1dc4394879f0f52 0x1cc41641eb893e 0x84e3fa81f380e2) (w 0x85e3dc87390ed6 0x1d7c116c0e90425 0x1dc4394879f033e 0x2dc20f5c78f03d6))) (q (q (w 0x21f448287b5017a 0x300c0bd40bd8352 0xd143a280bd12da 0x297205ec1eb02fa) (w 0x3a44374237802a 0x21cc11b817c847b 0x21bc42a86ea84b7 0x8dc43980e910f2)) (q (w 0x1d7c2f1820702fa 0x7ac1a180bd0ee2 0xecc44f8b70817b 0x227428989a702ee) (w 0xd0c1a280bd090a 0x240c3bf40bd83d6 0x10c421f843d114e 0x2d6c089813c83d7))))))) (q (q (q (q (q (q (w 0x50c343428183d6 0xa5c21f83bd16b6 0x274437b82b70566 0x19d408981170236) (w 0x217c09e861b0b92 0x1ce43be87f70fe2 0x4f20a1c4d3093e 0x10fc21e805b022e)) (q (w 0x5ec02b8b86827b 0x2a140be8745004a 0x50c140813d16b6 0x1efa02bc015017a) (w 0x15c0be87450352 0x72c2c181d680af 0x15443ab413d8efa 0x1b8c15a887119d2))) (q (q (w 0x1c453b4143802a 0x1a6413d85c91352 0x20fc3b081390fe2 0x4e602d88a7022e) (w 0x16ac099821d01fd 0x4c410487f281ff 0x71446987f5103a 0x3a40f586ab01fe)) (q (w 0x1c843b7875918fe 0x1d74045879c81ff 0x10f402d8139022e 0x3e40a1408b887e) (w 0x72e07482388287 0x4f407f808b0286 0x16ac2698057093e 0x3a40bf408b817a)))) (q (q (q (w 0x1e7207cc13901f2 0x3e43ae88e9047a 0x15c09e80ff0116 0x15e05e84d3093e) (w 0xe7c5cb82e1025d 0x12cc19383b108aa 0x16ac4b0872d08de 0x22e00a8485087a)) (q (w 0x3e64eb841706a9 0x77207fc4850872 0x27cc597802f030a 0xc8419f81ad06e6) (w 0x66c24288ff0c4a 0x22c07f8469005f 0x4be02b8485017a 0x19241d6889f10ad))) (q (q (w 0x12ca09cc015090a 0x1cb4138846f064e 0x121421e85ab12c2 0xfc4196413d802a) (w 0x229c2c284710fae 0x31fc355848d19d2 0x45c46941438eb2 0x9d4674417f8dc6)) (q (w 0x5fe10b88a702fe 0x85c0bf82390041 0xd541d280ff0286 0x4bc0a08139027a) (w 0xfba07fc0bd00ae 0x181c43b8bb7076e 0x1d7447480a30c36 0x4f41aa83a501fe))))) (q (q (q (q (w 0x15c09781410272 0x125c4c64057817a 0x1a9a051c0150c0a 0x209c4398399046e) (w 0x2f402b83430146 0xc4440687aa80af 0x195c21884030892 0x85444d8c7a8147)) (q (w 0x6a4320817b1252 0x28c4d6817d0e8a 0x195c3d487710b86 0x15c3cf87290d5e) (w 0x3a465e40bd802a 0x2f407fc00b0bc6 0xe0a05ec0570ee2 0x4be00a8303072e))) (q (q (w 0xac0a1c0331689 0x100c40488730e6a 0x55c05e8343025e 0x15c35786570b86) (w 0x112407c40bd802a 0x3e624286570886 0xbc0d689610345 0x20e4649412f890a)) (q (w 0x68c1138747034a 0x215c24289610e5a 0x1cac019868f025e 0x55c07c89ad0f4e) (w 0x15c35786570b86 0x119205ec015017a 0x106284866d0082 0x3e600a85f10179)))) (q (q (q (w 0xc9c18e88a30d4d 0x55c3598471073e 0x1dec0ad8041087e 0x1d2a097c0bd00ae) (w 0x1cdc391817f81de 0xf9c238839d091a 0x66e21f86cb0632 0x14641b382030fd1)) (q (w 0x19d43fb867b0a5e 0x1a242c381e910be 0xadc29789030fee 0x5745da86d90d86) (w 0x5fc19041a380ae 0x11c41ce848d0e6e 0x10fc4d6831907ce 0x4bc0cd81a3002a))) (q (q (w 0x26b40ae815701f2 0x1dec0ad8041087e 0x3e600a80bd00ae 0x2c6308cbd0d55) (w 0xbac4e78046825f 0x212c297838b036a 0x8243bf84710cf6 0x127418c87f710be)) (q (w 0x1df463f86cb103a 0x55c26987210ede 0x2c074877b02ba 0x2f4020843f01f2) (w 0x32f20bfc05702b6 0x55c24e819b8eae 0x2b6c08441a38016 0x6f419080331646)))))) (q (q (q (q (q (w 0xe7424680cf0e6e 0x26b418c83e708e2 0x68c0cd8015087e 0x2c074812f02fe) (w 0x56c020815701f2 0x33e05e80570ef6 0x10fc067834304b5 0x15c05e815b0082)) (q (w 0xbe045802e819f 0x212c17d8aa3176d 0x1214630885f19b2 0x215c1d281410016) (w 0x10fc3d389ad005e 0x15c0ad80bd0082 0x2882045c015019e 0x11b42c68add067e))) (q (q (w 0xc84045848d08e2 0x55c0178139027a 0x10421f87a7135a 0x121402b815b017a) (w 0x1ffa017c015019e 0xbc4048827075a 0x2f4020843f019e 0x79a017c05702b6)) (q (w 0x22e01780578906 0x19ba05ec0ff0ee1 0x1dc43af85e3040e 0x33e42f884b0116) (w 0x3e60d4821513d9 0xf207fc0e70fd5 0x186c08b82b50b02 0x542d3403d8fee)))) (q (q (q (w 0x11244ef84da825f 0x45c4e886eb0532 0x1fdc032861b0226 0x543d28be108f6) (w 0x1dc40be812f0b5e 0x6845f0413d805e 0x1e9c0be81419132 0x1abc394879f0146)) (q (w 0x33c09e87710cae 0x54a09ec0150f52 0x72c3af40e581ca 0x5fe09e87a90ee2) (w 0x18e42f580010331 0x1fc44c085c10b72 0x212c0ff8bb70003 0x1e7c2f1885f103a))) (q (q (w 0x1e3c00580e90e52 0x127c09e817f0ee2 0xcc43b14199819e 0xe4c1c4847b0a92) (w 0x15c403e81930976 0x198c39582570612 0x1a543d381fd1096 0x178c051881d10be)) (q (w 0x2c07487290f3e 0x1dc432b86af0f4a 0x6641a2813d02fe 0x54067802f0f52) (w 0x1fd431688d280fb 0x4f64fa807c819f 0x186c21f88a713a1 0x3543fa417f8fee))))) (q (q (q (q (w 0x7e4291806f10fa 0x1945f081131836 0x4f40bf817d0352 0x2372032c08b00fa) (w 0x10f42d586e712de 0x49c1f0417f802a 0x11d423986c9142a 0x220ccc015087e)) (q (w 0x24641688135006a 0x104409383650022 0x26bc364848d04e2 0x16ac46e884105d2) (w 0x8c21f87a702ae 0x188c2f74009802a 0xd441e1853b086e 0x11ec15b8cdb0196))) (q (q (w 0x1aec35586a30d62 0x5045f086bd0d6e 0x1a5433180230262 0x243d3803582fa) (w 0x22c011843f0402 0x54017807d00ca 0xd41c888dc8013 0x5421f87a702ae)) (q (w 0x2404580650112 0x2600a807d005e 0xa8201ac1e30ed9 0x1d8438e822f014e) (w 0x45c01e82e5119a 0x17244538ce9188e 0x1962d185cb0fe2 0x194c5ad81911a49)))) (q (q (q (w 0x22e46980cf0226 0x1fe00a807f0df9 0x1f43ac802100c9 0x168a032c009027a) (w 0x240328c7f0fae 0x4d613a81c2819f 0x19407480cf0f32 0x1d2032c02f027a)) (q (w 0x5f2067c0430152 0x212c0da8193194e 0x2c09a848310be 0x62209ec15702fe) (w 0x1aac36580c907e2 0x16c21f813d197a 0x3a40ad815d026a 0x55c0bf80090016))) (q (q (w 0x326017807d00ca 0x1fc41d289811411 0xba422583f110ea 0x213c1a0413d802a) (w 0xc9418c84090e46 0x13c4246817d08a2 0x1de43bf86ab0d96 0x20a0c01502ae)) (q (w 0x1342000c6ad0d62 0xe9425c8529068e 0xc7c3408a0905f6 0x4246845107e2) (w 0x2edc0c9814103fe 0x212c331817103fa 0x217c34a881d1302 0x3a424f82010fe2)))))))) (q (q (q (q (q (q (q (w 0x4f409a815d0f4e 0x2c0648023087e 0x2403e806502ae 0x42000c015005e) (w 0x1e9c238839911e6 0x55c0648023087e 0x41a2806500fa 0x61c1e74141802a)) (q (w 0x12e41d284d10a52 0x64c56783811412 0x260442581fd176e 0x3a43f8885f103a) (w 0x8cc219418787e2 0x66e00a8157011a 0x4d400081870281 0x2c0648023027a))) (q (q (w 0x1f4004806502ae 0xad442c4001805e 0x19608986988013 0x44c08b81590dd5) (w 0x53445e407d802a 0x10ac1d2833119b2 0x45c37584491992 0x32600a82ff0226)) (q (w 0x32409ec93502a1 0x1dc43d182ff1156 0x217c48387f10b92 0x50600087a90f1e) (w 0xe2c3758449104d 0x13bc0e0850d0012 0x5041a184e509da 0x1e8c3fb84bf0cd6)))) (q (q (q (w 0x424487a90ee2 0x81c13a81e48283 0x186c3d6872f0eca 0x56642f884b0fee) (w 0x1e8c03e813d13dd 0x22c43d287710f52 0x172448386750cc6 0x5043f8885f0d2a)) (q (w 0x1fac2dc407d8002 0xefc13d87e8827b 0x1fdc4818ce90cf6 0x201c25f82b70d0a) (w 0x1ea43d187ab0a5e 0x1f400087710e52 0x1f44fa87d280fb 0x61e099869e8283))) (q (q (w 0x2d3a0d0c3a50ba9 0x29da047cce9011e 0x1fc42e480090e7e 0x5c10581c88347) (w 0x29dc172816f008a 0x1fc42e48009119a 0x1f2004c5a30b96 0x4cc35a404593ea)) (q (w 0x6f61f886de834b 0x5120e1c3fb0db1 0x31c0288b3d0c16 0x2dc01280f101da) (w 0x5420a2c01502ca 0x2b0c0ca89350fd6 0x2f9c0e181450eda 0xfc40be86bd0b72))))) (q (q (q (q (w 0x229c15982d711b6 0x1fc42e484890562 0x1f1c3bf885f1096 0x3c20a2c73d0f7a) (w 0x7f42ae8ab31046 0x1b6435e805b004a 0x243b6817d1a22 0x3114136827b04fa)) (q (w 0x1f4269814519d2 0x172c3fb861b0282 0x1ef43bf80010b46 0x1432078c015008a) (w 0x18aa0a2c35709e6 0x2db42e083c1062a 0x19ec15982d711b6 0x1cf43de877f0fee))) (q (q (w 0x1f1c3e6847d12e2 0x2d2a0e1c85f120e 0x70c6748c4504f6 0x27bc4b8801d028a) (w 0x2cdc07887cd08fa 0x1143e387bd0e7a 0x186c33589070cc6 0x43fb885f0d2a)) (q (w 0x2b143cd401d8282 0x36c19b87f500e6 0x1df439c87b9127e 0x1160be87f70c36) (w 0x14430a84311a5d 0x3b40638203132a 0x193402286d704fe 0x1dac0b280251566)))) (q (q (q (w 0x134c004806300b6 0x1aec0be87b90b06 0x33a43fb86890c36 0x128a004c77d056e) (w 0x14d431584c10626 0x32c66d864b06a2 0x243e584f108fa 0x17242e3865b0cca)) (q (w 0x1df415b87f10d2e 0x263dc87390f8a 0x1a144c184f5027d 0x201c3fb84bf0c36) (w 0x14bc3b987210eee 0x17bc23b8562808b 0x146249872f0a0e 0x1fbc3ea83bf0fd1))) (q (q (w 0x241c33d8051097e 0xd64674827b10be 0x1fdc34485871206 0x114004852f056e) (w 0x74000807d0012 0x29c10182a08013 0x10a200ec8d30c2a 0x14641d282970276)) (q (w 0x217c33a852f11de 0x26ea022c0150226 0x4cc0b2848d1082 0x14600a84530b56) (w 0x23c1588c390cd1 0x1ddc3fb867b0ee2 0x16e000877d0efe 0xeb43d480510d75)))))) (q (q (q (q (q (w 0x44c3e986f71992 0x1baa03ec015022e 0x23e00a85d51992 0x1e62053c43d0f65) (w 0x311c37180f181d2 0x178c078875e8277 0x1bac0c386be827f 0x15d43954141822e)) (q (w 0x3243c78187868a 0x58c34e41c38f46 0x70c2d586c900a2 0xeb41d980010282) (w 0x23c1d2800918fa 0x1fc44c08113022e 0x4fc0e5802080a3 0x1f408b80510276))) (q (q (w 0x2aa028c00900b6 0x9c2047c8bd029a 0x23c3ce833b072a 0xcc463e86d902c6) (w 0x306c21583a5075a 0x1cf437c87ab087e 0x1fc44c080510f8e 0x402d811700fa)) (q (w 0x14600a81130012 0x1b4202dc06f0489 0x25c203ec7a3034a 0x1ca417f8071009e) (w 0x169c2d587a30f1e 0x39c42f890709a6 0x17240a888d301c2 0x26a027c0150fe2)))) (q (q (q (w 0x65c455414187ba 0x36403e414d85fe 0x1d5a06cc8d30eca 0x17d40a641978266) (w 0x7ea0a6c0710b6a 0x1e6c0be82ff156a 0x217c483804f0f8a 0x17240a8806f01aa)) (q (w 0x1ea2027c8d30fe2 0x69635d86d70266 0x1adc35883330c55 0x11bc1c5848d06ee) (w 0x331c1f883f707e6 0x1c403e85bf05fe 0x542d581510952 0x1d6c09986ac8387))) (q (q (w 0x1e8c394814c8393 0x1f20a6c24d0f1e 0x54400b81c30282 0x10f424380e101b6) (w 0x6940a681c90896 0x18dc3fb867b009e 0x5c42f89071302 0x36c3f885c902a2)) (q (w 0x16ca00bc8d301c2 0x54037834300b6 0x16e2ba864c809f 0x1cac0fc81330d4d) (w 0x15d41a281750d8a 0x5c027848711fe 0x17240a8806f01b6 0x22aa00bc7f111a6))))) (q (q (q (q (w 0x241c0be8afb1552 0x13e03787c710be 0x20c404e813719a9 0x1af41cc846502ce) (w 0x13c06d86d90f56 0x234c2e4815100de 0x400b87d30fe2 0x281200bc0510012)) (q (w 0x1fc42e489750cf2 0x13e028801711a6 0x234c02780e90ed9 0x33a200bc051002e) (w 0x5f2027c76b0b02 0x941f2405180f6 0x241c17f817d002a 0x1bc46980d510be))) (q (q (w 0x963f885c902a2 0x348204ec0e11065 0x10ac2d881418862 0xcc402580a501ce) (w 0x1a2430d808f0156 0x29600a81130fee 0x2dc41d983c70e45 0x15d4391414d868a)) (q (w 0xd140a6848711fe 0x44c3b880a50ede 0x1c843b98009002e 0x1ffa0a6c0010eee) (w 0xd0c04c85b30e82 0x1ddc3b880250ede 0x1fc42e4815100de 0x1192012c0150b06)))) (q (q (q (w 0xe3c355876f17aa 0x203c29c85c10716 0x1dc427884bf0d0a 0x2ec4012877902fa) (w 0x198c4c1814d11a6 0x5c3fb86950c36 0x1df439087730012 0xce2012c0010eee)) (q (w 0x11741bd834f0096 0x1e6c1a2805a8133 0x1e9c5ad8331011e 0x1f1437b87a9087e) (w 0x5408b81130e72 0x12a405587a280b7 0x83a047c85f120e 0x16dc00185fd0c06))) (q (q (w 0x241c254808f01ce 0x9ec2d185cb10be 0x9343c782b719d2 0x54c07f8d20829b) (w 0x1ca43cf806f0862 0x5341a1870d0856 0x46408d811309a6 0x17243fb86890c36)) (q (w 0x17ba07fc0150fe2 0x23c07385bd0f3e 0x9ec42f89070952 0x61c3c782b719d2) (w 0x46c07f848711fe 0x94a047c05b0232 0x168c2e580ab0f5a 0x3fe42f89070952))))))) (q (q (q (q (q (q (w 0x53624a84930b0d 0x93407f88251a21 0x33a413685a30b96 0x22ec21f808a81ff) (w 0x217c48384a90156 0x22c073813c8117 0x241c08c84a901fe 0x9ec34a866310be)) (q (w 0x1fdc344814d19d2 0x13fc18c408b856e 0xeb4356848d08e2 0x1b3421f81631836) (w 0xd6431340ff8dd2 0xfcc2af85870b12 0xe9466c83eb062a 0x1c3424386490cee))) (q (q (w 0x26042c187f500de 0x1fdc344814d0fe2 0x88c4f64153802a 0x3540be8ce304ce) (w 0x22c07f834502a6 0x9b402d827d011e 0x4089811719d2 0x5c01282b70012)) (q (w 0x8bc0a6883280b7 0x234c30a868901c2 0xadc02d87f719d2 0x5c004824d004a) (w 0x207405485ba804b 0x1dcc00480e919d2 0x9463f87590e42 0x16e012875919ba)))) (q (q (q (w 0x1bc3cd870d0269 0x1dac074899b0156 0x17242c187390f8a 0x16c15b8ce90fe2) (w 0x240008017004a 0x3264010813e8117 0x44c08b813b0116 0x9402d87f70c36)) (q (w 0x9ec304408b802e 0x13c2c0861511a6 0x33a4344814d0116 0x9402d82b70fee) (w 0x1c32004c009002e 0x266c00bc11300de 0xfcc25240258cf2 0x16e2798be2809f))) (q (q (w 0x22e13d853b1421 0x540ab890d05d1 0x189c1df890a811f 0x19ac30689b1101a) (w 0x1caa054c4bf0fee 0x6ec1c98271006e 0x4240878b45018e 0xe41a2802b07e2)) (q (w 0x2eb43c7833b07d6 0x31ac064842b074a 0x55c053833d18c6 0x195c2e187f11302) (w 0x540a381130d5e 0x78c16187a4806f 0x18aa064c7ab0912 0xfdc1f988c900b6))))) (q (q (q (q (w 0x4c1f587a50fba 0x10ac39583a50686 0x12fc06487a70852 0x2a43c783450146) (w 0x51c01b87ab056e 0x1a24335815b0226 0x1e8c3f889810fee 0x1e7c39486570f52)) (q (w 0x14441754037802a 0x26043fb867b07de 0x50c395405b8fe2 0xcc439a8a85084a) (w 0x16c06a814b117a 0x170c0ab88b1135a 0x56c05386af0cae 0x217c4838971097e))) (q (q (w 0x32600a87a305fe 0x252c32884d30901 0xcc1c6809708ee 0x49c198872b06ee) (w 0x1bc1d2833d084a 0x55c0aa8c8307de 0x1fc44c086370b92 0x241c4b886af0b86)) (q (w 0x195c3d382ff10be 0xcd42404097802a 0x11dc1c786510b7e 0x22f41c6809b07e6) (w 0x52c07380e108ba 0x25c423d80c9012e 0x1fdc33d878f05fe 0x241c3f889810c6e)))) (q (q (q (w 0x1ca43d487a310be 0x43b880370f3e 0x25e004815b014e 0x318c08382851151) (w 0x48c063875101da 0x170c0ab85750e56 0x3261a286af0cae 0x9540ff84bf0a7d)) (q (w 0x2f43af85e301d2 0x1eac05380970192 0x212c3fb867b02b6 0x1ca43d487a310be) (w 0x400487710f3e 0x2b42df80d6812f 0x5544fd83ef00e2 0x2a2053c9810b92))) (q (q (w 0x1e7c39487a302b6 0x1cac5f88868815b 0x240c2ba85870862 0x1fdc34480bd0a5e) (w 0x1e3c1a282b70b06 0x1dc43d48097015a 0x2f600a80090002 0x3a410288c502a9)) (q (w 0x1cac00985750ebe 0xd1405e80a30f4e 0x185434c80ad0f1e 0x1e7c01b8097056e) (w 0x1dc43d486570e52 0x400487f10b92 0x12743e94013802a 0x10201bc157176a)))))) (q (q (q (q (q (w 0x24203ec07d011e 0x1f3402d825d01aa 0x10fc25f850312e2 0x1f1c3ce869b15f6) (w 0x5740ad803700fa 0x4004885f120e 0x1aea02dc0150026 0x16ac03e8bb50aba)) (q (w 0x1172047c0150046 0xfc4228838b126a 0x25c4455847b0136 0x1f4c3e3879d15f6) (w 0x55c02d8023011e 0x1fdc33d815d02b6 0x241c3f889810c6e 0x4c000800910be))) (q (q (w 0x51c4bb8c1a80b7 0x336c02340978226 0x16fc1d38515071e 0x5544fd83ef00e2) (w 0x1fc44c08a170b92 0xcc450a8450808f 0x52c22e88bd0716 0xbfc04b8615008e)) (q (w 0x344c3cd82b7087e 0x1ee439c87c50efa 0x1fc44c0863702ae 0x16c00980010012) (w 0x17640224047802a 0x46421f808b012e 0x22ec3ca82b70236 0x1fdc344867b0eee)))) (q (q (q (w 0x400487f11302 0x11602d80470026 0x35407483cb0015 0x25c30a81fd014e) (w 0x1e6c02382b705fe 0x260439c87c50efa 0x442f89070fe2 0x240ad8041087e)) (q (w 0x11e02d85830026 0x11741f8838b08a1 0x832038c1571906 0x201c15b83f707e6) (w 0x11403887910ede 0x1fdc34481470292 0x56c02087f10c6e 0x16c29780090026))) (q (q (w 0x20543e04045808e 0x161c0f1869909de 0x1fdc3448777056e 0x16c29780010912) (w 0x201a022c045008e 0x1dcc64e860d009e 0x1fdc344867b0cd6 0x13e42f89070952)) (q (w 0x13c15b814d0151 0x241c3fb86890952 0x4004815b10be 0x114023805b0a5e) (w 0xfdc1f9851a809f 0x2db4403868504f6 0x1140278725097e 0x16c3fb867b0a5e))))) (q (q (q (q (w 0xfc42284045808e 0xe941d683eb091a 0x55c08981470852 0x552027c015087e) (w 0x7043f885c91a66 0x27204bc2b70d32 0x13c30a809701d2 0x1eb435a82b70116)) (q (w 0x1fdc344867b0eee 0x10400087f11302 0x11c02d800902b6 0x1ab2023c013008a) (w 0x51c0a4804f00e2 0x11445188424809f 0xfb41f783f1074a 0x193a038c015087e))) (q (q (w 0xcc4228842507e2 0x52c22e88bd0716 0x18dc0ab82ff00e2 0x5421f87f11302) (w 0x5f403d8c7680e3 0x1a640e0845f01fe 0x1c4356876f056e 0x16c0228047009e)) (q (w 0x1fc44c0863702ba 0x24009815b0082 0x6244a78318808b 0x1ad45e280478732) (w 0x13e0ad8041087e 0x1f435e80470db1 0xde020843f006e 0x1aec0c485fb0631)))) (q (q (q (w 0x1ada023c43f176a 0x1fba02dc6ab189e 0x16c1cc845107e2 0x160c16180470a5e) (w 0x19ec0ab8489006e 0x193201bc0410fee 0x55c5da86bb026e 0xbac2968712808f)) (q (w 0x12fc15b8271075a 0x10cc35586bd072a 0x172c3fb867b02ae 0x16e00a843f0b46) (w 0x16c1cc890d08a1 0x23c3d38c0b008e 0x1141a2804f006e 0x55c0098041087e))) (q (q (w 0x240ae815b0002 0x18f44e14009802a 0x1f7404c86390c66 0xbfc0a381490232) (w 0xde321817c8027 0x392022c5a9025d 0x2fac333404780e6 0x32dc62f800c809f)) (q (w 0x16e2188426801b 0x10aa038c87f02f9 0xeb4255407393ae 0x27cc01682711262) (w 0xc840d6894106e6 0xcfc1a4872d05ea 0x267c47f888319f2 0xa1c47c402d890a))))))))) (q (q (q (q (q (q (q (q (w 0xadc4ad85a680f7 0x156c3fb861b13a2 0x1f600a87710012 0xcc4253850b06ed) (w 0x197410a842f0326 0x545f38b930e56 0xd9c2608626811f 0x2a9c46484a30666)) (q (w 0x45c04787a51162 0x28ac0d8826d0226 0x5f402287ab056e 0x18dc483866305fe) (w 0x1a243f8885f0d2a 0x1e8c24487f70c36 0x1e7c3b8800900fa 0x1644395407d8f1e))) (q (q (w 0xecc0be81a91052 0x10c429686af0e26 0x184c44088c90b0e 0xadc4e8861b0c3a) (w 0x1e9402287ab10d2 0xb600a8771005a 0x23dc0ba8ab30515 0xa242268269034e)) (q (w 0x36c0be86cf0d5e 0x217c055890701aa 0x1f401687a305fe 0x1dc4394879f0f1e) (w 0x1f32016c0090ab6 0x166203ec7b100c6 0x14b41d287431486 0x1cf2047c5190a3a)))) (q (q (q (w 0x5bc0b987331242 0x2660b68368812f 0x96204dc0150c51 0x26610381190132) (w 0x14aa04ec31104e1 0x3d2051c02b1556 0x5403940a78892 0x14ac3a3810e80e7)) (q (w 0x96412b81fd04da 0x9c44f9803b0326 0x12141a4833f08da 0x23241d2805a8077) (w 0xa6c14c83310a3a 0x1d94579836111ce 0xc3202dc0150226 0x212447582710e82))) (q (q (w 0x23e00a808e8153 0x14741d28b9109b5 0x2b600a885f0cea 0xe1a05ec01508dd) (w 0x5423a40c9802a 0x36e00a842a81af 0x10a2070c015085d 0x5449e40e5802a)) (q (w 0x3fe00a87e481cf 0x2722083c0151249 0x543b44109802a 0x48e00a84448233) (w 0x1e9a093c01511f5 0x545424137802a 0x4fe00a87d88277 0x16ca0a1c015161d))))) (q (q (q (q (w 0x543f14147802a 0x52e00a85528293 0x33220a9c0150add 0x545ac4155802a) (w 0x61e00a8a8282bb 0x248a0d2c01516e5 0x5449341a7802a 0x6b600a89428353)) (q (w 0x14a0d8c0150c75 0x546074053802a 0x70e00a8d2c8377 0x25a20e4c0151325) (w 0x541ff41cb802a 0x22600a808883af 0x7520eec01503c1 0x5405b41d5802a))) (q (q (w 0x78600a82f6816f 0x2320f2c015182d 0x54417408d802a 0x5600a82e883cf) (w 0x2a920f4c3151069 0x1c0c38787270ce2 0x6760ce817c83d7 0x5f207fc0ff02f9)) (q (w 0x2a540be41f98e92 0x806595817c83f7 0x5f2101cafd02f9 0x6bc0be420995da) (w 0x82e5ea817c835f 0x5f2106cbcd02f9 0x1d340be420f916e 0x5760ae817c842f)))) (q (q (q (w 0x5f210ecbe702f9 0x23040be4227903e 0x8de5a4817c8467 0x5f211cc92902f9) (w 0x6cc0be423d8c6a 0x4b6096817c8367 0x5f2081c10302f9 0x2c9c0be40838106)) (q (w 0x956570817c848b 0x5f212bc64102f9 0x22140be425b936e 0x9ee248817c84bb) (w 0x5f20f8c1f102f9 0x26840be427f8caa 0xa2e435817c8503 0x5f2149c9a702f9))) (q (q (w 0x1ebc0be42979026 0xa6e21a817c8533 0x5f214ecb2902f9 0x7640be427784ee) (w 0x1de03b817c83b3 0x5f2006c00d02f9 0x3e40be407b80f6 0x1fe03f817c81f3)) (q (w 0x2a2027c04f02f9 0x2438441498292 0xfc417086da82fb 0x33a436f86a1056a) (w 0xa861268c650e1e 0xa84080c1010e2d 0x24632870302fa 0x3d42b042a1849a)))))) (q (q (q (q (q (w 0x562d58157002a 0x20d20dec70f037a 0x323c04587d117c6 0x171c440867b101a) (w 0x1a543fb83f307ee 0x1bec25f86df0d2e 0xae615b870f0e16 0x93463281bd0e2e)) (q (w 0x24381817d0542 0xa862f380d6837b 0xaee3bf852f1939 0x6f60de80090e29) (w 0x266c3378195019d 0x179438187770cf2 0x340c0b685a30c1e 0x6f2067c7210ee6))) (q (q (w 0x123c28c42c3808a 0x44c0d042cf892a 0x1794074867919b2 0x1ddc3b782ff0b46) (w 0x1a8409988e08343 0x168c30780f1173e 0x640b6813c81e3 0x4f64cd80cd0cf2)) (q (w 0x168c2e582fd01e1 0x217c33a8207059e 0x10cc084866c81e3 0x16a400a840b05f2) (w 0xb3c03187aa8213 0xb0c269885f0cea 0x21ca168c771040e 0xb5e1a1845b13ae)))) (q (q (q (w 0xdac46c843118b9 0x44c273807909de 0xadc47289450382 0xb0c3b882070f56) (w 0x1aaa168c2d10912 0x122416b42e18c8e 0x59c35542e58586 0x161445382610d96)) (q (w 0x16c40a082f085d3 0x10c1cd8113022a 0x11c174899b0cf2 0x186c34482e50ede) (w 0x1fc43fb85c91302 0x1dcc3bb877f0e06 0xb442d682c30e42 0x2dc35e4115837a))) (q (q (w 0x1cf4116879c816f 0x19d416780630e2e 0x45410382e510be 0x1aaa08ac2c309a6) (w 0x5060ab867d03ae 0x55c2d684a10335 0xb9624685088337 0x7542b0843f0872)) (q (w 0x55c2d6877b05f2 0x45608a81bd05a2 0x168c2f280250e2d 0x160400b87f4804b) (w 0x9bc68882510e12 0x9415b8a2b029a 0x1fdc344861b09a6 0x129a00bc5a30b96))))) (q (q (q (q (w 0xb0c00b40258036 0x943ca40178ee2 0x90c10980750a0e 0x1a240a6885f120e) (w 0x160408d87f504de 0xadc3fb861b1456 0x814128824f02e2 0x168c2e5826f1a22)) (q (w 0x1a240a6861b1456 0x1eac38482b70fee 0xb0c2ad801709a6 0x5e3b88115037a) (w 0x5e00b81cb0379 0x45435780d30291 0x189c04d809c804b 0x161c2c484f50862))) (q (q (w 0x26e0a6852d0a8a 0x185412c81950025 0xee404d852903fa 0x3a43408cd9074a) (w 0x1a2426982b70e12 0x1eac2d1860f0fee 0x1e8c17f80230262 0x217c483878f0952)) (q (w 0x5c08a82c30ee2 0x6f40e58025037a 0x5e07480aa8027 0x1b6413982111775) (w 0x963fb861b0e2e 0x3ac08e80030bb9 0x207430a829f01c6 0x1b2a001c5a30b96)))) (q (q (q (w 0x1aac160846504c2 0x3a40238a17023e 0x1fc44c085a30bca 0xbc384409b8e42) (w 0x27d438b409d8026 0x134c381870b00c6 0x18e04e8013005e 0x2b0c159816d00b1)) (q (w 0xb3c2d1860f19d2 0x166103885f0cea 0x3ac2998be50369 0x168c40e88010c1e) (w 0x5438b40e3840e 0x237c1f883dd0ff6 0x2b3434a881d01c6 0x81c38586fb049a))) (q (q (w 0x1c5404e80158e06 0x18c009802f093e 0x4c01786fe80c7 0x18e022802f80c6) (w 0x71c38485f314b1 0x1e7c394820709a6 0x168c30a80490c1e 0x81c3d582b711ca)) (q (w 0x117a024c0630ee2 0x72c024406381a6 0x66c13b4049805e 0x121416b409d8b5a) (w 0xbc075c35d01c7 0x4560098049049a 0x1ca43cf81f30f1d 0x4543b880e90fea))))))) (q (q (q (q (q (q (w 0x4c02484d31736 0x4761d9852a822b 0x45601781cb0229 0x227403981c100c9) (w 0x12141ae81390076 0x4c02480eb02ae 0x4542d1860f049a 0x1eac07482b7005e)) (q (w 0x134c5cd86af0b86 0x4c017804906ba 0x72c08a8771049a 0xbbc1714013805e) (w 0xee13784c4805f 0xcc426d81c10466 0x1bc089804306c6 0x1c0c074899b0cf2))) (q (q (w 0x17943b98ae70ef2 0x5f2024c0130b46 0x644164065808a 0x266c33c80cd0236) (w 0xb3c2d1860f0bca 0x1c2442f8675040e 0x46c4164073812e 0x168c2f2899b0cf2)) (q (w 0x217c33a8207059e 0x1240328072822b 0x84c3c740498026 0x81c16780e90e52) (w 0x1dc4384885f0cea 0x46c16c40498092 0x3a4066816d0f92 0x1ce10385a30c1e)))) (q (q (q (w 0x1bec15b82dd0005 0x14741d4851900e6 0x81c42f867508fa 0x23c2d4817c80e7) (w 0x4c403987ab014e 0x1dc432b847d040e 0x19d402487a50f46 0x1f12024c01310be)) (q (w 0xf6c024411f82b2 0x4e40d087028273 0xafc26241398092 0x52401d8ce88293) (w 0x1dfc1b088e7009a 0x1ddc57387790272 0x4c34a86630ee6 0x13607880488077))) (q (q (w 0x1b4406c808d1175 0x11f402c870f04e6 0x1242d5824d009a 0x1c441168796809b) (w 0x9cc0b186d081e3 0x16438780d91176 0xb3c12680f108fa 0x5cc42f8675040e)) (q (w 0x16ac047804d0026 0x217c33a817f087a 0xec10380490026 0x1b4404686f0809b) (w 0x47c139803d0b5a 0x23e12680590e1e 0x15e429b813d0d81 0x168c30785e5004a))))) (q (q (q (q (w 0x217c33a8519059e 0x9bc09e40d9840e 0x11944538ce90d42 0x168c30785e5011a) (w 0x217c33a8207059e 0x47e004867081e3 0x47c2d680f101b1 0x217c33a847d0a32)) (q (w 0x1f4024808f040e 0x23e01d8013009a 0x11f4387822d0f29 0x19d410382cf02e6) (w 0x6408a40f190be 0x1194350899b019a 0x183c2f2809701b2 0x16b403e80f10b46))) (q (q (w 0x1f40788519023e 0x124009885f0cea 0x23c026803b040e 0x1360b281b68077) (w 0x55c024801302fd 0x31fc15d407d8076 0x19ec12681410efa 0x1f401d80490fee)) (q (w 0x36600481ea811f 0x362078c013013a 0x4c03e885f0cea 0x2c240eb86b681b3) (w 0x2da08ac1570e22 0x3a4020807302be 0xeea039c5ad02b6 0x232419981950982)))) (q (q (q (w 0x239c0e984a3128a 0x1c5c5cc8567056e 0x11f428e80730e0e 0x198c48387f70d12) (w 0x19d410382cf0d2a 0x119435a407390be 0x25c08a8073178a 0x12407880d90b5a)) (q (w 0x1f4047885f0cea 0x26201dc0130076 0x266c33c811b0032 0x1c0a00cc0cd01d2) (w 0x126022803b0002 0x164126800118c9 0x1240228073893e 0x438440498076))) (q (q (w 0x5438a407d8076 0x11403e40018002 0x540848000802b 0x56024803b093e) (w 0x2345e488a70ce5 0x1dfc13682730d96 0xb840e240498b5a 0x13c43fb86890092)) (q (w 0x4c00487790efe 0xbec49c880e80fb 0x1f43b7809b06ea 0x243b885ad1336) (w 0x120c3bc877f0e06 0x168c2f280150076 0xa7c06f407d8026 0x1eac3c782b70426)))))) (q (q (q (q (q (w 0xb3c2d185cb0e52 0x1c2442f8675040e 0x34c148408d84de 0x6438b86a111ca) (w 0x168c30785e5011a 0x127c02c8015040e 0x1b02046c03b00fa 0x16b400c86a108ca)) (q (w 0x1640398273011a 0x179401d849f00fa 0x2200cc5a30c1e 0x1663b887030282) (w 0x183c16e866f0005 0xadc32b81310b46 0x81c3d588e502de 0xe00c8059002a))) (q (q (w 0x6401d849f0001 0x75c35e40018006 0x10ca01dc157123e 0x35c2058401091a) (w 0xadc46484310ac2 0x408a85ad0076 0x55c00a80590006 0x4c3fb86890032)) (q (w 0xe00487028003 0x1240674015808a 0xc34484f106de 0x1de43bf87f70ee2) (w 0x6600a80010026 0x3a400c80ab0edd 0x1c0c00087210eee 0x19e402581488033)))) (q (q (q (w 0x127c0c888e709ae 0x172427887030032 0x194c34a86630fe2 0xc2ad87931492) (w 0x1c843b987790002 0x16400a877f0026 0x4d451587168007 0x1c2200ac7f70c36)) (q (w 0x90c13781ff0cde 0x1ca43cf88690f56 0x5f42ad85a30c1e 0xc000801300ca) (w 0x52024c9f50033 0x4c02480030012 0x58c21f8560802b 0x8fa025c40b0b5a))) (q (q (w 0x1be437986ed0dba 0xc000803d0096 0x12400a855b0032 0x1c2c11f403d8026) (w 0x12e38b87110df6 0x53436986c3047d 0xf401282b70af2 0x156c02587f70d12)) (q (w 0x40018049002a 0x130c3fc40158026 0x28d41a884770c56 0x336c2e085ef0786) (w 0xadc04588c9093e 0x1bec38587170572 0x2463287150e22 0x22043318003049a))))) (q (q (q (q (w 0x4c3fb867b0d2a 0x158450c881c804b 0x90c218823503fe 0x13c40a6858b19b6) (w 0x25c01d8115056e 0x2204012855b0b5a 0xc000824d0d2a 0x12400a81570032)) (q (w 0x10c440640018026 0x4e0d58a628007 0xb5a00ac0d112c5 0x66244817d008a) (w 0xcc4049850709a9 0x198c4b1813f0326 0xbc1388a710d2a 0x5f40008767015e))) (q (q (w 0x64000876515e6 0xadc02d801c804b 0x1c7438080250eda 0x1fdc34487670ec2) (w 0x217c33a80010eb2 0x9600c86950cc6 0x15d40a38331154d 0x9403286950cc6)) (q (w 0x34c35740198032 0x3fc05440198032 0x400c83430d52 0x640be855b012a) (w 0x29c400080650eda 0xa2440840258002 0x15d41a181468077 0x23fc0c7403d804a)))) (q (q (q (w 0xf42438049868a 0xf600c80250aea 0xecc133856d0a51 0x15d419082231806) (w 0x42025c12f008a 0x15d4025848711fe 0x9401e80d30102 0x1d7a008c17d0032)) (q (w 0x242467440198002 0x20435580f904da 0x15d40328c9b01a6 0xba012c0110032) (w 0x267438f402f85e6 0xbc0f0830908fe 0x29c400082f5068a 0x5f4008802501d6))) (q (q (w 0x2543b6402f8002 0x3ac2ad802f007b 0x40be8011004a 0x187c4fc80fa805f) (w 0x12e11183b30076 0x5ec0bc80a31a4d 0x12e2ba83450096 0x5f4012804501c6)) (q (w 0x32008c011005e 0x170c39580d31136 0x2c0ae85750d5e 0x15a2012c0010022) (w 0x34c0a383310522 0x1242ba86af0f46 0x1e9424386af01a6 0x440058575004a)))))))) (q (q (q (q (q (w 0x17400540258002 0x4600880250002 0x1854674822f0345 0x1d642698117056a) (w 0x4401086e30ec2 0x9600087010002 0x63c006889b1a79 0xf1c1ed8bef16d6)) (q (w 0x2400887f70cf6 0x3600480d1004a 0x3600681cb0021 0x19ec344808b04a5) (w 0x168c3fb82b70b96 0x1c0c38587170142 0x2fbc0048715126e 0x400683db0396))) (q (q (w 0x4401283c709a6 0xd0c0d786a0801b 0x44006809d0012 0xe2c10583e6801b) (w 0x198c69e86a10862 0xadc58f80cb101e 0x1c5c34a8101097e 0x1c5438187110e1e)) (q (w 0x444fa800d0012 0x1c5a006c0110396 0x16ac18884710006 0x79c150830d15a6) (w 0x1c2c350839901a6 0x27400487150df6 0x55c005857500b2 0xe0088001001a)))) (q (q (q (w 0x1d8438e801d0eb1 0x6bc0b4400d8002 0x1a4c1da840b06be 0x7c34582d30462) (w 0x45c2ad800d007a 0xad400187010012 0x1d6400880210dc6 0x1a82006c001004a)) (q (w 0x44004819f02c2 0x440e58003001a 0x960698962803b 0x565bc80090029) (w 0xff2017c003001a 0xa242bb812302d2 0x34c040837f01f2 0x120c64d8b7b006e))) (q (q (w 0x16b4006801d0aea 0xc008802f003e 0x74001802f0096 0x27400a400d801a) (w 0x4006800b0022 0x13433640038006 0x360ab828f0866 0x64001802d0e11)) (q (w 0x31411c844e8023 0x2de400180771a4e 0x240008700802b 0x1394341813a8033) (w 0x346c45e81f70662 0x2bfc3bd8193126a 0x441e3821d0c32 0x2438787070912))))) (w 0xc00c86970cb6 0x33 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,1695930),(4,16644522015),(5,12214255649),(6,139103322103841),(7,98967590600851),(8,15033909280),(9,127558852665479),(10,8523233532201093218419),(11,34458186244110725060755487),(12,9150643532928690053152),(16,123707273224246),(17,10469916705),(18,13892894865),(21,14161666199),(24,2066283055127843823630),(26,76169041795563252294844470),(29,1121496922798055538),(32,123705527377948),(34,2072825),(35,10551893424771143294983),(39,8633913996644155793547),(40,9731956871),(41,102816619053134),(43,9150639029878819053683),(47,1116996623853338792),(48,102814068252702),(49,13892927633),(51,113809252540446),(53,544755278406032920444406988938),(54,85767141728284),(56,136904701304985),(58,2877845207782632013830),(60,1135036313881780394),(61,1121498574078943347),(63,127007821783185),(64,13892706443),(65,13892919431),(66,12550758539),(68,932345738648887327),(72,9298172435226025754657),(79,15772115086),(82,2535583481918945429390590977761307),(83,16980353057),(85,34458186244099180054437910),(86,5682115147490138669098),(93,13873068562593222656030),(94,1153045214430691536),(100,114363102445710),(101,68726658138172),(105,13892722831),(109,14765605018),(110,129207784521915),(112,14094516378),(114,14765670554),(115,14094540954),(122,139103053250593),(123,1135035762783133774),(124,69822329100303200804716659),(126,123705595478091),(128,1134939545448742942),(129,12685107355),(130,14160543766),(131,1153045214162165920),(134,102816686727334),(140,111063224967282),(142,124256760520818),(143,1135043458022416499),(147,120960373448851),(150,12550815883),(151,256),(153,139103321661585),(155,120956816351346),(161,1053957775351300234),(162,13578434000146190319693),(165,1121520016233332893),(167,1288047087694594070),(168,1288047087694594062),(169,111064097464474),(170,139102315061402),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,16644833466),(191,1139539363685990515),(192,95117554827398),(193,99515601338502),(195,120960037904523),(196,8302025743848468324497),(198,76171477175660780352585842),(203,9335169517711894126649),(204,77379886544985939846078579),(206,11342766215),(210,120959836577949),(211,8634004052691502841971),(212,1121511768352768114),(213,15503515783),(214,1053955575052951699),(215,123708951314577),(216,995414828620832910),(217,126456052400296),(220,11342585991),(221,9187491977384999256209),(225,113813212414094),(228,111061010366579),(229,2040033),(230,16913465568),(231,1117021912754765944),(232,8670811987840976789619),(233,517972787932479526),(235,1121520013012082833),(236,13208927180763125571654),(237,1157554312287051915),(238,114861309148356938415562850),(239,9334894774494520754291),(241,563016481593188412),(242,139101778436253),(244,30226429389155004573974562),(246,1121530462734835865),(247,11476983951),(248,136351992373368),(250,11409866894),(251,15772000427),(252,1022419931227078791),(253,15503540393),(256,93469830946951),(257,12416532649),(260,100617260572807),(262,11342561415),(263,12550545547),(266,6863017558367844589683),(267,846779546565034118),(269,102816485367922),(272,102816619585650),(274,9482743470851661914226),(275,846779544820039794),(276,77380587498729549807632499),(277,1103484175300837491),(283,136904701657257),(284,8523323598695948230771),(285,129758144512187),(286,103916399558813),(288,1058472918575923314),(290,80274080784414),(293,75264635128894884081279129),(298,15503999111),(299,837770146273615987),(301,8670811972445465002098),(302,1040432129639604338),(303,8744810645413869043827),(312,14228750536),(316,15503532199),(317,138554237534395),(319,136353334771832),(320,1139513520599122034),(325,102815814008966),(329,127008761307271),(331,846779544618713202),(332,102814806450206),(333,1058470169796862119),(334,93469629620359),(348,74961886881397393060200478),(350,1072090530547072879362278940701),(355,1441281085924638752),(365,842266599142613106),(370,1013426478417936417),(371,123157516378135),(391,9731956875),(396,123709622419609),(399,127008157278374),(401,127007083249801),(405,66800678634040638034854036),(418,1695883),(432,563013182521401386),(433,113813010727054),(450,15503335559),(464,123159329751184),(470,14295916658),(473,14161174642),(484,16711385121),(492,1630371791766110250),(495,76171477238698530349047922),(496,1053957225595887754),(499,1153045214430175377),(510,1153045214162190496),(514,75263491412736369298186390),(515,123709152518301),(537,10201727009),(541,136903761952921),(551,98968060395688),(559,1392782),(562,140752589103249),(568,1013430876934635680),(572,75263048690874751508447377),(577,15705333875),(579,15705358563),(580,15436898419),(581,76473708738656327737770163),(587,123709890896079),(588,842273747646120104),(589,1139513521673158810),(600,103366643785875),(614,13624492171),(615,1116992767172804638),(621,58830449360938),(624,130305953980587),(629,136354475475033),(637,117112015798416),(640,138554371817644),(641,13208413755560050876495),(644,10470162465),(647,950359589014364275),(655,134705409581170),(656,134704335839346),(657,124808731189362),(659,134155586650226),(670,1157561460119470269),(673,139104933027954),(675,136905640812658),(682,77380587624860028939960435),(688,1153045214430691488),(690,98967590625448),(692,517972787932512298),(698,13893034119),(702,129205234262170),(711,77682818814024367364964466),(714,134705007009907),(717,9445872510601138765996),(721,432),(737,15033630753),(738,129205167120553),(740,3514655),(742,1117021357562339383),(744,9298276030114096889970),(746,139103322128538),(753,136354475720761),(754,3547423),(763,842271545871089778),(765,123708951339123),(768,93460636098586),(770,15101305032),(775,3547447),(776,1121498023584948377),(779,842273747042107549),(784,3547457),(791,1017928977057505394),(811,15033663521),(813,3481959),(814,116010826260627),(815,13893066891),(816,13208985775941289263134),(818,3481963),(820,139104597319868),(822,10470228001),(826,3449203),(828,1288059732145463322),(842,416),(843,424),(867,6899915544067912818842),(868,1153045210403676314),(874,842273746773524594),(879,66527366414392),(882,1360011),(890,1153045212215640221),(895,129208119345182),(898,9187320822454533054599),(908,1117019716349010086),(909,101167352135815),(911,819735405792378934),(917,123155101335686),(920,9298001285247925452954),(925,102816485187731),(935,136354945843335),(938,16711950543),(939,136351656902713),(954,93698650796005209822994463),(960,3689583020615439302662),(961,93700901614100696757846047),(964,77380587624860028940001395),(965,136904701427881),(966,1058470171474722986),(969,309521281802273096545536852000),(987,9335174021861613166706),(993,1121520564580032626),(999,842273196212314227),(1005,1269899),(1007,136354878718057),(1011,1441254696504721440),(1014,13892706439),(1016,428),(1018,17594266599438),(1019,413),(1023,123709286916303),(1026,139100771729565),(1032,828762947018973298),(1035,1098981675721973874),(1037,846779546565165170),(1038,30790016974870),(1040,1139547610090455154),(1045,134150553231474),(1051,842274297670320242),(1054,1121511768487010418),(1058,1139513522008596634),(1059,12415631392),(1069,905332938857848998),(1070,124257364500594),(1071,420),(1072,11807033199946923212832),(1073,139102114128026),(1076,138554170409069),(1080,1116992772810178592),(1085,100065961238662),(1088,3416445),(1089,1121520564311597170),(1092,824242854582894622),(1096,819734299166367770),(1098,1157548259671171130),(1099,17181712591),(1101,100617461899411),(1111,136355079921806),(1112,1053968771675218019),(1113,6936818044912748806259),(1119,842274297670213779),(1123,12550774955),(1124,1711436585058926652),(1128,102816753819802),(1129,17594266632214),(1140,1117005969499996217),(1145,15503843463),(1151,124257096065138),(1153,563016481593065532),(1159,623996740100554288130782445682),(1160,851249057170874475),(1161,1693419988129873945),(1162,66498484158208914712928410),(1163,15772115115),(1165,124255217016946),(1166,842273747041992818),(1167,138548935098401),(1173,9298275991626826653727),(1174,75262532168530987465097330),(1175,119310837670022),(1181,7600959387707767185522),(1187,12282290311),(1188,846779546565034098),(1190,1441220603993653277),(1198,9482639867718797721756),(1201,1360014),(1202,6899902032168378056819),(1210,12215058455),(1213,846779545558401138),(1215,842273746773524627),(1216,3514711),(1218,8523287577596651708530),(1219,8634112177563386052646),(1220,842273745229897842),(1229,1288059732145463310),(1250,15503655095),(1266,1121530463204606041),(1267,517973337956999210),(1269,70730646877534465519370282),(1270,828762946549137542),(1272,14020088512500852416604),(1273,127008761258150),(1274,2072801),(1275,1135043461982617789),(1280,12550750363),(1286,1139535512979595432),(1297,1121523315976560841),(1298,1044962122311344334),(1332,102816485294234),(1335,139100771664029),(1355,103366643761299),(1367,13873068562596041769076),(1380,13872514559911175979064),(1382,100063678767134),(1390,129207717437594),(1401,8634112154473641828406),(1402,1040455772562309254),(1407,13208985775941288771614),(1408,130307833036971),(1417,12618608887593540714578),(1419,51989713904173907562283144),(1449,1117021365884239977),(1453,123709823729818),(1460,9150404784419448447030),(1461,113648325319807451179450398),(1468,15503646887),(1474,15503646890),(1477,1153058407831904440),(1489,1139513522210095258),(1497,100065758928919),(1499,1396146674501730335),(1503,12282306727),(1511,1950125162796302374),(1541,126458938384589),(1549,123709823795354),(1550,113259563843727),(1554,1359887),(1570,1441218405239021600),(1577,100065222058007),(1578,11409776786),(1586,136351656124446),(1590,1058470169796780186),(1596,1008909131405549702),(1598,1540297598517370905),(1601,56630755057686),(1613,15503646862),(1624,842273747645841542),(1635,1540287703315791951),(1644,5503500310),(1646,30238717501466),(1652,4026990624),(1655,5903665253400881897533),(1673,1116978477548183583),(1675,129205167079578),(1677,1392806),(1689,1392655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c1c00c85030e21 0x196c004870f0e2a 0x440e580030d2e 0x22442328bb28033) (w 0x1b8c2d681170156 0x1c04010875d0012 0xc00087590e3a 0x23fc1228962803b)) (q (w 0x2bfc330819308f6 0x2434b865b0d42 0x640088003003a 0x2200cc0110396) (w 0x4400c870f0396 0x760e580108033 0x27d44e2826d0201 0x1c0438180190022))) (q (q (w 0x4600e80090002 0x27d438b82dd0571 0x4400487030e2a 0xa1400a401982fa) (w 0x2c12b888901f2 0x16ac08f40158002 0x54360812f1226 0x2438a82dd0dca)) (q (w 0x19ec000800b16f2 0x2400c86ff0fee 0x4da00ac17d0022 0x91415b88c90862) (w 0x8c4fa8c9b0e2e 0x4005870300ae 0x4434a88810e22 0x640be80150012)))) (q (q (q (w 0x762004c0090d42 0x1e8c17f8015861e 0x11e40fb878c8033 0x31c44d800f080a) (w 0x55c00c872b01da 0x196c14486570f1e 0x1ec24480030d2e 0x4005800904ae)) (q (w 0x320a00cc0110b86 0x12f406a822b13ca 0x128c1348265042a 0x1e940e9847d0326) (w 0xbfc2e182890032 0x1e8c34b865b0f1e 0x4400580090006 0x251c13440198002))) (q (q (w 0x54395401d81de 0x170c144801d0076 0x1cac441804e802b 0x121c2e18289003a) (w 0xbfc34b865b002a 0x2c00187a30f1e 0x6440880110002 0x4400585c30512)) (q (w 0x6ea00ac0090002 0x102c0f683e707a2 0x662d681d70cda 0x2c0048157002a) (w 0x9c200ac0010022 0xa2427d8b8b020e 0x10cc2d6814b0816 0x55c00186af0a12))))) (q (q (q (q (w 0x4008800b0012 0xc03880148007 0x4008800b0b86 0x55c00180190012) (w 0x4008800b0012 0x8a2001c2950003 0x178c16340098836 0x186c48b8a6f0cae)) (q (w 0xaba008c0010fee 0x73200ac2a90206 0x1fb40bd40118022 0xd0c22f811901ba) (w 0x6600089170cbe 0x245c244829b1a35 0x16ba00fc0010022 0x206c2e282210b1e))) (q (q (w 0x245c008801f025e 0x122400c40118002 0x66000834301ba 0x26000800912c9) (w 0x2a5c0608597024d 0x16a400a80010012 0x122411d827b09da 0x260008011122e)) (q (w 0x96c00ac0271a35 0x40ed8917013e 0x2409789171402 0x40c48e40098002) (w 0x11413d84891036 0x448b80110012 0x554270848a8013 0xb340f288050892)))) (q (q (q (w 0x7a2008c0010252 0x51425185330a62 0x1f7c4588aaf0dbe 0x1e8c3cf87290bc6) (w 0x19ec33587a50f52 0x1a5c332865b0fee 0xd843e9401f8012 0x173456440218f8a)) (q (w 0x1d9c3e587cd16a6 0x279a013c7f70cf6 0xd8a016c7a310d2 0x19e44cd811300de) (w 0x15a41b083310eda 0x1f3c2878142805f 0xde0008a69055e 0x7a01dc33106c5))) (q (q (w 0xec26c401f808a 0x1f1c4cd84f100de 0x168c2f2802f0eca 0x1c5a017c6970cca) (w 0xb43d2403b86c2 0x704004801f005b 0xf610c8000803f 0x2024c21b0001)) (q (w 0x245c000404b858a 0x13e2fb8000809b 0x202bc12b0001 0xa9c00040598252) (w 0x176092800080b7 0x2032c1210001 0xab400040718552 0x1de155800080e7)))))) (q (q (q (q (q (w 0x203dc2cd0001 0x884000407d855e 0x23646380008117 0x2042c0850001) (w 0xa8c000408f843e 0x25616580008127 0x204bc2c90001 0x22fc0004099854a)) (q (w 0x27646880008137 0x2051c62f0001 0x46400040a98daa 0x2be0fc80008157) (w 0x205bc2db0001 0x1f0c00040c58f6e 0x33e3e78000819b 0x2068c8170001))) (q (q (w 0x25fc00040d794de 0x37624c800081b3 0x206fc81b0001 0x20f400040e3906e) (w 0x3b60ed800081d7 0x2077cba30001 0x1cec00040f18962 0x3ee42e800081f3)) (q (w 0x207fca010001 0x31e40004101841e 0x41e1ef80008207 0x2084c90f0001) (w 0x61c0004115842e 0x4661138000822f 0x208dc7e70001 0x1cc4000411f92f6)))) (q (q (q (w 0x48e0d280008243 0x2092c91d0001 0x15f400041279166 0x4ae68b80008253) (w 0x2098cc6d0001 0x185c0004135835a 0x4e64968000826f 0x225209dc23d0001)) (q (w 0x2524000413d8006 0x27e04f8000827f 0x20a0c25f0001 0x4b4000405380a6) (w 0x5164028000825b 0xaf20a3ca0d0001 0x43400040038006 0x5263638000821b))) (q (q (w 0x20a5c9650001 0x77c000414d9312 0x186030800082b3 0x20aec9850001) (w 0x24ec000415f8dea 0x58e12d800082c3 0x20b2c27b0001 0x73c000416983ba)) (q (w 0x5be112800082db 0x20b8ca690001 0xa04000417383e2 0x61e145800082fb) (w 0x20c7c2970001 0x1dd40004191880e 0x66e14c8000832b 0x20cfc2410001))))) (q (q (q (q (w 0x1c1400041a19962 0x69624d80008347 0x20d6c1d10001 0x34cc4cd4001908a) (w 0x1aa44cd86a0836b 0x179422f806f01a6 0x1c9403a41b78b46 0x179433c875e80eb)) (q (w 0x6dc01b81130b46 0x6de38480d70cae 0x1d7a0ddc9750fe9 0x7c2d185e5036a) (w 0x6f403186a0837b 0x44c3004063803e 0x18c3848037037b 0x5a2031c009003e))) (q (q (w 0x1e8c3d5805908fa 0x6dc03187a50cae 0x1a5c3448665003e 0x168200fc0090fee) (w 0x218c0aa8b010a42 0x16403d81450892 0x178c00186ea80c7 0x168c03180038ebe)) (q (w 0x556004801f0e12 0x4760c3804f0239 0x6de3e583d90fa5 0x5da0aac1550399) (w 0x3342b280fb0106 0x7c004848702aa 0x1c22041c085011a 0x20c00885a30006)))) (q (q (q (w 0x29433c4003803e 0x1e7c394878f0f56 0x1d7c2f287090f46 0x20c00180118b46) (w 0x24c2cd4003803e 0x2962d485431042 0xc243808d0022 0xe00f80090106)) (q (w 0x1c7c008c7ed08bd 0x19e033845e8107 0x179403381b50105 0x2424380fb0b46) (w 0xe1a28003003e 0x1c2c38b87930e21 0x5c3c740678df6 0x1d7c38487a30e52))) (q (q (w 0x35a001c01f0006 0xc0e6802300c6 0x41200bc009003e 0x18417f814301d2) (w 0x1abc3d1878f00b2 0x2c00f80850046 0x5e00b80030012 0x3a40fe82751039)) (q (w 0x1abc02c806100fa 0x7c00b87a90046 0x6fa00bc0030016 0x54c0bb84cb033a) (w 0x199426c83310156 0x184401c84f10d2e 0x8c2e186af00b2 0x2142b280a50f56))))))) (q (q (q (q (q (q (w 0x3343d281c1011a 0x45c21d810e80c7 0x804218804f01e6 0x113c065828d0072) (w 0x1f405b82b1012e 0x16406b87ab00e6 0x18c01185c30d5e 0x55c3d28017019a)) (q (w 0x24243801f0006 0x9b401582628007 0xac41988ce901c2 0x261c03b84db0326) (w 0x15c3d287df1162 0x14c2ba81870342 0x5e04281c106de 0x1e8a00fc085034d))) (q (q (w 0x1a5c32d87a50a06 0xe9463e86ce8073 0x23fc05181770412 0x1fc44c080390116) (w 0x5c38487a90f1e 0x2140018009090e 0x1cac02b807c802f 0xe61a285750342)) (q (w 0x1bc02881510d41 0x18e0fa85a30bca 0x1e8c3c785030f49 0x20e34b865b0f52) (w 0x1cac663820909d5 0xe943f889810f46 0x22c47f80a3025a 0x5c01c808300a6)))) (q (q (q (w 0x5e0048003090e 0x20e1438bbf0219 0x23fc2b280ef0059 0x68c0c381a100ae) (w 0x121c0e0808d010a 0xc00b80830012 0x6844a38062805b 0xa72031c1130fb6)) (q (w 0x1cac051c6af128e 0x29603e812d00ae 0x2ae0d281690f55 0x2ac3ed80a30341) (w 0x1a2433280a501ba 0x1e9445887f70d2e 0x5c01680830012 0x5340fa40a38006))) (q (q (w 0x4b416a8181128e 0x31447f80df1106 0xb409b80a30116 0x2424380170106) (w 0x5140e640178006 0x70401c402d8cae 0x11f428180ad0f1e 0x1ea401681fd0116)) (q (w 0x196c32b80590f4a 0xc00b87a30d2e 0x740c340098012 0x20c14481370136) (w 0x5c2e186570012 0x2da428b40038006 0x1f2a004caf30eda 0x6e408f40178ad2))))) (q (q (q (q (w 0x195c357817d00f6 0x1f40088178803b 0x314c3fa4011816e 0xe607b89ea805b) (w 0x17602e80650305 0x7bc2b282830219 0x3c203dc083011a 0x1f12041c00f012a)) (q (w 0x25c2b24017802e 0x2daa045c1370096 0x1fdc017867b159a 0x225c2d580270042) (w 0xbe00c80030382 0x117c15880d310e1 0xbe0178171024e 0x240138c450041))) (q (q (w 0x19d403b82b113ea 0x217c1d280c10c36 0x1340c381430fee 0xc01780cf0382) (w 0x257428781908013 0x49c03e8131025e 0xc004803702e2 0x69a004c02f0912)) (q (w 0xbc067814b009a 0x322004c009000e 0xbe3ff8271060a 0x25621c83ad1835) (w 0x47460587ed005d 0xd1400c8011090e 0x4ba008c003012a 0x540b1401981da)))) (q (q (q (w 0x56026809f0032 0x6ca00cc0850239 0x36c21f895d030a 0x5c4097845f00aa) (w 0x1f405b8179005f 0x63c00a84870032 0x1a8202ac0030012 0x2604589409b805a)) (q (w 0x2f4051c7f107e2 0x10f45ad834b06b6 0x2960a183a50b56 0x2ae5ad83e10179) (w 0x1dc056c9f70a4d 0x140528487012a 0x1540018011002a 0x8342b240a58012))) (q (q (w 0x15404680a50092 0x14404d40098012 0x15400480a580de 0x24052845e8013) (w 0x65c16f400980aa 0xec388405590c2 0x186c02a403b8e1e 0x1bc04d40558fee)) (q (w 0x1bc069809a814b 0x2b604980ac8137 0x1d9a05ec3350f01 0xa01ac76b006a) (w 0x4cc4ba40c593ea 0x1aa2065c89111a6 0x14b405d40d78cf2 0x1fdc33d86690196)))))) (q (q (q (q (q (w 0x59c0198b168177 0x35c0a7805112ea 0x1c5c4a686da8067 0xce0198715159a) (w 0x168c2e486210176 0x23404c81870fe2 0x1f6c02c81130006 0x2407f800900ae)) (q (w 0x4a42d580788013 0xc24480ff025e 0x3fc00a4079809a 0x315200ac04d00f2) (w 0x1e6011806580ca 0x247c048802b0321 0x840ca81e28123 0x244403940bb8076))) (q (q (w 0x24405d81c104fe 0x302c01385a30c1e 0xc004800d0016 0x106c0c4400d802a) (w 0x19b42848319035e 0x340018c0b00b2 0x46008800d8012 0x44048c0590045)) (q (w 0xff2006c009001a 0x460ab819905ca 0x2ec01085030f8d 0x5fc0e080270072) (w 0x2c0ab8003006e 0x196c2d1860f0012 0x8600a800d0d2e 0x104284815b00c1)))) (q (q (q (w 0xc010802780b2 0x24541a540218012 0x11c201cc085015a 0xbc1a5835b0146) (w 0x16ac1d2803900e6 0x1b2421f81910246 0x121c0ab8003012a 0x8400a800d0046)) (q (w 0x6e42b2400d8012 0x32017c08d030e 0x72c00480210122 0x59400840098006) (w 0x158424b80a70872 0x362d6815707fa 0x57c006840b0cd9 0xa006c1570b5a))) (q (q (w 0x211c13140118396 0x22c0c88bbf0056 0x68408a82b10006 0x860048575068a) (w 0x10f42ea83af0aa9 0x226c0c340398b56 0x15d41a281a100fa 0x9f436c40418012)) (q (w 0xcc421880171206 0x10432e80e101ca 0xe4090809d19d2 0x2c040e081150562) (w 0x1f40c380031816 0x14c2ba83450342 0x54010800906de 0x2efc01580d8802f))))) (q (q (q (q (w 0xec044808b0322 0x2c043aa8039002e 0x1f40e081871816 0xc1a281150342) (w 0xdbc0298575002a 0x82420840178012 0x1e2417680930032 0x13841a583c50b3e)) (q (w 0x16ac21e8b5b0156 0x50c24380090006 0x5241354019810a 0x61c0d081350cba) (w 0x2140a1808d0012 0x41a010c017002a 0x640108007034e 0x5c2438009010a))) (q (q (w 0x13340d34019802a 0x49403e808f0392 0x2400a80170032 0x35413540178022) (w 0x61c4a3802711a6 0x16c089800300ae 0x704062803b002e 0x42200cc0150012)) (q (w 0x31400c81071236 0x21400a84870012 0x1c6c4f64015802e 0x1c415882df04da) (w 0x242d18621002a 0x9c00b87db00ae 0x18a00cc0170006 0x2400c8017002a)))) (q (q (q (w 0x4400b8003004e 0x2613c89628007 0x3bc01a8c45036d 0xd8c19880090aca) (w 0x1a5c31086650136 0xc04681c10b46 0x2603b82b10256 0x1ea40a281e30f55)) (q (w 0xac400487a50cae 0x1c5a004c12b00ee 0x6da008c71103c6 0x19941b182750662) (w 0xd434b809b19d2 0xe409580770562 0x2409585fb0282 0x1fc03540158382))) (q (q (w 0x10fc0c883af016a 0x56c03640178006 0xdbc2fd80170336 0x2400a808502ae) (w 0x32445784b68013 0x61c0d583090fda 0x4ac00184830012 0x9e404d89628013)) (q (w 0x5bc03b85af028e 0x742d74015825e 0x56001812f002a 0x27d404a83b30319) (w 0x1dc4798187002a 0x7c004c0030012 0x178c67440158256 0x2f200bc0770562)))))))) (q (q (q (q (q (q (w 0x1ee439c81b7008e 0x311447485cd04de 0x133c02a803519d2 0x1fc42e481c10562) (w 0x1a5c33285a30c42 0x5c050812b0012 0x27c200bc077002a 0x43d581e319de)) (q (w 0x170c32b87a9018e 0x660ab812b0f4a 0x3d433683e70a11 0x2bd200ec5ab0002) (w 0x4413a8bb70326 0x344a008c4830006 0x4438a81b701fa 0x704158801d0256))) (q (q (w 0x1a5c33285a30c1e 0x5c005801900ee 0x1fdc3448015000e 0xe14438400b8012) (w 0x561d981428023 0x4ac0428011030e 0x2c00180770562 0x5a435b40118012)) (q (w 0x5401740178d7a 0x1fdc3448085002e 0x11ec09586970cca 0x8c02580010ba2) (w 0x24005801100ee 0xa4c0c3400180fa 0x2602684830006 0x168c30787830ebd)))) (q (q (q (w 0x1814072400b8e12 0x304026848313e6 0xf42b282790016 0x40fe8009011a) (w 0x1d3c0c340098006 0x13424180030017 0x159413c8af48023 0xc0088007007a)) (q (w 0x240268483011a 0x148c0a140098002 0x2402788f30e9e 0x4001804d010a) (w 0xc0fd80828013 0x46004814b02e2 0x240c3b680310e2d 0x10c4235832b0eae))) (q (q (w 0x4bc2d78add01ca 0x5b402f8d1b0326 0x4a4158809f00de 0x2e405981710a1e) (w 0x400480110296 0x46004800303f6 0x5e0ac8171089d 0xac40b98c450069)) (q (w 0x400b807308be 0x442d186210012 0x46004800303f6 0x3c06980970a11) (w 0x1cc0b8845f0296 0x7600480110033 0x25c00fc92b00c1 0x117c0a5800f183a))))) (q (q (q (q (w 0x5c00e807302e2 0x7ec00880090002 0x1aa2007c0090006 0x40fe85a3179e) (w 0x117c080819302e6 0xc68d81ab02ea 0x60078009016e 0x2a004c1fb089d)) (q (w 0x4241800300ae 0x3374384400b809a 0x408989f50ebe 0x61c01985ae801f) (w 0x214046805900ae 0x1724089800f025e 0x42d186210fe2 0x3c0488000801f))) (q (q (w 0x319408d400b8016 0x18840058001037a 0x4cc00f400f8b46 0x19432b866d0a12) (w 0x46007800b0002 0x440008079001d 0x1c644e240018016 0x13468d400b96f2)) (q (w 0x40058b790906 0x14f4415400b8006 0x5340b0817705de 0x2742b2896302ba) (w 0x38c054812f027e 0x2de4046805306de 0x5344b1400f810a 0x214007825d02ee)))) (q (q (q (w 0x45bc800b170a 0x4f406140018006 0x7bc0e18271075e 0x1dc12385ad0976) (w 0x23411b8565007a 0x120c00180011446 0xebc072400b809a 0xcec2bf82710362)) (q (w 0x258c1b184af06fa 0x4440dd400f8006 0xfc0b586a10ae6 0x1bc0f780d3096a) (w 0x27407c85ad001e 0xf403b8249048e 0x23411b8565030e 0x2c00180011446))) (q (q (w 0x1342418187025e 0x3e4cd875e8017 0x21a403a83750a19 0x3364469801b0086) (w 0x1fc42e4800f05ce 0x12f438487f70cd6 0x3c512857e801f 0x2840428143074a)) (q (w 0x92404e85ad01de 0x61c01e812f00ee 0x424182370aca 0x134005808d0006) (w 0x120c12a80028017 0x3e432b400f809a 0x120c11b8565001a 0x40468003009a)))))) (q (q (q (q (q (w 0x2e00781870016 0x120c02b8255030d 0x2e001800b009a 0x12b41e688470afd) (w 0x113c09d823908b2 0x50c043816503f6 0x39407385950136 0x117c2d6850f0562)) (q (w 0x5c403e80cf00e6 0xc0008045025e 0x60416a400d8016 0x16402b87db024e) (w 0x2c000800f808a 0x1f6c0c14011801a 0x34008801780ae 0x3e00b800e801b))) (q (q (w 0x22008c1ab1a35 0x4bc2d68657035a 0x6401b40098256 0x34004800303f6) (w 0xc000800b0022 0x40058011001e 0x2c0b880098006 0x3c02e83c8801f)) (q (w 0x2c008800d0012 0xb2004c0030002 0x156c005c067184a 0x9e402280250562) (w 0xc004819f0002 0x67c0c3818f002a 0x2342b280850012 0xac4005400d8006)))) (q (q (q (w 0x50c2ad852300ee 0x9e400683090372 0x2142b282370f16 0x67c0008045011a) (w 0x15fa005c0030012 0x1324101851f125e 0x1cc09d82370f16 0x117c03e804f0102)) (q (w 0xc3c357400d8006 0x1f400081cb009e 0x44004800b08be 0x234a005c0030016) (w 0x15ac350810b12ea 0x2c4068816b0352 0x61c08c887b017e 0x72c0978013004a))) (q (q (w 0x132413c80990226 0xc000800900b6 0x6a442d830a801f 0x1e2c02d8187017e) (w 0x3c00182790002 0xa4057400f8012 0x159411b878b001e 0x2c0018001011a)) (q (w 0x4604b8118801f 0x2e00780ff0015 0x159426b847b046d 0xc00680110382) (w 0x14401781f4801b 0x1e00180070356 0x199400381030019 0x1e943d584f10d2e))))) (q (q (q (w 0x11400580230d5e 0x240cf80010396 0xecc0bd40078006 0x3340b8808501d6) (w 0x2e0048001000e 0x2c05783850149 0x1c066800302e2 0x4e2005c0090002)) (q (w 0x164005400d8fb6 0xc8c18f832e801f 0xdb413884c7060e 0x10641c283a100d2) (w 0x23cc00783ad0846 0x2c00680050356 0x62c28080eb0396 0x67c0008045000e))) (q (w 0x92a002c0030012 0x1401185c30096 0x72c00380490a8e 0x346a002c0010012) (w 0x145bc896300f6 0x30002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h24 h31 h32 h43 h48 h55 h56 h59 h61 h79 h95 h97 h107 h109 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1239,Z2261,Z3553⟩,⟨Z342,Z1423,Z2512,Z3861⟩,⟨Z606,(R u43 Z1764 43),(R Z2801 u120 120),(R Z3964 u79 79)⟩,⟨(R u82 Z902 82),Z1997,(R Z3122 u123 123),(R Z4085 u48 48)⟩⟩,⟨⟨(R u65 Z117 65),Z1274,(R u109 Z2317 109),Z3619⟩,⟨Z406,(R (R Z1471 u31 31) u61 61),Z2597,(R (R Z3897 u8 8) u79 79)⟩,⟨Z650,(R u98 Z1828 98),Z2948,Z3985⟩,⟨Z951,(R Z2061 u120 120),(R Z3228 u125 125),(R Z4134 u48 48)⟩⟩,⟨⟨Z194,(R u82 Z1325 82),(R u109 Z2361 109),Z3724⟩,⟨(R u65 Z452 65),(R u32 Z1516 32),(R u56 Z2653 56),(R Z3919 u79 79)⟩,⟨Z721,(R u109 Z1887 109),Z2991,(R Z4017 u23 23)⟩,⟨Z1023,(R u34 Z2131 34),Z3328,Z4153⟩⟩,⟨⟨Z276,Z1381,(R u63 Z2402 63),Z3801⟩,⟨(R u43 Z525 43),(R u34 (R u1 Z1663 1) 34),Z2736,(R Z3943 u23 23)⟩,⟨Z814,(R u98 Z1938 98),Z3091,Z4042⟩,⟨Z1074,(R u43 Z2177 43),Z3463,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1251,Z2267,Z3574⟩,⟨(R Z352 u79 79),Z1430,(R Z2538 u97 97),Z3873⟩,⟨Z613,Z1791,(R u56 (R u24 Z2875 24) 56),(R (R Z3972 u48 48) u79 79)⟩,⟨(R u82 Z909 82),(R Z2010 u119 119),(R (R Z3200 u61 61) u64 64),Z4097⟩⟩,⟨⟨(R u65 Z127 65),Z1285,(R (R u109 Z2325 109) u125 125),Z3639⟩,⟨(R u1 Z423 1),(R (R Z1495 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),(R Z3901 u8 8)⟩,⟨(R u109 Z654 109),(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),(R Z3999 u48 48)⟩,⟨Z961,(R u43 Z2080 43),(R u127 Z3291 127),(R Z4139 u48 48)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),(R u109 Z2365 109),Z3756⟩,⟨Z488,Z1534,Z2682,Z3923⟩,⟨Z726,(R u109 Z1898 109),Z2997,(R (R Z4025 u23 23) u48 48)⟩,⟨Z1051,(R u98 Z2151 98),Z3337,Z4159⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1392 u95 95) u123 123),Z2473,Z3823⟩,⟨(R u43 Z531 43),(R u34 Z1719 34),(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1948 98),(R (R Z3096 u59 59) u64 64),Z4047⟩,⟨(R u82 Z1120 82),(R (R u43 Z2191 43) u59 59),Z3489,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1260,(R Z2273 u107 107),Z3582⟩,⟨Z386,(R Z1442 u96 96),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z617,Z1799,Z2920,(R Z3976 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2039,Z3220,Z4106⟩⟩,⟨⟨(R (R (R Z164 u2 2) u8 8) u20 20),(R u18 Z1293 18),Z2329,Z3680⟩,⟨(R u65 Z437 65),Z1500,Z2636,(R Z3910 u8 8)⟩,⟨Z671,Z1852,Z2968,Z4006⟩,⟨Z966,Z2100,Z3317,Z4143⟩⟩,⟨⟨(R u65 Z231 65),Z1344,Z2370,Z3773⟩,⟨(R Z509 u66 66),Z1546,(R Z2699 u120 120),Z3934⟩,⟨(R Z748 u31 31),(R u34 Z1910 34),Z3004,(R Z4029 u23 23)⟩,⟨Z1058,(R u98 Z2160 98),Z3385,Z4166⟩⟩,⟨⟨Z315,Z1398,Z2483,Z3833⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1737 98),(R u56 Z2755 56),Z3955⟩,⟨(R u18 (R u1 Z838 1) 18),Z1959,Z3112,(R Z4056 u48 48)⟩,⟨(R (R Z1176 u88 88) u95 95),Z2223,Z3496,(R (R Z1176 u88 88) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1267,(R u109 Z2309 109),Z3613⟩,⟨(R Z402 u88 88),Z1455,(R u98 (R u82 Z2583 82) 98),Z3885⟩,⟨Z630,(R u34 Z1810 34),(R (R Z2934 u59 59) u61 61),(R Z3981 u23 23)⟩,⟨(R (R Z940 u20 20) u23 23),Z2046,(R Z3224 u125 125),Z4111⟩⟩,⟨⟨Z184,(R u82 Z1316 82),(R u109 Z2356 109),Z3706⟩,⟨(R u65 Z446 65),Z1507,(R (R Z2645 u119 119) u123 123),(R Z3915 u8 8)⟩,⟨Z715,(R Z1877 u45 45),Z2977,Z4013⟩,⟨(R u82 Z1010 82),(R u34 Z2119 34),Z3323,Z4149⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1367 u31 31) u59 59),Z2381,Z3787⟩,⟨Z518,(R u32 Z1618 32),(R (R Z2724 u55 55) u61 61),Z3939⟩,⟨Z778,(R u34 Z1922 34),Z3017,Z4034⟩,⟨Z1065,(R u43 Z2171 43),Z3439,Z1065⟩⟩,⟨⟨Z330,(R u32 Z1406 32),Z2487,Z3854⟩,⟨Z588,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2788,Z3960⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1983 u55 55),(R Z3118 u123 123),Z4060⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u43 Z2232 43),Z3505,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1242,Z2262,Z3559⟩,⟨Z345,Z1424,Z2513,Z3862⟩,⟨Z608,Z1778,(R Z2802 u120 120),(R Z3965 u79 79)⟩,⟨(R u82 Z903 82),(R Z2005 u119 119),Z3177,Z4088⟩⟩,⟨⟨(R u65 Z118 65),Z1277,(R u109 Z2320 109),Z3620⟩,⟨(R u1 Z411 1),Z1478,(R (R Z2615 u55 55) u59 59),(R Z3898 u8 8)⟩,⟨(R u109 Z651 109),(R u98 Z1829 98),Z2958,Z3986⟩,⟨Z952,(R Z2062 u120 120),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4135 u48 48)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1328 82),(R u109 Z2362 109),Z3745⟩,⟨Z455,Z1519,(R u56 Z2664 56),Z3920⟩,⟨Z722,(R u109 Z1892 109),Z2992,(R Z4018 u23 23)⟩,⟨Z1043,(R u34 Z2134 34),Z3331,Z4155⟩⟩,⟨⟨Z287,(R Z1388 u95 95),(R u127 (R u109 Z2411 109) 127),Z3803⟩,⟨(R u43 Z528 43),(R u34 (R u1 Z1666 1) 34),Z2745,Z3944⟩,⟨Z816,(R u98 Z1942 98),(R (R Z3092 u59 59) u64 64),Z4043⟩,⟨(R u82 Z1107 82),(R u43 Z2181 43),Z3465,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1254,Z2268,Z3575⟩,⟨Z380,Z1436,(R Z2539 u97 97),Z3874⟩,⟨Z614,(R (R Z1794 u97 97) u107 107),(R u56 (R u24 Z2878 24) 56),(R Z3973 u79 79)⟩,⟨(R u82 Z910 82),Z2011,(R (R Z3201 u61 61) u64 64),Z4099⟩⟩,⟨⟨(R u65 Z128 65),Z1286,(R (R u109 Z2326 109) u125 125),Z3641⟩,⟨(R u1 Z424 1),(R (R Z1496 u95 95) u125 125),Z2623,(R Z3902 u8 8)⟩,⟨(R u109 Z663 109),(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125),(R Z4000 u48 48)⟩,⟨Z962,(R Z2089 u45 45),(R u127 Z3293 127),(R Z4140 u48 48)⟩⟩,⟨⟨(R u1 Z212 1),Z1337,Z2367,Z3763⟩,⟨Z489,Z1535,Z2693,Z3924⟩,⟨Z729,(R Z1901 u97 97),Z2998,(R Z4026 u23 23)⟩,⟨Z1052,(R u98 Z2152 98),Z3339,Z4160⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1393 u95 95) u123 123),Z2477,Z3826⟩,⟨(R u43 Z532 43),(R u34 (R Z1729 u2 2) 34),(R Z2751 u125 125),(R Z3952 u48 48)⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1950 98),Z3109,Z4048⟩,⟨(R u82 Z1121 82),(R (R u43 Z2193 43) u59 59),Z3491,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨Z88,Z1262,(R u109 Z2303 109),Z3589⟩,⟨Z392,(R Z1446 u96 96),(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨Z618,(R u34 Z1800 34),Z2921,(R Z3978 u79 79)⟩,⟨Z917,Z2041,Z3221,Z4107⟩⟩,⟨⟨Z172,(R u18 Z1299 18),Z2348,Z3683⟩,⟨(R u65 Z440 65),(R u32 Z1501 32),(R (R Z2641 u119 119) u123 123),(R Z3911 u8 8)⟩,⟨Z675,Z1855,Z2969,Z4007⟩,⟨Z967,(R u109 Z2109 109),Z3318,Z4144⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1363 u31 31) u59 59),Z2371,Z3774⟩,⟨(R Z510 u66 66),(R Z1548 u96 96),Z2700,Z3935⟩,⟨(R Z749 u31 31),(R u34 Z1911 34),Z3013,(R Z4031 u23 23)⟩,⟨Z1059,(R u98 Z2161 98),Z3417,Z4167⟩⟩,⟨⟨Z318,(R u32 Z1400 32),Z2484,Z3835⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1739 98),(R u56 Z2756 56),Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),Z1962,Z3114,Z4057⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u43 Z2226 43),Z3498,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1268,(R u109 Z2311 109),Z3614⟩,⟨(R Z403 u88 88),Z1464,(R u98 (R u82 Z2586 82) 98),Z3886⟩,⟨Z632,(R u34 Z1813 34),(R (R Z2935 u59 59) u61 61),(R Z3982 u23 23)⟩,⟨Z948,Z2052,(R Z3225 u125 125),Z4112⟩⟩,⟨⟨Z185,(R u82 Z1319 82),(R u109 Z2357 109),Z3716⟩,⟨(R u65 Z447 65),Z1510,(R (R Z2646 u119 119) u123 123),(R Z3916 u8 8)⟩,⟨Z718,(R u109 Z1880 109),Z2978,Z4014⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),Z3324,Z4150⟩⟩,⟨⟨(R u65 Z239 65),Z1369,Z2382,Z3789⟩,⟨(R u43 Z519 43),(R u32 (R u24 Z1620 24) 32),(R (R Z2726 u55 55) u61 61),(R Z3940 u79 79)⟩,⟨(R u32 Z780 32),(R u98 Z1932 98),Z3071,Z4036⟩,⟨Z1069,(R u43 Z2172 43),Z3445,Z1069⟩⟩,⟨⟨Z332,(R u32 Z1407 32),Z2488,Z3858⟩,⟨Z590,Z1746,Z2789,(R Z3961 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1984 u55 55),(R Z3119 u123 123),Z4062⟩,⟨(R (R Z1181 u95 95) u119 119),(R u43 Z2233 43),Z3517,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,Z2265,Z3560⟩,⟨(R Z347 u79 79),Z1428,Z2525,Z3866⟩,⟨Z611,Z1779,(R Z2805 u120 120),(R Z3967 u79 79)⟩,⟨(R u82 Z906 82),(R Z2008 u119 119),(R (R Z3198 u61 61) u64 64),Z4091⟩⟩,⟨⟨(R u65 Z125 65),Z1280,(R (R u109 Z2323 109) u125 125),Z3632⟩,⟨(R u1 Z417 1),Z1481,(R (R Z2616 u55 55) u59 59),(R Z3899 u8 8)⟩,⟨Z652,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125),Z3993⟩,⟨Z953,Z2064,(R u127 Z3251 127),(R Z4136 u48 48)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1329 82),(R u109 Z2363 109),Z3747⟩,⟨(R Z484 u2 2),Z1532,(R Z2671 u20 20),Z3921⟩,⟨Z723,(R u109 Z1893 109),Z2994,(R Z4020 u23 23)⟩,⟨(R (R Z1044 u22 22) u23 23),(R u98 Z2145 98),Z3333,Z4156⟩⟩,⟨⟨Z288,(R (R Z1389 u95 95) u123 123),(R u127 Z2416 127),Z3806⟩,⟨Z529,(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨Z818,(R u98 Z1943 98),(R (R Z3093 u59 59) u64 64),Z4044⟩,⟨(R u82 Z1109 82),(R u43 Z2183 43),Z3467,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1256,Z2269,Z3578⟩,⟨Z383,Z1440,Z2541,Z3875⟩,⟨Z615,(R (R Z1796 u97 97) u107 107),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3974 u79 79)⟩,⟨(R u82 Z912 82),(R u56 Z2014 56),Z3215,Z4101⟩⟩,⟨⟨(R u65 Z129 65),Z1288,(R (R u109 Z2327 109) u125 125),Z3665⟩,⟨(R u1 Z426 1),(R (R Z1497 u95 95) u125 125),Z2624,(R Z3906 u8 8)⟩,⟨(R u109 Z664 109),(R u98 Z1841 98),Z2965,Z4002⟩,⟨Z963,(R u109 Z2096 109),(R u127 Z3296 127),Z4141⟩⟩,⟨⟨(R u1 Z213 1),Z1341,Z2368,Z3765⟩,⟨Z497,Z1536,(R Z2695 u120 120),Z3928⟩,⟨Z735,Z1905,Z3001,(R Z4027 u23 23)⟩,⟨Z1053,(R u98 Z2154 98),Z3341,Z4161⟩⟩,⟨⟨(R Z298 u66 66),Z1394,Z2478,Z3829⟩,⟨Z541,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,Z3110,Z4049⟩,⟨(R Z1126 u88 88),(R (R u43 Z2195 43) u59 59),Z3493,(R Z1126 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1264,(R u109 Z2304 109),Z3591⟩,⟨(R Z400 u88 88),Z1447,(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨Z619,(R u34 Z1801 34),Z2922,(R Z3979 u79 79)⟩,⟨Z937,Z2042,Z3222,Z4108⟩⟩,⟨⟨Z175,(R u18 Z1303 18),Z2349,Z3684⟩,⟨(R u65 Z441 65),(R u32 Z1503 32),(R (R Z2642 u119 119) u123 123),(R Z3912 u8 8)⟩,⟨Z703,Z1868,Z2971,Z4011⟩,⟨(R u82 Z998 82),(R (R Z2114 u97 97) u107 107),Z3319,Z4147⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1364 u31 31) u59 59),Z2374,Z3784⟩,⟨Z512,(R Z1552 u96 96),(R (R Z2721 u55 55) u61 61),Z3937⟩,⟨(R Z750 u31 31),(R u34 Z1916 34),Z3015,(R Z4032 u23 23)⟩,⟨Z1063,(R u98 Z2163 98),Z3432,Z1063⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R u32 Z1401 32),Z2485,Z3837⟩,⟨Z572,(R u98 Z1740 98),(R u56 Z2767 56),Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),Z1965,Z3115,Z4058⟩,⟨(R (R Z1178 u88 88) u119 119),(R u43 Z2227 43),Z3500,(R (R Z1178 u88 88) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1271,(R u109 Z2313 109),Z3615⟩,⟨(R Z404 u88 88),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),(R Z3895 u8 8)⟩,⟨(R Z640 u45 45),(R u98 Z1826 98),(R (R Z2938 u59 59) u61 61),Z3983⟩,⟨Z949,Z2055,(R Z3226 u125 125),Z4113⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1322 82),(R u109 Z2358 109),Z3719⟩,⟨(R u65 Z449 65),(R u32 Z1512 32),Z2647,(R Z3917 u8 8)⟩,⟨Z719,Z1881,Z2989,Z4015⟩,⟨(R u82 Z1012 82),(R u34 Z2125 34),Z3325,Z4151⟩⟩,⟨⟨Z244,Z1370,(R u63 (R u43 Z2399 43) 63),Z3791⟩,⟨(R u43 Z522 43),(R u32 (R u24 Z1623 24) 32),Z2732,Z3941⟩,⟨(R u32 Z783 32),(R u98 Z1936 98),Z3086,Z4038⟩,⟨Z1070,(R u43 Z2174 43),Z3446,Z1070⟩⟩,⟨⟨Z333,(R u32 Z1413 32),Z2499,Z3859⟩,⟨Z594,(R u43 Z1751 43),Z2799,(R Z3962 u79 79)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z1985,(R Z3120 u123 123),Z4063⟩,⟨Z1235,Z2239,Z3521,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,Z2266,Z3572⟩,⟨(R Z348 u79 79),Z1429,(R Z2537 u97 97),Z3868⟩,⟨Z612,Z1782,(R u56 (R u24 Z2872 24) 56),(R Z3969 u79 79)⟩,⟨(R u82 Z907 82),(R Z2009 u119 119),(R (R Z3199 u61 61) u64 64),Z4093⟩⟩,⟨⟨(R u65 Z126 65),Z1282,(R u109 Z2324 109),Z3635⟩,⟨(R u1 Z420 1),Z1490,(R (R Z2619 u55 55) u59 59),(R (R Z3900 u8 8) u23 23)⟩,⟨(R u109 Z653 109),(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),Z3994⟩,⟨Z960,(R u43 Z2067 43),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R Z4138 u48 48)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1331 82),(R u109 Z2364 109),Z3749⟩,⟨Z486,Z1533,Z2681,(R Z3922 u23 23)⟩,⟨Z725,Z1894,Z2995,(R Z4022 u23 23)⟩,⟨(R (R Z1046 u22 22) u23 23),(R u98 Z2148 98),Z3335,Z4157⟩⟩,⟨⟨Z289,(R (R Z1390 u95 95) u123 123),(R u127 (R u109 Z2422 109) 127),Z3809⟩,⟨(R u43 Z530 43),(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),Z3947⟩,⟨Z821,(R u98 Z1944 98),(R (R Z3094 u59 59) u64 64),Z4045⟩,⟨(R u82 Z1119 82),(R u43 Z2185 43),Z3488,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1259,(R Z2271 u107 107),Z3579⟩,⟨Z384,(R Z1441 u96 96),(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨Z616,(R (R Z1798 u97 97) u107 107),Z2912,(R Z3975 u79 79)⟩,⟨(R u82 Z914 82),(R u56 Z2017 56),Z3216,(R Z4105 u48 48)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1290 18),(R (R u109 Z2328 109) u125 125),Z3670⟩,⟨(R u65 Z434 65),(R (R Z1499 u95 95) u125 125),Z2630,(R (R Z3909 u8 8) u48 48)⟩,⟨(R Z665 u79 79),Z1850,Z2966,Z4005⟩,⟨Z964,(R u109 Z2097 109),(R (R Z3316 u96 96) u120 120),Z4142⟩⟩,⟨⟨(R u65 Z227 65),Z1343,Z2369,Z3769⟩,⟨Z498,Z1545,(R Z2696 u120 120),(R Z3931 u48 48)⟩,⟨(R Z747 u31 31),(R u34 Z1906 34),Z3003,(R Z4028 u23 23)⟩,⟨Z1057,(R u98 Z2157 98),Z3352,Z4165⟩⟩,⟨⟨Z300,(R u32 Z1395 32),Z2482,Z3830⟩,⟨Z546,(R u98 Z1736 98),Z2753,Z3954⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,Z3111,Z4053⟩,⟨Z1167,(R (R u43 Z2196 43) u59 59),Z3495,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1265,(R u109 Z2307 109),Z3596⟩,⟨Z401,Z1453,(R u98 (R u82 Z2577 82) 98),Z3884⟩,⟨Z621,(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),(R Z3980 u79 79)⟩,⟨(R (R Z938 u20 20) u23 23),Z2044,Z3223,Z4109⟩⟩,⟨⟨Z176,(R u18 Z1305 18),(R (R Z2351 u45 45) u48 48),Z3686⟩,⟨(R u65 Z443 65),(R u32 Z1504 32),(R Z2643 u119 119),(R Z3913 u8 8)⟩,⟨Z704,(R Z1874 u45 45),Z2972,Z4012⟩,⟨(R u82 Z1000 82),Z2117,Z3321,Z4148⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1366 u31 31) u59 59),Z2375,Z3786⟩,⟨Z513,(R u32 (R u24 Z1617 24) 32),(R (R Z2722 u55 55) u61 61),Z3938⟩,⟨Z777,(R u34 Z1917 34),Z3016,(R Z4033 u23 23)⟩,⟨Z1064,Z2166,Z3437,Z1064⟩⟩,⟨⟨Z329,Z1404,Z2486,Z3849⟩,⟨Z587,(R u98 Z1742 98),Z2787,Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1979 u55 55),Z3117,Z4059⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u43 Z2231 43),Z3501,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1273,(R u109 Z2315 109),Z3616⟩,⟨(R Z405 u88 88),(R (R Z1470 u31 31) u61 61),Z2594,(R Z3896 u8 8)⟩,⟨(R Z643 u45 45),(R u98 Z1827 98),Z2947,Z3984⟩,⟨Z950,(R Z2060 u120 120),(R Z3227 u125 125),(R Z4133 u48 48)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1323 82),(R u109 Z2359 109),Z3722⟩,⟨(R u65 Z450 65),(R u32 Z1513 32),(R u56 Z2652 56),Z3918⟩,⟨Z720,(R u109 Z1886 109),Z2990,Z4016⟩,⟨(R Z1021 u88 88),(R u34 Z2128 34),Z3327,Z4152⟩⟩,⟨⟨Z275,Z1375,(R u63 (R u43 Z2401 43) 63),Z3800⟩,⟨Z524,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2733,Z3942⟩,⟨(R u32 Z789 32),(R u98 Z1937 98),Z3087,(R Z4041 u48 48)⟩,⟨Z1072,(R u43 Z2175 43),Z3460,Z1072⟩⟩,⟨⟨Z336,(R Z1418 u20 20),Z2511,Z3860⟩,⟨Z603,(R u43 Z1763 43),(R Z2800 u120 120),(R (R Z3963 u23 23) u79 79)⟩,⟨(R u82 Z901 82),Z1991,(R Z3121 u123 123),Z4064⟩,⟨Z1236,Z2243,Z3524,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
