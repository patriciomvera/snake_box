import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2541410 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128655343566906) (lf 141838208024582) (lf 141838208024582)) (lf 25841409253391) (lf 133605092909203) (lf 13724936103172250435636)) (node (lf 783705509597364358) (lf 102816485367955) (lf 121510733439131) (lf 3482023)) (node (lf 6107144219) (lf 136902151184553) (lf 1612345848116068390) (lf 3547567)) (node (lf 127005875364007) (lf 14027399367) (lf 139104396091627) (lf 3473785))) (node (node (node (lf 13355835527) (lf 1884262) (lf 13355835527) (lf 13355835527)) (lf 35737416622125) (lf 14295916693) (lf 66528306077753)) (node (lf 3422740499) (lf 7852204085) (lf 16980353243) (lf 3408159)) (node (lf 837755303000948874) (lf 12550815898) (lf 66527500754985) (lf 3424599)) (node (lf 11342766217) (lf 120410282221707) (lf 16040943847) (lf 3539327))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 106114751783085) (lf 119311441748119) (lf 68727329366077)) (node (lf 1946329107) (lf 101717107957927) (lf 778327) (lf 3244331)) (node (lf 157231907782670) (lf 95509714830349899919687724) (lf 1117020816129196200) (lf 3539303)) (node (lf 10994736874783114616842) (lf 15906513101) (lf 132507057856689) (lf 100066027552796))) (node (node (node (lf 95117487743115) (lf 138554706460786) (lf 95117487743115) (lf 95117487743115)) (lf 8855301943827497320616) (lf 136903762043093) (lf 1949918)) (node (lf 5838921751) (lf 66524816023607) (lf 122060556337312) (lf 3473719)) (node (lf 12081004712) (lf 14228750536) (lf 131407411765419) (lf 3441009)) (node (lf 3288703019) (lf 16174948497) (lf 134706483716275) (lf 136351119769646)))) (node (node (node (node (lf 9799024774) (lf 138550948364346) (lf 9799024774) (lf 9799024774)) (lf 1360112928808026126) (lf 1089988771796639890) (lf 139104664576213)) (node (lf 95667109314694) (lf 133603213631667) (lf 999920078253867210) (lf 3244303)) (node (lf 3959644179) (lf 1531963) (lf 131407277777063) (lf 3293509)) (node (lf 1035927981531660455) (lf 14564335817) (lf 139104127639725) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 2031736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688745) (lf 16443482325) (lf 13872528070709319761976)) (node (lf 5570453523) (lf 16443154611) (lf 139103053766813) (lf 3522847)) (node (lf 981886983751221386) (lf 35738222026805) (lf 13282196226605859799080) (lf 3391835)) (node (lf 12416524425) (lf 128656552321162) (lf 1974385) (lf 100065222246416))) (node (node (node (lf 11476770955) (lf 131956831289446) (lf 11476770955) (lf 11476770955)) (lf 132503030849705) (lf 999917878962176198) (lf 14020102025498824769596)) (node (lf 117110136348821) (lf 828762948696850582) (lf 14967087321) (lf 3408175)) (node (lf 157236471185422) (lf 1441222253865304112) (lf 58830516477995) (lf 3342697)) (node (lf 129204361732267) (lf 15906480269) (lf 1085498367919587504) (lf 119857237147676))) (node (node (lf 918820095555379338) (lf 63225878454323) (lf 16711885013) (lf 8658034801)) (node (lf 117657878806662) (lf 66524816023605) (lf 63229100089443) (lf 3391803)) (node (lf 56628540153895) (lf 1468220762355195910) (lf 1062978719843958954) (lf 3359091)) (node (lf 7315365933) (lf 63227623530515) (lf 134156727894194) (lf 117659958689846)))) (node (node (node (node (lf 4764852231) (lf 126456722931776) (lf 4764852231) (lf 4764852231)) (lf 131403384971431) (lf 6241820755) (lf 139104933028021)) (node (lf 88520417992845) (lf 1089973376620331187) (lf 990912328639266970) (lf 3522833)) (node (lf 6107389979) (lf 32439015923739) (lf 1071984270166999206) (lf 3342663)) (node (lf 3288670247) (lf 15638012041) (lf 132507057627309) (lf 3473789))) (node (node (node (lf 92368641532038) (lf 128657222615126) (lf 92368641532038) (lf 92368641532038)) (lf 35737416605713) (lf 1761367) (lf 136904835801273)) (node (lf 14161191059) (lf 1098979476296319124) (lf 14832738461) (lf 3260709)) (node (lf 121506840682651) (lf 33539064504349) (lf 136904835915977) (lf 3318163)) (node (lf 1400875) (lf 7315497035) (lf 13577380161132188794928) (lf 117657408552976))) (node (node (node (lf 11476885643) (lf 131957099724906) (lf 11476885643) (lf 11476885643)) (lf 106114751766673) (lf 999917328870719638) (lf 16980541676)) (node (lf 188435) (lf 101167352037526) (lf 14967054497) (lf 3522863)) (node (lf 12953329821) (lf 12953518240) (lf 1630361895557480490) (lf 3457387)) (node (lf 102816082649227) (lf 62127843385361) (lf 1990771) (lf 133051376877596))) (node (node (lf 1140973579) (lf 63225610002451) (lf 51133398278219) (lf 3162371)) (node (lf 3825393673) (lf 8120705081) (lf 15705358563) (lf 3277117)) (node (lf 56628540137479) (lf 126458200129735) (lf 62129722712141) (lf 3506547)) (node (lf 11879686285) (lf 12470404365078758055954) (lf 2007157) (lf 131953610063926)))) (node (node (node (node (lf 10134560903) (lf 136352327729216) (lf 10134560903) (lf 10134560903)) (lf 1071953480082866318) (lf 7852499029) (lf 1117027414004367540)) (node (lf 7674638247921714299016) (lf 3825639475) (lf 68725718556701) (lf 3490073)) (node (lf 120407060603019) (lf 1414162721943142426) (lf 1071983720075411622) (lf 3293523)) (node (lf 7046832169) (lf 58829040082955) (lf 1135039063399170220) (lf 3408255))) (node (node (node (lf 1138699) (lf 138552827412566) (lf 1138699) (lf 1138699)) (lf 62126769446953) (lf 12617996333166656798742) (lf 1121530463204868280)) (node (lf 12013756563) (lf 1396146674501828646) (lf 9298154428528259072156) (lf 3211559)) (node (lf 990879889489084556) (lf 68723839311925) (lf 132506789159081) (lf 3342691)) (node (lf 32438747488267) (lf 14832738507) (lf 132507192074449) (lf 131951059927056))) (node (node (node (lf 15944059559947) (lf 133057014022256) (lf 15944059559947) (lf 15944059559947)) (lf 132504104607913) (lf 8120901719) (lf 139104597410012)) (node (lf 5838921751) (lf 3825655861) (lf 14832771233) (lf 3309875)) (node (lf 160532187676712) (lf 178126521466952) (lf 130307900334283) (lf 3342701)) (node (lf 837765199746654346) (lf 132505178579089) (lf 1666395641519816754) (lf 105564793733166))) (node (node (lf 3154239495) (lf 11289920815357093109778) (lf 12765570287955624935450) (lf 3293443)) (node (lf 1269787) (lf 106115288719529) (lf 57731273482279) (lf 3440961)) (node (lf 127005338443943) (lf 5436416071) (lf 68727060930605) (lf 3252619)) (node (lf 1433647) (lf 133605361361107) (lf 68727329415221) (lf 1523770))))) (node (node (node (node (node (lf 1138823) (lf 131953878499386) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 133605361344659) (lf 139104933028083)) (node (lf 79174434898054) (lf 133603213615283) (lf 121510733373595) (lf 3514795)) (node (lf 50029725442067) (lf 864792845495992488) (lf 1612345298024710182) (lf 3178821)) (node (lf 127005338427527) (lf 14564270279) (lf 132507057873101) (lf 3539321))) (node (node (node (lf 11208417415) (lf 1917034) (lf 11208417415) (lf 11208417415)) (lf 26941189365777) (lf 14832836821) (lf 13872528070710125199448)) (node (lf 5570224147) (lf 7852236853) (lf 14832853149) (lf 3440927)) (node (lf 981870491076804746) (lf 12550750362) (lf 66528037642313) (lf 3490135)) (node (lf 15637749927) (lf 129206375243915) (lf 16040943791) (lf 3277185))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 97318524526737) (lf 122609976631447) (lf 68727329235005)) (node (lf 5704491029) (lf 101717107957911) (lf 1827035) (lf 3309867)) (node (lf 1288081172219478030) (lf 1581121) (lf 1117024664621220008) (lf 3178857)) (node (lf 10994736881380184383498) (lf 14027432077) (lf 132507057660081) (lf 102265050841116))) (node (node (node (lf 95118293049483) (lf 138555109113976) (lf 95118293049483) (lf 95118293049483)) (lf 8855234388183685070992) (lf 14564384969) (lf 8658067577)) (node (lf 118209782145171) (lf 3825655849) (lf 122060287901856) (lf 3506487)) (node (lf 1368103) (lf 1630279) (lf 1071986469458690250) (lf 3457393)) (node (lf 4094009387) (lf 1080978823225868432) (lf 134706483585203) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 1572928) (lf 1105927) (lf 1105927)) (lf 97318524510375) (lf 1089990970819895442) (lf 139104664576181)) (node (lf 44533509398543) (lf 133602945163411) (lf 8191345281055680184474) (lf 3375377)) (node (lf 6107127827) (lf 33539064487979) (lf 131407143526599) (lf 3342661)) (node (lf 1035923583082487942) (lf 15638077641) (lf 130307900154029) (lf 3391869))) (node (node (node (lf 1140924423) (lf 2064508) (lf 1140924423) (lf 1140924423)) (lf 35737416622097) (lf 14832803989) (lf 136905641238745)) (node (lf 82814444134824463330082835) (lf 12416622741) (lf 16980353237) (lf 3178789)) (node (lf 51131384569883) (lf 35738222026797) (lf 136905372803303) (lf 3440987)) (node (lf 15637881001) (lf 1679437) (lf 62129722695729) (lf 102264245534736))) (node (node (node (lf 10403045515) (lf 133056342933606) (lf 10403045515) (lf 10403045515)) (lf 106114751783057) (lf 999917878962176150) (lf 14020102025498287898684)) (node (lf 116558702747794) (lf 101167352135846) (lf 14967087313) (lf 3440943)) (node (lf 1288081172219478030) (lf 1441222253865271344) (lf 1630362445917470794) (lf 3359083)) (node (lf 102815948431499) (lf 8707854109071898132620) (lf 1085498367919390896) (lf 126454307012636))) (node (node (lf 918828891648401546) (lf 63225475784723) (lf 16711885001) (lf 8658034753)) (node (lf 117659959222418) (lf 8120639541) (lf 194620672491619) (lf 3440955)) (node (lf 30239724199943) (lf 127008023060679) (lf 1071985919098699946) (lf 3391859)) (node (lf 11879686315) (lf 63228026216531) (lf 134156727763122) (lf 119858981978166)))) (node (node (node (node (lf 2617434119) (lf 128655746220096) (lf 2617434119) (lf 2617434119)) (lf 131403384971407) (lf 7852433491) (lf 136905641074869)) (node (lf 114908697059469) (lf 1089971177462849682) (lf 999919527894007962) (lf 3424531)) (node (lf 102814874558611) (lf 1414163272303001642) (lf 8781695141208057757862) (lf 3162443)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 109960827576454) (lf 131955757547606) (lf 109960827576454) (lf 109960827576454)) (lf 62126769446957) (lf 48934106587159) (lf 136905574121688)) (node (lf 10403111059) (lf 1499191) (lf 16980353181) (lf 3309861)) (node (lf 121506840682637) (lf 68723570860085) (lf 136904835915945) (lf 3514795)) (node (lf 32438747504683) (lf 7315529805) (lf 13577380161131920359472) (lf 119856431841296))) (node (node (node (lf 13624369291) (lf 133056611369066) (lf 13624369291) (lf 13624369291)) (lf 132504104607917) (lf 1777753) (lf 16980541660)) (node (lf 188423) (lf 100617260679318) (lf 14966988961) (lf 3211569)) (node (lf 12953329809) (lf 12953452704) (lf 131407546245347) (lf 3539307)) (node (lf 129205167055019) (lf 1513254010118275088) (lf 64329148424243) (lf 136349911810076))) (node (node (lf 1140973575) (lf 63225878437907) (lf 51133398212635) (lf 3187075)) (node (lf 5972877321) (lf 8120639529) (lf 16242229475) (lf 3350935)) (node (lf 10846928735012546469894) (lf 117661167575174) (lf 68726792478797) (lf 3539315)) (node (lf 15906250925) (lf 120410953392339) (lf 68727597867123) (lf 136351656640566)))) (node (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 1071953480082833550) (lf 14564368595) (lf 1135041812513849524)) (node (lf 7674638256168252850312) (lf 4094074931) (lf 68725718491165) (lf 3391773)) (node (lf 120409073885339) (lf 102816351084699) (lf 1908841) (lf 3342675)) (node (lf 7046897705) (lf 58829979607051) (lf 16175194347) (lf 3441023))) (node (node (node (lf 1812062219) (lf 126458467762266) (lf 1812062219) (lf 1812062219)) (lf 62125695639569) (lf 12617996332616565440534) (lf 136904768684216)) (node (lf 14161240211) (lf 1396146674501828630) (lf 1826911) (lf 3326247)) (node (lf 990878240020267148) (lf 68723839311917) (lf 136904835670185) (lf 3359079)) (node (lf 58827831894059) (lf 15906480331) (lf 132507192074417) (lf 133050571571216))) (node (node (node (lf 24740957921293) (lf 136355548954736) (lf 24740957921293) (lf 24740957921293)) (lf 132503030800529) (lf 8120901717) (lf 1056863)) (node (lf 3691175955) (lf 66524279136309) (lf 14564335777) (lf 3359031)) (node (lf 1417385) (lf 1679561) (lf 130307900334251) (lf 3285391)) (node (lf 1053937981860438154) (lf 16174948553) (lf 1666395641519685682) (lf 1425454))) (node (node (lf 9961448974183116652550) (lf 102816619602099) (lf 12765570287405265141786) (lf 3326211)) (node (lf 1946378259) (lf 136902151184567) (lf 56631493189671) (lf 3473729)) (node (lf 100616656707719) (lf 5973286983) (lf 13429734148749316948012) (lf 3375481)) (node (lf 26941189349415) (lf 120410819158163) (lf 68727597867093) (lf 117660227125306))))) (node (node (node (node (node (lf 1204359) (lf 133053390143546) (lf 1204359) (lf 1204359)) (lf 1360113478899417102) (lf 1089990970954121427) (lf 136905641320661)) (node (lf 95667176464522) (lf 133602810945683) (lf 122610245066955) (lf 3547567)) (node (lf 50029725442059) (lf 1116994424628740264) (lf 128108608643271) (lf 3195205)) (node (lf 127005875298439) (lf 15638012103) (lf 132507057873069) (lf 3187075))) (node (node (node (lf 13355901063) (lf 1966192) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 16443449557) (lf 13872528070710125199416)) (node (lf 3422773267) (lf 12416622771) (lf 139103053766869) (lf 3473695)) (node (lf 981886983818403986) (lf 102816283967642) (lf 66528037642281) (lf 3539287)) (node (lf 12416589993) (lf 129207314768011) (lf 16040911023) (lf 85771570872336))) (node (node (node (lf 5033517067) (lf 138553095848026) (lf 5033517067) (lf 5033517067)) (lf 132503030849709) (lf 118211661586583) (lf 14020102025498824900700)) (node (lf 99516339626131) (lf 101717107859607) (lf 1827031) (lf 3326251)) (node (lf 157236471218198) (lf 35738222010417) (lf 1925227) (lf 3211625)) (node (lf 102816082665643) (lf 15906611405) (lf 132506789224625) (lf 1277980))) (node (node (lf 95118293082253) (lf 1466419) (lf 16711885015) (lf 8658067569)) (node (lf 118209782145159) (lf 8120639543) (lf 120960776274080) (lf 3522871)) (node (lf 30239724216359) (lf 56630687899719) (lf 1071986469458690218) (lf 3482023)) (node (lf 4094042157) (lf 1728595) (lf 133605898215603) (lf 105565330604086)))) (node (node (node (node (lf 1543626759) (lf 117660629778496) (lf 1543626759) (lf 1543626759)) (lf 131403519221931) (lf 1089990970954113170) (lf 134706483601589)) (node (lf 10035244958226898321416) (lf 133603213598867) (lf 999920078253867162) (lf 3457297)) (node (lf 3959644171) (lf 33539064487963) (lf 131407143526567) (lf 3162439)) (node (lf 1035927981128999046) (lf 15638143177) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 4899086345) (lf 119861129461846) (lf 4899086345) (lf 4899086345)) (lf 62126769446959) (lf 16443416725) (lf 136905641238713)) (node (lf 10403094675) (lf 16443187381) (lf 14832803997) (lf 3195173)) (node (lf 10478020865789331144716) (lf 35738222026781) (lf 132506789404873) (lf 3490139)) (node (lf 15637749897) (lf 5436448843) (lf 13577380161132188991568) (lf 105562780467216))) (node (node (node (lf 11476787339) (lf 136354877866086) (lf 11476787339) (lf 11476787339)) (lf 132504104607919) (lf 972895731106496662) (lf 139104664527069)) (node (lf 116560313360530) (lf 101167352135830) (lf 14967087265) (lf 3457327)) (node (lf 106113677893777) (lf 106115288670369) (lf 1630362445917470762) (lf 3391851)) (node (lf 129205167038635) (lf 1712209) (lf 1085498367650955440) (lf 128653330300956))) (node (node (lf 918828892453707914) (lf 32439284424723) (lf 1117012018962530504) (lf 8657969217)) (node (lf 117659959222406) (lf 4362543145) (lf 194621209362531) (lf 3506491)) (node (lf 56628540203047) (lf 118210990497927) (lf 1941613) (lf 3424627)) (node (lf 11611234445) (lf 50033618214931) (lf 1099011914909499570) (lf 126456051843126)))) (node (node (node (node (lf 4764917767) (lf 131954281152576) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 6241853525) (lf 139104664330421)) (node (lf 114908697043081) (lf 1089973376486105234) (lf 1810525) (lf 3375385)) (node (lf 120407060603027) (lf 1414163272303001626) (lf 1044962122311188646) (lf 3342667)) (node (lf 7046766631) (lf 1663051) (lf 1080994218401956012) (lf 3359103))) (node (node (node (lf 109962438189190) (lf 133055269191766) (lf 109962438189190) (lf 109962438189190)) (lf 62125695672337) (lf 47834326425623) (lf 136905574121656)) (node (lf 12013723795) (lf 31339772796967) (lf 139103053717661) (lf 3326245)) (node (lf 720662262378037388) (lf 68723570860077) (lf 136905372803273) (lf 3162467)) (node (lf 58827026571307) (lf 7315628109) (lf 132507192107217) (lf 126453501706256))) (node (node (node (lf 13624500363) (lf 136355146301546) (lf 13624500363) (lf 13624500363)) (lf 132503030833297) (lf 66526426882133) (lf 16980476124)) (node (lf 450583) (lf 1515577) (lf 14832836817) (lf 3162419)) (node (lf 105563922071696) (lf 106115221553312) (lf 131407546245323) (lf 3178861)) (node (lf 129204361715851) (lf 16174948557) (lf 63228563054643) (lf 138548935098396))) (node (node (lf 3154255887) (lf 11289668611578937106450) (lf 12765570287955625001034) (lf 3227907)) (node (lf 1261056277933637652) (lf 106115288719541) (lf 16242262243) (lf 3375425)) (node (lf 10847144912192706764806) (lf 126457260597382) (lf 68726792478765) (lf 3277173)) (node (lf 15906218125) (lf 133605092925651) (lf 66528306159701) (lf 138550679928886)))) (node (node (node (node (lf 10134610055) (lf 1753174) (lf 10134610055) (lf 10134610055)) (lf 1071952929991475342) (lf 14832804051) (lf 1135043461982617780)) (node (lf 1204243) (lf 7852171315) (lf 14832853205) (lf 3522845)) (node (lf 120409073868947) (lf 102816283967642) (lf 66528037642343) (lf 3359063)) (node (lf 11879653543) (lf 1486246156249423882) (lf 16175194343) (lf 3473791))) (node (node (node (lf 2885804043) (lf 128657491050586) (lf 2885804043) (lf 2885804043)) (lf 62126769446929) (lf 122610110882003) (lf 1121530463204868280)) (node (lf 14161436819) (lf 1396146674501730326) (lf 6376087639) (lf 3162411)) (node (lf 990879889489035404) (lf 68723839311901) (lf 1117024664621465768) (lf 3424615)) (node (lf 58827026554891) (lf 13758980237) (lf 132507191877809) (lf 136349106503696))) (node (node (node (lf 42333143965709) (lf 138554572243056) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607889) (lf 8120901705) (lf 25636634718)) (node (lf 5838659603) (lf 35737953558569) (lf 122060556402896) (lf 3408183)) (node (lf 1482921) (lf 1745097) (lf 130307900137643) (lf 3375473)) (node (lf 1053944578930204810) (lf 14027399313) (lf 1666395090623021106) (lf 131953073193006))) (node (node (lf 96216999387275) (lf 100617462112403) (lf 122610379350227) (lf 3350935)) (node (lf 1946378251) (lf 136901614297257) (lf 1612345848116297798) (lf 3506497)) (node (lf 127005875314855) (lf 7047028807) (lf 13429788191944845393964) (lf 3424633)) (node (lf 26941189349391) (lf 133605361377491) (lf 68727597867061) (lf 119859250413626))))) (node (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (lf 1360113478899384334) (lf 981902380739747986) (lf 136905641320629)) (node (lf 95667176464518) (lf 102816619585683) (lf 122610245066907) (lf 3383707)) (node (lf 50031738724379) (lf 1116998273120764072) (lf 128108608643239) (lf 3227973)) (node (lf 819750800968704134) (lf 13490512009) (lf 139104127639757) (lf 3219847))) (node (node (node (lf 13356032135) (lf 1982578) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 14564368533) (lf 13872528070710125068344)) (node (lf 5570256915) (lf 12148170901) (lf 139103053766861) (lf 3490079)) (node (lf 981886983818403978) (lf 102816283967642) (lf 13282196222757367775272) (lf 3359067)) (node (lf 15637815465) (lf 119860459298954) (lf 1080995317913796782) (lf 95667175669776))) (node (node (node (lf 10403029131) (lf 128658296356966) (lf 10403029131) (lf 10403029131)) (lf 106114751783081) (lf 122609976533143) (lf 14020102025498824900668)) (node (lf 117110136283283) (lf 100617327796375) (lf 14967070935) (lf 3359023)) (node (lf 157236471218190) (lf 1441222253865304120) (lf 59930564976683) (lf 3309929)) (node (lf 96218878664843) (lf 14832738445) (lf 1085498367919587536) (lf 117658213859356))) (node (node (lf 112711552966797) (lf 63225610018867) (lf 136903762043081) (lf 8658067521)) (node (lf 100065692762246) (lf 4362543157) (lf 1859683) (lf 3359035)) (node (lf 56628003282983) (lf 56630687883271) (lf 1071986469458493610) (lf 3539313)) (node (lf 7315267629) (lf 50033618231379) (lf 134156727894226) (lf 1490998)))) (node (node (node (node (lf 2617368583) (lf 119859653066816) (lf 2617368583) (lf 2617368583)) (lf 131403519221927) (lf 5973385299) (lf 139104933028053)) (node (lf 10035389090457605750792) (lf 837769598330101906) (lf 999920078253801626) (lf 3490065)) (node (lf 6107127819) (lf 33539064422427) (lf 1071984270166999238) (lf 3211591)) (node (lf 1384489) (lf 14564270217) (lf 139104396091565) (lf 3441021))) (node (node (node (lf 92918464454791) (lf 126458199326806) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688721) (lf 9003002018649834406036) (lf 136905641107641)) (node (lf 12013707411) (lf 16443154581) (lf 16980353229) (lf 3227941)) (node (lf 10478164998020038606868) (lf 68723839311931) (lf 132506789404841) (lf 3539291)) (node (lf 8560118009301034123400) (lf 6241755211) (lf 13577380161132188991536) (lf 1179664))) (node (node (node (lf 13624270987) (lf 138553901154406) (lf 13624270987) (lf 13624270987)) (lf 132503030849681) (lf 999917878962077846) (lf 139104597410012)) (node (lf 1237015) (lf 828762948696850582) (lf 14967054545) (lf 3506479)) (node (lf 10805813393) (lf 12953518256) (lf 1630362445917274154) (lf 3441003)) (node (lf 129204227498123) (lf 62127843418129) (lf 1085497268139327664) (lf 131951865233436))) (node (node (lf 1171471) (lf 63225878470707) (lf 1794139) (lf 14167680481138641338432)) (node (lf 5972877333) (lf 66524816023593) (lf 133606435250403) (lf 3522875)) (node (lf 56628003266567) (lf 127008023044231) (lf 68727060930667) (lf 3473779)) (node (lf 15906218155) (lf 63227757748243) (lf 133605831098546) (lf 128655075131446)))) (node (node (node (node (lf 4765048839) (lf 133053792796736) (lf 4765048839) (lf 4765048839)) (lf 1071953480082866342) (lf 7852466261) (lf 1135043461982863540)) (node (lf 6493974569610265067656) (lf 1482805) (lf 68725718605853) (lf 3424537)) (node (lf 102814874558603) (lf 1414163272302936090) (lf 1071984270166769830) (lf 3342673)) (node (lf 3825606697) (lf 58829979623499) (lf 1135037413930401964) (lf 3383707))) (node (node (node (lf 109962438246537) (lf 136353804124246) (lf 109962438246537) (lf 109962438246537)) (lf 35737416572945) (lf 12617996333166656897046) (lf 136905573990584)) (node (lf 14161207443) (lf 31339772698647) (lf 139103053652125) (lf 3162407)) (node (lf 990879889489084564) (lf 68723570860061) (lf 136905372803241) (lf 3309923)) (node (lf 58827831877675) (lf 14027432139) (lf 132507192107185) (lf 128652524994576))) (node (node (node (lf 7453250302387237781643) (lf 138554169589866) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751733905) (lf 66526426882121) (lf 139104597410012)) (node (lf 712727) (lf 35737953558581) (lf 14832836769) (lf 3277107)) (node (lf 368681) (lf 696397) (lf 131407546245291) (lf 3244397)) (node (lf 129205167022219) (lf 14027432081) (lf 1666395641519816786) (lf 100067235512366))) (node (node (lf 3154239499) (lf 11289920813158069854226) (lf 12765570287955625000986) (lf 3260675)) (node (lf 1261056277933637640) (lf 136901614297269) (lf 1892455) (lf 3408193)) (node (lf 100617059377319) (lf 1646665) (lf 68727060930637) (lf 3342709)) (node (lf 1062946280693907596) (lf 118211795902611) (lf 66528306159669) (lf 105565599039546)))) (node (node (node (node (lf 11208351879) (lf 1785946) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 16443416787) (lf 2039929)) (node (lf 1812127763) (lf 4094107701) (lf 14832853197) (lf 3359007)) (node (lf 120409073868939) (lf 12550815914) (lf 66527500755017) (lf 3408215)) (node (lf 12416524455) (lf 129207314784459) (lf 16175194287) (lf 3506559))) (node (node (node (lf 5033287691) (lf 131956025983066) (lf 5033287691) (lf 5033287691)) (lf 91882494582086001678942224) (lf 119311441748167) (lf 2072701)) (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 778331) (lf 3195179)) (node (lf 1812127759) (lf 68723570810909) (lf 1080992019110232232) (lf 3457383)) (node (lf 10994520702001000833034) (lf 14832771277) (lf 132507057856721) (lf 138548129792016))) (node (node (node (lf 86321394720907) (lf 136355683172466) (lf 86321394720907) (lf 86321394720907)) (lf 7084346957107568115856) (lf 14564384981) (lf 1958111)) (node (lf 3691175943) (lf 4362543159) (lf 122060556402848) (lf 3424567)) (node (lf 1482925) (lf 1745101) (lf 131407411962027) (lf 3408241)) (node (lf 1417261) (lf 132505178546321) (lf 134706483716307) (lf 133052584837166))) (node (node (lf 96216999387271) (lf 133602945179827) (lf 121510733439179) (lf 3449251)) (node (lf 3959660571) (lf 136902151184565) (lf 1612345848116297766) (lf 3522881)) (node (lf 100617059360903) (lf 7047094345) (lf 13429788193594314162220) (lf 3449251)) (node (lf 26941189316623) (lf 120410953375891) (lf 13724918087124272185396) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f62432c3fd0891 0x1eb23ecc22f047a 0x1e9e3ec87a7045a 0x8123d6c38906c1) (w 0x1e5c39d47d980ea 0x219e3cb869e8e77 0x21ae0a288698dea 0x512436c7970de9)) (q (w 0x134040486f8222 0x1bfe34286fe90e3 0x1a9c1a586830df9 0x21ce07c83208dfb) (w 0x1d8243ac77f0ef9 0x143a3bec77d0efe 0x1e5c363487789de 0x188a43cc77b0d8f))) (q (q (w 0x1e5432e487b8a3a 0x1e5c3bd487d8d0e 0x2206178862690ff 0x1b9a441c7970f29) (w 0x1a0439f46e78f2e 0xb32443c503110b 0x1dea444c2d3033e 0x222e32e88839106)) (q (w 0x21fc36d488d90f6 0x223e0d1854290ff 0x1d72448c3b70f59 0x1a1435448938f2e) (w 0x1d5a44ac1470d53 0x5642be86af0ef2 0x1a3e399868e8afb 0x80a44bc1d30439)))) (q (q (q (w 0x6c4191489982da 0x2276363875c9137 0xc7a44fc0f90645 0x8b41a548a18512) (w 0x22963cf865c9147 0x1a92453c6a70d06 0x1f3a454c6cd0eca 0xcb43e448ab865a)) (q (w 0x58c16948ad868e 0x22c60888146915f 0x22459c1bb0409 0x1e1436a48b5851a) (w 0x56413b86ab0dab 0x22de17082b884ef 0x191a45cc2ad0c39 0x22ee33185fd0666))) (q (q (w 0x22f611485250b5d 0x113a00dc01b0069 0x16ba45fc3810712 0x1474460c6290efa) (w 0xdd2461c6630ade 0x13c2b348c58702 0x9142c288c78432 0x22a40a348c98392)) (q (w 0x2336152828e9197 0x1bd2467c1ef0ca1 0x16042e348d18dce 0x138420d889091a7) (w 0x130c247848d09be 0x235e30185ea91ab 0x1e2246cc5350c65 0x9641aa46878d0e))))) (q (q (q (q (w 0x23761ed84e291b7 0x1bda33fc67f0dbd 0x2236fc78b0f1a 0x1c9a08ac1150232) (w 0x1e3437446f78f2e 0x1ff2470c6a111bf 0x45c00448e3822a 0x238e47188e58226)) (q (w 0x1c2a473c6f70f11 0x1ad41ac88e98cfa 0x1e6e3cd865c91d7 0x23b625784ab06c1) (w 0x23be32a81f306a5 0x81c478c6810d99 0xb5415e48f38df6 0x49c003812491eb))) (q (q (w 0x49e260881c824b 0x1c8236dc7970db5 0x23de35187218efe 0x1c763bd87970e39) (w 0x1a7e2d988930d3d 0x1d9a47cc67f0d45 0x1e7247dc5b30d0a 0x23f632e86cd0eca)) (q (w 0x1a1436848ff840e 0x1c94481c2071203 0x241e1208352920b 0x1e2a484c4a706c1) (w 0x1a0c353490b8f1a 0x1a9e0d181608d07 0xd62486c24102c1 0x19f435a490f8e06)))) (q (q (q (w 0x180c31b467d82b2 0x244626286608d6b 0xc7a486c2471219 0x1a9a489c34f03d6) (w 0x1a9e31b863b0c0e 0x24561908051063d 0x112a48bc1d10011 0x74c10b491987fe)) (q (w 0x24760e985669237 0x1b7248fc24d069d 0x1e34394492191be 0x2062492c71f1247) (w 0x1372493c6670cc6 0x14d4476836107aa 0x24a631b863b0c1e 0x18ca495c3db11d9))) (q (q (w 0x19b440c492d8c06 0x14ac417492f8cd2 0x94c1a949319066 0x1a0435281489267) (w 0x12fc41646cd8d9a 0x169428b49358982 0x60410e49378302 0x212c1f5883a9273)) (q (w 0xcbc19687d49277 0xd244368794927b 0xcb43e547958cba 0x1474280493f8ffe) (w 0x250637e81488a03 0x17324a1c6cd040d 0xe2c2a049458346 0x1f2a4a3c5cb0b92)))))) (q (q (q (q (q (w 0x1e7a4a4c7ff01fe 0x229c0a4479f8e66 0x253613d831e9297 0x253e1c4838d0b99) (w 0x16624a8c6810ec5 0x1e5c3a549538782 0xcdc0dd831692ab 0x56c0af830492af)) (q (w 0x256e115834a92b3 0x196c11588f30695 0x1db63bf876c91e7 0x224c3a546eb8dd6) (w 0x1e5e3cb87688e97 0x17342e483c10b2d 0x1d2e3a5854c9127 0x123424983b90751))) (q (q (w 0x257e342877292bb 0x62212fc1a504bd 0x1b7c1a34961833e 0x1e3436e49638c92) (w 0x99418f49658ed6 0x1da24b4c1b112cf 0x1dec31446878d0e 0x25ae15283208ed3)) (q (w 0x1aac4b6c7850ce1 0x6f44b7c1590002 0x1e343b54971836a 0x25ce3cb877a8ed7) (w 0x8224bac9650575 0x19c400049778376 0x242c3af46718ce6 0x1d7e2f985da8ce7)))) (q (q (q (w 0x21fe15e887f0c51 0x25e6374878d0d91 0xc5a4bdc2df068d 0x9641a748d191a2) (w 0x201c0dd87e092fb 0x26060b682bc92ff 0x1bba4c1c26f0631 0x17cc32446858d0a)) (q (w 0x26160b685028ddf 0x1e224c3c32f1015 0x1a0437046e78dce 0x144029856a9313) (w 0x26364b285da9317 0x263e026804f0ad5 0x18a23b4c51d0ed1 0x16042b249918a3a))) (q (q (w 0x1a0634086fa9327 0x1d8a4cac5f10c9d 0x17c432946818d02 0x266643c8628932f) (w 0x1224252c4a51211 0x266e21286189213 0xc8a4cec2a90ca5 0x474246499f8902)) (q (w 0x1d463b287509343 0x1cfa4d1c19d0431 0x9bc18a473f9312 0x1d363c6874c9313) (w 0x17c432849a58dba 0x26a620f8408934f 0x16524d5c2f9069d 0x13a42a849ad8b86))))) (q (q (q (q (w 0x26c62b68654935f 0x171a4d9c6850625 0x227410249b58a5a 0x26de0b682b8913b) (w 0x1c4a4dcc4290ca9 0x17cc41547138f0a 0x26f628d86289377 0x8b43ee822b0f71)) (q (w 0x196c4c847dd83f2 0x26fe2b7864a9323 0x20624e0c1b1064d 0xe0c1ba49c385ca) (w 0x271e228844b138b 0x16c24e4c3fd0925 0x135c22549cb8ade 0x1cf63bf873c939b))) (q (q (w 0x13724e7c49f06c1 0x12224e8c45f093a 0x9c22849d3893e 0x108c1b049d58046) (w 0x1b944af85dc93af 0x2766059844a92bf 0x12324e6c9cd0919 0x69c2a049db8772)) (q (w 0xd824eec5c70b96 0xe3c1b049df884a 0x118c1b049e1884a 0xe041b049e388be) (w 0x279626e844f076e 0x189a4f3c46b06c1 0x99416949e992e6 0x27b60ad830693d7)))) (q (q (q (w 0x17cc31389730bb5 0x15a42d084f293df 0x27ce20e836093e3 0x18cc31d82ad0c35) (w 0x27de24e89ce93eb 0x1e0a4fcc4bb0cc1 0x116431349039206 0x2044274881293f7)) (q (w 0x248649082ba93fb 0x191428d85f10c65 0x196c3ae87890b5e 0x2806152830293ff) (w 0x18cc31b81ab0a7d 0x28160d3863a9407 0x1b42503c4f90b5d 0x62a368c51d11f6))) (q (q (w 0xb4c47dc2cd033e 0x260c13789209413 0x57c13183529243 0x25b4381498382ba) (w 0xac381c3590002 0x3dc06180c1005a 0x23341a8402b81ea 0x16942d184f08187)) (q (w 0x3de0d2830481eb 0xd824b6c35306a2 0x139c2f44a0b87b6 0x138c1df84de941b) (w 0xd6c1af846d141f 0x284e14483269423 0x56250ac2f906a1 0xe2426f48eb91d6))))))) (q (q (q (q (q (q (w 0x10943274a1789c2 0x286e0d382629433 0x1f6a50ec6030c9d 0xdca50fc7af0456) (w 0xa241694a218706 0x28961fe844a9447 0x1234513c4290bcd 0x12843294a2987f2)) (q (w 0x14ec23386329457 0x18cc0d58636945b 0x11441c1844a945f 0x1f5c03a87a89463) (w 0xefc1e380988faf 0x276e4ed8492878f 0x28ce26080d70289 0x1a8251ac2890bdd))) (q (q (w 0xf5c2704a378f1a 0x220c3134a3982a6 0x28ee2f988838cba 0xc5a51ec9230f31) (w 0x3fc5198a3f91c2 0x290e232844a9483 0x123424480530751 0xaec47c8148948b)) (q (w 0x199c19e8346948f 0xaa42f186189493 0x137c0a783e29497 0x29361af835d09ba) (w 0x152a527c3c50b2d 0x14ac2e64a518ade 0x1ca651b872894a7 0xf9e1f683e70e05)))) (q (q (q (w 0x1d941f6c79d0cb9 0x87c28d85cc8f3b 0x28de178834b0c52 0x282a4f3c46913cd) (w 0x7cc5274a0b87aa 0xc7a52ac5cd0b8e 0x3fc0a24a578552 0x268e4d1821c94b3)) (q (w 0x17aa52dc2890bd1 0xaea52ec5f104ca 0xb5415d48f991f2 0x10dc47b814894bf) (w 0x298e453814494c3 0x1972532c1d71425 0x29a63c68a678f32 0x4445314a6b8f16))) (q (q (w 0x19743cf872294db 0xdd4226479f8872 0x1e2c3c6879894df 0x1e6653586448f17) (w 0xd52385c70b06b1 0xf3426e4a718352 0x29d62df863294e7 0x1e7a391c7330e45)) (q (w 0x1e2c325479f81c2 0x1a143d0478b8cba 0x16b253bc65d0632 0x1bfc5244a798efa) (w 0x1b9638086e494f7 0x29f632e82bb0f42 0x29fe22480250895 0xd52540c3370629))))) (q (q (q (q (w 0x6ac1aa4a8385aa 0x1d8e3ce8762950b 0xbc04c479d8b5a 0x2a1e4768652805f) (w 0x2a2653f83750891 0x18ea545c4530891 0x11945014a8d85fa 0x2a4623284dc951f)) (q (w 0xb34549c0230315 0x5745494a958596 0x1982549c2cb059a 0x3840a24a978b36) (w 0xf141e084dc9533 0x18a254ec3611537 0x147427e4a9f9116 0x2a8e17c82ca9543))) (q (q (w 0x18ea552c0b70599 0x2a9e2998511033e 0xd62554c5a10cc1 0x9c1b947078e0e) (w 0x2ab62878aab8a22 0x223e287888f0a31 0xc5c374ca690dd1 0x2abe295863294d3)) (q (w 0xc62558c41f0c65 0xe7c4e94ab38222 0x2ad60d1853e93a7 0x2ade303827f0bd5) (w 0xd6255cc11108f1 0xaa430e47098e12 0x1aea55dc5e70bde 0x14a235dc35911d2)))) (q (q (q (w 0x65627e8503032a 0xd42474c4651511 0x1ccc3964abd89a2 0x2afe08f84928e5b) (w 0xaea393c86d0e4d 0x166c4ee486d81c2 0x2b0e22f8a889583 0x15942b18055074d)) (q (w 0x1ba63748314958b 0x2b1e30484ab0c9d 0x28f632e8a3d08ed 0x2b26270842309c5) (w 0x171a565c4c30cc1 0xb7c1a54acd8a56 0xb3401182ca959f 0x2b4e02983a695a3))) (q (q (w 0x6a56ac2fb0c6d 0x131c4e4401b8342 0x27262628a908343 0x21ba43dc66910f5) (w 0x167c464486f897e 0x22f633488bc9193 0x29324e8c4c513a1 0x131c4e64a4d895a)) (q (w 0x19e633c8000939b 0x233dc67b0001 0x19dc00046758cea 0x2ae34980aa8003) (w 0x56233bc6ab02b1 0x1abc0ac46938d5a 0x1ab635881588d57 0xd620acc6b302b1)))))) (q (q (q (q (q (w 0x1e8432e43598e0a 0x19be3d1866e8cbb 0x1a5a34dc78d0d35 0x1dfc05546978efe) (w 0x1a363b2868c8157 0x1a4234cc7330d31 0x1c0434e46918e02 0x1abe3c287348d3b)) (q (w 0x1ada358c7850e19 0x1e1435e46b38f0a 0x1af63c386be8d6f 0xd62349c7870d25) (w 0x1de433a43598f0e 0x1aae3bc86aa8ceb 0x235fc7790e0d 0x1d6c35640018eb6))) (q (q (w 0x1c0639887188d5b 0x1c2233cc7310cf1 0x1bcc36247058e62 0x19ee379867a8d8b) (w 0x26b2379c41f1495 0x130454c47078782 0x1c36260879e8e13 0x115622b84550e09)) (q (w 0x173222bc5b90c65 0x165c0f9815b0a82 0x2a02398c9dd0e33 0xb0c4664733820e) (w 0x1d6e1a286248e6b 0x179c20380bd0bd1 0x1de60888a328ecb 0x299a3bfc32d068d)))) (q (q (q (w 0xf142e547859246 0x147c29088ea8f0f 0x1e7e02881da8f1b 0x1e8600280b71411) (w 0x1bd23d1c0bb0641 0x1d8c2d849ad90fa 0x292e39481468ec7 0x28ca540c6790db1)) (q (w 0x2a664528a918d06 0x2b5e313871d086d 0x94c56cc25902c1 0x2b7637282ba95b7) (w 0x277256fc1010e11 0x10745134ae18b1a 0x17a420f85ee944f 0x2b962ce866095c7))) (q (q (w 0x171c2e681f30b2d 0x2ba63028aae95cf 0x101a575c9ad0695 0x53c2704aed816e) (w 0x2bc625883d715df 0x17aa579c6730c8d 0x58c28b4af587ca 0x2be60808a3295ef)) (q (w 0x1e2a506c2651419 0x1e1423c478b8ade 0x2bf62958a5495f7 0x1d8a57fc2d5069d) (w 0x39400447638ade 0xa241904b0181c6 0x2c161db84889607 0x127c26189c907fa))))) (q (q (q (q (w 0x2c261b78450960f 0x11da585c46915d1 0x249421b4b0d91ce 0xfac22c80d708ee) (w 0x2b5e06c8ad6961f 0x2c4617f830102c1 0x2a0a589c9ad068d 0x2c343244a83843e)) (q (w 0x21a64348346961b 0x113a58ac1ef0b31 0x36421b4b17819e 0x2c6e00f80089633) (w 0x175a56bc2e515ad 0x1c143a34b1d8be2 0x116406b8a60963f 0x2c863b585d694c3))) (q (q (w 0x2a22591cae51511 0xcb45894b2587e6 0x15e42bb88ea964f 0x2cae27a888e9653) (w 0x2ac2596c2650bb1 0x252a558ca450b72 0x183c3294b2f81ae 0x2cce307864e9663)) (q (w 0x18da59ac0f90e11 0x2cde32482d50be2 0x16ca59cc32f0f29 0x11da59dc34b0d02) (w 0x1e8259ec101092e 0x99419047a1817a 0x1db43954b3f81f2 0x4e405680cc9683)))) (q (q (q (w 0xee42b14b43827a 0x19ec3884b45958a 0x12d425b8360968f 0x2d2e33e87589693) (w 0x191250cc4231431 0x2dc2054b4d8ade 0x15ea5a7c44f0892 0x9741a9457b8eae)) (q (w 0x2d4e1b5850e96a3 0x2d561c283810b8d 0x2d5e2e5838b0b91 0x158a43bc5a110ed) (w 0xfd42f34b5989de 0x182c2f44b5b8c12 0x2d7e1dd83a896bb 0x158a5b0c14d06a5))) (q (q (w 0x19825b1c583073e 0x166c4694b65898e 0x2d9e0728b0891a7 0x2da61da83af0a95) (w 0x11225b5c67d0e91 0x17cc5a64b6d86d6 0x47c1d2848e96df 0x47c1d2849096e3)) (q (w 0x14641c285108923 0x187445c8a9296e7 0x2d641dc8ac49527 0xdbc2274b5989de) (w 0x2dde1b6836096eb 0x234a5bccb550891 0x2de45bdc389071a 0x19425bcc59b0b02)))))))) (q (q (q (q (q (q (q (w 0x45c1914b7d8bbe 0xd2a5c0c1d716ff 0x2df45624b838dea 0x123c05d840896fb) (w 0x2e1e50584e0970b 0x10245c4c0bd0f45 0xc840f5879e9717 0x158c0e68598971b)) (q (w 0x7341914b8f8ad6 0x2e1c22f84de9723 0xe045a74b93898a 0xdac5a74b9586ba) (w 0x14b45734b9786ba 0x176a5ccc35b0b3a 0xc84225826507ca 0x2e761e086549737))) (q (q (w 0x123a5cfc58d0ca9 0x1c05d8ba18752 0x13ca5d1ca450812 0x166c4698ac50a5a) (w 0xa241654ba58b02 0x2ea64cb8882974f 0x158c2b583c51629 0x1aac36081c0962b)) (q (w 0x2eb61b6844e9757 0x61a5d7c2fb069d 0x16343274bb1804e 0x14445d8850e9767) (w 0xb4415282949763 0x167457e4bb585a6 0x2ede29a836095fb 0x1186233846106c1)))) (q (q (q (w 0x2dd25a9c53116a5 0xe0c5564bb981ca 0x10a44fa4bbb8a1e 0x2efe2958aaf177b) (w 0x1eb621183bf0f59 0x2f061ae853513e9 0x171a5e1c9f31511 0x2e142444bc58b06)) (q (w 0x23c0798148970b 0x2f1e197834681e7 0x61a5e4c32f0691 0x1454011819f058a) (w 0xbdc31a4bcb889e 0x162432a4bcd8c22 0x2f463088652979f 0xa4a5e9c5870ca9))) (q (q (w 0x2f5618f83230172 0xe2c4fa4bd78aae 0x1db42eb4bd986ba 0x9ec1904bdb8f36) (w 0x2f7e07c8a6297bb 0x18ea5f0c5331519 0x166c29b85c9034a 0x18440b04be38b02)) (q (w 0xedc1dc89c897cb 0x14fc0ae861a97cf 0x234e50588d297d3 0x2f125f5c4c5169d) (w 0x73418f4bc59416 0x100c2f74bed8512 0x2fc612a85ce97df 0x169c3304bf38b22))))) (q (q (q (q (w 0x2fde06a814497eb 0x2fe61e283bb0911 0x11425fdc4a71439 0x7c409e4bfd819e) (w 0x131c5fc846097ff 0x33409d4c0187fa 0x181c14185ea9807 0x11846008bfa980b)) (q (w 0x3006301865097f7 0x2872603c58f0ca1 0x14fa604c3610b1a 0x3e40a34c0b834e) (w 0x184e3098636981b 0x8fe11f86930da5 0x1b4e1ae860f1405 0x1c4e48787130739))) (q (q (w 0x175c2ee829d0c01 0x30462c48650981f 0x18ca598cb3106c1 0xaa41904c138716) (w 0x305e5e98360982b 0x1c3a471c8e30919 0x8e433e435986b2 0x5a427f470f8466)) (q (w 0x3840a441698a42 0x306e17d83509833 0x112a60ec3b913ad 0x179a60fc40101c6) (w 0x18ac3b24c218c0a 0x309616185ec9847 0x16045bd8a1906c1 0x2dee0d285cc9433)))) (q (q (q (w 0x1c664ee83bb0e31 0x27ca613c28d064d 0x292c23b49f38772 0x1b5e36b82749497) (w 0x30a6287838d111d 0x176a615c7230ee1 0xd7c2ca4c2d8be2 0x30c61f58436985f)) (q (w 0x1da2619c8b50641 0x36415e476990fa 0x119424f8b84986b 0x23b460b4c3793ce) (w 0x30e613282ca982f 0x23b261dc6110c6d 0x138c2708c3d88d6 0x31062c3864e987f))) (q (q (w 0x291a621c1a706a9 0x19343194c4581aa 0x31263058652988f 0x1c7a625c60b0ca1) (w 0x9540aa471f9642 0x313637282bc9643 0x193a627c34d0c75 0x193e2c685c70c56)) (q (w 0x1942628c3010c75 0x87c1a74c5383e6 0x315e212861a98ab 0x6c42a64c598c6a) (w 0x17f42fd8b2898b7 0x317e083847698bb 0x22630c5e10ad1 0xc8a631c023016e)))))) (q (q (q (q (q (w 0x11643f94c6583a2 0x31a617887f298cf 0x22635c1d3064d 0xcf43fa4c6d80a2) (w 0x31c619b864a98df 0x31ce29185251651 0x19ea340c6811395 0xd1a63ac109021a)) (q (w 0x19da63bc2e90672 0x2f2263cc221044a 0x19e2468c32f11a2 0xd8263dc10b021e) (w 0x137463ec4b1095a 0xca4173834698ff 0x88411281589903 0x321625586549907))) (q (q (w 0x12c42578c6f0f81 0x109420d85e698df 0x322603f821a990f 0x101a645c2450431) (w 0x108c4e74c8d8836 0x11a45e289e6939f 0x2bb620d8aec991f 0xe9a648c283063d)) (q (w 0x324e2b585650776 0xc8264ac25106a5 0x44c09b4c97851a 0x2b409e40c5818a) (w 0x7cc32a4c998272 0x32760d1818c9937 0x17a264fc38d06c1 0x113a650c2830c0e)))) (q (q (q (w 0x2e418f4ca38042 0x8bc1024ca58646 0x40425f8146994f 0x2b760678adc9953) (w 0xcdc4ab86e7137d 0x32ae252848c8dcf 0x18ca656c163040d 0x2fa45014bbd977a)) (q (w 0x15b42a64be993ea 0x32b64808cac995f 0x16c2658c2a90525 0x259415e4cb38ada) (w 0x1d7465949658bae 0x32d6211848c9967 0x1cfe15e873f0a05 0x32de0ad8245128d))) (q (q (w 0x25ce43d89730bad 0x22764e581bb1139 0xe0c4ed8cb506c1 0x2265ac4510896) (w 0xaa41474cb9816a 0x271a65dc5ef0bce 0xff42f74cbd87fe 0x179c15485ee997f)) (q (w 0x78c4b74cc187fa 0x330414785ee9987 0x1a045e44cc587fa 0x167c3304681847a) (w 0x331e1d4848a9793 0x61a664c18105a1 0x332e28785190346 0xb324bcc979062d))))) (q (q (q (q (w 0x62c0ae819f052a 0x59c4b74ccd976a 0x13a42eb4ccf82de 0x1bae37585da99a3) (w 0x176a669c22f0f55 0x2bcc2d74cd584de 0x18ec31b851b0be2 0xd661ac836895e7)) (q (w 0x80a66bc76b0bb5 0xaa43284cd99202 0x2b3e1168ace99b7 0x113a66ec253069d) (w 0x2fd266fc38d070a 0x844e24ce18976 0x15a24e2c4510896 0x338e1cf848f078a))) (q (q (w 0x339600f80210a31 0x1732673c36b089d 0x11644404ce98356 0x33ae22c887a9103) (w 0x80c18981631871 0x144261cc9010d0a 0x1a640154ced8a56 0x33be2c986548d33)) (q (w 0x20f24f5c16313d5 0x15bc3234cf189d2 0x16402d896e99e7 0x16e27485d880b3) (w 0x171a67ac60314b5 0x327c31a4cf78a6a 0x161c3284c9f919a 0x1554242866099f3)))) (q (q (q (w 0x267e4cf865299f7 0x155c330847d0ca5 0x18d44668651133e 0xd84230838d0eca) (w 0x17a42f380bd19f2 0x58223ecc870c06 0x28bc152899f9822 0x180c2f4847d0c6e)) (q (w 0x15941dd856a88fb 0x198421e876499f3 0x321c2f38561073e 0x33f603a87ae8ac3) (w 0x33fe21e84c30ec9 0x34062f38c870cc2 0x49a681c4650ec9 0x8b44054d0588ca))) (q (q (w 0x342624f848e9a0f 0xe341b084650eca 0xdc40144d0b990e 0x822686c46501d6) (w 0x197c68548fd91fa 0xd8418d85611a02 0x14fc0ae828f190e 0x17a42f380bd071a)) (q (w 0x23fe0b688fe8ac3 0x33e432f8ce31a05 0x338e643838d06c2 0x2b3a680cc871a05) (w 0x2c644068acf8cda 0x1a8c43387210dea 0x1bc41287e7028e 0x243ed8d0b9a1a))))))) (q (q (q (q (q (q (w 0xff42408b71024e 0xa3c22983e51a02 0x17a42f380bd02ba 0x3e467c85a30cbe) (w 0x15846718631069e 0x14fc55a81ad034e 0x15861c68c8706c2 0x338e261839f1a11)) (q (w 0x58418081a91a15 0xc6c00485690b16 0xe7c6718b7101f2 0x25843ed89e7139e) (w 0x11ac26186610b46 0x3414152845307ca 0x2f42b08635119a 0x15862f383fd0bd2))) (q (q (w 0x340a4dbc9b70fb5 0x1f122b0cc870ac2 0x1f3a680c7f901fe 0x2aa2681c80301fe) (w 0x158464385e719fe 0x253c0d286348ac3 0x7340b083610a76 0x121464f856b1942)) (q (w 0x166c21e876516c6 0x2f46438561152e 0x159221ec5e90bce 0xc8a242c59b0b0a) (w 0xfe42b5856195a6 0x5840e68cf906c2 0x18dc4668a2f054a 0x179c21e85e9017a)))) (q (q (q (w 0x321e0708a4695a7 0x327e2f38cfb0ec9 0x158267dc66d10b9 0x2b4c1ae8c9f07fa) (w 0x73467c856b0aca 0x18dc1528161119a 0x179c05e843d145e 0x4c425c45618bd2)) (q (w 0xc8c569c4dd09c6 0xd741ad847d119a 0x168450183fd0716 0x58446681cd090a) (w 0x2f45178637054a 0x10f431985e90bce 0x137264fc5610cbe 0x327c3b283230902))) (q (q (w 0x1684501835d0716 0x73424285610cbe 0x18cc46682a502c2 0x2f421e8637145e) (w 0x197221ec5e90bce 0x26ce19785619366 0x291264fc6790d85 0x12c58d4cff8cbe)) (q (w 0x329458dc219042e 0x342e0e28d098646 0x3436240841d0815 0x343e32884290c31) (w 0x7140b04d118caa 0x17a457188b89a27 0x345e2cf82169a2b 0x2f3a1b9cb7306e5))))) (q (q (q (q (w 0x101a687c5891a1e 0x26e430c4d19883a 0xf142cf85949373 0x233c329865103b6) (w 0x163c2cf8cb69a37 0x34762c48564996f 0xc8a68fc5a30392 0xa9418f4d21838a)) (q (w 0x185e4dc86169a47 0x12e24dcc0f50bd1 0x1502692c9c9125a 0x282c2e64d2799be) (w 0x34ae2d286609a53 0x34b6225862f0bcd 0x1ce633e873909d9 0x12c427083c30279))) (q (q (w 0x34c620089c69a5f 0x324a699c17f05a5 0x168428b4d358b46 0x25ac14983209a6f) (w 0x34ee4dd88269a73 0x1eea69ec5f310a5 0x194269fc7bf0be6 0x16742784d418b6e)) (q (w 0x283c25c4d438b36 0x13a43f64d4589be 0x26c1e1806c9a8f 0x8346914097812e) (w 0x352e1e285949a93 0x3536329865103a6 0x86a6a7c2a50609 0x74c69a4d51833e)))) (q (q (q (w 0x225e2d188969a6b 0x2bd26a9cd2306a1 0xd7425c4af58be2 0x355e50b8d5586b6) (w 0x17aa6acc30106a9 0x194a6adcc970176 0xab46a5c6511a96 0x125422984de9abb)) (q (w 0x167c0e988929abf 0x13142034d619a2e 0x29fc0734d638986 0xf741b04d658896) (w 0x8c10d43d787ae 0x32e432f8d67803a 0x12126b4c2d10596 0xe3455a44858392))) (q (q (w 0x18ea6b5c6350c6e 0x186c212835d156a 0x1441904d6d9ad6 0x7726b7c2a914ae) (w 0x16ba0eec21b009a 0x35ce1168d718a3a 0x49a6bac5e109e5 0x2e626bbc4bb08a2)) (q (w 0x19525ccc35d1416 0x16744da4d798b02 0x35ee29a85ce936b 0x17226bec8ed0ca9) (w 0x29126bfc52b0b3a 0x14c0904d818986 0x173c2ce85409b07 0x18443284d858b96)))))) (q (q (q (q (q (w 0x3626180834e9b0f 0x34a26c5ca0b09b9 0x18d26c6cd8b0cbe 0xf7c1b04d8f8602) (w 0x23a626288e89b23 0x102c5a7800506e9 0x19942b7879c9b27 0x36561c685428f3b)) (q (w 0x15326cbc6310356 0xe0c43b4d998376 0x116456b4d9b871a 0x3676298836095af) (w 0xfb26cfc2fb0595 0x2bea443c4e9110e 0x11644034afb820e 0x368e1c585429b43))) (q (q (w 0xd526d2c2fb0c75 0x36a61238da785f2 0x178c6d5c0bd0529 0x168c3304dad8552) (w 0xd741af83e29b5f 0x27d46d9c4dd1b63 0xaa41654db5977a 0x36e66d682cc9b6f)) (q (w 0x127c224838506c1 0x130c26e89d10902 0x24e62d2893893a3 0x191a6ddc20f0cc1) (w 0xe145444dbd8d0e 0x24341a74dbf8892 0x370e120834e9b83 0xa526e2c04d042d)))) (q (q (q (w 0x371e16882cb016a 0x19626e4cdbb0595 0x372e1af84ab0b2a 0x86a463c1d5118d) (w 0xf8467e4dc59b8a 0x30c461585dc9b9b 0x68c10d4c2b87d6 0x14dc4494dcf834e)) (q (w 0x374e17f81609ba3 0x375622483850c75 0x582362c6c50e29 0x138a38ac25104ae) (w 0xf5c1314dd793c6 0x35c3f44dd99416 0x185630a83609bb7 0x1c1a6eec463139d))) (q (q (w 0x1104576470783e6 0x343605d8d0c95db 0x2d8a432c4c710c9 0x168c48e4b638b36) (w 0x2b362ce8acc923b 0x2ae25f9c3d917e5 0x19944e54ab9897e 0x1bbe33186ee9397)) (q (w 0x2c624dfc665137d 0x12f46184b198982 0x34ce0728d329863 0x2e5259ec4bf1679) (w 0x12fc4584b958712 0x31de3318c769163 0x343a60cc4c11831 0x19a46b94d0f82be))))) (q (q (q (q (w 0x231e2d188c69ae7 0x2c3a6eac4671ba9 0x166c6474b0f897a 0x1b9e33286e6991f) (w 0x33fa340c66d0d01 0x56c6e84cff8b46 0x2236334888c9ba3 0x298251dc6631475)) (q (w 0x199c4b14a618982 0x2f162cd8bc492c7 0x30da54cc4c11531 0x19945794c3788d2) (w 0x28de3358a3695e7 0x2160428003010d 0x21e075800501d9 0x356a075c4c313a5))) (q (q (w 0x19a45b740ed851a 0x129e2538bd293a7 0x2d62468c66711a1 0xd6c5d24b598b42) (w 0x2ce63338b3896df 0x30da4d9c6671365 0x199444e4ba58986 0x279626289e4913b)) (q (w 0x1e5261bc4651a49 0x7bc2ca4d25865a 0x19d4344807a9ab7 0x1a264ac834e80f7) (w 0x377e571861d0bd1 0x4826f0c17f1769 0x1f8a090c003000a 0xcf44b14de381aa)))) (q (q (q (w 0x13bc5554de59012 0x13a427f487790ee 0x379e17a834e9557 0xbd40b04de982c2) (w 0x2b526f6c2f91bd7 0xd6c2cb4def93ce 0x37c61db83a68b2f 0x37ce14a80050315)) (q (w 0x251a6fac375089d 0x37de2cf818102ee 0x15026fcc01d05a1 0x134433045418b2e) (w 0x14445b985428b2f 0x213c28e88629bf7 0x10741f184dc9bfb 0x7626ffc35d06be))) (q (q (w 0x7662b2856300aa 0x149a700c6b902e5 0x16ec3304b6b96d6 0xf9a702c6351c07) (w 0xaa4166436586ca 0x9fc6e44e078c6a 0x212c28e885e9b93 0x382e17a890c9c13)) (q (w 0x20e21b9c3730a31 0x2b9a706c8350be6 0x112a707c5c70792 0x239c3244e11883e) (w 0xe4401a48e7967a 0x384e261848e806b 0x2eba70ac2c1063d 0x2cc1904e1784a6))))))))) (q (q (q (q (q (q (q (q (w 0x386e3cf83209c33 0xb2270ec15f129a 0x62e00280b30316 0x160470fc4a10ca9) (w 0x388e12c89aa9c43 0x34524a2c4d31289 0x163c32a4e258512 0x377c0be84f09c4f)) (q (w 0x270607c89c09c53 0x185e2c78617180d 0x278a53cca790c49 0x54c1a84e2b8962) (w 0x338c2cc85689c5b 0x125c5874e2f874a 0xf445944e318202 0x385670a82149653))) (q (q (w 0x582719c1b1063d 0x107c30d4e3584f6 0x21742f988589c6f 0x1f4c24b88429c73) (w 0x2534105834e9c77 0x38fe123834e9c7b 0x14c0914e418602 0x30c2721cca50646)) (q (w 0x319c3f44e4581ae 0x39262148be89c8f 0x1892725c5e31ac9 0x168c6844e4d8a3a) (w 0xff42f34e4f83a6 0x394e1fe8a7e9ca3 0x395607e80fb0cf5 0x394272bc11b091d)))) (q (q (q (w 0xe9455f4e598be2 0x19ce33989ca957f 0x38d24f8c9f10acd 0xc7272dc25104ae) (w 0x8c1664e5d8226 0xb3272fc289174e 0x3986011817b1c6a 0x3572731c46501d1)) (q (w 0x34343294d5d82be 0xe0c4eb4e658de6 0x30c21c1c44b08a2 0x356c3284e6788b2) (w 0x150c182835b055a 0x12042034e698356 0x344461786189cd7 0x120c7214c2f9a96))) (q (q (w 0x37e600f8df88907 0x390e1c583890c75 0x39b6144827b0c35 0x15aa737c17f0439) (w 0x168c4c74e718b46 0x7cc688498f912e 0x1a4c7004e73985e 0x15062a088929ceb)) (q (w 0xb2a73bc0e30599 0x5f471a4e798302 0x1bba73dc2cd05a2 0x1922377c66314d6) (w 0x1e2457ac47715ea 0x39f6452887d0e5a 0x14dc73fcc591b49 0x18d462b863a9d03))))) (q (q (q (q (w 0x3a1618085331d07 0xb9422c80d910fd 0x3a1e13782ba90ff 0x374a6decdbd0bb1) (w 0x5826c7c6351b1e 0x29fa6e9c2f705fa 0x3a2662b861b083e 0x3a2e02880550341)) (q (w 0x3e41f286eb0631 0x3292375c48f0912 0xbe40b04e8d838a 0x20840b687e69d1f) (w 0x3a4e07f87c89d23 0x18d274ac1471162 0x2f941a786510b82 0x17061a7825312fa))) (q (q (w 0x1f325f2c9011165 0xc4c18a81bb01fe 0x3a5e74a86a111be 0x3a4a74cc6030c69) (w 0x14d45434e938222 0x132c3304a878c5a 0x16f42714e9b8b8e 0x173a2dec65f069a)) (q (w 0x3a6c2de835309b2 0x2a1c328862f0caa 0xd3427245bd8b82 0x183c3268a0b1b1a) (w 0x16f42c689e70c66 0x16f62e08a870b82 0xae22e0c58f02c1 0x13a40b68d99134a)))) (q (q (q (w 0x16745d849a584de 0xec42098b1e950f 0x17641be81990a52 0x13fc28185510bba) (w 0x13a40dd89a50406 0x1b843a8888511e2 0x9bc15c86dd0ed6 0x166c4c949a582da)) (q (w 0x2a1e2958a869327 0x1fba58fc59f0fb5 0x1aa6c6c7e30376 0x3a6e09e8137008e) (w 0x1fea74ec1010f85 0x3546ed4e9f81ae 0x81445488b09bb7 0x1d40b689429d43))) (q (q (w 0x3a8e3d587ff01aa 0x3a82752c0750f6d 0x336432e4ea780ea 0x1fcc0b6884c99b3) (w 0x2f965f2865c9d53 0x1442753c1bb1d4d 0xff465a4eab8b3a 0xe344324cb5898e)) (q (w 0xe244324ead870a 0x14146df4eaf8702 0xd8460e8a2710ca 0x12344ed81a11d5a) (w 0x2d9260ec3fd098e 0x19941f64eb181ea 0x80c01e8cc29d67 0x3fc5fb4eb5840e)))))) (q (q (q (q (q (w 0x13fc2f88a0c9d6f 0x19fc39e8625116e 0xa0c5ae4a0d90ea 0x34760e68d1c9d73) (w 0xb4275dc22d0691 0xf242cc4ebd9cc2 0xc17b80e69d7f 0x38640044ec1800e)) (q (w 0xb2c16680231ade 0x2cf26b7c2a9055a 0x1dc33c4ec38e52 0x8ac03a89409d8b) (w 0x33561f58cd49283 0x1e9e3ee87a71029 0x22cc3f7816d108d 0x19ac42d4ec7840e))) (q (q (w 0x15bc6cc4ec98cda 0x2bae1708aea9d97 0x3b360a9824b06a5 0x239a767c1cb1141) (w 0x239e19e84970cce 0x112a768c2890bd5 0x57c4f64ed3816a 0x3b5603a814693db)) (q (w 0x1c3c3bb4ed78222 0x15aa150c2a10bfe 0x3c0ba45ff874a 0x58276cc203040a) (w 0x74418f4edb82ee 0x44e08980089dbb 0x1ace33b86b31db1 0xdca76fc7510a99)))) (q (q (q (w 0x38641664ce599ca 0x3b8e08686709dc3 0x15ea772c52b0c69 0x3fc3e3457b8d56) (w 0x3b9e1f085ca8d57 0x34aa774c24502c1 0x12b41eb4eeb8976 0x101a776c4e309be)) (q (w 0xafa777c5ef15c6 0x151c23c4ef182c6 0x17c45864ef38c96 0x248c57a4b0d87ca) (w 0x54446a4af59216 0xaac74d4ef58946 0x181c17f86369def 0x3bee06f86709df3))) (q (q (w 0x2d225b0c24b16c1 0x3bf62c7865516ae 0x327277fc1f10269 0x104c3004c9d803e) (w 0x1806261848c8827 0x137a780c5351a51 0x4f2781cb8708d2 0x180c3294f05884e)) (q (w 0x3c2613786e89e0f 0x3932785c2ad0ca5 0x8b459c4f0d8cd2 0x140c1be85289e1f) (w 0xf141b04f1189fe 0x3b8a789c5cb129e 0x3c5633b8ee38212 0x279a77dc0db1df5))))) (q (q (q (q (w 0xbfc1a84f17893e 0x158278dc1611e33 0x8a462e45618376 0x23d606788f49e3b) (w 0x279a78fc22f1395 0x3c8627084e30962 0x3c8e33b86af09d5 0x104e2ec84130bb9)) (q (w 0x19f4357877709d6 0x13bc23e4f258cee 0x13ac2fb85d89e4f 0x194a275c73702b2) (w 0x1e47624737894a 0x3ca605e828e9d8b 0x16c42d7837f0a4d 0x2bba293c1e503d2))) (q (q (w 0x12cc32a4aef87c2 0x3cb676281589e57 0x2fda789c4231e25 0x3cbe15e86e30d06) (w 0x137a798c8ed09bd 0x13d428a4f338c5e 0x22a41024f359a6e 0x7ac0f985669e6f)) (q (w 0x17342c88bb69e73 0xf646c84bb78b96 0x58279dcbb71b23 0x32e279ec25b04aa) (w 0x33241658dc51ace 0xaa46b64cb98302 0xab43284cc99ad6 0x35a66e28d689ad7)))) (q (q (q (w 0x35f26e2c4e90bb9 0xe346054f3f96ae 0x2d22605c6b51d32 0x1ad474c8f07071a) (w 0x14fc1c686369e83 0x2d727a1cbcd0c22 0x2d2c2bf4f4584fe 0x3d1e11687949697)) (q (w 0x19f41d887590afd 0x352a3accd990aa2 0x1d247884f498c22 0x23a7a6c67d1e97) (w 0x3b14641402d805a 0x3d3e29c8360811f 0x19ac28e875b1ae1 0x3d460bb8dc68eb7))) (q (q (w 0xb427a9c9e709bd 0xf744764f55819e 0x183c2aa8b849eaf 0x22ca7acca2b0caa) (w 0x3ce24bcc1bb12f2 0x93454a404f809e 0x1f527adc2fb0a56 0x9e27aec7d10be6)) (q (w 0xfac2ed4a819502 0x3d860bf8d689ebf 0x8225bfc1d116fd 0x320a454c1491152) (w 0xf947684f638cf2 0x3d9e0f783229ecb 0x7fc7b4c21b0fb5 0x3dae10f806f02c6))))))) (q (q (q (q (q (q (w 0x1c22540c0a51501 0x9e247cc0e111f2 0x4ea13cc7050db2 0x159a7b6c3230092) (w 0xcf43e24f6f8b16 0x178c2f2843c9ee3 0x3dbe0e68f6e9ee7 0xd3c7bac1eb0645)) (q (w 0x3de629985169eef 0x39b263dc07918f5 0xb7c3f34f7b8852 0x31a616f8c689efb) (w 0x376a4e1c2df1385 0x180c3b24f7f8862 0x3e0e72a870a9f03 0x3e163018a2f02c1))) (q (q (w 0x2ec27c3c0750f71 0x1d43de4bb1833a 0x386e70d831e9f13 0x157602a855d16bd) (w 0x2d7e3e7833d10b9 0x3e2e3e78101107d 0xb427c6c6710ea9 0x1aa46544cad995a)) (q (w 0x18ea7c8c65d1f1f 0x33c6564f9385aa 0x1ba2656c94b0cba 0x5f46e34f9584ca) (w 0x1a0c0fe88b09f2f 0xcbc4528b3914d2 0xb541684f998222 0xc3e18782049f37)))) (q (q (q (w 0x1faa7cec52b0c75 0x32a27cfc82d01c2 0x38d454a4fa18d06 0xc00281229f47) (w 0x3d9c0e685649f4b 0x72c0b045658cbe 0x30627d3cbdd0646 0xaa40b04c1990ce)) (q (w 0x1f4c19e88629f53 0xc00281289f57 0x1ad40d18dc69f5b 0x25fc42a4faf8c76) (w 0x19ac1168aea92ff 0x245456880089f63 0x31ce63985b29f67 0x159a7ccc6671f31))) (q (q (w 0x19b47a34fb58b32 0x3ede73686369e8f 0x197c0d5819f0a21 0x9940678a7c9f73) (w 0x339632f8ce49f77 0x18da649c65f1925 0xa0c1904fbd8c0e 0x208c2b788249f7f)) (q (w 0x9bc1f585dc9f83 0x17a405e88cc9f87 0x3ca42f44fc58bce 0x197c68e4f298bce) (w 0xc7c13282be9a3b 0x10dc1b284389f8f 0x2ace0dd8ab286cb 0x3f26087839b08f5))))) (q (q (q (q (w 0x69c7e5c1eb02c1 0x3f3e0b68aaa9f9b 0x51a56ccad9185d 0x3e3c3974fd181fe) (w 0x200476b87b69f1f 0x214472688549fa7 0x39344034fd5908e 0x352a7ebc7ff1006)) (q (w 0x177c2264fd982be 0x3f7607f89569fb7 0x208a7efcca9103d 0x21427f0c7f91166) (w 0x98a7f1c8030376 0x200a7f2c15d02be 0x8bc3d74cd399a6 0x3f7c3e14fe7904a))) (q (q (w 0x1eac07f87a49fbf 0x1fea7f4cd03045e 0x3f4c41e46ab8d56 0xc8448a81229fa7) (w 0x3fb603a894a9fd7 0x1d46564fef8f62 0x94412b8dea9fe3 0x298a7f9c35306a2)) (q (w 0x34045314ff581fe 0x3fe640e80d71fef 0x32b27fdc14d1929 0x3ca7fec21f19fa) (w 0x30ea079c6a90d22 0x33f44a5469185ee 0x40066808a329fff 0x582801c0750291)))) (q (q (q (w 0x9440b050059ff6 0x400e06b9002a00f 0x4ba804ced50f61 0x4043e240ef81de) (w 0x236e17c88daa017 0x207a806cfc11055 0x3f04325500f88f2 0x383432450119056)) (q (w 0x332809c839106e 0x4d609a81390856 0xb3407480b31605 0x405e14490159cbe) (w 0x76230bc15f0c2d 0x2a520ecc59b0b02 0x9c4e350199cb6 0x51280dc2d108a2))) (q (q (w 0x1094432501d9a02 0x34542f5850b1172 0x10a4522501f87fa 0x14fa810c8b906be) (w 0xbec56a863508ce 0x15a40f9834ea047 0xe9c2b45025839e 0x409e0f6806703ea)) (q (w 0xd3a77fc34d1dfd 0x3241585029833a 0x40ae031813a8193 0x38a60ae8e291545) (w 0x3894816c50d09e1 0xa241668a2305f6 0x1b9e37387c4a05f 0x408e5548a972045)))))) (q (q (q (q (q (w 0x39fa815c1192055 0x2162703c2fb1c0e 0x1f2a818c85d1476 0x215a819cf5d10f6) (w 0x333281ac8090376 0x40de3d08bb5004e 0x40ee2259039889e 0x3e8a7cbc15d1f2d)) (q (w 0x38d27d1c2fb1c2e 0x387281eca9519ba 0x40c442d4e1d84f6 0xbe40ae8e80a063) (w 0x173c45f8d7c9d03 0x3d140b0858f04a6 0x16742de8d271a86 0x12047d2503f8cc2))) (q (q (w 0x185c0b050418262 0x44440f50438b7a 0x411e0a290458ff2 0x1952629cc531a95) (w 0x229c82345538aa6 0xb2c8148a94914f 0x164c20f8a44a053 0x411e32986550c32)) (q (w 0x2a5481182a90529 0x266c7088618a047 0xbe472f80089c23 0x3d1451a81610f42) (w 0x1442d38bed0abe 0x412645082890642 0x19541a990410011 0x38441c18652a083)))) (q (q (q (w 0x406612b9018a097 0xb34168819d1c69 0x14bc449504d869e 0x4102827c15b04b2) (w 0xc840f581ef0176 0xa2476788a1146a 0x41460f98262a083 0x1ff2355c6ab2011)) (q (w 0x16c2829c7c30202 0x14ac6d24c7398e6 0x35b66b68dc6a0ab 0x371a7e8c0751fa1) (w 0x35c26f9ca951be6 0x1efc3db87b90ade 0x214471c805aa0af 0x15bc69e505990b2))) (q (q (w 0x211c2f98cf29a7b 0x33ce424884f1096 0x416e52c886f0f91 0x244c82ece1d02c1) (w 0x2e9c0be82891552 0x417e2b787989227 0x41860be81a70a21 0x20fa465c8cb0409)) (q (w 0x254478f5063937e 0xb4c2868d149e3f 0xd60d68034a0cb 0x394a0fac1f51d7d) (w 0x7e43d34e53898e 0x3afe1598f7e8f4f 0x3f227b0c65f1ec1 0x16f430b4f7f897e))))) (q (q (q (q (w 0x21de2d088769f93 0x3a1270cc0b51c31 0x19b44514e8582ba 0x32e62d28cb89147) (w 0x35c27adc5371eb5 0x197c6b44d718cd2 0x3a062de8e809ad3 0x37fa833c4ab0ca5)) (q (w 0x2e40c54dff8836 0x13062608c868317 0x3eba643c35d1e01 0x55c2934f0185fa) (w 0x39fe17d8e7e8a4f 0xd92241c4830645 0x198c6394365897a 0x3ebe304906698e7))) (q (q (w 0x3b5a1c4c38917b1 0x5747804bd9897e 0x38f617a8e3c9daf 0x2baa25ec4bd1855) (w 0x19943b14aeb8cd6 0x30ae12a8f3a8ec7 0x21ea780c94d02c1 0x3cee41288211a76)) (q (w 0x416642d90591091 0x102420e835f1741 0x38e44fd4ba192ba 0x582833c85b1066) (w 0x3f946f3506983de 0x41b60f581daa0d7 0xd426d3c2571b4d 0x3a3c826506f85ea)))) (q (q (q (w 0x56c81f8616a0e3 0x41c654b8e1d20e2 0x3a3c1668dab2035 0xb342db8cda9b57) (w 0x3f246d582f51bce 0x2ca266dd0710cc2 0x16cc2fe85fb05e6 0x2ca631186290b5e)) (q (w 0x33c36c8ec50291 0x99414c82cd04ea 0xacc5ed85d907de 0x1e6c3b6865d0d52) (w 0xcfc13a4dab85aa 0x2cbe03a8b2ea0e3 0x400c3dc50739a7e 0x41d659787a4a007))) (q (q (w 0x15bc4e9812b0c8d 0x41e659787b6a0ef 0x41d483c90771055 0x1aa483990031466) (w 0x41ee43e865d0f12 0x2aa483ecb2f0f69 0x41cc3549003111a 0x1eea83dd07b0cba)) (q (w 0x41ee83d907f965e 0xbac17980590119 0x1a2c07880d301a2 0x8bc43e8fef1476) (w 0x20d43d8883300ea 0x1a2e83d88390f8e 0x2cbe3de8b2f106d 0x3e0c804468b8d16)))))))) (q (q (q (q (q (q (q (w 0x3cc35480d3079e 0x1d4117865d1fde 0x1ec4419845b08ba 0x2cbc34584590f8e) (w 0x13a4572907c81e7 0x3fc6d58a9720f2 0x1aa444190751466 0x41fc079865d20e6)) (q (w 0x3f44b7468b88b2 0x16404690090446 0x344078868f0d06 0x229417582f301a6) (w 0x1ec403a8a3b1296 0x176c838901280b3 0x1c2c36c83f10936 0x3fc72a86790e36))) (q (q (w 0x11748048ca901fa 0x1a0c3c4876d08b6 0x1e6c02c80d301a2 0x1d44a588a510fa) (w 0x38343e388350f62 0x2cbc159868b1072 0x405a02cc15102a6 0x2c0c3d5408d9bda)) (q (w 0x2294341814900ea 0x3c45818e9e81e3 0x1a0c51980f901fe 0x5440a988a520ea) (w 0x2fb404640f180b2 0x33c3558661205e 0x1d4452894b0d06 0x54402c80f10f62)))) (q (q (q (w 0x17542a8405982a6 0x7bc56c89aa811b 0x3c6688832320d2 0x22943418a332011) (w 0x7e470e80f101f2 0x1eaa175c05902a6 0x41d407f8e9f1fda 0x229434186ab1466)) (q (w 0x5440a982eb05e7 0x8146b88f8885d7 0x41a417c834f043e 0x28cc07c83230362) (w 0x1a0c480875d2006 0x229432e887d20fa 0x17562b681f920d6 0x28ac4cd8db30c31))) (q (q (w 0x1754688468b8942 0x3e422eac1f920d6 0x1f1c3d8882d00ea 0x2a5c835868b0baa) (w 0x16417581f91552 0x54c179815302a2 0x40b416942eb82a2 0x128409180b32082)) (q (w 0x1440ed81ef0caa 0x175614488a10642 0x1234244828b1b05 0x1754179468b8bde) (w 0xbca347c66103f2 0x1a3c54b8aa92092 0xbac330815102a6 0x296202cc05903f2))))) (q (q (q (q (w 0xcdc52042eb81ae 0x1a3e24a8a7285e7 0x1aae2958c8f20a9 0x54c38dcffd069d) (w 0x25e202cc05905f6 0x8bc3db4979866e 0x290683781609357 0x2b6646d8a739266)) (q (w 0x28ea339c67313a5 0xd4a6afc6ef1abe 0xe9c4f84dab843e 0x1ff424b87c29b67) (w 0x3e0e22c88829d3f 0x37f272ec2871cb9 0x38327c4ca9f1476 0x4d407c88831466))) (q (q (w 0x2b2422984b91cba 0xb5450884e309c2 0x2294341835105ea 0x12b478284de9593) (w 0x1ae435e81c29e0b 0x403c0ba80450a8e 0x33f424a8205040e 0x2c7828361142e)) (q (w 0x397409a80f911ca 0x16c4292851d01e6 0x2cbc56483cd0b66 0x98c0ef81f103d6) (w 0x284418482b303f2 0xd4c10f82f505f2 0x23c453389230eba 0x21f43bd906707da)))) (q (q (q (w 0x5d602c835105aa 0x5d22a3c0d71ccd 0xbd417c8353200e 0x32a20bac05906a2) (w 0x21143ea86bd80ea 0x1af43e84ac98f7e 0x31ca7c8c7bb1082 0x116451d4fed879a)) (q (w 0x20243bc88449fdf 0x2f6441650099fde 0x21023d8c7b10ff6 0x1ec480488050ef2) (w 0xbd40b08251165e 0xd441a982d505f2 0x2294341817500b2 0xc8c08d80f282eb))) (q (q (w 0xd4c17c826303d6 0x5d402c81f906a2 0x2e12079c0591fe6 0x3fb23bcc4e11122) (w 0x1fec271845b0666 0x357c51d8fef08a6 0x20e483989fa8667 0xb5410f90670666)) (q (w 0x1dec3ae835106a6 0x1640798b2f10fa 0x1ec652c87d48667 0xcce02c8ff30665) (w 0xd4c7f98bff1d35 0x3a3c7cb8160965f 0x11b42138b2e97b3 0x1f4425184df142e)))))) (q (q (q (q (q (w 0x201450880d714b2 0x5d402c8333106a 0x2b6407988a50d06 0x69c73f40f380b2) (w 0x306c079417582ba 0x1641a840f380b2 0x16248348f008667 0x194a213cd111ce6)) (q (w 0x314a508c4df1336 0x12ac30c81611a1e 0xccc17c83531422 0x3ce02c80f320de) (w 0x236c199c93302c1 0x16483780f30c33 0x2852079c0591836 0x7ac6f64a1580b2))) (q (q (w 0xeb435d4b2f9142 0x6ec4e5854f1db2 0xf3c47546bb8ade 0x17f42fd85250a46) (w 0x20044fd8b290ec6 0x20244018da10f56 0x1dec3ae87fb100e 0x17ec35d476390fa)) (q (w 0x37f4292851d0a46 0x21f43ae8a9f1106 0xfb44788a670e9a 0x3b2a594c45911d7) (w 0x218c426856f140e 0x1d740dd8cd91652 0x281e533874d10fa 0x215442384590ed1)))) (q (q (q (w 0x15bc6b84a07940e 0x20e441b882f1062 0x281e43e875d140e 0x3b2c45e88bb0e71) (w 0x1d43df47398ade 0x21f43c4875d0e72 0x22cc27b8a670e9a 0x22ee41483ed11e2)) (q (w 0x56463983cf0e09 0x17f42fd85250a46 0x1edc22c89fb153e 0x22ec42a88571062) (w 0x1dec3ae82b3140e 0x400c41948bb90fa 0x229434187631176 0x2a7c28e88208ec7))) (q (q (w 0x22ec22c881c9177 0x1d8c55488251052 0x17446f581df04a2 0xd4416a8b2f043e) (w 0x3cc50a805906a6 0x1d8e02c8a1514e6 0x31c40ac849b0e09 0x20c622c88309177)) (q (w 0xd4a45ec1f90b4d 0x281e83788a11f96 0xb543fd8f83100d 0x281c1a98c530be2) (w 0x1d8c1a880f3142a 0x33f445940f380b2 0x220a539c3ed11e2 0x94453988551062))))) (q (q (q (q (w 0x285483780f302c2 0x17c410f835105aa 0x1d8c02c835318a6 0x1f2c083883a81e7) (w 0x20a4675882094e7 0x39344174b29904a 0x1dec59488371066 0x98c60885f110fa)) (q (w 0xd4c16a900703f2 0x2aa402c906f06a2 0x186450a876301e6 0x1f6a02cc05920de) (w 0x1641a780f3848e 0x1df443d461985f2 0x168c48d47639ae2 0xa1c004477d82ee))) (q (q (w 0x15bc2f987629237 0x25ce2748972942b 0x2ca60c085a51bf5 0x3cea597c1d31e01) (w 0x2ffe6b8876110ea 0x20845ff856f1055 0x1b5e00086d697ff 0x2ffe4118bff1049)) (q (w 0x13a42b7874b1ae1 0x116441c8835105e 0x20d622c88328e97 0x24325ffc21f17fd) (w 0x87c3a581b1129a 0x1d2e5ff8831106a 0x20d654f8f891c11 0x38325ffc459105d)))) (q (q (q (w 0x2ffc28e862508b2 0xb54675d067106a 0x21f43bd874b069e 0x1d2e41480590fb6) (w 0x200c3ff84591429 0x20043fd8809100a 0x357e07f8a32942b 0x33ca6d0c88d1c1a)) (q (w 0x3684679c84f066e 0x116441c4da1a066 0x2ffc6b8856f1bdb 0x28ca6d0cda11062) (w 0x1a0c6d088331a06 0x22943ae877b0f12 0x33aa50aca1510fa 0xd3c16a887d0ef6))) (q (q (w 0x3fd250aca15043e 0x20dc40387d301ae 0x1d2e0a8874b142a 0x16450acdaf0fb5) (w 0x2ca43ed474b8e96 0x1643a58aa909ea 0xbac3e746198c32 0x15062a089468e97)) (q (w 0x1fea675c90b18e1 0x1f1e22c87c7066e 0x1fee02c8bc90fb5 0x91c52046198c32) (w 0x1643ed4da18482 0x382669587da9bf7 0x186402c8da10fb5 0x20d641a90309b43))))))) (q (q (q (q (q (q (w 0x186630c8da106a5 0x1f6c6d0c24d06a5 0x377c71e8ba69c1b 0xa243ed80f51c4a) (w 0x24343ed4e7f8cc2 0xd346e4890c9db3 0x372602c86190fb6 0x1a3e3ce868f137d)) (q (w 0x20c46f684530f8e 0x1f2a3e3c7690a3a 0x20be41787ff05d6 0x1d2e419874b1005) (w 0x20dc40382eb0fa5 0x1a0c417874b0f8e 0x54443e88a50f12 0x1f6c6d7834f05aa))) (q (q (w 0x18646e480591cfe 0x18661e8870485d7 0x1643ed8d2b05d5 0xd44705835285d7) (w 0xbac02c87db0e97 0x167c7148a9485d7 0x13c433082891c4a 0x1fec17547c7952e)) (q (w 0x1fee7528cac85d7 0x21f43ae85af0ade 0x20c67f887bc905f 0x415a419cff10f69) (w 0x1d7441888331fe2 0xd343ed815310fa 0x2e541b04831843e 0x138c26f84ad0946)))) (q (q (q (w 0x54c7fe4dc9941e 0x2e426f6c34f06a2 0x1a0c67e8263181a 0xbe417a9007114a) (w 0x582606cded17ea 0x1a0c0a380f91722 0xd4c0a98cfd114a 0x37b417a82f9181a)) (q (w 0x377a5c8c7db17ea 0x303614484f11c3a 0x37b6424822f0f69 0x39fe2f984e91b79) (w 0x33c1058bdf0639 0x243413d82cd0596 0x33c5ef431d869e 0xc7618e8b9097bf))) (q (q (w 0x12c1618ca30105 0x54c0e28323063e 0xbac48683531c2a 0x5840e2883508a6) (w 0xc7416a82f505f2 0xd8c58b4ca39722 0x27c0698674962f 0x1bc36081470292)) (q (w 0x153470a8045037e 0x15bc0ef81c514a2 0x2154705816109d2 0x217c431885b109a) (w 0xc7417a82f91946 0x197453386a90e9a 0x6fe5c881f90612 0x2e9c108894d1bbd))))) (q (q (q (q (w 0x6fc71286610512 0x6fe5c88daf09e2 0xc766e3819d1be5 0x20c61a7883106a1) (w 0x2e463ff8cf30f95 0x15bc4008a590f99 0x1aa40a88b911ae2 0x21f43c4875d0cba)) (q (w 0x17d62fa83589947 0x13fc2b883d1001e 0x16cc4a585d91542 0x37f43df84e91ae2) (w 0x328c4308857109e 0x21f43ae8431019e 0x1dac82c879b0e7a 0x37f45554cf394ce))) (q (q (w 0x382e4308857109e 0x9f46798dbb1769 0x92c10f82eb04ca 0xda213ec1bf121a) (w 0x31d427f837d0e22 0x200c274888700e6 0x216442888490f72 0x298c4a5879b0e7a)) (q (w 0x31d46518e0a98eb 0xb3416580cf02c6 0x20c4125843104fa 0xbac10f879b0e7a) (w 0xd3c4148351037e 0x9f60a88dc88497 0x54434783371eb9 0x20142d683cd09c6)))) (q (q (q (w 0x1d742f98d3d10a6 0x189441a84530f12 0x2962418c87d0ef6 0xd8c7ae844f019e) (w 0x20242748aa104fa 0x1894418886110ae 0x197435482eb0a3a 0x1e6c39e887d0ef6)) (q (w 0xb540df883508a6 0x9f45c848318496 0x2e46229887d0f12 0x1f3c2b9849b0f31) (w 0x116c134827d0f1a 0x214482c88030c4a 0x20c442c885d1c72 0x114c0b081df1722))) (q (q (w 0x299c41a877b0ed6 0xb540df82eb10fa 0x20a412582f905ea 0x17c47288e9e8497) (w 0x35c213ec6470c96 0x1ec224dc56f18aa 0xd441688151019e 0x1aa4480820302c6)) (q (w 0xd540a987be8c97 0x40d4325821f045e 0x54c417464b9012 0x126c1a881531356) (w 0x1d7432e851d0c96 0x33c437464b90fa 0x330416688450f63 0x2024278890d04fe)))))) (q (q (q (q (q (w 0x20be32e86a9069e 0x330416687b11079 0x2004278890d04fe 0x1f6c417849b069e) (w 0x21f4354875d0c96 0x92c0df82eb0cba 0x1ce419a8c388937 0x1ec441d43358376)) (q (w 0x243413f8cc1059a 0x174410f83350fb6 0x1d443c4834f0d52 0x3acc32e887d12a2) (w 0x126c42787ff108e 0x92c0df84f105d6 0x191c72c883a866b 0x126e19b8c71092e))) (q (q (w 0x20fa325c1bb1871 0x9fc66082cd0f62 0x1ec640184f1121a 0xcdc1a881510f9d) (w 0x87c3d887db0c96 0x1974354885110ba 0xbac19a834f1006 0x138a19ac24b037e)) (q (w 0x1da42d98453079a 0x192e43e875d0a3a 0x117422d81570d75 0x1ffc42388eb0e72) (w 0x1e243a6864b109e 0x21f453389010eba 0xacc48687db0cba 0xb5412585d1037e)))) (q (q (q (w 0xcd41a6821f05ea 0xf94612844a82af 0x17c472887fd167a 0x1d8437b88750c4a) (w 0x230c6b884530eba 0x192e2b7851d05aa 0x12662fd84990c89 0x11e21e7c3cf0c31)) (q (w 0x1c2c3fe8101072e 0x17c4321845d1ca2 0x1bdc43a86250c52 0xf3c2d6875d0ec2) (w 0x15bc19f81590cfa 0x126413e864b0476 0x54c0a887ab0f86 0x77c2b7851d05aa))) (q (q (w 0xd4c17c82f502c2 0x55c12584f105d6 0x56213ec1bf066a 0x54c3d5823b079e) (w 0x17ec2fe845309c6 0x16b43128629079a 0x1e3c4a888750b5e 0x5840ef827d0f22)) (q (w 0xbe417a82d5037e 0x8ee2b7851d066a 0x1f243d2808b1161 0x1a3c0a98151066e) (w 0x39441a984530f3a 0x1e242d786250be2 0x1da44a886a90ef6 0x8ec759865d10fa))))) (q (q (q (q (w 0x92c27882eb0ade 0x14740ab833505aa 0xcdc24b80ee8117 0x5443e6811120b6) (w 0x17c47288353107a 0x1aa434e877b0c4a 0x200432e887d0ed2 0x6fc27882eb0116)) (q (w 0x55c19a82d50496 0xd4a045c82b0a3a 0x1e2424d87cb02a2 0x1ffc423856f10fa) (w 0x13c4175808b109e 0x22e0ab824b037e 0x3be72883fd2041 0x125c0838ef314d1))) (q (q (w 0x217419b80ef107e 0x248c43e878910a2 0x1d445940ef94ce 0xd4c10f82410fb6) (w 0x1f3c7fd87b902a2 0x58432e890101de 0xbe404588511006 0x13c4175833505ea)) (q (w 0x38ea045c24b037e 0xcdc63886471cb2 0x5441a840ef8fa6 0x3b2c27c8cd882af) (w 0x9042d787db12fe 0x5840a88353043e 0x3bc0ab82f505f2 0x21f44a887510f12)))) (q (q (q (w 0x15bc40382eb1d66 0x2134431885b10aa 0x6fc278824b0116 0x3be7f2831c8117) (w 0x3fa40a3423b869e 0x1aa4125ccfd195a 0x1f6c1a881530cba 0x9f604581bf1b5e)) (q (w 0x20142f9888b1fad 0x17cc413433585aa 0x252476a87b4867f 0x54c19f86250a3a) (w 0x21f43bd865d0d52 0x6fc16a808b142a 0x16b219fc82504fa 0x147431285b31e3a))) (q (q (w 0x1f2c19b86ee8933 0x125422e84991096 0x114c27184df079a 0x21f43bd82d5106a) (w 0xcfc19a8eb312a2 0x208224dc1bf04fa 0xb1422783630a02 0x9040e4821702c6)) (q (w 0x221424d87db0b46 0x58441a84531d66 0xbe417a82eb0116 0x1bba162c27d05aa) (w 0x1f3c26f8337092a 0x20d422982c510b2 0x6fc13e82d5066a 0x2732162c82b067e)))))))))) (q (q (q (q (q (q (w 0x51c06783fd01f2 0x54c67e894b1d2a 0xcd63fc865d0d52 0x1dec27183cd0931) (w 0x21f4229845d0eba 0xb543ff833f8ed2 0x17f462e88ba8933 0x220c29285230bf6)) (q (w 0x126e43e8789153e 0x17f462e822918e5 0xf3424a864918e2 0x117422d84e309be) (w 0xcdc0ef849b08a6 0x1e2419f87cb02c2 0x8a6759887d12a2 0x118c6ab8eaf09c5))) (q (q (w 0xcd4114849888b7 0x9f417c82f505aa 0xb146d787db05d6 0x20ac41281bf0116) (w 0x8a60ae8f50837f 0xb543ed833f1041 0x55c41281511b5e 0x20a4415808b037e)) (q (w 0x34fc83b87a48117 0x8120abc7bb0f6e 0x3e40ab822f1136 0x24043548789028e) (w 0x55e67e865d10fa 0x2aa43ed882b02a6 0x32e20dfc8250116 0x2ca42d282f920c2)))) (q (q (q (w 0x22c55484f5037e 0x1aa46808146837f 0x54c13eccfd0cba 0x3e5a0dfc1bf0fb6) (w 0x34ac0df42c585f2 0x3b3c00441bf8116 0x387407280e302c2 0xa242d2902f1c52)) (q (w 0x1f6a19acaa90cc2 0x54c32e86a90496 0xcfe1fe84888497 0x99441e849715e9) (w 0xcdc07f8e9712ae 0x1f1474a86a111be 0x126607f831488bb 0xcd4125449b866e))) (q (q (w 0x92e175808b037e 0x1efc11780751195 0x1f5481a80ff02a6 0x114230cc85d1012) (w 0x408416185e70a16 0x1174321c3fd203e 0x1fe4554866119fa 0xcd43ed824b02a6)) (q (w 0x1864175808b037e 0x6fc19a8aa90fb6 0x22c69582eb0116 0x20aa125c351037f) (w 0x2aa43ed882502ae 0x32540b041578116 0xbd40df81570c33 0x18620abc24b05f2))))) (q (q (q (q (w 0x9f2324c2f905ea 0xbe417a81bf0c32 0x55e0ab87db0496 0x20ac67e845d0ff1) (w 0x2aa43218b648497 0x9f4324824a84fb 0x2aa419a87db06a2 0x6fc04582eb02ae)) (q (w 0x220abc08b1a56 0x45c782840b16ce 0x7ac72e81350236 0xbe417a826303e2) (w 0x40140a8835106a6 0x5441a882f505f2 0x55c04582eb066a 0x149433c84ea837f))) (q (q (w 0x18940dc81b30622 0x3444598205028e 0x1dec3b582d501a6 0x32b44a589010d52) (w 0x17cc32e887d14ce 0x6e60a881568367 0x1fe45f281b310a5 0x6ce3ed8dab19fa)) (q (w 0x20243df822f17c9 0x33f441281b310ae 0x6fc0dc87db09ee 0x6ce0458aa90116) (w 0x22c0dc82c51481 0x55c0d98ffb037e 0x40d475088448367 0x339c1b0424b9012)))) (q (q (q (w 0xb0c0668d2f13c6 0x22e42f38d150802 0x248c23b883c8623 0x12541e686a1113a) (w 0x3e409e84e30296 0x4d406683e515da 0x33c16180e30bd6 0x1794832414b9e0a)) (q (w 0xc44285814b08a2 0x98c0f88f051172 0x9f467e82f51552 0xd820a5c66105f2) (w 0x52c1a9431196da 0x22c17583510ff2 0x52e3ed8fe70fb6 0x52c3df822f0495))) (q (q (w 0xbac1a8827d19fa 0x52e3ed808b1552 0x20fc1a9821f1d4d 0x52c40188510f72) (w 0x2aa43ed835104fa 0x29020a5c2eb0116 0x6cc0a58da71ff6 0x34ac0ab81bf0372)) (q (w 0x1f6a045c8290116 0x114c5cd414b8e36 0x173a0abc5f31476 0xc8c1f990691416) (w 0x349c0ab8f91139a 0x252c0a380cf01f2 0xbd417c834d19fa 0x2294341814b05aa)))))) (q (q (q (q (q (w 0xbac3ed8a670ed6 0x17dc13a414b8116 0x1b641f285dd17b6 0x3e407e8679139a) (w 0x51c067809f01a6 0x2b2427480751296 0x213c3ea88610f7e 0x1a0c3b5814b10ae)) (q (w 0xacc3ed88a514ce 0x22c1758a970612 0x22c56c815302a2 0x176427487fa8297) (w 0x55e533876b0be6 0x55c3e8849b1009 0x9941a7821f1066 0x1974342897d152a))) (q (q (w 0x33c81d41578fb6 0x1a0c51d8453203a 0x3f7442941b3914a 0x6cc0dcc7d1100a) (w 0x1974342815705aa 0x55e0a981510fb6 0x20243ea8fd10f7d 0x1a0c0a8815302ae)) (q (w 0xbac54b87db114a 0x22a0a5c14b0116 0x9d20a5c14b15b2 0x13a42ee8bdb0bf2) (w 0x1b644e6885507ca 0x3f44218679152e 0x34406980f901fe 0x252c0a38ca9019e)))) (q (q (q (w 0x299c03a86830ed6 0x54c3e987bd114a 0x22c17582b302a2 0x1f8442f8ad910c6) (w 0x2b94045814b109a 0x1af43d540fd8116 0x3a520a5c7fd0f86 0x2294341814b19fa)) (q (w 0x2aea0d9c15302af 0xff434581bf944e 0x2a5c27881b30497 0x22c3e387db05d6) (w 0x377a07ec15101fa 0x3f456c427d84ca 0x2f240458ae50116 0x3994825408b8116))) (q (q (w 0x164c834831f0586 0x3444739815b069e 0x3f670e80f1185e 0x33c80c8fff0fb5) (w 0x3f4687834d209a 0x3a3a175c08b1bf6 0xbac19ac34f1bce 0x22c6fd80fd1a1e)) (q (w 0xd4417c842685d7 0x22c175835320de 0x109e82081da85d7 0x22c17590490cc1) (w 0x58417a903c85d7 0x109a22ece230c2e 0x2284278832100a2 0xbac22e8a970512))))) (w 0x2eb8116 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,13423141001),(21,693273021172001792512732831754),(22,10035389104203581497358),(23,62870636635062723996123271),(26,15637487750),(39,8781708622316568699019),(44,614085362764612987158837051439),(45,13651113095330943262770),(61,1697181528371671154694),(66,11678122127),(67,14362787991),(69,76171477220687430374391902),(70,109412029908191688335450154),(71,2398310943704054120463),(75,435806883542358030672054009992),(85,127242468005662085500534803),(97,7121280982050149761170),(98,8117409665079062012051),(100,9002970475858109022365),(117,129207314825421),(118,134156727574675),(119,4908937404822658870526732519456912),(120,5132063721132004198084110382956698),(121,106114751733806),(122,16040878255),(123,1116994424628740273),(126,344406966300796463449908116071573580341422),(137,842259452384067718),(138,120407060603014),(144,102265051635847),(146,119859250954395),(147,1753183),(154,6641548528797816602764),(165,86446239720617425618026543),(171,65893320060433425272389679),(172,222104838832168),(180,13208413748962376736809),(186,76171514204247570341306537),(197,69520023853914703256576147),(202,891425031574052344718489616454),(208,1094495120404332698),(217,539800194662136166444155256879),(220,777499493317219479498777313327),(223,9298276039463033086162),(236,76473450479738993033724076),(238,589330187723269991831885406374),(250,138554573168781),(276,8929061902373466005673),(285,4908937404822917133951513866387600),(287,33851841631294956146851856),(293,41875712506513727203578876721913847964),(303,7084382987553988771984),(315,34456378341592113233592338),(316,282275719203508000156018958354),(318,9298276039463032750131),(336,297140974715081595626671513649),(354,8929264569304701395113),(373,5030607101226189814163490309406814),(377,562997786136887325),(391,91276150149420264703877134),(392,69823657410009293121011916),(398,599232499111769452597506089134),(409,1085473625149341856),(410,106115154444460),(415,8966117539901095993546),(428,3173218324833016274950),(434,6936839127603273488371326264623110),(441,8781690634858845749382),(449,8191349782456284315798),(452,1135044011537080521),(483,8154384215269987958920),(487,1824019977129828369),(491,14228791441),(499,27506272503542194532073478),(502,28455207006),(521,921139219441970303187357696050),(542,9187577560622870315190),(554,1824024375511933004),(555,9187577559523627040977),(557,76171292753258789115003036),(560,136903762043084),(574,9335174031210683580598),(577,995407130629849244),(578,1085496717980590253),(584,8670960626972128403595),(588,1414163272303001629),(589,1414199006430904349),(594,139103053766856),(595,139103993290957),(606,34760233285634986286137366),(608,391843957598208014),(640,13208413754460270542886),(659,911232676960712175905661231149),(672,5111781311226268831380319266767016),(675,1540297600732454999),(681,1139542113136697564),(686,15906463915),(688,38689574254271261716135983),(690,8670987650767372263578),(701,33853944816841031007174696),(702,37480722275684918531293224),(715,15973687457),(734,139104932995265),(736,1139543212782157992),(746,5132051340824916979570389510635676),(762,299616854830424242736373227526),(767,8781708649257690808459),(768,120960977617050),(777,1121515068766748853),(778,1139545409590984885),(779,1139547061408899245),(780,869293695404605585),(807,626472924403076050965243756749),(814,28992077918),(823,14757976291497346990144),(824,213856219643910),(825,309521584070648513798452412464),(826,218254266155014),(827,213308745809960),(828,222652312666118),(829,224851335921670),(830,224853617901608),(831,3449143),(832,37783101309046965024546833),(833,3514655),(834,3547451),(835,3121523),(836,1116998822675218605),(837,4929185149688613447311567464358044),(838,3481873),(840,1139547609419407541),(841,216057524879400),(843,3449113),(844,1062179152879045114432671850506),(845,3416349),(847,10589007621190972997680),(851,9187573042176412975271),(852,3547423),(853,9187564045425672986807),(854,220455571390504),(855,3187043),(856,3187015),(857,6125540256393235927987932551790632),(858,1139547611231617208),(859,3186987),(861,275403362341466700853890314268722080336439429663416360),(863,218258695880776),(866,2711851),(867,3383599),(870,166582320021518),(872,91580853747288713860874288),(873,9335174029561080512725),(874,3186995),(875,17531416866987303042629638),(877,3383607),(879,3121473),(882,3547447),(883,386275075358347699330218319898),(884,4722789854223926706202),(885,4503239691824098032424754027577386),(887,4612231017210527318076),(889,136355885244595),(891,3383643),(894,1292603466162044976),(895,3547457),(896,3318099),(897,3099395317538511470598),(898,222656742391880),(899,130307833077937),(900,157236001693722),(901,224306009833544),(902,576509136654090295),(903,1842034374364004401),(905,3911088087781599674378),(906,106114953126033),(908,5111781311226268831380321414504648),(910,3088727),(911,1544798451580813394),(912,3449175),(913,3514711),(915,2842945),(916,2842911),(918,3514715),(920,5111781311226268831380321414512840),(921,11585118278274758623261),(922,837771247530205330),(923,139104597270728),(925,3383655),(926,3449191),(927,31133455732197912253612054),(933,106115154436256),(934,3416427),(936,3481963),(940,492749472607348385689250130003689879191592),(941,7627097171416228316220263823319101),(943,13651153631026661179442),(945,36574286196933771584536624),(946,9003105606939157643476),(948,38690090848697360352739384),(949,3416435),(950,3449203),(956,599230082514666465032343814304),(958,8670811988390934077609),(959,11806492703664504242205),(962,23287824478),(963,8892402621749313249456),(965,38690238422652149052440636),(966,36573880323514957748928556),(970,576512433712496688),(971,3383667),(972,4722929496601989464156),(973,28186771550),(974,4612194984016132948048),(975,1053937981860438171),(976,1035943925054292115),(977,116011027546259),(979,1080969473349263407),(982,14832836817),(1003,819750799357165583),(1004,1360113478899417105),(1006,1080943079768596527),(1050,41875712504042078660114793304267882552),(1074,1094495120471548102),(1075,3383583),(1076,1292603466162077752),(1077,176477924704278),(1078,1396163716999209010),(1079,157236270161942),(1080,783720353071489158),(1081,12550815771),(1082,3449209),(1083,8966176093294126874824),(1084,3088687),(1085,13872496542763753201752),(1086,27717009502),(1087,4722911475605000609830),(1088,13872528070710125060161),(1089,4722911482202540408888),(1090,3481959),(1091,38689869460746878073749542),(1092,100617260703894),(1094,4464634545523806421080),(1095,74962256325246109491986630),(1096,119311240405195),(1097,76171219038350535755694252),(1098,238050575859726),(1099,1058448728514674830),(1100,11142297321521979711530),(1102,309519165923712734181814820878),(1103,12550750235),(1104,133603213631658),(1105,1441214007528063023),(1106,28723642462),(1107,981886981938855958),(1108,3468199578132176617486),(1109,8855139778499468304443),(1110,792347517355773034457530327096),(1111,100617260548135),(1113,11142315338119512449038),(1114,1094477525801844870),(1115,11437526296992653131814),(1118,1080995317913796655),(1119,999917328803635350),(1120,316949224232551299505336025136),(1122,126457864577158),(1123,1062978716488294539),(1124,1085496714558021771),(1125,3468204084480851525646),(1126,837771247731761298),(1127,139104596893867),(1128,4611978784841981575194),(1129,1139543212648366292),(1130,120960977207450),(1131,1139547611231568050),(1132,1121530463808848073),(1133,1085473625350676640),(1134,1085489570484134048),(1135,3416379),(1136,2580767),(1137,549711876443407393187007512634),(1138,102814874558598),(1139,4612208486017445404701),(1140,1121522765482574024),(1142,16980353224),(1143,1139531664957218976),(1144,3481903),(1145,28714386544804445347258382),(1146,1396217599444312102),(1147,2810143),(1148,391843957598208026),(1149,69519986937908557633470598),(1150,4722789847075960176654),(1151,38689426680315922522431502),(1152,3547439),(1153,1697883450952171534),(1154,1544761063621574670),(1155,106114617548960),(1156,9335052420824927125704),(1157,3416445),(1158,106114953126063),(1159,213310893555784),(1160,1949911),(1161,601708682750001224707623805102),(1162,12550815883),(1163,842269349062525062),(1164,8191340775807120490643),(1165,842273747645841542),(1166,1062978718233223343),(1167,132504104665263),(1168,34758794281953105021190166),(1169,3416411),(1170,2842967),(1171,136352327803005),(1172,9335174030110299455672),(1173,139104395960529),(1174,1139547611231748312),(1175,136352327802993),(1176,9187528005075795230806),(1177,132504104575136),(1178,14631485535),(1179,1044962120432017583),(1180,1040432130981970062),(1181,8929260079443331440723),(1182,1134992872366907451),(1183,8486340029205837258813),(1184,38689094508318756245258257),(1185,3468204084480583057422),(1186,72846562286359978792247457),(1187,74962293218737005958398120),(1189,70375052591118),(1190,102816619602090),(1191,1085498366644265136),(1192,3481969),(1193,1135039063399211180),(1194,3383659),(1195,94905289007684416478355482),(1196,136351858475181),(1197,11806492703664302841873),(1198,8634076146023963771018),(1199,1400682712608161842),(1200,1035929631336022183),(1201,4612208486566060326968),(1202,287236849347453308771902996502),(1203,12550750259),(1204,12549775403),(1205,102816753819802),(1206,1116998822675251360),(1207,1918659564040838266886),(1208,32340684347767820887670790),(1209,299616552599090953313529299026),(1210,1670866251771428886),(1211,11142315338119445266446),(1212,309517350763951759375514943502),(1213,1441222253865304119),(1214,132504104665257),(1215,9150639005139001606187),(1216,11437445227251558113302),(1217,8855306449626147848336),(1218,13208332681418425950255),(1219,105561505374267),(1220,11585073225236054728730),(1221,1071985919098314891),(1222,1400683263504826418),(1223,8670987630975357599883),(1224,113643491664804369251631160),(1225,1139543212648317098),(1226,139104060407925),(1227,16980344949),(1228,11179303435947725226040),(1229,1117027414004408500),(1230,139102986346675),(1231,1139544861915381928),(1232,8191345281055680061587),(1233,1071952929991499918),(1234,2434173912501107104681488659439663),(1235,16980476021),(1236,1103514963975757970),(1238,21542994014),(1239,13355960682153647882282),(1240,16980344941),(1241,4612109392530448465962),(1242,1085497268072218825),(1243,11437765008663691845682),(1244,1099011915781652655),(1245,138546586230899),(1246,13873000952519625211960),(1247,14020088508102268911676),(1248,102816282927131),(1249,136352327213111),(1250,8486502191235264069775),(1251,8486502191235264069766),(1252,136903963369680),(1253,13577366650333239574576),(1255,121510733488328),(1256,8597169145428731101339),(1257,114852565094406983399596124),(1258,999917328870465671),(1259,121510599164104),(1260,8191327264458147061907),(1261,999919527894032538),(1262,74962293218737005958660296),(1263,134704738697416),(1264,134704738697353),(1265,14564384972),(1266,8117540288163443466390),(1267,16711885004),(1268,13688060629973029552184),(1269,100615380688935),(1270,136352328261805),(1271,316950433453550335714759475250),(1272,1090000867967975594),(1273,121510196502728),(1274,9298280542513307254996),(1275,14832853192),(1276,1949791),(1277,13872528070710125060152),(1278,8634112159971199967296),(1279,8356969316130658788217708012601392),(1280,864792845495984296),(1281,9187577558973267247304),(1282,1121515066820534441),(1283,8965986917367544086688),(1284,8486326530506415587462),(1285,16174973137),(1286,69955552220664109067963232467118645286),(1287,122060287877280),(1288,76473708765679025617535136),(1289,1094477526070542490),(1290,15772401710),(1291,122060556279968),(1292,1139543212648243404),(1293,8855486591412219510928),(1294,1139547611231781084),(1295,95667175825457),(1296,119311374540934),(1297,1094477526070509718),(1298,8966117539351138853014),(1299,133605831188693),(1300,8966135555399117086874),(1301,16980541659),(1302,1121530462063894697),(1303,136905573990569),(1304,999917328870744214),(1305,19193847834),(1306,1094498968359362743),(1307,931027632500577751654766149697),(1308,999920077314203793),(1309,4612231017210527285304),(1310,4722789871818260496410),(1311,1292566082363932698),(1313,1121518367436062870),(1314,8634076146574324023500),(1315,3468240117676453838862),(1316,1441220604597829661),(1317,3468402267056395993102),(1318,1080985970856861853),(1319,1135037413930541228),(1320,13356005721448725102666),(1321,9187564047074940551344),(1322,76171219038350535756062928),(1323,134702725243050),(1324,1288081174434127894),(1325,1099011914909311159),(1326,133604756594739),(1327,1396217593001820182),(1328,66526292623374),(1329,70375052623894),(1330,8966176068551893532811),(1331,27918336094),(1332,4722789854223926640666),(1333,25569525854),(1334,576512435457318934),(1335,69521204589670402100478086),(1336,869291496448458889),(1337,8486484144393913065499),(1338,9187577559523492823249),(1339,4722789853673566847002),(1340,316949224343254284145827381304),(1341,1950127362490695709),(1342,4722789852024635015190),(1343,999917878962176135),(1344,34456525915544701768908806),(1345,106113609965617),(1346,1049444827861950624),(1347,75264524642109965081100456),(1348,8486502191785355919560),(1349,999917328870719577),(1350,1121523865061089449),(1351,9187577558973267239112),(1352,28790415386),(1353,623996742240588306150480822446),(1354,8486331036855090659496),(1355,16175161566),(1356,8590647322),(1357,130307027828941),(1358,1067475171974742216),(1359,4722911475605470642232),(1360,13208413754460270772294),(1361,869295345343209638),(1362,950360688727310483),(1363,9187550532427432263849),(1364,15772475614),(1365,13208386729564038815782),(1366,8781695141208057888968),(1367,1121530463808970968),(1368,338961285294703048514827667893209276227788),(1369,11585037213481465954351),(1370,1080992019110232231),(1371,1121529911972389045),(1372,1558296054712582203),(1373,9298276039463033012434),(1374,122610110701752),(1375,8670969634171383144587),(1376,74962293209729256948105416),(1377,8486502191235465887944),(1378,8781713157805590659276),(1379,139104530301141),(1381,1949915),(1382,1121528814205984976),(1383,1441214007528054831),(1384,101167352135815),(1385,623988883226573580687424192667),(1386,1121530462130938039),(1387,38690090862203210962714679),(1388,132504104657056),(1389,132504104632497),(1390,1950141655537868850),(1391,1288079527045947421),(1392,626472622171621152804904214728),(1393,133605831123122),(1394,16175128798),(1395,76171219038350535755956428),(1396,9187573055923462799573),(1397,544987236320862256),(1398,119861331779735),(1399,1085489570752209041),(1400,122059549286545),(1401,616559428347343398083389521968),(1402,69290938346567771454956415572857290778),(1403,1071984270166769703),(1404,157236270391325),(1405,38689094629935189449990173),(1406,76171514199766513923891408),(1407,12953452601),(1408,118209782145162),(1409,133603213631642),(1410,8191345281055680241869),(1411,1121529912576630989),(1412,8523395679382683172999),(1413,1121529914053157077),(1414,4969712802281476021418593589100570),(1415,4464630030378501595162),(1416,136902151184556),(1417,576512433712496696),(1418,76171182144862937690120394),(1419,999917878961037335),(1420,1540279456911474743),(1421,8781442908838840983698),(1422,1666466560019808338),(1423,16175194158),(1424,8892195431974849224860),(1425,8892330561406966055112),(1426,69521425968616984666611912),(1427,4722789856972705824797),(1429,614091408353144442165298528454),(1430,1666430276203339874),(1431,8670811988390866944168),(1432,1139547609688015048),(1433,1139547610761887957),(1434,157240565358647),(1435,940909693458729988909940834361),(1436,563001634830377008),(1437,38689795660247138023440432),(1438,1558314196654506013),(1439,12549775387),(1440,3039579),(1441,8117522254519990460556),(1442,8781713157805590683866),(1443,179771359182854),(1444,139103053611165),(1445,37480832969660159670714408),(1446,114852675792886373922201692),(1447,73148203422957272563351750),(1448,132504104468625),(1449,9187550532427432255689),(1450,1085498367919333575),(1451,1085498367919333552),(1452,8966180598543021744346),(1453,1139544311555875029),(1454,1139544311555596466),(1455,9298239962829606625341),(1456,106114617417873),(1457,1085496717980950733),(1458,15973703895),(1459,8523395679382683443335),(1460,1630361895557636173),(1461,36271648864101102147436584),(1463,76473487400253688167137481),(1464,8670969634721742938251),(1465,1071983720075436198),(1466,8523395679932774531207),(1467,968390481809039495),(1468,76473450479736795956920521),(1469,8892402627796627038377),(1470,626471110903657165626373988556),(1471,102816082534539),(1472,129205166907531),(1473,1855553419583356976),(1474,73148203431966121018425546),(1475,1085489570752659616),(1476,14161502355),(1477,1089988771796639931),(1478,8633918497494803005611),(1479,623994324130717185556325417147),(1481,132505916858528),(1482,8929224050653896777929),(1483,73148535482366097423524041),(1484,1135039612953878729),(1486,139102986576077),(1487,139104395952333),(1488,599233709365912283561411625098),(1489,599233709365916789913845137612),(1490,1121529362820833482),(1491,1094477526137757862),(1492,76472675234545006568734776),(1493,32038452888361113923944458),(1494,8191327264457543041159),(1495,136902151168176),(1496,589329584920792334981152489639),(1497,1139544862318362829),(1498,8929061901822569136274),(1499,75264524673627467636146349),(1500,8523395679932774801543),(1501,8781695141208057913558),(1502,9298280542513307295960),(1503,76171514204273961841959128),(1504,9298280542513911234761),(1505,69521425977624183921279176),(1506,1085496718383546573),(1507,11806492736650255753272),(1508,16175055023),(1509,4706091024657837519533771406647470),(1510,1139547610493149365),(1511,139103993299117),(1512,139104932823221),(1513,139103993299149),(1514,1089973926376145066),(1515,73148830697834615089316020),(1516,73148535351744113828855980),(1517,4722888963654916227154),(1518,102816619602074),(1519,85222285639774),(1520,1121523315305275561),(1521,9335174030111171870889),(1523,136903627743435),(1524,623997044361407791259610415304),(1525,8929206035155875692742),(1526,1094503914618151085),(1527,1094498968963268755),(1528,8892393620597372199057),(1529,1085495067303846033),(1530,1080992568866226350),(1531,157236471455770),(1532,1067475172176052429),(1533,9335174031209609765079),(1534,999917328870719511),(1535,1035945570160394329),(1536,139104933011692),(1537,66498742309026112384155788),(1538,1121529911972421813),(1539,139104597450925),(1540,76473745663681218024734920),(1541,76473745663680668939780273),(1542,623996742166819354150025224366),(1543,921139219441970303187357958226),(1544,139104597401773),(1545,1121530462131069129),(1546,134702725243034),(1547,139103993233608),(1548,227054990057486),(1549,136902151168160),(1550,1094502817254269082),(1551,8966117537701804040339),(1552,1121529913046376658),(1553,616567590404861637347895853268),(1555,1094477525197996179),(1556,74962256325246109492125894),(1557,9187564047073665196177),(1558,1666466560019677234),(1559,76473708765688922161709228),(1560,12618090910408166268950),(1561,1094477524124123270),(1562,1396163716999208998),(1563,5050921700294099916831578119569564),(1565,1139547609419415733),(1566,139104932831449),(1567,1139547609822265504),(1568,1139544861915709645),(1569,1049444828398821536),(1570,423369154989801486),(1571,9335174027911947329752),(1572,139104530170037),(1573,139104530301109),(1574,1950089428668301334),(1575,9187523502581115920545),(1576,1121523865061171369),(1577,1139544862251368625),(1579,1135041812513890484),(1580,76171514204269013099806900),(1581,1630397080600928354),(1583,104575551798932480008347677),(1584,74055672631994578025996458),(1585,116009685147786),(1586,102816082509963),(1587,1116992769119412278),(1588,136351656190009),(1589,1058448728716075162),(1590,94018647244934),(1591,8154384218563153469494),(1592,114852675792881974466011165),(1595,1441220608355999797),(1596,1747432393037717551),(1597,1824007880018452495),(1598,14832697501),(1599,999917878492332189),(1600,1441222253865295925),(1601,1819489987075645487),(1602,16980476117),(1603,1121528814339956912),(1604,8781442908838572466311),(1605,8892402596458196713614),(1606,981904030141407378),(1607,1121528814138884313),(1608,133603213615274),(1609,8670987650769452613770),(1610,106114483224721),(1611,133603213394067),(1612,990879889489027212),(1613,139102986313901),(1614,1049465169229701263),(1615,164378196393990),(1616,1121529913046163637),(1618,12550750355),(1619,11142342353119804006414),(1620,157236269916174),(1621,9335052420824927109274),(1623,1630433364417462314),(1624,1103514961828012178),(1625,15201184540224685473840),(1626,1094495120403939478),(1627,9335169526511208620205),(1629,8966135548799832473746),(1630,69521425968616430548181126),(1631,1094498968963571890),(1632,1094498968963571893),(1633,18438037404183536125165574),(1634,73450582456316567458594962),(1635,579423041886100376784995565706),(1636,623997044361407791257462661287),(1637,71939609680754869359984774),(1638,599232499111764944048062873734),(1639,31131758528153741401669642),(1640,13651113095330943262802),(1641,8855274904080005603375),(1642,111829918476942290041921591),(1643,1878064824006098994),(1644,4722789847626051567654),(1645,344406966300798938121060867217493935374486),(1646,132504104665261),(1647,1049460773398061206),(1648,1080992568865833055),(1649,129207314784410),(1650,8523413698179507732623),(1652,8892402614600943927465),(1653,126035239624317294332043293),(1654,9187564047074940698790),(1655,139102986543277),(1656,8634058074443668545626),(1658,9335174031210079281335),(1659,9187564047075276095689),(1660,1071985919098724522),(1661,1135039056150757441),(1662,9664061455),(1663,8818534579561804955823),(1664,12483526683),(1665,1080966175620202523),(1666,16711884895),(1667,105560699969583),(1668,1071959527463968938),(1669,1071959527463968941),(1670,133055739748507),(1671,1139547061408850093),(1672,1139547061408858292),(1673,842272098110234792),(1674,9298276039463032791218),(1675,1085464278964977830),(1676,995415378779332754),(1677,9335151511013455913098),(1678,9335110971469245931693),(1679,1139539913509036205),(1680,102816082665626),(1681,102816753819818),(1682,4722789856972705759261),(1683,74961998034795331998515350),(1684,1085498367650988208),(1685,15503966383),(1686,616567590146589204267715207318),(1687,999911827956801684),(1688,73450730043779953600913542),(1689,968374537145409671),(1690,8670987648018593210506),(1691,1058473471284658342),(1692,8929066406522781909138),(1693,138554706436213),(1696,1139544862318518449),(1697,16175194339),(1698,76170517971993845298364572),(1699,8486321992267675230262),(1700,8818385942080457679023),(1701,1139544862251368620),(1702,76473561182699992212930731),(1703,1116994424628732072),(1704,8781483441785578791054),(1705,869297544567799968),(1706,1135028616763613340),(1708,1121502421899878560),(1709,1080994218401956011),(1710,1139542662825058485),(1711,157236001726493),(1712,623994626140594960057253593254),(1713,122609775304850),(1714,8191327264458147283090),(1715,1071953480082710663),(1716,8228076619823022727334),(1717,139104060121269),(1718,5111783787408652625982233968566452),(1719,134702725259445),(1720,13577348635934797389872),(1721,111225640025577860217970735),(1722,134705611301043),(1723,115462009700447),(1724,139104396075228),(1725,9187564045973885362352),(1726,16980476104),(1727,1121528814205984944),(1728,1053963273782313164),(1729,914332989407846546),(1730,74962293209714411527602344),(1731,139104932954293),(1732,136902151110825),(1733,1085489570752692436),(1734,8633913996085943459883),(1735,1121530463204679852),(1736,132505379938449),(1737,4908912643605202259445476209877192),(1738,1117024664621359272),(1739,131957033476281),(1740,13355929156955920621615),(1741,1094503917571219657),(1742,1121524415823773900),(1743,1121502422369714342),(1744,132504104591520),(1745,1117024664621293736),(1746,1121523865061171383),(1747,869295344739156113),(1748,869295345141883040),(1749,12953321521),(1750,134704335896755),(1751,15772401839),(1752,131955691233424),(1753,73148720008353628869181578),(1754,623997044361407792359524728976),(1755,1103483076057931942),(1756,9039854957905986379926),(1757,122057670385831),(1758,316950433269082905973854011442),(1759,8597218688323234226386),(1760,106115221586095),(1761,106115221545133),(1762,13651108587333000773682),(1763,8929061902373466046630),(1765,9335151511563212071084),(1766,132505177284623),(1767,1071984816164249742),(1768,76171514199768713148104873),(1769,136901614297260),(1770,9187478466036227449016),(1771,999917328736551072),(1772,7822360836893427728552),(1773,14362787863),(1774,121510733488343),(1775,9298276039463032750258),(1776,73146875099735434166681735),(1777,102266795671575),(1778,623977999130502730810137182237),(1779,106115154485424),(1780,869295345209016488),(1781,869296445190406312),(1782,8855473062466562695215),(1783,1121530461325631671),(1784,119860794843274),(1785,599232499111769452597506064552),(1786,69521425955105635021537414),(1787,74962293209700666021634215),(1788,101167351849095),(1789,614085362764612987161924337758),(1790,9298276032309361516649),(1791,1080985970655518864),(1792,14462490573459618586630),(1793,132506789331121),(1794,9187577559522485928113),(1795,76171514204269011489185942),(1796,15503966254),(1798,132504104468526),(1799,76171219038350535755956365),(1800,74962440810696296556298390),(1801,120960977551514),(1802,56524108186546687029100686),(1803,1121528811319910573),(1804,12550594707),(1805,1053945129088696492),(1806,1053945129424298158),(1807,16980476123),(1808,139104396075227),(1809,132504104657065),(1810,76171477315281164759933111),(1811,139104395952301),(1813,121510599254173),(1814,12953518225),(1815,5111761502371808746430327438917771),(1816,4612231017210325950493),(1817,12550815787),(1818,842273747646120104),(1819,1135041812513841332),(1820,9298249016208954138736),(1822,7121285486199667286183),(1823,106115221545129),(1824,136902151102633),(1825,136903225057464),(1826,1540294300586934359),(1827,1117010367546597430),(1828,5111783788315420822729688700616904),(1829,606664069684705187879202480274),(1830,113643749955257346237980728),(1831,129205167063215),(1832,1099011914909573335),(1833,1094495120471548039),(1834,224852074258438),(1835,8191345281055143190685),(1837,7121285486199533084817),(1839,1094477526137757831),(1840,6899911046515666509959),(1841,1121515614361501830),(1842,9335169527059689398427),(1843,12618117945200271351830),(1844,626472622134709651906699378859),(1845,8154424767462272884882),(1846,9298262511619103187123),(1847,8781474434036232470663),(1848,1058470170803429546),(1849,76473708765688922161709233),(1850,16322417233370934451429382),(1851,968375087236792467),(1852,1040432681274720431),(1853,8523238036351483216022),(1854,4929066279031579845472555744329754),(1855,2596457950851484440261049218203698),(1856,9187568552321285021865),(1857,9298280542513306992820),(1858,9298280542513239957673),(1859,11437499272096421175318),(1860,76171366630310925731004551),(1861,1094495120404078731),(1862,102816082665619),(1863,869296445190471852),(1864,126456051392551),(1865,119857236893723),(1866,10552519480648845975566),(1868,1139547611231748280),(1869,66498447125093785481150608),(1870,837755298705260571),(1873,569508638434972670193073258543),(1875,3948013091778749390865),(1876,9150620988537844391975),(1877,1085495069049110694),(1878,1094502817254269129),(1879,1094495120404390089),(1880,124809268355247),(1882,6125438744705404038538038238920710),(1883,1288081174434340893),(1884,1139544311555645621),(1885,11806492730053185994799),(1886,6899911046515666370695),(1887,5838921751),(1888,1121498024188764299),(1889,1292601818639646749),(1890,222654258888719),(1891,747786514375139103323181146126),(1892,136355549028417),(1894,12953444497),(1896,1099011913835569335),(1897,8191327264458147258515),(1899,9335174016363987919017),(1900,106114953125934),(1901,824257699600760999),(1902,102816284008587),(1903,1914089222441812010),(1904,842274297670418579),(1905,213858971246598),(1906,1121530463808970936),(1907,1085498367919128721),(1908,1085466478122492072),(1909,15503581279),(1910,999917875270754449),(1911,8966135553199758000274),(1912,1396207697397170198),(1913,517286689427102108695301729244003095109658),(1914,120409476538522),(1915,544755279328478220417351524496),(1916,1121529912375124149),(1917,213858702778378),(1918,9335137999660925690013),(1919,58337496888945382551404692),(1921,1121528813266370720),(1922,999916226003312780),(1923,139104933011676),(1924,38689869402176441069002778),(1925,139102986379445),(1926,13872496542763753201720),(1927,4612194976866689835055),(1928,891425031574052344718489354278),(1929,8892402621749917253808),(1930,2176950012070290743302),(1931,136904030511321),(1932,136902151151776),(1933,1121502421631434912),(1935,128452980529038364334481425),(1936,1121518366965891229),(1937,3911169165217732329512),(1938,61479310120983581885907971940762877992),(1939,9335174031210683621558),(1940,9003105606937009897652),(1941,16980476061),(1942,1918673077040220094479),(1943,3468240117675648565270),(1944,1139532766012571808),(1945,9187582052676618625184),(1946,1089998668676251814),(1947,1292559484488859662),(1948,1071985917487882413),(1950,132503232192657),(1951,1139543212849725616),(1952,1139547611231355037),(1953,626472924366146514227314466984),(1954,1139544311555612853),(1955,508958439301939247),(1956,9335174029561348661420),(1957,1010267275345448851108805279782),(1958,7261399777570449922909246547361830),(1959,1085495617529675945),(1961,1121518367771558048),(1962,101167352037399),(1963,139103053684881),(1964,5132066197012267425455825563115734),(1965,75264524651099022461124785),(1967,13651113095329869389874),(1968,8228076619823022727303),(1969,19646963250823611354791942),(1970,1099011912292032595),(1971,130304678666394),(1972,1071953479478657070),(1973,130845172359183),(1974,8117409651884519751819),(1975,8781708637711678005421),(1976,85770296107069),(1977,9187573052623585460403),(1978,102816216883354),(1979,869297544769151130),(1980,9187550532425552830630),(1981,9298262516566905512115),(1982,12214345785),(1983,1558304301049856011),(1984,76473745663672971553325268),(1986,9335174031209408135340),(1987,1080943082922696719),(1989,1080983767806246939),(1990,200662080110598),(1991,190771374563342),(1992,86447125308448151752818735),(1993,136904768684089),(1994,6604510890821396422682),(1995,8929264565456276480169),(1996,4612109406824502353967),(1997,100616455241785),(1998,1121528813870317752),(1999,981902378725490711),(2000,235851351302158),(2001,616566985831122729758635704488),(2002,119857237680263),(2003,842273746907775115),(2004,134702188298408),(2005,9298275991627162460221),(2006,119859250946183),(2007,16980533461),(2008,4464621024277013389359),(2009,842274297670418578),(2010,623994324130717173461563048106),(2011,623997043402050974995499638963),(2012,1040455773703315625),(2013,6604614492306805293111),(2014,1121529912375050421),(2015,133603213615258),(2016,131957099831405),(2017,111829881506892948957519927),(2018,9003105606937009922230),(2019,11437823592292419944470),(2020,1139543762806513837),(2021,98967926169768),(2022,128105185681579),(2023,108203104088588605979025455),(2025,708172432675303137889026293807),(2026,7626800101776696917023053826572344),(2027,7626800101776549144912080545464376),(2028,1139544862251368629),(2029,74055672591451736891768982),(2031,10552519497145681133582),(2032,11142887365091176865806),(2033,8855491099955487432747),(2034,1080963428250927248),(2035,131951059410991),(2036,72542412068313880431288347),(2037,981887535050621074),(2041,106115154313361),(2043,837755301188583446),(2044,963872585308700766),(2048,157242646298711),(2051,869293696008650897),(2053,10469728283),(2054,138554573144173),(2056,114857251103395483231158332),(2058,8966081492959786098866),(2061,69521425950599285541626006),(2065,22747317941034843583733247583073621982705322623122),(2066,71032730740514020681687179),(2067,71032730812560617791135882),(2068,8486371569801828384942),(2069,8117553775868889956491),(2074,9298212957725321977899),(2075,599232500034174211926862971030),(2076,40213812376413212409556016955267596438),(2079,5132051341428937266602425405735062),(2081,9335142504910961410216),(2082,14631256091),(2083,5132063721132004328706643934478509),(2084,5132051341127333068551268915929262),(2086,7121285486749557293206),(2087,76171219038350535688724649),(2088,8855504605810728960144),(2089,981886983817609243),(2092,7505115550093248009750285254524978),(2093,10552519480648845975574),(2094,8633918500243380732072),(2095,38690238436166247341867100),(2097,940906973449409311594649436220),(2098,5111781311830768621140243849298070),(2100,130304208887976),(2101,8855306450726129352848),(2102,1053939631262097546),(2103,106115154485408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541410,get4 s2541410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3471e8bdf0591 0x90471a8e730642 0xb2604582eb048e 0x54409184a1208d) (w 0x41a47468e150096 0xbe4688816101e2 0x22c164834f1bce 0x91c3be40f185d6)) (q (w 0x39ca164cd0f165e 0xb24078835320de 0x37a2078c08b05d6 0xb26711824d196e) (w 0x8440e28aa302c1 0xa2445084f116ba 0xb240788daf0cc2 0x3ba078c08b05d6))) (q (q (w 0x3fda077c34d02a6 0xcd2164c0cf02a2 0x3c45fa8d0f01de 0x3a3c1a840ef8116) (w 0x2fd468780ef20de 0x128434540ef8116 0x12842a982eb87fa 0x5440a98157066b)) (q (w 0x3c43ed805917ea 0x109e04580ef0cc2 0x401c0ab445d86a2 0x55e3ed8059066a) (w 0x195427083d720a1 0x267c30481570966 0x2fd4837866106a6 0x3bc213845d05f2)))) (q (q (q (w 0x85a077c08b01e2 0x2d1c1b4415783ba 0x3c40a88ff883bb 0x241c6d48160866b) (w 0xcd619a906f01de 0x140a213c2f91c7d 0xf941b185dd13d6 0x352a22ec44b089e)) (q (w 0x223416a85f11b86 0x36bc41088290ed2 0x1fe2275c08b01de 0x2f4457450381e2) (w 0x37fc1b1840b0a02 0x416c067844b089e 0xf344d885ac8aa7 0x25442a984a109ba))) (q (q (w 0x1e6c1f686830e7a 0x54428e8503114a 0xcd4275845302a6 0x33c22e45038116) (w 0x1e6c531876b0e7a 0x1f4c27480ff14ce 0x140c42f8855100e 0xcd46d780f11042)) (q (w 0x13ac229815101de 0x8544678d4a88bb 0xb44169834d0de6 0x113c1b1850102c6) (w 0x3a54067806f0896 0x1e6c341873d20b6 0x36bc22987f9114a 0xbac41088290116))))) (q (q (q (q (w 0x3c40a884eb08ba 0x3bc19a8daf09e2 0x2094077874b0116 0x1641648cda81df) (w 0x3a540a542c98fb6 0x33f40a888a50d06 0x54416482eb02a6 0x22c02c8a9709e2)) (q (w 0x2b6407887db01de 0x3be0778bc901de 0x281a078c0fd1bf5 0xd4c1a88e7305f2) (w 0x175407842c9a0de 0x22c0778aa90cc2 0x3f9c46540f182a2 0x81219accfd1a02))) (q (q (w 0x1a0c48081471fd2 0x33f40dd88a50cba 0x114222ec8230fb6 0x122428580531602) (w 0xff425082eb091a 0x5440dd833489d7 0x1f6c3fc882302a6 0x3c60778aa901e2)) (q (w 0x117219ac4b31421 0x1fe419a8161192a 0x3c4164906f058a 0xb1604580ef1552) (w 0x6ec6d58e931195 0x1fe4275882319fa 0xb243ed80590cc2 0xb140778aa901e2)))) (q (q (q (w 0x1c1c32a40598116 0xb1625984e106a6 0xb1402c8da70c31 0x3bc55480f120de) (w 0x2b940778d2b0116 0xa1c73b405981de 0xb2c105831e81df 0xa2c73b40f19c6a)) (q (w 0xcd607189188593 0x295a22ecd070405 0x38946ef8ba70422 0x140e14480f51372) (w 0x29942788bdd1bbd 0x23ec51145538512 0x75c19145d58512 0x38c5044619823e))) (q (q (w 0x2f45da4643850e 0x246c190464985a6 0x1a2e37f88a28c97 0x7562d181d50bfd) (w 0xdd22ffc4a90919 0xa2c5f7468f917e 0x1af64d6895a8d3b 0x102c1ae841b1be9)) (q (w 0x1c1e0d88cae8db3 0x371238dd00b14c5 0x221c409473987d6 0x209a3a5c811102e) (w 0x1b644e347619862 0x1df657083608db3 0x1e9614587a10bdd 0x85a3d8c61703b1)))))) (q (q (q (q (q (w 0x1f1e2cf824902ee 0x215a325cc650c95 0x213c4309035135e 0x1fee05e8aa48fc3) (w 0x223d0c7a11999 0x167c66645538aa6 0x20c602888a0905f 0x20ce05c80bb0bdd)) (q (w 0x49c25d84651771 0x21661d5802a9097 0xd845f48a9b1af9 0xdb4430c4bb1b16) (w 0x394c227848107e6 0x49c07284650896 0x24d4445c84b0976 0x198422b8a8e911b))) (q (q (w 0x343420589c9083e 0x9c1b68fad1446 0x394232844b089e 0x12ec425888b111a) (w 0x127c7094457800a 0xfcc1b6836117ce 0x394232844b089e 0x115e22b84bb024e)) (q (w 0x115c25fc4bf103d 0xb160a882c488af 0x1d8a425ce251cbd 0x2fe432a488b8ade) (w 0x278c4e7861d111b 0x3304728845f08c6 0x115c25d83fd1ca6 0xf5c1f1489b824e)))) (q (q (q (w 0x113c26e83f306da 0x22be25d89e3148a 0x384c7328d3319c1 0x22bc32a8bf90776) (w 0x39422b84bb0942 0x22be278889b024e 0x29fc22783f316ed 0x1d8a458c4bb13c6)) (q (w 0x34ec415856f045a 0x1d8e2298823104a 0x34ec4158fe71115 0x202c51c8823104a) (w 0x1d8e25d84530ec6 0x12ec3b1903914fd 0x208422b882901ca 0x22c424f8de10fb6))) (q (q (w 0x49c0728005115e 0x41623b1c4f11136 0x222e32d8e3913d2 0x208c4138d3b00b5) (w 0x222c4c8877b0f2e 0x34cc168826505aa 0x3942298ce102fe 0x222e41084571052)) (q (w 0x87c1a68b3b1015 0x384c1e6831b042a 0x338450789e509ba 0xb4416a88250a3a) (w 0x113c013802105a6 0x22c41af849f1116 0x1d8c45788291042 0x39422b865b0976))))) (q (q (q (q (w 0x1d8e278889b024e 0x6e2445c027089d 0x1d343b587e10ebe 0xb34364826511be) (w 0x173c10f834d040e 0x48470983950776 0x20a451c815119fa 0x2e7c1af8b8707aa)) (q (w 0x58c3b188b1093e 0xf9422b817b1a4e 0x13c444d8bb513aa 0x49c25d800501ca) (w 0x17cc0dd88528373 0x80c3f086270ff2 0x1be4363895510ea 0x173c10f834b0dea))) (q (q (w 0xf5432d83950776 0x33f447987ae8fc3 0x1f847098121029e 0x127c5c38d8b08a6) (w 0x202c17884bb06be 0x127c5cf88290372 0x349c0b187631162 0x13c444d8bb502f6)) (q (w 0x115c25d80e5000a 0x5820dcc7db024e 0xd3417c8d850b22 0x337475e47e186b6) (w 0x1f860728e1d0fc2 0x20ac3e2833d1cfd 0x384c08d8823104e 0x6942e7856d0776)))) (q (q (q (w 0x99413d83070356 0xf5432d82d305a2 0x20a4405849f173e 0x7c408d813a915f) (w 0x2fcc06685cf02aa 0xb34730827b0b22 0x46e1af80e5000a 0x27b418381db1a45)) (q (w 0x22bc0bd8d270236 0x115c00181b90fc2 0xf5441084f11136 0x22c41af849f170e) (w 0x1d8c25d812701ca 0x46e25d87631792 0x14542ce8d9705a1 0xdbc1fe84f50a32))) (q (q (w 0x46c0c28b671772 0x46e09380e50976 0x6e61fe80eb1161 0x54483780cd1a5d) (w 0x81a183c35f0976 0x202c3d382f11332 0x147467e8453060e 0x20a43ed8163089e)) (q (w 0x40dc5788821104a 0x338c0758121176a 0x1432d84bb1162 0x39408d81b908ae) (w 0x162c4f84307824e 0xbe418d81610b17 0x1d8e16882d305ea 0xb34730831b0b15))))))) (q (q (q (q (q (q (w 0x7342c547e181ca 0x5ec6f587e08b17 0xe7c2c58ce30ec6 0x46c09380e50372) (w 0x2a6c22988c08ec7 0xc6c16a89f10ada 0x196c25d82d305a2 0x18a443c82029137)) (q (w 0xb5469184530362 0x9c3f08161089e 0x8b444d816302f6 0x14742c587631016) (w 0x208441288290fb6 0xc1c4588ce3073e 0x6e422b865b0976 0xc1e09380e50236))) (q (q (w 0x22c45da81d319f1 0x14183817f0b46 0x39408d81b909e6 0x166c4fc4307824e) (w 0xc1e08d83070b17 0x56c1678e7b0529 0x2a5c2a18d9702ba 0x2ee41b78d3708c6)) (q (w 0x46c0dc8307030a 0x1425d812701ca 0x1f0a08dc4bf08ae 0x74419341b99bca) (w 0xc1e6ea8360859f 0x278c250863b1575 0x30744ed848d1452 0x92a193c3fd0976)))) (q (q (q (w 0xbac24f849d060e 0xc9c02981190912 0x28d44e382c30012 0x46c25d869d0bde) (w 0x24f44b1424b87fa 0xb5440581b98372 0xbae25d8dd51b4a 0x2a4c0af85a31f69)) (q (w 0x17ac2f882eb0c3a 0x68408c8abf1d16 0xd844158ead092a 0xe9424484a1093a) (w 0x278c08d8c1f0012 0xff412584f101d6 0x502175c1270976 0x24f418a430799fa))) (q (q (w 0xc1c0a987f91016 0x68407c84bb08b6 0xff425d84890942 0x1f6c2d1821c864f) (w 0x1d043548685064e 0xb0c31c88291542 0xbac13285e1058e 0x3a2c067836309ce)) (q (w 0x68408c804b157e 0xd8441288211d5a 0x241d28489093a 0x112c432811b183e) (w 0x92c27880eb13c6 0xbae09384bb07fa 0x36946cf8d551569 0x1814547432782a2))))) (q (q (q (q (w 0xa2c20085ee88af 0xbae17584be8a87 0x32f230ec11b0011 0x12ec30e863981c6) (w 0x187625f81270236 0x188c1b183e51515 0x1e5c43a8aa119a2 0x12ec3c4878f0e76)) (q (w 0x1a7628e84e90cb6 0x12ec220888d13c5 0x57c82347638942 0x128425d86550b2a) (w 0x21e626e8b9d0fc3 0x226e25084bb0ec6 0x554066902b02c1 0x1c6d28bcd151a))) (q (q (w 0xa546cf8154915f 0x1844709811f0232 0x2cc45478ab50742 0x137c1eb88af0716) (w 0x226c68286d31392 0x187425080070976 0x55214ac2eb024e 0x6c0b080991bce)) (q (w 0x1e843248177041e 0x1284270811b13f2 0x47c02581190976 0x164c1e483c11c26) (w 0x1f8432a835b0742 0x12ec14a89c70942 0x49c175861d0236 0x2724347844e8037)))) (q (q (q (w 0x128414a801b1a0a 0x6e093811b0976 0x83e29e80310725 0x274a14ac31d069d) (w 0xe84244431d8d3a 0x12ec22089e30793 0x294427488268883 0x15bc2d6875d12aa)) (q (w 0xf94668453d8cb6 0xe543ae84890f2e 0x14742f9853d0b5a 0x208c2b7865b0976) (w 0x2c945f4453d904e 0xf3429e88290712 0x209441084bb09ba 0x49c220868f9056))) (q (q (w 0x1a76175801b0c3a 0x119441485f312e5 0xf94347889b88a6 0x46c25d869d138e) (w 0x6c4158825024e 0x208441182eb104e 0xc762f9831c8d3b 0x196c322868719a1)) (q (w 0x1840e380568d0f 0x554760807d02c2 0x1a1c2f88def0c6e 0xf94686847f19c2) (w 0x36fc66f853b09c6 0x15bc25d8bbd0712 0x127c1b089e30946 0xc74414849d0c3a)))))) (q (q (q (q (q (w 0xbac413869d092a 0x209400d882b1046 0x50200dc1271042 0x14742d687670d52) (w 0xe2c4578cfd1052 0x137426f83cd07ae 0x1e844f18361019e 0x39c42b685870fb6)) (q (w 0xfcc07c805113e2 0x12845b884891c26 0x13cc08d865b0976 0x209441083a505d6) (w 0x15e093861d0036 0xb5428e85f314f1 0x5541c490251052 0xf341eb895306c2))) (q (q (w 0x110426e84df1536 0x27c4738856d0f42 0x384c1f9811900a2 0x196c25d8b710912) (w 0x20841d284f30236 0x20ac1758827104a 0x49c30e801b00ae 0xb540a9823a80c3)) (q (w 0x21d46b986251016 0x19143c8878f12a2 0x46628e82eb0cb6 0x5540ae82f90529) (w 0xbc40dc41c7841e 0x54c22281c68373 0x6e4028880b0926 0x138c08c856d13e2)))) (q (q (q (w 0x128c24a88251042 0x127424f836113c6 0x12ec30c8ccd0fb6 0x18458a85a3000e) (w 0x17cc08d84f3074a 0x20ac17588271052 0x49c30e801b00ae 0x3f9c34f81408233)) (q (w 0xf341eb8cfd1a02 0x196c414851d0232 0x128c24e88251042 0x186466680cf0fb6) (w 0x18458a85a3000e 0x13cc02b861d074a 0x46608d801b05d6 0x2620e3c2fb2045))) (q (q (w 0x12402681cf04c2 0x1d9c16a868a809b 0x15b40af85af1be6 0x8b402689f11c5e) (w 0x138c0e3880b02aa 0x146c29d839113a2 0x186408c8bbd0712 0x278c1b085a30fb6)) (q (w 0x127c24e84a3162a 0xe94412805700c2 0x13cc32d84bb0036 0x1874003812705d6) (w 0x266c515401b897e 0xe241f1404d82be 0xe8408f848e80af 0x11044f18ccd00c3))))) (q (q (q (q (w 0x12ec31c800909ba 0x350c125859f0236 0x46609384bf0036 0x34044ab88e10281) (w 0x33f40a0c7c50ff2 0x33c0dc880b02a6 0x46c25d8639105e 0x166c411859f0fb6)) (q (w 0x92c413882b0be6 0x49c25f801b1a86 0x173c12d81548373 0x9ec0b085391c46) (w 0xc8c0e58a4f0642 0x2f0441481b9023e 0x128c4f1836109c6 0x1254250849f093a))) (q (q (w 0x166c6a1824b0232 0x12fc31c80090036 0x27e408d84bb024e 0x1fe424b8c708233) (w 0x2c920dcc81f0f8a 0x12ec25f8a0b13c6 0x4641ea83db024e 0x13ac832401b8036)) (q (w 0x38c08e80b90592 0x123424480530012 0x6c08d84bb07fa 0x3f45ec4119824e) (w 0x16842d2804d20d6 0x54c09384dd0036 0x12ec27081510232 0x3f9c4bc87f881fb)))) (q (q (q (w 0x33f44118d010f8a 0xffc4d041c79056 0x83e25d80610012 0x5440a980fd038d) (w 0x6c2d287db0b42 0x13744f1820f09c2 0x3f608d81270976 0x1aec1fe88e30231)) (q (w 0x20ac2f985fb104e 0x17c429285231456 0x21d44a886270c52 0x1be437d86c712aa) (w 0x8b4178834b0dea 0x137422980fd1016 0x46c159865b0976 0x2094237812709ee))) (q (q (w 0x208c2d287db1052 0x71a07ec01b0b42 0x228a08cc1530642 0x99408c880b05e2) (w 0x1e2437f87970ebe 0xf9468689d30f26 0xdac4328449104e 0x6c25d84d706c2)) (q (w 0x12544118825024e 0x20ac251849d093e 0x10fc59541198942 0x3f44fc423b87fa) (w 0x92e1e48a4481fb 0x168427181190fb5 0x278c00d84bb0b4a 0x3f44fc8127093e)))))))) (q (q (q (q (q (q (q (w 0x21945de40fd9052 0x12741b0836b0a62 0x11944e484a1093e 0x12fc093801b01fa) (w 0x4667e081b881fb 0x6c0dcc4bb15c9 0x1fe207ec0fd04c3 0x122214ac7c50936)) (q (w 0x71a164ca45074a 0x1452175c4bf022a 0xf8c0b1836b0716 0x1fe44808061040e) (w 0x8bc2d8889d0ece 0xfcc1eb87af19fa 0x208c27a824b0ade 0x34ac00485a10fb6))) (q (q (w 0x12ec26d83350cc2 0x3f41e6801b0cb6 0x209408d84bf024e 0xbaa1c8c82b04c2) (w 0x117c4f183d7041e 0x235426f85a10fb6 0x6c25d86611a56 0x12fc093826101fa)) (q (w 0x16c2175c3910236 0x8bc1e6865b1362 0x92c1f983d70f5e 0x2aa426d83350012) (w 0x984412811b01fa 0x12fc1758d2b0fb6 0xe4600d84bb024e 0x47c3f08be11f4d)))) (q (q (q (w 0x240445987f900c2 0x33f411783910ece 0x92c1f983d70f5e 0x3f426d83350012) (w 0x208c13088250236 0xbac69587db1552 0x6c25d8127097e 0xe465ce89e28497)) (q (w 0x12ec175824b09be 0xcd2125c12701fa 0x14c1db800913c6 0x92c1fe848d0912) (w 0x12fc09380fd0976 0x2aa4411411b8236 0x20a43ed822f0ce6 0xe241c58937104e))) (q (q (w 0xd843d7836b1d5e 0x127c24e882b07ae 0x209408d84950942 0x6c25d8127097e) (w 0x6e13080fd079a 0x2cc66340fd8fce 0xedc245411b800e 0x112c6b280b30236)) (q (w 0x46e093801b0976 0x17743b986850529 0x9bc0a8811b07ca 0x208c27487f901fa) (w 0xf74547411b89b6 0x36f43d788290be2 0x202c19786811cfe 0x9bc093865b0236))))) (q (q (q (q (w 0x15bc1e687f901fa 0x208c41084e9104a 0x92e06a8e868237 0x223c1b7820f0ff2) (w 0x1e0c37289e308c6 0x3f409382e50c4e 0x20a42f9865b08a6 0x146c0b1851484c3)) (q (w 0x16bc103836f05d7 0x33f40e3822f041e 0x202c0a881530f5e 0x9842d287db159e) (w 0x1e0437f890112a2 0x17cc2b786270f06 0x278c229865b1056 0x3f4414812705ca))) (q (q (w 0x2482130c8251046 0xcd607e81bb01aa 0x1840ed8e65063d 0x16943ed83350ff2) (w 0x2fe4247823b01f2 0x98402686550776 0x209c41184f50372 0xb944f1846309c2)) (q (w 0x272441484bb09ba 0x30a2026c0fd024e 0x1e5c2eb84e716c6 0x10fc2f986270ef6) (w 0x305c075882b07ca 0x209c32d804d0b42 0x278c231845f08a6 0x20a425d84dd05ca)))) (q (q (q (w 0x13607e81271392 0x15442cf89710fb5 0x83c1ca87190016 0x9c41f287f90912) (w 0x16c668826704de 0x1cec4aa879702d2 0x20ac2f986270ef6 0x118c229865b173e)) (q (w 0x12ec26e82e513c6 0x3f409389c91052 0x2084413882309d2 0xde420883588477) (w 0x10c429e831d1136 0x2a8400b89e30756 0x26443bd873b09fe 0x3f409382e508a6))) (q (q (w 0x209c41184e90a3a 0x33441bc85f484c3 0x35dc2b683e50b5a 0x98441587630caa) (w 0x2a8427f8363002e 0x1e0439d879712a2 0x209428e89910ef6 0x196c41184e90476)) (q (w 0xeac2298431104e 0x12ec26e82e513c6 0x3f409389c91052 0xaf211dc04d1042) (w 0x1f6c130c16d01aa 0x1e0c37286610b46 0x8ec5b188251322 0xb94026882109e6)))))) (q (q (q (q (q (w 0x12ec26e845313c6 0x49c4e4882901fa 0x83c1b7888e809b 0x20aa11dc12706b6) (w 0x122432a83e513de 0x20a444883c105ca 0x114c232845f13c6 0x209c093865b0976)) (q (w 0x2c146c0433581fa 0x71c70443598976 0x46c340880b02a2 0x208c1e684bb0c7e) (w 0xf5c3d78a0b104a 0xc24093835907e6 0x71e25d88788237 0x1b243b58c2d1455))) (q (q (w 0x1ebc67e822f1166 0x21821e4c0fd04de 0xb54743444186b6 0xd8445f8e43019e) (w 0x17743b986e50882 0x1f6c775882109d2 0x46c41581c70792 0x12ec137833509be)) (q (w 0xf9441180fd104e 0xfcc505882507ae 0x46e026812706b2 0x189c3ed8f1f0f01) (w 0x30a42f982e50b4a 0x226c21f88291042 0x49c32d845308ca 0xf2641283e501fa)))) (q (q (q (w 0xd841b5838b0a1d 0x8ee50581270476 0x1e5c10289690bb5 0x272c3b3875d1202) (w 0x16943ed8cfd045e 0xf3441485f30476 0x282c41283d70f5e 0x1aa418387da8477)) (q (w 0x33c28c87670b4a 0xdbc01185ad01f2 0x83c28d848f16ea 0x8ec02b8db5076e) (w 0x18fc2b783c90d1e 0xf34413865b0976 0x20941f284f51046 0xfcc1eb87af1416))) (q (q (w 0x1fe4026812706b2 0x2a6c32a420f8236 0x2f2c721423b8976 0x8ec1b0836b0716) (w 0x49c25d89f90b4a 0x1341c884408477 0x356c18f4307824e 0xa4c11d83070caa)) (q (w 0x20ac1c881c717a2 0x6c08d87f9041e 0xfcc50583ff09ea 0x46e026812706b2) (w 0x1f6c4808cfd194d 0x189c0d881d30f06 0x20943d789f10ff2 0xf0413785f305ca))))) (q (q (q (q (w 0x22444148a0b07ae 0x119422f89e3066a 0x209c093865b08a6 0x71e08d804d01fa) (w 0xb24107c0b30011 0x29fc225823b891a 0x12ec1ea8a0b07e6 0x3ac11d42c9824e)) (q (w 0x49c25d8a7f0896 0x1bac0d889f08477 0xc1e25d83b71536 0xaea19ac2e501f9) (w 0x2b7445f436f819e 0xc1c3af83610ee6 0xf262f984bb04de 0x168410286d11041))) (q (q (w 0x1f6c3308cfd045e 0x2a6c4f8891d0362 0xf3432d84bb076e 0x240c312443f8f5e) (w 0x33f4117851d02da 0x225c69b87db1042 0xe2c1c08c63003a 0x2421f83611162)) (q (w 0xcd41e487f916e2 0x209c32d88290be6 0xb2441284bb01fa 0xf5c3d783ff07ca) (w 0x46c0e3823b07e6 0x2fa21e4c04d024e 0xfcc1e483891552 0x12ec0e382c90476)))) (q (q (q (w 0x18fc08d804d024e 0x14742fb8f22838f 0x176c2ee8199046a 0x25443b585b10b5a) (w 0x33c74386e10dba 0x305c19a856d117e 0xf3432d88290caa 0x1ebc25d81270a8a)) (q (w 0x209c07e826f07ae 0x2a6c4ca8306846b 0x17c44c643078976 0x33c31982d51d0e) (w 0xd8445f838b1c86 0x12ec1378235060e 0xb2441280fd104e 0xe4411d83f307ca))) (q (q (w 0x46c02681c71056 0x32cc32a4235824e 0x8bc0b682070d8e 0x34dc3ed882119fa) (w 0xe04631801d112e 0x241b088b10716 0x8d43fc8b71094e 0xffc1f983d70f5e)) (q (w 0xe44164823b104a 0xf3408d81c71056 0x49c32d84bb009a 0x2cc6b2404d81fa) (w 0x12ec246844b0237 0x13425f41c78036 0x240678b08809b 0x17ac13280b90576))))))) (q (q (q (q (q (q (w 0x1b9443a86270be2 0x196c25d87530e9e 0x8d607e82e508a6 0x8d452881b91049) (w 0x12342448053072a 0x71c25d804d07fa 0xd7c55d84e709e2 0x208c414882b148a)) (q (w 0x49c25d804d07fa 0x6e44468a448373 0x49c25d804d07fa 0xff41ac89c88373) (w 0x6e602681b9024e 0xff407589e30475 0x12fc09381b9009a 0x15bc3438820809b))) (q (q (w 0x20941f285f10a62 0x2f046ea86370c76 0x125425d83351052 0xb544158827009a) (w 0xaf417586248373 0x1e4c3c786e510ea 0x209422789d3019e 0x196c25d8b9906d6)) (q (w 0x208c07e804d092a 0x1f6a0e3c82b0be6 0x2b9c39f859f02da 0x11246df80cf06c6) (w 0x3f425084bb0706 0x2084026849f13c6 0x8ee0a98cfc846b 0xd2c0b682071016)))) (q (q (q (w 0x173c2cf821f0fb6 0x1dec312851b15ce 0x1e5c2b686ff1202 0xf9466886870ee6) (w 0x196c18e8825046a 0x278c27180fd092a 0x20ac2f984bb093e 0x2084274804d0942)) (q (w 0xd8425081c71046 0x13424f89e3093a 0x9bc4af8e86846b 0x17c431b8d390ff2) (w 0x120406784e90d0e 0x15bc41083e507fe 0x20942988dbf19be 0x8d44148bc113ea))) (q (q (w 0x209c24a801b0976 0x6e427a882b01fa 0x278c24e83611046 0x6e602684a1093e) (w 0x5b4137898d057d 0x168c19087db0ff2 0x208427980cf162a 0x186c2988cdf0552)) (q (w 0xf9423f84810be2 0x2f046ea86370c76 0x128425d83351052 0xd844f180fd104e) (w 0x6e4026849d093e 0x12ec554423585aa 0xaf458b85008593 0x27e42d187db02da))))) (q (q (q (q (w 0x1e0c3bd86e50e76 0x162c412851d0c4a 0x196c25d82c91042 0x6e424f89e301fa) (w 0x128441585f3046a 0x1172164c827009a 0x3f40b682090476 0x1ebc11789fe85d7)) (q (w 0x202c2b481530ada 0x1bd417588a30362 0xaf437086db11e2 0x2c542d187db02da) (w 0x2084279847f019e 0x20942988dbf19be 0xb244148bc113ea 0x3f424a84bb09c6))) (q (q (w 0xd844f184a11056 0x6e4026849d093e 0x2d46b241b9846a 0x278c1c1801b197e) (w 0x12ec02683fd093e 0x156408d81a0846b 0xe0c00d8d4316aa 0xdac11a84f10976)) (q (w 0x127c1b089e310ca 0x6e41fe804d093a 0xaec52e86248037 0x1d0439d86e50ef6) (w 0x196c19a851d1542 0x3ac43ed411b81fa 0x375416a873f02da 0x6c412811b1052)))) (q (q (q (w 0xe0c067823509ce 0x20841b180fd0976 0xd844f1886506d6 0xff4026849d093e) (w 0x13d40e3401b8372 0x139c4b2411b904e 0x168469b8b1502c6 0xf9407e804d0236)) (q (w 0x20ac2f984bb0892 0x26043ed411b904e 0x2c543c185a30dca 0xc7428e88230c4a) (w 0xb9408d882109e6 0x33c414847f0be6 0x12ec45f83890892 0x209c26a84950cb6))) (q (q (w 0x2094250882b01fa 0xd841c0838b1416 0x6c026849d093e 0x3f4757836081fb) (w 0x13424e849f0036 0x27cc58a401b824e 0x280a026ca271576 0x6c25f40fd9c92)) (q (w 0x46e19e89be8037 0x18dc5178a010bd1 0x6862958bba824f 0x119457483f511d1) (w 0x107421485ec8373 0x8d61c08448838f 0x332164c3b70751 0x178c21e40b18162)))))) (q (q (q (q (q (w 0xc1e588835085d7 0x1f9218ec01b10f9 0x198c42e43359386 0x418c41e43598cd2) (w 0x8400e844e8723 0xea619b87c48043 0x416c35088df062e 0x2fda1e4c01b1d26)) (q (w 0x199442d443d8d52 0x1c6b2443f8cc6 0x111633288248883 0x6c21f8a6b0232) (w 0x11be00d88a68233 0x11fe00d811108ed 0x11ba245c86f0e52 0x337c29a80cf124e))) (q (q (w 0x13640a88a5518fa 0x33c1f2848a891f 0xe1466f88450892 0x138c52a848f18fa) (w 0x123e25684951416 0x2292249c78508fd 0x6c59c449b8036 0x203c1978390894f)) (q (w 0x12fe393834a8977 0x136e00d8f951cf9 0x13bc1e28a270971 0xbc441444eb96b2) (w 0x112c06783c88a03 0x1bb43968c5f07ca 0x2f243ed89570376 0x207c3e28e931046)))) (q (q (q (w 0x125400d84c51056 0x23421e4c4c5152e 0x202c08881bb143e 0x1f6c415881f1046) (w 0x167c2718151029e 0x1314184848f1416 0x354435448f895a 0x123a28ac01b12f6)) (q (w 0xf261e484c5152e 0x3562247c607155d 0x5b447e452384b2 0xefc3c345258036) (w 0x2a241f284928a7b 0xefc1e28ac08b17 0xee479c853c8baf 0xd347de81608bdb))) (q (q (w 0x2d453745f584a6 0x14dc5464619800a 0x18dc30c88cc8c3b 0x107421485eb15aa) (w 0x4444c384da8c33 0xf2421f8629892a 0x196c53584ba8cb7 0x6c1e4843f092a)) (q (w 0xf9418684768977 0x33c224862114fa 0xf3445f83810f3a 0x31f43cc815109c6) (w 0x20a480881190fce 0x12547e088251046 0x242c49184c500b2 0x6c184843f14ce))))) (q (q (q (q (w 0xcdc08384da8233 0x11241f2847e89b7 0xf2408c46738702 0x138a08cc81f0976) (w 0x13ac2c544bb87ba 0xf2421f84951aaa 0x46600d84c50232 0x31f2147c401051d)) (q (w 0x138c53389230ce6 0x131424a811902a2 0x6c1e4843f0cb6 0x36743194119903e) (w 0x208a2c5c4ad0962 0x1cd232dc8250dce 0x37542f78673816a 0x280a343c4c50896))) (q (q (w 0x355408888e9161a 0x2052345c01b092a 0x18a4347c6650cce 0x177c5e546298792) (w 0x1a76298836b1c86 0x18666aa86191a89 0x1254695865b0fb5 0xf242758111098a)) (q (w 0xc4434e84e28cb7 0x12c40a88c7d0b16 0x1314695865b095a 0x179a32dc1190c52) (w 0xa3a34ec6330a0a 0x18dc2f385e905fe 0xea4345428f95aa 0x2c4477f83528753)))) (q (q (q (w 0x100407380cd1f5a 0x390c34388bf05f6 0xea40a88c7d09c6 0x13c4513828f0c0e) (w 0x196c08c86290612 0x3c821d4c4c50792 0x18cc6aa838b02a2 0x1f02343c4c5151e)) (q (w 0x122c193869f81aa 0x2a2419b83e51b5a 0x12546aa868b0c32 0x196c34384c50612) (w 0xc9e1e481190c52 0x3eb458890270269 0x10042ef80e70006 0xe0445f82fb0892))) (q (q (w 0x54463e84e31c86 0xea43438607064e 0x18a41e48309098a 0x124a08cc65b0232) (w 0x28146ac41358036 0x111408c43278602 0x1a7422441198792 0xea6262841d0852)) (q (w 0x2d4a08cc119103d 0xf2631d8bcb0b4a 0x20aa249c35910c5 0x198c26d41198232) (w 0x38ac40f88290f8a 0x20ac08c849508ca 0x136e245881e8233 0x20a43e282f1164d))))))))) (q (q (q (q (q (q (q (q (w 0x464259801b1016 0x18a633588288c33 0x3b2440a465b9016 0x196c30c468b925e) (w 0x32ec05a85ee8c33 0x6c797469d8896 0x16042cd8b568d77 0x1b262cd877c8d8f)) (q (w 0x49a368c0e51759 0x337c27885e90586 0x18cc35a88ed0a62 0x46430c86e18c06) (w 0x19b44348a588dcf 0x203c3e4883f065a 0x14d466f80cf0916 0x180c319849511da))) (q (q (w 0xf9400d86b505aa 0x207c067848a8dd7 0xf943758b4919be 0x12543738aa91b7e) (w 0x46430c86030c66 0x110c33988d68c33 0x186626286188887 0xc62339c8ed0231)) (q (w 0x1aa43428fd30376 0xc2408884770e5e 0x238418c46e78036 0x20f40dd8e931d2a) (w 0x23740a98cfd0dce 0x179c13283e50ce6 0x1f6c57284f10bd2 0x6c30c84951792)))) (q (q (q (w 0x20a433488248dcf 0x215433488508dd7 0x210c334883e8e33 0x17ac05a80e68e4f) (w 0x207a39ac44b14fe 0xf94375873b826a 0xc4427847358e6a 0x1d0637580588e7f)) (q (w 0x186424a86e70e6a 0x12cc08c46e78036 0x44452546e78dce 0x22a239ac01b19fa) (w 0x1fac0dd816d01aa 0xf9439a883d1076 0x54c2788cfd0d3a 0x125433988dd15ca))) (q (q (w 0xc2430c8bc90fb6 0xf9426d47358036 0x58412985cf1b7e 0x388c81f80cf1416) (w 0x186424a873515ca 0x1b9c305864d0c12 0x6c7fb44db8232 0x1a7639f869c8e6b)) (q (w 0x1fac45286831d6d 0x1bac00d81350f92 0xd6c184869d07ca 0x125426d86730e82) (w 0x46437386090c32 0x94c2e741358036 0x464259813489b7 0xe040d984e2826b))))) (q (q (q (q (w 0x6ce00d83090892 0x2dcc22780231995 0x19ce2d084ef06d6 0x1cea25dc1530975) (w 0x21220d9c1b307ca 0x6ca34ec84d0cd2 0x1f6c24a88ed0dd6 0x186409a8a971b5e)) (q (w 0x2de41b041358232 0x6ce2c0859b16fa 0x4d608c84b30269 0x4d2373c0d50d75) (w 0x110c2264135898a 0x14141b0841d0892 0x300427883c50a62 0xa3c17f81611822))) (q (q (w 0x180c35a8633145e 0x4641848619026a 0xa3e23188ec826b 0xd2a221c8ab1029) (w 0xa3c09a461998d2 0x1a7c38d41198232 0x299c49184770202 0x19ac40d41358036)) (q (w 0x2a4a39dc92710c6 0x4d439fca5b0512 0x13c44ee83e50b3e 0x1cec24a8ae51512) (w 0x12e43fc83c5077e 0x4d608c8d55098a 0x31a46378e910571 0x3e419082651016)))) (q (q (q (w 0x197449186e508ee 0x1d0600d849514ce 0x355409a841d1645 0x31a41a34135898a) (w 0x197437f880b0e9f 0xf943ed873f0e82 0x13c44ee8abb0b3e 0x12e41e287f915ca)) (q (w 0x46409a842309aa 0x6c39d84c51aaa 0x6c6348b12826b 0x20543c588128e83) (w 0x6c39d87411036 0x31bc7d88faa8e83 0x202c3a9c01b16be 0x3ba3a0c4950e82))) (q (q (w 0x14400481db13da 0xa2445083211f4a 0x34ac3ed84b90e82 0x4d426281190ff2) (w 0x248c805847681df 0x1cfa09ac01b14ce 0x4d2281c6610a06 0x3bc2788abb07ca)) (q (w 0x20aa077c4950e76 0x142c48841359ee2 0x289c22f84491512 0x13146aa80ef083a) (w 0x175c4f18bc281df 0xb8453d45d7898a 0x4643fc47418cba 0x1d9e20e8ac28ec7)))))) (q (q (q (q (q (w 0x222c2ea477d898a 0x1d4c3a747819446 0x1bfc39d880b0e9f 0x1d4e00d873b0cba) (w 0x284c3c2c0f91479 0x1d4c330873f0abe 0x1f6c39d84c5092a 0x12e41e283b9123a)) (q (w 0x135c544801b07ca 0x1df43b185d7098a 0x1d4e6aa80ef09d6 0x1da23c3c4c51a89) (w 0x206440a8811066a 0x1cec32e86ff0e9e 0x1d4c3c3474f8036 0x3bc6aa84eb0efa))) (q (q (w 0x2bb47d28a088ea7 0x2a4c2af85eb1426 0x1d3c33082890e7e 0x175c262875308a6) (w 0xee43b1891d0fb6 0x13ac3be84b9078a 0x1faa077cd5501de 0x13c43be85030e82)) (q (w 0x1cec2628d5515ca 0x210c08c87fd108a 0x6c077880f0f92 0x1cfc53583908e7f) (w 0x1f2419e873b092a 0x6c077880f108a 0x24747a387da8723 0x20fc25c83c50772)))) (q (q (q (w 0xe4427585d70efa 0x1ff43e4880f067a 0x355408c80ef108a 0x2cf43e240ef8036) (w 0x6c53389230723 0x1f4c7c78b3c8e7f 0x20ac67e873f0cc6 0x1cfc415474182a6)) (q (w 0x361454285ce8e9f 0x3aa406a89428ea7 0x1d3c41586630fe6 0x87c12e8cfd0036) (w 0xf141f287410ea6 0x1df425c8abb077e 0x2b946a187db181a 0x1d8c3308d551792))) (q (q (w 0x6fa3a0c4c501de 0x107422f84490a16 0x10fc24941bf898a 0x124e00d871a887f) (w 0xf9455d850b17fa 0x6fc21f882b0e7e 0x1d3a0dfc4c50cc2 0x13c43be8abb07ca)) (q (w 0x35543a0843f037e 0x10f432e41bf903e 0x22c3e187e30202 0x10f600d84c5087e) (w 0xa7405085fb04f1 0x26dc44182bd0a3e 0x1fc4172816d153e 0x1b94229885b1092))))) (q (q (q (q (w 0x1da213cc01b0cba 0x20a441087e705ca 0x174413c829d8036 0x1a7a13cc453123a) (w 0x54c67e894b1952 0x6c21f865d0d52 0x1fd40808bf68bf7 0x17ec6a282790faa)) (q (w 0xeac08c865d0d52 0xee41e2891d0fb6 0x131421f808b0972 0xb94373408b8036) (w 0x464045843c84f3 0x3bc6aa85d70efa 0x22e40f81bf09d6 0x178c077c7850641))) (q (q (w 0x13c41f28465024e 0x29220dfc8e90036 0x1fac43e86f505be 0x6fc42287c9101e) (w 0xd42e741bf8036 0x48c0258f3d078e 0xc843c080e502aa 0x12e41e281bf0512)) (q (w 0x10043fc8bc91942 0x282c57e84f111d2 0x46423281b91a8a 0x3554262808b092a) (w 0x20ac333880a806b 0x2114333880e837f 0xd60df8034878f 0x20243e18ec30295)))) (q (q (q (w 0x14dc7d1443d8ffa 0x32a43e245d79b4a 0x32a434f81488bf7 0x20ac1c8872f0d52) (w 0xb5466e46e78036 0x19fc29b82bd02c2 0x52410f86a30b9e 0x1fac0b680d51286)) (q (w 0x32842eb86e71076 0x54c3ed8cfd087a 0x13c41f280351792 0x351457e83c511d2) (w 0x4640dc8a0b0972 0x22c23284c51aaa 0x40428a40358036 0x202c3e287e7026a))) (q (q (w 0x48a28ac82b0d1e 0xa2460f83211062 0x131408c87f90a2a 0x14560458465006a) (w 0x46c3ed86df1d75 0x20fc1e38d2b067a 0x21143e4880f107a 0xd426284950a2a)) (q (w 0x178c7f587f88237 0x23a420084651406 0x22c6aa81190236 0xea422b411b806a) (w 0xf445b543a988ca 0x19144e585af0546 0x242c4a881651de6 0x1a944a181b51246))))))) (q (q (q (q (q (q (w 0x40406a88cb0d42 0x1f9c7f387af0bf6 0x1f144118fc1104a 0x2094332801b19fa) (w 0xa8c17d89128547 0x13dc30f882b0ff2 0x131469587db103e 0x199432242a382a6)) (q (w 0x1bdc3c48fc1104a 0x1e621e3c82b0722 0x20f441f856f0cca 0x17c41f283c7108a) (w 0x46c1518a0311d2 0x125401a83a91a8a 0x11942628d550232 0x2a5c01ac01b0116))) (q (q (w 0x5b43d4411b898a 0x48c19042a38f6a 0x239c40443a983ae 0xea43fe87c30fee) (w 0xea421e43c78232 0x168c3ed83c702a6 0x178c2ef85630ad2 0xf1408d8a030be2)) (q (w 0x10044f984b91a8a 0x13ac474877d07ca 0x13140458465006a 0x344a01ac1191aaa) (w 0x3b4c6b2408b8506 0xea65bf8c328237 0x2f221e3c9ad0c31 0x22c19043d1898a)))) (q (q (q (w 0x60c644408b8646 0x13ae2ce8910887b 0x14560c280e51445 0x228458180510225) (w 0x202c50f86188baf 0x6c39d887d0dea 0x31f471588dd029e 0x1fe401a84c50a06)) (q (w 0x13ac2788a2707a2 0x392c19045038232 0x2b4c3198b03192e 0x119463e8a0b0a6a) (w 0x1d8c2fdc4c50962 0x13c451380350a06 0xa0c0b0450389d6 0x2c0c4ac46199c36))) (q (q (w 0x94c499834f0262 0x18662ce904f0c32 0xd4412c8d4f1a29 0x13c4606815106a6) (w 0x140c1e887630c32 0x282c2714503806a 0x1866262846502a2 0x13c451385fb0ff1)) (q (w 0xd4281811909d6 0x3be00d80ee8a07 0x1f9a2fdc4c51a55 0x202c41488251f62) (w 0x17ee2fd87db0036 0x17ee2fd85150bad 0x44e5bf81130751 0xd428185fb0ff1))))) (q (q (q (q (w 0xdac1e443a98232 0xc442ef8c7d0a62 0x12b425884650b16 0x3f042a643c9898a) (w 0x3de22c5c82b1046 0x145a0bcc5a502f2 0xf241d445fb833e 0x25646ec43a9806a)) (q (w 0x12b42628e2b09c6 0x34ac1a98351034a 0x10fc262815100b2 0xd41d485030036) (w 0x191664a83068753 0xea601a83c90751 0xdb40778fbb089d 0x31a43f38e2b18fa))) (q (q (w 0x131421f84951016 0x1fe4089884b0036 0x13c45138abb07ca 0x46401a85030752) (w 0x20946b9882081df 0x20ac40588291f82 0x3bc3ed887d0eba 0x6c28183a9087e)) (q (w 0x169c6a4890c81df 0x5441a9866106a2 0xea43fc84c501de 0x207c08c80350a06) (w 0xb541b78cde81df 0x17a431b863304ca 0x1e643cd85f10cfe 0x284a089c01b0fce)))) (q (q (q (w 0x2447285a703a2 0x44c36885430cc2 0x13c44158fc10d1e 0xdb608d85ee8227) (w 0x1314232811318f9 0xea407781190ff2 0x44e24a80350a06 0xdbe3478cfb1035)) (q (w 0x19841a9890d0b4d 0x3284262811302a2 0x46401a85030ff2 0x3be1d484f101de) (w 0x3422089c13106a5 0x168c4884119843e 0x2a5c07743a981de 0x38ac3394503898a))) (q (q (w 0x13142d084ef009a 0x1fc41708260809b 0x8b41e342619092 0x1e6c33f82610036) (w 0x986414801b087e 0x202a1e3c2e11419 0x140c02687db04c2 0x13601a80ef0752)) (q (w 0xd4c1a8898301ed 0x1340a884bb01ef 0x13141d48e2b18fa 0x154a026c503006a) (w 0x31f460f86d111ca 0x13140268aa91c56 0x1363b180ef006a 0x3b42130ccfd0409)))))) (q (q (q (q (q (w 0x97a281c41d0852 0x321c31d814f0b0a 0x282c29a88dd19ee 0xbac6b2425f8b36) (w 0xc8c64b83210abe 0x131433084650262 0x8144e0847685d7 0x197453389011246)) (q (w 0x11241f285e30036 0xe043d38cfd0c66 0xbac79083d70716 0x31f425684c5092a) (w 0x97c1b787db08ca 0x1314256846518fa 0x3bc02687630752 0x35d418f425f806a))) (q (q (w 0xe9c0f981eb0ad2 0xd4c79086871bb2 0x54430c83271702 0x3bc3b183a904be) (w 0xf2425884ad098a 0x3be0268465006a 0x3bc36885d70ec5 0xd4262846518fa)) (q (w 0x5b43f84035809a 0x354626404d9092 0x97e12c8f1a81df 0x2282175c59b0bd9) (w 0xd440f436f8abe 0xf1c37c834a806b 0x366c33943a9845a 0x3a44077865c8793)))) (q (q (q (w 0x13141e887db15ca 0x1f6a077c01b0fce 0x12b600d8d2b1f62 0x41408183970e05) (w 0x179c1f2847708ea 0x18940b885f1082e 0x20843b4851d078e 0x21d449184ad09e2)) (q (w 0x3bc412879b14ce 0x31a43f388ed06ee 0x20a43e288230cb6 0x131424a881f1016) (w 0x1e6a077c01b006a 0x6c57541038036 0x34ac1e48360820b 0x13bc5ad84c5095e))) (q (q (w 0x13140d943c7806a 0x6ce01a84ab095e 0x14743f38e910751 0x20a463488251042) (w 0x36bc3ed868b1016 0x3bc1e381b3098a 0x46608c834a81df 0x3be01a84b301dd)) (q (w 0xc840e88fa50011 0x6ce20085e3063e 0xea66a58c530d11 0xc821e4c8ed0069) (w 0x39c2f184759f4a 0xc4422784010752 0x278c1ae836b15ca 0x40413c436b86b6))))) (q (q (q (q (w 0x20a43e287e71d22 0xf4413cc7db103e 0x6cc1b644ad86d6 0x13c425685a70752) (w 0xf241ad89e306d6 0xd407787630cc2 0x6ce00d8a3c81df 0x3bc1e38daf04f1)) (q (w 0x3be26280350966 0x302a13cc4650dc1 0x9e4077436b834a 0xc9213cc4c5006a) (w 0x3004073855b1f4a 0x36fc66f84011ee6 0x1d8c23288ed0c66 0x9e423e83c70c06))) (q (q (w 0x58213cc03501de 0x131413c43c7980e 0x3e940738cde84f3 0xc8c65284c511da) (w 0x18cc51782ff20d2 0x19441e284610d6a 0x3bc301876304f2 0x13c40934279806a)) (q (w 0x180c23086330a62 0x156c69181608793 0x28b41e4847d0b12 0x2d2430184b71e82) (w 0x314c08983228793 0xf2417f899f20d2 0x3d0451686330a6a 0x12dc6008b4908c2)))) (q (q (q (w 0x1d8c077860304f2 0x1b4463640ef806a 0x23b41478b031142 0x27b46a541138a86) (w 0xc4428685df174e 0x44c2788d43051e 0x19842818035095e 0x397a13cc76301de)) (q (w 0x20c4581431193da 0x9e2256c0090793 0xdbc4884279898a 0x1d8c13c80350226) (w 0x3f6a13cc4c501de 0xa3c278850b1602 0xc7c3308d1b0226 0x1d8c07783c90512))) (q (q (w 0x4122089c4c5006a 0x74c3308a971552 0x44c2628289063e 0x3bc01a82790ec6) (w 0x100428a84ac8227 0xb3213cc6031da2 0x2fb46e986b515da 0xa24768827909e2)) (q (w 0x44c3b1860319ea 0x364a01ac03501de 0x3be01a8a890ece 0x22089cd3b1051) (w 0x9e61698d3301c6 0x5220a2c01b0289 0x6c0a341498036 0x50e00d8142828f)))))))) (q (q (q (q (q (w 0x11da23cc01b08f1 0x6c21c44778036 0x10ee00d843a8873 0x11ea21bc01b086d) (w 0x6c4a5447b8036 0x140e00d86cc896f 0x291a285c01b1285 0x6c51d45158036)) (q (w 0x154e00d8a588a87 0x220a2afc01b14f9 0x6c32e45698036 0x17b600d8a668bbf) (w 0x2b5a1f6c01b07d9 0x6c53b465d8036 0x1a1e00d8a628ce7 0x2bea345c01b1365))) (q (q (w 0x6c62f468f8036 0x1b7e00d88868d9b 0x3492370c01b17b5 0x6c5fb46e78036) (w 0x1c6e00d87988def 0x3a8a39dc01b1d29 0x6c377473f8036 0x1ba600d86e88ddf)) (q (w 0x15823a0c01b1d6d 0x6c78745618036 0x1d8e00d87948e9f 0x33623bec01b15e9) (w 0x6c47f47818036 0x1e1e00d8a688f0b 0x3e623c5c01b1281 0x6c44a478f8036)))) (q (q (q (w 0x1e4e00d8fb08f23 0x3d1a3cac01b1889 0x6c78447978036 0x1e6e00d8fd28f33) (w 0x20d23cec01b1195 0x6c3b447a18036 0x1f8600d905e8ed3 0x416a417c01b1151)) (q (w 0x6c54f48318036 0x16600d8058906b 0x1d2a35ec01b0d79 0x6c536474b8036) (w 0x6e00d8ba890a3 0x126a42dc01d1cdd 0x193c4f348619f42 0x218e0b6850a8c9f))) (q (q (w 0x1aa40a2486580ea 0x21ae4fb80ee90d3 0x184a43cc53718a1 0x316443c461385fe) (w 0x16f40ae85370602 0x374c0d28a0090fb 0x14ac77285cd1b1e 0x350c2c8858309e2)) (q (w 0x11ac60481be9107 0xf2c0248566910f 0x21c01480090746 0x9fc1428189010a) (w 0x934129803702c2 0x14dc1b8888704ba 0x172c56685c709e2 0x282c4f38d431106))))) (q (q (q (w 0x11ac23285eb0bce 0x24047488206806f 0x12667e84370e4a 0x1243f488631261) (w 0x3d6c3ed8cfd1bb6 0x114c2d4825d049a 0x2032024c21f08ca 0x6fa042c8390cce)) (q (w 0x323c2c185cb0092 0x279c5058d4309e2 0x16446c781be8093 0x279c0248acd0a56) (w 0x11ac60485e51416 0x682024c03707ca 0x1d920c4c4650b3a 0x68623280491596))) (w 0xd3458885910b9d 0x50b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(13,9335043363591919697976),(16,999917878961627271),(21,693273021172001792512732831754),(22,10035389104203581497358),(23,62870636635062723996123271),(26,133605495619799),(27,5050924179499573064280495972040833),(36,5050924179499573095807342966636673),(38,8855473083357954695207),(39,8781708622316568699019),(43,76171514204273410609610896),(44,1117014766332076160),(45,13651113095330943262770),(48,8191345281055344517259),(61,1697181528371671154694),(66,1135024766727495766),(67,14362787991),(69,1094477525533655194),(70,109412029908191688335450154),(71,2398310943704054120463),(75,435806883542358030672054009992),(85,127242468005662085500534803),(88,116562393989269),(97,7121280982050149761170),(98,8117409665079062012051),(100,9002970475858109022365),(117,129207314825421),(118,134156727574675),(119,69521425977625283500105928),(120,56524071293059089365827752),(121,106114751733806),(122,16040878255),(123,74962256122557184735445136),(126,623997044361407791259945992392),(129,3440768),(130,66524816007216),(137,138555110080629),(138,120407060603014),(140,792353563128780953340575490104),(141,8191327264458147283123),(144,102265051635847),(146,119859250954395),(147,75264635376617605148704950),(154,138548934615101),(160,56220806559240034451636238),(161,157231907782670),(162,19193348118),(163,19193348110),(164,19193315342),(165,86446239720617425618026543),(171,71939720181063231424790694),(172,222104838832168),(180,13208413748962376736809),(186,76171514204247570341306537),(188,1121523314097250473),(196,1121528813870399705),(197,69520023853914703256576147),(202,891425031574052344718489616454),(208,5050924179499573145346938867712129),(217,576511335945879578),(220,9187573055922389033160),(223,16913006721),(227,1094498969097773234),(234,1058470171944280203),(236,76473450479738993033724076),(238,3173164278885084381190),(250,138554573168781),(263,85222285721734),(276,8929061902373466005673),(282,8191327264458147504329),(285,106113676992527),(287,33851841631294956146851856),(293,1396179110363332663),(303,9187564022332304752800),(304,1360166255524700202),(315,34456378341592113233592338),(316,7932924208295196278922),(318,9298276039463032750131),(322,616566985904977269944160297121),(327,139103053750487),(330,1414232548045725746),(334,9150620988538381803608),(336,297140974715081595626671513649),(337,8486322008206566809616),(354,1139539363484934301),(356,128656887865482),(359,842270998598467723),(373,1085496717645291693),(377,562997786136887325),(387,136902151078048),(391,91276150149420264703877134),(392,74962366798520776748540039),(398,3383424),(403,1121515067424448672),(409,1085473625149341856),(410,1116998272918487097),(415,8966117539901095993546),(428,138554572284025),(434,6936839127603273488371326264623110),(437,76473745663680668939722921),(438,73450582469827918042906806),(439,8966194109341635141815),(441,8781690634858845749382),(449,8191349782456284315798),(452,1135044011537080521),(456,1558331241366511698),(468,76473708774696121416556726),(483,1139544862318035112),(484,133603213631627),(487,1824019977129828369),(488,16174997679),(491,14228791441),(499,27506272503542194532073478),(502,3473536),(521,921139219441970303187357696050),(531,106115154436265),(539,1540279456911474710),(540,1540279456911376406),(541,1540278906820018198),(542,8781690607368437637255),(543,138555110064257),(544,8191327264458147283083),(545,8855301932278463569979),(546,16107184253),(554,1824024375511933004),(555,75264598469620857803808968),(557,76171292753258789115003036),(558,11142698173774585741350),(560,136903762043084),(567,119859250724886),(570,981887535050621063),(571,1558296054712647706),(572,1558296054712582170),(573,1558295504352788506),(574,9335174031210683580598),(575,1558296054712647739),(577,995407130629849244),(578,1085496717980590253),(581,414381199000559638),(583,9187573055923462799541),(584,8670960626972128403595),(585,85770497646614),(588,1414163272303001629),(589,3506304),(594,139103053766856),(595,68723839295536),(598,1094477526070345862),(603,8590114830),(605,999917878022512785),(606,34760233285634986286137366),(607,1562819443804274736),(608,391843957598208014),(621,8892393620597372362925),(629,16175128791),(640,16643530809),(641,20334166030),(645,216198623187353614),(650,252231819058135054),(657,1121528811319795872),(658,4722830383870988599310),(659,911232676960712175905661231149),(670,1085498366912733360),(672,5111781311226268831380319266767016),(673,563016481593032760),(675,1540297600732454999),(681,157234122432534),(686,15906463915),(687,576491542320398358),(688,4722848401019082522671),(690,8670987650767372263578),(692,576527280542253112),(701,33853944816841031007174696),(702,37480722275684918531293224),(709,13356577748428912345130),(715,15973687457),(734,139104932995265),(736,1139543212782157992),(746,73450729886136376067539078),(747,1094477526070435974),(751,3539072),(758,3408000),(762,616567590699964492784394895521),(765,8781695141206178603177),(767,9335052420824926757018),(768,120960977617050),(777,1121515068766822581),(778,1139545409590984885),(779,1139547061408899245),(780,9187564034429281640605),(782,1121528812863414441),(788,16644055105),(796,69521425968616432762773638),(801,69521167570066619963170950),(802,136902150979729),(804,8929174493463661822102),(805,842273747377537158),(807,76473745654672369502593232),(813,16644571265),(814,4722911482202070597687),(823,14757976291497346990144),(824,213856219643910),(825,576493191252230170),(826,218254266155014),(827,213308745809960),(828,222652312666118),(829,224851335921670),(830,224853617901608),(831,3449143),(832,37783101309046965024546833),(833,3514655),(834,3547451),(835,8590147606),(836,1116998822675218605),(837,562985691509047338),(838,3481873),(839,4722780864068108902429),(840,1139547609419407541),(841,216057524879400),(843,3449113),(844,1062179152879045114432671850506),(845,3416349),(846,1117024664419311718),(847,100066027339799),(851,9187573042176412975271),(852,3547423),(853,9187564045425672986807),(854,220455571390504),(855,3187043),(856,3187015),(857,6125540256393235927987932551790632),(858,1139547611231617208),(859,3186987),(861,252231818252861462),(862,576496490189807633),(863,218258695880776),(866,2711851),(867,1139543212648112304),(868,626472622171607642006290563272),(870,12765561280206010277917),(872,8191327264457543311495),(873,9335174029561080512725),(874,3186995),(875,17531416866987303042629638),(876,599232500440088165882096926854),(877,3383607),(879,4722884455657577693222),(880,576524531696156754),(882,3547447),(883,576496490391142429),(884,576493741612089370),(885,16644964481),(887,563016481593065532),(889,136355885244595),(891,19193585690),(894,1292603466162044976),(895,3547457),(896,3318099),(897,3099395317538511470598),(898,222656742391880),(899,1630433368712503394),(900,157236001693722),(901,224306009833544),(902,576509136654090295),(903,1842034374364004401),(905,3911088087781599674378),(906,106114953126033),(908,1117024664687747178),(909,576529479565672540),(910,3088727),(911,1544798451580813394),(912,3449175),(913,3514711),(915,1117024663614005338),(916,2842911),(918,3514715),(920,5111781311226268831380321414512840),(921,11585118278274758623261),(922,102265051414550),(923,139104597270728),(924,111829881547431942942285874),(925,1288149350664855566),(926,3449191),(927,69520097465186833368743983),(928,157234122645533),(933,599233709660938544266187636774),(934,3416427),(935,563012080190840879),(936,3481963),(937,614091105973980459235259318432),(940,492749472607348385689250130003689879191592),(941,7627097171416228316220263823319101),(943,13651153631026661179442),(944,12618662867560842321942),(945,70373106745392),(946,9003105606939157643476),(947,8486502194534135013576),(948,4722911480553876947000),(949,3416435),(950,3449203),(956,599230082514666465032343814304),(958,8458366497383761163934009743867930),(959,11806492703664504242205),(960,576487143736950822),(962,4722830383871055749134),(963,576493741612023834),(965,4722659247634904170513),(966,36573880323514957748928556),(967,562999985562935343),(968,29058351118),(969,544997681681326127),(970,30790016974862),(971,62126769537071),(972,4722884429816101527578),(973,86446830160559465074343983),(974,216198623455821838),(975,1053937981860438171),(976,5111781311528574055189794104475704),(977,116011027546259),(978,8966153571994233585811),(979,1080969473349263407),(982,14832836817),(984,626472622208528154501192302766),(995,1085468127255675049),(1003,819750799357165583),(1004,1360113478899417105),(1006,1080943079768596527),(1008,4722929496602325114972),(1021,116010826260627),(1047,211692274780913678),(1048,1288149350664855574),(1049,133605830647955),(1050,576527279736946744),(1061,76171477315281164759916679),(1064,70374851567638),(1068,693308382694947378185122226186),(1069,8781474434036232544391),(1072,70374851321870),(1074,3800277003555106373649),(1075,3383583),(1076,29058351126),(1077,8486502194534202138824),(1078,1396163716999209010),(1079,157236270161942),(1080,783720353071489158),(1081,12550815771),(1082,3449209),(1083,8966176093294126874824),(1084,1121528812863496361),(1085,13872496542763753201752),(1086,1121529364297031849),(1087,4722911475605000609830),(1088,13872528070710125060161),(1090,3481959),(1092,100617260703894),(1097,76171219038350535755694252),(1099,1058448728514674830),(1100,11142297321521979711530),(1103,12550750235),(1104,133603213631658),(1105,1441214007528063023),(1110,792347517355773034457530327096),(1114,1094477525801844870),(1115,11437526296992653131814),(1118,1080995317913796655),(1119,999917328803635350),(1122,126457864577158),(1123,1062978716488294539),(1124,1085496714558021771),(1126,837771247731761298),(1127,139104596893867),(1129,1139543212648366292),(1132,1121530463808848073),(1133,1085473625350676640),(1134,1085489570484134048),(1135,3416379),(1140,1121522765482574024),(1142,16980353224),(1143,1139531664957218976),(1144,3481903),(1146,1396217599444312102),(1147,2810143),(1148,391843957598208026),(1152,3547439),(1154,1544761063621574670),(1155,106114617548960),(1156,9335052420824927125704),(1157,3416445),(1158,106114953126063),(1159,213310893555784),(1160,1949911),(1162,12550815883),(1163,842269349062525062),(1165,842273747645841542),(1166,1062978718233223343),(1167,132504104665263),(1169,3416411),(1170,2842967),(1172,9335174030110299455672),(1173,139104395960529),(1174,1139547611231748312),(1177,132504104575136),(1180,1040432130981970062),(1181,8929260079443331440723),(1182,1134992872366907451),(1183,8486340029205837258813),(1186,72846562286359978792247457),(1187,74962293218737005958398120),(1190,102816619602090),(1191,1085498366644265136),(1192,3481969),(1193,1135039063399211180),(1195,94905289007684416478355482),(1196,136351858475181),(1198,8634076146023963771018),(1200,1035929631336022183),(1203,12550750259),(1204,12549775403),(1205,102816753819802),(1206,1116998822675251360),(1207,1918659564040838266886),(1208,32340684347767820887670790),(1210,1670866251771428886),(1211,11142315338119445266446),(1213,1441222253865304119),(1214,132504104665257),(1215,9150639005139001606187),(1218,13208332681418425950255),(1220,11585073225236054728730),(1221,1071985919098314891),(1223,8670987630975357599883),(1225,1139543212648317098),(1227,16980344949),(1230,139102986346675),(1233,1071952929991499918),(1234,2434173912501107104681488659439663),(1235,16980476021),(1236,1103514963975757970),(1242,1085497268072218825),(1245,138546586230899),(1246,13873000952519625211960),(1247,14020088508102268911676),(1249,136352327213111),(1250,8486502191235264069775),(1251,8486502191235264069766),(1252,136903963369680),(1255,121510733488328),(1259,121510599164104),(1260,8191327264458147061907),(1261,999919527894032538),(1263,134704738697416),(1264,134704738697353),(1265,14564384972),(1267,16711885004),(1269,100615380688935),(1272,1090000867967975594),(1274,9298280542513307254996),(1275,14832853192),(1277,13872528070710125060152),(1278,8634112159971199967296),(1281,9187577558973267247304),(1285,16174973137),(1287,122060287877280),(1290,15772401710),(1291,122060556279968),(1292,1139543212648243404),(1293,8855486591412219510928),(1294,1139547611231781084),(1296,119311374540934),(1297,1094477526070509718),(1298,8966117539351138853014),(1299,133605831188693),(1301,16980541659),(1303,136905573990569),(1304,999917328870744214),(1305,19193847834),(1306,1094498968359362743),(1307,931027632500577751654766149697),(1308,999920077314203793),(1311,1292566082363932698),(1313,1121518367436062870),(1318,1080985970856861853),(1319,1135037413930541228),(1320,13356005721448725102666),(1321,9187564047074940551344),(1323,134702725243050),(1327,1396217593001820182),(1328,66526292623374),(1336,869291496448458889),(1337,8486484144393913065499),(1338,9187577559523492823249),(1343,999917878962176135),(1344,34456525915544701768908806),(1345,106113609965617),(1347,75264524642109965081100456),(1348,8486502191785355919560),(1350,1121523865061089449),(1351,9187577558973267239112),(1352,28790415386),(1354,8486331036855090659496),(1355,16175161566),(1356,8590647322),(1357,130307027828941),(1358,1067475171974742216),(1360,13208413754460270772294),(1361,869295345343209638),(1363,9187550532427432263849),(1364,15772475614),(1365,13208386729564038815782),(1366,8781695141208057888968),(1367,1121530463808970968),(1368,338961285294703048514827667893209276227788),(1369,11585037213481465954351),(1370,1080992019110232231),(1371,1121529911972389045),(1372,1558296054712582203),(1373,9298276039463033012434),(1374,122610110701752),(1375,8670969634171383144587),(1378,8781713157805590659276),(1379,139104530301141),(1381,1949915),(1382,1121528814205984976),(1383,1441214007528054831),(1384,101167352135815),(1386,1121530462130938039),(1388,132504104657056),(1389,132504104632497),(1391,1288079527045947421),(1393,133605831123122),(1394,16175128798),(1398,119861331779735),(1399,1085489570752209041),(1400,122059549286545),(1401,616559428347343398083389521968),(1403,1071984270166769703),(1404,157236270391325),(1406,76171514199766513923891408),(1407,12953452601),(1409,133603213631642),(1411,1121529912576630989),(1413,1121529914053157077),(1415,4464630030378501595162),(1416,136902151184556),(1420,1540279456911474743),(1421,8781442908838840983698),(1422,1666466560019808338),(1423,16175194158),(1424,8892195431974849224860),(1430,1666430276203339874),(1432,1139547609688015048),(1433,1139547610761887957),(1434,157240565358647),(1435,940909693458729988909940834361),(1439,12549775387),(1440,3039579),(1441,8117522254519990460556),(1442,8781713157805590683866),(1445,37480832969660159670714408),(1446,114852675792886373922201692),(1447,73148203422957272563351750),(1448,132504104468625),(1453,1139544311555875029),(1455,9298239962829606625341),(1456,106114617417873),(1457,1085496717980950733),(1458,15973703895),(1459,8523395679382683443335),(1460,1630361895557636173),(1461,36271648864101102147436584),(1463,76473487400253688167137481),(1469,8892402627796627038377),(1471,102816082534539),(1472,129205166907531),(1473,1855553419583356976),(1474,73148203431966121018425546),(1475,1085489570752659616),(1476,14161502355),(1477,1089988771796639931),(1478,8633918497494803005611),(1479,623994324130717185556325417147),(1481,132505916858528),(1482,8929224050653896777929),(1483,73148535482366097423524041),(1487,139104395952333),(1488,599233709365912283561411625098),(1489,599233709365916789913845137612),(1490,1121529362820833482),(1491,1094477526137757862),(1493,32038452888361113923944458),(1495,136902151168176),(1496,589329584920792334981152489639),(1497,1139544862318362829),(1498,8929061901822569136274),(1499,75264524673627467636146349),(1501,8781695141208057913558),(1502,9298280542513307295960),(1503,76171514204273961841959128),(1504,9298280542513911234761),(1506,1085496718383546573),(1507,11806492736650255753272),(1508,16175055023),(1509,4706091024657837519533771406647470),(1510,1139547610493149365),(1511,139103993299117),(1512,139104932823221),(1513,139103993299149),(1514,1089973926376145066),(1515,73148830697834615089316020),(1521,9335174030111171870889),(1524,623997044361407791259610415304),(1525,8929206035155875692742),(1526,1094503914618151085),(1528,8892393620597372199057),(1532,1067475172176052429),(1533,9335174031209609765079),(1535,1035945570160394329),(1536,139104933011692),(1537,66498742309026112384155788),(1538,1121529911972421813),(1540,76473745663681218024734920),(1541,76473745663680668939780273),(1543,921139219441970303187357958226),(1544,139104597401773),(1545,1121530462131069129),(1546,134702725243034),(1547,139103993233608),(1548,227054990057486),(1549,136902151168160),(1552,1121529913046376658),(1553,616567590404861637347895853268),(1555,1094477525197996179),(1557,9187564047073665196177),(1559,76473708765688922161709228),(1560,12618090910408166268950),(1562,1396163716999208998),(1563,5050921700294099916831578119569564),(1565,1139547609419415733),(1566,139104932831449),(1567,1139547609822265504),(1568,1139544861915709645),(1569,1049444828398821536),(1571,9335174027911947329752),(1572,139104530170037),(1573,139104530301109),(1575,9187523502581115920545),(1577,1139544862251368625),(1579,1135041812513890484),(1581,1630397080600928354),(1584,74055672631994578025996458),(1586,102816082509963),(1587,1116992769119412278),(1588,136351656190009),(1589,1058448728716075162),(1595,1441220608355999797),(1596,1747432393037717551),(1597,1824007880018452495),(1598,14832697501),(1599,999917878492332189),(1600,1441222253865295925),(1601,1819489987075645487),(1602,16980476117),(1603,1121528814339956912),(1605,8892402596458196713614),(1606,981904030141407378),(1607,1121528814138884313),(1608,133603213615274),(1609,8670987650769452613770),(1610,106114483224721),(1611,133603213394067),(1612,990879889489027212),(1613,139102986313901),(1614,1049465169229701263),(1615,164378196393990),(1616,1121529913046163637),(1618,12550750355),(1621,9335052420824927109274),(1624,1103514961828012178),(1626,1094495120403939478),(1627,9335169526511208620205),(1631,1094498968963571890),(1633,18438037404183536125165574),(1634,73450582456316567458594962),(1636,623997044361407791257462661287),(1639,31131758528153741401669642),(1641,8855274904080005603375),(1642,111829918476942290041921591),(1643,1878064824006098994),(1646,132504104665261),(1647,1049460773398061206),(1650,8523413698179507732623),(1652,8892402614600943927465),(1653,126035239624317294332043293),(1654,9187564047074940698790),(1655,139102986543277),(1656,8634058074443668545626),(1659,9187564047075276095689),(1660,1071985919098724522),(1662,9664061455),(1663,8818534579561804955823),(1664,12483526683),(1665,1080966175620202523),(1667,105560699969583),(1668,1071959527463968938),(1669,1071959527463968941),(1670,133055739748507),(1672,1139547061408858292),(1675,1085464278964977830),(1676,995415378779332754),(1677,9335151511013455913098),(1678,9335110971469245931693),(1679,1139539913509036205),(1680,102816082665626),(1681,102816753819818),(1684,1085498367650988208),(1685,15503966383),(1686,616567590146589204267715207318),(1688,73450730043779953600913542),(1689,968374537145409671),(1690,8670987648018593210506),(1692,8929066406522781909138),(1696,1139544862318518449),(1697,16175194339),(1699,8486321992267675230262),(1701,1139544862251368620),(1702,76473561182699992212930731),(1704,8781483441785578791054),(1705,869297544567799968),(1706,1135028616763613340),(1709,1080994218401956011),(1710,1139542662825058485),(1711,157236001726493),(1712,623994626140594960057253593254),(1713,122609775304850),(1715,1071953480082710663),(1716,8228076619823022727334),(1717,139104060121269),(1718,5111783787408652625982233968566452),(1719,134702725259445),(1720,13577348635934797389872),(1721,111225640025577860217970735),(1724,139104396075228),(1725,9187564045973885362352),(1726,16980476104),(1727,1121528814205984944),(1728,1053963273782313164),(1729,914332989407846546),(1731,139104932954293),(1732,136902151110825),(1733,1085489570752692436),(1734,8633913996085943459883),(1736,132505379938449),(1737,4908912643605202259445476209877192),(1738,1117024664621359272),(1740,13355929156955920621615),(1742,1121524415823773900),(1743,1121502422369714342),(1744,132504104591520),(1745,1117024664621293736),(1746,1121523865061171383),(1751,15772401839),(1752,131955691233424),(1753,73148720008353628869181578),(1755,1103483076057931942),(1756,9039854957905986379926),(1757,122057670385831),(1759,8597218688323234226386),(1760,106115221586095),(1761,106115221545133),(1763,8929061902373466046630),(1765,9335151511563212071084),(1766,132505177284623),(1767,1071984816164249742),(1768,76171514199768713148104873),(1769,136901614297260),(1770,9187478466036227449016),(1771,999917328736551072),(1773,14362787863),(1774,121510733488343),(1775,9298276039463032750258),(1776,73146875099735434166681735),(1777,102266795671575),(1779,106115154485424),(1782,8855473062466562695215),(1784,119860794843274),(1785,599232499111769452597506064552),(1787,74962293209700666021634215),(1788,101167351849095),(1790,9298276032309361516649),(1791,1080985970655518864),(1792,14462490573459618586630),(1793,132506789331121),(1794,9187577559522485928113),(1795,76171514204269011489185942),(1798,132504104468526),(1799,76171219038350535755956365),(1800,74962440810696296556298390),(1801,120960977551514),(1803,1121528811319910573),(1804,12550594707),(1805,1053945129088696492),(1806,1053945129424298158),(1807,16980476123),(1808,139104396075227),(1809,132504104657065),(1811,139104395952301),(1814,12953518225),(1816,4612231017210325950493),(1817,12550815787),(1818,842273747646120104),(1819,1135041812513841332),(1823,106115221545129),(1824,136902151102633),(1825,136903225057464),(1826,1540294300586934359),(1827,1117010367546597430),(1830,113643749955257346237980728),(1831,129205167063215),(1833,1094495120471548039),(1834,224852074258438),(1835,8191345281055143190685),(1837,7121285486199533084817),(1839,1094477526137757831),(1840,6899911046515666509959),(1841,1121515614361501830),(1843,12618117945200271351830),(1844,626472622134709651906699378859),(1845,8154424767462272884882),(1846,9298262511619103187123),(1849,76473708765688922161709233),(1850,16322417233370934451429382),(1851,968375087236792467),(1852,1040432681274720431),(1853,8523238036351483216022),(1856,9187568552321285021865),(1857,9298280542513306992820),(1858,9298280542513239957673),(1859,11437499272096421175318),(1860,76171366630310925731004551),(1862,102816082665619),(1864,126456051392551),(1865,119857236893723),(1868,1139547611231748280),(1869,66498447125093785481150608),(1870,837755298705260571),(1875,3948013091778749390865),(1876,9150620988537844391975),(1877,1085495069049110694),(1879,1094495120404390089),(1882,6125438744705404038538038238920710),(1884,1139544311555645621),(1885,11806492730053185994799),(1887,5838921751),(1890,222654258888719),(1891,747786514375139103323181146126),(1894,12953444497),(1896,1099011913835569335),(1899,9335174016363987919017),(1900,106114953125934),(1901,824257699600760999),(1902,102816284008587),(1903,1914089222441812010),(1904,842274297670418579),(1905,213858971246598),(1906,1121530463808970936),(1907,1085498367919128721),(1908,1085466478122492072),(1910,999917875270754449),(1911,8966135553199758000274),(1912,1396207697397170198),(1914,120409476538522),(1915,544755279328478220417351524496),(1916,1121529912375124149),(1917,213858702778378),(1918,9335137999660925690013),(1919,58337496888945382551404692),(1921,1121528813266370720),(1922,999916226003312780),(1923,139104933011676),(1925,139102986379445),(1926,13872496542763753201720),(1928,891425031574052344718489354278),(1929,8892402621749917253808),(1930,2176950012070290743302),(1931,136904030511321),(1932,136902151151776),(1933,1121502421631434912),(1936,1121518366965891229),(1938,61479310120983581885907971940762877992),(1939,9335174031210683621558),(1940,9003105606937009897652),(1941,16980476061),(1942,1918673077040220094479),(1944,1139532766012571808),(1945,9187582052676618625184),(1946,1089998668676251814),(1947,1292559484488859662),(1951,1139543212849725616),(1953,626472924366146514227314466984),(1954,1139544311555612853),(1956,9335174029561348661420),(1957,1010267275345448851108805279782),(1958,7261399777570449922909246547361830),(1959,1085495617529675945),(1961,1121518367771558048),(1962,101167352037399),(1963,139103053684881),(1964,5132066197012267425455825563115734),(1967,13651113095329869389874),(1968,8228076619823022727303),(1969,19646963250823611354791942),(1970,1099011912292032595),(1971,130304678666394),(1972,1071953479478657070),(1973,130845172359183),(1974,8117409651884519751819),(1975,8781708637711678005421),(1978,102816216883354),(1979,869297544769151130),(1981,9298262516566905512115),(1982,12214345785),(1983,1558304301049856011),(1984,76473745663672971553325268),(1986,9335174031209408135340),(1987,1080943082922696719),(1989,1080983767806246939),(1990,200662080110598),(1992,86447125308448151752818735),(1993,136904768684089),(1995,8929264565456276480169),(1997,100616455241785),(1998,1121528813870317752),(1999,981902378725490711),(2001,616566985831122729758635704488),(2002,119857237680263),(2003,842273746907775115),(2004,134702188298408),(2007,16980533461),(2009,842274297670418578),(2011,623997043402050974995499638963),(2012,1040455773703315625),(2015,133603213615258),(2016,131957099831405),(2017,111829881506892948957519927),(2018,9003105606937009922230),(2019,11437823592292419944470),(2020,1139543762806513837),(2021,98967926169768),(2022,128105185681579),(2023,108203104088588605979025455),(2026,7626800101776696917023053826572344),(2027,7626800101776549144912080545464376),(2028,1139544862251368629),(2031,10552519497145681133582),(2032,11142887365091176865806),(2033,8855491099955487432747),(2034,1080963428250927248),(2035,131951059410991),(2037,981887535050621074),(2041,106115154313361),(2048,157242646298711),(2054,138554573144173),(2058,8966081492959786098866),(2061,69521425950599285541626006),(2068,8486371569801828384942),(2074,9298212957725321977899),(2081,9335142504910961410216),(2082,14631256091),(2086,7121285486749557293206),(2087,76171219038350535688724649),(2088,8855504605810728960144),(2089,981886983817609243),(2094,8633918500243380732072),(2100,130304208887976),(2101,8855306450726129352848),(2102,1053939631262097546),(2103,106115154485408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9403786a90291 0x376c04384370052 0xa1404283030352 0x13844f380610012) (w 0xa9446689611416 0xdc426184530c62 0x6fa030c46b08ca 0x18431a85bb069e)) (q (w 0x16ec5d740618b3e 0x1840df82fb0c6a 0x1d9405e81890342 0xdc1f280490bd2) (w 0xde2358c0908ca 0x10e2024c73f0fc5 0x18606c816d120a 0x582042c59109b5))) (q (q (w 0x6fc042860712fa 0x11ac6048a0b13ce 0xde01b862f0c56 0x313a0c4ca0b09c9) (w 0x172a0d0cc870a6a 0x6841b085830bea 0x21e42cd81891416 0xa161298bb68313)) (q (w 0xf2e3b2860702c1 0xf2c278848f02c1 0x362c4e484c3050a 0x134c49942859416) (w 0x62443c8284891f 0x197c6c54189806e 0x30220c4c0370312 0x582142c60311b2)))) (q (q (q (w 0x18cc31d8607034a 0x321c67b853503e6 0x62414281be89b7 0x23e43f34037806e) (w 0x6243ca87e88313 0x342407c87db19fa 0x17a47e282650646 0x41a40b0858509e2)) (q (w 0x2b541a681530b96 0x197c78381bf0c26 0x28bc58584dd09ca 0x6e4302863705aa) (w 0x62601b835d08d2 0x16e433084d306a5 0x18140c486330b8a 0x19820dcc03708d2))) (q (q (w 0x6fa142c6330b72 0x62453a8a1d0372 0x209c01b860508d2 0x62647b843a806f) (w 0x56c0d28a4f0b9d 0x23b44f384da8373 0x12843b28d431416 0x136e30184ab095e)) (q (w 0x1646319853511d9 0x136e30184db08ca 0x6841fe8d4306d9 0x131430c845b186e) (w 0x36941ed835d06b6 0x13043f341a18a6a 0x99467e836d903a 0x504411445b8bde))))) (q (q (q (q (w 0x116c2f1831f1056 0x376c2e78cfd20d2 0xd343ed859b1a86 0x237425d8bc90cc2) (w 0xf6c43c84c30946 0xb5431986071b4a 0x6fc0d085350c76 0x506413803709b6)) (q (w 0x5840d0c1511265 0x181c43c81411aaa 0x136c0df85350c66 0xdb20a0c827006e) (w 0x132c5e487db1b9a 0xb5413285850b96 0x2b5431b85eb09e2 0x1814585841d144e))) (q (q (w 0x3be40b0803504a6 0x209c26d81bf10f2 0x94c29e8361006e 0x3be40a0887902c2) (w 0x209c01b84db037e 0x116e0a0803713ee 0xefc042862d069d 0xf2c12981a10972)) (q (w 0x289c4fb80350eca 0x21e40a0845b1a86 0x209c01b84db037e 0x1d9431783508283) (w 0x136c0df86611a86 0x135c2328469104e 0x273c01b81410992 0xde01b814108d6)))) (q (q (q (w 0x16f478b8bc113ed 0x2ac20a0c0370ba2 0x166c6c584dd06be 0x140c763445b8986) (w 0x295c8148ddb0092 0xd3431a8c570552 0x2142e781db043e 0x2163ed8cfd0b7a)) (q (w 0x21431885bb069d 0xe841ea8a390ef2 0x11945c28ba30776 0x167c0a0845b08d2) (w 0xdc2e8859b0b3a 0x3a4441740858986 0x2160428aca8283 0x37ca1d0c01f0319))) (q (q (w 0x1fe222dca950552 0xbce41587c505e6 0x60c04184411559 0x123c68b821909ea) (w 0x584834841f0b0a 0xf844f38613155e 0x35fc2e683c11a52 0x321c2de852b1d0a)) (q (w 0x172c26986608307 0x247a220c1ef06a6 0x864220848f9622 0x37440c1818d003e) (w 0xbfc48f401f8b7a 0x7c10b844102c2 0x2b1200fc5bd1ba2 0x18da0c6c3d50b7e)))))) (q (q (q (q (q (w 0x327410c444189a2 0x16140e485c91a2e 0x17440c1801f091e 0x13cc0c6401f806e) (w 0x60e2e58d7f0b92 0x20ac40f83eb0721 0x248c1c8c81d031b 0x24446ed81490d42)) (q (w 0x6841a9815319fa 0x1f6c04285bd006e 0x21440f448f803e 0x5144378e9c8973) (w 0x1a84491818c89b7 0xdc04285bd09b6 0x63625c80d702a2 0x36e456a44b9903a))) (q (q (w 0x3bc6c5450385f6 0x18dc295841f0a7b 0x16f45e084c50c76 0x131429e45bb88ca) (w 0x123e2478b108a7b 0x14f420e89c90b72 0xd3471b8aaf0c66 0x2f0428185bb05fe)) (q (w 0x12e426284650896 0xdc2e880850b7a 0x16e42e2848e8973 0x272456a86330c6e) (w 0x1034205841d083e 0x17440428aed016e 0xdd205bc4b9006e 0x29fc2248bc115ca)))) (q (q (q (w 0xdc2e885bd098a 0x20721bac18d103a 0x2dc0c6837508ca 0x362c20f8284816f) (w 0x13ac47480ef1392 0x17445e084c5010a 0x3be23285bd006e 0x367c7308e1901d1)) (q (w 0x385c7408e35059a 0x76c52b418d85f6 0xc7c0d8879c850b 0x2fc07c87db19fa) (w 0x18dc30982af080a 0x3bc0c68087010a 0x21f40b0834f043e 0x2dc66e80370ba2))) (q (q (w 0x323c14240bf82a6 0x2fc2688e030c6a 0x174443e8161069e 0x1c05b8cdd006e) (w 0x2fc48a8008817f 0x2140a88475016e 0x110470240bf816e 0xd3c05f81610552)) (q (w 0xdc2e8887d19ba 0x33f46ed8140817f 0x2f540d890691afe 0x2fc18082ff069a) (w 0x3bc0c681530fb6 0x2fe01b85d1016e 0x2fc126859f003d 0x174405b80ef031a))))) (q (q (q (q (w 0xbfc5ea401f806e 0x2c441a740b7869e 0x3be0b18f10817f 0x2de05b81c5017d) (w 0x14fa05fc4451055 0x50631a846b1a56 0x183c18181a51a51 0x18da142c2ad0b7a)) (q (w 0x13d21bac2f71b6e 0x10f410b83730392 0x138a121c5a50486 0x337c29f443d9e26) (w 0x11d607f8146888b 0x322a247c4c70c71 0x3cdc0a444b98b3e 0x3a2281c07509d7))) (q (q (w 0x1c0a29ec003000e 0x80a2dcc411014e 0x64c66145bb8326 0x81404f80410026) (w 0x24040a48147040e 0x294a009c29f0d52 0x183c55745f58b3a 0x18660cd8b6a8c27)) (q (w 0xd222ddc5bb0d65 0x4e37f834b0026 0x50a318cf0b12d9 0x1aa42ef463981f2) (w 0x1c0e1e089f08d67 0x177a39fc90b0bd9 0x74c4d147798dfe 0x6ec33947e98b46)))) (q (q (q (w 0x6e335801a901b 0x27c23ecc22f0fb1 0xb0476e48398906 0x85c027821c90c7) (w 0x168c0e882c71c6a 0x1c7638e89fa809f 0x1c7240dc5f31035 0x2a6a38ece670be6)) (q (w 0x17c47b2486f88da 0x6ce1f581b290f3 0x197c56284af0ca9 0x6240a1487d8986) (w 0x130c32f81828313 0x220e62d8bd48307 0x221e13780ff11f1 0x2a3431982850c75))) (q (q (w 0x133c32742858a6e 0xa1632f82850992 0xf545e2852f0d91 0x234a327c35b06be) (w 0x19b441246c99e9e 0x13a442a488b9016 0x223e5e88160911b 0x19542658cf711d9)) (q (w 0x19342c848918cbe 0x163c14289e7111e 0x202c31488910b1a 0x20ac405866d104a) (w 0x15fa2c8c80b0cce 0xee41d346299f1a 0x22466918bd4911f 0x225666a8b410d99))))))) (q (q (q (q (q (q (w 0x196a44dcddb0291 0x31a419a489d93ce 0x22962508ba2866b 0x6fc44e84af173d) (w 0x53c26f489d9116 0x36fc31948a78966 0x22ae46e8f309153 0x183c202cd930809)) (q (w 0x176c5a08476915f 0x2b32458c26501f2 0x26d447648b39416 0x2dba45cc4dd0c9a) (w 0x22ee25088ed09b2 0x13d2460cc470b9d 0x24b42ce8aa717c6 0x2ccc6c548c38a6e))) (q (q (w 0x184e30988b29197 0x22740df85911195 0x183c53a888b0cb6 0x222c32d84dd1b16) (w 0x22ce2c881bf113a 0x2304259824f02a9 0x22cc476853509b2 0x6fc2c8889d1156)) (q (w 0x2f52127c88b0cb6 0x26940b087f903d6 0x18cc16a81a50c22 0x1f9c12787db1252) (w 0x2304405866d0cd6 0x208c476853509b2 0xdc2e888b31176 0x164444e88ab0cb6)))) (q (q (q (w 0x93e41081bf1116 0x18745e68b2102c1 0x136446084b3049e 0x23b429a85911156) (w 0x2274445865b1166 0x22e4557424f837e 0x22ac45984d9049e 0x6fc44e865b1116)) (q (w 0x163c30941bf8b22 0x2abc30888c302c2 0x164618e8b82849f 0xfac23b461385aa) (w 0x19ae0df84b68cb7 0xd1a445c0f90d0d 0x136c3fe47798ef2 0x16046be48319062))) (q (q (w 0x158c1db8ac4913b 0x187434883c69167 0x22e635e87ae878f 0x166c2428c2b0fb6) (w 0x8940b38780890b 0x36642a883b11696 0x59e2f6874d0376 0x91477e877f0f89)) (q (w 0x9a40b387db0b3e 0x121441184e90bb2 0xc7408186f50eda 0x59e0ef85a90c7e) (w 0x22ee2cf82451a15 0x2304132862d1529 0x1db412a8d910bb2 0x13a435e81030f5e))))) (q (q (q (q (w 0x163c32a84851046 0x59c3fc88bb0fb6 0x183c30184f3104e 0x58441083c70be2) (w 0x19520b3c61d0d22 0x35f212ac58f05d6 0x187434881610b1e 0x59c16a863b0a6a)) (q (w 0x59e0df824f1016 0xbae2ec876d0205 0x33c21a844d1039 0xb5427e855f06c6) (w 0x1cf431986370a36 0x17742f883e50206 0x1db4410826f0bb2 0x93c0b387e70206))) (q (q (w 0x15b444143c7837e 0x1fe42f6874d0caa 0x59c0df8611078e 0xf4440e4435904e) (w 0x18ec47a844c890b 0x13fc36f851b06c6 0x207424287db1d22 0x40c39e867f1042)) (q (w 0x6fc2f886e107ca 0x209c0b387e7049e 0xfac250881e889b 0x6fc2f886e1089a) (w 0x194221ac435104e 0x1f6c2cf81190e0e 0x146c16a84ff1d22 0x1fe421a86330c6e)))) (q (q (q (w 0x1cf44108827078e 0x1bd42f6874d0206 0x93c0b3880b063a 0x180c09343c7837e) (w 0x13a41e3412782ce 0x15142788127104e 0x223a093c24f1042 0x158c02a86550942)) (q (w 0x208c2cd85811326 0x30042794055824e 0x49c411858100aa 0x16444054055849e) (w 0x93e18e875c824f 0xbc440543c78b66 0x2ab41c0850e886b 0x12160378146889b))) (q (q (w 0x30d22b1c15306a9 0x1f9c14e82e515ee 0x10da14ec82908b2 0x2a62348c45901ae) (w 0xb944de47078202 0xd8c58187e7053a 0x3e47338439104e 0x1a1c39188750cfe)) (q (w 0x35c237849b0206 0x207c412865f08b2 0x1314414881d0986 0x1a0c0a2429d8dd6) (w 0x339410e48838222 0x17740b181b109ce 0x1bb43b882bf0632 0xfac13788830dc6)))))) (q (q (q (q (q (w 0x130c40f81110cbe 0x1bb6262881d01c2 0xebc1ce86c50381 0x11fc23d81e3008a) (w 0x1a143968319062a 0x4442ee87730ee2 0x87442d8082808b 0x374c0e482430a7a)) (q (w 0x13d432f82d31cf2 0x90c13787e68487 0x13d42a2804504ca 0x207441383eb09ce) (w 0x1bb43f3404583f2 0xdcc0028025176a 0x207c32f80450a32 0x209c3fc84c3053a))) (q (q (w 0x15243894045898a 0xf420a837b075e 0x11fc23d83191f86 0x1dac0a18b190876) (w 0x1a0c391872d11be 0x9bc15f86e30dba 0x58c0c087e701c2 0xfac3fc8111008a)) (q (w 0x207c262881d104e 0x13a438940458986 0xf420a837b075e 0x11fc23d83191f86) (w 0x1dac0a18b190876 0x1a0c391872d11be 0x9bc15f86e30dba 0x90e1f5811101c2)))) (q (q (q (w 0x82c3398baf037d 0x82e32f856b0362 0x17c417d84411835 0x1db42f685db037e) (w 0x18ea18ac72b1246 0x146c17d8c1b09a2 0x22142f684ff037e 0x13a42ee876f0ed6)) (q (w 0x11ec1ca820b1046 0xfac088829d062a 0x1fe40b182430fce 0x130c40f84c5103a) (w 0x2f44332882a8417 0xd3c266890d0d0e 0x207c3fc81111836 0x6fc54c43158986))) (q (q (w 0x6fa1b9c2fb0633 0x33c441849b062a 0x82c1328373059a 0xa740b182430fce) (w 0x130c40f87f90222 0x208441284c5103a 0x18d4235853e8417 0x371c1548375062b)) (q (w 0x18da1cec2cb0452 0x220c3b84315862a 0x130c40f87f919aa 0x6221d7c4c5103a) (w 0x373c25e806f09f6 0x18dc31a831508a6 0xa7432f83af0be2 0x90c13783eb0222))))) (q (q (q (q (w 0x131440e87f91042 0x1f9c07084c3103e 0xa74262881d073a 0x209c02284f30416) (w 0x1f9c13788f8808b 0x1140c4c2d506e6 0x207c3fc8111053a 0x131440e88270986)) (q (w 0x1f9c7488242808b 0x116c18a420b9042 0x13441aa83188487 0x371c6b6819d1dae) (w 0x82c1b9824302ba 0x207c3fc8111053a 0x131440e88270986 0x207a105c0450fb6))) (q (q (w 0x90e3fc84c310a2 0xc5626690510ca9 0x20ac1a88baf02a6 0xa7441281bf0cca) (w 0x207406b8242873b 0x3e5c1ce8415898a 0xd42022c20b008a 0x17c40df820b8882)) (q (w 0x1f9c07083af0486 0xa74262881d008a 0x20744138189104e 0x1fe4088829d098a) (w 0xd4a022c4c3103e 0x30447838c53099a 0xbfc41581610c06 0x20940df86650602)))) (q (q (q (w 0x314c1a94189853a 0x12da121c6031822 0x9441cec7db19fa 0x116e1a983af8482) (w 0x20ac19b84970ef9 0x3c1c3e286a104ca 0x13340a8870911f2 0xbec3f38ddb08b6)) (q (w 0x44414e84c5103a 0xb54261881f0ff2 0x20aa22dc0450312 0x1f1223dcbc71e0e) (w 0x11ec196882b0966 0x219c37a8347178e 0x202c23dc2d51466 0xa74262881d08b6))) (q (q (w 0x130c40f87f90222 0x202a22dc0450312 0x62422d847b1622 0x44414e84c5103a) (w 0x114261881f0ff2 0x11ee12b856288b7 0x11414e86070415 0x1104121420b88b6)) (q (w 0xc2c3be42438c06 0x44446f829504ca 0x11fe3e284970ff2 0x90c2208c4302c1) (w 0x199441586031d32 0xa74412820b082a 0x1052022c45b008a 0x2072022c045037e)))))))) (q (q (q (q (q (q (q (w 0xebc0b0420b9466 0xd441a9830105fe 0x35c57c87c502a2 0x131440e84c3103e) (w 0xb7c4364243853a 0x2c0c19087e704ca 0x90c4058a3301f2 0x1142ef86a90dca)) (q (w 0x20aa1d7c4c5103a 0xebc33281891d32 0x18ea1d7c29d104a 0x133432a445b957a) (w 0x22440f581ef06a6 0xc0417d82ff02c2 0x6fc332882b08b6 0xd9c11e807a88b7))) (q (q (w 0x228c1a5810f0216 0x35c519843b0292 0x114c722410b85aa 0x12f4085863a897b) (w 0x1aa439182431016 0x116c2ef849b0dfe 0x20841d7882707d6 0x2074261881f104a)) (q (w 0x42e022829d098a 0x10ec1d7c7230935 0x207432f850f06c6 0x13ec27386e089f7) (w 0x12f227dc8270be2 0x13ec319850f875e 0x209c22d83eb01ae 0x2074261881f104a)))) (q (q (q (w 0x42c022829d098a 0x3b440768c8c88b7 0x114c40e8b190fce 0x9942af87e681db) (w 0x3b41f285eb1da2 0x130c31780d7075e 0xb5402284c5103a 0x3b622d8189053a)) (q (w 0x1d3452884731465 0x177c2f687e10d52 0x2074261881f104a 0x18cc2f88189098a) (w 0xa74076892d1056 0x42c277882309ce 0x21cc51943af88b6 0x162a29ec6a909f7))) (q (q (w 0x90c18145499c66 0x3ee40c482b30d66 0x18cc303810b075e 0x3b622d829d01da) (w 0xa2451a8b891ddd 0xebc07687e70313 0x11426284c308b6 0xebe2f0901481db)) (q (w 0x116e1f5871f0979 0x1c8c52884711631 0x1f842f6849b0e9a 0x20ac41187e70cca) (w 0x209c74c8877075e 0x2eec2f884e708b6 0x18ec31a845308d6 0x209432f810b01da))))) (q (q (q (q (w 0x131440e84c3103e 0x202a076c045053a 0x177c16f86a90486 0x131440e80d70abe) (w 0x90e1a881be8217 0x17ac13284d10216 0x18ac0228ed10fce 0x1e8a085c29d01da)) (q (w 0x130c0858c8d0bca 0x1522085c4c5008a 0x20ac33285ed0e9a 0x1bc31c43af904a) (w 0x3843ed889718d6 0x58c5d387e71d22 0x40c354873d09fe 0xebc27788210bbe))) (q (q (w 0x1ad42f0882b0cca 0xa74412810b0c6e 0x11407684e70a36 0x308a085c4c5103a) (w 0xebe26284c308d2 0x240422e847b19f9 0x177c3f38e910a4a 0x1f6c2998ba71042)) (q (w 0x7340e983cb0d4e 0x181426284c30362 0x1ad441586650c6e 0x262c64943cb875e) (w 0x130c32f83cb0646 0x3b40858045104a 0x38434343cb853a 0x3bbc144845b8fce)))) (q (q (q (w 0x207426180f91066 0x191a22ec665098a 0x11cc34344718e7e 0x17b43f0874d0a9e) (w 0x358a239c66501c2 0x11cc3f38a350ff6 0x3f0422e83230362 0x181441583cb1046)) (q (w 0xebc31b86b50be2 0x130c40f88250216 0x11414e84c5103a 0x99427d410b81da) (w 0x12f431b85f10bb6 0x126c3b586830e46 0x209441586650bda 0x209c1f58045053a))) (q (q (w 0x207c262881d0216 0x33bc0b043af8986 0x14c429988ed1662 0x1176076829d0797) (w 0x54c0d3890d0629 0x1b840df834f06a2 0x184422e882109d2 0xfac076829d0be2)) (q (w 0x131440e810b104e 0xebc41184c3103e 0x11ce0df849a862b 0xc5431b84c90ca5) (w 0x279a18ac29d075e 0x12f631b84c91882 0x18440b0853b182d 0x13ee68e84bd0c1e)))))) (q (q (q (q (q (w 0xc843f386831669 0x186c1548d6f0936 0x197c562854986be 0xc5427d882b0cca) (w 0x130c08584c5103a 0xa740768825008a 0x20ac33285488a9f 0x131440e831509f6)) (q (w 0x3b441280450216 0x262c2b24549853a 0x15245c78599074e 0xc5427d865f0a9e) (w 0xa7402280ed0986 0x152428786368a93 0x209427d882b0cca 0x207c0768045053a))) (q (q (w 0x207408588270986 0x58227dc315098a 0x12f44768611179e 0x13cc2988533075e) (w 0xa74085831509f6 0x8b42c8410b81da 0xebe40587db062b 0x348c17f81d3037e)) (q (w 0xb544128c1102c2 0xbfc0e983ae897b 0xebe16a88251a46 0x3e443683730fcd) (w 0x19fc18f832304ca 0x5840e682d50206 0x12f44158665075e 0xa74412881d0c5a)))) (q (q (q (w 0x3b408581ab098a 0x14f440e43af808a 0x177c1328045098a 0x38408582d50abe) (w 0x20aa25ec4c5103a 0x6fc33282ff08ba 0x42c14e8825097a 0x5844678bd488bb)) (q (w 0x6fc33282ff1056 0x303c1cb8a50897b 0x43388775121e 0x1d8421d841706ce) (w 0x1d343b587231efe 0x126c37082711246 0x13a425e855f0bda 0xddc3b2882707d6))) (q (q (w 0x2084278853f06ba 0x20943f380e108ba 0x187c262881d103e 0x18b40d582d5008a) (w 0x130c076829d0216 0x1f6a000c3af1046 0x164407c822d1a42 0x202c0df82d506e6)) (q (w 0x417b816105f6 0x114076810b0356 0x1314412881d053a 0x1163c885de8003) (w 0x42e259815111dd 0xfac14eccd70bd9 0x109c078834e875f 0x54483740f19b86))))) (q (q (q (q (w 0x11767708fb2884f 0x131455b87fb01d1 0x12f613f82cd15a2 0x173227dc23d0ec5) (w 0x904684450f8b3a 0xbfc1a74549838a 0x158e3a883ec8a9f 0x11c62b7866508e1)) (q (w 0x101a2b2cddb096d 0x17bc57180bb090e 0x85a243c2830642 0x142a1d0c2190742) (w 0x2f4149456b9bb6 0xc563368314817b 0x7ac0f98c011121 0x17862b686508b33))) (q (q (w 0x3d22303ce4102c1 0x15b43ad461b82be 0x295c32846398be2 0x1b166b58d108d6b) (w 0x23b4255852d1a51 0x1b7615a8f108a5b 0x3e72376c2e50ad1 0x25b2384cee518ae)) (q (w 0x5440d083511dee 0x25ac2c0879e8e27 0x337238fcd6b1a46 0x39aa39fc5bd12b2) (w 0x1d6e19085ef1066 0x107424080bb080d 0x57c2cd8e1a883b 0x22b440747618506)))) (q (q (q (w 0x1dec51b476f837e 0x30c43f547738dea 0x1e7e0d28fca8f23 0xe4a3f0c35306a2) (w 0xe4e26c88ed09ae 0x198226cc5f30e35 0xe6c1f3471b8002 0x12246c1848c8737)) (q (w 0x1fee4f184dc87cf 0x21462c48c611821 0x21aa439cfe5069d 0x21ae26289c908ca) (w 0x30ba43bc21f0b21 0x6fc34348839aba 0x23060df85ec915b 0x230e35187210d21))) (q (q (w 0x1f0a2b1c5630aa1 0x1ff2465c7c91572 0x40423c476f8ede 0x1bfc491876f1196) (w 0xd3a3b7c5df0bda 0x163c4a348cb860a 0x9bc33948cd82b6 0x80e11682028ce7)) (q (w 0x1ef2468c5571a35 0x174c21b48d385ca 0x1a8c43a87210c4e 0x116406a88f90dee) (w 0x3c617a80f08c4f 0xa4a37bca1900a9 0xc8c190906d175e 0x235e091832291ab))))))) (q (q (q (q (q (q (w 0x2f5246cc0750f39 0x3c4a46ec65314ae 0x69c1a747ad8f5a 0x204025832291c3) (w 0x370c0f58e5b0097 0x7413d8161069e 0x21c402540818586 0x740408d891cb6)) (q (w 0x7616180811c7e 0x14fc1ae838d1f6d 0x12e13d82891d06 0x9ec3e38ee91a2d) (w 0xbae27482ea8103 0x3b23e3ce811f45 0x216c7e581a70492 0x197c48d827b1ec2))) (q (q (w 0x222c19140ed8586 0x18ec29a800090b7 0x21c6161835b13ce 0x2445ce270001) (w 0x222c142c161050a 0x982471c27b11da 0x254c45942618f4e 0xd7c03648e58cbe)) (q (w 0x264220814f1cda 0x240413088e50136 0x13cc64985df0362 0x56c0d385330a6e) (w 0x9ec1448e830986 0x204dc7db037e 0x73464984f30e12 0x37e400c809b02c2)))) (q (q (q (w 0x9ec43888e30986 0x3b448d82890586 0x14cc2798b8e8137 0x3ddc1af8161074e) (w 0x54422081231cda 0xa1c04d818d1836 0x3a0c261865f01ca 0xa2448d887111c6)) (q (w 0x204dc27b0586 0x1ce440e40ed831a 0x207c41388231042 0x3b4460876b074f) (w 0x130c04d84f50a32 0x394163828904ca 0x26e32f891b004a 0x18da076c60f0e6d))) (q (q (w 0x102671b84090836 0x3f2c32a81a70725 0x198419188d50aae 0x7cc2aa85948837) (w 0xeee32a84890776 0x177a220c2c3069d 0x1aa441588250cca 0x5847bb80f9028a)) (q (w 0x3940c680cf02ea 0xb0c144891b04f6 0x26a41dd44898882 0x19842448a2b0942) (w 0xa240c6809b050e 0x636220891b01ca 0x106c0ba8f7702c1 0x306c0a8818d0246))))) (q (q (q (q (w 0xa1c1448dc10882 0x246c012801904f6 0x3d4a0bac2c30136 0x63663e8af1029e) (w 0x5642ed80a70cf1 0x1904176876b0076 0x230434384b70672 0x214c40987630b22)) (q (w 0xeee0df856f0af2 0x16ba127c1bf049d 0xe9a1ddc1bf0776 0x1f6a20dc5a512ba) (w 0x1a1c07c841b1a0e 0xeec0df88c10ed6 0x994412882b049e 0x5d404d800b019e))) (q (q (w 0xa1c48d80e50812 0xb0c1448e830a36 0x2e04d866104f6 0x33ba127c3cb1e69) (w 0x83444f43bb895e 0x2a6c31581af0d0e 0xeec2578d4b0caa 0xf2e0df83bb02c2)) (q (w 0x58425981c511ad 0x2294721853b09ba 0x279c31d86d306c2 0x198412785a70796) (w 0x9ec14382890016 0x6407282c7019e 0x5d4161809b004a 0x7344f8400b9236)))) (q (q (q (w 0x584250864d111e 0xd84721853b09ba 0x279c31b863b0da6 0x942578bd2804b) (w 0x93e67e8148804b 0x7d60fa83bd13e1 0x1c0a127c099049d 0x7d60fa824f076e)) (q (w 0x2092127c1350ec5 0x202c12783bd845a 0x7d40d88261031a 0x6fc2ef89010d52) (w 0x12c29d81a70fb6 0x225c55480251d06 0x26c0ba800b058e 0x33c48d8df90032))) (q (q (w 0x6613d82c30512 0x1f6c0fac3bd1015 0xb0c6fc82c7112e 0x93e48d81750016) (w 0xf3412783c71049 0x644f380fd09ba 0x3a0c025851b0a76 0xa240058aa9004a)) (q (w 0x6fc161809b04f6 0x3e45d0400b82ea 0x1dac0df8687074e 0xa2413287091182) (w 0x394067827b050e 0x2a5c48d81750586 0x2e7a00cc09b0016 0x24a423589e711da)))))) (q (q (q (q (q (w 0xb0c04d800b0032 0x3e42de88ac8017 0x1ed200cc15b1f4e 0x1d43db87bb05d6) (w 0x16f40df825b0cd6 0x16341ec85ce804b 0x6bc1c789e10066 0x92401287da8067)) (q (w 0x187431a85f10066 0x99400c81610a6e 0xb1c067827b0512 0x66161800b0006) (w 0x33b2012c1d10101 0xa2427a80190b3a 0x28647ce4019858e 0x16044f884f30746))) (q (q (w 0xa2400c81d71326 0x216a00cc2c30016 0x72c3e380cf037e 0x1c24741853702c2) (w 0x94144827b0032 0x66163800b0586 0x96420805b1079 0x1f44019c05b0f99)) (q (w 0x20ea040c0250202 0x1dac04087cb0202 0x2060df88c10d0e 0x962ed83eb0049) (w 0x2c001811f0c95 0x2062f880808137 0x314a07ec1a70c6a 0x2dfc07e804b0102)))) (q (q (q (w 0x9946e08939042a 0xb0c16380cf04f6 0xa2404d800b03a2 0x74335404b8032) (w 0x76067804b00de 0x263c223817909e5 0xb1c1448daf009e 0xc074801d0016)) (q (w 0x102a00ec2870016 0x743ed404b883e 0x13e0eb8838803b 0xd22040c1cb03ed) (w 0x2bca04dc81516be 0x2094415880b026a 0x3f04248881e81fb 0x5143e2882b0202))) (q (q (w 0x5d64e480e8826b 0x1bd404d85b3079a 0x4d4352886712a2 0x7d400180cf01fa) (w 0x18dc71b8e830a36 0x272204dc0031cc6 0xd3c72d80e900ae 0x39b41af8f7b0032)) (q (w 0x2c0018e630c6e 0x3f61618289050e 0x3dec00c809b0039 0x2c0018e630c6e) (w 0xb0c144828704f6 0x3db204dc0fd037e 0x3dec04d842d022e 0xa1c73186371cda))))) (q (q (q (q (w 0x26e00580030586 0x75c6ad83c102e9 0x26c32a80190006 0x2a7207ec2870016) (w 0x3a423284c51baa 0x3f4191811f0096 0xa2432986550c1e 0xb0c0058003050e)) (q (w 0x169c38d40e98136 0x18ec3268531009e 0x12cc476846b0c6e 0x2c144809b01d2) (w 0x740fc82c30032 0x660008a4c8017 0x7617e85371d05 0x3322022c0f90089))) (q (q (w 0xbf400e82d11cf6 0x2c13d828902c2 0x26e2fb8970803b 0x22074c0f11db5) (w 0x253470e81d71c32 0x58207ec0e902c2 0xbe46b441359b86 0x1f420bac24702ee)) (q (w 0x5e6132827f0e66 0x11d20d7c2fb1b85 0x99437442498d06 0x142a127c0cf059a) (w 0x58c067825b99fa 0xb1e1bf861884c3 0xdfe0cf896b02c1 0x3e742fa84251415)))) (q (q (q (w 0x279c31d438f9dca 0x370c0bb8e348747 0x1621d3c2d1059a 0x36ec6f341af835e) (w 0x6be0d7817702c2 0x24341ba82a90281 0x1646cf82fb048e 0x16417d81af069e)) (q (w 0x5840bb81568283 0xdd63018c52835f 0x20aa1dec1511835 0x371c5548c0b052a) (w 0x23c4411820702c6 0x1a8435281bb11be 0x340467e84750f3a 0x16417d81510f8a))) (q (q (w 0x5043ed8fe70ff2 0x3f9413280591836 0xf060a08059175e 0xf0416682611b3d) (w 0x1f6c02c82fb1fce 0x54c60d41418282 0x3fca0a0c0590282 0x6745d7426182a6)) (q (w 0x96a0cec2f905a2 0x5dc3ed825b9fce 0x674067826102c6 0x371c4708e98833b) (w 0x2fc17c815d033a 0x6760a086eb0282 0x122a1e0c0d70915 0x1bac0a043c787d6))))))))) (q (q (q (q (q (q (q (q (w 0x208c5548df28797 0x1e7482881bb1802 0xef46808cfd175e 0x1f6c83587f91fce) (w 0xf2c17d819d04c2 0xef630d816084c3 0x9846d782fb1b86 0x50405f83cb033a)) (q (w 0x67607f88d88283 0x3bba130cea710a5 0x350c32a809d006a 0x3f242e8866104ee) (w 0xa6c71181610b1e 0x89c18b82651bce 0x6ec559821f0446 0x50415988231fc2))) (q (q (w 0x1a8446f8d010f5e 0x1f1423a86a511e2 0x54c67e87f902a2 0x195204ec81f0fb6) (w 0x12846f38e230b82 0x23c47f0809d043e 0x1f1467e84750d4a 0x50454b815302a2)) (q (w 0x50456c87f90fb6 0x88e3318828813b 0x1aac54a422780b2 0xa544ab82651046) (w 0x33f423a86a111be 0x5443e28e231a02 0x89c17d8c1b02a6 0x1f6c0a0809d1056)))) (q (q (q (w 0x93c343409d8ff2 0x5045e4809c849f 0x1a8423f8826813b 0x198c1799001161e) (w 0x20742698c1b1052 0x125c3fc8111098a 0x130c40f87c51056 0x33ac3504141813a)) (q (w 0x2ebc41490010cc6 0x125c0a085cb0ada 0x207c3fc865f1056 0x1f14262881d0986) (w 0x19520a0c09d0342 0x16f4466858f0a5a 0x50604e865f0282 0x379c0a08e2302c1))) (q (q (w 0x41bc2668d788283 0x12f4111877c84ef 0xcdc24b882702f2 0x248c13b882b0722) (w 0x3a9c350882311be 0xbd421387c508ea 0x1f6c3d7816119fa 0x934129825d04b2)) (q (w 0x207c0888141043e 0x27426184c50ff2 0xb2a04ec09d0002 0x370c1d3800b01d2) (w 0x1bac02c40e985f6 0x404e80e900b3 0x1e94250812281d3 0x7bc36286551606))))) (q (q (q (q (w 0x402c41418396 0x5e606b881c80b3 0x367c0e5c00b05a1 0x1424703429585f6) (w 0x2072179c2fb1992 0x96c06b8d0d0706 0xeec0f98f770caa 0x2c179904d069e)) (q (w 0xbec07487db0002 0x1c6c0b18c1b02a6 0xbce04e8059052a 0x96e16680cf04b5) (w 0xbec07487db05e6 0xa540b18c1b02a6 0x96a179c09d00b2 0xa540b182f30512))) (q (q (w 0x16417d8c1b02a6 0x16604e80e90fb6 0x350c2ce87a51cc5 0x741668e610b3e) (w 0x385c14a86a70b7a 0x165c17d809d00b2 0xa5460d82fb0d4e 0x3a604e80591c2e)) (q (w 0xb340748e8101f9 0xa5470b801d1cc2 0x16404e82fb0b7a 0xc840c58122803b) (w 0x1604711804f1c6a 0x3a666e8e211af2 0x3a4415801d044d 0x164572809d02a2)))) (q (q (q (w 0x3a4711905c81d3 0x247c02c809d19ba 0x410c02c40e980b2 0x3a607482f905ea) (w 0x7407482271055 0x3872074c05915b2 0x388c0b080f104ee 0x3a404e80591f92)) (q (w 0x38d417a845c81e3 0x1f1207ec09d02c2 0x207402c81a11c62 0x20a4413865f1222) (w 0x20ac261881f003a 0x2982078c0e901e2 0xbe423d87db19fa 0xfac07880fd02ea))) (q (q (w 0x20744138829103e 0x3a432f89110986 0x251455140e9803a 0x3c632f825911b6) (w 0x134c45081ef0b95 0x3c407e893304a6 0x3a414480590cbe 0x50470d40f1813a)) (q (w 0x377c162831f2052 0x2b945e48d431c3a 0xa240788661152e 0x27402c801d01d2) (w 0x1d6c2408034803b 0x28d42c786551606 0x22e202cc28915c6 0x7bc7e585cf1b22)))))) (q (q (q (q (q (w 0x202c3ed81bf1142 0x18b416a8ae3003a 0x350c02c8ddf0bd2 0xa240ad8a950ec2) (w 0x1663308ae51792 0x16404eca971c35 0x175202cc2891792 0x2c0c41980f50a1a)) (q (w 0xa240028e1905a6 0x14341b784f081d3 0x3c614482d30cc2 0x6140b08bed0b4d) (w 0xab4169819f0cc2 0x12b414482cd0bd2 0x3c433080e900b2 0x16410888a080b3))) (q (q (w 0x166330828905a6 0x3c6067801d1159 0x16602c8b0301f2 0x205a07ec6fd1465) (w 0x6fc409881105d6 0x5d632f88a48283 0x34a20c2c15f17a9 0x253c6c5418b9e9e)) (q (w 0x278c6c541a186c2 0x6142ca42278942 0xd74076425b9ab6 0x72e0e582ca81db) (w 0x9de1ae83f31955 0x5ee0bd82fd0395 0x179a14ac4c7067d 0x16f402a42cb8c06)))) (q (q (q (w 0x7e00f81be80ab 0x190a175c59d209d 0x1424742f3800a 0xbe63338bc685eb) (w 0x6fa17dc66d1d75 0x2140df43379622 0xcfe1ae8456810b 0x6e21b7c35d0ecd)) (q (w 0x198c38e41b98356 0xf2e2628dd6874f 0x1c7a1ecc59d0a59 0x16f437b440982be) (w 0x71e0e3875a8837 0x13a113c4c5044d 0x18ac457404f9702 0xd661ac87a0884f))) (q (q (w 0xd22220c1bf0edd 0x10fa1a4c343037e 0x131c13b4337866e 0x111e334876884ef) (w 0x136222bc1bf0e95 0xbdc7a1445d8cc6 0x11fe38c8fd488f7 0x2292244c24d0fb5)) (q (w 0x180c213448f8986 0xd6630f8358884f 0x21fa248c3630875 0x10742f544978a3a) (w 0xb3a256c3210ca6 0x3dac61a42cf823e 0x13662fd8e98897b 0x142623a80ff147d))))) (q (q (q (q (w 0x14363de86690f71 0x14663df86630f79 0x2022296c0350ff5 0x1b322cbc8070cc6) (w 0x17b41f584951246 0x17566af87c88b83 0x17d63e986690f9d 0x17ee4018669100d)) (q (w 0x1b3a0bbc1770fb5 0x19943e742498492 0x9449d46198faa 0x582012c29d0ed6) (w 0x37c42b3461d933a 0x232412285cb0c83 0x51a321c5850392 0x171a325c4770e52))) (q (q (w 0x160c45985cb1f9a 0x3543f5458399f2 0x199e06a87f48b8f 0x4a409280470279) (w 0x19ae1788806824b 0x19b63fc893d1015 0x3f7a0bdc17b02c1 0x1d3c41246a78e76)) (q (w 0x49409b46ab9056 0x140038082824b 0xaf414c8a808d8b 0x3540a446f7857e) (w 0x1ace35988308dfb 0x1c0e0df8335024d 0x2272384c0d50fcd 0x1c6e12c86c78d8e)))) (q (q (q (w 0x24f43e1833d1011 0x1ac635887428e3b 0x138c32f8b4509c9 0x1c7e368800889cb) (w 0xe94225820f0919 0x131414a83fd14fe 0xa5658c87e6841f 0xe961e481db1141)) (q (w 0x632394ce5f0bad 0x29320c6cf2107ba 0x277a399c3d707c2 0x1cde25988a7142e) (w 0x2bc41e589e30e65 0x1cce488881c8797 0x196232ec3eb0cb9 0x171429f47399e66))) (q (q (w 0x12ac6ce473b8716 0x1d3e64d874b895e 0x1d6e1f589a70dc1 0x376c0c2848b0091) (w 0x740a982410fb6 0x7cc10f875b037e 0x122e1f5843103d6 0x138c24584e91041)) (q (w 0x1cec64d84950002 0x56c3a788ed0a6a 0x122e0f98c011936 0x18b408082430365) (w 0x1f3424a84cd0ca2 0xc8c400475b8966 0x1e6a3b0c0f9020e 0x9043ed86a9030a))))))) (q (q (q (q (q (q (w 0x6fc00e872f02a6 0x138c3b081b308ee 0xfac24587cd0eb6 0x1d3c39d84b303d6) (w 0x125425081f31802 0x1f6a245cc9b02b6 0x1fac7cf87b310ca 0x6fc00e82510482)) (q (w 0x18b40e5473b843e 0x17543fe865117aa 0x1aa444284ff02c6 0x57c39d85df07da) (w 0x3004218851b03d6 0x20ec27484b303e6 0x1284245883d0e9e 0x404548448b9936))) (q (q (w 0x209a2eac25108e6 0x122c0f9873b9802 0x122c5f5881c8917 0x300425588ed070a) (w 0x122e64d84a103e6 0x1f143f383eb1129 0x209c3a7c81f0ff2 0x2d3c0278df3103a)) (q (w 0x13cc68f887d1b66 0x18b44768531070a 0x57c24586510be2 0x12cc24a81eb02b6) (w 0x7cc60084af0956 0x3e42245cc9b0942 0x6fc39782510d52 0x1f44083868f08f2)))) (q (q (q (w 0x1b9c40b44af9082 0x1a3e10f8241037e 0x1eec1ca89f104c1 0x1a3c3ef85d5095e) (w 0x210424a81eb043e 0x326c25987d10942 0x18ea130c1f31802 0x12be40b81bf0c26)) (q (w 0x2014257801d0309 0x30040f5821f04c2 0x1faa130c48b03e6 0x25d466a44af910e) (w 0x1f243e080d904de 0x18cc2f8874e8bab 0x128425984950612 0x184e00e848b1936))) (q (q (w 0xf1e2ea83c7095d 0x9822eac9250875 0xfac1e046138c26 0x128425984950f92) (w 0x164440743c19936 0x18ec16a83c10b82 0x122c10f8613037e 0xf0664d84a104c2)) (q (w 0x3e440781bf01f9 0x7ac10f87fd0646 0xb5400e8c9b0942 0x1fda07ec48b0c76) (w 0x1db41a58f5f12ce 0x11dc397872b0dfe 0x87c07e83eb0202 0x19442f8849503d6))))) (q (q (q (q (w 0x740df81f31936 0x3f6245863b05aa 0xc8c18f83eb1161 0x7ac07e87c30f92) (w 0x17c425084b3092a 0x3f60f98c9b0ca2 0x11da2e0c1850f85 0x61225fc101097e)) (q (w 0x184e0f98c0103d6 0x52a25fc495097d 0x9043ed85df0d52 0x87c25f87f704a2) (w 0x17041f586130942 0x326c25981f31802 0x192a0a5c0fd03d6 0x1eac3ed810100ea))) (q (q (w 0x52c0df82510482 0x17041f58613092a 0x326c25981f31802 0x122c7c980fd03d6) (w 0x52c0c287fc8297 0x7ac13083c101fa 0x326c25081f31802 0x6fc09340fd903a)) (q (w 0xe0416a84e3069a 0x13145a7863b11da 0x87c600848b01fa 0x326c25084ab03e6) (w 0x57c01a8d1081fb 0x326c07e84a103e6 0x20a408287e6824f 0x98670c8fea8297)))) (q (q (q (w 0x1f0c4b58fcb0645 0x69407c81010222 0x3254499850c8203 0x122e74990528783) (w 0x57c1a980fd12d9 0x21a439744bf803a 0x746ed849508ee 0xfac41345c1898a)) (q (w 0x404262881d0b82 0x12cc266835306a2 0x17ac1f285c08c27 0xd4c25981010c26) (w 0x13341a882ad054a 0xf9446188308203 0x170640e85eb095a 0x189c393824d0811))) (q (q (w 0x12bc3fe832101f2 0x1fac42185c11082 0xa9415681010f92 0xd4c1a882d505fe) (w 0x133400e8ddb103a 0x40626284c30966 0x740b0832712d9 0x133426484bf0202)) (q (w 0x12be262881c8203 0x124a25fc4c3103d 0x4040df84bf0966 0x28ba080c4c502f2) (w 0xc6440e41798c06 0xc66261848b098a 0x124e3e2832d1015 0x1e1a25fc4590ee5)))))) (q (q (q (q (q (w 0x7cc34444cd8376 0x7ce0808655003a 0x134c0d585cd0001 0x58432f8353069e) (w 0xc64624860303e6 0x96400045c18202 0x31240f981610b82 0x7ce18c86030202)) (q (w 0x194a0bcc9e702f1 0x20a20f9c10103e6 0x16f444385c185ca 0x43fc88270fce) (w 0x74262881d0f8a 0x3a1a0f9c1f30632 0xc66351867f15fe 0x1a0c3f3801d08e5))) (q (q (w 0x51426190448b9b 0x131440e80d70b9a 0x184e00e896c8b9b 0x40462481511e0e) (w 0x192e080888a8c4f 0x40c43a89fb1051 0x1a3e4cb81bf1386 0x10e4299836309b1)) (q (w 0x28bc794845309e2 0x126c391868f0c06 0x6fc75f82b30cbe 0x28742c3817889b3) (w 0x193c00041798202 0x404624816102f2 0x160456386c882f3 0x58426c81790002)))) (q (q (q (w 0x40462486270c96 0x131440e85cd03e6 0x157c137882682f3 0x3afc4e184d9837e) (w 0x5e4262881d0b9a 0x54431883508a67 0xacc0f981010a66 0x54418345338b9a)) (q (w 0xb7c405410b8216 0x131440e8ebf09b2 0x14cc08581790b9a 0x1f6a085c7f903e6) (w 0x2f4414241799b9e 0x7446e41f38202 0xab46a88304850b 0x3b3448f824d0d8a))) (q (q (w 0x130c32f8e1b1fd6 0x134c6744307803a 0x267412c87e1069e 0x1366080865f0c3a) (w 0x741838b610e25 0x42c14284d91c36 0x194c0f98001173e 0xebc41342858202)) (q (w 0x210a183c81d103e 0x6fc416880f1102 0x209c2a38828875f 0x1dec39183af103a) (w 0xa140df831d0936 0x130c08086530be2 0x46bc84c503e6 0x9640c542858202))))) (q (q (q (q (w 0x195432f80010b1a 0x194c30581610c12 0x222226cc101050a 0x2130c28904c2) (w 0x14ce08086550b02 0x62c0a5c21f0295 0x182432a80010b1a 0x194c30581611016)) (q (w 0xa1426c865f0202 0x6946b3418b83e6 0xe9413087290bae 0x14cc0c582891112) (w 0xa14329860b02c2 0x42c08084c30cbe 0xc1a080c1011116 0x74132810b837e))) (q (q (w 0x194c2f8804b1486 0x7bc18f800b194a 0x1c7a005c1010caa 0x47c0ba8b3113ce) (w 0x40430786610016 0x32945e786530776 0x2e32a81ef0646 0x1bcc5e783bb1b01)) (q (w 0x2c32a81ef063e 0x74085404b8ca6 0x7bc18f82650be2 0x12e02586530caa) (w 0x2c02580f11c21 0x3e4329815f0202 0x2e32a81ef0646 0x16240e6804f1b65)))) (q (q (q (w 0x12e00584a10776 0x11c4f380fd0101 0x71419181230776 0x344433085a71d1a) (w 0x1284259815f0202 0xe0a023c04b0016 0x6cc343881d019e 0x102c07c881f104e)) (q (w 0x11c0f78ca50646 0xeec00e81bf0202 0x2c25084ab092a 0x12e4f18b96808f) (w 0x233c13285f1060d 0x6cc07c83230642 0x209c476804b103a 0x12541dd8101103e))) (q (q (w 0x2cfc14e404b8942 0x11a027c3eb0366 0x740df800b0096 0x23b45058d7a808f) (w 0x163c4f380fd0956 0xeec00580470c2e 0x2460083108017 0x22841e480e903de)) (q (w 0x74080800b0cc2 0x36546d184e28017 0x12e0f688a0808f 0xfac61889250d99) (w 0x142628d308103 0x42e2e88bc081e3 0x48e3438b3f0abd 0x5d61d683b30a95)))))))) (q (q (q (q (q (q (w 0x62e0cd819309fd 0x18da0c9cb630b05 0x13a43ff41b39f8a 0x351c3f741f39002) (w 0xa163a4852884c3 0x31aa183c6c30385 0xdac6c44311916a 0x4a1b5cc9102c2)) (q (w 0x17b21c1c22b00ea 0x39144214025804a 0x177a1d2c83710be 0x10b41b043838706) (w 0x10da1d6ce430c6e 0x146f043bb8e46 0x6fc45c880a8793 0x7141228d16886f))) (q (q (w 0x1c743bc44ab82fe 0x14a63d18fea89b3 0x204a299c3cd1391 0x282a2a3c7b7047a) (w 0x1194271454b9616 0x14dc5bd863a8b07 0x8d611a8a888b9b 0x5240a280731dc5)) (q (w 0xf2e0a783ca80e7 0x1cdc78280651b95 0x4042708af107ae 0x320478a40658966) (w 0x187606a85028baf 0x189e26f8a3913cd 0x140a318cf190fc1 0x12a472b464b845e)))) (q (q (q (w 0x89417685908c9f 0x10f621e84e085db 0x19521d9c3b30af9 0xc3415d457d8aba) (w 0x177c37280d50d0e 0x1b0e08086608d1f 0x1b260e2800b0309 0x1a1c3bc830d0abd)) (q (w 0x6a366c343037e 0x202a373c2f108b2 0xfa42ee46f3803a 0x1d5c33886bf04d6) (w 0x16ac2bf8b4b0eaa 0xfc00881e70332 0x2aac104878106fa 0xfb444285df1202))) (q (q (w 0x158c1d885ed0ed6 0x741d4426b89d2 0x362c1fa823487d3 0x24b21fac4c509ba) (w 0x27da2bfcf070e96 0x8f425345ab9d5e 0xcbc59b82f88bdb 0x2a6c5eb825a8d7f)) (q (w 0x7432a8f0717a2 0x1c7625080348e27 0x39a2d5c5ab0069 0x304427841218242) (w 0x15fc3018f850366 0x209a0d9cef9003a 0x6ac694471f997e 0x12b41568609060a))))) (q (q (q (q (w 0x1524588801d1222 0x1ca6684831b069e 0x1cae2ca835b10dd 0x11e40b883970735) (w 0x1aec09187270d3a 0xddc21c843b1c8e 0x12541c988ed06c6 0x11fc39586551c3e)) (q (w 0x39a416a81011a56 0x6a430485f11a12 0x1ca46a582ad060a 0x1524588881d1c9e) (w 0x21d43508923069e 0xd4c0a186a30e42 0x746ed806f01f2 0x9941b641239222))) (q (q (w 0x1bc09183210287 0x244400e834f05aa 0x58430584ac8247 0x5c61bf819f0636) (w 0x24440b881230435 0x48e1a785491a12 0x1bc1098143063d 0x16541ad83708287)) (q (w 0x71c00486550052 0x2ffa0b8c31b1066 0x20a441286691c9a 0x1b6c391877b0872) (w 0x20743f3886d0dc6 0xa41b1801d1bb6 0x5c41908265116a 0x17c400e82d5010e)))) (q (q (q (w 0x6a40cf8d4b0c06 0x7441a78eb902c2 0x5840cf8143042a 0x167c727834f05aa) (w 0x742d280f51d72 0x3c1c20e82ca8287 0x50c0e2832312b2 0x48c1a7801d01ea)) (q (w 0x32443058d4c8247 0x934123824102c2 0x4046d741238246 0x20a20a1c24d1a96) (w 0x1bac343417188b2 0x93400e8ddb0353 0xaa419080f90c22 0x50e12381610286))) (q (q (w 0x74c44181011791 0x50c1a780b71122 0x6120a1c123003a 0x740918143038a) (w 0x20fc32587b28247 0xd8c2ea84768287 0x3e47d280310726 0x12420e3c4a1092a)) (q (w 0xc43b883930e46 0x34e413280050bb6 0x50c1f581c70642 0x54c25087db1bb6) (w 0x34441a7862d02a2 0x1f840f585f10caa 0x6140d888cf03de 0x7440e88271f92)))))) (q (q (q (q (w 0xc60ad815f0246 0x233c0f586030d11 0x180c0d44143803a 0x15fc27841859bb6) (w 0x135c0c283a90596 0x3ebc20380f9003a 0xc40a18323194a 0xd4c2cc896c830b)) (q (w 0x6a60af801d06a2 0x195478390510d11 0x6140e3c15b003a 0x48c01881a902a6) (w 0x6142418850830b 0x54c0e384a10262 0x50c191831f0352 0x7439f80310246))) (q (q (w 0x11f42ad836a8063 0x180c6008d4b1e4e 0x50e2de8031003a 0x69c0d284d70c75) (w 0x1f8401881611b12 0x6160a1801d17aa 0x54c82841c78c22 0x574152834f06a2)) (q (w 0x71c3288123030a 0x2b406541858b7a 0xbfc15840ad8856 0x69c26b863c8197) (w 0x32c0b08d89034a 0xc7c3188131015a 0xc40e381850642 0x376c67e84ea815b)))) (q (q (w 0x6c410f82570fb6 0x2f440b08bd51b12 0x48c00e8143015a 0x7407b40ad8062) (w 0x13ac4b485148197 0xa8c24b87b481ef 0x3e1c03a87bd0a1a 0x3dc1728ea88263)) (w 0x30d207bc1310a16 0xd3c0b6867f05aa 0x52410f8ded0d46 0x3de00e813101ee))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966303),(5,139100771770541),(9,15975456864322124636174),(12,131955892592797),(13,9335043359741414219832),(14,1581239),(15,136905372213377),(16,999917878961627271),(18,4908922549543367785345734207529010),(21,693273021172001792512732831754),(22,10035389104203581497358),(23,62870636635062723996123271),(24,1139528366422450349),(25,916146356987535491015058538524),(26,133605495619799),(27,136905371951218),(34,10402922510),(35,9150666052578510700704),(36,69520097636370898410143791),(37,1094477526070567053),(38,8855473083357954695207),(39,56522004955947568431063127),(42,139104932995288),(43,76171514204273410609610896),(44,133605562474679),(45,13651113095330943262770),(48,255042247670868609510232416270),(50,9335133493861201191057),(57,1752057489169498129),(61,1697181528371671154694),(64,284754017687192385712879280150),(66,136905372688513),(67,14362787991),(69,1094477525533655194),(70,109412029908191688335450154),(71,2398310943704054120463),(75,435806883542358030672054009992),(77,2454461274771610029127131088437254),(78,8892330545461564129452),(85,127242468005662085500534803),(86,1139547609285271739),(88,116562393989269),(91,75264561364439886183399599),(94,1089987120515678387),(95,16913399937),(97,7121280982050149761170),(98,8117409665079062012051),(100,9002970475858109022365),(101,9150666030585056854160),(116,1094506113641406611),(117,129207314825421),(118,139104932815061),(119,891425033308082321392344514600),(120,1094501167717859475),(121,106114751733806),(122,16040878255),(123,41210936217148024102721948266436878358),(126,1139547609419358381),(128,2072799),(129,3440768),(130,66524816007216),(133,9298280541962477576307),(137,138555110080629),(138,120407060603014),(140,792353563128780953340575490104),(141,8191327264458147283123),(144,6863008536324444709010),(145,1139528366422450351),(146,66498963696978244131782802),(147,1139529467410391213),(154,869295895233290408),(160,73148646198845036336513074),(162,19193348118),(163,19193348110),(164,19193315342),(165,136351657107521),(171,71939720181063231424790694),(172,222104838832168),(179,9335174030109896605879),(180,13208413748962376736809),(184,16643727447),(186,1630361895557537869),(187,100616656707630),(188,1071984815761375278),(189,9187320822455069933703),(193,75264561580639609889218736),(196,8966135553199758074039),(197,1612345298024603689),(198,1121518363744641169),(201,8892402629447102603444),(202,891425031574052344718489616454),(206,2176931999321182937105),(208,72846562281880571306672304),(212,1139516821147590816),(215,589330187723301519778324537516),(217,9335174031209408241850),(220,76171219020328988810092713),(223,1572993),(229,1121499123901980838),(234,1058470171944280203),(236,76473450479738993033724076),(238,3173164278885084381190),(249,8634112156672665083962),(250,131954280636463),(257,11142342363015744405542),(261,19194888218),(263,8966176086696251818199),(273,16644055165),(275,9335137989218182791372),(276,8929061902373466005673),(282,8486502191785355919569),(285,106113676992527),(287,33851841631294956146851856),(289,12349341825),(292,166579971268622),(293,1396179110363332663),(295,6789226048229694988314),(298,1139543212648145069),(301,73148867591322213893497014),(303,9187564022332304752800),(304,8634112154473641828406),(309,21270163236108662985882585866734747686),(315,1139531116678127770),(316,7932924208295196278922),(318,9298276039463032750131),(322,15053083657681976754216),(327,139103053750487),(330,1540331134025130066),(334,576524531696025650),(336,297140974715081595626671513649),(337,8486322008206566809616),(354,1139539363484934301),(355,36271648864106050285371436),(356,128656887865482),(357,1139547611231699154),(359,986391134678147211),(373,9298244509318174482601),(374,70373106638889),(377,8486470650642897944723),(378,1035948325248360595),(380,1441220604597854264),(381,1441214007528095791),(387,14905446625006609326090),(391,91276150149420264703877134),(392,73450914353572713774268550),(394,62126769504303),(396,86747548793258855467769878),(398,3383424),(403,1121515067424448672),(409,1085473625149341856),(410,136352328237113),(411,1135039059909247105),(415,9187573055373639868629),(420,175926223011888),(428,76171255940843675956478008),(434,6936839127603273488371326264623110),(439,1035949974918717653),(441,1121498024322457626),(442,9335174031211019190449),(449,70373106638865),(452,1135044011537080521),(455,1121528813870055600),(456,12766281925974237085811),(462,95667176341526),(464,71939572589096243238879400),(465,136904768585912),(466,103372308252102325328347224),(467,37783396492986990186659862),(470,9187451441139525550229),(471,113648177610738081756774490),(473,37480722275687667310362664),(477,1932092624492707862),(478,9335174029561348587688),(480,9150454350406514384912),(483,36225154669959177489618886758597328918),(484,8929061901823173116039),(485,122060220375185),(487,1824019977129828369),(488,16174997679),(491,14228791441),(492,1139543212379840688),(499,67103500542408130997485714),(500,9335169528161147633857),(502,3473536),(506,8966203113791641288919),(514,599232500440088166436014022856),(516,9335137971623983227054),(521,921139219441970303187357696050),(522,14966800512),(525,1139547611097555148),(531,5132066197918740406719914658390216),(538,12885893177),(539,105562780401711),(542,8892402622299068825760),(543,138555110064257),(544,65893541556476893261807672),(545,8855301932278463569979),(546,72544146395566073649102998),(547,544997684231733304),(550,8781695141208057888977),(554,1824024375511933004),(555,73148646198845033249505318),(557,100064148774938),(558,563016481593196636),(560,136903762043084),(567,119859250724886),(568,563013732679901244),(569,3506368),(570,157234122432526),(573,76473745650164369345388712),(578,19194306586),(579,8966135555948537143477),(580,132504104607790),(581,119859250954267),(583,76473487368719694414119116),(585,105563585749051),(588,1414163272303001629),(589,3506304),(594,139103053766856),(595,68723839295536),(597,8892172917275381571719),(599,1826902),(603,8590114830),(604,1085463729074946190),(605,999917878022512785),(606,93700532062156804384497679),(607,124528251822921401642967105),(608,391843957598208014),(614,4722848401019082498074),(620,9297996768450802360376),(621,1288131758479073302),(626,71335294344911141847302304),(629,216198623455789070),(637,576522879072960529),(640,16643530809),(641,216198623455789073),(644,270248416054059022),(645,216198623187353614),(646,1117024658647949328),(647,1085495069048963248),(650,252231819058135054),(652,1135043455203942416),(657,1121528811319795872),(658,4722830383870988599310),(659,911232676960712175905661231149),(660,981900729794314396),(662,8966117538801315872972),(665,136903963369553),(670,238056818229335),(672,5111781311226268831380319266767016),(673,563016481593032760),(675,8633940996796946661425),(677,1121529914053157073),(679,136902151151792),(681,157234122432534),(686,15906463915),(687,576491542320398358),(688,4722848401019082522671),(689,576519582752784426),(690,117659959033870),(692,576527280542253112),(693,7896026145071303016462),(701,33853944816841031007174696),(702,139102986526891),(705,1121518367436046496),(709,13356577748428912345130),(712,70373106712624),(715,1135043458022514746),(725,133605495595217),(732,28110587807869520008265734),(733,6125540257300004097690147737665578),(734,139104932995265),(736,16643465271),(739,119858981978135),(742,9187564047073933918377),(747,792320313167213510221227057158),(751,3539072),(752,16980541549),(758,563012080190840849),(762,1117024659453255708),(765,1117024661466521658),(767,9335052420824926757018),(768,120960977617050),(771,1121502422168363180),(777,136352395329696),(778,1139545409590984885),(779,1139547061408899245),(780,1135039057962737692),(781,1139547611030438069),(782,247724370938904593),(787,9187478468783865331857),(788,307042983687456023622700843014),(796,7627097208897392872371151748735037),(800,71939794188739000030019722),(801,8892402629446565486765),(802,136902150979729),(804,8929174493463661822102),(807,9335052420824390131869),(813,12765664863547799822362),(814,38690090862214756103282743),(819,138550679928855),(821,1116994966531817529),(822,1135012671697158205),(823,14757976291497346990144),(824,213856219643910),(825,4722884429266077171738),(826,218254266155014),(827,213308745809960),(828,222652312666118),(829,224851335921670),(830,224853617901608),(831,3449143),(832,37783101309046965024546833),(833,3514655),(834,3547451),(835,8590147606),(837,562985691509047338),(838,3481873),(839,576494291367952439),(840,188024609235026),(841,216057524879400),(843,3449113),(844,1062179152879045114432671850506),(845,3416349),(846,1117024664419311718),(847,100066027339799),(851,1288149352678916110),(852,3547423),(853,1135039051855257647),(854,220455571390504),(855,3187043),(856,2957639),(857,981886983818182678),(858,1139540460647653546),(859,3186987),(862,576496490189807633),(863,7708108006276379245455877534654523),(865,2072814),(866,9866182799),(867,139104396075184),(868,1139543759182487725),(870,292766415130648598),(872,8191327264457543311495),(873,9335174029561080512725),(874,3186995),(875,17531416866987303042629638),(876,599232500440088165882096926854),(877,3383607),(878,59822521210098784730594229708680224808),(879,4722884455657577693222),(880,576524531696156754),(882,3547447),(883,1139531660124676161),(884,576493741612089370),(885,16644964481),(886,576527280542253111),(887,563016481593065532),(889,1499200),(891,6287829244992428595538186706436102),(894,19193585678),(895,3547457),(896,3318099),(897,136352328237104),(898,222656742391880),(899,70374851797021),(900,1490967),(901,224306009833544),(902,576509136654090295),(903,1842034374364004401),(905,5132066196407804457100616039669947),(906,106114953126033),(908,1117024664687747178),(909,1139543212648046761),(910,139104530178263),(911,1017933926738837618),(912,3449175),(913,3514711),(918,3514715),(920,5111781311226268831380321414512840),(921,1949782),(922,102265051414550),(924,76473745632145575272456352),(925,139104932954226),(926,3449191),(927,1139543209829384365),(928,157234122645533),(934,3416427),(936,3481963),(937,614091105973980459235259318432),(940,492749472607348385689250130003689879191592),(943,13651153631026661179442),(945,70373106745392),(946,9003105606939157643476),(950,3449203),(956,70373106745400),(959,11806492703664504242205),(960,576487143736950822),(962,4722830383871055749134),(963,576493741612023834),(965,4722659247634904170513),(966,36573880323514957748928556),(967,562999985562935343),(968,846816880043501910492797386774),(969,544997681681326127),(970,30790016974862),(971,62126769537071),(972,4722884429816101527578),(974,216198623455821838),(975,101716906614955),(979,1080969473349263407),(982,1085498366912831664),(984,626472622208528154501192302766),(1003,819750799357165583),(1004,1360149213027319825),(1006,1080943079768596527),(1008,106114953076896),(1012,1058448728514699406),(1030,4722848400468722704410),(1037,9298023770806375309376),(1047,211692274780913678),(1048,1288149352678916118),(1049,133605830647955),(1050,576527279736946744),(1061,76171477315281164759916679),(1068,693308382694947378185122226186),(1072,70374851321870),(1073,6899915550115495207051),(1077,1121522765482557640),(1081,8855306451275885166736),(1082,3449209),(1083,97315369525304),(1084,1094477526070108243),(1085,13872496542763753201752),(1089,76473708765688922161750188),(1090,3481959),(1094,9150638968851158327395),(1096,1089973926577488042),(1097,76171219038350535755694252),(1100,11142297321521979711530),(1101,157244525559822),(1102,139104396075208),(1104,133603213631658),(1105,1441214007528063023),(1107,1139532766012219537),(1108,75264635318068610969821394),(1109,1139543211775819936),(1114,1094477525801844870),(1115,11437526296992653131814),(1117,132503701938349),(1118,1080995317913796655),(1119,999917328803635350),(1120,3408064),(1122,126457864577158),(1123,1062978716488294539),(1125,9150454355355659272360),(1127,139104596893867),(1128,9335151511013657239690),(1129,1116971876250738704),(1142,16980353224),(1144,3481903),(1148,391843957598208026),(1152,3547439),(1155,106114617548960),(1156,9335052420824927125704),(1157,3416445),(1160,1949911),(1163,842269349062525062),(1165,842273747645841542),(1166,1062978718233223343),(1167,132504104665263),(1173,139104395960529),(1174,1139547611231748312),(1177,132504104575136),(1180,1040432130981970062),(1183,8486340029205837258813),(1192,3481969),(1196,136351858475181),(1198,8634076146023963771018),(1203,12550750259),(1205,102816753819802),(1206,1116998822675251360),(1207,1918659564040838266886),(1208,32340684347767820887670790),(1211,11142315338119445266446),(1213,1441222253865304119),(1215,9150639005139001606187),(1218,13208332681418425950255),(1220,11585073225236054728730),(1221,1071985919098314891),(1225,1139543212648317098),(1245,138546586230899),(1247,14020088508102268911676),(1249,136352327213111),(1250,8486502191235264069775),(1251,8486502191235264069766),(1252,136903963369680),(1259,121510599164104),(1260,8191327264458147061907),(1261,999919527894032538),(1265,14564384972),(1267,16711885004),(1269,100615380688935),(1274,9298280542513307254996),(1275,14832853192),(1277,13872528070710125060152),(1278,8634112159971199967296),(1281,9187577558973267247304),(1285,16174973137),(1287,122060287877280),(1290,15772401710),(1293,8855486591412219510928),(1296,119311374540934),(1297,1094477526070509718),(1298,8966117539351138853014),(1299,133605831188693),(1301,16980541659),(1303,136905573990569),(1304,999917328870744214),(1305,19193847834),(1313,1121518367436062870),(1323,134702725243050),(1327,1396217593001820182),(1336,869291496448458889),(1337,8486484144393913065499),(1343,999917878962176135),(1344,34456525915544701768908806),(1345,106113609965617),(1347,75264524642109965081100456),(1348,8486502191785355919560),(1350,1121523865061089449),(1351,9187577558973267239112),(1355,16175161566),(1357,130307027828941),(1360,13208413754460270772294),(1364,15772475614),(1365,13208386729564038815782),(1370,1080992019110232231),(1373,9298276039463033012434),(1375,8670969634171383144587),(1382,1121528814205984976),(1383,1441214007528054831),(1389,132504104632497),(1391,1288079527045947421),(1393,133605831123122),(1394,16175128798),(1399,1085489570752209041),(1406,76171514199766513923891408),(1409,133603213631642),(1411,1121529912576630989),(1413,1121529914053157077),(1416,136902151184556),(1421,8781442908838840983698),(1422,1666466560019808338),(1423,16175194158),(1430,1666430276203339874),(1432,1139547609688015048),(1441,8117522254519990460556),(1445,37480832969660159670714408),(1446,114852675792886373922201692),(1447,73148203422957272563351750),(1448,132504104468625),(1453,1139544311555875029),(1457,1085496717980950733),(1458,15973703895),(1459,8523395679382683443335),(1460,1630361895557636173),(1463,76473487400253688167137481),(1475,1085489570752659616),(1477,1089988771796639931),(1478,8633918497494803005611),(1481,132505916858528),(1482,8929224050653896777929),(1488,599233709365912283561411625098),(1489,599233709365916789913845137612),(1490,1121529362820833482),(1493,32038452888361113923944458),(1496,589329584920792334981152489639),(1497,1139544862318362829),(1502,9298280542513307295960),(1503,76171514204273961841959128),(1508,16175055023),(1509,4706091024657837519533771406647470),(1514,1089973926376145066),(1524,623997044361407791259610415304),(1526,1094503914618151085),(1528,8892393620597372199057),(1532,1067475172176052429),(1533,9335174031209609765079),(1536,139104933011692),(1537,66498742309026112384155788),(1538,1121529911972421813),(1545,1121530462131069129),(1546,134702725243034),(1548,227054990057486),(1552,1121529913046376658),(1555,1094477525197996179),(1559,76473708765688922161709228),(1560,12618090910408166268950),(1562,1396163716999208998),(1565,1139547609419415733),(1566,139104932831449),(1567,1139547609822265504),(1572,139104530170037),(1573,139104530301109),(1577,1139544862251368625),(1586,102816082509963),(1587,1116992769119412278),(1588,136351656190009),(1595,1441220608355999797),(1596,1747432393037717551),(1597,1824007880018452495),(1599,999917878492332189),(1600,1441222253865295925),(1601,1819489987075645487),(1602,16980476117),(1606,981904030141407378),(1607,1121528814138884313),(1608,133603213615274),(1610,106114483224721),(1611,133603213394067),(1612,990879889489027212),(1615,164378196393990),(1616,1121529913046163637),(1618,12550750355),(1621,9335052420824927109274),(1624,1103514961828012178),(1626,1094495120403939478),(1627,9335169526511208620205),(1634,73450582456316567458594962),(1636,623997044361407791257462661287),(1639,31131758528153741401669642),(1641,8855274904080005603375),(1646,132504104665261),(1650,8523413698179507732623),(1656,8634058074443668545626),(1662,9664061455),(1663,8818534579561804955823),(1664,12483526683),(1665,1080966175620202523),(1669,1071959527463968941),(1672,1139547061408858292),(1676,995415378779332754),(1681,102816753819818),(1685,15503966383),(1686,616567590146589204267715207318),(1689,968374537145409671),(1690,8670987648018593210506),(1696,1139544862318518449),(1697,16175194339),(1701,1139544862251368620),(1705,869297544567799968),(1712,623994626140594960057253593254),(1717,139104060121269),(1720,13577348635934797389872),(1721,111225640025577860217970735),(1724,139104396075228),(1727,1121528814205984944),(1728,1053963273782313164),(1731,139104932954293),(1734,8633913996085943459883),(1736,132505379938449),(1740,13355929156955920621615),(1744,132504104591520),(1751,15772401839),(1752,131955691233424),(1759,8597218688323234226386),(1766,132505177284623),(1768,76171514199768713148104873),(1770,9187478466036227449016),(1773,14362787863),(1774,121510733488343),(1775,9298276039463032750258),(1777,102266795671575),(1784,119860794843274),(1787,74962293209700666021634215),(1790,9298276032309361516649),(1791,1080985970655518864),(1792,14462490573459618586630),(1798,132504104468526),(1799,76171219038350535755956365),(1801,120960977551514),(1805,1053945129088696492),(1807,16980476123),(1814,12953518225),(1818,842273747646120104),(1824,136902151102633),(1825,136903225057464),(1833,1094495120471548039),(1834,224852074258438),(1840,6899911046515666509959),(1843,12618117945200271351830),(1849,76473708765688922161709233),(1850,16322417233370934451429382),(1851,968375087236792467),(1860,76171366630310925731004551),(1864,126456051392551),(1869,66498447125093785481150608),(1876,9150620988537844391975),(1877,1085495069049110694),(1882,6125438744705404038538038238920710),(1890,222654258888719),(1900,106114953125934),(1903,1914089222441812010),(1905,213858971246598),(1907,1085498367919128721),(1910,999917875270754449),(1912,1396207697397170198),(1914,120409476538522),(1917,213858702778378),(1919,58337496888945382551404692),(1921,1121528813266370720),(1923,139104933011676),(1926,13872496542763753201720),(1928,891425031574052344718489354278),(1932,136902151151776),(1933,1121502421631434912),(1938,61479310120983581885907971940762877992),(1941,16980476061),(1942,1918673077040220094479),(1951,1139543212849725616),(1954,1139544311555612853),(1957,1010267275345448851108805279782),(1958,7261399777570449922909246547361830),(1962,101167352037399),(1963,139103053684881),(1964,5132066197012267425455825563115734),(1969,19646963250823611354791942),(1971,130304678666394),(1972,1071953479478657070),(1975,8781708637711678005421),(1978,102816216883354),(1982,12214345785),(1984,76473745663672971553325268),(1989,1080983767806246939),(1993,136904768684089),(1997,100616455241785),(2002,119857237680263),(2004,134702188298408),(2007,16980533461),(2015,133603213615258),(2018,9003105606937009922230),(2019,11437823592292419944470),(2020,1139543762806513837),(2023,108203104088588605979025455),(2027,7626800101776549144912080545464376),(2028,1139544862251368629),(2033,8855491099955487432747),(2034,1080963428250927248),(2035,131951059410991),(2037,981887535050621074),(2048,157242646298711),(2054,138554573144173),(2061,69521425950599285541626006),(2074,9298212957725321977899),(2082,14631256091),(2088,8855504605810728960144),(2100,130304208887976),(2102,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2541410 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c2d785f10bc1 0x1a8c352887512a2 0x52428e8669045e 0x1fcc3d487f10fda) (w 0x376c07b8c670fae 0x2b4091881d0fb6 0x743f340f7803a 0x6c433f8fc68263)) (q (w 0x5b40a4882f0d46 0x99404e414399fa 0x1ed403a82e50f2a 0xc40988143109a) (w 0x1f6c07b8101015a 0x27600e8ddb0246 0x348c6a585570cc1 0xd444b682ad1ad6))) (q (q (w 0x40404e815316a2 0x2760568031003a 0x2b9207bc0d90fe1 0x13aa0a1c09d0202) (w 0x145416a834f043e 0x33f46ed81310362 0x48c0a9801d0fb6 0x3e4375845a830b)) (q (w 0x2b440e81850646 0x50e132801d0286 0x48c0188aa91c35 0xc60a1809d0202) (w 0x23b42898a210975 0x32c04e8fa5030e 0x144468906d0ab6 0x12cc6b58d2312d6)))) (q (q (q (w 0x11c1568a2b0ca6 0x10241a981a50202 0xc41a8801d12da 0x1ad2018c0ad0246) (w 0x16dc0b08e1b0636 0x3c1a023c2590b36 0xc430d8bd50e3a 0x2b943ff4051803a)) (q (w 0x1fe204ec2bd02da 0x32e41180ad8376 0xa0c0d281a902c1 0xc7c1a883531122) (w 0x6c40df801d0196 0x9646a981608197 0x282c5c983c50ea6 0x117c21f893313c6))) (q (q (w 0x6c40df846508c6 0x354c0df41238196 0x9640dc83548287 0x10fc499814302c2) (w 0x6fa0c2c4d5037e 0x1c841b2418795b6 0x18410383670d96 0x213c03a816d01b2)) (q (w 0x743fa881d0f7e 0x61c05f4061837e 0x6a606581bf06aa 0x61426a8afd017d) (w 0x1a520dcc1b10196 0x186401582bd0db6 0x1fc43dc80f7009a 0x12c40c381bf003a))))) (q (q (q (q (w 0x114c41181bd0756 0xb540658123103a 0xd840df87150352 0x32c0c2846b0846) (w 0xeac030402b8362 0x5844228c9513ce 0x6f40dc802b0cca 0x6a418084531046)) (q (w 0x32c0918185037e 0x11ac4fb821f0362 0xd4c0d880cb030a 0x6fc0c28f19037e) (w 0x20aa015c0cb0362 0xccc0df40618446 0x1b8c34c8618830b 0x99406682bb027a))) (q (q (w 0x61e1d5831f194a 0xd843f887b901ee 0x3de16a81bf003a 0x1efc4f380d9030d) (w 0x7c407b86650fea 0x6140b08c9506a6 0x18423584690602 0x114c41181bd05aa)) (q (w 0x48c40e802b0286 0x6c406581bf003a 0x148c030402b8486 0x50c0b040f7837e) (w 0x6c407b81bf1266 0x325419b40f78196 0x137c2d5805706a2 0x207426284e3141e)))) (q (q (q (w 0x1ee202bc43f037e 0x25c2091c7bf0cca 0x5ac0a1c27104ce 0x61615e82bb02ca) (w 0x743fa86650fe1 0x23e402b4187837e 0x99412182d5030e 0x3dc191831f01f2)) (q (w 0x2b406581b10056 0x1440df402b9046 0x6fc17f887280af 0x6c402b80be815b) (w 0x1fc433487f280af 0x1baa065c1bf003a 0xb4382405780ae 0x4bc02e8411079e))) (q (q (w 0x3ec0558341025a 0x1ab44b886f10182 0xd0c3ca82d902b2 0x19940da81bb037e) (w 0x142c0b581650d46 0x1a9434686a10d36 0xb603a80d50292 0x6cc229885913cd)) (q (w 0xb415a8185104e 0x142c35186970cfe 0x40d406a80750292 0x19943e187ab19a6) (w 0x3f8c2fd815102a6 0x6fc00e80571b1a 0xac41181bd0376 0x1a8c33f809c805b)))))) (q (q (q (q (q (w 0x1d417281010292 0x7c3d5897f0b2e 0x6ec0fc81bf02a6 0x15e016802b1046) (w 0x15c0d889670f29 0x9f415f405d80ea 0x58417584f11d52 0x19fc0d8801d1922)) (q (w 0x337403a81490d46 0x2760df802d00ae 0x3aa442684e91e21 0x1cca07bc1bf003a) (w 0x30407d80ab07de 0x142c0b582b512e2 0x3dc2ce834f043e 0x5443e9809d104e))) (q (q (w 0x524351873d0b52 0xb54172802b00ea 0x19f43a481bf005a 0xb8c41181b505b2) (w 0x18fc337409d80ba 0xb942d48343013a 0xb6435681bf005a 0x1741718823036a)) (q (w 0x176016802b003e 0xb541a7825d11a5 0x514351867f0576 0xc8c2de826501f2) (w 0x146204ec1bf063e 0x17404e8153003e 0xac0d881bf00ae 0x11c1a74057805a)))) (q (q (q (w 0x89c296404799ba 0x2d6c50585cf0b1a 0x348c18281ab1122 0x24446a18047069a) (w 0x1fd401883230202 0x7400f87f30cc6 0x6fc00e87e3037e 0x11c06a8056808f)) (q (w 0x208c0dd802b005a 0x1982015c1f90362 0x94c7d481011a82 0x2b6a016c1bf04b2) (w 0x1fca023c1bf054a 0x140c06a87f50cc6 0x6fc00e801f0a32 0xb4023835100af))) (q (q (w 0x87c01581bf04ba 0x19fc06a82ba805b 0x48c03a82050d96 0xd4416a833704a2) (w 0xac0c3821f04ca 0x48a023c02d037e 0x61c02381530c3a 0xb410f802b037e)) (q (w 0xbfc7168fe4808f 0x6fc00e83750522 0x17d40ce850c80bb 0x2760df815102a6) (w 0x3bfc1e0819d0be9 0x69405c80af02c2 0x2741a880c3054a 0x6fc00e805d0bf6))))) (q (q (q (q (w 0xb410f802b03f2 0x184c0df405d808e 0x354281850c813b 0x6fc065809d02a6) (w 0x2f408d409d843e 0x2741ba84650157 0x1740188c530552 0xb401581bf003a)) (q (w 0x6ca016c0470202 0x300426b906900a2 0x1f9a023c3011e0e 0xb540a98cfd0f2a) (w 0x6fc00e8353069e 0x1802016c02d04ca 0x1d428440518942 0x276262858280bb))) (q (q (w 0x6fc1a9801f00c1 0x15c129825e8173 0xac05c825d043e 0x4c40df4057837e) (w 0x2f62f788268173 0x3a4202bc05700c1 0x13ac417821f07b2 0x23b425d8cfd01aa)) (q (w 0x4040df801d0fce 0x350c32685e88183 0x1eba061c7ad0b9e 0x30c10f825d033a) (w 0x3643fc8081104e 0xa3c1c6881d0062 0x207c3e280c108a6 0x6fc00e88ed0fce)))) (q (q (q (w 0x128424a802d0056 0x20602b892b0966 0x20bc10f850f1d21 0x54c67e80d509d6) (w 0x6fc00e87e709c2 0x3042da86548183 0x20401580570202 0x15342738eaa8187)) (q (w 0x3a442e4874d0ada 0x20bc10f86a102c6 0x1f9c06a85030292 0x1ebc67e81bf003a) (w 0x30c08080c107c2 0x15c040802b1046 0x10942df86588183 0x40445584e1170e))) (q (q (w 0x20bc5728e908187 0x30c0a98cfd01aa 0x6fc015801d0fce 0x30402b80810202) (w 0x2062e88d1080af 0x3060df801d1195 0x36642a883991695 0x5b40b584ed0cf2)) (q (w 0x824357831904da 0x56433b80d50f2a 0x1a84352874d11e2 0x11d40f28331045e) (w 0x17d4286805d033a 0x1c642fd82c502a6 0x63c1808e1b0196 0xb401581f902b6))))))) (q (q (q (q (q (q (w 0xb5431f865f00ae 0x1760df8353069e 0xc847f5852913b1 0x18bc061c65f0062) (w 0x7bc46789591c3e 0xb1400e831f1c36 0x1e7207bc65f037e 0x15c015848b1fce)) (q (w 0x2cc41c08bca8247 0x137454d85a7091e 0x3b4317862d09ea 0x195415680c1008e) (w 0xd4c1a784a11456 0x48a060c65f037e 0x3040a9865f058a 0x6fc1a7835301ee))) (q (q (w 0x7e402b805d005a 0x3065c6831e80bb 0x6fc00e86fd0f81 0x6fc00e8de281ef) (w 0x87c12482048247 0x3dc0a481230056 0x87c10286cf0d06 0xb402e80c10056)) (q (w 0x197c0df82c503f2 0x132015c057017e 0x82410282a3045e 0x13602b86ea805b) (w 0x6fc015825719f9 0x17411d835480bb 0x13401581bf0602 0x13402b83bc80bb)))) (q (q (q (w 0x13602b80bf00ba 0x8ec0df8c9519f9 0xae015804d037e 0x3f2026cbb10a21) (w 0x41441318739187a 0x4040df834d034a 0xae01586c280bb 0x3067838c3d0365)) (q (w 0x189a02ec05d06a1 0x4040a98c3f1eae 0x17602e835281ef 0xae02b802b017d) (w 0x17202bc4ef0a7d 0x6fc05f80f703f2 0x5842c284e480bb 0xd445df82ff09e6))) (q (q (w 0x16f454b84c90996 0x174404281bf0a46 0x16140c14085806e 0x148c0158f1b04a6) (w 0xde01b85d1037e 0x17401b80851e05 0x2aa401540378056 0x30c01a80aa80bb)) (q (w 0x244405687130942 0x7e400e803108ca 0x7c0df815102a6 0x334c0244085806e) (w 0x1e52024c1bf003a 0x2a246ea80ab85aa 0x214024826f19fa 0x54c00f805d017e))))) (q (q (q (q (w 0x11944138037037e 0xe1405583a2815b 0x33f42028b4f06b6 0x1b4c413804904de) (w 0x21406080ad08ca 0x54c00f805d017e 0x22fa055c1bf006e 0x15541b08e130242)) (q (w 0xffc4e486550b0e 0x1b4c05680ab0942 0x3040a8801d08ca 0x17405f802b010a) (w 0x2ae0df8037003e 0x1302056c4a11eb1 0x69c1d140f785aa 0x161c07b834f04c6))) (q (q (w 0x7e40df86550b12 0x18da090c02b19fa 0x286a07bc64d01ee 0xb541a7863b01fa) (w 0x3dc32885f1078e 0x2b4090849509ae 0x9bc055881d1bb6 0x7e400e80c1104e)) (q (w 0x2fc042804902a2 0xac67e801f00ba 0x19840df803702a6 0xdc00f80010172) (w 0xdc0808060806f 0x17601b80608093 0x12844768a0b16dd 0x16046bc8c4b190a)))) (q (q (q (w 0xeea042c05d0056 0xdc37540ab87ca 0x15aa042c085015b 0x5b4286812700ea) (w 0x1a7410f825109ae 0x1954554834f12da 0x12406581610b12 0x7401b8085060a)) (q (w 0x1b1a024c02b037e 0x6fc024816104a6 0xdc03080850056 0x17438d80ac806f) (w 0xae01581bf006e 0x194c1c6858713ad 0xbfc30886350ca2 0x167c3754037837e))) (q (q (w 0x12601587db0d86 0x39040b085bd0c35 0xac3ed80490482 0x16f4023405d837e) (w 0x11e0df804905fe 0x35426d83190ff1 0xd3c02380b7104e 0xd4c0a88049003a)) (q (w 0x6fc01587db00ba 0x1760df801d0fce 0x171c3fe83190e81 0x6fc00e87eb0f92) (w 0x840118214810b 0x33fc45f83ff01ce 0x7bc26e83611746 0x3b432a862f0b26)))))) (q (q (q (q (q (w 0x209c04284a11456 0x241c1208047016e 0xb14024805d003a 0x6fc01587db0cc2) (w 0x186c72081610202 0xac3ed80490b7a 0x390430d8135037e 0xac3ed80490b7a)) (q (w 0x2c440244021837e 0x181c3ed4023837e 0x1762308c3a808f 0x8402480371875) (w 0x12472081610046 0x8e01587db037e 0x4cc04883b900d1 0x7dc46385670caa))) (q (q (w 0x9040e485890432 0x842d18023120e 0x860df802b0fb6 0x182011cddf104d) (w 0x7c1a940378042 0x6fc01587db049a 0x7e01080bf006e 0x309c41340218bbe)) (q (w 0xde07888268057 0x10ba024c01f096d 0x31c1918a570176 0x2054221876280c3) (w 0x1c1a034c01f1006 0x207c3e2881d003e 0x4f2042c4c3098a 0x58432f821903da)))) (q (q (q (w 0x14e0298df08123 0xc0a056c3e10001 0x73c09440b79266 0x2e664c81f70272) (w 0x2e40f680630c81 0x161405b808517da 0x132c32f8db10b8a 0x58431980ad09a6)) (q (w 0x2de26784c3145e 0x2dc3b28a0b00ad 0x130c3198a2f0716 0x202bc4cf098a) (w 0x2e630280b79416 0x3a6c03580070199 0x15a035cb430786 0x224c00040578172))) (q (q (w 0x197c0b081ab034a 0x2d0a05cc10100ae 0x12c278854b1b62 0x130c04283030312) (w 0x2b426984cb098a 0x12e05c815b00ae 0x2e402589330001 0x7c45a1404b89a6)) (q (w 0x7c39a40b986a6 0x2c2c2788fc4817f 0x7405b8db10c0a 0x3060258057015a) (w 0x179c14584210249 0x181458584f115c6 0x2b426984cb1b62 0x21402584c300ae))))) (q (q (q (q (w 0x2dc0ad80c10606 0x214302806a8097 0x2b40258161145e 0x12e26784d30996) (w 0x2074261904506e5 0x15e0ad8303098a 0x7c08084d91015 0x584517842d1d36)) (q (w 0x132c05b835f00ae 0x15e16a84cf09a6 0x376c6d88d610739 0x67c0d28a8d13ea) (w 0x133c262815b0356 0x7c02b81010096 0x2de21b87da80d7 0x12e410b88630105))) (q (q (w 0x71432f84ab048a 0x24e427a8ce48183 0x2fa41db8f6f0302 0x7140608db107c6) (w 0xe2426784c50cbe 0xc0c0b080b70202 0x12c16a805700d6 0x743f0889080af)) (q (w 0x36c405c80be80d7 0x376c26984cb04a6 0x1ac1a984c5003a 0x584025805709a6) (w 0x134c2678057064e 0x15e00f849a8097 0x22025c0ad0095 0x24c04a80bb0052)))) (q (q (q (w 0x4dc283850500be 0x2142f485eb027a 0x1aca02fc4d30996 0x103405d81370642) (w 0x280c02f83d7085e 0x134c26584c307c2 0x376c04382ab054a 0x18cc1c584c505ee)) (q (w 0x7c267804b055a 0xf5474d808480bf 0x57c155805f0002 0x12e26984cb0096) (w 0x1bc6e680910fb5 0x4da02fc4d30996 0x134c265805f008a 0x17141ea83ad003e))) (q (q (w 0x133c025863b0a6e 0x57c1578e9a808b 0x18dc26984cb008a 0xf541f084cf0096) (w 0x3a6a022c001010a 0x12e155813d0786 0x17e41381130cb9 0x2472035c01f0829)) (q (w 0xc8c58d85c300a6 0x132c261865f00c2 0xcd2029c1d3099e 0x11426982d506a2) (w 0xd8c22c870c80c3 0x19fc61a81630a2e 0x114414865f0206 0xa0c0644091803e)))))))) (q (q (q (q (q (q (q (w 0x2072025c60d0096 0x1843f384c50122 0x71402581608123 0x132c32f8217010a) (w 0x4505806b09a6 0x1f6c1a984368097 0x14bc2e285070096 0x134c27a80610122)) (q (w 0x1e2c3ed404b8002 0x24cc68583351016 0x134c32f848702c2 0x1f9c0708001008a) (w 0x17c00f84c5103a 0x12c226852f0b8a 0x207403581010cbe 0x130c40f87af098a))) (q (q (w 0x1f9c02288290002 0x12f42c8404b803e 0x197c19a880b096e 0x19fc40e87e701c2) (w 0x17e00f84c50206 0x5b43c28a831869 0x17c6d087db1b9a 0x12c41081030cfe)) (q (w 0x114262881d09a6 0x12e00f87e70002 0x1fa437a806f1831 0xcd440581610232) (w 0x74c6d0864300a6 0x11426984c30cbe 0x1f9c262881d00d6 0x7c02580011416)))) (q (q (q (w 0x373426285648097 0x7c000804b0fb6 0x1a4443c89fa8097 0xa2429e87250f06) (w 0x35c17883a7104e 0x2074414880b003e 0x404261882b103e 0x740358045098a)) (q (w 0x2a843ff40458096 0x2b4022404b9006 0x14e38a8cfc808b 0x361c018858700b9) (w 0x209a02ec2ff0c36 0x9fc413405f87fa 0x2462f5882680c3 0x13d2049c8b5104d))) (q (q (w 0x179441340958ba2 0x2de00f834a815b 0x102a05cc5d10525 0x180c41340bf8ba2) (w 0x31e00f86228183 0x209a064c01f0c49 0x100c41340cb87f2 0x3c62008826819b)) (q (w 0x16c207bc5e3104d 0x7c2d640fd803e 0x48600f85ae8233 0x209a091c01f0c8d) (w 0x181441341258512 0x4a61468826824f 0x16ca096c01f068d 0x1744279412f803e))))) (q (q (q (q (w 0x4ce2e889f48263 0x157a09acabb104d 0x288c4134139803e 0x5967d78826827b) (w 0x2d3a0b5cb07104d 0x7c18e41818ba2 0x61600f85688307 0xfb2081c01f0205)) (q (w 0x289c4134187803e 0x6a600f8686833b 0xe220d5cbfb104d 0x17445ca41b38ba2) (w 0x6fe3b288268373 0x32020e3c5d11749 0x331441341c9803e 0x7962e88be8839f))) (q (q (w 0x2ef20f6cca1104d 0x34b441341ef8ba2 0x7de00f86de83e3 0x1b8210bcc97104d) (w 0x394c4134219803e 0x89e2e886168447 0x3a22117c8a1104d 0x174461742418ba2)) (q (w 0x91e2e88e728487 0x1ba2124cc05104d 0x7c4bd424d803e 0x94e65a882684a3) (w 0x1d8a12cc01f0ac1 0x3c1c413425f803e 0x9b67a2882684c7 0x149a13ec5d11991)))) (q (q (q (w 0x7c3c0427f803e 0xa2600f87848507 0x2f52145c01f0f0d 0x7c7eb428d8ba2) (w 0xa4600f8798851f 0x3f22149c5d106b1 0x7c41a42a38ba2 0x8a62e88228854b)) (q (w 0x115a155c01f0d79 0xcfc41342ad8ba2 0xac62e887b0855f 0x1b6215ac5d10c91) (w 0x212c41342d98ba2 0xbae419882685c7 0x149201ac035104d 0x22c41342ff803e))) (q (q (w 0xc0600f846e8117 0x2e2a089c5d10225 0x7c00943038ba2 0xc162e88ba08027) (w 0x164218cc5d1091d 0x1744202431d803e 0xcc67c08826864f 0x209a165c2cb104d)) (q (w 0x17446584333925a 0xcfe00f877e866f 0x21821a0c01f0ce5 0x7c2b14343803e) (w 0xd2e5818826868f 0x209a12dc5d104b5 0x7c127405980b2 0x5062e88140849f)))))) (q (q (q (q (q (w 0xa72074c0e9104d 0x3084413429d803e 0x83e1078826869b 0x13ea1a9cc49104d) (w 0x7c3bc4355803e 0xd9600f880c86b3 0x1bb21b3c01f1699 0x7c027436b803e)) (q (w 0xdb600f8876809f 0xe0a176c01f05d9 0x3efc4134373803e 0xdde00f84cc86eb) (w 0x962e8801f0049 0xf221bfc5d10749 0xc4441343838ba2 0xe2651288268623))) (q (q (w 0x209a1c6c01f0bad 0x7c34741898312 0xe5e2e886c88727 0x209a135c01f04d5) (w 0x7c35f439987ea 0xe6e2e88882803f 0x2fa1cec4431005 0x245c19143a59bfe)) (q (w 0x60c3c44217842e 0x194c2c68614874f 0x13a476f43a98caa 0x208441183ab830e) (w 0x20040fb87fe875b 0xef628e8aaa8773 0x3f607e82c70241 0x502090c15d08f5)))) (q (q (q (w 0x1f92163c7e504de 0xf0640888131f9e 0x40a1e1cddb0351 0xf1e61883c58e42) (w 0x3bb2048c2650121 0x5444b643c9829e 0xf562c78e1e879f 0xf6629a83df17e1)) (q (w 0x2a1a1efc58f1e55 0x9160ad8d7f048a 0x1cfa1f6c885030d 0x1b7420943ef8566) (w 0x1ab433e87750e92 0x3d321fac2d705ba 0xe821fcc16d044a 0x56e0ad859f038a))) (q (q (w 0xdb40ad83f90fb5 0x77c15985a9063a 0x99c1fa81030e7a 0x1fe432885f10bb2) (w 0x163c0ef863f0b52 0x56e081876d0e7a 0x36fa12ac2550835 0x208a1d0c62b084e)) (q (w 0x95430f815b09d2 0x20720adc3ef1016 0x364402785cf0742 0x3cfc3da865f07b2) (w 0x125441d836d0556 0x194430785f10caa 0x22ec3ed82df0b1e 0x89c0ad87ff1022))))) (q (q (q (q (w 0xa42027c3d507de 0x29cc3e58811065a 0x264c67883f482b7 0xc4c17081070362) (w 0x16a4196833f1312 0x9bc09881df0c7e 0x1cf401086850dfe 0x13c0ad81030eda)) (q (w 0x77e1ea83df07de 0x264c32885f1058d 0x203c08383410362 0xfbc2c782b303be) (w 0x41e027813107aa 0x89c2f882550065 0x56c083858f0ca2 0x13c13781030eda))) (q (q (w 0xce1ea83ef07be 0x2b3404a83db1139 0xcc113858f048a 0xdb440540338566) (w 0x20a4064851b0b9e 0x282c2f8810310ea 0x1cec32a86510852 0x270c1f780330b1e)) (q (w 0x163c019873b07de 0xbac05a82528067 0x6a2027c1cf0e3e 0x17c404840b5819e) (w 0xa9c05780b88123 0x4b2057c321026e 0xe9c4df410785c2 0x56e2b783aa826f)))) (q (q (q (w 0x93a0e7c3cd0231 0xb541ac41df85aa 0x93e0728382848b 0xd62058c0b10275) (w 0xc543fb413b85e2 0x40d43ec42559006 0x2fc01a426f90ba 0x64e2cd81928523)) (q (w 0xa82153c0d50091 0x4dc1ac825f0832 0x39840e5413788e2 0x1262150c15f05ee) (w 0xa840bd42ab865a 0xb1e1eb89c882f7 0x195a17bc4c50795 0x6a2189c425096a))) (q (q (w 0x1a0c105433f81aa 0x8f418e434180ae 0xfcc1b7848c86db 0x11464785cc86df) (w 0x21c1c5370cbe 0xe8632f81011ba2 0x47078b430109 0x18ec26884c908d2)) (q (w 0x197c1d081a5034e 0x696022810102ba 0x6960d283830001 0x17c10780eb13c5) (w 0x52463d814481d7 0x13f41bd80c6841f 0x77c1ac43838a3e 0x1a0c0fe84748743))))))) (q (q (q (q (q (q (w 0x200c02b80690516 0xda034c39d0f9e 0x23c14140378166 0x23e0c388f112ee) (w 0x4e2059c0e90cc1 0x290a048c1850122 0x40445340e9898a 0xe262638388830b)) (q (w 0x34620b3c01d02cd 0x40416242918522 0x7c626281f0858b 0xc021b7c4c706dd) (w 0xb5405b43018612 0x51c1878348874f 0x8434186ff1202 0x3fc145430f88e6))) (q (q (w 0xf3613882be8797 0x2d9a1eac05f0919 0x2b626284f1015a 0xeea1ecc3ed1555) (w 0xdac09c80570ba6 0x19da1ddc2e501b2 0x97c18e833b05de 0xf6e0c186f518ee)) (q (w 0x27aa034cd0300d1 0xca466743df819e 0xf7c1b28259013e 0xfb601e8baa87bf) (w 0x1ea135c26b0755 0x4c01043ef807e 0x86c3cf821c87f3 0x131451883608437)))) (q (q (q (w 0x2ee05d80be843b 0xfe210ac2150fb5 0x440fb43fd845a 0x10c1a3400f801e) (w 0x7143ed40118082 0xccc29884a48087 0x5c440e41c584c6 0x41145194171898a)) (q (w 0xcce26180570d06 0x10064b58c150c6d 0x5847b38f750b95 0x6a407c80010802) (w 0x12bc06b80450cbe 0x5c40358401834a 0xeec3c8417188a6 0x15c391837f1bb6))) (q (q (w 0xeee19585ba86ff 0xb9402b80ab0121 0x1dec2f983ae8123 0xf1c0c1801d108a) (w 0x12bc414810106fe 0x35c26281710986 0x12fc00040ab895e 0x202c022865f0306)) (q (w 0x12bc41487e7003a 0x2ac04888288003 0x5c4257800101b2 0x35c1e3881e8003) (w 0x1162618171095e 0x3232048c0cb0699 0x92426484d1018a 0x131404283330802))))) (q (q (q (q (w 0x11625780450002 0x11a45a1806713cd 0x1ac20084c909a2 0x6940228161010a) (w 0x92000c4c30002 0x4da012c5f104ca 0x114c1524045865e 0x1ae0008ae480cf)) (q (w 0x2f22042c0011b5d 0xbdc40e40ab8002 0xf840a7843c818b 0x40605587da81b3) (w 0x2a5a09bc0011551 0xba41dd41718002 0x399c06284da834b 0x1ac412424981aa))) (q (q (w 0xd3667e830e8667 0x1f6a0e0cc9f0381 0x43304085810a 0xe54046836486ff) (w 0x6ec655890901f2 0x34aa046c00107ca 0x69418a43958002 0x24040dd822d0f2e)) (q (w 0x1f6c0108823104a 0x20a409b84f7072a 0x69603587f90566 0x33f21cac3950fb5) (w 0x3b8c63c43af85ee 0x6960d2880a878f 0x1f9c63480d50d99 0x69640581a50ff2)))) (q (q (q (w 0x6940988daf0561 0xcb41e542b18002 0x1006197813a8797 0x9a4047cccf011d) (w 0xddc12c810d0212 0x100e42a87db12fe 0x6de0db81e70a99 0x19e20c8c19107b1)) (q (w 0x51c1a3800d007e 0x9cc186830b0352 0x19f40ac87770826 0x15c34183290656) (w 0x51a202c1030eda 0x3441c6867900e2 0x19dc11f807301a6 0x114c1e4407182b2))) (q (q (w 0x8dc15280738f7e 0x1efa11fc0010a42 0x8fc038837301b2 0xcac178831d043e) (w 0x20242d4866d0652 0x15c34181830dea 0x213c09d80d98002 0x20a40d2859b0562)) (q (w 0xa963358358847f 0x1f2c03885210321 0xd741d441918f9a 0x1634259859f0342) (w 0x6bc0ab8df70002 0x16a412581910fce 0x15c34181830dea 0xc7410f81030cfe)))))) (q (q (q (q (q (w 0x55e65b859f03f2 0x64627481bb0eb1 0x2bba0d0c7cd0f96 0x6443da41af8002) (w 0x68425981af0f6e 0x55c3ed822b044a 0xca419582f1063a 0x8fc2d48829065a)) (q (w 0x1fe40d288c10e9a 0x1d620abc8290276 0x167c3ed903505da 0x16a4194832b01b2) (w 0x23043a688571012 0x213c42b84e90276 0x20a40d2823f02ae 0x4bc0f483b281b3))) (q (q (w 0xba417783451ae2 0xfbc22041578a3a 0x1a9c24a80d301a2 0x28ac32981851062) (w 0xdb42f884530f56 0x55c12a828f088e 0x1a0c0c1877b0eba 0x20a406c880300ae)) (q (w 0x3462a281a50ffe 0x1ae43fe824902e5 0x17dc3d586931456 0xdb411982390be2) (w 0x19ac12a831d051e 0x7cc1de804b002e 0x200c15280d11002 0x1dec06c88290ffe)))) (q (q (q (w 0x15c39186830306 0x12e0d281030e7a 0x12cc3da86e70189 0x31642487cb06da) (w 0x41ce88a31429 0x14843ee807081a3 0x114c78680c9030a 0x12cc329801b0be2)) (q (w 0x1dec37a80c501a2 0xcb402b86830306 0xbc418e832b0652 0xf2c1f68474818b) (w 0x73a068c0570d06 0x9cc0e040d38ada 0x7f40f0803d001a 0xf2c2a984750556))) (q (q (w 0x8434280570d06 0x20a4062813a801b 0x31602581a501b2 0x1a4c27e80171c01) (w 0x228c11c83bd09d2 0xe7449f87cd0a3a 0x1960a78064830b 0x1f743dc823700e1)) (q (w 0x1943da419180ca 0x1374069865880cb 0x111c78684530be2 0xdb4032851d01a7) (w 0x92c0c284b30322 0x60c3bd875d0dea 0x1cf433f80570d06 0xcac194832d0206))))) (q (q (q (q (w 0x4ec00082f1063a 0x364414804b018a 0xdb4039404b834a 0x1d7433681570526) (w 0x151442e884f0306 0x694414813b0002 0xf4a032c0d90096 0x15c41bc817304de)) (q (w 0x35c409787170d72 0xbbc1a2867d0d26 0x24040c1875d05c2 0x5c42b885d0042) (w 0x1ce404832b0652 0x3160ba85710231 0x1c3c20b837b0e15 0x1cc18e82931e1a))) (q (q (w 0x20240c1877b0652 0x215c2748aa1077a 0x2174081873d109e 0xbbc1198e7480e7) (w 0x97c083879705d2 0x5c062807306b2 0x215c27483bd1542 0x213c42e8dfd00ca)) (q (w 0x1d7439e874d0096 0x60c08188c10dea 0x5e06c8829034a 0x1bec43a895101a5) (w 0x428e812d0df2 0xc5c0f080708097 0x15c34181110f1e 0x65c19780210d0a)))) (q (q (q (w 0x1bd40e482f9094e 0x8c403840658306 0x128c0d787bd06e6 0x1f4c0e480651086) (w 0x129c17c8197001a 0x60c37a85a9100e 0xbe2006c0570d06 0x1bd400687f905e2)) (q (w 0x362a280170306 0x7e40cb82e700e1 0x1bd43a681b70806 0x13a446083590d06) (w 0xcbc25380570306 0x694426880710aa 0x1c600685a9002e 0x1e342b98b6908b9))) (q (q (w 0x150c064833b081e 0x1d3463b866b06b2 0x230410c86f50ef6 0x1ffc40081f30306) (w 0x3403884010be6 0x322006c017034a 0x60c28e877b0cd6 0x10042f987ff1006)) (q (w 0x5c0d2800d1052 0x18e4329400d9016 0x1a4440e40178caa 0x3402883e500be) (w 0x20ac02b872301f2 0x86a038d0451052 0x5fc69982d100c2 0x35e2030c0e50b46))))))))) (q (q (q (q (q (q (q (q (w 0x2840474073806a 0xd9403b83290656 0x208c0a381bb06ee 0x15c0d486831042) (w 0x23c0398340811f 0x340008bc90fb6 0x77c0254073834a 0x1dec4128821002e)) (q (w 0x69401a81830eba 0x1c43fc882900e6 0x5e0388341001a 0x1c400b833f0fcd) (w 0x3e6c00d40179056 0x114422984a5004e 0x17c1c48a31138e 0x33c414820b0002))) (q (q (w 0x6e02b81a90d06 0x20aa013c4a101d5 0x1c400681a50036 0xc4c10e401b802e) (w 0x24241f3839f0ab2 0x28c401b84f1094a 0x17c02782530712 0x3400b8ddb0002)) (q (w 0x69400d81a9019e 0x6c0d4866700e2 0x1fc3ed400d80e2 0x19c464183da802f) (w 0x1bd463b80771d8a 0x14041ac401b8306 0x202c00687f9065e 0xb7411c80b6801b)))) (q (q (q (w 0x4340848cce806f 0x13e131882a8097 0x20aa038c1ab0389 0x42c1b04073808a) (w 0x4c45b1836f08c2 0x7640f586c680ff 0xbf4114408f9326 0x208c1ef8976818b)) (q (w 0x8448087f9011e 0x9a402540c98fb6 0xcbc411825912ee 0x434064882b00fe) (w 0xc3c0a3822101f2 0x1a0c3fc81310092 0x1f6c010890100ae 0x12e00688210156))) (q (q (w 0x2ecc274808d1639 0x119c2308823094a 0x1f6c3fc8055011e 0xa2c13483c680ab) (w 0xcbc25381fd0d16 0x12c03c80551056 0x208409880ab0fb6 0x1d34081876d0ff2)) (q (w 0x122025c00d1182 0x914166405581ae 0xf942ee8265061a 0x1240a380cf138e) (w 0x40c3b680570d06 0x18c058407f8002 0x34042ff82770952 0x236000816101f2))))) (q (q (q (q (w 0x45425480631805 0x2341d0849301da 0x3143fc812102c2 0xbd41278009001a) (w 0xe84084807a80c7 0x18c415832f0bda 0x208c274807f001e 0x93c004803903aa)) (q (w 0x1fe4410813103f2 0x22a201cc2f5104a 0x402f80c10356 0x112407880e680c7) (w 0x77203dc001089e 0x1fe07080df01b6 0x12415f80790285 0x1bda046c1030cfe))) (q (q (w 0xee01d816d00f2 0x1040f08679060d 0x37c09f82ff0512 0xec0a4408f81b6) (w 0xee35486e5028a 0x1f12055c01d0e11 0x6a407c80ff1dea 0x2ae3fc80ab0602)) (q (w 0x742598353079d 0x32648f87da8163 0x208441489bb00b5 0x34e000844e80b7) (w 0x137206cc00109c5 0x422540e58002 0x3ae00089da81cf 0x602076c00114fd)))) (q (q (q (w 0x40dc40f18002 0x4260008a9a820f 0x31fa085c00117f1 0x44e2410d8002) (w 0x45600089c68223 0x257208cc0011b7d 0x455f412d8002 0x4ee0008240825f)) (q (w 0xb620a1c0012035 0x408d41738002 0x5d600086d08237 0x11120c0c0010609) (w 0x419341858002 0x16600080588323 0x8d20c6c0010319 0x41d241978002))) (q (q (w 0x696000864e8343 0xf52059c0010165 0x168c3ed40018002 0x6be0e987da8357) (w 0x76a0bfc17f0fb5 0x7443ed41b783f2 0x70610987da8373 0x1f6a044c1f90111)) (q (w 0x8443ed407d80fa 0x72610687da838b 0x1f6a07ac0f50fb5 0x34d43ed41cf98ca) (w 0x74e69987da83a3 0xbca0eac1f9150d 0x22c3ed41d983f2 0x76e1e887da8117)))))) (q (q (q (q (q (w 0x386a0eec2790fb5 0xb3c3ed41df83f2 0x7ae18887da83d3 0x1320f9c3970fb5) (w 0x245c3ed404d83f2 0x83610b87da83f3 0x1f6a062c0c50fb5 0xe43ed4211849e)) (q (w 0x18603087da8073 0xd2006c0ab0019 0x202a031c26300c6 0x1bd456742138156) (w 0x53c0c642178306 0xb7c1c98250829f 0x2ac40581830dea 0xcec07e418d8ff2))) (q (q (w 0x1d7407e421b8ade 0x1e5c0c182d70676 0x8763c9822d062a 0x8a60da82211131) (w 0x754026819f071d 0x136295859d0a22 0x67e40c881b0281 0x129a0eac18b0809)) (q (w 0x342115c8570a8e 0xd640f082390532 0xcb41e5825f049a 0xca41dd40d181fe) (w 0x843cb83151202 0xa7c10d40ff845a 0x86e0c687e683c3 0x7c403080ad03a5)))) (q (q (q (w 0x17c0a181150222 0xe6055803880c3 0x84a056c0d10f99 0x2b201cc21b0072) (w 0xab41dc81f70966 0xe040b180851392 0xfdc0c8813306c6 0x6140b980d3056a)) (q (w 0x119406280ab01d2 0xe4006821b0422 0x68408c8132815b 0x119441882f70032) (w 0x272425988308033 0x6436980bf032e 0x1aa405680cf01c6 0x34232821b0042))) (q (q (w 0x400200cc8210072 0x843548039829e 0x13a40ea825e815b 0x208c2f6823d06da) (w 0x2b40c388850f5e 0x207430f82130ff2 0x208400680850032 0x53c06b88308033)) (q (w 0x2092056c0210d52 0x124c1aa40198032 0xe8a05fc0ab0f5e 0x5ac38f81190586) (w 0x3d4232806100be 0xe440e406186fe 0x13a01cc0210d52 0x2fc41180450946))))) (q (q (q (q (w 0x84c01c87f90c3e 0x86c006808500c2 0xb1a01cc8250032 0x208a022c2af006a) (w 0x84c3fc87af0d02 0x11413185331056 0xe400c8085006a 0x13e01c80ac808b)) (q (w 0x2072030c1650661 0x13e0068045009e 0x13c3fc80730455 0x2ac022821300c2) (w 0x214278861f0072 0x664128019001a 0xd3201cc4930f2d 0x1fe4055814f0f4e))) (q (q (w 0xe403440458032 0x3410987f9008a 0x272200cc0190156 0xe6232805f032e) (w 0x1aaa022c3950031 0x15b41768f250e76 0xcac0dd830b01fa 0xc5425380ff0652)) (q (w 0x84c11687f90f2e 0x187c00c84f7031a 0x40c3b6818712a2 0x664128045001a) (w 0x40400c404580d6 0x207c0258398809f 0x20ac00f8065092a 0x16a405587f902ce)))) (q (q (q (w 0x1e2437a84650032 0x34109821b0306 0x1540a78cfc8033 0x2ac23986832002) (w 0x6440e804f001a 0x66184800d808a 0x7e00689110061 0x162a022c3371a95)) (q (w 0x20840c3875109d2 0x13e0d8804b9046 0x176006805d008d 0x32030c3230019) (w 0xa04006406584f6 0x1ce0e6800c80d3 0x32055c1d70019 0x24c00640ad835e))) (q (q (w 0x2fe08f800c8127 0x32062c11d0019 0x45c00640d18636 0x35e18f800c81a7) (w 0x32071c3250019 0x640e140e98642 0x3fe00c827481fb 0x32088c1250019)) (q (w 0x6e400640438086 0x45e094800c822b 0x3208cc2870019 0x4f4006411d92d6) (w 0xae015800c823f 0x32092cca50019 0x73c006412983da 0x4f60e8800c8267))))))) (q (q (q (q (q (q (w 0x320a1ce350019 0x8bc006412f825e 0x61600c8a8082d7 0x320c6c1d90019) (w 0x22c00641a185c6 0x6be181800c8117 0x320dcc28d0019 0xd2c00641bb83be)) (q (w 0x73612d800c8387 0x3202cc0590019 0x72c00641cf83d2 0x2e005800c8397) (w 0x320e8c3750019 0x6436b41d583d6 0x6260c4800c83af 0x32018c0310019))) (q (q (w 0x30c00641d983e6 0x77e0fc800c8187 0x32057c0af0019 0xa8400641e9841a) (w 0x7b648d800c83d7 0x320bdc17b0019 0x2cc00641a5834a 0x23e00c808e801b)) (q (w 0x15f200cc0190075 0xcfa01dc1a50952 0x9842ee40b381f2 0x69606d80a10146) (w 0x77c04980cd0179 0x3060608d4a819b 0xb5419a8ed9069d 0x1dec41088291e1a)))) (q (q (q (w 0x8520f8c5f10306 0x1aa424241f3848e 0x2dc0cf41f98042 0x7e410a81f3043e) (w 0x72a05bc1830dea 0x72a0cfc2fd02ee 0x12242a041f384fa 0x223442641f9963e)) (q (w 0x1a60348242841b 0x56e3f6815b0fe9 0x7446a581f11049 0x4f20f8c043015a) (w 0x35a108c1ab1316 0x4f2092c125008a 0x51209ec2110266 0x1b4c05d42118e12))) (q (q (w 0x3e410840bb81ce 0x652108c0210d52 0x1fe77d807f0e86 0x32209ec1310279) (w 0x39543a440c99622 0x6a406780ba832b 0x10c0bd81de8177 0x40402180c082f7)) (q (w 0x77c1ff812c8183 0x84e0998061015a 0x128418c81090ca9 0x86c080804a8437) (w 0xfec391829508a6 0x77c096805707ca 0x207409981b1015a 0x384a109c0610426))))) (q (q (q (q (w 0x12a10dc4a10afa 0x2b40c0821b03b6 0x84c00280610362 0x32c30041818266) (w 0x4bc0ea40cb893a 0x3774076813509e2 0x32c02f800100a2 0x32e08a80cc8003)) (q (w 0x392066c18103d1 0xa52076ce130592 0x207402b872308b2 0xc09683e51052) (w 0x6040008085019a 0x40403480e88003 0x1a6021813d03be 0x14080804501d1))) (q (q (w 0x10c000813d00d2 0x5241a185c6808b 0x13a034c0570d06 0x336000813d008a) (w 0x54c449808302f1 0x2c7c706848903f2 0x15040d18f688107 0x422097cb1f1126)) (q (w 0x3b9c398833500ce 0x14e441486c507c2 0x224c2a0812f0a36 0x20c405814b163e) (w 0x45402181df019a 0x19e000813d008a 0x13a041c11d069d 0x1a434f404f827a)))) (q (q (q (w 0x1bc02b86830292 0x38342448151025e 0x33605c80e880d3 0x1c0c10f854102ba) (w 0x140278b1f00d2 0x4f4021804500ce 0x4e2000c0610002 0xb543f3804581aa)) (q (w 0x7c40118265069e 0x40e8816101e6 0x605684f10086 0x112011c26501d1) (w 0x3a413287e7066a 0x1a0c44d40018002 0x404000404580ae 0x35417281388003))) (q (q (w 0x20a407182650fce 0x56c3f840018002 0x2027c33f0fde 0x16f402e40018422) (w 0x174064804a80bb 0x21400081b10086 0x10c023405d80c2 0x3bc410a404783a2)) (q (w 0x1b94024806f0fce 0x19e3f380d50042 0x11c07182651db2 0x844000805d03a2) (w 0x1762328222808f 0x114c23282951039 0x15740e3810880d3 0x387c02740ad839a)))))) (q (q (q (q (q (w 0x21407c81b1015a 0x492027c0010302 0x13e027808503b2 0xfcc4e481b303c9) (w 0x119406780e70902 0x13c07c83c30352 0xf0a027c1810002 0x3e40278b1f16ca)) (q (w 0x6440cb404f8302 0x2640aa40ad820e 0xd6c1c384b300da 0x2b443589c9013a) (w 0x1b4c0e081c901e2 0x2660ec846506fe 0x207407480251a95 0x11c04280010132))) (q (q (w 0x18409981d9009e 0x2b420f8a8e804b 0x2662328107032e 0xd740f7838501e1) (w 0x119404c886b1392 0x2760d880608133 0x9604280250096 0xf0c07c84650175)) (q (w 0x9407c804f0002 0x2b404c83c2815b 0x13c000802501f2 0x3dc60940258202) (w 0x3b41db81cf07c6 0x6ac08086011c26 0xc0f4404f86fe 0xe2c31980f7025a)))) (q (q (q (w 0xf5c02789f701d2 0xdfc07a80910356 0x584036802e8007 0x10c08a80cb0392) (w 0x24a017c06101ea 0x3a4017807d002e 0x364251849f02aa 0x4a4023800301ca)) (q (w 0x4012837f01ea 0xf941e280688007 0x400189e701d6 0x5e01c83c28007) (w 0x2f4049805d0785 0x3d407c80170902 0x9400180bf06fe 0xac14840038002))) (q (q (w 0x304165816504c6 0x5e1bf80f50356 0x3a2015cc13151d 0x27240cb802b01ee) (w 0x49c501402b806a 0x77a017c3d707ba 0x69c04380670052 0x390c29f81ad06e2)) (q (w 0xaec0b182d50c76 0x3a41328117057e 0x84372806f01ca 0x1141e1813f0fce) (w 0x9408080030056 0x297c72140298002 0xefc07483e304ca 0xbe01086e5005e))))) (q (q (q (q (w 0x3e2c3ea83670f99 0x14ec7c982ba8073 0x434074808b04ca 0x6fc2f8802f0072) (w 0x2b7c0148495033a 0x1a0c37287e7103e 0x15c010813f1216 0x207402283c31182)) (q (w 0x3d408080470056 0xc00b837f0356 0xaea001c001004a 0x2f43f3826505be) (w 0x1c8c372806907ca 0x376c02b80211016 0x844001401788ca 0x941bf80f5002e))) (q (q (w 0x862000c001008e 0x207c41184e907d6 0x90c08840039042 0x21400080e900ca) (w 0x21402540178086 0x70c00b80258362 0x12a00bc0610002 0x5ec0b0800d0242)) (q (w 0x67c04281b10086 0x5c030800d8002 0x11b408440178202 0x16540e9835b06be) (w 0x40628e1f03be 0x5c0688043010a 0x74c73b80088053 0x125432d881c8057)))) (q (q (q (w 0xeb2017c0570e5a 0xbc32a40398ada 0xe6c015881f0072 0x34408a81b101f2) (w 0x5c02180850002 0x7140ee402b8052 0xa4015818906fe 0x45404284f10002)) (q (w 0xe9a014c01701a2 0xa4012402b843e 0x6841758008804b 0x13c40008029004a) (w 0x40400b8115010a 0x35c0328242804b 0x40058085004a 0xbe05a811e8053))) (q (q (w 0x9b4017817702c1 0x3e4278800b0052 0xa60428001002e 0x6a2017c02501ad) (w 0x2dc16a80399eaa 0x852021c01d02fe 0x8437f80390056 0x15c341814700de)) (q (w 0x34c0b983908057 0x33c02181ed017e 0x1cb401280f90352 0x5c08c806500ae) (w 0x214014802f04ca 0x94000816b0002 0x3600680258202 0xac405402981ae)))))))) (q (q (q (q (q (q (w 0x5c00680f9003a 0x50c00581f30582 0x40128111033e 0x61ca81010052) (w 0x61c4788cfd0059 0x340a687e0801b 0x29c404b40178362 0x1400b808902a6)) (q (w 0x5840068257019a 0x6c400080ab00e6 0x6e4000837f117a 0x20947488202800b) (w 0x36405818711e2 0x5e024808f028d 0x410b80051015 0xae2002c8250fce))) (q (q (w 0x6da012c26705ae 0x2b6c05c86c7000e 0x1e03080e90546 0x502014c1710009) (w 0x37c4b882670bee 0x7dc135808d034a 0x204c1e0816d0a42 0x221440888190fca)) (q (w 0xae081876d030e 0x3aa408281ff054d 0x9c4762402d8002 0xbe42a8c83116e) (w 0xbc01cc26b03ed 0x61c47882ff1132 0xbe081867f004a 0x69406f822512e1)))) (q (q (q (w 0x1a0c0248289002e 0x19fc012876d00ae 0x8341fa40438206 0xc7412f810503c6) (w 0x16a4017804303fa 0x40c3b68187110a 0x25c47628208805f 0xaf41388c8301be)) (q (w 0xb8445b8105031e 0xbc426884702c2 0x18fc019802d004a 0x40c33f818711e2) (w 0x15b4040402d8002 0x7ec00940458756 0xb43f340478402 0x1c31f80290056))) (q (q (w 0x106a016c001000a 0x3bec3a1404b8326 0x63c04681bd1e22 0xcc4c2816104d6) (w 0x1f9440989fd02da 0x221431f85a91022 0xe44114033830e 0x8a41fa404f82da)) (q (w 0x7f4411831d09d2 0x16a40b6804f0086 0x61c44288f10c3e 0x18fc41081030eda) (w 0x5bc1d886288087 0x23c410483ab068e 0x10c3f3404f830e 0xb430f804b0066))))) (q (q (q (q (w 0x140988001000e 0x15c3418016800f 0x31e477d82bc802f 0x202c19a8025020a) (w 0x9603b81030cfe 0xb613382db0571 0x13a433c816902b1 0x69406f81bd036a)) (q (w 0x221402482ff002e 0x5b4016876d030e 0x3cb2019c1030cfe 0x25c41d5828303ce) (w 0x16c274827102d2 0xb401980791046 0x1db433f8187110a 0xb6000816d0206))) (q (q (w 0x6640de867b1e95 0xa2417f81a501be 0x13fc081876d0092 0xce0c3888502da) (w 0xb6410802d1051 0x3c2ba803f12dd 0x3e17f83ab068e 0x1bbc09183b50b71)) (q (w 0xfe05481d70536 0xfc0b7801503ed 0x1a0c02481470022 0x1db42ec878900ae) (w 0x61c44283830206 0x1f9a01fc1830ef6 0xa60038029005a 0x20740708023057d)))) (q (q (q (w 0x40c33f816d1222 0xda40cd8c348047 0x261427f8f1106fa 0x166c011404382da) (w 0x8e00288210002 0x5e00b84e90065 0xa640c58971001d 0x6a415e82bf014a)) (q (w 0x3f3c0fb837d00fe 0x1dc411882b09d2 0x16a40b6801700f2 0x19fc0c388850c3e) (w 0x8c41080010206 0x160028029000e 0xdf40cc867b0509 0x7dc1ec8207002a))) (q (q (w 0x1600287e6800f 0x87c1a8823b0409 0x18408e81b1069e 0x40c388f1000a) (w 0x1840d8800c801f 0x3f62006c00f0002 0x3e0af81bb0552 0x32011c16d0505)) (q (w 0x36c1e6402982e2 0x12e12e854e8067 0x12c0f183491025 0x10c27487b701fa) (w 0x19ec36087110e92 0xcc03c80750cea 0xf430f816d0b52 0x1bd400280230512)))))) (q (q (q (q (q (w 0x19fc0c388850306 0xb400088210206 0x202a01ec00d0052 0x5c03c80771ec6) (w 0x19fc2d482970066 0x87c2a7816d0206 0x14016861f007a 0x44108029001a)) (q (w 0xae017802a805b 0xeb2011c09d0045 0x361c00b856d03fa 0xac2d480010c3e) (w 0x18fc011821f0106 0x14410816d005a 0x1f9c0008029001a 0x3ad2002c7e70166))) (q (q (w 0x1e5c01b82d7056e 0x202c41281f51146 0x1bd403c81a901b6 0x3601089010306) (w 0x5e3a3827f02b1 0x207c030803b0f89 0x5c762820f01f6 0x1e4c3cb803705ae)) (q (w 0x1bd440588251146 0x8435481830eba 0x13dc006813f01f2 0x412006c001000a) (w 0x202c414802503fe 0x4006804d002f 0x3a2006c095000a 0xaec0a2826501f2)))) (q (q (q (w 0x14c1a782d501aa 0x8400786a90dca 0x4006837f0b3a 0x4dc3f382a7000a) (w 0x4dc002400d800a 0x8e0a98644801f 0x20ac806821d1016 0x13dc1538cfd104a)) (q (w 0x3c000800d000a 0x1f140a680ae804b 0x467e80f90256 0x48c00b833f092a) (w 0x11740c187890226 0xa9c4158829201a 0x4007800d004a 0x163f3800500d6))) (q (q (w 0x36414801d0869 0x3e05f80ab00c1 0x5e17e817d0395 0x1d7441081571051) (w 0x960c183150f2e 0x2a340e5853b1569 0x2c0b0402985fa 0xa623280290242)) (q (w 0x7ac0ba813b151d 0x264007800908ca 0x26000818d0052 0x2092007c6f30009) (w 0xa631f800f004a 0xcf41fc83af0f89 0x417d822d004a 0x151441280210dfe))))) (q (q (q (q (w 0x1409b80090de6 0x1bfc00688a28013 0x3740d4400d8042 0x18436080f90cea) (w 0xa0c0d881e301fa 0xff40b1807700f2 0x8b416a81cb103a 0x20942a283150f2e)) (q (w 0x240008005001e 0x15140148000804b 0x562014c025026e 0x15dc2bc82ef08aa) (w 0x35cc63b831d10f6 0x2094414881d0226 0x202c410882b03ea 0x60c37f875d0ef6))) (q (q (w 0x2401280290042 0x4dc0008005003a 0x1e5c3ae81e08013 0x7d44118183062a) (w 0x6ea012c82b1016 0x5c012800b0286 0x24000801d09ee 0xdfa005c0050c3e)) (q (w 0x24000800b117a 0x14006800e8013 0x862004c0090002 0x24412400b807e) (w 0xa006c06b0013 0x2ecc07c80510be2 0x207410581af11da 0x1194235846913ce)))) (q (q (w 0x5c402b868302ce 0xe0068009000a 0x3c441be86b106d1 0x1e40ff81f71556) (w 0x17e4596401789d2 0x1c0b18ccf05a6 0x51c067809f0022 0x88411280170092)) (w 0x240402b868309d2 0x40c3b6873d0042 0xf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,16980582515),(2,1491059),(3,249107464207735007066811439321703881515055),(4,1966195),(5,20771641892938202045832583714812846094),(6,1892467),(7,942144),(8,58830448975883),(9,1950094376000937998),(12,15975393834818532139030),(13,37783396267782814931476486),(14,1581239),(15,16980492481),(16,432),(17,16711688337),(19,1139539913039601778),(24,16980295873),(26,121510666362994),(28,37480943641132245744697382),(34,76473708486397017264545834),(35,1950094375933796391),(36,180238),(39,1382802750809044680330089144173297673814786058),(42,712718),(43,428),(44,1499250),(47,120410953375858),(48,1392794),(49,1139547610359193714),(50,12282405043),(53,1974503),(56,9335174024612539981938),(61,7969961822626277015666),(77,2454461274771610029127131088437254),(88,1139547058119876722),(97,76473376616196007441875100),(99,1693419988130267224),(113,11946770586),(114,14765719760),(119,891425033308082321392344514600),(123,134704335839346),(126,1342130966025822218),(127,1378131176279400466),(129,420),(133,130306826453197),(137,138555109056627),(141,972895731106365619),(155,1925351),(156,30790016974870),(163,19193348110),(167,16711393425),(184,1974507),(193,413),(194,4206091864025759563782),(197,1612345298024603689),(202,198463795191814),(212,213014),(221,128654807236655),(229,136901547188390),(251,517972787932479526),(261,19194888218),(275,1139547061341233267),(303,4362567728),(305,139104932823154),(334,63779392602162),(354,139103925969053),(394,62126769504303),(398,4362534960),(409,1892464),(437,66528238829623),(441,4362461201),(500,9335169528161147633857),(558,563016481593196636),(568,563013732679901244),(701,33853944816841031007174696),(736,16643465271),(833,3514655),(841,216057524879400),(859,3186987),(874,3186995),(895,3547457),(896,3318099),(926,3449191),(943,13651153631026661179442),(950,3449203),(1118,1080995317913796655),(1122,126457864577158),(1152,3547439),(1265,14564384972),(1365,13208386729564038815782),(1595,1441220608355999797),(1596,1747432393037717551),(1601,1819489987075645487),(1639,31131758528153741401669642),(1662,9664061455),(1728,1053963273782313164),(1807,16980476123),(1928,891425031574052344718489354278),(1982,12214345785),(2002,119857237680263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2541410 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1a4c0e5874501dd 0xcec19c82d50316 0x1cf430f825f063a 0x65410540178206) (w 0x15403c81ff1e22 0x89400387c50862 0x1cf43d78017029e 0x40c1b984e90d06)) (q (w 0x202c411882b00ae 0x5c400680031042 0x1400e80010c3e 0x822001c0090b52) (w 0x2943af400781fa 0x12403c801b014e 0x5e081876d0352 0x9605080a30539))) (q (q (w 0x2200dc0790035 0x26c2ec402982e2 0x38c0fb8265002a 0x89402781b103f6) (w 0x3e404f80110442 0x8402481470026 0x40c3b680570d06 0x7fc01c401189d2)) (q (w 0x11c555401583fa 0x1942ec80450c42 0xc7411381bb04ca 0x208c2748011002a) (w 0x1db441088291056 0xa401081030e7a 0x400485a9000a 0x460078003001a)))) (q (q (q (w 0xd5c208857b08b9 0x1b5407f875f07e2 0x8946418c790e02 0x1bfc63b80130442) (w 0x333c35b8006802b 0x2404009822118f2 0x10cc27c80c6800f 0x82407f875f0bb2)) (q (w 0x43c02086d5002a 0x51c009800718f2 0x1dec48080570d06 0x31dc081876d0306) (w 0x5c01280210dfe 0x1c274800a800f 0x9400d40078be6 0x20a40898007002e))) (q (q (w 0x3c008863f1042 0xacc0008003001a 0xe00485a9000a 0x1607288c500f5) (w 0x82003c00300b1 0x208406a80098032 0xc54199400b8fce 0x3640580011efa)) (q (w 0x2a007c00300e1 0x34005c0010006 0x260048820801b 0x12003c0070019) (w 0x155c4f180611f4a 0x9c01a86550b0e 0x1684031801d0162 0xc0038031003e))))) (q (q (q (w 0x98c0078034800b 0x42c6c0400d8006 0xc470f805f0942 0x30c07b811a801f) (w 0x4600f8031003a 0x114c414836b0fcd 0x341f485f10022 0xc4162801f0b3a)) (q (w 0xc003800f003a 0x442c689e2801b 0x19540068653117a 0x14162800f006a) (w 0xc000801f0062 0xc0044005800e 0x1f9c06a81370002 0x33f2004c007003a))) (q (q (w 0x406a80490046 0x1c00e87e7000e 0x17f414d8470801b 0x6a403c8077030a) (w 0x20ac41281390092 0x35441485c11046 0x340008009000a 0x743f3800300d6)) (w 0x1c00e800b000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h94 h95 h97 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3928 u39 39) u76 76) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2541410 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4060,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1141,Z2106,(R Z2991 u50 50)⟩,⟨(R Z347 u79 79),Z1267,Z2309,Z3335⟩,⟨(R u15 Z622 15),Z1438,(R (R Z2619 u55 55) u59 59),Z3620⟩,⟨Z961,(R u98 Z1826 98),Z2781,Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4108 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1184,(R u98 Z2152 98),Z3086⟩,⟨(R u1 Z420 1),(R u18 Z1303 18),(R u112 Z2358 112),Z3462⟩,⟨(R Z665 u79 79),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2656,Z3719⟩,⟨(R u82 Z999 82),Z1887,(R u127 Z2843 127),Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1210,Z2200,Z3195⟩,⟨(R u12 Z460 12),Z1369,(R u63 (R u15 Z2401 15) 63),Z3521⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1522,(R Z2697 u114 114),Z3792⟩,⟨(R Z1046 u17 17),(R u98 Z1943 98),Z2898,Z3944⟩⟩,⟨⟨⟨Z276,Z4166,Z276,Z276⟩,Z1230,Z2252,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u15 Z531 15),Z1401,(R (R u112 Z2485 112) u128 128),Z3577⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2742,Z3828⟩,⟨(R u18 Z1077 18),(R u112 Z2057 112),Z2947,Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4064,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z2997⟩,⟨(R (R Z352 u79 79) u103 103),Z1274,(R Z2323 u125 125),Z3385⟩,⟨(R u15 Z630 15),Z1447,Z2627,Z3639⟩,⟨(R Z965 u81 81),(R u98 Z1836 98),Z2788,Z3873⟩⟩,⟨⟨⟨Z139,(R (R Z4112 u39 39) u103 103),Z139,Z139⟩,Z1189,(R u98 Z2160 98),(R Z3096 u59 59)⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),Z2365,Z3467⟩,⟨(R Z670 u79 79),Z1501,(R Z2673 u50 50),Z3735⟩,⟨(R u82 Z1010 82),(R (R Z1901 u97 97) u103 103),Z2859,Z3901⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4154,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1215,(R Z2217 u123 123),(R Z3200 u61 61)⟩,⟨Z504,(R Z1388 u95 95),(R u112 Z2462 112),Z3538⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R (R Z1630 u16 16) u31 31),Z2719,Z3800⟩,⟨Z1053,(R u98 Z1950 98),(R Z2907 u128 128),Z3951⟩⟩,⟨⟨(R Z295 u66 66),Z1242,(R u112 Z2261 112),(R u63 Z3269 63)⟩,⟨(R (R Z560 u76 76) u79 79),Z1407,Z2499,Z3591⟩,⟨Z926,(R (R Z1768 u33 33) u39 39),(R Z2751 u125 125),Z3833⟩,⟨(R u18 Z1094 18),Z2074,(R (R Z2960 u123 123) u125 125),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4073,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1168,(R u34 Z2122 34),Z3004⟩,⟨Z381,(R Z1283 u81 81),(R Z2327 u125 125),Z3399⟩,⟨(R u15 Z634 15),Z1464,(R Z2642 u123 123),Z3651⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),Z2795,Z3877⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4119,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1196,Z2170,Z3117⟩,⟨(R u65 Z441 65),(R Z1337 u94 94),(R u112 Z2370 112),Z3493⟩,⟨Z701,Z1506,Z2681,Z3756⟩,⟨Z1023,(R u34 Z1911 34),(R Z2883 u55 55),Z3907⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4158,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1222,(R Z2222 u123 123),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u15 (R u12 Z513 12) 15),(R (R Z1392 u95 95) u123 123),(R u112 Z2468 112),Z3543⟩,⟨(R u112 Z819 112),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3806⟩,⟨Z1063,Z2030,Z2912,Z3958⟩⟩,⟨⟨(R u15 Z302 15),Z1251,Z2281,Z3317⟩,⟨(R u12 Z573 12),(R u12 Z1413 12),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3602⟩,⟨Z937,(R (R Z1793 u97 97) u103 103),Z2756,Z3840⟩,⟨(R u82 Z1114 82),(R Z2086 u33 33),Z2965,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4077,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1179 u95 95),(R u34 Z2134 34),(R Z3015 u114 114)⟩,⟨Z402,(R u18 Z1290 18),Z2348,Z3437⟩,⟨Z653,(R (R Z1473 u31 31) u61 61),(R Z2646 u123 123),Z3704⟩,⟨(R u18 Z983 18),Z1862,(R Z2805 u114 114),Z3882⟩⟩,⟨⟨⟨Z194,Z4123,Z194,Z194⟩,Z1200,(R Z2195 u59 59),(R Z3121 u123 123)⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),Z2380,Z3500⟩,⟨(R Z721 u94 94),Z1513,Z2692,Z3774⟩,⟨Z1037,(R u98 Z1936 98),Z2891,Z3914⟩⟩,⟨⟨⟨Z249,Z4162,Z249,Z249⟩,Z1226,(R u12 Z2233 12),(R (R Z3229 u94 94) u128 128)⟩,⟨(R u12 Z522 12),(R u12 Z1397 12),(R u112 Z2476 112),Z3560⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2732,Z3817⟩,⟨(R Z1070 u81 81),Z2053,(R (R Z2934 u59 59) u61 61),Z4019⟩⟩,⟨⟨(R u15 Z317 15),(R Z1260 u17 17),(R Z2300 u61 61),Z3325⟩,⟨Z618,Z1425,Z2598,Z3616⟩,⟨Z950,(R u34 Z1800 34),Z2768,Z3854⟩,⟨Z1129,Z2096,Z2972,(R (R Z4053 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4061,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),Z2109,Z2992⟩,⟨(R (R Z348 u79 79) u103 103),Z1268,Z2311,Z3337⟩,⟨Z625,(R Z1441 u76 76),(R (R Z2620 u55 55) u59 59),Z3632⟩,⟨Z962,(R u98 Z1827 98),Z2782,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4109 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1185,(R u98 Z2154 98),(R Z3092 u59 59)⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),(R u112 Z2359 112),Z3463⟩,⟨(R Z666 u79 79),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2664,Z3722⟩,⟨(R u82 Z1000 82),Z1888,(R u127 Z2847 127),Z3890⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1211,Z2209,Z3196⟩,⟨(R u12 Z472 12),Z1370,(R u127 (R u112 Z2411 112) 127),Z3524⟩,⟨(R (R u15 Z746 15) u16 16),Z1606,(R Z2699 u114 114),Z3793⟩,⟨(R Z1048 u17 17),(R u98 Z1944 98),Z2901,Z3945⟩⟩,⟨⟨⟨Z281,Z4167,Z281,Z281⟩,Z1231,(R u112 Z2254 112),(R u63 Z3265 63)⟩,⟨Z554,(R u12 Z1402 12),(R (R u112 Z2486 112) u128 128),Z3578⟩,⟨Z917,Z1746,(R Z2747 u125 125),Z3829⟩,⟨(R u18 Z1081 18),(R Z2060 u103 103),Z2948,Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4067 u39 39) u103 103),Z88,Z88⟩,Z1156,(R Z2115 u97 97),Z2998⟩,⟨Z363,Z1277,Z2324,Z3392⟩,⟨(R u15 Z631 15),Z1452,Z2632,Z3641⟩,⟨(R Z966 u81 81),(R u98 Z1837 98),Z2789,Z3874⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4113 u39 39) u103 103),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1190,(R u98 Z2161 98),Z3111⟩,⟨Z429,(R u82 Z1328 82),(R u112 Z2367 112),Z3488⟩,⟨Z681,Z1502,Z2678,Z3737⟩,⟨(R u82 Z1011 82),Z1905,Z2872,Z3902⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4155,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1216,(R Z2219 u123 123),(R Z3201 u61 61)⟩,⟨(R (R Z507 u66 66) u76 76),(R (R Z1389 u95 95) u123 123),(R u112 Z2463 112),Z3539⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z1631 u16 16) u31 31),(R (R Z2721 u55 55) u61 61),Z3801⟩,⟨Z1057,Z1955,(R Z2909 u128 128),Z3955⟩⟩,⟨⟨(R Z296 u66 66),Z1245,(R u112 Z2266 112),(R u63 Z3271 63)⟩,⟨(R (R Z561 u76 76) u79 79),(R u12 Z1410 12),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3593⟩,⟨Z934,Z1780,(R Z2752 u125 125),Z3835⟩,⟨(R u82 Z1103 82),Z2076,(R (R Z2961 u123 123) u125 125),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1171,(R u34 Z2125 34),Z3007⟩,⟨Z383,(R Z1285 u81 81),(R Z2328 u125 125),Z3405⟩,⟨Z650,(R (R Z1469 u31 31) u61 61),Z2643,Z3661⟩,⟨(R u18 Z972 18),Z1850,Z2799,Z3879⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4120,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1197,Z2174,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1341,(R u112 Z2371 112),Z3495⟩,⟨Z712,Z1507,Z2682,Z3763⟩,⟨Z1025,(R u34 Z1917 34),(R Z2884 u55 55),Z3908⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4159,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1223,Z2223,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R Z1393 u95 95) u123 123),(R u112 Z2470 112),Z3546⟩,⟨(R u112 Z823 112),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2727,Z3809⟩,⟨Z1064,(R (R Z2033 u39 39) u48 48),Z2922,Z3959⟩⟩,⟨⟨(R u15 Z305 15),Z1254,Z2285,Z3318⟩,⟨(R u12 Z574 12),(R u12 Z1414 12),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3613⟩,⟨(R Z938 u17 17),(R (R Z1794 u97 97) u103 103),Z2761,Z3841⟩,⟨(R u82 Z1115 82),Z2091,Z2966,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4078,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1180 u95 95),(R u98 Z2145 98),(R Z3016 u114 114)⟩,⟨Z404,(R u18 Z1293 18),Z2349,Z3452⟩,⟨Z654,Z1490,Z2647,Z3706⟩,⟨(R u18 Z985 18),Z1872,(R u127 Z2834 127),Z3883⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4127,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1201,(R Z2196 u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),Z2382,Z3506⟩,⟨(R Z722 u94 94),Z1515,Z2693,Z3784⟩,⟨Z1038,(R u98 Z1937 98),Z2892,Z3915⟩⟩,⟨⟨⟨Z261,Z4163,Z261,Z261⟩,Z1227,(R u12 Z2239 12),(R u63 Z3235 63)⟩,⟨(R u15 Z524 15),Z1398,(R u112 Z2479 112),Z3572⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),Z2733,Z3823⟩,⟨(R Z1072 u81 81),(R u112 Z2054 112),(R (R Z2935 u59 59) u61 61),(R (R Z4022 u39 39) u103 103)⟩⟩,⟨⟨(R Z323 u39 39),Z1262,(R Z2302 u61 61),Z3327⟩,⟨(R u15 Z619 15),Z1427,Z2610,Z3617⟩,⟨Z951,(R u34 Z1801 34),(R Z2776 u50 50),Z3858⟩,⟨Z1130,Z2097,Z2977,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2111 u97 97),Z2994⟩,⟨(R (R Z350 u79 79) u103 103),Z1271,Z2313,Z3339⟩,⟨Z627,(R Z1444 u76 76),Z2623,Z3633⟩,⟨Z963,(R u98 Z1828 98),Z2783,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4110 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,(R u98 Z2157 98),(R Z3093 u59 59)⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),Z2361,Z3464⟩,⟨(R Z667 u79 79),(R (R Z1498 u94 94) u125 125),Z2665,Z3724⟩,⟨(R u82 Z1007 82),Z1898,(R u127 Z2850 127),Z3896⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1212,Z2211,(R Z3198 u61 61)⟩,⟨Z491,Z1375,(R u127 (R u112 Z2414 112) 127),Z3525⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1617,Z2700,Z3794⟩,⟨Z1051,(R u98 Z1948 98),Z2904,(R (R Z3949 u39 39) u103 103)⟩⟩,⟨⟨Z287,Z1235,(R u112 Z2255 112),(R u63 Z3266 63)⟩,⟨Z558,(R u12 Z1404 12),(R (R u112 Z2487 112) u128 128),Z3579⟩,⟨Z922,Z1754,(R Z2748 u125 125),Z3830⟩,⟨(R u18 Z1087 18),Z2064,Z2958,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4068,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1159,(R Z2116 u97 97),Z3001⟩,⟨(R Z374 u16 16),Z1280,(R Z2325 u125 125),Z3395⟩,⟨(R u15 Z632 15),Z1453,Z2633,Z3642⟩,⟨(R Z967 u81 81),(R u98 Z1839 98),Z2793,Z3875⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4114,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1191,(R u98 Z2163 98),Z3112⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),(R u112 Z2368 112),Z3489⟩,⟨(R Z692 u16 16),Z1503,Z2679,Z3739⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),(R Z2880 u55 55),Z3903⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4156,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1217,(R Z2220 u123 123),Z3220⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1390 u95 95) u123 123),(R u112 Z2465 112),Z3540⟩,⟨Z817,Z1649,(R (R Z2722 u55 55) u61 61),Z3803⟩,⟨Z1058,Z2011,(R Z2910 u128 128),Z3956⟩⟩,⟨⟨(R Z298 u66 66),Z1247,(R Z2273 u76 76),(R u63 Z3273 63)⟩,⟨(R (R Z563 u76 76) u79 79),(R u12 Z1411 12),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3595⟩,⟨Z935,Z1781,Z2753,Z3837⟩,⟨(R u82 Z1108 82),Z2077,(R Z2962 u123 123),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4075,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),(R u34 Z2128 34),Z3010⟩,⟨Z392,(R Z1286 u81 81),Z2329,Z3432⟩,⟨Z651,(R (R Z1470 u31 31) u61 61),(R Z2644 u123 123),Z3670⟩,⟨(R u18 Z974 18),Z1852,(R Z2802 u114 114),Z3880⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4121,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1198,Z2185,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z446 65),Z1343,Z2374,Z3496⟩,⟨(R Z718 u94 94),Z1509,Z2690,Z3765⟩,⟨Z1027,(R u34 Z1922 34),Z2888,Z3912⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1224,Z2226,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1394,(R u112 Z2472 112),Z3553⟩,⟨(R (R Z824 u76 76) u79 79),(R (R Z1657 u95 95) u128 128),Z2729,Z3810⟩,⟨Z1065,(R u112 Z2051 112),Z2932,Z3960⟩⟩,⟨⟨(R u15 Z308 15),(R Z1256 u17 17),(R Z2297 u61 61),Z3321⟩,⟨(R (R u12 Z588 12) u16 16),Z1421,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3614⟩,⟨(R Z941 u17 17),(R (R Z1795 u97 97) u103 103),Z2762,Z3847⟩,⟨(R u82 Z1121 82),Z2093,Z2968,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4103 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1181 u95 95),(R u98 Z2148 98),(R Z3017 u114 114)⟩,⟨Z406,(R u18 Z1297 18),(R u112 Z2356 112),Z3458⟩,⟨Z663,(R (R Z1494 u94 94) u95 95),Z2652,Z3716⟩,⟨(R u82 Z997 82),(R (R Z1875 u33 33) u39 39),(R u127 Z2837 127),Z3884⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4128,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1202,Z2197,(R Z3123 u128 128)⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),(R u63 Z2394 63),Z3517⟩,⟨(R Z723 u94 94),Z1516,(R Z2695 u114 114),Z3787⟩,⟨Z1039,(R u98 Z1938 98),Z2895,Z3916⟩⟩,⟨⟨⟨Z262,Z4164,Z262,Z262⟩,Z1228,(R u12 Z2243 12),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z525 15),Z1399,(R (R u112 Z2482 112) u128 128),Z3574⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),Z2736,Z3826⟩,⟨(R Z1074 u81 81),(R u112 Z2055 112),(R (R Z2938 u59 59) u61 61),Z4030⟩⟩,⟨⟨Z329,Z1264,Z2303,Z3328⟩,⟨(R u15 Z620 15),Z1429,(R (R Z2615 u55 55) u59 59),Z3618⟩,⟨Z952,(R u34 Z1802 34),(R Z2778 u50 50),Z3860⟩,⟨Z1132,Z2102,Z2978,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4063,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2112 u97 97),Z2995⟩,⟨(R (R Z351 u79 79) u103 103),Z1273,Z2315,Z3341⟩,⟨Z628,(R Z1446 u76 76),Z2624,Z3635⟩,⟨(R Z964 u81 81),(R u98 Z1829 98),Z2787,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4111 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,(R u98 Z2158 98),(R Z3094 u59 59)⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),Z2363,Z3465⟩,⟨(R Z668 u79 79),(R (R Z1499 u95 95) u125 125),(R Z2671 u50 50),Z3733⟩,⟨(R u82 Z1009 82),(R (R Z1900 u97 97) u103 103),(R Z2855 u103 103),Z3900⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4153,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1213,Z2214,(R Z3199 u61 61)⟩,⟨Z495,Z1381,(R u127 Z2420 127),Z3536⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R Z1629 u16 16) u31 31),Z2710,Z3799⟩,⟨Z1052,(R u98 Z1949 98),(R Z2906 u128 128),Z3950⟩⟩,⟨⟨Z293,Z1239,Z2257,(R u63 Z3268 63)⟩,⟨(R (R Z559 u76 76) u79 79),(R u12 Z1406 12),Z2488,Z3589⟩,⟨Z924,Z1766,(R Z2750 u125 125),Z3832⟩,⟨(R u18 Z1089 18),Z2065,(R (R Z2959 u123 123) u125 125),(R (R Z4038 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4069,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1162,(R u34 Z2119 34),Z3003⟩,⟨(R Z378 u16 16),(R Z1282 u81 81),(R Z2326 u125 125),Z3397⟩,⟨(R u15 Z633 15),Z1455,(R Z2641 u123 123),Z3644⟩,⟨Z970,(R u98 Z1840 98),Z2794,Z3876⟩⟩,⟨⟨⟨Z173,Z4118,Z173,Z173⟩,Z1192,Z2166,Z3113⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),(R u112 Z2369 112),Z3491⟩,⟨(R Z694 u16 16),Z1504,Z2680,Z3741⟩,⟨Z1021,(R u34 Z1910 34),(R Z2881 u55 55),(R (R Z3906 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4157,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1218,(R Z2221 u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨Z512,(R Z1391 u123 123),(R u112 Z2466 112),Z3542⟩,⟨(R u112 Z818 112),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3805⟩,⟨Z1059,Z2027,(R Z2911 u128 128),Z3957⟩⟩,⟨⟨Z300,Z1248,Z2276,(R Z3290 u48 48)⟩,⟨(R u12 Z569 12),Z1412,Z2525,Z3596⟩,⟨Z936,Z1792,Z2755,Z3839⟩,⟨(R u82 Z1109 82),Z2080,(R (R Z2964 u123 123) u125 125),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1177 u95 95),(R u34 Z2131 34),(R Z3013 u114 114)⟩,⟨Z400,Z1288,Z2339,Z3434⟩,⟨Z652,(R (R Z1471 u31 31) u61 61),(R Z2645 u123 123),Z3696⟩,⟨(R u18 Z981 18),Z1860,(R Z2804 u114 114),Z3881⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4122,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1199,(R Z2193 u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z447 65),Z1349,Z2375,Z3498⟩,⟨(R Z720 u94 94),Z1510,Z2691,Z3773⟩,⟨Z1032,(R u98 Z1932 98),Z2889,Z3913⟩⟩,⟨⟨⟨Z244,Z4161,Z244,Z244⟩,Z1225,Z2231,(R (R Z3228 u94 94) u125 125)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1395,(R u112 Z2474 112),Z3559⟩,⟨(R u18 Z890 18),(R u34 Z1723 34),Z2730,Z3813⟩,⟨Z1069,(R u112 Z2052 112),(R (R Z2933 u59 59) u61 61),Z4017⟩⟩,⟨⟨(R u15 Z314 15),(R Z1259 u17 17),(R Z2299 u61 61),Z3323⟩,⟨(R (R u12 Z590 12) u16 16),Z1424,Z2594,Z3615⟩,⟨Z948,Z1799,Z2767,Z3849⟩,⟨(R Z1126 u94 94),Z2094,Z2969,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z4104 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u98 Z2151 98),Z3071⟩,⟨(R u1 Z417 1),(R u18 Z1299 18),(R u112 Z2357 112),Z3460⟩,⟨Z664,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2655,Z3718⟩,⟨(R u82 Z998 82),Z1886,(R u127 Z2841 127),Z3885⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4129,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1205,Z2198,Z3177⟩,⟨Z455,(R (R Z1367 u31 31) u59 59),(R u63 (R u15 Z2398 15) 63),Z3519⟩,⟨(R u15 Z735 15),Z1519,(R Z2696 u114 114),Z3789⟩,⟨(R Z1044 u17 17),(R u98 Z1942 98),Z2897,Z3917⟩⟩,⟨⟨⟨Z275,Z4165,Z275,Z275⟩,Z1229,(R u112 Z2250 112),(R u127 Z3260 127)⟩,⟨(R u15 Z529 15),(R u12 Z1400 12),(R (R u112 Z2484 112) u128 128),Z3575⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),Z2739,Z3827⟩,⟨Z1076,Z2056,Z2946,Z4031⟩⟩,⟨⟨Z332,Z1265,Z2307,Z3333⟩,⟨(R u15 Z621 15),Z1433,(R (R Z2616 u55 55) u59 59),Z3619⟩,⟨Z960,(R u34 Z1811 34),(R Z2779 u50 50),Z3861⟩,⟨Z1135,Z2103,(R Z2989 u50 50),Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
