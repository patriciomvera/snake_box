import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 90119) (lf 26941189316623) (lf 188022327394326) (lf 3408175)) (node (lf 1140973575) (lf 1396146674501828646) (lf 958565) (lf 3342691)) (node (lf 5838921751) (lf 12953559197) (lf 62129454063665) (lf 133051108442136)) (node (lf 19193348118) (lf 6241787981) (lf 8389566525) (lf 12885729344))) (node (node (lf 4764917767) (lf 26941189365777) (lf 136903762026649) (lf 3391803)) (node (lf 44531361898509) (lf 66524279136297) (lf 1908841) (lf 3506545)) (node (lf 88520954929301) (lf 106115489988768) (lf 7852679219) (lf 138548935098396)) (node (lf 1368103) (lf 5436399631) (lf 1949918) (lf 131955757547606))) (node (node (lf 110511187370119) (lf 131954281685166) (lf 122060556353690) (lf 3342661)) (node (lf 1812111379) (lf 136902151184537) (lf 16040960227) (lf 3277179)) (node (lf 3959644171) (lf 5839052807) (lf 66528306159701) (lf 117659421818926)) (node (lf 126455515504774) (lf 132505178546321) (lf 3457297) (lf 133056342933606))) (node (node (lf 10403045515) (lf 133602945163411) (lf 139103053717661) (lf 3473751)) (node (lf 1243039678253408274) (lf 102816283967642) (lf 68727060930637) (lf 126453501706256)) (node (lf 51131384569869) (lf 15638012103) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 102816082649227) (lf 1744981) (lf 3490079) (lf 102816082649227)))) (node (node (node (lf 1138823) (lf 1360113478899384334) (lf 122610110881943) (lf 3522863)) (node (lf 3154239499) (lf 101717107957911) (lf 1612345848116297766) (lf 3506535)) (node (lf 118207768879239) (lf 1581121) (lf 1657386792527724592) (lf 95667980976156)) (node (lf 88521223381137) (lf 14027432139) (lf 68727329366109) (lf 136352327729216))) (node (node (lf 13355786375) (lf 35737416622097) (lf 1117012018828214424) (lf 3375425)) (node (lf 88520417992845) (lf 66524816023577) (lf 66528037642313) (lf 3309941)) (node (lf 119307817394313) (lf 680003) (lf 7718199347) (lf 12885426211)) (node (lf 56628540203047) (lf 183623811153934) (lf 3260675) (lf 827488))) (node (node (lf 1006739467) (lf 32439284424723) (lf 1810525) (lf 3342667)) (node (lf 5570224147) (lf 4094124059) (lf 15906660523) (lf 3383707)) (node (lf 102814874558603) (lf 127007083520135) (lf 136905641320661) (lf 131953073193006)) (node (lf 3825606697) (lf 63227757764691) (lf 3490073) (lf 136355548954736))) (node (node (lf 13624369291) (lf 1466517) (lf 193520556802128) (lf 3293533)) (node (lf 954848893111279762) (lf 68723839311931) (lf 16980517101) (lf 138548129792016)) (node (lf 86322065875085) (lf 14027399305) (lf 136905574121688) (lf 12482797626)) (node (lf 102266259726474) (lf 6241820693) (lf 3227941) (lf 102266259726474)))) (node (node (node (lf 1105927) (lf 96218744414351) (lf 999917878962176150) (lf 3326259)) (node (lf 122887) (lf 101167352135830) (lf 128108608643239) (lf 3342697)) (node (lf 819738705199775878) (lf 175926223011888) (lf 132507057856689) (lf 10469531676)) (node (lf 88521156264080) (lf 14832771277) (lf 139104664395965) (lf 15435874371))) (node (node (lf 11208417415) (lf 35737416572945) (lf 14832787659) (lf 3506497)) (node (lf 97317584773257) (lf 12416639129) (lf 136905372803303) (lf 3424633)) (node (lf 7969822186296669536392) (lf 1679561) (lf 134706483716275) (lf 16107044899)) (node (lf 88859811084653856798556166) (lf 6510223437) (lf 3350935) (lf 16643981408))) (node (node (lf 2885804043) (lf 12550856883) (lf 53332555702301) (lf 3457359)) (node (lf 10134659219) (lf 11584825526706189451290) (lf 16040681643) (lf 95667175669776)) (node (lf 12550627467) (lf 126457260597382) (lf 16443662549) (lf 102266795671606)) (node (lf 7046897705) (lf 14430150867) (lf 3277083) (lf 138555109113976))) (node (node (lf 42334217805837) (lf 2007225) (lf 193520556802128) (lf 3440993)) (node (lf 1677910023) (lf 68723839311901) (lf 138554573168844) (lf 100065759117336)) (node (lf 6936696433977169445004) (lf 1663051) (lf 1121530463204868280) (lf 126456320278586)) (node (lf 7315234859) (lf 16443416787) (lf 3162407) (lf 7315234859)))) (node (node (node (lf 4764803079) (lf 1071953480082833550) (lf 119311441764505) (lf 3506487)) (node (lf 96216999387271) (lf 35737953558569) (lf 1071984270166999206) (lf 3375473)) (node (lf 963870385950048390) (lf 106115288670369) (lf 1085498367650955440) (lf 126454307012636)) (node (lf 352291) (lf 14832738445) (lf 139104597278908) (lf 16912449603))) (node (node (lf 9740205152083120300038) (lf 132504104607919) (lf 14967005339) (lf 3195205)) (node (lf 7674638256168252850316) (lf 136901614297241) (lf 136355549880550) (lf 3539321)) (node (lf 1946378259) (lf 1630279) (lf 134156727763122) (lf 100067235512366)) (node (lf 127005338427527) (lf 7583965201) (lf 3547567) (lf 16241279077))) (node (node (lf 5033517067) (lf 16308986035) (lf 14832803997) (lf 3277139)) (node (lf 14161207443) (lf 103366643826858) (lf 130857723052202) (lf 9664225296)) (node (lf 33537051025421) (lf 5436416009) (lf 16980549845) (lf 12214599734)) (node (lf 25841543503883) (lf 14430134419) (lf 3359007) (lf 25841543503883))) (node (node (lf 112159850864778) (lf 1098981675520901268) (lf 16242229475) (lf 3539297)) (node (lf 3691175955) (lf 139101174472891) (lf 1958119) (lf 117657945423896)) (node (lf 8117414155484147122316) (lf 1679437) (lf 207816020082746) (lf 138550948364346)) (node (lf 4094009357) (lf 14832803989) (lf 3244331) (lf 4094009357))))) (node (node (node (node (lf 155659) (lf 11142049619144025096206) (lf 1540278906820018198) (lf 3440943)) (node (lf 3154255887) (lf 1396146674501828630) (lf 1892455) (lf 3359079)) (node (lf 100615582834835) (lf 16980123837) (lf 1657386792527921232) (lf 136349643374616)) (node (lf 19193348110) (lf 7315529805) (lf 8389501021) (lf 126456722931776))) (node (node (lf 4765048839) (lf 62125695688749) (lf 136903761928345) (lf 3522875)) (node (lf 10035389090457605750796) (lf 66524279136281) (lf 66528037642343) (lf 3539313)) (node (lf 119307280507029) (lf 106115221553312) (lf 64329148424243) (lf 11677319203)) (node (lf 30239724216359) (lf 5033746447) (lf 3162371) (lf 133055269191766))) (node (node (lf 110511187435657) (lf 131953275027600) (lf 122060556288154) (lf 3162443)) (node (lf 3422724115) (lf 1531963) (lf 16040960203) (lf 3309947)) (node (lf 10404224881745549475850) (lf 6912794631) (lf 68727597867093) (lf 11677728814)) (node (lf 126456052375686) (lf 131955422757064) (lf 3490065) (lf 136354877866086))) (node (node (lf 11476787339) (lf 133603213598867) (lf 139103053652125) (lf 3490135)) (node (lf 86321931657363) (lf 1548349) (lf 68727060930605) (lf 131951059927056)) (node (lf 10478020865789331144716) (lf 13490512009) (lf 206716307144760) (lf 136351656640566)) (node (lf 12550791339) (lf 6241820755) (lf 3522847) (lf 12550791339)))) (node (node (node (lf 1204359) (lf 1360112928808026126) (lf 122609976631495) (lf 3162419)) (node (lf 122891) (lf 100617327796375) (lf 1612345848116068390) (lf 3539303)) (node (lf 118209782161559) (lf 35738222010417) (lf 1657386792259289136) (lf 100066027552796)) (node (lf 106113677893785) (lf 14832738507) (lf 68727329235005) (lf 138551351017536))) (node (node (lf 10134610055) (lf 62126769446959) (lf 14967087315) (lf 3408193)) (node (lf 97317584773263) (lf 11511056563710617518104) (lf 66528037642281) (lf 3342709)) (node (lf 6789122479188201341064) (lf 811075) (lf 63228563054643) (lf 14362001443)) (node (lf 56628003266567) (lf 183623811121166) (lf 3285391) (lf 15435874400))) (node (node (lf 1812045835) (lf 63225878470707) (lf 68725987057749) (lf 3391821)) (node (lf 3422773267) (lf 3959840811) (lf 15906463915) (lf 83572547584016)) (node (lf 10537361547) (lf 127008023044231) (lf 16712114419) (lf 133052584837166)) (node (lf 3288670217) (lf 47834460741651) (lf 3522841) (lf 138554572243056))) (node (node (lf 13624500363) (lf 2007219) (lf 23623114844) (lf 3318163)) (node (lf 1237015) (lf 33539064438813) (lf 16175177933) (lf 85772107743256)) (node (lf 103914386186381) (lf 15638143177) (lf 136905574121656) (lf 117660227125306)) (node (lf 3288703019) (lf 7852433429) (lf 3260709) (lf 3288703019)))) (node (node (node (lf 1006706695) (lf 1071953480082866342) (lf 999917878962077846) (lf 3359031)) (node (lf 3154239495) (lf 101167352037526) (lf 131407143526567) (lf 3244397)) (node (lf 963853893275631750) (lf 175926222979120) (lf 1085498367919587536) (lf 117658213859356)) (node (lf 105563922071704) (lf 15906513101) (lf 139104127525053) (lf 16107044931))) (node (node (lf 13355901063) (lf 62126769446953) (lf 14832787611) (lf 3522881)) (node (lf 6493974569610265067656) (lf 16711622839) (lf 132506789404873) (lf 3449251)) (node (lf 7969822190145161576584) (lf 1745097) (lf 133605898215603) (lf 16241279011)) (node (lf 88859811120682653817520134) (lf 6510223433) (lf 3449251) (lf 16912449632))) (node (node (lf 5033287691) (lf 12282388627) (lf 68725987057693) (lf 3490127)) (node (lf 10403094675) (lf 103916399648939) (lf 15235375275) (lf 100065222246416)) (node (lf 837755303000948874) (lf 1646665) (lf 139104933028053) (lf 105565330604086)) (node (lf 7046766601) (lf 133605092925651) (lf 3326235) (lf 7046766601))) (node (node (lf 86321394720907) (lf 1548437) (lf 1859683) (lf 3473761)) (node (lf 3691192343) (lf 11658900734477227884572) (lf 1974511) (lf 102264782405656)) (node (lf 8117288054694580748428) (lf 1486229663507824650) (lf 1024115) (lf 131953878499386)) (node (lf 4094042157) (lf 14832836821) (lf 3211559) (lf 4094042157)))) (node (node (node (lf 1543626759) (lf 1071952929991475342) (lf 136903762043081) (lf 3522871)) (node (lf 79174434898054) (lf 35737953558553) (lf 8781695141208057757862) (lf 3441009)) (node (lf 1253401) (lf 869298094524989600) (lf 1990771) (lf 131951865233436)) (node (lf 417827) (lf 15906480269) (lf 139104060407996) (lf 14362083414))) (node (node (lf 9740205152083657170950) (lf 132503030849681) (lf 14966939803) (lf 3227973)) (node (lf 7674638256168252850312) (lf 12953526425) (lf 131957033582792) (lf 3187075)) (node (lf 1946378251) (lf 5839069255) (lf 133605831098546) (lf 102266258800686)) (node (lf 127005875298439) (lf 62128917192777) (lf 3383707) (lf 16643981413))) (node (node (lf 10403029131) (lf 16308920467) (lf 16980353229) (lf 3342675)) (node (lf 12013756563) (lf 103366643826842) (lf 129757540335786) (lf 117657408552976)) (node (lf 51129237069837) (lf 7047028745) (lf 2039929) (lf 12214640694)) (node (lf 32438747488267) (lf 133605092909203) (lf 3408159) (lf 32438747488267))) (node (node (lf 112160656171146) (lf 1499191) (lf 827491) (lf 3162467)) (node (lf 5838659603) (lf 12685107357) (lf 1958063) (lf 10201333784)) (node (lf 8117414157133615890572) (lf 5436448843) (lf 2072701) (lf 12885450816)) (node (lf 7315365933) (lf 1761367) (lf 3309867) (lf 7315365933))))) (node (node (node (node (lf 286739) (lf 1360113478899417126) (lf 122610110882003) (lf 3457327)) (node (lf 139279) (lf 1396146674501730326) (lf 57731273252903) (lf 3424615)) (node (lf 118207768879251) (lf 139101174472861) (lf 1657386792527921200) (lf 138548666662936)) (node (lf 19193315342) (lf 7315628109) (lf 8389500989) (lf 131954281152576))) (node (node (lf 10134560903) (lf 35737416622121) (lf 1117012018962530504) (lf 3277117)) (node (lf 10035389090457605750792) (lf 35737953443865) (lf 62129454243913) (lf 3359091)) (node (lf 119307817394327) (lf 581699) (lf 7718330451) (lf 12214255651)) (node (lf 56628540153895) (lf 183623811153990) (lf 3187075) (lf 136353804124246))) (node (node (lf 109960827576454) (lf 131954281685136) (lf 120960373571738) (lf 3244363)) (node (lf 1812127763) (lf 4094124083) (lf 16040960171) (lf 3342715)) (node (lf 102814874558611) (lf 127008023060679) (lf 13724936101522781798484) (lf 11677769774)) (node (lf 3825541159) (lf 114912656949392) (lf 3178773) (lf 138553901154406))) (node (node (lf 13624270987) (lf 1515699) (lf 1135028616360984732) (lf 3539287)) (node (lf 10537345173) (lf 35738222026797) (lf 62129722466349) (lf 133050571571216)) (node (lf 10478164998020038606860) (lf 14564335817) (lf 206716307046456) (lf 138550679928886)) (node (lf 11745452171) (lf 7852433491) (lf 3178789) (lf 11745452171)))) (node (node (node (lf 1204363) (lf 97318524510375) (lf 122609976533143) (lf 3277107)) (node (lf 3154239499) (lf 828762948696850582) (lf 1612345298024710182) (lf 3211625)) (node (lf 118209782145171) (lf 1441187618913452080) (lf 13577312604388730732592) (lf 102265050841116)) (node (lf 106113677893777) (lf 15906480331) (lf 139104664527069) (lf 14362001475))) (node (node (lf 11208351879) (lf 62125695688721) (lf 14967087307) (lf 3440961)) (node (lf 114909770817679) (lf 11511308765289750265880) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 7969714099905612644488) (lf 696397) (lf 13651113095330339110962) (lf 786467)) (node (lf 56628540137479) (lf 183623408467982) (lf 3293443) (lf 16107044960))) (node (node (lf 2885787659) (lf 11289920813158002606098) (lf 53332555767837) (lf 3359055)) (node (lf 5570256915) (lf 3959840795) (lf 16040878283) (lf 85771570872336)) (node (lf 12550643867) (lf 126458200129735) (lf 139104664576213) (lf 136351119769646)) (node (lf 7046832169) (lf 63227757748243) (lf 3162395) (lf 136355683172466))) (node (node (lf 7453250302387237781643) (lf 1548473) (lf 193520556802128) (lf 3375457)) (node (lf 1677910035) (lf 35738221912093) (lf 16980484301) (lf 10200834072)) (node (lf 121506840682645) (lf 15638012041) (lf 136905573990584) (lf 12483035194)) (node (lf 4094009387) (lf 14564368595) (lf 3309861) (lf 4094009387)))) (node (node (node (lf 1543577607) (lf 8781442908838841073806) (lf 999917328870719638) (lf 3424567)) (node (lf 385039) (lf 100617260679318) (lf 127008828350631) (lf 3342701)) (node (lf 963870386017198226) (lf 106115557171377) (lf 1085498367919587504) (lf 10469769244)) (node (lf 105563922071696) (lf 14027432077) (lf 139104597410012) (lf 16241279043))) (node (node (lf 13356032135) (lf 62126769446929) (lf 14832722075) (lf 3547567)) (node (lf 7674566190327676371080) (lf 106115288719513) (lf 136904835915977) (lf 3473785)) (node (lf 7969822190145161560200) (lf 1745101) (lf 134156727894226) (lf 16643981347)) (node (lf 100617059360903) (lf 7584096337) (lf 3482023) (lf 15435874405))) (node (node (lf 2885902347) (lf 16308953267) (lf 12839492372788570325020) (lf 3539279)) (node (lf 10403111059) (lf 103916399583387) (lf 130857723248842) (lf 102264245534736)) (node (lf 1286173) (lf 5436416071) (lf 16980582645) (lf 12214362166)) (node (lf 1400875) (lf 16309199059) (lf 3391773) (lf 1400875))) (node (node (lf 112710479093899) (lf 2007229) (lf 13060808269526108487714) (lf 3490145)) (node (lf 5838675991) (lf 12953559227) (lf 16175194343) (lf 105563317338136)) (node (lf 8117414157133615939732) (lf 1679563) (lf 1024059) (lf 133053390143546)) (node (lf 3288702989) (lf 16443449557) (lf 3309863) (lf 3288702989)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 119311441666201) (lf 3211577)) (node (lf 95667109314694) (lf 66524816023607) (lf 1071984270166769830) (lf 3457393)) (node (lf 1261038683667218452) (lf 106115490054320) (lf 7852679267) (lf 133051376877596)) (node (lf 811043) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 14362124374))) (node (node (lf 84122371432583) (lf 132504104607889) (lf 14161633435) (lf 3260741)) (node (lf 7674638256168252833928) (lf 16711688377) (lf 136355080093896) (lf 3219847)) (node (lf 3959660571) (lf 6912811079) (lf 2007157) (lf 105564793733166)) (node (lf 100067236438150) (lf 62128917192721) (lf 3178761) (lf 16912449637))) (node (node (lf 11476770955) (lf 102816619585683) (lf 14832738461) (lf 3359063)) (node (lf 14161240211) (lf 103366643761306) (lf 130857051963562) (lf 9664462864)) (node (lf 51131384569883) (lf 14027399367) (lf 66528306077753) (lf 126456051843126)) (node (lf 10994466657705893576714) (lf 16309182611) (lf 3440927) (lf 10994466657705893576714))) (node (node (lf 1171471) (lf 31339772796951) (lf 860261) (lf 3260771)) (node (lf 3691175943) (lf 16980091067) (lf 16040911023) (lf 126454038577176)) (node (lf 1812127759) (lf 6241755211) (lf 8389566573) (lf 117660629778496)) (node (lf 90673421238059478307651596) (lf 188022327492678) (lf 3375405) (lf 90673421238059478307651596))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899417102) (lf 119311441748167) (lf 3506479)) (node (lf 3154255887) (lf 1396146124410372118) (lf 1612345848116297798) (lf 3457383)) (node (lf 100615582834823) (lf 16980091037) (lf 13577312604388730732592) (lf 10469269532)) (node (lf 157231907782670) (lf 100344827939109294114947084) (lf 8389369917) (lf 133053792796736))) (node (node (lf 11208302727) (lf 62125695688745) (lf 977398781112287384) (lf 3350935)) (node (lf 79724190736521) (lf 66524816023593) (lf 66527500754985) (lf 3277173)) (node (lf 101715094462601) (lf 614467) (lf 7718330419) (lf 12482723875)) (node (lf 30239724199943) (lf 1504246260973486094) (lf 3227907) (lf 138552827412566))) (node (node (lf 1138699) (lf 1466419) (lf 122059885199514) (lf 3293515)) (node (lf 3422740499) (lf 4094124075) (lf 15906660555) (lf 3416479)) (node (lf 10537361555) (lf 118210990497927) (lf 139104933028083) (lf 126455514972206)) (node (lf 7046766631) (lf 1728595) (lf 3424537) (lf 133057014022256))) (node (node (lf 11476885643) (lf 1548467) (lf 1827031) (lf 3244381)) (node (lf 117108525703317) (lf 35738222026781) (lf 13429788191944442740780) (lf 136349106503696)) (node (lf 121506840682651) (lf 15638077641) (lf 136905641238745) (lf 105565599039546)) (node (lf 12550758539) (lf 7852499029) (lf 3195173) (lf 12550758539)))) (node (node (node (lf 9799024774) (lf 97318524510351) (lf 999917878962176198) (lf 3309875)) (node (lf 3154239495) (lf 101167352135846) (lf 128108608643271) (lf 3309929)) (node (lf 118209782145159) (lf 175926223011896) (lf 132507192074417) (lf 105563585773596)) (node (lf 106113677861009) (lf 13758980237) (lf 139104664527037) (lf 786499))) (node (node (lf 13355835527) (lf 62126769446957) (lf 14967087259) (lf 3473729)) (node (lf 97316510998665) (lf 12953526455) (lf 108807751488355205353373736) (lf 3375481)) (node (lf 7969822190145161576596) (lf 11953940565911115726914) (lf 134706483716307) (lf 15435874339)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 3326211) (lf 16241279072))) (node (node (lf 1812062219) (lf 11289920815357025861650) (lf 68725987057741) (lf 3440975)) (node (lf 5570453523) (lf 3959775259) (lf 16040878251) (lf 9663963152)) (node (lf 12550627475) (lf 117661167575174) (lf 16980549875) (lf 138550143057966)) (node (lf 3825541129) (lf 12470512450370236071954) (lf 3244315) (lf 138554706460786))) (node (node (lf 1155085) (lf 1515669) (lf 23623114832) (lf 3408225)) (node (lf 47830433718291) (lf 68723839311917) (lf 139104396091597) (lf 95667712540696)) (node (lf 121508719763613) (lf 8560262142083443769480) (lf 136904768684216) (lf 12483076154)) (node (lf 3020251149) (lf 14832804051) (lf 3326245) (lf 3020251149)))) (node (node (node (lf 2617319431) (lf 1071953480082866318) (lf 136903762043093) (lf 3473719)) (node (lf 96216999387275) (lf 1515577) (lf 1071984270166999238) (lf 3285391)) (node (lf 963870386017198214) (lf 106115557105825) (lf 1085498367919390896) (lf 10469810204)) (node (lf 319523) (lf 15906611405) (lf 139104597409980) (lf 16643981379))) (node (node (lf 7305658333200028598407) (lf 106114751783057) (lf 14967005387) (lf 3178821)) (node (lf 7674638247921714299016) (lf 136902151184567) (lf 136905372803273) (lf 3506553)) (node (lf 1269787) (lf 14228750536) (lf 134156727894194) (lf 16912449571)) (node (lf 127005875364007) (lf 6510223377) (lf 3514795) (lf 16107044965))) (node (node (lf 5033385995) (lf 12550824083) (lf 16980353237) (lf 3162451)) (node (lf 12013723795) (lf 102816351084699) (lf 130857723248810) (lf 105562780467216)) (node (lf 33537051025429) (lf 7047028807) (lf 16712114389) (lf 117659958689846)) (node (lf 32438747504683) (lf 16309215443) (lf 3522845) (lf 32438747504683))) (node (node (lf 112710479126669) (lf 2007189) (lf 16309346531) (lf 3514795)) (node (lf 47832447000599) (lf 106115557187741) (lf 16175194287) (lf 10201096216)) (node (lf 8117414157133615939724) (lf 1663115) (lf 942139) (lf 136351925076026)) (node (lf 7315267629) (lf 16443482325) (lf 3162411) (lf 7315267629)))) (node (node (node (lf 2617434119) (lf 35737416622125) (lf 136903762043033) (lf 3359035)) (node (lf 1187857) (lf 31339772715033) (lf 1071983720075411622) (lf 3482023)) (node (lf 1261038683667218440) (lf 106115490054304) (lf 7852679251) (lf 136349911810076)) (node (lf 1315106069726691362) (lf 5436432455) (lf 1958111) (lf 126458199326806))) (node (node (lf 110510650499207) (lf 105564995960976) (lf 122060556353738) (lf 3293509)) (node (lf 1204243) (lf 16711622809) (lf 136355549880520) (lf 3244411)) (node (lf 3959644179) (lf 6912925767) (lf 68727597867123) (lf 11677491246)) (node (lf 126456052433063) (lf 132505178579089) (lf 3326217) (lf 131956831289446))) (node (node (lf 13624254603) (lf 133603213631667) (lf 16980353181) (lf 3424599)) (node (lf 14161436819) (lf 846779546229620890) (lf 1941613) (lf 9664503824)) (node (lf 51131384569877) (lf 14564270279) (lf 206716307144808) (lf 131953610063926)) (node (lf 10994520700901422022666) (lf 1089988771796639890) (lf 3473695) (lf 10994520700901422022666))) (node (node (lf 1140973579) (lf 31339772698647) (lf 893029) (lf 3309923)) (node (lf 5838659591) (lf 139100906021021) (lf 1974385) (lf 131951596797976)) (node (lf 157231907782670) (lf 7315497035) (lf 8389566557) (lf 12885688384)) (node (lf 1433647) (lf 188022327492630) (lf 3359023) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4e36e822d0e85 0x1cf23eac47f09cd 0x1b5a3ebc22d046a 0x1f5e3eb86d10456) (w 0xcda3ecc3b50749 0x20c10347db86ca 0x1f7e36486828fbb 0x17623f0c48d0c52)) (q (w 0x1f9631487e38d92 0x1acc30147e78302 0x1eac25187b08fd3 0x1fb636486288fd7) (w 0xc4c319c5b90c65 0x1a1435985dc8fdf 0xc4c2db86308fe3 0x4dc16d47f38bc2))) (q (q (w 0x1fde35986b08feb 0x1fee2b087f98c5a 0x1acc34d47fd8626 0xd94214469b8d62) (w 0x158c2dc86b88fff 0x11dc24b48018bc6 0x201620e83369007 0x19c2403c6c90bfd)) (q (w 0x1ac635888098d66 0x20362b1880b88de 0x19b2407c4a30abd 0x204e0c288118fc6) (w 0x19b240ac6c90d5d 0x1f7c35748178d92 0x2066251880f090e 0x1a1a30fc6c90c3d)))) (q (q (q (w 0x1fb42ff481b8b6a 0x207640a86128fdb 0xa4240fc1e305b1 0xe243ed4821852e) (w 0x209636486989047 0x178a413c6b10ac5 0x20a60c185e38b72 0x17a4349c6ad0d25)) (q (w 0x1a4c31d482b89ce 0x170a273c32f09ce 0x78c10d45c38cee 0x20b60ea82dc8d27) (w 0x17fc0c18207026e 0xa42417c5bb0bb2 0x6d4149483184be 0x14bc26a4833820e))) (q (q (w 0x20de1158312906b 0x20e6302869f0bbd 0x104a41dc2e70e35 0x19b4237483d8212) (w 0x2106131800e907f 0x1794305c6bb0c15 0xa02126c19f049a 0x20943414843853a)) (q (w 0x211e41c8182908b 0xb1c16488498416 0x1fd617187f49097 0x18a42ef830f0306) (w 0x17fc30285bb0b6a 0x17fe07981848b77 0x144a426c18b0efd 0x151c29c484f89d2))))) (q (q (q (q (w 0x214e27484d490a3 0x215618887e50309 0x19d242bc4b70ad1 0x216e31888598cee) (w 0x1a7c328485d88da 0x194e33b865290bf 0x16cc30a48618c0e 0x218e408846c8b67)) (q (w 0x21960a3814b001d 0xc42310c6c70c41 0x1064402485d90ba 0x20160db82128833) (w 0xc42433c3d7081d 0x16d4302486990b6 0x21ae31782090c0b 0x158a436c6c90c25))) (q (q (w 0x21b4314486f8ff2 0x21ce2db861890e3 0x197a43ac5e1050a 0x21e62ee88778d66) (w 0x1b2432e487b8802 0x176243fc6af10fb 0x16cc2ee45d9904a 0x142c2dc86a29103)) (q (w 0x178443982869107 0x221e06a8118910b 0x193a444c5b90c11 0xeac200888b90ee) (w 0x1d5c14e87a4911b 0x6dc14a488f8efa 0x224e22d83369123 0x178244ac87d0cd9)))) (q (q (q (w 0x107c2b645b78b6e 0x1dfc14e87b08bc3 0x1af42f348978eb2 0x1daa44cc19f0c3a) (w 0x21ec0bf489b85ea 0x93c2d5860c82ff 0x18dc19745ab8bd6 0x67c2d885ee913b)) (q (w 0x17be030821a8b63 0xb7244fc5470ad9 0x152c2b648a182a2 0x229617c82da9147) (w 0xb6c453c06705b1 0x22ae403866c9153 0xc72456c1e309b1 0x20ac0cf48af8472))) (q (q (w 0x22c62a385369057 0xc42459c47709ad 0x1b2432648b590d6 0xeac45cc66d116f) (w 0x1f1425887ca9177 0x22fe2a38568917b 0x1e7a460c85f0bbd 0x145a461c7a10962)) (q (w 0x206c33048c589de 0x18563f48614918f 0x6123f4c267051d 0x1acc32748c990f6) (w 0x1fa60db87e89197 0x23360db84fd0939 0x1c82467c1b70435 0x1c62468c2e905ce)))))) (q (q (q (q (q (w 0x1dd2469c77105ce 0x122a46ac71d05ce 0x1fcc0c248d78946 0xab644c82ac91b3) (w 0x17bc16e48998f76 0x1df22f7c59f03c2 0x11740b9488d911a 0x23760f0821691b7)) (q (w 0x237e10488390309 0x145c28a83670979 0x1dc409e871891c3 0x40c12e829091c7) (w 0xd941b5851891cb 0x1a762da869c91cf 0xc4a1c9c39309e1 0x18c05948e98452))) (q (q (w 0x1b2435240b380ba 0x23ae12382d88d4b 0xb6a238c6b108e1 0x82a476c26504da) (w 0x1aec2d148ef8c2a 0x67c00385e511e3 0x23d6250856091e7 0xc422a0c5410ac5)) (q (w 0x1fb418848f78c52 0x168c00348f9840e 0x20742b245a38b4a 0x1c0a40ec2850b4b) (w 0x1cf247dc29b053a 0x23fe39c88fd853a 0x188a416c2e31059 0xa8c2b145b98b72)))) (q (q (q (w 0x1232238c4710c47 0x16d430b49018352 0x18c03284dc8b6b 0x241614e83129207) (w 0x135a483c4a30ac9 0x2094326490989d2 0x242e29e8594904b 0x1662486c1e3042d)) (q (w 0x1652487c53d05c6 0x115c449491189d2 0xa0a489c43f1127 0x1662438c30f10e2) (w 0x14f42cc491584d6 0x110248cc449122f 0x9d42ca491b829e 0x16d4343491d8b36))) (q (q (w 0x247e1f883de8b6b 0x248617184df0b35 0x195a491c4b30a25 0x128424346578d76) (w 0x190e35d8642924b 0x1422493c2f90b31 0x8a43714929843a 0x7fc115892b8e92)) (q (w 0x24ae3eb892a925b 0x111a497c2a30f11 0x1acc342493187ae 0xc401a84149267) (w 0x24de1f98336926b 0x144a326c8150c99 0xa4c3a944bd897a 0x81240ac2970546))))) (q (q (q (q (w 0x9c42b746158c2a 0x21b434c49398ad2 0x122c2da82849277 0x24f625d85688b6b) (w 0x81a49fc377088d 0x220c30449418c0a 0x220e0e082948c13 0xc824a1c5b30505)) (q (w 0x18da4a2c32304da 0x18de197800711e2 0x23ca478c267063d 0x97c14a49478492) (w 0x252e250856a9293 0x166a4a6c25f05c1 0xfd42ca494f85c6 0x254e1af834e92a3))) (q (q (w 0x11ba434c86908d5 0x19dc3504955877a 0x25661eb841092af 0x256e22d83750885) (w 0x14d241ec4191079 0xd7c208495d87ee 0x20c369495f882a 0x16ac0cf49618e72)) (q (w 0x1f1a4b1c5210b57 0x2da4b2c57707ae 0x22ca4b3c3910732 0x21e41ff48b389f2) (w 0x204423549698302 0x4dc224818112d7 0x119c498896d887e 0xe2c220496f87ae)))) (q (q (q (w 0x3d40c04971888e 0x25d612f853a92e7 0x12724bbc2530521 0x14d24bcc36706ba) (w 0x22040c2497b88ee 0x9b42b6497d8506 0x2606178830e92ff 0x1462437c86f061d)) (q (w 0x26162cf89838962 0x10044c3c89508dd 0x262e0c5831e9313 0x8744c6c4a10a31) (w 0x263e15483130aca 0x2646135827505b1 0x60c4c9c81108dd 0x265e04283b7132b))) (q (q (w 0x15924ccc13d0301 0x21ea405c4a31016 0xcda4cdc97301ea 0x13b426a499d87a2) (w 0x255e4ab8674933f 0x140a4d0c25f0a6d 0x13721ddc4a50776 0x154429a49a386ee)) (q (w 0xe924d3c477134b 0x198a4d4c46f1172 0x26ae141887390e6 0xb724d6c8c10309) (w 0x220414149af85c6 0x26c6132856c9103 0x202632f880908d5 0x6124d9c1010802))))))) (q (q (q (q (q (q (w 0x6024dac3ff10f2 0x26c429c49b79326 0x26ee1da85029373 0x4044dec87b0301) (w 0x2706039806c937f 0x11ba4e1c1e71299 0x15d43a749c58766 0x27260bc8708938f)) (q (w 0x262a4e5c5750e75 0x2dc36849cd85ee 0x11ac4ab8502939f 0x14e24e9c3b513a3) (w 0xcba4eac25f0aa2 0x15344e346418c82 0x275e12a8538938f 0x1ce44ea873b138e))) (q (q (w 0x275609b8180938f 0x11124ecc44908d5 0x19b42ee89d913aa 0x197432f86c90d66) (w 0xcfc4e381010802 0x1d1c23387430e82 0x197c26389a48cbf 0x11cc26e465f934e)) (q (w 0x184e40b8612934b 0x205e29a84c10b41 0xed42818845090d 0x19dc33148458946) (w 0x271e1a8840e934f 0x276e33c86331301 0x186a4eec18f0645 0xcc208461b8c6a)))) (q (q (q (w 0x276c23549df881e 0x10fc1fb881693b7 0x130c2d048178cbe 0x198232fc65f102e) (w 0x7a240bc4010d3e 0x186c14349e185ae 0x271e4ef89c693c7 0x11b24f2c3b50a11)) (q (w 0xc40e049e7876a 0x1a1a4f4c28f0522 0x19c4f04817902e 0x1c224f0c53b09ba) (w 0x4044db49eb829a 0x97c4e549ed826e 0x1d043a189ed0e72 0x27be2a5853893db))) (q (q (w 0x11cc422874d13da 0x1d0c19f83b513c2 0x11142cf84670e82 0xe5c1c684df087e) (w 0x1d1c276874f0e92 0x197e32f833709d6 0x14d44f0c26b0a75 0x197c4f8c47713db)) (q (w 0xed44c383fc8cbf 0xf1c4fac33f13e7 0x13ac3a487470cbe 0xf5c3a083d5066e) (w 0x6024fbc7430cbe 0x128c24349f98202 0x19c443b83fe93f7 0x127c019829493fb))))) (q (q (q (q (w 0x152c12a853693ff 0xfbc4bf85989403 0x13b42a3833707da 0x18ee31d832e92ff) (w 0x27dc501c4f90b41 0x9a413389c8940b 0x27442a584530a6e 0x27cc19c84970942)) (q (w 0x13e423b83c709be 0x197c4bf874f13ee 0xcdc3a1839b076a 0xf5c1ea842b0e82) (w 0x1d2432f8a050872 0x126401a834e92ff 0x125a4f9c4971393 0x12842814a07897e))) (q (q (w 0x1b2434c89f3076a 0x102c3a083fd0cba 0x197c1e384df140a 0x25fc50383390e92) (w 0x1d0c4fb847709f2 0x197625885688817 0x13ac4bfc3d5066d 0x1652205c65f0816)) (q (w 0x3ac4b7465f8a8e 0x1ce24fbc351082a 0x25bc07580f31292 0x27dc2ba89350e76) (w 0x1d3c4e3841f0dde 0xcdc1ba843f1126 0x197a4b7c4670e86 0x28163a789f79126)))) (q (q (q (w 0x11a24ebc54b13ad 0x1112504c401112a 0x2824224845313d6 0xed408085750e76) (w 0x27ae3a3833f0e92 0x1ce44e5825f13dd 0xcdc1ba874313d6 0x102c502896f0e82)) (q (w 0x18fe31f832e92df 0x17b4243866b067a 0x72429a819f08e6 0x1594285853d0a86) (w 0x1adc34486a1101e 0x11a427186750cee 0xcf61da84a313a2 0x1124271c375087d))) (q (q (w 0x1c8c39f8743067a 0xcdc1bc87470e8a 0x150e4b7874d0e92 0x11a440784491215) (w 0x244a33ac66d0d5e 0x150c3a7890b86ea 0x19d43a74543866e 0x27ae358855e8ceb)) (q (w 0x165c224853d08d2 0x162423449ef8b36 0x1a0c364866d0cea 0xed424388451032) (w 0x1d0c26a8473067e 0x167c233874106ea 0x25bc3a684a30a86 0xcdc3a3840b0e92)))))) (q (q (q (q (q (w 0x19d61df85168a87 0x121c24681c7095d 0x12be27985a0838f 0x99c2cb496f8a86) (w 0x282e2a38539140b 0x28361d488b908d9 0x272a507c3b7010a 0x272e2a5853904b2)) (q (w 0x194434f85df0305 0x284604283ab0ca3 0x272e50589cb0e9d 0x214505c8bb08dd) (w 0xebc1df833f0da2 0x119c25e87410e86 0x150c27989cb12de 0x150e3a3840b066e))) (q (q (w 0x24f44b7c3f3087d 0x111a4e5c4f3099a 0x115c32f4a1382a2 0x14d44e585a0942b) (w 0x26224e5c5430a92 0x28663778a1781ea 0x1d2449e83b50842 0x249250dc747067e)) (q (w 0xebc33b85130d12 0x3d420089890cc6 0xa0a331c4210dde 0x97c39c8a1d8202) (w 0x185c12385750e76 0xa5c24386870d3e 0x198c2b4856d0942 0x1d043a1833f1436)))) (q (q (q (w 0x167c50a84670e9e 0x14d429c84731396 0x150c3a3840b0a92 0x1a1e25787488cc7) (w 0x203a4e5c4f30979 0x26a2326c7d90c9a 0x13cc25e8a15875e 0x1d0419f864d0e92)) (q (w 0x102c21f8371138e 0x14f43a386630e9a 0x1d0c2a183f707ea 0x286e27089d08c9b) (w 0x168450fc4cd087d 0x19342a183f30a6a 0x11244f387429443 0x1a0c364866d087e))) (q (q (w 0x1d04251833f090e 0x13cc26689c70e92 0x11cc331874d0e8e 0x1936510864d0a6a) (w 0x1682341c4570b29 0x27ec3a4464d8c9a 0xed450d46c98e8e 0x206219ec4a3067a)) (q (w 0xcfc19e88450b12 0x1a164658684867b 0x20663a486c90fb2 0x1d2419e86830e9d) (w 0x11cc3a287230e7e 0x1ce219ec7470a6a 0xebc4c482550202 0xcfc3a1833d097a))))) (q (q (q (q (w 0x1d042cf874d0e8e 0x150c331864d0a72 0xdc44d4433d8816 0x154419e44bd89aa) (w 0xcf632684670a86 0x14522a1c2f705b5 0x1f62326c21d0942 0x35c0074663867e)) (q (w 0x232e1d7846e908b 0xcda19ec9f10679 0x21fc1fe4a1b86ea 0x288e154886e9443) (w 0xc4a512c0850305 0xc41474a278536 0x119c4984a298522 0x24ae184892a9263))) (q (q (w 0x12b20eec19903b9 0x12042a244ad88fa 0xdce19383728a8b 0x93a0efc19903bd) (w 0x65c0d7424f8336 0xf3e19483ce835f 0x6c20d9c1970365 0x67423a41b1832e)) (q (w 0x9360cd824c88eb 0x22623f4c3150fd1 0xaa440a48998e6a 0x258e2408962902b) (w 0x1a2d6c5ad000d 0x169c00345af8b5e 0x1e2d480068b4f 0x67a2d4c5e5033d)))) (q (q (q (w 0x17a40cf45e58bce 0x17a62f5819e8bcf 0x7f20cfc5ed033d 0x18e419741fd8bfa) (w 0xcbe31e832e8bd7 0x15e21c3c64b070d 0x1b042bc45ed8d7e 0x18e636185788bfb)) (q (w 0x17522bcc6c50af1 0x1b1c1c345d58d8e 0x171e35985c6870f 0x17222e0c69f0b81) (w 0x18d42e545c98cee 0x175e31a85d68b97 0x173231ac6bb0cf5 0x1aec2f845cd8d76))) (q (q (w 0x17de35d85f68be3 0x17aa2f2c6bd0bc9 0x1ab42d345eb8d7a 0x179e35685e68b4f) (w 0x19f231dc6ad0c75 0x1a5c003463d8d2e 0x17a634b85e8800f 0x191a197c697065d)) (q (w 0x19ac33446478cd6 0x16b633585ac8c97 0x16fa31fc66b0c7d 0x189c2e945bf8c4e) (w 0x184631386108ba7 0x11d22d7c6270b5d 0x258a23ac47b0656 0x231c243447b8336)))))))) (q (q (q (q (q (q (q (w 0x19a6510880e8c4f 0x145a335c2e7061d 0x3644414677872e 0x18cc188467b8016) (w 0x1a5e2d6860e8cfb 0x1a7e2b1887f07fd 0x1774356c7f70ac9 0x1aee30d82828d67)) (q (w 0xeb235ec3ef12b9 0x13d42d046bf8ca2 0x3fc07d85ae8d83 0xbbc2d846c3830a) (w 0x19762a4865c8d8b 0x1a02363c69d0a11 0x1fe42b2487f8b5e 0x1284463c3130ff3))) (q (q (w 0x257628b8513043a 0x12724b1c5e30309 0x19441d44a218342 0x28ae04283b90ca3) (w 0x166a516c1bb001d 0xf1c1ff4a2f85f2 0x28ce1a584149463 0xc3a51ac3390749)) (q (w 0x3dc34f4a378c66 0x24a626f89288d3f 0x166251cc4df09a9 0x28d42074a3b87e2) (w 0x28f60758412946b 0x1a7a51fc02d001d 0x243c2b1469f8546 0x18cc357890f861e)))) (q (q (q (w 0x12b2520c66510fa 0x5fa521c5e50d1a 0x3a0bfc33f010a 0x10fc22080d500d2) (w 0x263a522c41113be 0x17743f187f70c52 0x2926084800e948f 0x1662525c2430645)) (q (w 0x4dc2204a4d84da 0x29462a98594949f 0x294e1e38371087d 0x19ea52ac13713f1) (w 0xbc20a467b81be 0x2966250851294af 0x12b252dc85908dd 0x118c19b4a5d83a2))) (q (q (w 0x21642364a5f88c2 0x25461f9895094c3 0x12ac28581c90ac1 0x298e25984968957) (w 0xc82532c26b05b5 0xd742894a67847a 0xd9c28a4a6986c2 0x13e44014a6b8a2e)) (q (w 0x1462536c4a11007 0x11dc26a4a6f847a 0x14d2539c4f914e3 0x157a53ac54d07a6) (w 0x153c29b4a778a8a 0x1bba53dc25514f3 0xdf41d24a7d81ea 0x6bc2464a7f8702))))) (q (q (q (q (w 0x14c00d85ae9503 0xf3a541c3ab074a 0x2a161fe84010192 0x3241e78a830cb5) (w 0x200a064c3fd0802 0x2472543c40b0966 0xd4c1974a8989d2 0x2a141e38659067a)) (q (w 0x1d2c39f874507fa 0xcdc1ea833c8cb3 0x2a361a4800e9517 0x2a3e2248a890e9d) (w 0x29762af8a5d0ac5 0x157a465c8cb0a25 0x11522c4c5030b12 0x135231dc63b0cce))) (q (q (w 0xc8a333c4eb06ea 0x14c1b94a91847a 0x2d2549c3ab074a 0xed42374a95871e) (w 0x213e279884e952f 0x43c5194a998942 0x119c1eb8a449467 0x21a4181873c948b)) (q (w 0x2a2a54dc21d05c6 0x12cc5388a9d86ea 0xff254fc803150e 0x202619c83c71012) (w 0x1192550c53d1221 0x12ba551c9310296 0x216c2354aa588ce 0x103a554c30f154f)))) (q (q (q (w 0xcf41a2880306d6 0xcc41998aa29557 0x2a8e1eb833d06ee 0x19040c1808b0b5d) (w 0x19e407d833b0bc6 0x4423789b71352 0x1c24007844d08a2 0xddc09b814d029e)) (q (w 0x112421f844106e2 0x2ab6391873f0e8a 0x24fa516c8e51459 0x28b424e493f82a2) (w 0x158c2af82970942 0x12845108842955f 0x23fc2b185650a42 0xddc2214a218e72))) (q (q (w 0x13e45104ab182a2 0x147c4074a218e7a 0x19c443e87f707fa 0x206c3644ab38cda) (w 0xff433486610a3a 0x2acc2348aad078e 0xcfc2578749076a 0x1d043a68a030e8e)) (q (w 0x19a63a585770e76 0x2a3e3a58573151d 0x2a6c556ca650b2d 0x2474449842f14d6) (w 0x15cc3a784e9151e 0x167c3a585770e76 0xbf42cc4a8f8cd2 0x15cc3a7853d1537)))))) (q (q (q (q (q (w 0x111255ac5770e76 0x2aba55bc15106ee 0x2ae62bb873b156a 0x166c22284cb05b9) (w 0x288408082f913aa 0x15cc3a78ab90e72 0x2ae62bb873b156e 0x2a4c55dca830c91)) (q (w 0x100453f83cd157b 0x1fdc55c833907fa 0x178c30d88b710fa 0x11bc33c866d0ce2) (w 0xed4391873f0892 0xa5c5168292957f 0x40428f87390ac6 0xce450483fd01d6))) (q (q (w 0x15dc39d8ab71572 0x21f433c861b0bc6 0x11a433887f70cda 0x12842648496945b) (w 0x137c2c9850305ba 0x2b0617e85969573 0x15cc3a78aaf0a7a 0x2b0e2bb873b03ce)) (q (w 0x2b0c51082f91559 0x1d3c3a68ab909b2 0x1d2c2bb873b0ae6 0xa4413481309443) (w 0x147c39c8563052e 0x28241fe80eb0202 0x288419c835f06c6 0x28b4449842d085e)))) (q (q (q (w 0x186c43e869d0fee 0x19e433686730ce2 0x1d043a68abf08d2 0x167c3a585730e9e) (w 0x2a3c3a483b50cd2 0x1c4272838686c7 0x17440a185a908a2 0x168c00384ab113a)) (q (w 0x13c28f83cd0792 0x1fdc0c283ff0746 0x19c42f1887d0d3a 0x19e433686730cde) (w 0x26dc237833b0682 0xed42bb80f51312 0x11cc123852c80e3 0x2abc0f384dd05c2))) (q (q (w 0x40419c8739156a 0x1a943fb83ff07fa 0x11bc336867110fa 0xf1c21584370872) (w 0xed403886ef06c6 0x1cfc3a28a8f0e92 0x1cec3a0874d0e46 0x19a42cf874b0aee)) (q (w 0x1354216891c80e3 0x167c1da874909d2 0x13a425e436388f2 0x1d24559846e870f) (w 0x11e419f8363070e 0x19a42cf80710e8e 0x15cc3a787410e9a 0x17d40d840718e96))))) (q (q (q (q (w 0xe1e28f83fe86c7 0x137420581e71519 0xe8e27c847714e2 0xdd41bb8a8d1515) (w 0x15d41ee873b0746 0x2a7c544874f13e2 0xcc427843a389f2 0x12ae27c8a710816)) (q (w 0xff4281833914d9 0x19b4339887d0d3a 0x10dc53884df08de 0x13e450189f1078e) (w 0x1d041d18749076a 0x2a1c25543a380e2 0x27c4218880914e2 0x12f622484f90e82))) (q (q (w 0x139624f83610931 0x1634538842d0b41 0x14b623b84f90a6a 0x137c25089d30e91) (w 0x20245388803153e 0x112425e852d0862 0x1c43a084f90746 0x12f617c82dc8747)) (q (w 0xed414b882708d1 0x124c3a4853d051e 0x97c4ba86c10a72 0x164416d45d18b42) (w 0x27f423545918a72 0x1d242a789108cd3 0xcb41b9466f876a 0x60c06486490116)))) (q (q (q (w 0x22dc43e8a83026e 0x19b407d84450bc6 0x11bc4c483710cf2 0x15d43a7866f1352) (w 0x146c391873f0e76 0x2642352c747067e 0x97c4ba853909a6 0x20244df87389013)) (q (w 0xcfc220843f026e 0x1c41d186a50e8e 0x9c44f448098e82 0x1a9412f8539104f) (w 0x1a963a080710746 0x11cc2638a59090d 0x13a42cd49fd93da 0x27f2516c2f91443))) (q (q (w 0x198c1d28749075e 0x206c4ea844506e2 0x199433085e310be 0x1a9439c81010802) (w 0xcfc03888090b3e 0x1a963a083a30e8e 0x3241fe83e5101d 0x19c445b887d0fee)) (q (w 0xcfc1da84690cda 0x27560a682da9013 0xccc29c846504ea 0x1cec19e825f0662) (w 0x1a1a4fec74f0aea 0x1d1c22486879012 0x1d343a0851b0746 0x1a94038873f0e46))))))) (q (q (q (q (q (q (w 0x29b6173886894b3 0x153c543c3030b2d 0x29ac10e8a6d0e7a 0x213a546c4f309d2) (w 0x26cc39c4925924a 0x26ce224874113fa 0x21f439c81010801 0x11ac2c8866d04be)) (q (w 0x117c3848a8d0e76 0x296421789b31126 0x1a9422488090e92 0x146c3a687230e7e) (w 0xe8c3a3833f00e2 0x9d429b45918e82 0xb6c17084d30d4b 0x11aa4d9c25f0886))) (q (q (w 0x5343848a5988a6 0x158c2c0830e951f 0x1994319873d11fe 0x1ea54fc87d0d5e) (w 0x8f405d80b7031a 0xedc368803f153e 0x2a2c3a4807d075e 0xdd433183ad074a)) (q (w 0x3c22189b306e2 0x1c41ee874d1562 0x1cec547866110be 0x21dc338874f0aea) (w 0xcfc2c883c707fa 0x26ce3a083a30e8e 0x1b2424384a11195 0xb8429b84730992)))) (q (q (q (w 0x1d1c3a6825f104e 0x128453748278b3e 0x158c2af86d111fe 0x11bc2bf83af076e) (w 0x1abc43b867108d6 0x232e2cf874d10fa 0xed425185891011 0x26cc41388cb0e92)) (q (w 0x1d3c2ba873b151e 0x146c3a687230e7e 0x198434e881b00e2 0x21f435788770ce2) (w 0xcfc2c883c707fa 0x16263a083a30e8e 0x110c1b8866f0749 0x20d4488466f867e))) (q (q (w 0x2a4a413c4f309d2 0x11d453f867f0c8e 0x1d2436483b51012 0x1cfc337843d104e) (w 0x206c42f851b0e46 0xcfc1e383fd0cc2 0x28e4281466f8e8e 0x1b241da84a308e6)) (q (w 0x10dc3a388270e92 0x1d342c4866f0b3e 0x198434e881b00e2 0xcfc2c883c707fa) (w 0x16263a083a30e8e 0x1624224842b0d0d 0x146c1d187470b22 0x1d34391873f00e2))))) (q (q (q (q (w 0x3ac20a40718e82 0x26a44db83390747 0x110421f813706e2 0x296c350458988ce) (w 0x137c337c5030b23 0x1d1c25183b5123a 0x2a24501874d0e92 0x1d2c2b9874f08ce)) (q (w 0xd2c209468780e2 0x209e13382dc9013 0xd1c209483585c2 0x23fe1da89b69197) (w 0x105442780eb0e92 0xcf41af836506d6 0x26ce09b85750e9e 0x1d3c3f1866d151d))) (q (q (w 0x1d24075884f0302 0xd941b583b5082a 0x291419e858906be 0x119c1eb8441026e) (w 0x291422089b30e76 0x1c4233868707ae 0x1a1e534840e8b13 0x1d2c2ba8a8d0e9d)) (q (w 0xcb453b49b38aee 0x16c434a86ab0faa 0x142c2b281f70392 0x19cc338869d0fee) (w 0x1a56251846913a2 0x1a523eac8630301 0x1c244d98749076a 0x14b4449845f0e8e)))) (q (q (q (w 0x15d43a5874f07ae 0x112439187450aee 0xd941b5884e8a5b 0x28e655280709367) (w 0x17c417c88fd035d 0x7241a185a913de 0x1b2424481f709be 0x147428585030aca)) (q (w 0x280c3a3880f0946 0x15cc3a787230e8a 0x1a743fb8749076a 0x19b433986710fbe) (w 0x119c3a483b508d2 0x186c123828283ef 0x1d2c51c81f68a3b 0x1624296873b0892))) (q (q (w 0xb820fbc74d00e2 0x144a364c3471082 0x1b24207836506d6 0x53449884d3098e) (w 0xcc419989ed08ca 0x119c19e84f31546 0x26cc34346c987ae 0xa0a343c4f309d2)) (q (w 0x91c12f87390546 0x1b24343889291fb 0x202a364c3d708ce 0x103c20e86ef0546) (w 0x24c41b888190672 0x27b42328473029a 0x2aac19883330e8e 0x1d344fe8739067a)))))) (q (q (q (q (q (w 0x1d241da83d708ce 0x1d1c2e887389033 0x14e429e880f08e2 0x19c430d87f711fa) (w 0x3ac23486ef0cf2 0x11242078415083a 0x1d1434a4471876a 0x1d243a383b50e46)) (q (w 0x1a561bb89308ba3 0x224c23883450ba1 0x1b243a488190af6 0x1cec0fb851b07ae) (w 0x119c2c484490a5a 0x14da038c0710e9a 0xb720fbc54f04b2 0x14b60f384718292))) (q (q (w 0x162622180dd07bd 0x110a2e8c33f07f9 0x97c14746c986e2 0x23f6259884e9033) (w 0x11b2038c0710e85 0x116419b49ef88a6 0x190c44e49fd88ba 0x1d2425b884e8c87)) (q (w 0xc7251cc3af076a 0x8f428b4a8d856e 0x125c01a81bc951f 0x9941494a9f8932) (w 0x164c16e4aa3852a 0xc4c14b856a9557 0xf3407d8402955b 0x106c20b8336955f)))) (q (q (q (w 0x2ace03381e8882f 0x27ca55ac44b08d1 0xcda55cc49706be 0x27e255fc4230842) (w 0xc8a527c3c7149e 0x19241b94ac38582 0xfcc1c887da958b 0xdc42188a348fb7)) (q (w 0x16262c4843e946b 0x2b1e2cd84ed066d 0x166a564c2e9061d 0xacc2b54acb860a) (w 0xdd44cf4acd8aaa 0x2b3e2aa8a9a933f 0x24e2568c4671405 0x1c45678893096a))) (q (q (w 0x166c16a84da9273 0x2b4e1ba895b09da 0x1c256ac4670b41 0x15dc39d8ad7959e) (w 0x2b663a585730e9e 0x128425b85030e91 0x2b762aa856895b7 0x1924549837f15b6)) (q (w 0x2abc04580910b5e 0x1cfc19f83a50756 0x22dc49c87470e46 0x19cc34e866d10fa) (w 0x1c44498a3908da 0x1ec4e74aaf8892 0x6140f3807d010a 0x142c07584db043a))))) (q (q (q (q (w 0x2b6c3a4841309be 0x12dc1b0836d06ce 0x28d456e80710942 0x1a74557874108ce) (w 0x19b433985e3116e 0x117c51c846d0cf2 0x2b64224889308b6 0x1cec3a1893908f2)) (q (w 0x1d2c2b9874f0aee 0x167c569493980e2 0x13e423c49cf933e 0x273c557c5a1146b) (w 0xa1c566873895a7 0x1d1c27c849d0342 0x21f41ff833f0a52 0x19b407a8a170c36))) (q (q (w 0x11a437787410cf2 0xd7c211836b0836 0x2b5c22488931472 0x15dc3a7873b1272) (w 0x1d2c03887430ae6 0x24e62d786488e77 0x261256bc25d0529 0xacc2b64ad9875e)) (q (w 0x2b7612882da95b7 0x101c19e4adf85f6 0x11dc27c835f1572 0xd8420744079006) (w 0x152c56d4ae1867a 0xf5c2338ae095b7 0x12d454e84aa95c3 0x2a761ee853a8957)))) (q (q (q (w 0x165a571c40b13ed 0x3cc0c04ae589be 0xe5c1c6843e95cf 0x2bae22d865e95d3) (w 0xf5c2338ae9082d 0x2bb612f82da95d3 0x1c41eb841b0679 0xed45494aef8e76)) (q (w 0x19fc27986470e92 0x121c239847509aa 0xff4330885f1036 0xdd45398747067e) (w 0x102c54583c706f2 0xdac1bcc51b067a 0x1d0439d87430942 0x108c50c440b95de))) (q (q (w 0xeec3214647867a 0x2ad41be85831526 0x1a74338866308d2 0xff4330887710be) (w 0x1d141da8647078e 0x1d1c19f87430e7e 0x1cec038840b080e 0x29f21ddcaef0e82)) (q (w 0x10041e3833d0846 0x96429c433d87fa 0x152c55646438a96 0x1b4410e8a6f0e7a) (w 0x11bc1d783b70a32 0x199443b86330ce2 0xeec3a484f3067a 0x1c42038747067e))))))))) (q (q (q (q (q (q (q (q (w 0x2bbc3a0873b0e86 0x2ad4064433d8816 0xcf619e874e8777 0x324324832d1525) (w 0x3bc45b887d1506 0x3be2348a090cda 0x3bc205c4491499 0x15ac2038747067e)) (q (w 0x108c1b58a390dde 0x1cfc577874115c6 0x151c3a1851b0e46 0x3be39d833d00e2) (w 0xcf620b8ae915d5 0x2a4c1fe83cb1575 0x138445b887d0cb2 0x11a450489d10cda))) (q (q (w 0xcfc1da87230e7e 0x146c27f84ab0e8e 0x2b843a084a10e9e 0x138615f856c880f) (w 0x1d0425084b706f1 0x21641dd437995c2 0x1a6435088b710fa 0x1d1c2c1833f0a06)) (q (w 0x1d2425583b5080e 0x1284570874106f2 0x1d3c28d87230e7e 0xf2c49c837286f3) (w 0xff4029801b065a 0x21f43ec83ab0192 0x11a4504866d116e 0x152c2b443bb876a)))) (q (q (q (w 0x3bc3a18379080f 0x165a1bcc0710e76 0x274426f84ab84da 0x12842b68743076a) (w 0x1cec07785470ad2 0x2b8a323c07106f2 0x3bc2a38569096e 0x196603883790e76)) (q (w 0x224c19b84ef0cbd 0x19643a446a187aa 0x151c2b6840b0c8e 0x1c439d80ef06f2) (w 0x3be12f89e880e3 0xde623a86350b51 0x24f2205c4eb066d 0xcda323c3330aa6))) (q (q (w 0x1b0a32cc89314a2 0x1422361c1830276 0x27f422146d192ae 0x26cc4a884248ddf) (w 0x3ac0c2472389d2 0x7d402488f28e77 0x1ac6358846a83eb 0x1d1611782330b61)) (q (w 0x612291c5230505 0x63418f47478202 0x1d3e1c589368e93 0xc7a49cc4a10939) (w 0x5444e1493d8576 0xf6c08684109413 0xf740a784469433 0x29461ea85349473))))) (q (q (q (q (w 0x29f62d480cb0b45 0x13a44d98951066d 0x2a2e13182e092a3 0x11ba549c63f0d51) (w 0x13bc48e49eb93d6 0x2ad64ab850a955b 0x21ba55dc3bd12aa 0x15542b64ae18a7e)) (q (w 0x2ba6079897c95c7 0x165a575c54f0b31 0x37c1ef4aef8a9e 0x16542b3851295e3) (w 0x87418e4af389de 0xef4368895495eb 0x2be613a856a95ef 0x14da57dcab508dd))) (q (q (w 0x11cc2444afd88ee 0xe3e1c7807895ff 0x3a503c477140d 0xb72580c03101b2) (w 0x79426c4b0383ce 0x2c1e0f082dc960b 0x276a584c1d5040d 0x114c43449db88a6)) (q (w 0xaa43b14b0b85e2 0x2c3e33c846c961b 0x1372588c1e305c1 0x15d43a84b1388ee) (w 0x25c0f28216962b 0x2aa61548aa8962f 0x16ba58cc7ed040d 0x16a258dc13f0282)))) (q (q (q (w 0x86a58ec21f044a 0xefc4624b1f89a6 0x87c112819e918b 0x2c8e13382e09643) (w 0x14d2592c14d05b9 0x862593c3f507da 0x78c16e4b298132 0x2cb623c84dc9657)) (q (w 0x1662597c477164d 0x37421f4b3184ce 0x3d44644b338886 0x2cd612c82d89193) (w 0x29da59bc8b90751 0x98c16d4a779526 0x2ce6180831e9527 0x231e11584a3118d))) (q (q (w 0x19c42be87f7101d 0x15f6251846913a2 0xcda4e8c4f114e1 0x2cbc55c8a7186d6) (w 0x2a7259dc47709f2 0x14da59ec00f1082 0xb6259fc2590a96 0x11aa5a0c2dd01b6)) (q (w 0x15d42a24b438cda 0x183e30786a9049e 0x15cc3b6825f0f5d 0x107c37d46a98aea) (w 0x11025a2c29b112e 0x6841044b479126 0x104a5a5c8891693 0x20725a6c40f1602)))))) (q (q (q (q (q (w 0x125c24f84a10342 0x18263048208969f 0x11025a8c3890789 0x21c25a9c33707e6) (w 0xa2c1704b558536 0x10441af835096af 0x2d661ec8351882a 0x27b25adc3d70a75)) (q (w 0x7b44794b5d87ae 0x2d4e4b88b5296bf 0x1daa5b0c1b70525 0x2d8e17182e905b6) (w 0xc425b2c1bd093d 0x2d143ac4b6785ce 0x2da60d48208968b 0xcda5b5c45f0e25))) (q (q (w 0x8b436a4b6d868a 0x289e1158a2696df 0x104a3f6c7ed0409 0xa025b8c36b06c2) (w 0x25ba5b9c62910da 0xe5c26d496f899a 0x127a5bac3750886 0x2d4a5bbc02d005e)) (q (w 0x2d4e20a8411068a 0x284c1ef83ef0885 0x75c0ed88f296f3 0x2df61f783de96f7) (w 0x2d1a5bfc1a90f55 0x2d1a5c0c33707aa 0x28ee19984571476 0x26325c1c4b10931)))) (q (q (q (w 0x239c205498d875e 0x994538856a8817 0x28162768a0491cf 0x239a538c2650ad5) (w 0x2c9c2a38537140a 0x28162a385371362 0x2e1626b838d09b9 0x142a5c3c33f0755)) (q (w 0xee42854b89876a 0x19be1da866e9717 0x11ba5bfcb7f0eb1 0x236259bc3b5166e) (w 0x4044b44b8d8456 0x2e4608083fe971f 0x29c45c9c36b0975 0x4f438d4a718a6e))) (q (q (w 0x4f438a4b958ee6 0x2e5e5ca866f0eda 0x1db45ccc5750f65 0x19bc5c788c29737) (w 0x2e3e2508b971736 0x2e3c3af866f0eb1 0x99c12c826902f2 0x2ae426f839b0942)) (q (w 0x10e42158a7313a2 0x280c27c8405086e 0x14d41e38a050906 0x239a202ca710a6e) (w 0x2c9c20284f30cce 0x4044be44058a6e 0x14dc20289b091cf 0x26c61eb8534880b))))) (q (q (q (q (w 0xeb24e8c3b50751 0x135a538c7bf067e 0x121a55ccb8509e2 0x21f43ef83fd0a4a) (w 0x79410d4525867e 0x16b42fd4b8589f6 0x1b9411b8786971f 0x84c0308a3e972f)) (q (w 0xb745a08a3f842e 0x2e7e1388536973b 0x158a5d0c4f70425 0x11dc24f46b18d62) (w 0x1e0c19f877c9747 0x2e9e23b8498974b 0x127a5d4c26d05b1 0x22e42374bab8672))) (q (q (w 0x2ea61328ba8975b 0x14525d7c8b70751 0xf6c1a84bb189d2 0x2ed60da82949767) (w 0x12725dbc3b708dd 0x151c2cb4bb989f2 0x2ef619f875c9777 0x207a5dfc2f5063d)) (q (w 0x13ec3494bc184b2 0xbd45d4831e8d27 0x2f160f184dc9787 0x2f1e20889df0221) (w 0x2f265bb81b90431 0x862186cb730619 0x167c5b9c02b0062 0x2f2e149828f108a)))) (q (q (q (w 0x15b25e6c8930b35 0x2f3e2b58b939726 0x2f461bb814b0885 0x9d44c8806705b5) (w 0x128c2824bd384d6 0xe925ebc22b17ab 0x2c925ecc3fd1116 0xbe418e4b2585fe)) (q (w 0xc44490850897b7 0x19e433986330d3a 0x13d4491492188de 0x12c427a85149247) (w 0x2f7e279851697bb 0x54a5f0c4f314d5 0x15545604be380d2 0x2f9627485969583))) (q (q (w 0x1fba5f3c3c1066d 0xbf45f247ef843a 0x2fae0a6844097d3 0x200a5f6c3070b31) (w 0x2d4a5f7c36b06be 0x21841044b5388ce 0x14dc12a840490c3 0x2fce23b8a0497e3)) (q (w 0x12fa5fac4490b35 0xd844e34bf786ce 0x13ec2d04bf9881e 0x864031821297f7) (w 0x2ffe1cd807897fb 0x5d40bd859b00b6 0x15ac1fa840a80b7 0x784422440b8ade))))))) (q (q (q (q (q (q (w 0x1102600c2db05ba 0xbdc18f4c038892 0x78c4c84c058582 0x3026276859a980f) (w 0xcda605c3b50ebd 0x39409a45578aae 0x2176173885c981b 0x303e55f82bf1819)) (q (w 0x30461988335084d 0x219a02fc05f071d 0x13cc333438f88ce 0x219e27d88ac8ccf) (w 0x1a0a456c18b1809 0x148430746838a9a 0x2ec62798bb08c1f 0x2d125dac10f1769))) (q (q (w 0x2c08b4b458612 0x116c4e74115822a 0x273e27c8a06822f 0xeaa503c45b15a5) (w 0x2b4e19f83b7010e 0x54a52bc02b14ad 0x233a602c0090016 0x11dc4e448cf89fa)) (q (w 0x8c0d749c99006 0x304e181831c8047 0x1b3260ac3b70dd1 0xabc18e4c17876e) (w 0x1f40d082189833 0x307619f87c49837 0x307e27b81b711c1 0x308624c84e5097d)))) (q (q (q (w 0x1f42611c3391199 0x7a2612c7c50946 0x30a626a8c2780d6 0x309c5394c2b89ae) (w 0x124c29b4c279166 0x30be1dc86dc985b 0x1f32618c1b71709 0x2e72619c7c10946)) (q (w 0x9c45f44c3583c6 0x30de06a811097d3 0x2e7a61cc0d505b5 0xee43724c3b84be) (w 0x30fe0a68b2a987b 0x2e72312c5e90c49 0x277a620c1e309f6 0x4e42d74c4387ae))) (q (q (w 0x3c42d74c458276 0x311e0a6844281e3 0x3a624c47909ad 0x31364728c4b9066) (w 0x313e27b823b042d 0x86a628c25105c1 0x28d426d4c538132 0x97c16c4a3589b2)) (q (w 0x315e06a82e098ab 0x97c40c80310521 0x316e128829098b3 0xd7c49b4c5d8062) (w 0x10a249bc411082a 0xef44064c5f86be 0x154c1f9856c98c3 0x318e0da821a8aa7))))) (q (q (q (q (w 0x1372632c25d05b1 0x79c0074c6789f6 0x31ae086829098d3 0x300a636c1b7051d) (w 0xebc1d54c03878e 0x31c60a78a3e98df 0x2072064c33f0191 0xa0a40ec2a301ee)) (q (w 0xbf416d4c738496 0xd3e233834e98eb 0x1ae033806b1261 0xa425e4c59f1791) (w 0x13bc1e24c7784da 0xa3a277c5150a32 0x15545f24c7984a6 0x31f6279890898f7))) (q (q (w 0x15aa63dc30318f5 0xefc19b4c7f8a8e 0x2a7e27a8a9e9903 0x165a641c2f905b1) (w 0x3cc37c4c8585f2 0x6a42da4c878202 0x1bcc07a876a8b6b 0x1bc407a87569913)) (q (w 0x3cc37e4c87990e 0x22ac1034c8b8352 0x3236181831e9157 0x1f0a647c1a911bd) (w 0x1102648c7630352 0x119c1eb8971126e 0xd841b5838e9927 0xd741b2838e86c3)))) (q (q (q (w 0xe3c2478bf886cb 0xd8419b874f0d7a 0x119c22089711262 0x254409448f87ae) (w 0x8a418846bd93ce 0xeb264ac77f0dba 0x326619f8c97812a 0x2d7a64dc1010509)) (q (w 0x3276104820500a2 0x27e264fc13d15cd 0x1c544c08ca18fca 0x60a651c137029a) (w 0x8ac1884ca5812a 0x32a604a8208994f 0xc3a655c37509b1 0x9241434cad8536))) (q (q (w 0xe6c2784caf818a 0x32ce15b828e9963 0x15dc3d9854f0f5d 0x32de3b68cb58aea) (w 0x9d45e98c39001d 0x9c414782910062 0x32ee65b8cb984d6 0x61265ec09511bd)) (q (w 0x15dc3d74cbf812a 0x75416c8cb69983 0x6142ef8605040e 0x119c3cd8101012a) (w 0x32ec3ac874304d6 0x9d4138831d043a 0x119c651879a996f 0x1dfc3ac854f0f66)))))) (q (q (q (q (q (w 0x1db4135827505b6 0x32ec65b8897196a 0x2545c687ac9947 0x15cc3d9842f1512) (w 0xb6c65b877f0e86 0x328c3d7826b04ea 0x1db465b8cbb112e 0x15cc3d74b8d996a)) (q (w 0x152c65ac7b31947 0x23625c6cb8d0aaa 0x1e6a661c2290106 0x2e34662c4670202) (w 0x1aaa5c6ccbb0eb2 0x117c2cc46118c22 0x32ee3d387130d57 0x1f5e49687d70f09))) (q (q (w 0xc82120c2410171 0x13ec5594321846e 0x135626a84db022e 0x2a3a26dc25f0a71) (w 0x18fa496c4f309d2 0xaa41874a8f8896 0x18bc34e8b889567 0x331e0f18b249713)) (q (w 0xde62bb82e506f1 0x3326227844b0c81 0x20c440c8bd31601 0x20c661d89a112ea) (w 0xa4a547c44f151d 0x3082665c1bb020e 0x5440074ccd836e 0x334612b82da999f)))) (q (q (q (w 0x81a669c2a10b61 0x5140074cd5812a 0x14242c1846c828b 0x18c442c862f0d3a) (w 0x33660d48ca899af 0x77a450c1e71141 0x4ba000c1b30002 0x8c2444cdb820e)) (q (w 0x139a011c4a313f6 0x296c34444e7870a 0x8bc2d485f10046 0x237266ec2330456) (w 0x114c38948dd812e 0x33861ee853899bf 0x15aa671c1410b45 0x15d43b54ce58962))) (q (q (w 0x33a609e871299cf 0x2e2a655c4eb1955 0x6841434b8b846a 0x33b603e821899d7) (w 0x262a677c4f70b41 0x2d52678c3010576 0x2d563ab86f9190e 0xcda679c0fd0b45)) (q (w 0xefc1e08abf0cba 0x994457465d930a 0xc1c3d3498584ce 0x33de2a78be499eb) (w 0x142423684df17e9 0x18bc318869d10b2 0x16641cb8abe97eb 0x33e62a3856d1776))))) (q (q (q (q (w 0x1e6a47ac53d11e9 0x117c5754cfb877a 0x339c3d38cfd860e 0x2bf657e879e99ff) (w 0x1a741da85030946 0x1e94447830f0c5e 0x216454b45038efa 0x1e6c681c6311a03)) (q (w 0x28442e4d058622 0xc4431585d502ca 0x112454440a185ce 0x1f8c0c180a11a0f) (w 0xb9c3cd83110c52 0x1b6c10e876b027a 0xb9c68240a18476 0x1c4c10e80a10f42))) (q (q (w 0x339c3d3877d19fe 0x11dc25d40a18ed6 0xafc63f856d06d6 0x165426f85031162) (w 0x1c4c1738ce70f4e 0x140e3d0877d0ed6 0x22c6673854f0f4d 0x592682c3b510b9)) (q (w 0x175c2d181830092 0x19e407c80fd0bc6 0x16a41da846d0faa 0x1e346828233045e) (w 0x4f4173872b0f3a 0x29ac44940498eae 0x342e21585389a13 0x13dc2748d091511)))) (q (q (q (w 0x122684cce70f4e 0x1e8445885030892 0x1c4c3be879b1a12 0x1f8c0c140498ed6) (w 0x28467f80488a07 0x1ae416286ba8093 0x14f42a387a50c46 0x602050c6f90eae)) (q (w 0x250a458c7e3059a 0x250e0c085dd058a 0x18a46564d098592 0x4f4686cae70fc6) (w 0x1be467f871305ce 0x1df43ab876b0092 0x33fe1838aea8093 0x1e8a687c8b10c51))) (q (q (w 0x13a45ee4d118aee 0x3456688876a9a27 0x33d45754d178092 0x33d66888aeb8f4e) (w 0x5940b183e901c1 0x17142fd81dd03de 0x3f402885a30b5a 0xb444cc818301f2)) (q (w 0x175467a8713027a 0x18a431587e30c3e 0x1d5c395878d0622 0x87408d877d03fe) (w 0x339c5754051848e 0x13ec10a40e19a2a 0xb4403e81a103aa 0x21b430f81831086)))))))) (q (q (q (q (q (q (q (w 0x223c18786290fc6 0x4f43be87570f4a 0x58c2a38b3082c7 0x1e9c07087131a22) (w 0x339c68b8051048e 0xb8c48a40518ed6 0x339c3d38d1700a2 0x92c02487a280a3)) (q (w 0x1263ab876b048e 0x321c3d380a10b31 0xb8c3ab86f90536 0x124028877d16aa) (w 0x1dac688876b19ce 0x3e407e8b8e80a3 0x7bc026899903ba 0x187c2ea82d102ca))) (q (q (w 0x4f4314862b0fc6 0x15b422d8abe809b 0xa5c4478d110a8e 0x1c4c026877d061e) (w 0x1d5c395878d08be 0x2daa026c44903fe 0x1363be804d05ce 0x117c38982e710e1)) (q (w 0x13437c8c870536 0x1d5c3b5804900a2 0x1263be8ce70f4e 0x2892026c5470b31) (w 0xed44054051827a 0x178c64f8b6a8143 0x1d5c37c846b0cf2 0x2f32070c79b0892)))) (q (q (q (w 0x153c688416394d6 0x1e9c02483030b32 0x1420eec76b19ce 0x33c433c87130bc6) (w 0xef422480e108da 0x1b6c11c87a10f36 0x178c51241ef846e 0x171623682158cf2)) (q (w 0xc0c2eac2bb0639 0x1240ee81ef01c2 0x1263b58ce70f4e 0x227c63f836b1125) (w 0x2f7427a840a81c3 0x7763cf87a11186 0x7be3b585750f4d 0x2a7a30fc4750919))) (q (q (w 0x18ae23b8c270a22 0xa02575c27f0309 0x12225aac2a10346 0x1a042d48475039a) (w 0x22404785af0b46 0x2dae0d482050416 0x33ca5c7c13f19c5 0x11d42444c9f81f2)) (q (w 0x339e15e831e99c7 0xb2c5b5821f0409 0x21b43ef88430492 0xc3c2bb8629100e) (w 0x1e343d2888f0352 0x1d5c3be872b0f3a 0x1d0404a884896d7 0x212616682cb0092))))) (q (q (q (q (w 0x1243a087570352 0x12dc4fb4cf38ed6 0x8ac3d084e91762 0x13b44fb4cf5843a) (w 0x1be468bc423157e 0xc3414b829b113e 0x15dc3d18cf319ea 0x1d5c3b581a916d6)) (q (w 0x1df40f780490e82 0x210c424876a861b 0xc3c314886d0eae 0x21263be888f0f4a) (w 0x139419b854d14a1 0x267c4248a518342 0x15dc3d184f908ee 0xc343cf81ef0ed6))) (q (q (w 0x15dc5f987a29093 0x1dac186879f1092 0xf9c2a2430d83de 0x2f5c49d88429093) (w 0x1854421493b8352 0x13e423b84e50342 0xcdc115893b0f3e 0x137c27484ed0f42)) (q (w 0x117c2cc859b0a9a 0x15dc16282c70f46 0x1243a087570f4a 0xb9c38982e303de) (w 0x18563be876b061a 0x15dc65d85470f45 0xc3417182e70c2a 0x7bc2bd876b0efa)))) (q (q (q (w 0x13d44bc8922861b 0x210e28287a08c2b 0x145c53586831901 0x1b6c27484f31277) (w 0x87411182210f42 0x13a427988e096d7 0x2344a382270f42 0x81400d821d16d6)) (q (w 0x1cac3ce878d0416 0x21fa65dc1a90906 0x122424584750042 0x1e841818cf68043) (w 0x32ec142487f8946 0x1ab430185a50352 0x251a356c7a30f4a 0x8140468b6b011e))) (q (q (w 0x1cac3ce878d0416 0x61a4a3c7a50542 0x19fc1a185ad011a 0x16dc244848b08ea) (w 0x251c30186071266 0x9240d4872b0f1a 0xb2c356827d059a 0xc342bb87a310fe)) (q (w 0x1dac024874103de 0xa021a1c7570f4a 0x1d5c0d485a58b4a 0x1e8c43f80490e82) (w 0xc343d2876b0aee 0xb4233fc34303de 0x186c2dc828702fa 0x1a0423a84890d16)))))) (q (q (q (q (q (w 0x82c1028b6b19a6 0x6a43d1872b0f3a 0x32bc0a080208d5b 0x16cc49982d1050e) (w 0x1ab430086030c42 0x860d4872b0f1a 0xa1a356c21d0411 0x1224345861b193e)) (q (w 0x334c2d4868108ea 0xa8401081db03ae 0x6a443f83430cfe 0x1d5c395879d0f1a) (w 0xc340f780490e82 0x1dac2bb87a30f4a 0x11dc1238a788043 0x15dc3d181ef0f3e))) (q (q (w 0x2543a043438ed6 0x61c64f85a88cff 0x89c4e886550bc6 0x2c4c48483710f42) (w 0x2dac0ea81db059e 0x1e743c682090416 0x11dc27c879b0e56 0x7f20edc5770f46)) (q (w 0x166c0bb84df00de 0xc1422f818b16d6 0x4f45c787130b52 0x1e743c682d1026e) (w 0x321c07c8b7b0e56 0x16cc5aa828701fa 0x180430188070c42 0x1e743c6834303b6)))) (q (q (q (w 0x7bc3a087570e56 0x1e7c186867f0f4a 0x1dac2bb87a30042 0x11dc4cf8a510092) (w 0x1e8c010879f09f2 0x860f7876b0aee 0x1be04780890b59 0x1f7c26f86991375)) (q (w 0x12841b5848913ee 0x6a415e889f18fe 0x28145f984730f3e 0x31ec3d085770f46) (w 0x1d043ab876b0042 0xc343cd81ef0092 0x7cc0eb82048043 0x146c43f8ce282ef))) (q (q (w 0xcdc2a6859883af 0x288442141db9126 0x1c4c403845f0d32 0x7cc0fd82eb02ee) (w 0x6c2d6417785c6 0x82c143808d01f2 0x75c34588890c36 0xa84669819f0d02)) (q (w 0x6a443f81770b4a 0x1d5c395879d0f1a 0x13940ed401b8f46 0x267c33f884b0342) (w 0x6c3cf84f908ee 0xc340f780490e82 0x8416382c505c6 0x6e3b585770f46))))) (q (q (q (q (w 0x1e9415e80e10099 0xb8c2bb87a30036 0x7bc3b5830d0042 0x862748bde8037) (w 0x2f9a024c839040d 0x2d2414940e1877e 0x215431480eb100e 0x9544f441778622)) (q (w 0x2ff45b9884483af 0x76e0db8b61051e 0x12aa0fec09502ed 0x9c425542eb8a9e) (w 0x9542a78d0a861b 0x12bc5448d110687 0x2f2a255c01b0ed6 0x12ac3d045a597fa))) (q (q (w 0xacc00d44ab83de 0x210e23b8d108c03 0x8a425c103001d 0xb942f283790be6) (w 0x18cc1898311054e 0x20fc28587df0d46 0x1dac395879d076a 0x8e251801b04f6)) (q (w 0x337423a87450d01 0x1e7c0118577076a 0x9ec3b5872b0f3a 0x3332011c7a50036) (w 0x1e6c3b580231086 0x1df427f801b0e82 0xdac52f40238956 0xde644f8c7f009a)))) (q (q (q (w 0x180427f8555179d 0x12d444985989087 0x2b342aa826710ff 0x6c300884318da) (w 0x210e1b5856c8c03 0x251e56685551725 0x1d0425586010045 0xbac3d1402383de)) (q (w 0xbae3b584e90aee 0x9c413689d90b31 0x1e8441b863110b2 0xbae3cd829705d6) (w 0x224c07580430261 0x1be431487e31332 0x9cc55483110e26 0x153c2cb82e3060e))) (q (q (w 0x2422098c4490ed6 0x87409884791852 0x1e6c54488e1047e 0x1df417587a503fe) (w 0x8c0f7872309d2 0xbae23b8a7a8263 0x3442255c3c11245 0x7bc00d876b05d6)) (q (w 0x2e2418841318262 0x1df4115879b05c6 0x1c4a300c4a30046 0x166c224845f1a0a) (w 0xb1c66a49bb8f36 0x18cc4448a518622 0x26ec26f8bd70d46 0x1e7c3b5822b0c02))))))) (q (q (q (q (q (q (w 0x1df40f787a10f4a 0x122a098c1310046 0xbac00d46018342 0x7bc3b581311a22) (w 0x12cc1e085188263 0xb8c22488688783 0x34442748bbb0cbe 0xefc32c49bb8ed6)) (q (w 0x8a40108a6b0db6 0x1e6c27489bb043a 0x112426f865e8cb3 0x31fc25088690a0a) (w 0x15dc3d182b31377 0x18bc34e87a10036 0x1e6c3b582e30622 0x8c32c87a10456))) (q (q (w 0x2d26098877d03de 0x15dc34e89bb0f45 0x34424ddc3110c5e 0xb9c3898b5586f2) (w 0x1e6c3b582b31376 0x19643d0822b0036 0x1df40f781311692 0x108c2b740238046)) (q (w 0x2942098c2b9096a 0x142c40386a30c66 0x1e7c3d284a3107e 0x13ec3a0822b09f2) (w 0x196627987a1076a 0x6c3b582b31375 0xc4c14b8b549377 0xb8c1738bf50e26)))) (q (q (q (w 0x8ac1da86591376 0x13ec27987410f42 0x7bc3be879b0ed6 0x9b414740238046) (w 0x3ac149465984ce 0x29460c289bb8342 0x1f72205c40b0a29 0xc3a28ac78b0452)) (q (w 0x1e2c3b28b49853a 0x2dae114886896ab 0x93a5b9c29d0e15 0x2143a346978d2e) (w 0x78c17d82dc96f7 0x2e4e25086b29713 0x2f2e3f1866d176d 0x5345c44bd78e8e))) (q (q (w 0x2ffe5ff817897cf 0x652614c9930e8d 0x8a44824caf97ce 0xc444168206920b) (w 0x19e43198889105b 0x8a404183b708de 0x2545eb4cbb8ea6 0x33340a68cba999b)) (q (w 0x65465780711977 0x204e409846e995f 0x614669c0eb18b5 0x7540d0820299bb) (w 0x4dc07582dd0526 0xc440c1818505c6 0x338e31988890bc6 0x31325e5cbcb19b9))))) (q (q (q (q (w 0x254038821703c2 0x16925e5cbcb00fa 0x30542374cdd836a 0x31340f0847099e7) (w 0x1f442a447185f6 0x2f2c238823e99eb 0x2f2e2b9878688e3 0x11c60ca8471195d)) (q (w 0x158c187858b08d5 0x1fdc314866d0b17 0x162a682c5dd0fc6 0x21b442c86290d5e) (w 0x306c64d458b8c32 0x2b841274c1b8e8e 0xb6c00382e30c1a 0x13c00e82470196))) (q (q (w 0x27e464d8283026e 0x34142c581010e8e 0x1b6416186d3053a 0x342e36b86e90d9e) (w 0x2b7a688c2fb05b5 0x342c0ca8d19829a 0x1c2238c4710dce 0x1f8c52a4be797ce)) (q (w 0x874189862911da 0x342c3734d1b852e 0x5346284caf995e 0x11c41588cae98a3) (w 0x11ac0ae830e88e3 0x16dc42c862913f2 0x1d82657c61910da 0x9645884d0b8ae6)))) (q (q (q (w 0x3fc07d81f49a3b 0x4dc0c1818102ca 0x175c2b987611a3a 0x2c2c23586790bc6) (w 0x1d54385845305e2 0xa74153875b0e4a 0x3474570876082cb 0x1a4a0fac70b05e2)) (q (w 0x326c03e85d78342 0x162c68281f50e8e 0x34144ed870b14aa 0x14643e5416582ca) (w 0xc4c2508501043a 0xebc3fb86290aca 0x6044db85dd0fc6 0x10041d0846e83eb))) (q (q (w 0x1f8c43e88590e8e 0xb8c5aa86290c62 0x91c0fa813705b6 0xa740808caf0506) (w 0x5960b287650e42 0x178c3a3807d1219 0x2c2c235821d0cf2 0x1c7c3e884530ec6)) (q (w 0x2436238818902ca 0x2e942b989f10f0d 0x21f45c88401078e 0x114c080846b0cda) (w 0xfec3c5870f0ea6 0x3ec09d85ac94ab 0x34760c2818301fe 0x19e40cf85e3012a)))))) (q (q (q (q (q (w 0x2c2c2358225043e 0x1c943aa870b08a6 0x173c0a14d1f8eb6 0x22406585cf8b4e) (w 0x6043888707034e 0x276c64d8283030a 0xa740808d050b16 0x25446c4d1f9a3e)) (q (w 0x69c2d68b211a43 0x7d464d813b0272 0x1c8414e8101195e 0x1e643de87650e6e) (w 0x1ba0d3c2c31a3e 0x178c3a389f90272 0x2c2c23586791642 0x2543a34caf88a6))) (q (q (w 0x1c7c65787629a47 0x1e5c3dd87350fa2 0x29544868071034e 0x2c42486c4710312) (w 0x5446264d2584a2 0x20e41054c4d9a4a 0x754693c1851a4b 0xa4417081a101d6)) (q (w 0x41c6344d29851e 0x944634c29105c2 0x31640074d2b91ca 0xecc45d4d2d82a2) (w 0x34a245dc33b138a 0x34be038809504a2 0xa4c16b81bb1659 0x3c62c81070522)))) (q (q (q (w 0x239469581510876 0x34ae2b987cc965b 0x2432698c25f1795 0x346c60d490d965a) (w 0xb0c68f870b0e12 0xa5c4ed8d050b16 0xac452a458b8562 0x4dc476458b8b16)) (q (w 0x1e2c14b810103ea 0x7d4158876483eb 0x276c38f41f58b16 0xa5c0fa87890fa2) (w 0x7d62388189121a 0x21f429c83c71721 0x21bc3d786290a7a 0xb6c1718ae1061e))) (q (q (w 0xbbc11888f288e3 0x2e441878313019a 0x16dc4d3862913f2 0x1864436807f0102) (w 0x11c4123828311ce 0x4043c7872d0f52 0x225c0a687b10f66 0x344203fc77f0eb2)) (q (w 0x1f940c140818d52 0x1fc0a680808463 0x6540fa86dd0f66 0x18342b9824e80ff) (w 0x13c00e8139000e 0x1d1c4fc8c9b0506 0x260431487e310da 0xb0c3ac88970202))))) (q (q (q (q (w 0x1dfc38a878f0e5a 0x239463440078f66 0xac43d986a90103 0xa440838cce85df) (w 0x1ecc354847191ca 0x1c177c2ef0562 0x1fe0fa807f0312 0xf3c0a185d30cb5)) (q (w 0xedc36940cd819a 0xc94194840283eb 0x174e0f180708b17 0x684100821900e1) (w 0x1a5a100c21d00fa 0x23e234bc19b0196 0x78c03889610452 0x174a384c1d50da6))) (q (q (w 0x1c243a3890d812a 0x78c114807092c3 0x2c842e94ae18dbe 0x227432b83cf000a) (w 0x113c2258355151e 0x11ac5c8840108de 0xc4457081010b16 0x1f8c43b86290cda)) (q (w 0x15cc38489610bba 0x1617082db05c6 0x10842e9c3df0889 0x95c0bc856d00be) (w 0xbec072825904d6 0x1fc0c4800507f6 0x22044fc4005829a 0xafc002405f8202)))) (q (w 0x1894179400580fe 0x30540428c2885e7 0x143b281890dd2 0x20c42a40059a32) (w 0x13ac33787c68c4b 0x2afc2b98a3509be 0x1c262b6856b0942 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6044886001461046055642087851098151),(2,2810217880884860237293549267878609263992168513),(3,623996740285039763058804392023),(13,117660227911766),(16,139104395854000),(17,117660630597718),(36,1292559484488859662),(38,1139547611231649980),(40,157234122432529),(45,76472675504782428916056208),(47,391843957598208026),(53,133605092581515),(55,14942159963120948363279),(56,1425454),(63,5111781310319020875172311242842199),(64,6899911046516069056665),(80,544997684231807032),(89,6494024117452704669832),(100,6937411062853300199169060640407586),(102,34457485285851971472023562),(112,132505379938449),(119,8966153550553824026798),(120,123615100178949695544115210),(138,117659959230615),(139,139103389196475),(152,1121523314298642585),(162,842259452384067718),(177,9335137999664952344752),(178,343044174283866260906695801691444842520641),(187,55617339503370884081901582),(191,463918592119980049),(207,1819509227992186914),(211,41875509543755105667484650168803401775),(215,10846928735012546469894),(216,10847144907794660253702),(217,10847144912192706764806),(227,7302553858654636807934968194465862),(235,1094501165637755054),(237,8781690611767021273263),(238,75263528306233309789995094),(239,1342104577746755594),(247,138552827920470),(250,819734303528853558),(251,139104530219195),(254,6789226013595078623279),(256,130845172359183),(266,23689642001),(280,21542158350),(288,594274090083935931278956806284),(294,34458075451054093767082002),(295,1378164162030886930),(342,297135834677153674679864803352),(373,139104530260151),(375,1135009922716737632),(377,307039355139028683867243692060),(390,16980476089),(400,869298093920878737),(407,14794739153262386675778),(414,1139547611231625431),(417,1139544311354597559),(423,122608969900166),(424,8486502191235264069766),(432,133606300901577),(433,14905428604010761609222),(434,133605092892873),(441,181424519471114),(444,9335174031207529119901),(451,1540295401709166614),(455,133605160050886),(457,138554573168849),(465,999917328870719511),(477,282284484690553545250010841122),(480,8892402627246401388689),(487,1522279351851835410),(514,1121530463943147702),(515,136905507012824),(517,9187564047075007463600),(523,136903762043084),(524,119311441690777),(568,6899911046516069064857),(570,23757471843),(573,4316799350066922192914),(583,133606300901530),(597,1085497268072161425),(598,13282160193960348811304),(599,1974494),(606,1139516821147566234),(618,9335115475067665465499),(621,1099011913835569335),(624,136905573990553),(625,122060556353741),(626,1071983720075436198),(627,307042076661126502511570075692),(631,76473450493253091390259344),(641,27716173838),(650,91283197404676953634848785),(654,1950157048700657686),(657,93696068076206599713513494),(658,1860049875002777687),(662,103366643654795),(672,1693419988063002680),(673,869297544366366874),(674,1675407238955417684),(681,1139547609755197624),(683,136905641001160),(700,224308694499386),(702,37783396483986388673069136),(708,8929224051753341321418),(709,188022327369750),(712,24763965520),(721,14351864145614343323654),(722,71939314343690258917744806),(723,14647012050793696149510),(724,1747451633954258978),(725,282280554242609088729612304402),(726,14942159955973048975366),(727,15089733908562725388294),(728,1842027226129039394),(729,3449143),(730,31435871654542306642878486),(731,3514655),(732,3547451),(733,11179569179659203969038),(735,3350793),(736,3481873),(737,3514641),(738,436899746758737937),(739,3449113),(740,3514649),(741,3547417),(742,3186971),(743,163425615864559321056148537350),(744,188023401275474),(745,73148129617964379319517330),(746,106115489988761),(747,102816082411559),(748,3023135),(752,1121530462063755417),(753,3547423),(754,1769969632091111458),(755,1787984030600593442),(756,1805998429110075426),(757,14499591248083033849922),(758,217711624732730),(759,8228094636420488282251),(760,3186983),(763,3186987),(766,219910647988282),(767,157233853964302),(768,1612380482799722566),(770,3481903),(772,34155991687194967395319822),(773,3186995),(775,1819518576525467666),(776,3055923),(777,2892087),(778,1085497268072161446),(781,3547447),(783,13209463093723203682342),(784,3416379),(785,1693419988129865753),(786,2398346971951317303313),(787,1544791853705740358),(789,73451135912666031086510254),(793,3547457),(794,3187043),(795,2028448957264014187361744988487686),(796,222109671243834),(797,307039356319737415769300418588),(798,3285347),(799,14942313105852063088706),(800,15052993570294320398402),(801,136905506832571),(803,9335174029561080512725),(805,3318109),(806,1085498367918546993),(808,43985431379982),(809,3514703),(811,3187027),(812,12685074598),(814,616567590700032063271412637841),(815,1139547611231781084),(817,12322934004627232448586),(819,16175087821),(820,436899747228958742),(821,1441187618846343197),(823,62129655578721),(826,8892402629995448893585),(827,8892402621749313249456),(829,1035943925054292115),(830,238048629981232),(831,117659421818895),(833,139104530301141),(834,2941263),(835,9335137990867450216649),(841,102816082608270),(842,133605092442251),(843,34456821090471478885957638),(845,3088753),(846,3481969),(847,4464634531228745654297),(848,9335174031211086110920),(850,133605830926514),(852,100617327452256),(853,139104597016733),(854,1360184397399375886),(856,544999333096554552),(857,157788039610424),(861,1950089428668399638),(862,508960090381213718),(863,40686628061198),(864,16175128798),(865,123623216985055448724119566),(866,123617277192009961460531234),(867,1914091971287842864),(868,122060555894859),(872,1589832798117167152),(887,999910181373714586),(900,5050924179195902601183660264628321),(913,1139547061341593814),(925,19194372110),(930,15089945614032249954338),(931,157236001693710),(932,869298094524833937),(935,121510599155912),(1001,783705507583754289),(1002,436899746758737942),(1003,8855301942176215605295),(1004,1504264404458881094),(1005,14832836817),(1006,1360113478899417105),(1007,3383655),(1008,1445712111812001830),(1009,3383583),(1010,2629919),(1011,21542158358),(1012,8523265060698026549423),(1013,1117019159009239136),(1014,1445681871819456550),(1015,238056146214968),(1016,2941215),(1017,157784281120816),(1018,102816283074587),(1019,3449209),(1020,176479737282616),(1021,1445722008624889912),(1022,4464634540573453647920),(1023,1117012018828288152),(1024,157788039708728),(1025,133606233923782),(1026,8781690611216795689130),(1027,3383599),(1028,8523395679932774531207),(1029,4464621029226963402808),(1030,544999333096456248),(1031,1693419988130340967),(1032,2892063),(1033,53331682836494),(1034,7084297404314104045593),(1035,197368176230422),(1036,1094477526137757862),(1037,3481959),(1038,4464580488031405129753),(1039,103366643826863),(1040,100617260548153),(1041,119311240405195),(1042,3023183),(1043,102816351076506),(1044,29058351118),(1045,37480722248663320230166562),(1046,792372905941800154085466693646),(1047,15237857384421594095630),(1048,133605830910135),(1049,828762948495417479),(1050,12550750362),(1051,1441214007528063023),(1052,2482463),(1053,8855139778499468304443),(1054,8191322754810400415879),(1055,27649646672),(1056,1094477525801844870),(1057,1121530463271854264),(1058,98416425255046),(1059,20334198798),(1060,1675407238955417693),(1061,824242854582894726),(1062,725165861937872960),(1063,139104396050640),(1064,1139547611231568050),(1065,1139543212849643722),(1066,292766964349321230),(1067,1121530463808848073),(1068,3514721),(1069,2892097),(1070,29319845686888028321480733),(1071,3481935),(1072,1508732266602610702),(1073,157786428899408),(1074,10537361542),(1075,129755929600175),(1076,436899745752383536),(1077,1445681871819423758),(1078,3383607),(1079,544999330948808760),(1080,2398346976349900914710),(1081,2810167),(1082,1292563883072208918),(1083,3449175),(1084,2810143),(1085,157785757630486),(1086,3383639),(1087,9335174031760305217724),(1088,1292563883072307222),(1089,8486326530506415587462),(1090,1292563332980850710),(1091,963870386218524806),(1092,3547439),(1093,2810191),(1094,64684615259433422706360334),(1095,9150548936445525671993),(1096,1040432131183337622),(1097,16980353224),(1098,2892119),(1099,1116998272918749241),(1100,74957828291419567651356696),(1101,963876435813646394),(1102,14315123807345938333762),(1103,1139547611231617208),(1104,12617998475),(1105,136905506881720),(1106,1139516821147631770),(1107,846779546229497995),(1108,103366643826827),(1109,1589797059895312398),(1110,1121502422637977753),(1111,1085473625686343855),(1112,227053110976534),(1113,133606502359210),(1114,2398346971951317434382),(1115,3383631),(1116,2892111),(1117,53332153016334),(1118,9298280537558256320614),(1119,1139547611231748312),(1120,2744607),(1121,9187528005075795230806),(1122,9335137999662871871633),(1123,4464621029224815722543),(1124,47833453633550),(1125,8191327264457543041159),(1126,1044962120432017583),(1127,1040432130981970062),(1128,1134992872366907451),(1129,8486340029205837258813),(1130,8929061886975671803965),(1131,13208413754460270542886),(1132,292764765326065678),(1133,7563885732483294199948),(1134,8781492448984833335435),(1135,216198623187353614),(1136,9150670558927857172656),(1137,1035930179346415643),(1138,842274297670213779),(1139,391843957598208014),(1140,1441187618644942865),(1141,103366643761203),(1142,12550873242),(1143,1400645325454360590),(1144,106115221577888),(1145,247607956756593337525648572422),(1146,1693488165703065656),(1147,226503757889584),(1148,2398346971951317467150),(1149,1116976274834137143),(1150,1139543212379734217),(1151,62128916742166),(1152,13208332681418425950255),(1153,130857051480203),(1154,11806461178466844139537),(1155,1693419987928932408),(1156,1139543212849643690),(1157,1139532765609959624),(1158,12550758415),(1159,113650834099513976659910712),(1160,139104597450972),(1161,1139532765609935048),(1162,139102986404019),(1163,139102986403957),(1164,139100838338653),(1165,999920077649698963),(1166,16980476124),(1167,1103514963975757970),(1168,76472675166977817078931504),(1169,1085497268072218825),(1170,108208195993492474487914566),(1171,1139544860908855483),(1172,1657454966879428688),(1173,1080959577744744497),(1174,1139543210836107409),(1175,9150449786876590481433),(1176,133605092835482),(1177,3449191),(1178,999917328870465671),(1179,8191349782456284315798),(1180,1071983718196101225),(1181,76473524293743486061379729),(1182,106115489857689),(1183,122059885076619),(1184,1914056233065988110),(1185,2250768520160596934678),(1186,12953452704),(1187,9335174029561080250551),(1188,1094477526070509718),(1189,136905573728361),(1190,1094477526070542490),(1191,139104060407869),(1192,139104395927756),(1193,119311374540934),(1194,193521630584849),(1195,3023201),(1196,1094496769738989718),(1197,139103120760986),(1198,72846562344924362912047160),(1199,999917328870744214),(1201,29058318350),(1202,1080982122229792827),(1203,8154384215269987958920),(1204,47834258948118),(1205,19261038684),(1206,8191300235709865795606),(1207,8818566106408933826770),(1208,122059885224090),(1209,157236001456153),(1210,1094498968359362743),(1211,101167351906451),(1212,1071983718934585510),(1213,134156727935186),(1214,252231819058135054),(1215,133604824416456),(1216,1441220604597829661),(1217,9187564047074940551344),(1218,132504104624303),(1219,23019135056),(1220,436896997980028950),(1221,869298094524833945),(1222,1085498363892015185),(1223,931027632500577751654765961241),(1224,16443203754),(1225,19261038672),(1226,53331682869262),(1227,6509772817),(1228,157234122432534),(1229,47833453641753),(1230,118211661627592),(1231,139104194674893),(1232,1099011914909311159),(1233,130857051701387),(1234,130855441088611),(1235,3514711),(1236,53331683262534),(1237,1544765462205054998),(1238,22481649678),(1239,102815746965565),(1240,134156727894231),(1241,139104395927753),(1242,47834258915342),(1243,53331682869270),(1244,1121530463943065810),(1245,101167350997015),(1246,47833453641750),(1247,47833453879322),(1248,61057026490673648194666635),(1249,1094477526070411403),(1250,23623114825),(1251,8486502191785355919560),(1252,8966189604093008986312),(1253,9150670557827942711496),(1254,869297544769020057),(1255,9150679567226287751366),(1256,1504264404458881038),(1257,508966138500882524),(1258,103366643826845),(1259,136905506832567),(1260,23624130657),(1261,563003284097794077),(1262,869295894964674705),(1263,999917878962176135),(1264,134706483708114),(1265,1950088878576943126),(1266,1657386792527863856),(1267,193521630584924),(1268,1035929081647349934),(1269,544999333566357584),(1270,16309305554),(1271,1585335794821365789),(1272,16309346514),(1273,8781695141208057888968),(1274,508963389251969106),(1275,1139547611231781064),(1276,157236001693722),(1277,13208413754460270772294),(1278,14832697501),(1279,71939609680746622754275463),(1280,136905506963639),(1281,1892574),(1282,139104933011682),(1283,1139543761531543739),(1284,133603213631627),(1285,53331683229710),(1286,436899746759131150),(1287,53332488568849),(1288,43985162944529),(1289,999914579554689163),(1290,114905475268678),(1291,436896997980028953),(1292,8966117537701804040339),(1293,14228742344),(1294,1396163716999209010),(1295,1076485120411271378),(1296,139104395952316),(1297,544999330948808729),(1298,19193348113),(1299,11806425149669825175577),(1300,101167352135815),(1301,62127373238289),(1302,1139543211641413819),(1303,1139540462862344379),(1304,188030649032726),(1305,8523395679382683443335),(1306,133056746307754),(1307,238048629981240),(1308,1094496768799236243),(1309,1139532765811146906),(1310,999917878962077719),(1311,8781442908838840983698),(1312,12655605966224876904504),(1313,277330306866276256178097160226),(1314,133605428494551),(1315,86749319959964239933218841),(1316,968358042658816138),(1317,8855306451275415290000),(1318,139104597278905),(1319,10552537530231257980983),(1320,1288130660778958862),(1321,122060555313227),(1322,76169411005186843072979008),(1323,999917328870269063),(1324,193522435891229),(1325,28790497360),(1326,113652309244507547402813512),(1327,139103053611165),(1328,235851754471504),(1329,8892402627248079315142),(1330,134702792401050),(1331,1085473625686147217),(1332,1085498367919333575),(1333,1085498367919333552),(1334,3579082717203458818077),(1335,8892402627796627103889),(1336,100954161410866409458188302),(1337,133606502359242),(1338,1139544311555875029),(1339,62476231120297846563905718228315865154),(1340,139104530219186),(1341,139104530219191),(1342,2028404383865780406318698835558406),(1343,183624683593798),(1344,7261830577983853547571568783458310),(1345,1012735900393173226457181380626),(1346,12619095225769386475590),(1347,139104597409985),(1348,16980517084),(1349,1094477525197996179),(1350,1121502422705299632),(1351,122408351372412926619615298),(1352,1085473625417711761),(1353,1094478076094660755),(1354,62871706699349633019265160),(1355,23623245921),(1356,139104395853929),(1357,139104597278907),(1358,133605830836371),(1359,8892375605650314936494),(1360,139104395952245),(1361,12282282134),(1362,1974487),(1363,21542740060),(1364,4464548965583463874585),(1365,9335119975917305544858),(1366,139104395952333),(1367,16242204894),(1368,122060556165259),(1369,1441218405574606873),(1370,1589832797848731696),(1371,120960373448843),(1372,1135039063466459306),(1373,508963939007463441),(1374,826968127563246703680042491922),(1375,136903761952921),(1376,139104932954299),(1377,1121502421899804825),(1378,224305472954378),(1379,1139531666232508604),(1380,1441220604597854264),(1381,1139540462862344349),(1382,139104932921527),(1383,139104932823227),(1384,1892567),(1385,12322888965331752443921),(1386,1949911),(1387,842273746773524627),(1388,9187564043226112720977),(1389,136905506881719),(1390,103366643867802),(1391,102816619405466),(1393,139104932790456),(1394,139104597016685),(1395,157233853972505),(1396,252231819058159630),(1397,1288060833200660494),(1398,1094478076094898330),(1399,139104530301116),(1400,1089988771796639923),(1401,626472924403076050965243756749),(1402,106115490054193),(1403,508966138030718993),(1404,136904768463032),(1405,508963939007725616),(1406,9003105600339402604630),(1407,1612413468148555814),(1408,116009685147786),(1409,103366643630219),(1410,1071986467243679883),(1411,846779546028163211),(1412,1360181098931675150),(1413,563003284097728541),(1414,9150404751430072582169),(1415,237501021913168),(1416,102816284008602),(1417,1094505566838538410),(1418,102266796220470),(1419,1071953480082661515),(1420,1445681871819456526),(1421,15089733922307694616582),(1422,14315123796898765725730),(1423,8781672607813335302286),(1424,14905419607257471377442),(1425,103916399575194),(1426,139100771664029),(1427,133605831155925),(1428,8781442908838572466311),(1429,103366643802266),(1430,8781654584619336917145),(1431,133606166700245),(1432,139104597278899),(1433,122060556288147),(1434,133603280773290),(1435,62128917135374),(1436,106115221422237),(1437,1094501717608415436),(1438,1094498966815457414),(1439,136905506963643),(1440,103366643761299),(1441,27649646684),(1442,8006855301971831169081),(1443,1139532765609918618),(1444,1441218405574606903),(1445,1950150451093954574),(1446,8191327264457341853834),(1447,589329282504743856253971128342),(1448,114912589840528),(1449,1040449725516693654),(1450,96723363592974675926261820),(1451,6899906535768877908119),(1452,8486502191231237513350),(1453,133605831139506),(1454,16309305559),(1455,2028404386888058061867123749240838),(1456,1040432681274695830),(1457,64684099083895969310842941),(1458,71939609680754869359984774),(1459,1441187618846277661),(1460,11142297321521979711502),(1461,3579082717203525918737),(1462,1040449725651321031),(1463,6862837375892594237487),(1464,1049460773398061206),(1465,6715317470896962609180),(1466,1017935575335125146),(1467,1071983720074961031),(1468,599230082293228958457462407307),(1469,157236001693713),(1470,1089992620221554834),(1471,1035927976296177703),(1472,9335146998065966678170),(1473,9187564047074940698790),(1474,96218408665227),(1475,1504258906229702670),(1476,102816082534554),(1477,1657386792259166225),(1478,134705141104736),(1479,14351864159359312551942),(1480,188022327492663),(1481,157795555942456),(1482,1080966175620202523),(1483,8929021365024385925136),(1484,16912220219),(1485,16912957536),(1486,8781496958631842013354),(1487,133605830893746),(1488,1085464278964977830),(1489,1094505566838505638),(1490,1035945574924869696),(1491,1094505566905884838),(1492,12550873258),(1493,1071983720075149383),(1494,22482264144),(1495,227054520451086),(1496,139104396050608),(1497,73450730043779953600913542),(1498,968374537145409671),(1499,23623114769),(1500,127558852591782),(1501,1139547611231781052),(1502,1035927975692394550),(1503,106115422945440),(1504,133603280773295),(1505,106115422830752),(1506,1071980969685639343),(1507,67103352950441142543122578),(1508,8523413698176957669511),(1509,133053792886848),(1510,139104060244156),(1511,1121530463741853880),(1512,122060555919499),(1513,16443203723),(1514,13577348635934797389872),(1515,436896996301873166),(1516,391858252927287366),(1517,1139516821147680944),(1518,1121528814205984944),(1519,132506990543024),(1520,132506990485680),(1521,914332989407846546),(1522,139104597450940),(1523,12550643758),(1524,139104395681977),(1525,999920077649698973),(1526,139104597278877),(1527,133606166700233),(1528,136905574211810),(1529,139104933011687),(1530,97025631923314147166126128),(1531,136355549880529),(1532,8597218688323234226386),(1533,1818799),(1534,1071953480082833547),(1535,586850076478031976435410927754),(1536,6936818041062713122950),(1537,122056126210131),(1538,102265051635847),(1539,16443203759),(1540,139102986543292),(1541,1080963972637270070),(1542,7969822190145430036616),(1543,9187397371002807853192),(1544,119311374590104),(1545,139101174431920),(1546,1134986279256858705),(1547,702640713217220636),(1548,106115490046128),(1550,1135033558256771143),(1551,74962293209700666021634215),(1552,9150666055327894225062),(1553,1044962119425318983),(1554,9298276032309361516649),(1555,1094504467326779566),(1557,1071986468854382766),(1558,9003105614086855344295),(1559,79172421288017),(1560,1040432130981740683),(1561,9150675058121249792105),(1562,1071960077957988527),(1563,819740354534367366),(1564,846779546229465235),(1565,1094498966815842487),(1566,1089950282312196177),(1567,103366643802269),(1568,103366643810479),(1569,1094496769738989703),(1570,15089733908563463725062),(1571,999920077112828061),(1572,1090001967546941610),(1573,6789226074074460078218),(1574,842274297670394009),(1575,1085463728873414798),(1576,102816619511965),(1577,8781438402490166026375),(1578,1094478076094898346),(1579,842270998262898835),(1580,1094477526137757831),(1581,102816686727318),(1582,842274297670328455),(1583,1117012018828206232),(1584,4464634545523403456529),(1585,8781474434036232470663),(1586,846779546565165203),(1587,124258371362986),(1589,968375087236792467),(1590,1040432681274720431),(1591,183632468164622),(1592,8781492448984833540251),(1593,11437499272096421175318),(1594,139100771729562),(1595,103916131205270),(1596,101167352037523),(1597,139104932995265),(1598,139104396001450),(1599,1139547611231748280),(1600,1085484072456224913),(1601,1139516821147631786),(1602,1139544861982597307),(1603,117659959230487),(1604,963872585039691799),(1605,8486186851289478258711),(1606,139101174431904),(1607,3800277003555106373646),(1608,9150620988537844391975),(1609,133605092442262),(1610,11806780977473848311855),(1611,183623408468015),(1612,1504258906229653551),(1613,1396163716999208998),(1614,411077715929231052346814897223242673700870),(1615,14351864157160289263626),(1616,176477455179802),(1617,16241369184),(1618,19193520154),(1619,1441214007528095791),(1620,166029477404710),(1621,132507124736170),(1622,1441187618913443865),(1623,20771215915286339874367753502152998941),(1624,138554573168781),(1625,1121502422369714342),(1626,16913416288),(1627,1103504517205704800),(1628,16443203767),(1629,475425499082974970779107975185),(1630,26391433494550),(1631,19193520150),(1632,16241131579),(1633,292764765258956817),(1634,122601989398551),(1635,139100771704989),(1636,123315045737123898500644930),(1637,1040432681274515591),(1638,436896996302118929),(1639,102814740267142),(1640,103366643630227),(1641,102816686727191),(1642,166029477404714),(1643,11843372707403870634032),(1644,1360143716006101039),(1645,65288783485255803557019783),(1646,71939314343690258917744775),(1647,7895909093815544946774),(1648,134156727500947),(1649,1072112598092432315570832400398),(1650,1121530463808970936),(1651,136902151209120),(1652,963856087936098331),(1653,1396207697397170198),(1654,1071953480082833423),(1655,16175055023),(1656,12953297049),(1657,1585405616964206689),(1658,644050484868808726),(1659,139104530342076),(1660,9335174031207529119897),(1661,963832448436281361),(1662,16980533405),(1663,139104530170013),(1664,28790628449),(1665,21542871137),(1666,10588994114789667512376),(1667,16980516957),(1668,274752016621166614),(1669,133053121798198),(1670,292766964819116057),(1671,176475576098838),(1673,1139547611097522352),(1674,133055269781590),(1675,1139547611231625369),(1676,12550856861),(1678,122414291165440819549413390),(1679,3691784822940257467724164655169583),(1680,292764765326270486),(1681,157236001693743),(1682,1292558934397468686),(1683,211692274780913678),(1684,56524071293059637711331342),(1685,136355683213432),(1686,8965959894120512315538),(1687,842274297670385818),(1688,7084391998052113555520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c224b0c33f1201 0x32bc03847099322 0x1e5439987b903c6 0x1c242b9871d0ec2) (w 0x1fc21d84390c86 0x11dc3e24709800a 0xed419f88bc95c3 0x22f260dc9b70802)) (q (w 0x1c44db81a9076a 0x9ac0d0856b18a6 0x4dc12382d7050e 0x306c2b54c298eca) (w 0x1f2c45e840a9837 0x81c11581a9043a 0x78c03880950416 0x181460d899103aa))) (q (q (w 0x27e42ee85df10ee 0x1fc38487650202 0x1c2603f82bf026e 0x31a632183c70cd1) (w 0x21a433c820113c5 0x2502100c24708d6 0x25f44a0c5df0616 0x78c0388095030a)) (q (w 0x278e17182dd03aa 0x20d2657c96b13f1 0x346e0388d1183c6 0x34ce4b58747012a) (w 0xe72629c1e318a5 0x3c1df80370152 0x2afc0df834d0976 0x494054c4230252)))) (q (q (q (w 0x11dc0f184c903ce 0x33842b6856b086e 0x152c3218b3f05c2 0x114c2b9871d04b2) (w 0x65438483fb1a66 0x6121a6c07f000a 0x79c054439d92d6 0x11dc07581e30992)) (q (w 0x33842b6856b086e 0x190c59f8c6905c2 0x15cc3b082590a96 0xfec1a6870b08a6) (w 0x140ca870900fe 0x2caa054c07f057e 0x2afc2b6434d84ce 0xb6c12389e29a67))) (q (q (w 0x25043a349e385c6 0x2506080809512fa 0x80469ac96b0e8d 0x25469a42018202) (w 0x80417081e300e2 0x262269ac10113c6 0x215269bc33b0766 0x1c404a8d399642)) (q (w 0xa6402f4d3b83c6 0x57416d819f048e 0x2afa69ec2e305da 0x10841ef844506ea) (w 0x96413582570ada 0x108469d82e08843 0x114469b863f1a7a 0x1e641fd8d35089a))))) (q (q (q (q (w 0x40439087370f7a 0x2a43b282bf0843 0x1603f80050e12 0x97c148812515b5) (w 0x4942b640a98572 0xae416d829104ea 0x68402a820a8e13 0xa44083800e9a77)) (q (w 0x34f6472815104a2 0x11c2384c2510e11 0x332c23c4d3f8572 0x54421d84dd001e) (w 0x239469f825f05ae 0x1fc00287090572 0x1c264088746800b 0x34fe1db808508da))) (q (q (w 0x2e1c3c18477167d 0x2143a385df10be 0x1b5c2b98787076e 0x35063a9878b0312) (w 0x190a6a1c1371621 0x31a43c34d458872 0x1c3c22981010ae6 0x1e2c03f87531a82)) (q (w 0x2f4c0074c69800a 0x494083856d17a7 0x34c415c88e50522 0x14634878b00fe) (w 0x31a62d98cea800b 0x33aa312c2290c49 0x78c1708213048e 0x177410e80710b66)))) (q (q (q (w 0x278c3a388550c4a 0x33140ca814d010a 0x143ac877f0dba 0xcfc31a861e93c7) (w 0x19743d58b1d0352 0x87411589330f5a 0x2543a388550bba 0x404178872d0f52)) (q (w 0x9643d7461f8f5e 0xb82662c7b30ae6 0x1c40f18cc51a8a 0x1c542b987af0c3e) (w 0x1fc3ac89e30312 0x278e00287b30efe 0x17ee2d685fb03bd 0x1aa40408d2d0f5d))) (q (q (w 0x239400287b30ae6 0x164f1807f0572 0x85a03fcc690bb9 0x1d1a040c2dd062e) (w 0x305c23749e380fa 0x31a42298cf298d3 0xed43714d3188d6 0x11dc5d54d41876e)) (q (w 0x351612c87609757 0x4dc6a3c2f505b5 0x350e6a18a249a93 0x243409b808100e1) (w 0x1d1c4fc807d012a 0x24362b98d450103 0x2dee3b28b7b0dd1 0x2043698d49132d)))))) (q (q (q (q (q (w 0x19e42f18b7b121a 0x2060c7818b1a62 0x784007490d84a2 0x25409b807105c2) (w 0x19e42f181850302 0x41c14880eb1a62 0x63c0c582510522 0x1404082b511ca)) (q (w 0x22bc1698ba08103 0xf1c4f841e18472 0x11dc24f83390806 0x30bc0f087ac85a7) (w 0x6840d48b8700e2 0x1eac1698ca283c3 0x217c14381a103c2 0x17742ef85b310ee))) (q (q (w 0x1b743d980850e8e 0xaec12387590202 0xdc40ea89a483c3 0xcfc64c820b091a) (w 0x31c422242d38352 0xdc41e381e30472 0xeb420180710f5a 0x2e1c19f82d3185e)) (q (w 0x269636e80850202 0x11dc29d84391a8d 0x181442f89a50f56 0x17742ef88771266) (w 0x328c36e80850e8e 0x2040f087590f66 0x1eca0f0c005031e 0x79c17049a58d52)))) (q (q (q (w 0xa44083800f08e2 0x7844d282b511ca 0xa0a002c0050102 0x2541ce40818c26) (w 0x10bc224834d00e2 0x142b98d450202 0x1e2c69a876483c3 0x10bc22481e1069b)) (q (w 0x59403841e1800a 0x11c652a82c31a3e 0x5be0b7816705b5 0x259c10e88691795) (w 0x19e42f1874700fa 0xd34685844908d6 0x15b41f9812908ca 0x10ac0ca84490c86))) (q (q (w 0x10bc16d827505c6 0x4a600281e102de 0x1c21a6c4711a55 0xd343e88165034e) (w 0x9d429c812914aa 0x5bc215842f05b6 0x23b2094c00503c2 0x140948165885e)) (q (w 0x5be69587d08253 0x4a400281651659 0x10bc6a3890d0253 0x3314094c0050252) (w 0x9d429c8ca283c3 0x784215842f05b6 0x1600281290f66 0x4a614d80f710e1))))) (q (q (q (q (w 0xfcc0f0c36b084d 0x239a1a6c56d0ad6 0x321c65f4471812a 0x23ec58686f08c27) (w 0x23ec49786f4921b 0x259e2b98700925f 0x32fa586c2a5033d 0x259c3824b2d81ea)) (q (w 0x13862aa84e096f7 0x11aa5d0c1ed040d 0x1fdc42c85631232 0x23a248cc62d0c62) (w 0x8a43198ce3052e 0x328e27487c89797 0x331617e8cb90b2d 0x1ac268fc2b10521))) (q (q (w 0x166c695c53d0892 0x8ac3d64d458b2e 0x2c2658482d89a8f 0x13b46a4cabf09c1) (w 0x2b042cf80051a97 0x27926a6c59f000a 0xc443178d4f8d3a 0x10bc16d4d518456)) (q (w 0x352c5604d538b36 0x8ac1da89209a97 0x22ae455846c9aab 0x355e114808711f1) (w 0x2daa6acc3af0041 0x29942cc4b6b85c6 0x356e22f82ff029a 0x177a6aecd230ec5)))) (q (q (q (w 0x8ac1da86c78d8e 0x20026afc7c91aba 0x35543af89f9053a 0xa74650830e9ac3) (w 0x358e6aa875e9943 0x14f42cc82e31942 0x328609b842f1ac2 0x8ac1da8bf5106d)) (q (w 0x11c614e84709ac3 0xed441f8807040d 0x11c43af80950456 0xb7416d81d5048e) (w 0x18a43f18d2288e3 0x358c41fc29d061e 0x328423882e30b26 0x357e27484df1abe))) (q (q (w 0x11244a74d6380e2 0x40411586bd10aa 0x253e3b187c9012a 0xed443484491241) (w 0xb8c41f875f0456 0x11c64a78ca108e2 0x224c14384ab1921 0x1d8c6a9859b048e)) (q (w 0x4042ee85b305fa 0x351241fc7631aba 0x157a490c29d05fa 0x22243fb82070c9a) (w 0xb7433c867103aa 0x1124217853d08d6 0xbf42cf859b0b2e 0x11c441f80950c9b))))))) (q (q (q (q (q (q (w 0x15124a7c0711ac6 0x1a9c3468a5d0a3e 0xed41d8832f0bd6 0x11bc23583e3067e) (w 0x21dc3368b910802 0x22ec2ee87e30fee 0x1e243a981010e8e 0x253c3c0877b012a)) (q (w 0x354a197c0710af6 0xc3c17185eb89d2 0x8ac3f187ad0c52 0x25f446c8747048e) (w 0x1d6444b80950202 0x356c0ca832f0efe 0x1c42cf80051a9a 0x253e11589e4865f))) (q (q (w 0xed41888a5b0c61 0x3a6a2c22b13cb 0x34f456e4d4d9142 0x34f6514800e95bb) (w 0x2b72694c0951a51 0x2b762cf800505fa 0x3c6aec2511451 0x2b741974d659142)) (q (w 0x279a197c32f0562 0x279a4abc94f12ae 0x8ac55ac3b5156a 0x35043eb88aa95bb) (w 0x119c3cd48ab80e2 0x1c6c17887ca9acf 0x279c42d88369ad3 0x299617d8a6490b7)))) (q (q (q (w 0x178c4748aeb0411 0x2bae11486331112 0xedc575867908dd 0x1df46b5c7570db6) (w 0x1c404a832f08ce 0x1e8a6b6c32f1ace 0x1540ef4d6f8ae6 0x178c0d4820b0306)) (q (w 0x19e40ee85f71112 0x874115821f163a 0x1cac3ce8b0b08d6 0xafc04a87a708a6) (w 0x119c3be87570e26 0x6246b381dd8586 0x35c6038832f1ada 0x16ba6b9c63f1641))) (q (q (w 0x161c6648d5700b2 0x3f41d489c508da 0x330c32a867901f2 0x223c04a8aeb076e) (w 0x1df43ab87a70db6 0x1e343ce872b0f36 0x276c3894d7588ce 0x35de3be87a7111e)) (q (w 0x35e638b87071ae5 0x6246b384671aed 0x1c41978d711aea 0xedc5758b0e9acf) (w 0x7b40e282f295d7 0xa9c0f682f2961f 0x22244748311040e 0x356c0ca4d718c66))))) (q (q (q (q (w 0x20be41786289aeb 0x3f413f88891939 0x11b435e867901f2 0x137c36340f9876a) (w 0x11240ae859b0306 0x2fd414c831101f2 0x8ac1da80951ac2 0x9fe417831281f3)) (q (w 0x874274859f02c5 0x3e43d0827f02c7 0x1d5c395879d0f1a 0xdca363c071012a) (w 0x253c4e889e7070a 0x11442268640870b 0x311464ec46b105f 0x6140c189c501fa))) (q (q (w 0x18a431887e310b2 0x25436382e3061e 0x1df43ab888f0e26 0x1e343ce872b0f36) (w 0x352c23386c780e2 0xcbc6b38d6d0312 0x359e224846c9ac3 0x352c3d380a91add)) (q (w 0x2a62338d61065e 0xa9c0ea86c51aad 0x8a4043827f05ba 0x27142368cc905f6) (w 0x1e340a68bcb0cf2 0x1e6c1db872b0f3a 0x1b6c3be8195010e 0x19e45a582928d8b)))) (q (q (q (w 0x1b146ba87a69697 0x1c405487a51ac2 0x34b469446c5865e 0x2a9c4c0829711ca) (w 0x114c2b987a304be 0x11aa5e5c0710f4e 0x9fc14b8ce30cf2 0x338e434809505c6)) (q (w 0x1c411581630f41 0x58e0388ce305fa 0x16c433689c5105d 0x9fc0c182a70fc6) (w 0x25417182ed02ba 0x7c2d7882e99c7 0x8244e280c50276 0x1f8c40388590306))) (q (q (w 0xc4442a86290c62 0x2712671c09519c6 0x60c31f87e30cda 0x114404a815d1642) (w 0xbf45104d29889a 0x1124671822b0f42 0x6243898bcb02c6 0x1e6c3be87a50d8a)) (q (w 0x35843c6879d0e56 0x2a6054832f00e2 0x347a0b1c2291ae1 0x119c054432f84a2) (w 0x1b1608086248153 0x1d6436e876d05d2 0x2f5c36a4a218f66 0x18925ebc7511797)))))) (q (q (q (q (q (w 0x18143748515058e 0x4043a385df0aea 0x15d43b24515812a 0x2545eb85151a5b) (w 0x1db228ac0231442 0x288604a87511796 0x18945e5c2c7040d 0x2fcc3704bd78452)) (q (w 0x217c5eb86e505a6 0x177c2bb89330c0a 0x167c08087470bba 0x35443af4d61812a) (w 0x197c48882e309be 0x15dc3b08547009a 0x1d626b6c45f1ac2 0x35b65108d6d1ac2))) (q (q (w 0x1c428a8023032a 0x21845c34d718152 0x114c1ce48618352 0x1de43868101012a) (w 0xf044e44d758ea2 0x1f2c16988bd0f8a 0x1f3c499860510be 0x17742ef821d0456)) (q (w 0x1d1c42a85750aee 0x35ee2cf8101012a 0x35d66ba8d2d11a2 0x68c64ec5b11939) (w 0x1dbc3b4872711be 0x11b456c87709afb 0x16c464d882f0352 0x35f410e82250616)))) (q (q (q (w 0xb8c17680f90ee6 0x34dc3b787690e4e 0x19b42ee85b30202 0x3e604a87470fc6) (w 0x2b6610f82251939 0x1f8c33680f910aa 0x25408087471a6e 0x1c9c3b4876f0e1a)) (q (w 0xb144a040f98ea2 0x167c1694d7d858e 0x217c30285dd1266 0x35fe04a87470bbe) (w 0x8444f83bf157d 0x360e3df87c11b03 0x360c5f98d130f8d 0x8ac14b8d7f1b07))) (q (q (w 0x35f442a830f043a 0x1d1c2bb87e30c52 0x2e1a6bfc101012a 0x15dc6c18021075e) (w 0x87411582970ebe 0x18a41888d83861e 0x60c2ef87e310be 0x1c2c04a82e7027a)) (q (w 0x1c46ba80f91afe 0xb9c6bd4d858312 0x1d643b687151afe 0x35c40c480711b0a) (w 0x2d226b8c0a90046 0x18a45eb86e71afa 0x1d1c2ef87e30c0a 0x355a5ebc0950202))))) (q (q (q (q (w 0x1b4c4cb82cf0592 0x28865108bd70eb2 0x35c405480710046 0x2e44067847a9aaf) (w 0x8943fb88770ac6 0x236447385dd043e 0x1ddc04a829d0e8e 0x18a45aa447b8202)) (q (w 0x1d1c2ba87e30fa2 0x35ee23d88d1012a 0x1f24651893b0f99 0x8ac187829d1b0b) (w 0x1f8c42a8629043a 0x2543a385771afa 0x4042cf847b1af6 0x87c2d8882e9af7))) (q (q (w 0xc3c188846b054e 0x60c3f186290cda 0x254173813d1176 0x1d643a887630e16) (w 0x35ec3ad87250eaa 0x355c0c48d7b8046 0x355e05480711ae2 0x35c65f982d30f05)) (q (w 0x1b5c3a98ccd00e1 0x2a46ab877f0046 0x1e2c6b88786999b 0x167c04a85750aee) (w 0x217c30285dd1266 0x1d4c09e89f90bbe 0x297455087849ae3 0x18fc347833f076a)))) (q (q (q (w 0xe041aa8449089a 0x29544df89b708d6 0x1dec3c08d710f12 0x19b42ee87f70202) (w 0x1c3c09e89f90fc6 0x1d9c66681890ea6 0x8c0388d570efe 0x161c56e43558152)) (q (w 0x199c19b4a559a8a 0x12c425b89e90a62 0x12842a48a550ee6 0x1dd4038856f0ada) (w 0x2d2c23745318ae6 0x13843bc4a55824a 0x8a415c8a550a62 0x1b541aa8087076e))) (q (q (w 0x17ea52ac0a900e2 0x178c105818300aa 0x87c33c81a11112 0x11ac14980ff01f6) (w 0x14c4092839d1616 0x1da439382b908a6 0x20ba298c071012a 0x1b0c237846b0766)) (q (w 0xab22fdc5b710b2 0xc4c10482ed038a 0x2d2e30386310622 0x128429a8aff0ee1) (w 0x151c63f86a119ca 0x242425884788d43 0x82c0ea86a11762 0x49421182930342)))))))) (q (q (q (q (q (q (q (w 0x874115877309c2 0x17ec30386891696 0x46c2cf85310ef2 0x1c9c15c855b04f6) (w 0x624386876f0ed2 0x8c52a8071012a 0x265a298c3550152 0xba437486a18592)) (q (w 0x295604a82b902ee 0x8a457fc5750dd1 0x23440fe4a5594aa 0x272609889c8999b) (w 0x27226abc48303ad 0x1f3c6ab87c5117a 0x333411585750aee 0xae42cf8a550312))) (q (q (w 0x1a8437249c980e2 0x5dc2bb82e3009a 0x159c5f646a1812a 0x24ac270842309de) (w 0x65422f86a1043a 0x272403882b90b3e 0x2352277c3550a62 0x5dc2bb82e319f2)) (q (w 0x27da350c2b9012a 0x295644f84e90846 0x227c09282550521 0x34ca5f6c2b90f8e) (w 0x11ac1d7844915e6 0x167c44f854708de 0x2e1c3e04cf98572 0x13a40108bdd075e)))) (q (q (q (w 0x1f8c42f866d19f2 0x295438e4cf98bbe 0x2fb467c8183027a 0x87411580950aee) (w 0x272427781890d42 0xae4054802300e2 0x1eba277c53106aa 0x5dc2bb82e306f2)) (q (w 0xde636e81950452 0x1eb42bb8d810f5d 0xb9c0bb821d0456 0x1ecc1bc81890e2a) (w 0xae403880950aea 0x2a4277876d06aa 0x18a4167850286f3 0x26ea277c31111f2))) (q (q (w 0x23a41048185052e 0x19e431988890bc6 0x62436a83b708de 0x140e04a8b0b0e1a) (w 0x2c84298c5e31a39 0x26ee229846b0cf2 0x8a436a81890e1a 0x1dbc3b487270a06)) (q (w 0x58c33c4503812a 0x6541db815508de 0x2543b787270daa 0x2726075839c82c7) (w 0x6842d88293105e 0x8241768297054e 0x31ba52ac3110626 0x19b428c833f116e))))) (q (q (q (q (w 0x11ac34684a1095a 0xc2c69485e50aca 0x17ec35b88bb0b3e 0x87c115821d012a) (w 0x14c433c44ad844a 0x2c842d8882f08d6 0x181c52a821f044a 0x62438685fb0c62)) (q (w 0x25445d850302c6 0x1ddc39387690ede 0x18145e541638046 0xb240c145038bbe) (w 0x140e04a85030a63 0x25428182b102ed 0x12841d789ea9797 0x24445d880210a7a))) (q (q (w 0x1b9c2ba86e908be 0x2f2c10e82291256 0xd541bc8163032a 0x13ba0cac0a900e2) (w 0x2ec2281c503012a 0x25416481831726 0xb9c185871f0e36 0x2e4e115821d11a2)) (q (w 0xc3a49dc4e91275 0x60c3f186291132 0x327244cc71f027a 0x4f40c187e30cda) (w 0x1ef439b87211176 0x8438d4bcb8f32 0x18fc1928a8497db 0x31be58e8b210cae)))) (q (q (q (w 0x3276240847d0abd 0x6640cd813d05a1 0x2fb42268c9d18de 0x11bc1d783811176) (w 0x1fdc43b866d08d6 0x176c2ee87e30c42 0x2c725f6c22b043a 0x1c4438b8707171e)) (q (w 0x6140c180ff027a 0x15d42bb8bcb17da 0x8945c980951132 0x6540c48503043e) (w 0x8c038811b02c6 0xde41aa827b0152 0x81c41c8a2482c7 0x62436e82c70592))) (q (q (w 0x13bc04a82e70e2a 0x24ec3d74195812a 0x1b742ba85770f66 0x87411582290f5a) (w 0x167c0b1876d032a 0xcda0b1c0a900e2 0x345c44f41958d06 0x15dc3c5878706f3)) (q (w 0x1d9c1aa82b90aea 0x1e0a1aac0a902c6 0x2b4c1d581a11756 0x1e1c44488b70416) (w 0xb3c2bb86790cda 0x167c1db899708de 0x20e654c878489df 0x11341d783b514ee)))))) (q (q (q (q (q (w 0x19b4235846f08a2 0x17743f1878b0fee 0x4f40c185750aee 0x13bc36b81890e1e) (w 0xd543c480951176 0x1dec3c0802300e2 0x2a40b187670efe 0x68414b82928153)) (q (w 0xd56104831302c7 0x177c3f186050c52 0x2a623380a889df 0x5da156c75b0559) (w 0x16a20bbc0830452 0xbca0e7c5a3039e 0xe6455f48999742 0x29940ba81710ada))) (q (q (w 0x299607282bf05f6 0x21ba53bc0770169 0x2b4e2c38a998afe 0x5125c7c25113d1) (w 0x20dc6b441458292 0x9a40954149861e 0x2e861288c7484d3 0x2a4532c14d14c9)) (q (w 0x1d8c36286e69757 0x2f2e14e88e68d8b 0x1ba43a3829d1a09 0x2baa5f6ccbb0da6) (w 0x1b9c3e886c50b0e 0x2fb604a8bed0ec6 0x223c11482fb04fd 0x2545d58bed0db6)))) (q (q (q (w 0x173a5d5cd5b00e2 0x18a43f1818300aa 0x215418880ff01f6 0x27240954bed91f2) (w 0x46409749c981ca 0x2724021803d084a 0x5d412b844908b2 0x53417d80e505b6)) (q (w 0x173c02b8c98884b 0x60c0c281b3018a 0x22242f188b70416 0x17c423586790cda) (w 0x2545908b1d151e 0x2c84547896a8367 0xa743dd87350fa2 0x21dc314858b061e))) (q (q (w 0x34dc42a85dd0fc6 0x17c604a81010e8e 0x77c33c80551051 0x6cc54785f708d6) (w 0x87c04a8b21163a 0xb6c29688408367 0x2a3c07f839c8a5b 0x6ce04a8b210366)) (q (w 0x299403880950849 0x53447680a91756 0x1b32212c14d15be 0x161c0e282ad15d6) (w 0x8240cc81ed05e2 0x25413f82070622 0x1b34229896a84ff 0xc44171827e855b))))) (q (q (q (q (w 0x18142ad82ad0452 0x9fe3f186290bbe 0x2b3c156cc151325 0x4dc217818304fe) (w 0x21645a549c9812a 0x7d4229822908da 0x1d6c392870b0da6 0x156c04a827f0e8e)) (q (w 0x28c0b0846c84ff 0x216438586d303ea 0x23e430389410b86 0x8020b0c095040e) (w 0x25040facacf0892 0x58411486d30dd2 0xb6c16e824703aa 0x2c8a532c0710b3e))) (q (q (w 0x2b7e17188f903aa 0x2b7c11482fd0dd1 0x9fc04a89c914ca 0x7540b0427f80e2) (w 0x58616d82dd048e 0x2546b5811b04fd 0x32ba13fc42500e2 0x15cc38e876108a6)) (q (w 0x81a4e4c1370c86 0x754228844d1ae6 0x30a469b82d908d6 0x1cdc3de800f0202) (w 0x2b3c3b287210f32 0x53c0a8842f0b3e 0x177c30285dd0b66 0x4dc0c187e30cda)))) (q (q (q (w 0x264460d4a65812a 0xb5409b87650202 0x177443b8a6505fa 0x1c404a81370306) (w 0x9fc21284391392 0x2996229871c9393 0x167c4a082010ae6 0xb6c12c8d0b048e)) (q (w 0x35e2100c2dd03aa 0x162c229844f0896 0x21542ee887712d6 0x25408087471a6e) (w 0x79c01e800e889f 0x9cc1708ce10256 0xe74075826704ea 0x1c2c2b984530ec2))) (q (q (w 0x25410082e3089e 0x10842248d348403 0x167c4a081f504e7 0xb740ea82db048e) (w 0x7d46a5876483eb 0x167c139876483eb 0x272410081f505fa 0x9fc21280710152)) (q (w 0x352c0ee41f5857e 0x776212807103ea 0x7d60388d5f0b35 0x7d2100cb490d89) (w 0x18a4217820105c6 0x60c3f1866d1a62 0x7d60388095026e 0x4dc0fa89970da5))))))) (q (q (q (q (q (q (w 0x1c7c17887d083eb 0x9ce2cf81a70be2 0x358c2388921107d 0x145a139c07104e6) (w 0x338c1d78d63043a 0x11ac23781a71942 0x1c943aa870b0ec6 0x19b40fa82730eb6)) (q (w 0x167c09b81830fc6 0x7742128071012a 0x1b7c25686e683eb 0x31a4114892b0d9e) (w 0x19b42c5882d0402 0x1f8c43b86050c52 0x4043a385dd0bbe 0x2daa100c071012a))) (q (q (w 0x1d8c114816119c6 0x1c943aa870b0da6 0x58603882010eb6 0x69c6b1864d08e1) (w 0x7d40b082730ec6 0x109403880950b3e 0x1b1c6bb416183ba 0x58621281dd02c2)) (q (w 0x28a4149802704d1 0xbc40bb41a7820e 0x69c4728cce83bb 0x58469780a90562) (w 0x18c20b0c1610562 0x35bc3d341f58bf6 0x1f2c2ba87728403 0xf453b8c0e84d3)))) (q (q (q (w 0x155c2b64273801e 0x9fe6078abf0086 0xc1c13f84630b31 0x1de21cec2bf0aaa) (w 0xc4423582c70b0e 0xf405e821d040e 0x1c404a8241013a 0x4d40128886817b)) (q (w 0x1dc0b48abf025e 0x2f41c984d8804b 0x10ec28a80a90b3e 0x19b431485df0c0a) (w 0x25409b81830fc6 0x52c0b081e900e2 0xcdc25b856e817b 0xac095412f957e))) (q (q (w 0x394139800f007a 0x9041df827e8483 0x52c0a38025017a 0x2a403881610a2a) (w 0x3940b94025857e 0x2f403b827e817b 0x9a42508adc8483 0x116455f812f0ade)) (q (w 0xafc120844908ba 0x1c40548515004a 0xe746b6402582c2 0x8c03880a9004a) (w 0x11409a402582c2 0x2afc097833301ce 0x1140738cda808b 0x11615c8abf025e))))) (q (q (q (q (w 0x4be2cf823f0a2d 0x5ca120c2b904fd 0x4aa073c45901ce 0xc1c02d417381ca) (w 0xb1c3b9427381ca 0x9fe03888ab15ba 0x1b521c9c5750da9 0x9c0b943bf95fe)) (q (w 0x14c2210c1070526 0x9fc2c38779055a 0x15bc3eb84a103fa 0x1c404a8abf008a) (w 0x51c00740458572 0xb8c072817484ff 0xe5409787d703fa 0x11422e80bd0736))) (q (q (w 0xae4210886500e2 0x1dc22e80bc808b 0x108443280450482 0xe7413940458572) (w 0x2a4012804508be 0x35d428a402582c2 0x265a022c02300e2 0x358438586d3027a)) (q (w 0x18a46c18b4a80ef 0x177c3f185b710be 0x1c2c173813d0306 0x1dc6bf875b0e4a) (w 0x46c022809501f2 0x156c0b0802300e2 0x7743864045804a 0x2bfa03bc7790daa)))) (q (q (q (w 0x1c403b88d102ee 0x2f62b9877480ef 0x102c25889e904aa 0x35140fe8773043a) (w 0x167c3bc870d05e2 0x75a07cc2b900e2 0x15d43e587cf0cba 0x33346a2821d0aee)) (q (w 0x1c403b80f911a2 0x116c55640778572 0x1dcc097cd4901f3 0x2542fd8b4b0456) (w 0x1c9c3b4876f0e1a 0x1c413d855b0236 0xecc2268c6e82ef 0x19b4237846b0762))) (q (q (w 0x60c2ee87e310ee 0x2e5438d87b70e62 0x2542bb812f0456 0x11403b81770d42) (w 0x5840118071004a 0x11623d8750804b 0x18a43e88d7d16a9 0x2543a387e30aea)) (q (w 0x8c03880451a5a 0x4be687887080ef 0x40404a8d7d10a9 0x7762cf8d8482ef) (w 0xa74684812f061d 0x874115857703ba 0x4be5eb810102ee 0x4bc6aa8a890ebd)))))) (q (q (q (q (q (w 0x8c038804508be 0x35ec510404580ee 0x1160118071008a 0xd5203bc9190625) (w 0x18cc44485e30e76 0x2fb42c3846b0cf2 0x6ca097c0951616 0x4bc11280951376)) (q (w 0x4be04a88bb04f6 0x18cc4448a551131 0x166c274877282ef 0x11ac2378449076a) (w 0x1dc15381770cf2 0x1dbc3b4872705c6 0xc4203bc779012a 0x22ec03b8bed03ea))) (q (q (w 0x1da43b7812f012a 0x12b417940778e4e 0x87c3b787690e4e 0x5de1158773044a) (w 0x3ec1498d3b0b59 0x60c0c280eb01fe 0x157a0d9c8890bc6 0x146431f84a107ce)) (q (w 0x11ac23783af0762 0x2c840d986790d72 0x25445d859f052e 0x263423741f5843a) (w 0x18c43fb88590aca 0x7d60fa830f0c5a 0x874115877302ee 0x1dbc3bb812f00ee)))) (q (q (q (w 0x1de2cf87270ed2 0x772097c50300e1 0x8742ba87d10aee 0x1c411486e70456) (w 0x5de0388077025e 0x7761d883e70c75 0x19b42b1884908d5 0x60c2ee87e30fee)) (q (w 0x17a435385770592 0x60a0fec7370f7a 0x1664164853d1002 0xba418581fd08be) (w 0x89410f82e31726 0x7d43e541fd812a 0x167c39b87bd0f32 0x29720fac22b043a))) (q (q (w 0xf8c1f383fd067e 0x11ac1d8882f08aa 0x199433c86b908de 0x16c432581b30d1a) (w 0x8ac14b8b210bca 0x25445d8225043e 0x11bc0ee846a8367 0x18c442c85fb03bb)) (q (w 0x22ec0d9830f10de 0x24ec39941b3812a 0x9062cf86cf0e62 0xc9c3c98d591351) (w 0x35644f54273864a 0x6cc240847d0f6e 0x15d40fa824104e6 0x8ac11481fd0aee))))) (q (q (q (q (w 0x1dc0bb812f043a 0x5840118025008a 0x13a4662402580e2 0x6640cb820a808b) (w 0x4be2cf88c480ef 0x13bc47c82cf0305 0x96233802482c3 0x27a20bbc8a91a79)) (q (w 0x2f720d9c2510562 0x1eac25884990992 0xa1c3d681a10352 0x21542d9821d0456) (w 0x2f2c4a085dd0f62 0x2542cf81010e8e 0x1eca0fac1d5048e 0x7d43ac86a91ab6))) (q (q (w 0x1e6c03882db05ba 0x197444b41f5829a 0x1eb4169830f0f56 0x24cc302885f0c52) (w 0x1f8c36e821d0456 0x189442a85dd0bbe 0x167c3ac81010e8e 0xbec0fa41fd812a)) (q (w 0x17ac3d641f5804a 0x225c5e58837048e 0x18a40388d4b0f62 0x943ac87470fc6) (w 0xbc430f8c948483 0x90400387b30ae6 0x1d643a387e30c52 0x9438a8071012a)))) (q (q (q (w 0x9060a88ba0800f 0xac447281a71a99 0x187a003c0a9000e 0xbf43d941a78ae6) (w 0x18a41878897034e 0x1d1c31287e30dba 0xb8c04a87590202 0x69c17e82ee834f)) (q (w 0x1c40fa8715000e 0xa1a003c0250f36 0x35f40fe41a791de 0x7d63ac85770f5e) (w 0x4bc2748a6b0329 0x81c2748d46825f 0x177c22f86050b36 0xb1c17381830e2a))) (q (q (w 0x15d43d982e30592 0x3ac42a4195812a 0x4bc36e416182c2 0x87411582290f5a) (w 0x6540b0412f8b3e 0x15d43d9812f012a 0x1db40fa85770f5e 0x94038879b000e)) (q (w 0xe6405a400788ce 0x4be083884a804b 0x19d20b0c2bf1145 0x3220cac59f09d6) (w 0x1592064c8b710fa 0x96416d41f5853a 0x9ce31a8b1c83fb 0x8427483671799))))))))) (q (q (q (q (q (q (q (q (w 0x19f434542ad9762 0xd9e5b9871e85df 0xe56274845f0b35 0x21f406483e307f9) (w 0x128c1dd850b0d32 0x30aa1cdc33f076a 0x99429b439d8b3e 0x167c04a82d28777)) (q (w 0xdc44e8878485a7 0xf9e2cf84dd1212 0x222442f881b05a5 0x1df2169c6650cc2) (w 0x2e94200442188ce 0x119c3be82d30202 0x1c3a987830e7a 0x68435680ba85a7))) (q (q (w 0x2d9424f8b77004e 0xebc1db86d70b3e 0x1cf41d683a90672 0xdc42248444884b) (w 0xa1a227c3a908d2 0x152c2b54455848e 0x115622a82d888b3 0x15cc3b38d4b0f15)) (q (w 0x152c20244638aee 0x11a600384630f0e 0x11a423b84630f0d 0x157a231c00705a6) (w 0x147c1d783b51072 0x21dc33683ff08de 0x1d1c2ee87e30fee 0x1e24233877d0202)))) (q (q (q (w 0x11c62748c2688d3 0x11ee3be8d230e79 0x1e141da899308ce 0x11a43c382c308e2) (w 0x1dfc3a9873d012a 0x10941cf846e88e3 0x181442f866d0802 0x17742ef87e310ee)) (q (w 0x15e46ad870f0d86 0x1df408084710ece 0x11a43c3847708ce 0x1dfc3bd87290af6) (w 0x11a639e80950ea6 0x113a238c47b0ea5 0xe7c29d84dd05ae 0x100421283c706e2))) (q (q (w 0x181442f866d07fe 0x17742ef87e310ee 0x119c3be84770b3e 0x10942338470884b) (w 0x1d9c233877d0202 0x1e2c2b985750f0e 0x2a404a846308d2 0x1c3a9873d0efe)) (q (w 0xf2431b42d385a6 0x15dc0d98766884b 0x6ce00382d30f0e 0x2394227ca09001d) (w 0x1e2c2ba876718b2 0x1c15c837908c7 0x214c3c2437985a6 0x223400783b506ee))))) (q (q (q (q (w 0x167c07581070206 0x82c0ea83e688d3 0x4ca1f3c60510be 0x12844d9884f06d2) (w 0x203c2af83370f0a 0xf1c29a853d0a9a 0xf9c35a866107fa 0x267c23482930342)) (q (w 0x1e0c19f83fb0b3e 0x206c492878486d3 0x223433083af076a 0x1e0c19f83fb0802) (w 0xed4010878487cf 0x8245c3821d075e 0x1a2c34488890ca6 0x3ac14981a1091a))) (q (q (w 0xcfc1b4847307ce 0x2a415884630f06 0xde404a87890efe 0x1c39e82d30366) (w 0x1d9a054c0070842 0x21dc51841b38aea 0x6142c985dd156e 0x22840f380eb146a)) (q (w 0x23940078c5b06ee 0x15dc2b987670f16 0x1e1c05482d31996 0x1c39e80950efa) (w 0xde62bb876686d3 0x119c16982b106d1 0x23945e989a086d3 0xbac3c585750ece)))) (q (q (q (w 0x11dc16980071996 0x6ca1f3c0a906d2 0xf9c175878b1876 0xda423b800705a6) (w 0x4f40c140078152 0xb4e15d8c8c8153 0x1a921b4c8290cf1 0xbd449e43e784ce)) (q (w 0x153c1a1859888c7 0x11a60c78a908687 0x1af2238cb6f0ee5 0x14438a447b88a6) (w 0x18ac3e240518316 0x15dc3b287cf10c2 0x1c457f83b70aea 0x114c69f4481843a))) (q (q (w 0x1d4436a870d0ef2 0xc8c240c4810933 0x12b423381ee895b 0x1c4234809519e2) (w 0xb4c5cd800705a6 0x323400344ad800e 0x218457083e689df 0x15dc04a87650f9e)) (q (w 0x15d43e545158aea 0x11ea28ac515076a 0x1c343bc87730202 0x6c67885150ea2) (w 0x1c4191821d063e 0x119c27784ad000e 0xf1223dc4ef1736 0x845358893155a)))))) (q (q (q (q (q (w 0x25e2256c4e90b3e 0x7a44918009037a 0x224c2a784d908f2 0xc5c2cd8597085a) (w 0x13a41ce859f095a 0x284423b8c1c837b 0x1c843e7813d07ce 0x15d42bb86e9182a)) (q (w 0x62c233801b0932 0x120400d44ad831e 0x62c0c78071012a 0x12b418e8467000e) (w 0x1c23d818f037a 0x12b660980068903 0x1c277c18f0485 0x12b623d8481095a))) (q (q (w 0x1c84080813d136d 0x12646a085750eca 0x120425684670036 0x1c23d818f0316) (w 0x1db40de8b988903 0x2ee42508506837b 0xce426c87ab09be 0xdc40ea81a10352)) (q (w 0x28ac10382091422 0x6f43d687d3185e 0x4f42ef869d0c0a 0x1db438a86dd00a2) (w 0x63c04a84810eb2 0x1c42cf847b0316 0x15d43e74051800e 0x2f43bc41bd8aee)))) (q (q (q (w 0x15d43b640bd837a 0x12062ec850a88f7 0x14600382bb00a1 0xc72231c18f08c5) (w 0x12b615d849985ea 0x13a42cb826b1aa5 0x141e003805105f2 0x2c2228ac8111a61)) (q (w 0x1e8c33c82591112 0x114c1db857308da 0x1e9c38986db0f36 0xc7c002809508ce) (w 0x167c4e6850705ea 0x14423184ad043a 0x1c15d800700e2 0xc7c277831c800b))) (q (q (w 0x14028800705ea 0x1b6a002c0070576 0x14540c24051810e 0x32f2277c095095b) (w 0x32f40384507843a 0x68414880eb043a 0x1415a865904ce 0x3ac2564515800e)) (q (w 0x62c15a82670522 0x14c6038818f012a 0x8b436a813d0d99 0x14c41914557972a) (w 0x1415a83030a2a 0x1c1818b9b000e 0xebc53086068a2b 0x75449181a10406))))) (q (q (q (q (w 0x9ac26c8479051e 0x10b44498cb70a9e 0xe742cd85970892 0x874038859f09d2) (w 0x63c2774203863a 0xad414980eb1736 0x13be674876a873b 0x822298c8591a61)) (q (w 0x2e6c04a85310c0e 0x262c101839d0342 0x63c04a831d043a 0x1415a8515063e) (w 0x63c1218071000e 0xad428a831f063a 0x3592101c007000a 0xad410188e505ea))) (q (q (w 0x1662002c007000a 0x8f40c84007869a 0x264a101c31f063a 0x1456596839d876a) (w 0x2541da813d1329 0x14c637586ff0de6 0x1f1a277c4ef1949 0x17663b9855f8aee)) (q (w 0x5da2f4c5310a2a 0x5de12882911872 0xd0c0bb85e91a29 0x7fc00283030406) (w 0x17ae19f87be8bd3 0x25428a85f19192 0x119c15785e88bf7 0x178c52882088bd3)))) (q (q (q (w 0x341c235461f9112 0x19e40ff82430c4b 0xc1418e831f031a 0xc7410e80950c3e) (w 0x17a418282af0c57 0x18d62518aba8bd3 0x1e12210cb2d0841 0x11ac1da84491512)) (q (w 0x1f8c336864b88de 0x7fc00286f50842 0xacc57144218bd2 0x193625187828bd3) (w 0x13ba32ecb2d0e09 0x337c3d344ef88ce 0x178c277467588ce 0x13be33a846b0cf2))) (q (q (w 0x19742ba8b2d0de5 0x13bc32ec6790bc6 0x1c7a33ec1ff000a 0x25430f468d88a6) (w 0xe4a30fc21d0cf2 0x305418f818d076e 0x187c18f818d08de 0x1c6a1c9c2af063a)) (q (w 0x14c428a87cb08a6 0x15dc380451588d6 0x1428a46a18de6 0x279c134451583fe) (w 0x80c30f85150cea 0x14157831d0726 0x1f42101c17703fe 0xabc10143938d1a))))))) (q (q (q (q (q (q (w 0x1de4229870c8407 0x44c06c8539037a 0x14277846b07f6 0xa44514867d03fe) (w 0x80c180826704ea 0x6f6157820305ea 0x1e2a101c5750eed 0x10840de84ef8366)) (q (w 0x187e2ba878a8a2b 0x19d62298d190e1d 0x119c3be896b1659 0x19d40ff80050dea) (w 0x145421081bd0f16 0x10860c68a66837b 0x145604a8d411025 0x25d233ac3050e91))) (q (q (w 0x354545867d899e 0x280a346c1130cf6 0x2322352c309037a 0x12bc2fd46a7867e) (w 0x17ee18481bd0d4a 0x1ab627984e91855 0x1a9a35ac4771061 0x6f425746c5812a)) (q (w 0x28ec57846c78612 0x53422f8beb05b6 0x1d264b684468e77 0x2c9a3b5c2710a71) (w 0xd1c21489fd143e 0x10542088351180a 0x280c3b582891926 0x75a144c3d70b42)))) (q (q (q (w 0x7fc18481bd1406 0x7bc15b82888853 0x46c18481bd0852 0x280c077411b8bf6) (w 0x46c144c2af03df 0x46e18481bd03fe 0x1f42214c3b70dc9 0x1f1a2fdc7770aea)) (q (w 0x2cda3b5c7cb0ae6 0x13cc28c47d3812a 0x46e08d80bc9003 0x204604a83b51025) (w 0xabc409c1ff171d 0x1daa08dc6a50236 0xedc5d7482d876a 0x25943b948318cda))) (q (q (w 0x104462f84149073 0x20fe18189148823 0x19b4235844913d2 0x7fc0758cbf0fc6) (w 0x19e44448ca89093 0x3064224821d08d6 0xa4c0d0883f0606 0xabc41fc8490522)) (q (w 0x29ea08dc6a50236 0x133e17c8c55099e 0x1c12424c10312ed 0x46c425c6f30aea) (w 0x6842ab8ca8910f 0x22242f182930306 0x11bc28a867901d6 0x1b1c0ff8a4a8a2b))))) (q (q (q (q (w 0x1f441cd87c48aaf 0x15d439b87990f96 0x221c0c585568737 0x2546a085148aaf) (w 0x27a228ac5570d8e 0x7fc443818f11e2 0x212a28ac5150d4a 0x145608d8515056a)) (q (w 0x18aa2abc1ff0485 0x18ae1578515060a 0x1b1c315811b0a61 0x18ae1da8b868a63) (w 0x1a9429882b5107d 0xa244b345158a2a 0xc240de81ff0e0a 0x24fa08dc5150236))) (q (q (w 0x204a144cab116fa 0x145408d82b50d4a 0x14c642382068237 0x14c2352c5730f4d) (w 0x75409b86c7812a 0x94464182db1027 0x145417c8bdb043a 0x2e3a08dc2af0236)) (q (w 0x14565ed82430d82 0x20fe60a8453182d 0x310c208896f164d 0x119c621484787ae) (w 0x1f5e0ff87d6910f 0xf02446c4f91625 0x167c66e43c189ea 0x228606b8c389133)))) (q (q (q (w 0x16920edc4fd03b5 0x3414445a58b3e 0x11fe23f84e68513 0xb72273c2ff0e75) (w 0x13ec629473b886a 0xa2614480bc9147 0xea226ac4ed09a9 0xabc64648a9876e)) (q (w 0xf5c42383509157 0x142c4128b86908f 0x231608d8cb49177 0x27a2468c14d0a85) (w 0x1aa43b686b5055e 0x23140ff87b30aea 0xcfc3b846b58236 0x139e273819091df))) (q (q (w 0x7fc27382b50a29 0x25446444e78d6a 0x63c36286fa8a2b 0x1e6c50187ab09ce) (w 0x15dc3b644e78236 0x46c3d784e711e3 0x24262bb86d489cf 0x15dc37949158dca)) (q (w 0x248650187aa9233 0x248e3cd88c90df5 0x30bc38a813d1421 0x248c0c7884d0dba) (w 0x133c04a833f0eda 0x1e6c25789210f5a 0x139c2d0811b0612 0x3d44cc44cf8d6a)))))) (q (q (q (q (q (w 0x1ad642f8b8689cf 0x2312426c2af177d 0x2e1a490c4cf1156 0x46c5cd49238772) (w 0x133c157831e924b 0x24ee2c5878c9257 0x24ac18a81ef1249 0xc8a0f7c92103fe)) (q (w 0x22ac26781ef055e 0x1a6c40741ef899e 0x974007431597aa 0x1a6e5fd8070899f) (w 0x13ec26b41ef83de 0x1c411c894489af 0x24964b186b89243 0x1f42495c5730f95))) (q (q (w 0x2314038493d8ae6 0x1efc11686e0918b 0x3164635844e9283 0x7bc462825f055e) (w 0x46c3b641ef97f6 0x7bc5fd857500e2 0x1c408d87b283df 0x10fa0f7c1ef17f6)) (q (w 0xabc59c48c587ae 0x306418c8b8e92cb 0x2fec42681ef05f2 0x2136660876c83df) (w 0x75c0f780710236 0xc0c60c41d7855e 0x259e2bb877083df 0x15dc3b9496d8f82)))) (q (q (q (w 0x25d62bb877692df 0x2fec0eb49778f9a 0x83455c41d79406 0xf5c1bb874892f3) (w 0x26860a58694931b 0x43429c83f50821 0xf6e1ed8a1904c2 0x3a463c2a9118d)) (q (w 0x112435e42898512 0x1dac07580d91236 0x26ee04a820a9237 0x26ec4e4cd010c0d) (w 0x75448d828d0342 0x9743b5814f05c2 0x1592144c28900e2 0x18cc3fb88370c9a))) (q (q (w 0x193623786790ce2 0xa5c038876b105a 0xa260eb80bd0512 0x3c3b5c37716f1) (w 0x53c588482d999e 0xa24416891b84ba 0x7044a44289817a 0x168427d868d105b)) (q (w 0x197454b42898512 0x75c011807104d2 0x13c2144cbfb0512 0xddc0f38a3516ea) (w 0x220a32ec47902a2 0x3a346c25d021a 0xa24346865d8cba 0xf6c22749e997f6))))) (q (q (q (q (w 0x1d224f4c28913d2 0x3c423837701d6 0x2f456a83d707b6 0x2b5a144c9e90512) (w 0x19741edc1030382 0x21a232ecbfb0512 0x113a2bfc5810afe 0x19742d084fb07b6)) (q (w 0x113e05e83db8512 0x21a232ec3d706a1 0x1dc418a85850b06 0x8a2bfc5750afe) (w 0x75c085839b8736 0x75c1cd47498ef2 0x1de43a4865d0a36 0x13bc115851b0afe))) (q (q (w 0xa2422781d700e2 0xf6c1348bfb07b6 0x5440a7800e8513 0xf6e17188f68737) (w 0xb6c0ea82e311f1 0x343b5444f85c2 0x133c16d44ef9386 0xe6c5d082888aff)) (q (w 0x1d263f683108cbb 0x110c1e384490cd1 0xed457d4669888e 0xda23b5c4a30456) (w 0x254235870f027a 0xddc221844908be 0x1fb62bb878686d3 0x2ad21b4c3690ecd)))) (q (q (q (w 0x128c1bb84430892 0x21a2423c0710456 0x23de224845f11a6 0x110c4f4c3710fa5) (w 0xda4423822b11ee 0x1974038828903ae 0x111c1ee878686d3 0x25459b83710aee)) (q (w 0x75c007876700e2 0x4aa423c3690cba 0x1dac0384a118312 0xf7447b84409433) (w 0x1dc400785770f82 0xda432e82891432 0xda603888470456 0x1bc30e80ed0555))) (q (q (w 0x178c0cf85e50306 0x26dc33c82270446 0xed4237864d15f6 0x128c39487810ef6) (w 0x4dc038827b0f06 0x75c038876b0557 0x1f8c652461d86d2 0x234c326c3110c52)) (q (w 0x52c11581370c3a 0x75c038865d0556 0x27a4599461d86d2 0x8ac3b5800f11ee) (w 0xda4155861d00e2 0xaae0eb82890cba 0x11ac336887d0ba1 0x110c01183c70892)))))))) (q (q (q (q (q (q (w 0x1f1c1bb8931088e 0x19743b981d70aee 0x19321b4c2ab0f7e 0x1edc3c9873115b2) (w 0x60c3f1866d05ce 0x1f8c33689c5012a 0x52c38d80950306 0x1e140388369026e)) (q (w 0x1974155877303ae 0xcfc649802286d3 0x25437f86bf0206 0x1c6c1738b951552) (w 0x11041b8844908be 0x15dc3e383dd088e 0x3c3b981d70f0a 0xb9c410886e8c3b))) (q (q (w 0x51c29c871b0a7a 0x35406e85770f8e 0xda4007861d01b6 0x75c3c280710512) (w 0xaac3df865d0ee6 0xaae0f289a28513 0x2fec144436989f6 0xf4e1e985388513)) (q (w 0x18760f1825d05c1 0x1f82326c45f0881 0x98454e465d867e 0x208627d8b168fc3) (w 0x8d411586e70e9a 0x1c7c1da885d043a 0x1f44221844908be 0x13bc3bb857506ee)))) (q (q (q (w 0x29fc56244ef8f12 0xcfc4f386630b5e 0x18c445b8859011a 0x1d2418881ab0c52) (w 0x1cd43a6822b089e 0x2fc3d287c30f2e 0x187417081d5001e 0x3c2bf825d05c6)) (q (w 0x1f240eb878909de 0x22e433141ab8512 0x111c224837113ce 0x6ac4bb83dd0882) (w 0x1f243d284ef001e 0x6ae0eb82890f86 0xc441158bfb0e99 0x11244f386790c66))) (q (q (w 0x13be58182e31562 0x13be277869512ed 0x25da346c61d0d19 0x3c086868d1926) (w 0x1e243e481ab09de 0xe6c0d5c1d70512 0x2e1c3298b4a89df 0x1232346c22b012a)) (q (w 0x11cc0d0821d05de 0x13ec633821b042e 0xcfc50b868d0e9a 0x1cd413d87a5076a) (w 0x2632177c7c30f76 0x10fc198893701d6 0xb9c17783d71226 0x184033814b0e3e))))) (q (q (q (q (w 0x75c3c487c900d2 0x68432e830e85df 0x1e941488295052e 0xd443e181d70f12) (w 0x14ec38f847305ce 0x36c06a80dd028e 0x15d43e882ef001e 0x6ac277877712ee)) (q (w 0x6ae0eb82890f12 0x25c6274289895e 0xbbe30e800e85cf 0x15fa277cc4f0dc9) (w 0x9ac598457f960e 0x30742ba88ee8c3b 0x1e2c229870e8cbb 0x1a563f786788d1b))) (q (q (w 0x1cd606d80dd0a75 0x32023a6c3f3138d 0x2cc07380b90086 0x8ec1738073012e) (w 0x2e61e684248167 0xa32073c10d1925 0x15341e9428d84da 0xf360868b5885cf)) (q (w 0xf4e41b822b10d5 0x166c29e82e310dd 0x2d603d80b4884b 0x103a3ddcb6d071d) (w 0x32c426c440f86ba 0x4b413781328fdf 0x9be49787528267 0x2543c18c8f0ea5)))) (q (q (q (w 0xbc0158412908f 0x22e604286e890df 0x2d3a469c0850bfd 0x20c423648ef8546) (w 0x23de00285a09063 0x19da2e2c3b70b89 0x3cc35e46778722 0x268e1a3883c931b)) (q (w 0x6024f4c23b0431 0x8ec1e04a1990ea 0x287e2748be08783 0xda465c10f1195) (w 0x22c435d4a218342 0x28a633c866d0d77 0x1e12190c18d0641 0x2434189483b9076))) (q (q (w 0x28ee0dc8b289463 0x127a525c8c10bfd 0x294627e834b0372 0x2e7252ac0f3197d) (w 0x2986187821d05c6 0x29ae1cb838b10cd 0x1d621f7c3ef0e99 0x1d7a3a6c75f13ce)) (q (w 0x335253bc7bf0352 0x21d465f4a7b8456 0xc4a545c0f310eb 0x6a45454a6194c2) (w 0xf0e1e180b69523 0x2a76576806718a9 0x215255dc7e5194d 0x2ea4148485585c6)))))) (q (q (q (q (q (w 0xac10d4ac584a2 0x2b5e12e828b001e 0x1c256cc02b18c5 0x189c1fe4add842e) (w 0x2b7e0d481a68c4f 0x1d72570c8790805 0x70a575c79f11ce 0x323c3cf41c3805a)) (q (w 0x26b45c34af18eae 0x1f1c3e08c3d010a 0x6124d6c6e50f46 0xed43d74aff810a) (w 0x8740ed80709607 0xc44653830f052e 0x4f41188b66960f 0x2c2604a83aa8463))) (q (q (w 0x2742585c3bd0149 0x297c0bd4b139182 0x2c8e214846e94bf 0xc4a593cb710975) (w 0x119c1e64b2997ea 0x1260248184879b 0x2cc6004800d0225 0xfa61f480c10c6d)) (q (w 0x12c0fc8015039d 0x28c0528183018a 0x2d7a00ac083030a 0x31402a801f038a) (w 0x6140c18209040e 0x260a025c5e31112 0x1542d740a589ea 0x82410380c5003e)))) (q (q (q (w 0x1f8c4038cbf0306 0x19ec1a8401f812a 0x12c18841cf8016 0x602025c6330626) (w 0x306076811d0182 0xd520b1c1630411 0x4aa0fcc6331112 0x5ac0b4831b015e)) (q (w 0x5ae5f580bc82d3 0x1e8a1aac29d0ec1 0x18de0758973082a 0xdc33181b90f81) (w 0x1c0420c803d0f46 0xce42f188b70c6e 0x26a433c866d01d6 0x1f4038846f136e))) (q (q (w 0x1ebc59b87d3076a 0x24443e38a2b0dca 0x51c1b88137001e 0xcd419989130c9a) (w 0x18de1f6816b07ea 0x2aca33dcc330cdd 0x1c043d787cd1a06 0x2e424c1c419082e)) (q (w 0x1f044668761149e 0x19b419f85e310fa 0x1c423789a90cf2 0xdac3e387d3076a) (w 0xdd419b895106be 0x1ebc3d1863706e2 0x1d2c3e987c69457 0xb840f184d10a26))))) (q (q (w 0x132c17044d186e2 0x37c19b836b09a2 0x2f41ef843d06ea 0x208c3d78a2b02d6) (w 0x18a448740df8c6e 0x5ae2ee87e30fee 0x294433d44cb8552 0x131c038800f0f8e)) (w 0x32fc22083d912a2 0x137c3d78181026e 0x4d1871a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6044886001461046055642087851098151),(2,14966702233),(3,76473745668169972097417368),(10,389328223537849340062758766730645495627793),(13,117660227911766),(15,15238852613418789494818),(16,139104395854000),(17,117660630597718),(18,66800826302568819349110920),(34,139104395681975),(36,216198623455789070),(37,1072086299601892661888882589710),(38,1139547611231649980),(40,963849490866233359),(45,76472675504782428916056208),(47,391843957598208026),(53,133605092581515),(55,14942159963120948363279),(56,1425454),(59,166029410197518),(63,1292624905967648790),(64,1589801458478759958),(80,544997684231807032),(82,1121528813870252208),(84,157234122432526),(89,596739995343826685928989139083),(90,515044717463179285298995609736),(92,19109680895795185690677187267669344262),(94,16913416378),(96,1288183428814151699),(100,1022572930636004262534762217506),(102,34457485285851971472023562),(111,4908892835960073881051815801340018),(112,132505379938449),(115,1094492919233200275),(119,8966153550553824026798),(120,123615100178949695544115210),(124,16980517069),(138,117659959230615),(139,139103389196475),(141,106115153797167),(148,3210026235790281293849),(151,100615582834826),(152,1121523314298642585),(153,972865490711134344),(162,102814874558598),(164,96723363809133160428929071),(176,136905506881689),(177,91280651564806763794784270),(178,122610379088057),(180,3914960663802055172129359112839309),(181,10589570629969407123512),(183,138555110080632),(185,6789122481387425939592),(187,103366643876023),(191,463918592119980049),(202,1085490119501545617),(207,1819509227992186914),(211,16624574905800796888285198),(213,74962256289212361784475745),(215,10846928735012546469894),(216,10847144907794660253702),(217,105565599539264),(222,1004403328727646255),(225,126456052375695),(227,7302553858654636807934968194465862),(231,69521425950584441463292051),(235,14899749047),(237,1040432681274704047),(238,871547268674304293575317798940),(239,1342104577746755594),(240,1049458024551973016),(247,139101174423728),(250,1693419987324641335),(251,139104530219195),(252,130872972157190267312922638),(254,133603280773274),(256,138554707198038),(257,136351925117048),(266,23689642001),(280,292766414593564686),(288,139100771770507),(294,34458075451054093767082002),(295,1378164162030886930),(308,138554572750960),(311,9150449851754151936057),(313,13097638688033935319074),(319,86322065784966),(324,9150621010532305518689),(326,851280946833703062),(341,130857051742347),(342,139104395690160),(361,139101174235289),(371,1139544310817661106),(373,139104530260151),(375,6899906538516784431238),(377,307039355139028683867243692060),(390,16980476089),(394,4464634545524142039088),(400,869298093920854161),(407,102816619372694),(414,1139547611231625431),(417,1139544311354327223),(422,9187577548526832779416),(423,122608969900166),(424,8486502191235264069766),(426,8929043853335708835897),(432,133606300901577),(433,14905428604010761609222),(434,133605092892873),(435,9150404801458388541468),(436,15168037003),(441,181424519471114),(444,105565599457344),(450,61151628041330302333717630304372506634),(451,1540295401709166614),(455,133605160050886),(457,9298275991627162722397),(458,139104395690141),(461,12550627462),(462,19261169761),(465,999917328870719511),(477,134156727894201),(479,138550948528144),(480,1085494517279613073),(481,594272881453273220781851115656),(486,1035946124077326470),(487,1522279351851835410),(489,4169256925423617753102),(493,226512079429680),(499,16309305533),(500,16617236399593237087901235419493253126),(503,8486502194534135013576),(514,1121530463943147702),(515,136905507012824),(517,9187564047075007463600),(519,8191327264458147504329),(520,74961592138866218084008086),(523,136903762043084),(524,119311441690777),(528,1085473625686122641),(530,76473598058191879439654968),(532,1089950282312065105),(551,56523849801464234482458638),(554,93698687838172068329078806),(556,136905507012792),(561,106115422691473),(564,1085473625417654417),(568,8855274904080005603375),(570,23757471843),(573,12483272800),(575,37480722217142522764345388),(576,1292595222442278960),(583,133606300901530),(588,106115422945456),(597,1085497268072161425),(598,9297861653862830751758),(599,1974494),(606,1139516821147566234),(613,10589570629969407123481),(615,842273747645841542),(616,26127163149157825726642508055803533165645743931414),(618,1139534964297646235),(619,129757540114602),(621,1099011913835569335),(624,139104932790425),(625,122060556353741),(626,1071983720075436198),(627,1288077326143430681),(631,73148904205551995882192912),(641,35738087718959),(643,97309933486102),(650,47833453813785),(654,1950157048700657686),(657,93696068076206599713513494),(658,1860049875002777687),(662,8965964399367662289030),(664,216198623455821838),(672,1693419988063002680),(673,869297544366366874),(674,1675407238955417684),(681,1139547609755197624),(683,131953274781743),(687,133057014005819),(700,224308694499386),(702,37783396483986388673069136),(703,6936818045462168944774),(708,8929224051753341321418),(709,188022327369750),(712,24763965520),(721,14351864145614343323654),(722,8228076619823022727334),(723,14647012050793696149510),(724,1747451633954258978),(725,282280554242609088729612304402),(726,14942159955973048975366),(727,15089733908562725388294),(728,1842027226129039394),(729,3449143),(730,31435871654542306642878486),(731,3514655),(732,3547451),(733,11179569179659203969038),(735,3350793),(736,3481873),(737,3514641),(738,53332488175633),(739,3449113),(740,3514649),(741,3547417),(742,3186971),(743,163425615864559321056148537350),(744,188023401275474),(745,73148129617964379319517330),(746,106115489988761),(747,102816082411559),(748,133057014612080),(752,1121530462063755417),(753,3547423),(754,1769969632091111458),(755,1787984030600593442),(756,139104932790455),(757,1080990361923018823),(758,217711624732730),(759,8228094636420488282251),(760,8855473044873369821198),(763,3186987),(765,138555109621880),(766,219910647988282),(767,157233853964302),(768,1612380482799722566),(770,3481903),(772,34155991687194967395319822),(773,3186995),(775,1819518576525467666),(776,3055923),(777,1288147153387192367),(778,1085497268072161446),(781,3547447),(782,16980345011),(783,138551350526011),(784,3416379),(785,1693419988129865753),(786,193531027005537),(787,3837386691975114801222),(789,12322934004627232448526),(793,3547457),(794,4464621029226963140625),(795,599230082514657455630240006258),(796,222109671243834),(797,307039356319737415769300418588),(798,3285347),(799,14942313105852063088706),(800,15052993570294320398402),(801,136905506832571),(803,9335174029561080512725),(805,1585406169941024832),(806,1139532765609566362),(808,43985431379982),(809,3514703),(811,3187027),(812,12685074598),(814,1135033562417520711),(815,1139547611231781084),(817,12322934004627232448586),(819,16175087821),(820,8191264180520675368982),(821,1441187618846343197),(823,62129655578721),(826,1139516820946133137),(827,1085498366912733360),(830,8966194095595055407275),(831,117659421818895),(833,139104530301141),(834,2941263),(835,9335137990867450216649),(838,9298023790046486437952),(841,102816082608270),(842,194075681103928),(843,34456821090471478885957638),(845,1818670),(846,3481969),(847,4464634531228745654297),(848,133053390454808),(850,138552827338838),(851,56630687506446),(852,100617327452256),(853,139104597016733),(854,1139543212044009646),(856,544999333096554552),(857,157788039610424),(858,1914086472320417806),(861,15976740386917927280662),(862,508960090381213718),(863,40686628061198),(864,16175128798),(865,123623216985055448724119566),(866,56630687686681),(867,26391433527322),(868,122060555894859),(872,1589832798117167152),(887,999910181373714586),(900,194069641224206),(913,1139547061341593814),(922,133605830647955),(925,995407130697097386),(930,15089945614032249954338),(931,157236001693710),(932,2398346971951317467174),(934,1585399022444314678),(935,121510599155912),(949,4464621029226963279919),(989,8966158070098450612428),(1001,62128917135407),(1002,436899746758737942),(1003,1080969473349263407),(1004,1504264404458881094),(1005,14832836817),(1006,1360113478899417105),(1007,3383655),(1008,133605830877331),(1009,3383583),(1010,2629919),(1011,21542158358),(1012,8523265060698026549423),(1013,1117019159009239136),(1014,133053792387131),(1015,9298240007915624022157),(1016,2941215),(1017,157784281120816),(1018,102816283074587),(1019,3449209),(1020,176479737282616),(1021,1445722008624889912),(1022,4464634540573453647920),(1023,1117012018828288152),(1024,132506722107568),(1025,133606233923782),(1026,8781690611216795689130),(1027,3383599),(1028,8523395679932774531207),(1029,4464621029226963402808),(1030,544999333096456248),(1031,1693419988130340967),(1032,62128916914198),(1033,94018646442031),(1034,7084297404314104045593),(1035,197368176230422),(1036,1094477526137757862),(1037,3481959),(1038,4464580488031405129753),(1039,103366643826863),(1040,96768768483467),(1042,3023183),(1043,102816351076506),(1044,29058351118),(1045,37480722248663320230166562),(1046,73450729886136376067539078),(1047,123314123386407213708361757),(1048,3579082725450802405390),(1049,828762948495417479),(1050,12550750362),(1051,1441214007528063023),(1052,1080982122230399088),(1053,8855301932278463569979),(1054,8191322754810400415879),(1055,9297861653862831333457),(1056,1094477525801844870),(1057,1121530463271854264),(1058,98416425255046),(1059,69520318997255801788555286),(1060,101167351931027),(1061,138550948593688),(1062,16241868896),(1063,139104396050640),(1064,1139547611231568050),(1065,1139543212849643722),(1066,851216066922332174),(1067,1121530463808848073),(1068,3514721),(1069,4169401060404111015983),(1070,29319845686888028321480733),(1071,3481935),(1072,31133049948863736691679246),(1073,157786428899408),(1074,10537361542),(1075,129755929600175),(1076,436899745752383536),(1077,1445681871819423758),(1078,3383607),(1079,999917878961627271),(1080,2398346976349900914710),(1081,2810167),(1082,252231818856939542),(1083,3449175),(1084,2810143),(1085,157785757630486),(1086,3383639),(1087,9335174031760305217724),(1088,1292563883072307222),(1089,8486326530506415587462),(1090,1292563332980850710),(1091,133605160050823),(1092,3547439),(1093,2810191),(1094,133606166577322),(1095,9150548936445525671993),(1096,1040432131183337622),(1097,16980353224),(1098,2892119),(1099,1116998272918749241),(1100,8228076619823022727303),(1101,963876435813646394),(1102,14315123807345938333762),(1103,1139547611231617208),(1104,103366643605651),(1105,842269348726972551),(1106,1139516821147631770),(1107,846779546229497995),(1108,1504255606821888014),(1109,139101174423712),(1110,1121502422637977753),(1111,1085473625686343855),(1112,227053110976534),(1113,133606502359210),(1114,2398346971951317434382),(1115,3383631),(1116,138548129792015),(1117,34155991790799201516257294),(1118,9298280537558256320614),(1119,1139547611231748312),(1120,2744607),(1121,9187528005075795230806),(1122,1094496770007425226),(1123,4464621029224815648793),(1124,47833453633550),(1125,8191327264457543311495),(1126,1044962120432017583),(1127,1040432130981970062),(1128,106115422896285),(1129,157233853964305),(1130,8929061886975671803965),(1131,13208413754460270542886),(1132,292764765326065678),(1133,7563885732483294199948),(1134,8781492448984833335435),(1135,216198623187353614),(1136,9150670558927857172656),(1137,1035930179346415643),(1138,842274297670213779),(1139,391843957598208014),(1140,1441187618644942865),(1141,103366643761203),(1142,12550873242),(1143,589329282504743856253903773718),(1144,12483190880),(1145,247607956756593337525648572422),(1146,1693488165703065656),(1147,15973335193),(1148,2398346971951317467150),(1149,1116976274834137143),(1150,1139543212379734217),(1151,62128916742166),(1152,13208332681418425950255),(1153,130857051480203),(1154,11806461178466844139537),(1155,1693419987928932408),(1156,102264246001680),(1157,1139532765609959624),(1158,1116992773347090489),(1160,139104597450972),(1161,1139532765609935048),(1162,133053390389264),(1163,139102986403957),(1164,102264782872600),(1165,102816619552915),(1166,16980476124),(1167,1103514963975757970),(1168,132504104468526),(1169,12322934004626560786446),(1170,25300221966),(1171,1139544860908855483),(1172,1657454966879428688),(1173,138554572169328),(1174,1139543210836107409),(1175,1116998270905163831),(1176,133605092835482),(1177,3449191),(1178,999917328870465671),(1179,8191349782456284315798),(1180,1071983718196101225),(1181,188030850195478),(1182,138555109081203),(1183,122059885076619),(1184,8855473062466562695215),(1185,2250768520160596934678),(1186,12953452704),(1187,9335174029561080250551),(1188,1094477526070509718),(1189,136905573728361),(1190,1094477526070542490),(1191,13577312604388260847663),(1192,139104395927756),(1193,119311374540934),(1194,193521630584849),(1195,4169450602750603173935),(1196,1094496769738989718),(1197,139103120760986),(1198,72846562344924362912047160),(1199,999917328870744214),(1200,13208332681419566800943),(1201,29058318350),(1202,106115154313373),(1203,126456320385126),(1204,47834258948118),(1205,19261038684),(1206,133056343523430),(1207,131953878524016),(1208,122059885224090),(1209,157236001456153),(1210,136351925076083),(1211,136355683713144),(1212,76171182144857986599084199),(1213,134156727935186),(1214,252231819058135054),(1215,133604824416456),(1216,1441220604597829661),(1217,599228571172856895382741327932),(1218,132504104624303),(1219,23019135056),(1220,436896997980028950),(1221,869298094524833945),(1222,4169401060403439853593),(1223,931027632500577751654765961241),(1224,16443203754),(1225,19261038672),(1226,53331682869262),(1227,6509772817),(1228,157234122432534),(1229,47833453641753),(1230,118211661627592),(1231,139104194674893),(1232,133605092466827),(1233,8191322754810601742471),(1234,138550747488352),(1235,3514711),(1236,53331683262534),(1237,1544765462205054998),(1238,73148867559786017358495766),(1239,102815746965565),(1240,134156727894231),(1241,139104395927753),(1242,47834258915342),(1243,53331682869270),(1244,1121530463943065810),(1245,166029410254886),(1246,47833453641750),(1247,47833453879322),(1248,61057026490673648194666635),(1249,1094477526070411403),(1250,23623114825),(1251,8486502191785355919560),(1252,20334911585),(1253,9150670557827942711496),(1254,869297544769020057),(1255,9150679567226287751366),(1256,1504264404458881038),(1257,508966138500882524),(1258,103366643826845),(1259,136905506832567),(1260,23624130657),(1261,563003284097794077),(1262,869295894964674705),(1263,999917878962176135),(1264,134706483708114),(1265,157239760052279),(1266,508960088569380912),(1267,193521630584924),(1268,8892402596457726746766),(1269,544999333566357584),(1270,16309305554),(1271,1585335794821365789),(1272,16309346514),(1273,8781695141208057888968),(1274,508963389251969106),(1275,1139547611231781064),(1276,157236001693722),(1277,13208413754460270772294),(1278,14832697501),(1279,71939609680746622754275463),(1280,136905506963639),(1281,1892574),(1282,139104933011682),(1283,1139543761531543739),(1284,133603213631627),(1285,53331683229710),(1286,436899746759131150),(1287,53332488568849),(1288,55616380669045303128760456),(1289,999914579554689163),(1290,114905475268678),(1291,436896997980028953),(1292,252231818252861462),(1293,14228742344),(1294,1396163716999209010),(1295,139104395796656),(1296,7305586271207541497895),(1297,544999330948808729),(1298,19193348113),(1299,11806425149669825175577),(1300,1589803107813351446),(1302,1139543211641413819),(1303,1139540462862344379),(1304,11807033199947460124720),(1305,8523395679382683443335),(1306,133056746307754),(1307,238048629981240),(1308,1094496768799236243),(1309,8781690607368437637255),(1310,999917878962077719),(1311,8781442908838840983698),(1312,12655605966224876904504),(1313,277330306866276256178097160226),(1314,133605428494551),(1315,86749319959964239933218841),(1316,968358042658816138),(1317,184171888844814),(1318,139104597278905),(1321,122060555313227),(1322,157233854144537),(1323,999917328870269063),(1324,193522435891229),(1325,28790497360),(1326,113652309244507547402813512),(1327,76471937635019480533991564),(1328,96722847061618768717815864),(1329,8892402627248079315142),(1330,8928926761944420720733),(1331,1085473625686147217),(1332,1085498367919333575),(1333,121509793718447),(1334,3579082717203458818077),(1335,8892402627796627103889),(1336,100954161410866409458188302),(1337,133606502359242),(1338,1139544311555875029),(1339,8855473083357954695207),(1340,139104530219186),(1341,1360149214235320362),(1342,2028404383865780406318698835558406),(1343,183624683593798),(1344,7261830577983853547571568783458310),(1345,1012735900393173226457181380626),(1346,12619095225769386475590),(1347,139104597409985),(1348,16980517084),(1349,252231818856939545),(1350,1121502422705299632),(1351,122408351372412926619615298),(1352,463901551636111385),(1353,1094478076094660755),(1354,62871706699349633019265160),(1355,23623245921),(1356,4612231005113952993336),(1357,139104597278907),(1358,1094478076094898315),(1359,8892375605650314936494),(1360,139104395952245),(1361,12282282134),(1362,1974487),(1363,21542740060),(1364,4464548965583463874585),(1365,9335119975917305544858),(1366,139104395952333),(1367,16242204894),(1368,122060556165259),(1370,508963939007823920),(1371,120960373448843),(1372,1135039063466459306),(1373,1292595219824869423),(1374,826968127563246703680042491922),(1375,136903761952921),(1376,139104932954299),(1377,1121502421899804825),(1378,102816619511958),(1379,1139531666232508604),(1380,1441220604597854264),(1381,1139540462862344349),(1382,139104932921527),(1383,139104932823227),(1384,1892567),(1385,563016480116449336),(1386,1949911),(1387,589315982734222566295573029002),(1388,8781474434036232544391),(1389,136905506881719),(1390,1071953479747092526),(1391,31131869222130632009891854),(1392,1292580927314640918),(1393,139104932790456),(1394,139104597016685),(1395,157233853972505),(1396,252231819058159630),(1397,69521130654015936266649614),(1398,1094478076094898330),(1399,139104530301116),(1400,569517102317626487904107937806),(1401,626472924403076050965243756749),(1402,106115490054193),(1403,508966138030718993),(1404,136904768463032),(1405,508963939007725616),(1406,9003105600339402604630),(1407,19193315345),(1408,116009685147786),(1409,133048558297169),(1410,1071986467243679883),(1411,11806956639300933394492),(1412,183623811121199),(1413,82211125134830995513655304),(1414,122105197422657603369189401),(1415,2515266397298923036788905084207132),(1416,102816284008602),(1417,1292595221972467726),(1418,102266796220470),(1419,1071953480082661515),(1420,1445681871819456526),(1421,15089733922307694616582),(1422,14315123796898765725730),(1423,8781672607813335302286),(1424,14905419607257471377442),(1425,1585400119405985889),(1426,139100771664029),(1427,8855486620552499224726),(1428,626454483561325360477209296944),(1429,103366643802266),(1430,157236001628185),(1431,133606166700245),(1432,117657945956491),(1433,122060556288147),(1434,133603280773290),(1435,62128917135374),(1437,1094501717608415436),(1438,1094498966815457414),(1439,136905506963643),(1440,103366643761299),(1441,27649646684),(1442,8006855301971831169081),(1443,1139532765609918618),(1444,1441218405574606903),(1446,8191327264457341853834),(1447,589329282504743856253971128342),(1448,114912589840528),(1449,1040449725516693654),(1451,6899906535768877908119),(1453,133605831139506),(1454,16309305559),(1456,1040432681274695830),(1457,64684099083895969310842941),(1458,71939609680754869359984774),(1460,11142297321521979711502),(1462,1040449725651321031),(1469,138554706690072),(1471,1035927976296177703),(1472,9335146998065966678170),(1473,9187564047074940698790),(1474,96218408665227),(1475,1504258906229702670),(1476,102816082534554),(1477,1657386792259166225),(1478,134705141104736),(1480,188022327492663),(1482,1080966175620202523),(1483,8929021365024385925136),(1484,16912220219),(1485,16912957536),(1486,8781496958631842013354),(1487,133605830893746),(1489,1094505566838505638),(1490,1035945574924869696),(1491,1094505566905884838),(1492,12550873258),(1494,22482264144),(1496,139104396050608),(1497,73450730043779953600913542),(1498,968374537145409671),(1499,23623114769),(1500,127558852591782),(1501,1139547611231781052),(1502,1035927975692394550),(1503,106115422945440),(1504,133603280773295),(1505,106115422830752),(1506,1071980969685639343),(1507,67103352950441142543122578),(1508,8523413698176957669511),(1510,139104060244156),(1511,1121530463741853880),(1512,122060555919499),(1516,391858252927287366),(1517,1139516821147680944),(1518,1121528814205984944),(1519,132506990543024),(1521,914332989407846546),(1522,139104597450940),(1523,12550643758),(1524,139104395681977),(1525,999920077649698973),(1527,133606166700233),(1528,136905574211810),(1529,139104933011687),(1531,136355549880529),(1532,8597218688323234226386),(1533,1818799),(1534,1071953480082833547),(1535,586850076478031976435410927754),(1536,6936818041062713122950),(1537,122056126210131),(1538,102265051635847),(1539,16443203759),(1540,139102986543292),(1541,1080963972637270070),(1542,7969822190145430036616),(1543,9187397371002807853192),(1544,119311374590104),(1545,139101174431920),(1546,1134986279256858705),(1547,702640713217220636),(1548,106115490046128),(1550,1135033558256771143),(1551,74962293209700666021634215),(1552,9150666055327894225062),(1553,1044962119425318983),(1554,9298276032309361516649),(1557,1071986468854382766),(1558,9003105614086855344295),(1559,79172421288017),(1560,1040432130981740683),(1561,9150675058121249792105),(1562,1071960077957988527),(1563,819740354534367366),(1566,1089950282312196177),(1567,103366643802269),(1568,103366643810479),(1570,15089733908563463725062),(1571,999920077112828061),(1572,1090001967546941610),(1573,6789226074074460078218),(1574,842274297670394009),(1575,1085463728873414798),(1576,102816619511965),(1579,842270998262898835),(1580,1094477526137757831),(1581,102816686727318),(1582,842274297670328455),(1584,4464634545523403456529),(1586,846779546565165203),(1587,124258371362986),(1590,1040432681274720431),(1592,8781492448984833540251),(1593,11437499272096421175318),(1594,139100771729562),(1595,103916131205270),(1596,101167352037523),(1597,139104932995265),(1598,139104396001450),(1599,1139547611231748280),(1601,1139516821147631786),(1602,1139544861982597307),(1603,117659959230487),(1604,963872585039691799),(1605,8486186851289478258711),(1606,139101174431904),(1608,9150620988537844391975),(1609,133605092442262),(1611,183623408468015),(1612,1504258906229653551),(1613,1396163716999208998),(1614,25233924197),(1615,14351864157160289263626),(1617,1139547061072363632),(1618,19193520154),(1619,1441214007528095791),(1621,132507124736170),(1622,1441187618913443865),(1625,1121502422369714342),(1628,16443203767),(1630,26391433494550),(1631,19193520150),(1633,292764765258956817),(1635,139100771704989),(1636,123315045737123898500644930),(1637,1040432681274515591),(1639,102814740267142),(1640,103366643630227),(1641,102816686727191),(1643,11843372707403870634032),(1644,1360143716006101039),(1648,134156727500947),(1650,1121530463808970936),(1651,136902151209120),(1653,1396207697397170198),(1654,1071953480082833423),(1655,16175055023),(1656,12953297049),(1657,1585405616964206689),(1658,644050484868808726),(1659,139104530342076),(1661,963832448436281361),(1662,16980533405),(1663,139104530170013),(1665,21542871137),(1667,16980516957),(1670,292766964819116057),(1672,12550791322),(1673,1139547611097522352),(1674,133055269781590),(1676,12550856861),(1677,12550619182),(1679,100617260572822),(1680,292764765326270486),(1682,1292558934397468686),(1683,211692274780913678),(1685,1103503412861607992),(1688,1585405617769676897),(1691,53332153016342),(1692,1000285777286424599248549101582),(1696,131951059804241),(1697,1288132309711970321),(1703,1914091971287982128),(1704,4169450602748791193647),(1709,16980074653),(1710,102816686727303),(1715,193528878342224),(1716,9298239962829606625341),(1719,133055269281878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ac33dc2710521 0x208e18782e30b32 0x1fdc42c81dd0ac5 0x1d84411862d0c62) (w 0x5ac26880eb01e6 0x5543ca87b90552 0xd4c3e687af0af6 0x10643808637066e)) (q (w 0x77606f891d071a 0x47c009804f07d1 0x172c2ff8181023a 0x1ac435c83810bc6) (w 0xa8c0798563101a 0x75c2cc87610a7a 0x1c040ee8787060a 0xe3419b841906a6))) (q (q (w 0x1e543dc87cd123a 0x37c3d786370e66 0xd4e1ba841683bb 0x1f1a0eec0df03ba) (w 0x2cac3a587d3095e 0x2aa21c6c7af06e2 0x1e1c268c2a91532 0x1f341c682e305ee)) (q (w 0x106420b87010f5e 0x1f3c05e814d06ea 0x2f206fc0df03ba 0x340c41b41dd988e) (w 0x1c043e382a9071b 0x16823e9c41912a2 0x208e51782dd098a 0x12c351894f0f5d)))) (q (q (q (w 0x1ee42cd84df012a 0x1e1c11587330f2a 0x1f1c595874b1046 0xc42411cc0912a2) (w 0x18a41048313161e 0x14c42ef87e30c0a 0x1a6c11580950306 0x1ccc3dc89510f8e)) (q (w 0x208c09b82c30af6 0x5540ee82ff1812 0x13144c8482381be 0x1e1c51785990b42) (w 0x37c0ee82ff1046 0x243e07988109047 0x1c043d781d70ec2 0x13b427484190f8e))) (q (q (w 0xc145fd859b0e96 0x18dc06f858903ba 0x1ebc3e987cc9457 0x13b451a47d3882e) (w 0x1f4e3a581e90fa6 0xed417189171019 0x1ebc3e682a91306 0x106420b87c70e02)) (q (w 0x2abc4cf491792a2 0x1e1c3e984fb122e 0x77441185891456 0x37e5e8863701be) (w 0x110c1e884d5066d 0x7764498467087e 0xf6a26ac5590b29 0xdfc320859d003e))))) (q (q (q (q (w 0x142c284835709be 0xfc45818b090752 0x12c351865507c2 0x1e54399822b012a) (w 0x4dc22143578f72 0xdc451a81d50a62 0xb3c2bc43db89be 0x178c00f82070306)) (q (w 0x142435186991112 0xea4399879507b6 0x18de1da8a0a87b7 0x15162a28611049d) (w 0x18462ee85b31935 0x1f0234cc22d0fb9 0x100403e833f119e 0x19b42f1887d030a))) (q (q (w 0x314438e47d38cf2 0x3d43e987dd94b2 0x208e0f187af0e02 0x15ec05e81e30fb9) (w 0x245e4c8856c8fbb 0x3c4c1c4790555 0x167c41988e516c2 0xad44c08786933f)) (q (w 0x314438e899f052e 0x19e43e9863301d6 0x78c3d188230fba 0xad62bd80bd08ce) (w 0x33d23eec1e31751 0x233c1718787043a 0x11e416e84bd03b6 0x3c07582ab02a2)))) (q (q (q (w 0x1f7441988e5133e 0x18fa155c1e30b3e 0x34dc2358451089a 0xaac38080f50fa6) (w 0x2c9431c87a30e3a 0x1f3c3ca87b908ce 0x1ebc0f182c3056a 0x19bc0ed8c328557)) (q (w 0x1f1c26f82710aaa 0xc1c544859b0b32 0xaac05e845f0f5e 0x16642248aa8856b) (w 0x9c413687010f9a 0x1c02228c2b10566 0x1f04424833f1336 0x114444c81db001e))) (q (q (w 0x23544cb86e5162e 0x1e8c2cf81ef0f0e 0x4f405e87af08ce 0xaac3ba82b50e3a) (w 0x29b44cb8b96856b 0x112422f871d027a 0x16442844451843a 0x24743e384df076a)) (q (w 0xad410e84511512 0xaac3ba80bd0f5e 0xad643e83fe8557 0xeb212ec25d18ad) (w 0x2b6408944519116 0x18e601586928b23 0x20c23e9c8250751 0x6f43bf4823876e)))))) (q (q (q (q (q (w 0x14b60a2852c837b 0x20962cf81bb13fd 0x17a418cae1030d 0xdac2b5405f827a) (w 0x9be486826e9133 0x1942472cbf90ad1 0x10fc5a38371026e 0x100c52983ac933f)) (q (w 0x17742ef887710be 0x1afa4ffc7470202 0x20c0c14a0b826e 0x1db433587149457) (w 0x2ea42b64a4f8efe 0xd7424b4a518aaa 0x3d41ff435d93e6 0x27ce2cf8c20892f))) (q (q (w 0x178c18787f512e5 0x99c29c47f58c66 0x3d457f4a5384ea 0x1440c14a6d8dd6) (w 0x3c0a28cd09533 0x53467880229567 0x1fce3f9818295b3 0x1594189850108dd)) (q (w 0x1f8c3fb86290cda 0x25402545018bba 0x740278a7c961f 0x186c0c28283050a) (w 0x11b43ea86790bc6 0xb8c0f981750892 0x6a53ec313061e 0x2ea592cad91712)))) (q (q (q (w 0x11243ed846b0d2a 0x5c40398ab28d2b 0xbec0c48ad901ca 0x89453e40738036) (w 0x11b433c86330626 0x2ec10e8d2094fb 0xaec3be8a7d075e 0x1e34395879d052e)) (q (w 0x112407587410eae 0x2b640ba8073007a 0x6c17d8189164a 0x223c34a40bb8f36) (w 0x2ec60689cd0efa 0x5d40b88399181e 0x2b6400d82fb0f36 0x394039803d0312))) (q (q (w 0xaec34a877c8177 0x5d4095812d052e 0x1cc01e80bb01ca 0x2b6400d82fb0f36) (w 0x35c16d40738312 0xbec01581450232 0xbca05dc0730036 0x15940f981cd0b02)) (q (w 0x18cc3fb8313061e 0x11ac35886790ce2 0xaec14b87a50efa 0xe64053812b181e) (w 0x1e740ba81710892 0x6240aa82c30e56 0x1cc00d82fb0f36 0x1ce56c80e50176))))) (q (q (q (q (w 0x1be2053c26d15f1 0x78c62740bb80e6 0x4b615e84588257 0x2c620a2c005084d) (w 0x5c61158837012a 0xf9c16d84390a75 0x11dc501839984b2 0x70c10944598036)) (q (w 0x10e429c41c3842e 0x78c12c89911622 0x4ec64f46958036 0x1e343958af10306) (w 0xbb42d48a7d8eae 0x1be42db80730e26 0x22d414d82990c0e 0x1df411583d30412))) (q (q (w 0x6a4241872b0f3a 0x263214cc7410eae 0x8745ed87a708a6 0x1c4c37c8c8715e2) (w 0x2efc3cd818d031e 0x1d5c241801b0532 0xea14cc67f0e82 0x2c2c30481d306b6)) (q (w 0x82430385c3077a 0x29f42de879b045a 0x6a410486070b6e 0x19fc57880f301fa) (w 0x1d0414c86db045a 0x5201dc7570906 0x1df41e988b519f6 0x321c01d8713139a)))) (q (q (q (w 0x1cac3ce801b15e2 0x16dc2e184830f1a 0x1b6c11682090c0e 0x1d043ab81a90532) (w 0x11646b740158cfe 0x2f6a01dc0150f3e 0x13fc01d87a70486 0x254024403b8036)) (q (w 0x20443cd41d383aa 0xec5df818f190e 0x2ea01dc7410036 0x348205dc7130536) (w 0x1d5c37c8c870536 0x54501879e8533 0x1d040028298802b 0xec3be822b002a))) (q (q (w 0xef423640158e82 0x1e6a14cc79b0077 0x20dc318885912aa 0x1b6c3a08015052e) (w 0x3114324838486b7 0x60c10380fd00aa 0x8ac3c6872b11b2 0x18a445b88070fc6)) (q (w 0x18c442c862f0d3a 0x1c4c3cd8095106e 0x1d0400a82970eae 0x1f8c309835b00e6) (w 0xa5c3a088370c52 0x321c43a40fd802a 0x1e7c0d482bb06b7 0xa5c3a0875708b2))))))) (q (q (q (q (q (q (w 0xe1607e877d002a 0x14842ee87f70c45 0x1e9433f8ae9030a 0xe143d182970eae) (w 0xaf464386f9002a 0xaec07e877d002a 0x5607e877d002a 0xa1207ec35b0ead)) (q (w 0x29821adc61b190e 0x18a41c2c1e309f6 0x16f634a8bfa88b3 0x219a309c0150f46) (w 0x2942317c4ed06ea 0x19fe0f1862f157e 0xa6c37c888f002a 0x80400d877d0eae))) (q (q (w 0x2e2a4aac6130a36 0x78c47549cd8942 0x1162475c86d0502 0x6c00a877d12aa) (w 0x116417e88ea88b3 0x255400d80150eae 0x1166309851b0402 0x804309c5bd0029)) (q (w 0x1a4c0dc8cce91d7 0x25560f18b2b1682 0x60c3f1866d0531 0x2554224813700fa) (w 0x13ec5ce82370db6 0x137214cc1e31656 0x187414c84790e76 0x184c17a82d911d6)))) (q (q (q (w 0x5422c81e309f6 0x137c64242998036 0x1a741dc85090402 0x4dc12c81830bbe) (w 0x2cac16c86db1322 0x1f410e889b046e 0x78c27d86930426 0x68400d80150586)) (q (w 0x2b3c00d44598532 0x15bc1a489528c27 0x154c19b84b51772 0x6840f184791752) (w 0x23ac3098a6b0532 0x13721a4c01b002a 0x13ec0f18349085a 0x23ac30980150036))) (q (q (w 0xd2600a8bfb0d2a 0x912216c1370305 0x2d04030800f1146 0x1a4c22c84ff1656) (w 0x68400d81e30426 0x137600a84fb0532 0x137421682671621 0xa640d0869300fa)) (q (w 0x223c1c286290fc6 0x5422c877d0692 0x26442cb40158036 0x78c63e429985fa) (w 0x7360e68a428693 0x2602216cabf0ae1 0x156c3be888f0ff6 0x804274829888b3))))) (q (q (q (q (w 0x543d0801b03c6 0x38411f8a1e89bb 0x12843fe4553979a 0x154c28b8513043a) (w 0x1df42aa87a5111e 0x165c2cd83f70a7a 0xbf400a87a109d2 0x1e8427984dd0036)) (q (w 0x17143cd43f7802a 0x31d436d81370892 0xc345ed826b047a 0x13a41fb8a2f190a) (w 0xfde00a87a10036 0x2ea26ec1371531 0x1d5c188831305e2 0x8061fb82008177))) (q (q (w 0xbf400a87a119ee 0x18f430643f78036 0x1224063824f08ea 0x144e0d48281050a) (w 0x1f7c436851b15fa 0x25ec333897e8aa7 0x1e7a2b8c4b308ee 0x128428d85710a26)) (q (w 0x260431487df10da 0x1c4c3be87a70586 0x23dc37c457185f6 0x1d5c3be85710536) (w 0x543d083f70402 0x6c17a81ff0036 0x1e9c52c879a8ae3 0x16f4100460d87ee)))) (q (q (q (w 0x1e84279857100e2 0x6022b8c275002a 0x321c47681370d66 0x6c18e82970576) (w 0x16f63d285710942 0x26042a9c5530c51 0x1e9c10082c30eae 0x1df4250801b07ee)) (q (w 0x1b6c2a989048c27 0x1d5c309871300e6 0x128400d82010586 0x241436d45538efa) (w 0x1ae4389863300e6 0x1e9c3ab856108b2 0x11663be84a107ee 0xa0c02780cb0285))) (q (q (w 0x178c30d8181030a 0x17342c085610d72 0xc3c5188981163a 0x13c00e86968197) (w 0x61414182850287 0x18a43f1886d0302 0x1cac3ce8c870196 0x146c16187570f1a)) (q (w 0x6c1fb87a70402 0x223c3be87a50942 0x14f412c85528197 0x6c10080cb08b2) (w 0x30d2065c88f0f4a 0x32c22cc07109ee 0x6c00a87a10b7a 0x2c7418945538ae2)))))) (q (q (q (q (q (w 0x93c345860b0c66 0xa1414080c70a26 0x9cc23a40c78352 0x18a4244831304e7) (w 0x31c30b886d1036 0x6a4161872b0f3a 0x144e1ba8c46818f 0x2afc00287130cee)) (q (w 0x13cc00d856d0c1a 0x1a2442c80150f42 0x7fc20284730912 0xa5c14d86f90352) (w 0x12842a988c3018e 0x1d5c00a82010a36 0xb041ad40c78036 0x122418e868b052e))) (q (q (w 0x101406384730efa 0x15c425082010a96 0x154c46187570352 0x543d08459002a) (w 0xb7a063c5710036 0x8140ea84d9087a 0x11cc244868b1112 0x6a412c8b3f0c86)) (q (w 0x1d5c4618bc10e82 0x15c4250801b0402 0x31c2878511043a 0x13721adc0150f42) (w 0x6a410286070b6e 0x1b0423b839888b3 0xb6c0ea84590f3e 0x32c11e825905b2)))) (q (q (q (w 0x543d082010eae 0x31c10e85710036 0x2f0403840c786b6 0x6c1008571018e) (w 0x18a43f18d42818f 0x96410e82e30622 0x8ec36d82010036 0x543d082390efa)) (q (w 0x6c1008259103e 0x1e7c23b8a9e8197 0xb6c0ea845906b7 0x8f417a825905b2) (w 0x543d082010eae 0x1d0410e80c70036 0xd6c3d044598196 0x32c0638201002a))) (q (q (w 0x2ec314880719b2 0xfdc3d38757047e 0x1df40658741043a 0x14445a40bb88b2) (w 0x8fe2348c868197 0x1d5c1408287052e 0x32a140c0150f42 0x32e0d4809f0452)) (q (w 0x1cc37c829b01f9 0x1df406586db00e7 0x114c389814d0a86 0x14641d7846d0b0e) (w 0xfdc3d3867909e6 0x31c00d80150f42 0x32e3ab81a90176 0x822039c0730ead))))) (q (q (q (q (w 0x1cc36d822900a2 0x14644487570352 0x1b6c2a480e11001 0xa5c44782290ad6) (w 0x1c4c17889810622 0x1e9c100877d00a2 0x31c00a87a107ee 0x14606586330176)) (q (w 0x1e82039c27d197d 0x3f211fc015047e 0x1cc142823f0576 0x1ce3ab81a90502) (w 0xb840ea80830415 0x14403986db09ba 0x32c44485e30c36 0x1e6c3ab81a90036))) (q (q (w 0x14600d820104b2 0x1464039c47706b9 0x2ec028879f09ea 0x543d08201018e) (w 0x78c27b81c280a3 0x1d0405d80150f42 0x1464039801b00a2 0x2ec028874109ee)) (q (w 0x543d08201018e 0x1d8c483875c802b 0x18a4357898e8037 0xf9428f8a8480a3) (w 0x2af2039c65b07fa 0x3241fe832d0796 0x11bc33688b710fa 0x2bc52f40bb867e)))) (q (q (q (w 0x7cc47940af8086 0xc4c06081cb0026 0x19ca063c185023e 0x32e051846f0b82) (w 0x3f621f8be30881 0x31da0e5c2430639 0x6d42bf41f384a2 0x78c632420183e6)) (q (w 0x7cc12888a7001e 0xa520f9c1b50402 0xc3a0f9c1f304a2 0x1f9c18840c7818e) (w 0x28fc10e82f50f0a 0xb8427d813705c6 0x9440f9825d01d6 0x86c0308ad68403))) (q (q (w 0xb7427d821b8516 0x78c0f9820105b2 0x434087800e8403 0xa0627d8216847f) (w 0xa2e3bb829d0ecd 0x642102c22b0409 0x4f438e42f188be 0x14c416488f886b7)) (q (w 0xf2e115850286bb 0x2a521fbc7d30a11 0x9c418f43898712 0xd1c51e88fe88b3) (w 0x1f1c27683d1066e 0x37c3d7813709d2 0x2c0c4db87ae89bb 0xcdc1a3841301d6)))))))) (q (q (q (q (q (q (q (w 0x2ccc06f83f1123e 0x117c2218137087e 0x28d427487c709da 0x319c1ab874a81bf) (w 0x2abc51a84e90f8e 0xc143c384dd07be 0x110c51a80df0b32 0x117c21f8b33001e)) (q (w 0x37c5fd81e881bf 0x166c182878681bf 0x16843a584c30796 0x1f1c3ba845f17f6) (w 0x203206fc0df095e 0x1a6a1abc6a10552 0x117c56343df812a 0xfc42ac859887e3))) (q (q (w 0xd5a1f8c30708be 0x5d403c8189076a 0x25da261c97702f2 0xc1c2cd435786ae) (w 0x3ac50844dd88be 0x1044cb89b7122a 0x130c09b8865076a 0x2ee43b840418662)) (q (w 0xcc018831506d6 0x2bc4328169181a 0x5d402d817b043a 0x1043b3818b0636) (w 0x1dcc26f845f109a 0x14f406f857709d2 0x9c44bb84dd0b1e 0x1c2020c3f104ee)))) (q (q (q (w 0x75c1908751121e 0x5a61da8356815f 0x117c02d80af0ece 0xa8c630405b8d42) (w 0x75c0c68751122a 0x1dcc02d81690ece 0x14f406f857709d2 0x13742c7827712ee)) (q (w 0x155442680410d42 0xcc44d140418d56 0x106183804080b7 0x19e2057c26b1909) (w 0x25411589e70096 0xa6c07988d881bf 0x12c32a83da82d3 0x1ee43ca8733012a))) (q (q (w 0x9de4c8859882f7 0x2be05784e90485 0x14c2190c265063d 0xb6409b835783aa) (w 0x2aec0c143db889e 0x113c1ed813705c6 0x1b4423643db8456 0x28b46958be487e3)) (q (w 0x1484294869e889f 0x1554276842c8987 0x1c2216c2bf1582 0x21ac47444dd997e) (w 0x1d1a287c2290106 0x26922a1c10115c2 0x2f122a9c0710236 0x1a9c37d455989f6))))) (q (q (q (q (w 0x14522b0c7ab0f36 0x14563d38705183a 0xc422b8c4f51705 0x1e2a2bfc7851ad2) (w 0x325a2c7c7cb0456 0x1eb22deccbf1182 0x26ba2e0cd41185e 0x356c0c845cd826e)) (q (w 0x135e0f184d68c1b 0x5da309c8a1001d 0x31220bbc2af05ea 0x9ac1478c6d041a) (w 0x167c2a7830d03de 0x10ac29a420d8b2e 0x836181820c8c2f 0x6121f8cd4107e1))) (q (q (w 0x2e1403e8d4110c6 0x3c08382f08cef 0x31e40f782370cee 0x22bc455829301d6) (w 0xa3c30e84490606 0x16345ff42f1855e 0x64406a80d104f2 0x3c12988490522)) (q (w 0x16642a7898281a3 0x4840c842538b3e 0x94c2c6827902da 0x11241f841218522) (w 0x6dc10e81210c3a 0xbc40da88af01a2 0x22ac15781ef046e 0x5b6106830309be)))) (q (q (q (w 0x1dcc09082550abd 0x6d40db80d102da 0x7bc457823705e2 0x83418188ab055e) (w 0x5dc2fd40d182ee 0x95468f412181a2 0x83619f863682db 0x94e3bc80a90e41)) (q (w 0x15d43d983431099 0x1ecc18181770eda 0xbc60bb876d0aea 0x294c21b8b051601) (w 0x3444bc43438b3e 0x99c12a8c1908f2 0xa4c1488b61130a 0xfc615782f10b3e))) (q (q (w 0x157e3b885750f89 0x16363e586350dd1 0x15d43b986350da9 0x344090855f0b1a) (w 0x8e410e82f102ee 0x4940f04121846e 0x2b6c096846707aa 0x4840bb80bd13ae)) (q (w 0x49400341e187e2 0x7842f485550812 0xfc415783170242 0x2c5c03e84ac800f) (w 0xd0c2648b01042e 0x167c05e83e714a6 0xc0432c82f102ee 0x3ac00381ef063a)))))) (q (q (q (q (q (w 0x174a003c2af07e2 0x13642788335072e 0x184068820f00ca 0x20cc085800f1862) (w 0x8e463c83f105e2 0x9540db859f03b6 0x346157800718da 0x127c26485970179)) (q (w 0x5dc08985910066 0x9541358c790fd2 0x76c1f880d118da 0xabc00381b70b3e) (w 0x2f3c090400788ce 0xc8c18f82750fd2 0x7fc15780071242 0x6840758cbc800f))) (q (q (w 0x874135828f0522 0x1c418181ef17ca 0x1db45cc8007055e 0x1c0bb80710236) (w 0x48623b873481a3 0x2092c3b90755 0x17942f385f30bf2 0x76e07b84008003)) (q (w 0xbe4641873b0c39 0x25940c681ca83c3 0x25220e5c2af0602 0x19f2107c0350066) (w 0x2bb2178c25d01b2 0xd0e12f829104da 0x1cd427d84931059 0x2c17882950686)))) (q (q (q (w 0x2541ed42f184be 0x102611d851887e3 0xe1a249c251051d 0xf445a3449f90fa) (w 0x14a45c844ad8666 0xcfc4ff458d943a 0xcdc20b88ca8b23 0xf741eb81128ba7)) (q (w 0x1c9c3b485ce8bcb 0xb24027801302ae 0x614060811f023a 0x18cc2f185cb061e) (w 0x3d44b483ff0cca 0x17a6636800482af 0x231217fc2ff13a9 0x13e45d345f388ce))) (q (q (w 0x5be651816e8bf7 0xf3231ac2b11091 0x13f451d43cd8016 0x19de2798caa8cb3) (w 0xfba309ca9d0c25 0x11f40e643338666 0x86e16b821a839b 0x2ca05cc3290171)) (q (w 0x224c4cf40b38312 0xa060f1828087df 0x12b223ec55b0511 0xacc4a344ad88ce) (w 0x73e08681ce8cfb 0x221a059c14b0165 0x13c3a34695883e 0x12c4205469f8b9e))))) (q (q (q (q (w 0xcfc04285428817 0xfac06185448d57 0xa8c311811d0506 0x199430d85cb01ee) (w 0x18a2061c87d0d5e 0x10cc29c42b5856a 0xfae17c82db124e 0x28722a2cb130309)) (q (w 0x1d1c4fc8c9b0286 0x33b20a1c5e30c36 0xa8c35846b3843a 0x34606884ae8da3) (w 0xa4c019840d0225 0x1fac0d0849d18f2 0x181428282090942 0x25405485df0d3a))) (q (q (w 0x7bc2cb821d09be 0x14157859f0606 0x2e343d681cb0e2a 0x1c038811b0eda) (w 0x1db45cc81d702ee 0x5dc00380710236 0x2a320bbc0d103ae 0x5da0e5c17705ea)) (q (w 0x1c5fd41d78cfa 0x2b34181887e800f 0x75e0eb81770aaa 0x1ecc0bb86a91965) (w 0x7be0eb80710236 0x11ea157c1d70aa5 0x3ac65e821d0396 0x7bc0d082af0522)))) (q (q (q (w 0xadc038811b0f66 0x34400381d702ee 0x34627a840a800f 0x46e3ef865d090d) (w 0x5de37982a90eed 0x1f220e5c28b0ea1 0x75e3af8785053a 0x1e120f7c2a91015)) (q (w 0x1dfc3c187890142 0xea44e88c2e8517 0xade15180a0855f 0x33821d4caff0db9) (w 0xa74438440b84c6 0xeac34288d688f7 0xa1c43984028aa7 0xac431a8c4a8cfb))) (q (q (w 0x1aa6080875c8d0b 0x1b6e3a885770ec1 0x21341da81011311 0x13b422d891c8e77) (w 0xd8a3abc0bd0e83 0x287414385ad053e 0xb3409f81410c36 0x2a5c4db88110cf2)) (q (w 0xed43ab8abf0d42 0xcfc1a0884d0202 0x1dd439987950e76 0x11e41ba81dc86c7) (w 0x119c50184170836 0x1cee07c895083bb 0xf2c038479d817a 0x1c3c387750556))))))) (q (q (q (q (q (q (w 0xcfc05d89888fa7 0xed43e98a0312da 0x1f1c1b18761109a 0x1ccc0ee879d1a2a) (w 0x2e20eec0bd0f2a 0x24c046837f094a 0x198c2e88525129e 0x2fec4b68071170e)) (q (w 0x15dc3b787271406 0x21f445b83b503ba 0x1d9c339869d0cda 0x2a5c0ee8577000e) (w 0x1dcc3ab84171a2a 0x2f43ab884d12a2 0x1632046c1dd0aee 0x19e4336861b10fa))) (q (q (w 0x1dcc3508a970536 0x254455f8d15109a 0x2f43b38757082e 0x23436d81dd0aee) (w 0x31ec40887728127 0x2f4402040b9817a 0x105a020c0bd08be 0x19c2c48a3509da)) (q (w 0xddc21f844307da 0x13b40f48a3486c7 0x3dc05c41e986ea 0x105c55f8d150d42) (w 0x2fec038808d0db6 0x2360ee85770126 0x24e22d836303d1 0x2fec049808d1099)))) (q (q (q (w 0xaf4609408d817a 0x18746364093846e 0xa5c14d834d0ea2 0x15540498767018e) (w 0x61457f808b0daa 0x1c431985e30b96 0x2a5c40887710cf2 0x32241da8a17067e)) (q (w 0x254455f87730d42 0x1dbc3b48727017a 0x119c68a81dd0aee 0x2f43a0808d109a) (w 0x19c5fd81e8811b 0x2f42768a3512b6 0x7140d8409386ea 0x16b450e82870bea))) (q (q (w 0x4fc19f83410c36 0x262433c8141059a 0x1e54080846f136e 0x176205cc5770e66) (w 0x137c426844913a6 0xc34250859917ca 0x234571856904da 0xffa046c0bd0aaa)) (q (w 0x1fb43b341b18a52 0x77658a8764838b 0x7a62af865d0c4d 0x8e01180070029) (w 0xd060538bf30975 0x100a1b1c26510a1 0x121c34489a7190e 0x274c3d5437f867e))))) (q (q (q (q (w 0x2814239837f0f7e 0x8c1e382b3057e 0x12841b084b506c6 0xd8604688bf113e) (w 0x18cc336846b149d 0x1bf21bfc66510fa 0x17441ff875d01ee 0x2b341b183c706fe)) (q (w 0xa5c224808d025a 0x106c1b58023069a 0x11241b08bef0846 0x224c0468547095e) (w 0x117c0468bbb09be 0x4b42c9830c825b 0xd861b5889e825b 0x234449812d18fe))) (q (q (w 0x21f407a8400825b 0x15d43b7436b8cda 0x152c421437f8f7a 0x121c2af44a5811a) (w 0x1e12292c47308ee 0x106c1c7458d876a 0xce4401865d0046 0xdac01145d9811a)) (q (w 0x108c20d846b1096 0x17642248b9b0ade 0x94a1b5c12d094a 0x2544f386790bc6) (w 0x15d413484fb00e2 0xdac22489fd0b42 0x94e0968b9b095e 0x3ac09b8c930045)))) (q (q (q (w 0x25435e81830e8e 0x1c5fd807103ba 0x279c33c85e3011a 0x37c34d44a59736) (w 0x1c9c1bf84a50ece 0x9a4252cb9b0ed2 0x4b4257844904a6 0x19ac15e878a84a7)) (q (w 0x15d44f386790c66 0x1c845cd8253052e 0x12bc134844913fa 0x212a129c12d0aea) (w 0x16b40ee80ed0572 0x1f540458091193e 0x8cc0cf85a90306 0xc3c18982c905ca))) (q (q (w 0x15d439b879906fe 0x178c31983b5052e 0x212a0cfc9e70cf2 0xb040ee8071131a) (w 0x67c3c5800717f6 0x11245cd857504d2 0x4b4129836b095e 0x17e123805e833f)) (q (w 0x12bc13484490949 0x101a096c12d033e 0x1dca0cfc08d096e 0xd8c44f4253876a) (w 0x2afc1b1834c86d7 0x116c2a3846706d6 0xd8e046812d0856 0x14e41b5c2650699)))))) (q (q (q (q (q (w 0x4b404684670856 0x128408d8b42894b 0x112425282bf0ad6 0x11cc5cd84670046) (w 0x2344bd855f0c2e 0x152c1b1812d0856 0x252c0f4411b811a 0x197440b8524825b)) (q (w 0x774202810108ee 0x11dc0f44363811a 0x275c50083c708e6 0x152c2b584a106c6) (w 0x14943334363811a 0xd8a252c4a10976 0xd8e20f8023057e 0x304220fc54b17e1))) (q (q (w 0x1a4225dc36307f6 0xedc01c81c70b7e 0x2a5c237811f1a6e 0x6940d6856b052e) (w 0x19b4292848d0942 0x198443e85cb1036 0x156c07b81db0cca 0x157c2a5884b06fe)) (q (w 0xd8c1fd8b3b0cba 0x107c23984bb1736 0xf1c0964039811a 0xe40ee89d70566) (w 0x2cec2a5841f08e6 0xe61fd808d0976 0x285a096c3b504d1 0xd4c2f941a5876a)))) (q (q (q (w 0x46c04680390046 0x6b626685a08073 0xe945cd819f0259 0x1762096c3710072) (w 0x2914011865d096a 0x67e046811b0072 0x6b604681ad13d9 0x193c43b80f50805)) (q (w 0xe45228023025a 0xcdc0cf83c70236 0xdd404681ad07aa 0x128430041c79096) (w 0x15bc149855f06a7 0x4c601c82b90262 0x3ac098810103b9 0x193c43b89330806))) (q (q (w 0xcdc0cf81c7025a 0x8c0d683c707aa 0x23408d8039148a 0x101c046412d86ea) (w 0x149420f41318072 0x9a43ec864f1266 0x67c09884a1096e 0x67e5cd8371011a)) (q (w 0x67c19b85491371 0xe41ba812d086e 0x129419b412d811a 0x111440d84b107aa) (w 0xed409b866104d2 0x3d450b899b0802 0xe45228023025a 0x212c5cd808d0236))))) (q (q (q (q (w 0x12dc0d28268825b 0x29140118b9b025a 0x212c046811b0072 0x1c342ba8720825b) (w 0x4b60968130833f 0x1974098c477083d 0xe45228023025a 0x232096c08d0236)) (q (w 0xe6096803902c2 0x269c096c33f0801 0x29c1b08340834b 0x197c02684e904da) (w 0xe6046811b0072 0xffc1fe833f0d51 0x11bc1d98cc8809b 0x3164416408d88d6))) (q (q (w 0x46e25188ba814f 0x6b619f81010b69 0x71e043822d10c1 0x167c03e809515b9) (w 0xd862f589be8683 0xc4a1b1c2711499 0x119c5d9440799ae 0x148c1ff441f8016)) (q (w 0x34e221bc87d10da 0x1db2222ca8f0b0e 0x8c638a877f0462 0x216401d815b0145) (w 0x1392051c3bd0b86 0x119c1a28bef169a 0x177a0adc4f908ee 0x2bfc1db80850d6a)))) (q (q (q (w 0x1f42eb8766868b 0x7402785ce877b 0x604060828518e6 0x178c2e5861b0bfe) (w 0x14fc52c85630d72 0x11bc1d7884f0f16 0x129607987290ef6 0x17fc1428c730779)) (q (w 0xef607985e30c36 0x159425084a50b19 0xef433c86b908de 0x1bd413787530f12) (w 0x1296427858c877b 0x159429f84a10f16 0x12d61d786b90c46 0x2241acc35907d1))) (q (q (w 0x47c08e8285003a 0x172c30d85ff0302 0x11ac1c084b50bc6 0x1ca43bd878108de) (w 0x1bc307401d81e6 0x30414186230a82 0x172c30d87f70bfe 0x7433c86710bc6)) (q (w 0x1dec07983bd00e2 0x1d4c3c486f50e52 0x414524401d84de 0x2e9427484aa80df) (w 0xef64e883ad0f0a 0xef41f4c8b71685 0xef61fd88230dae 0x295a25ac4f91745))))))))) (q (q (q (q (q (q (q (q (w 0x10fa25bc46707ae 0xf1c2e844bb93b2 0x1bd400284bb8976 0x1c464c899b06e2) (w 0x26541db86d70132 0x1f8c43b885f0cda 0x1f40c185dd0bbe 0x12dc5d287830efa)) (q (w 0x1336016802f096a 0x19241b984510ba1 0x193c43b85d088a3 0x50422883b1170e) (w 0x1d4c4a487671636 0x1146394877b0a86 0xdc422483e90759 0xfa61e384470882))) (q (q (w 0x1b5c1db8bad170d 0x232437a80050132 0x133409b845107d2 0x1df4015801100fa) (w 0x12d425b8ba50f06 0xae3bf802d005e 0x2c4213fc06104fd 0x2740d983e99082)) (q (w 0x19343c584518056 0xac13f844700ca 0x139603e8542899b 0x1d4c14489c30071) (w 0xfec0158ba509ca 0xf74007877f0906 0xac13f84cd078e 0x217c1bd8b8684ff)))) (q (q (q (w 0x2a435f85df06e6 0x3fc2d78649027a 0x1dec09e883101f6 0x1d4a266c70f0e52) (w 0x1d9c4a684e58a86 0x111c1e38ba5099a 0x1f4023806300ca 0x18e13f848307f6)) (q (w 0x1e2c3bf83bd1125 0x111c224837108a2 0x18c00783dd0882 0x1dfa031c02b00fa) (w 0x19b4599844908d6 0x2a435f87e306e2 0xfec03e8ba50ece 0x53c007870f0906))) (q (q (w 0x18c09b8061001e 0x187a031c02b04fe 0x53c11d87670042 0x27404d83af0b1a) (w 0x4dc0308995001e 0x9fe015877f00fa 0x15d411d80210f15 0xedc2c680050dae)) (q (w 0x266c4ca86f5075e 0x120c5d2877f027a 0xebc25243bd87f6 0x217c2438b870942) (w 0x17742ef84751266 0x15e42fe86c30c7a 0x2e94394877b0f16 0x1dfa1fdc3fb0906))))) (q (q (q (q (w 0x3ac1a1445192d6 0x12963a381850ea6 0x12941fd845308a1 0x1c3c13f83bd0ece) (w 0x18c3bf851b00fa 0x1d9c17d852c80c7 0x33f43c543bd8056 0x18e03183bd0aea)) (q (w 0x3c1ee89e112f5 0x1e0c27c84771206 0x1dfa031c02b00c6 0x14f43c4826f0d62) (w 0xfa407385390072 0x274007806f108a 0x24c422080650892 0x119c1eb827f1926))) (q (q (w 0xae01580630efa 0x7f2031c58d0efd 0xbd459a409d85ea 0x2cbc5f7833681cf) (w 0x2d441c8843e84ff 0xd961b283d7078a 0xef611480830095 0x5ca1e2c46f0f55)) (q (w 0x8ac57d41738562 0x114643e83fc87f7 0x3082252c33903b5 0xdb425f44cd8372) (w 0x103e20789c686db 0x8e455c80e708f1 0x12fe0f184fb0502 0x1d6437d881d0f61)))) (q (q (q (w 0x78c27d8ab88a4b 0x40455287a28a5b 0x15060e988348a7f 0x1d2c079831d043a) (w 0x1c13282670ec2 0x14c405186068a93 0x28e041822d0d32 0x1e8c10e81010a81)) (q (w 0x28c3e38aa5063a 0x1b9438e883503aa 0x1c3b0818f0316 0x152438087af063e) (w 0x150613282670e96 0x2ac05883391441 0x874380899b197a 0x1e8c64381150322))) (q (q (w 0x2f0c233831d000a 0x1c13282670e96 0xe6c0a682d7026e 0x280c3e040b18a82) (w 0x16cc14381a9022b 0x1d840798ae70bba 0x10a42364191800e 0x1f3c3f184530cda)) (q (w 0x1ebc37280af1456 0xc7c0c88701031e 0x99413382470e96 0x15040a6871d026e) (w 0xa8c44040af8162 0xc72058c0f315ce 0x2be1338265015e 0x30cc11681a90c11)))))) (q (q (q (q (q (w 0x280c3e38c3d0f82 0x1b94003876109e6 0x1437280830b42 0x1e8a0c8c74b08c6) (w 0x14fc46f42d78202 0x45400387610352 0xbd418e821d0106 0x1d2c23186e5000a)) (q (w 0xb62041c1910582 0x20c3e380a303aa 0x1c7437287af05ea 0x1d2c0c888ad08c6) (w 0x20443d74083815e 0x1c04003876101e6 0x28e3a587c70106 0x1e8c08ac5e31659))) (q (q (w 0x6462358aa50cf2 0x11242298a2d0f9d 0x28c38087af0322 0x234438e874b0106) (w 0x11642cc4083815e 0xebc49684288147 0x19b4408846f0f8e 0x3cc2ff87e3017a)) (q (w 0x2be04a80070ec2 0x64615d84691645 0x644160ca970f8d 0x1c7405487e30cda) (w 0x140c8c7750082 0x20c04a80af0e02 0x28a041c7af0e96 0x28e22f8305031a)))) (q (q (q (w 0x1d2a057c2bb0645 0x20c3c382a9071a 0x13a42128910860b 0x10962248ad30f9e) (w 0xb8c2c08be50f9d 0x10943588aa90a7a 0x1c0415483050f8e 0x1e8a182c0830f0e)) (q (w 0x1d2c2798ad5165a 0x11662d88578884b 0xa944ab858503f6 0x10943e38837194e) (w 0x11ac33c86330bc6 0x1e1c3a587b90e66 0x1c0401c82c30106 0x5ea212c3050f9a))) (q (q (w 0x1e1c11584490b0e 0x1162231c74b0106 0x1d246a8858303e2 0xa9424981a108c6) (w 0xb0c3dc8733052e 0x20c3c3822b0072 0x1f3a0f8c3b50e96 0x1e1c1158407159e)) (q (w 0xa961da874b0106 0x6843d180f51979 0xa5c0f8849308ce 0x1e1c3a5822b054a) (w 0x7c601c84490106 0xebc0d085070149 0xce4258846f1772 0x1f8c46487c10cda))))) (q (q (q (q (w 0x3d459680950d8a 0x1f1c2798ad50f46 0x1f020f8c74b03e2 0x6a43e7821d1a26) (w 0x21d469b844502d2 0x119c3d18c87012a 0x1d2c3dc87950e66 0x1c040f887610536)) (q (w 0x2992152c0830f0e 0x2ec426387cf188e 0x1f04258857117ba 0x101e22481a10352) (w 0xc4c31487e314a9 0x1d2c5458407043a 0x1f3404187870536 0x7c43b08039054a))) (q (q (w 0x1c0418287cd084a 0x1f1c6818a26854b 0x10940f88761054a 0x1c043a583050f9a) (w 0x7c63d780830f0e 0x37c224845302f5 0x1ee43ca8733076a 0x8ac0f880050f5e)) (q (w 0x5ee3a580830f0e 0x195422486c913a1 0x53404a8b0f01be 0x1ccc0bd871d0082) (w 0x143d787b90f2a 0x20c3c3822b03e2 0x75402440838e96 0x5ee0108c7d043a)))) (q (q (q (w 0x1f1c27988f703e1 0x112450640838106 0x7c6223844106e2 0xdc43368d67087d) (w 0x4dc0c186510fc6 0x2cac3ba42a583e2 0x101e5fd8082860b 0x7860f181e10ab1)) (q (w 0x20aa185c30b0ac9 0x141428582a70706 0x1ccc172830b0626 0x2114588430b8f72) (w 0x109627b89e88707 0x18e2222c3110f0d 0xa8c14244598062 0x2ea44c8856a88c7))) (q (q (w 0x8e4222446d83c6 0x2fc0074445843a 0xa743b0824d036a 0x18cc2dc830f05a2) (w 0x1a0423a84890d16 0x1ccc3a2822f0466 0x141e0d080830f72 0x20a29fc4350b35)) (q (w 0x224c5444445888a 0x10a442e4541943e 0x112422f87af0e3a 0x8e411d87871512) (w 0x1f3c0418541043a 0xd5459445498aea 0x20c18380410556 0x27921aac0390f9a))))))) (q (q (q (q (q (q (w 0x15243e3835511aa 0xb0c2ba87cf0f0e 0x15243e38b030f5e 0xaac2034355843a) (w 0x87457b455b8ec2 0xc245cb85490f8e 0x20c1aa891d09be 0xea2b5c5750f9e)) (q (w 0x1ebc2b58449042a 0xc245cb85490f8e 0xe201dc08306aa 0xadc3d742158586) (w 0x1f1c3e082150f9a 0x2b543d143098a92 0xd5604184fb13f2 0xc2c17185d50f0d))) (q (q (w 0x1fdc34e862905a2 0x17742ef87e30c42 0xc2438083550bb6 0x8543e68c330076) (w 0x156c2ba85490f8e 0x26400742d18106 0x141c37280bf0432 0x72411a822f049a)) (q (w 0xec3dc866b0622 0x8543e68c330f82 0xb4416285490f8e 0x1e1c23c836909f6) (w 0xaac020871d000e 0x93616180830ec2 0xc2642c8a970f5d 0x15243e3824d0c62)))) (q (q (q (w 0xa743fc830e849b 0x1ada185c7cd1866 0x1f3461985650612 0xc262a487c7042a) (w 0x1ebc23380850321 0x1c040c786e5135a 0xa5c151827d0646 0xb0c18587870612)) (q (w 0x1f3401d85490f8e 0x93416882c5042a 0x119c16b87608323 0x642126c0830556) (w 0x1f43b08219036e 0xec041818313f2 0x6463368a968077 0x1ebc2cf839d0075))) (q (q (w 0xee3ba85490f8e 0xee01d84670f45 0x9f604181d503c6 0x1114162cc711a21) (w 0x34c2168c2e30106 0x8ec0a6842f0c3a 0xb4462082dd05b2 0x167c0418a970f8e)) (q (w 0x6043f186290cda 0xb4613e87af049a 0x60c512807d09dd 0x11142a042d78106) (w 0x1f8c31480bd058e 0x60216bc77505ae 0xc2633c85e3049a 0xec18482d70581))))) (q (q (q (q (w 0xee3d7827d05a2 0x91c1668b110ee9 0x17743b085b3050e 0x68412681850556) (w 0x20c10b821300fa 0x9f601d81370b3e 0xe41648b490f99 0x1d840f186290eea)) (q (w 0x8440c285a50fc6 0x84601d808300fa 0xb24166847b0f99 0xa043b087750072) (w 0x9f410880830556 0xec0c480af0f0e 0x117c05e40af849a 0x9b407288ed02ea))) (q (q (w 0xec0c480af026e 0x1fc0c240af8dca 0x2c4403e8213048e 0x1d84080828103c6) (w 0x119c46e87a30d0a 0x2bc38e813d0eea 0x4dc2cf80830dca 0x264c57f407f8076)) (q (w 0x27c1268429015f 0x2ba03fc7af00fe 0x34443ba40af876e 0x8ec3e383b50172) (w 0x1d843d180af0dca 0x7fc1558467049a 0x1ebc01d81370106 0xc1203fc07f015f)))) (q (q (q (w 0xb8c09b80830592 0x33602780cc8423 0x3102108c2110075 0x20c05e8b1104ce) (w 0x2be057803b026e 0xbf4183835b0ee9 0x10a40518786849b 0xb3405c871d0252)) (q (w 0x1e8c5958775027a 0x7fc15584670ec2 0x1ebc01d81370106 0x844057824d0e02) (w 0xee203807f0076 0x31b203fc1b91145 0x20e0f182511752 0x2334677840d1661))) (q (q (w 0x136412285110562 0x6dc1098891000e 0x19404b84fd18da 0x712032c00f119e) (w 0x19406c82710a72 0x224463680070106 0x9c44bd81c480cb 0x1940f2800f01b2)) (q (w 0x31b444880070106 0xcc25a81c480cb 0x6dc003889100ca 0x20c0e282550106) (w 0x31b2019c0070e7a 0x1a7c0c0406584aa 0x28e25a803a8107 0xea057ca050075)))))) (q (q (q (q (q (w 0x21436940b996b6 0x4a604286e681b3 0x280a0e2c1e301cd 0x2cac0f08479085e) (w 0x301c0e282f9124e 0x7862aa836a838b 0x34e1fc80d301d1 0x59c06982bd04f1)) (q (w 0x15540f082db19ce 0x71c3d640d385f2 0x1d0c3d587590dba 0x34c56740e98b82) (w 0x7542d9845481a7 0x6a40c28d270bba 0x131421785a082cf 0xc345d488ed124e))) (q (q (w 0x9641f541c784e2 0x204c16c41e18a9e 0x29da108c07105b6 0x25465e85610d7a) (w 0x1c4108861d0892 0x71c5ed821d190e 0x71e0e2800705f2 0x1eac3d684a30a49)) (q (w 0x17aa108c7b116fe 0x1c643424d9022 0xa140d2861884f3 0x1eac3ac86fb0546) (w 0x34c03887b116fe 0x9e40e28007002a 0x1f0c151844e834b 0x178c52a427d85f2)))) (q (q (q (w 0x9f419f84010cca 0x5406981c700e2 0x69413c81c5000e 0x1bf404a8166834b) (w 0x71403882f9034a 0x1b1403841a584f2 0x1d7437881c5002a 0x1d620d2c007034a)) (q (w 0x1d620e3c39f08de 0x217c33681c71152 0x2bfc46485df0fc6 0x21c3788015190e) (w 0x1b4c0e280070e72 0x2fa418e41c7800e 0x20443af8279847a 0x1ce40e38759190e))) (q (q (w 0x71e0e282f9000e 0x1f44be852912d1 0x126c5fb836d016e 0x26fc19c8a190342) (w 0x19c26484ed00f6 0x23b45d4830d026e 0x13e40c682970632 0xb74217827680cf)) (q (w 0x2f6c10e8a0303a6 0x78401d82f900ce 0x6940e38c8700e2 0x1c00a81c501a6) (w 0x19e30682f904f2 0x128423585650f61 0x68424d87f70cda 0x286419c85dd0fc6))))) (q (q (q (q (w 0x5464389bf13f2 0x4dc14b81c7034a 0x2ea447684c50992 0x9c44938449061a) (w 0x19c18f80d3000e 0x71447b406785f2 0x71412140b780ce 0xaec18f818f17b6)) (q (w 0x2dc279806705f2 0x326c0e4820880cf 0x18142ee85b30346 0x14ec01d40b78bbe) (w 0xf1c239852b01a7 0x68e428803a831b 0x2bfa0d2c41715c5 0x107c01d41c5910a))) (q (q (w 0x311469b882e838f 0x1bd20e4c09102fa 0x1df407580f502da 0x4ac3b341d388ce) (w 0x262409e86d70b1a 0xac0e989bd068a 0x1dfc3be870f174a 0xcc3c1807108ce)) (q (w 0x34443b3402b837a 0xcda095c137027a 0xf1c1e0897b0aa2 0x25a436b8ba50b1a) (w 0x4ac4cb89bd136e 0x5ea0e9c4670efa 0x11bc23b868d075e 0x1b14336878308d6)))) (q (q (q (w 0x204437a87e30f0a 0x1c40028095197e 0xac3a9810103a6 0x119c3be870f0efe) (w 0x13ac539878282f7 0x204437a87850d8a 0x1dfc3be8071000a 0x8ec0ca41d388ce)) (q (w 0x265c4db86d70b1a 0x4041ba81d30256 0x1df4387802b0ea6 0xae233877f02f6) (w 0x19e410c85e313c5 0x167c4088a9700e2 0x8dc561412b8202 0x6562cf880482f7))) (q (q (w 0x6640cd8197034d 0x1dcc4fd87708337 0x74e04b89c0834f 0x6920f0c8b30075) (w 0xaf4560806709da 0x9de1eb803a8487 0xea12ac2550075 0x96c01d425984b2)) (q (w 0x9e62a5803a84b7 0xea13ec54f0075 0x14d401d42ab8a6e 0xb4629c803a8583) (w 0xea16bc4770075 0x14cc01d42db9082 0xc1e297803a860b 0xea184c5470075)))))))) (q (q (q (q (q (q (w 0xf5401d430b8a9a 0xc7e1ee803a8633 0xea12fc25f0075 0x98401d426384c6) (w 0xc8e498803a84c3 0xea1aac51b08f1 0x270c01d435b93da 0xdb64a4803a86d7)) (q (w 0xea1cec9d70075 0x200c01d439f94ea 0xf5e341803a87ab 0xea1eeca730075) (w 0xcf401d438f871e 0xfae28d8588867b 0xea1fcc51b140d 0x28e401d40ef81de))) (q (q (w 0x10364e7803a880f 0xea20fcb5d0075 0x2e0401d4405880a 0x111659e803a8853) (w 0xea227ca930075 0x221c01d4455973e 0x11e64d8803a88ef 0xea23dcc590075)) (q (w 0x29e401d449b9032 0x131626d803a896b 0xea26dc6430075 0x27dc01d406b80d6) (w 0x123e247803a89d7 0xea277cc930075 0x146c51a41f783ee 0xbae175803a8a0f)))) (q (q (q (w 0xea288cbf30075 0x146c0b74525911a 0xeee1dd803a82df 0xea1f3c3e70075) (w 0x146c05e452b92f6 0x14be616803a817b 0xea299c82d0075 0xb9c01d45358fc2)) (q (w 0x14de39a803a85cf 0xea29cc5f30075 0x1eec01d453b953a 0x15264a6803a8a8f) (w 0xea1ccc3990075 0x2bb401d454b8bf6 0x153e529803a8a9b 0xea2a8c6170075))) (q (q (w 0x184c01d43438686 0x158634a803a8ab7 0xea2b5c51b16f5 0x179401d42f185e2) (w 0x83e107803a8ae3 0xea049c51b0125 0x33fc01d4583948a 0x7f60fe803a8b0b)) (q (w 0x1022c4c51b0db5 0x268401d40418a36 0x102e205803a8a37 0xea053c0a70075) (w 0x27401d415b82b6 0x39e073803a813b 0xea090c1210075 0xfa401d427f84fe))))) (q (q (q (q (w 0x166e504803a87d3 0xea2d2c9590075 0x12dc01d436586ca 0x196032803a896f) (w 0xea2dacaef0075 0x5b401d416182c2 0xae015803a82db 0xea2dcc9f10075)) (q (w 0x20ec3b9403b8262 0xc5618a875e8263 0x1d922dfc885030d 0x105c22d85c38ae6) (w 0x216c1c280708bab 0x2ad22ebc75304de 0x6c251829715ea 0x175c17c8a030eba))) (q (q (w 0x116c4a8841d0ebe 0x119c31987f71126 0x112423586790ce2 0x17542e187590ec6) (w 0x170c60389268037 0x18bc20c45d58036 0x1d622ebc5730eca 0x1cec1c2875f1a06)) (q (w 0x175c48685730eca 0x1d922eac5d50ea6 0x175420b85730c5e 0xfe623383f88bab) (w 0xc522ebc5c3082e 0x13b45ed821d12a2 0x28bc29e84df04e2 0x1d8c2b98765124e)))) (q (q (q (w 0x231c4a8875e862b 0x1d4c3b184190de2 0x2ab43b5875e8bb3 0x1d4c2b987650bb2) (w 0x2b443ae8759062a 0x175403885d70ec6 0x1c8c00dc5890036 0x25442798af2862b)) (q (w 0xebc224875f062a 0x11fa18aca9708de 0x142c28482ed0952 0xcec417447f8622) (w 0x85c03e85b10c6e 0x8bc03884fb03c6 0x11fc10e822b0466 0x1d8c391875f076a))) (q (q (w 0x543aa87250eb6 0x19c3a9844d0af6 0x15dc34e8751159e 0xc5433c86730c66) (w 0x85e38584490036 0x8be00d80670b11 0x171443481590195 0x1d7c6a080d9046a)) (q (w 0xef4038862f12a2 0x1d54392875b0da6 0x3a065c46b0cf2 0x2d043ae815100fe) (w 0x142c17184a31656 0x11ac339869d10d2 0xbf4620407f83c6 0x37c038807f043a)))))) (q (q (q (q (w 0x2afc3af8763076a 0x1d54392875b12a2 0x8bc3a985890196 0xfaa03fc70b042e) (w 0x32e19a837508b6 0x321c2008a031779 0x11ac336887d00fe 0x6c00a82170196)) (q (w 0x56617e8b2a8197 0x1fc3788973026e 0x6c00a85890c5e 0x85c23586790bc6) (w 0x1459686f080ff 0x178c065807f00e2 0x6c00a846b0cf2 0x6e2e18759042e))) (q (q (w 0x31a03fc9931659 0x2b22065c75304de 0x14e210bc75304de 0xb5c296422f86ea) (w 0x7f617b81fc846b 0x2f9217bca6914c5 0x2db45b243038606 0x14f423c43158012)) (q (w 0x1d744fd880f08e6 0xcee1c785470672 0x14f426f854f0b2d 0x1d74251880f0cde) (w 0x1a1c3af833b04fe 0x224c22b845b04ee 0x19c43fb866d0fbe 0xcee3b1844908d6)))) (q (q (w 0xed406483e50ba1 0x35c27740c990fa 0x1d9205cc0b90a6e 0x1d7c336895114b2) (w 0x1ce465f88110fc6 0x2fac38580eb08b2 0x8bc3ac827708ce 0x25435f422f88ee)) (w 0x105419c86930e72 0x4dc29c8371045e 0x9dc49a84b70882 0x22f88ce))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2069053385111744290251708909805602),(2,14966702233),(3,1581239),(10,14362787926),(13,977381185167450166),(14,74960485185570016083058752),(15,15238852613418789494818),(16,139104395854000),(17,14362820694),(18,66800826302568819349110920),(21,1004408280489803840),(25,127005874454574),(28,2039994),(29,16711999602),(32,122058274218099),(34,139104395681975),(36,216198623455789070),(37,1072086299601892661888882589710),(38,1540357528612429906),(40,124528251822921401642786841),(45,999917328266371207),(47,6604326223994952278045),(49,131954280898624),(50,1040432681274695794),(51,139102583791803),(53,118208976740466),(55,118207768879242),(56,1425454),(57,1837656672307961926),(59,166029410197518),(63,436896997979840537),(64,1589801458478759958),(65,47521665582371876790987580115622445062),(70,15054128499942016950338),(73,122059549524083),(78,106115422699634),(80,544997684231807032),(81,127006881923186),(82,1121528813870252208),(83,69520134538887693346193522),(84,157234122432526),(87,139104932872306),(88,544965794837250073),(89,8892118859784725340299),(90,515044717463179285298995609736),(91,10588822941716588077070),(92,124259243548786),(93,282281462375981986830377828375),(94,16912957555),(96,1288183428814151699),(97,849264348114804446113095409689),(99,435608955238972840955574955966514650595338),(100,8376924878735887951176224786104354),(101,239478555724504343815591098379219916448675210616553482),(102,34457485285851971472023567),(104,1121528813870055600),(105,124258908258418),(108,100065222246415),(111,279804675603069025610187005986),(112,132505379938449),(115,106115422830706),(116,72544035498902456233623639),(119,8486344548204064129138),(120,123615100178949695544115210),(124,16980517069),(126,8191345276106266869906),(138,238050106269721),(139,139103389196475),(141,36574175471421786637598734),(144,127003996086386),(146,1504264402646474766),(148,136349106503695),(149,67404108445089189312782391),(150,188023401275414),(151,100615582834826),(152,8855301948774091194429),(153,972865490711134344),(161,130870426222781869297434679),(162,8228225255655572308142),(164,96723363809133160428929071),(171,6862580653671873708057),(172,139100771704986),(173,1040449724912582770),(176,136903694426226),(177,91280651564806763794784270),(178,122610379088057),(179,56826413068072139926716430),(180,292764215570276366),(181,10589570629969407123512),(182,100615582826610),(183,1117023007769780336),(184,508942495779250218),(185,6752228993240006836360),(187,9150422813657874776121),(189,9187347839653445312657),(191,463918592119980049),(198,97863179329587),(200,27649777761),(202,8523400165387843002538),(205,247723820377620494),(207,138550948626460),(209,1139547609016713330),(210,1139547609352470712),(211,886437612163849164542370693178),(213,74962256289212361784475745),(214,3837386685925720252463),(215,10846928735012546469894),(216,1540294300318195734),(217,105565599539264),(222,1004408282301333551),(225,8781686107067412504746),(226,247725469846388753),(227,1035946121862733938),(228,2028481148843523742933278383104015),(229,9150449853955188408377),(230,33853797224871843596697634),(231,8486502191233452327059),(233,61057211016662830317445259),(235,9150666030035837517881),(237,1540278906014588953),(238,138550948839478),(239,1342104577746755594),(240,129757875617906),(244,76170812975722256273170514),(247,36574175471427284195876889),(248,8191300209317694275598),(249,102816619552918),(250,1693419987324641335),(251,139103389048946),(252,130872972157190267312922638),(254,869297542957056114),(256,1080966727188471920),(257,136351925117048),(258,11142342363015744405542),(262,508963389251969038),(263,896319142465953906),(264,614090803521047506708350033967),(266,2039867),(267,792356585627828945952193339446),(269,71937986173611153112129687),(279,66498853021029494653075510),(280,7084387479603508543502),(282,9298240004066326732914),(287,118209782145162),(288,139100771770507),(289,139104932602043),(294,72544035116048654251974678),(295,1378164162030886930),(297,1080966171660525626),(298,12282388594),(300,12550824050),(301,12013690994),(302,842273747041968275),(303,102816619585650),(304,100617327632498),(305,102816350888050),(308,138554572750960),(311,1116998272919207993),(313,34458075653723773915750434),(315,14430134386),(316,16712114290),(318,16980549746),(319,127008157302898),(320,102816149790862),(324,9150621010532305518689),(325,9150666050927229141048),(326,851280946833703062),(332,139104060137642),(338,999914572507381774),(341,134155586650226),(342,139104395690160),(343,1504281447962853390),(346,176477455400982),(347,4464621029226963197977),(352,134155586912370),(354,1071959527463968938),(360,134154512908402),(361,139101174235289),(363,15504007282),(365,842271545871089778),(371,1139528917520367730),(373,139103724560498),(375,6899906538516784431238),(376,1076463127560872050),(377,307039355139028683867243692060),(379,8892402629997194133705),(383,139100771729565),(385,139104597450945),(386,124808731189362),(387,134705409843314),(388,139104933027954),(389,139104664330354),(390,16980476089),(394,4827785482279489269639976083374219),(396,14295916658),(399,14161174642),(400,106115490013344),(401,118211057238130),(407,102816619372694),(409,1035949974918717653),(413,5132063715086895583741486452973622),(414,1139547609486778482),(416,122607359049743),(417,842273745968218226),(418,463924093771759633),(420,1139543212044017839),(422,9187577548526832779416),(423,122608969900166),(424,8486502191235264069766),(425,1612416770911297606),(426,15436898419),(427,770141927713751054),(428,136128400686889749762659555718424179056646),(429,15168323698),(430,2398342468351690096654),(432,8855473044873370066970),(433,16980345017),(434,999917328803168370),(435,9150404801458388541468),(436,15168037003),(437,842273745968128114),(438,842273746773524594),(441,181424519471114),(444,105565599457344),(447,16912957541),(449,6899870498174692049030),(450,1441254696840339512),(451,1540295401709166614),(452,7564079388915934544008),(454,508960088569348143),(457,9298275991627162722397),(458,139104395690141),(460,124259780747378),(461,12550627462),(462,136903292018802),(463,1139534964968824946),(465,999917328870719511),(468,157239827234838),(477,134155586707570),(478,130869909619371662761017361),(479,138550948528144),(480,1085494517279613073),(481,594272881453273220781851115656),(482,193529482362960),(485,62126769528879),(486,126458267099283),(487,1522279351851835410),(489,4169256925423617753102),(490,127558852591730),(491,139104060350578),(493,6899883986427813683214),(494,129757875880050),(495,1818639),(499,15168151666),(500,6899870498173819601010),(503,9335052415876452712462),(504,842270994436988975),(507,4169450593403546238990),(508,1139528916983570547),(509,4169432588351288385583),(514,1121530462801936498),(515,999910180501217394),(516,8892402627796626956433),(517,134152969150578),(518,9150666051477522923634),(519,8486502191785355919569),(520,74961592138866218084008086),(523,136903762043084),(524,119311441690777),(527,15168364658),(528,1085473625686122641),(530,1085463728604979342),(532,9335052412577918435442),(534,1139547610493182105),(539,124825907931285499985453078),(546,1017916329385050226),(551,846779544618819698),(552,227054990278726),(554,124257230536818),(556,102816082485383),(561,11437526291493953937430),(564,1085473625417654417),(566,136904768446639),(568,8855274904080005603375),(570,23757471843),(571,118761685311602),(572,134155586953330),(573,842274297670066290),(574,8486502173637977514081),(576,1292595222442278960),(583,128107534303346),(585,102816686727334),(587,188022327492633),(588,106115422945456),(589,842274297670320242),(591,1860050975252471830),(594,1540340479806595097),(597,1085497268072161425),(598,139102651064474),(599,1974494),(602,139103388975218),(603,118207097659506),(605,106398090698943959571112023),(606,1139516821147566234),(607,9298194947179332100238),(609,4464630027627306311705),(610,1098993770350174322),(613,10589570629969407123481),(614,74962256325246109491781767),(615,842273747645841542),(616,4612231007312976248857),(618,139104060408021),(619,129757540212911),(621,136903292051570),(622,19194560534),(624,139104932790425),(625,122060556353741),(626,58035154348203282918801422),(627,1288077326143430681),(629,1139547610761724018),(631,118207835979890),(640,10588976095993111519288),(641,35738087718959),(643,129755929460851),(647,292764765259087889),(648,139104932913266),(649,999920077314154653),(650,9298194958721854963759),(653,118208037216370),(654,1950157048700657686),(657,93696068076206599713513494),(658,127007150391410),(661,134155922456690),(663,9003087595286742491250),(664,216198623455821838),(665,69520134534379144305754226),(666,124257096065138),(668,120960709116018),(669,846779546564911218),(671,1139540461721452699),(672,16980517040),(673,391858252256043022),(674,508960089173049358),(676,842273747041992818),(677,127558852329586),(678,846779546565034098),(679,14094409842),(680,1099002568859426930),(681,36574175471417937675730958),(683,131953274781743),(684,124258371461295),(685,6936818045460558168178),(687,138553901662310),(688,1121514514984001650),(693,138548666589208),(696,950343094393421938),(700,224308694499386),(702,37783396483986388673069136),(703,96723363809152957745594416),(705,120960776331378),(706,139102986150002),(708,102266796138550),(709,188022327369750),(710,1080969470195408960),(711,9298239982621621100591),(712,8191345217275750178830),(717,102816619257970),(721,14351864145614343323654),(722,999917878961684594),(723,14647012050793696149510),(724,1747451633954258978),(725,282280554242609088729612304402),(726,14942159955973048975366),(727,15089733908562725388294),(728,1842027226129039394),(729,3449143),(730,139104060145778),(731,3514655),(732,15503868018),(733,11179569179659203969038),(734,40686628233238),(735,2029367048981885141006),(736,16107307089),(738,53332488175633),(739,3449113),(740,3514649),(741,3547417),(742,102815746203675),(743,163425615864559321056148537350),(744,188023401275474),(745,75263823593769874975285383),(752,1121530462063755417),(753,3547423),(755,1787984030600593442),(756,8523400165938068603033),(757,1080990361923018823),(758,217711624732730),(759,8228094636420488282251),(760,8855473044873369821198),(763,3186987),(766,219910647988282),(767,157233853964302),(770,3481903),(772,34155991687194967395319822),(773,3186995),(776,1292580925569687590),(778,1085497268072161446),(781,3547447),(782,16980345011),(785,1693419988129865753),(786,193531027005537),(789,12322934004627232448526),(793,3547457),(794,12282175635),(795,62128917102606),(797,307039356319737415769300418588),(798,3285347),(799,14942313105852063088706),(800,15052993570294320398402),(803,9335174029561080512725),(805,1585406169941024832),(806,1139532765609566362),(808,43985431379982),(809,3514703),(811,3187027),(812,1040428282691068039),(814,1135033562417520711),(819,16175087821),(820,8191264180520675368982),(821,1441187618846343197),(823,62129655578721),(826,1139516820946133137),(827,16174915754),(829,134702456782998),(830,26297162157928486757777430),(831,1139547607473184921),(834,100617059246218),(835,9335137990867450216649),(838,9298023790046486437952),(841,102816082608270),(843,34456821090471478885957638),(845,1818670),(846,3481969),(850,138552827338838),(851,56630687506446),(853,463918595878346769),(854,1139543212044009646),(856,544999333096554552),(857,1071952929722081295),(861,15976740386917927280662),(862,508960090381213718),(863,40686628061198),(864,16175128798),(865,123623216985055448724119566),(866,56630687686681),(867,26391433527322),(872,4464634536726974881817),(887,999910181373714586),(900,194069641224206),(930,15089945614032249954338),(931,157236001693710),(934,1585399022444314678),(935,121510599155912),(1002,436899746758737942),(1003,1080969473349263407),(1004,1504264404458881094),(1005,14832836817),(1006,12550873263),(1007,3383655),(1009,3383583),(1010,2629919),(1013,1117019159009239136),(1015,9298240007915624022157),(1016,2941215),(1017,292764765326098446),(1018,130873119857255742324539417),(1019,3449209),(1023,1117012018828288152),(1027,3383599),(1028,8523395679932774531207),(1030,544999333096456248),(1031,1693419988130340967),(1032,62128916914198),(1034,7084297404314104045593),(1037,3481959),(1038,4464580488031405129753),(1040,96768768483467),(1042,8523413698177427456135),(1043,102816351076506),(1044,29058351118),(1049,828762948495417479),(1050,12550750362),(1051,1441214007528063023),(1052,1080982122230399088),(1054,8191322754810400415879),(1055,9297861653862831333457),(1058,98416425255046),(1059,69520318997255801788555286),(1061,138550948593688),(1063,139104396050640),(1065,1139543212849643722),(1066,851216066922332174),(1067,1121530463808848073),(1068,3514721),(1071,3481935),(1074,10537361542),(1075,129755929600175),(1076,436899745752383536),(1079,999917878961627271),(1080,2398346976349900914710),(1082,252231818856939542),(1083,3449175),(1084,2810143),(1085,157785757630486),(1086,3383639),(1089,8486326530506415587462),(1092,3547439),(1093,2810191),(1096,1040432131183337622),(1097,16980353224),(1098,2892119),(1099,1116998272918749241),(1100,1121530462198112440),(1102,14315123807345938333762),(1105,842269348726972551),(1106,1139516821147631770),(1112,227053110976534),(1115,3383631),(1116,138548129792015),(1118,9298280537558256320614),(1120,2744607),(1124,47833453633550),(1126,1044962120432017583),(1127,1040432130981970062),(1128,106115422896285),(1129,157233853964305),(1131,13208413754460270542886),(1132,292764765326065678),(1133,7563885732483294199948),(1134,8781492448984833335435),(1135,216198623187353614),(1136,9150670558927857172656),(1137,1035930179346415643),(1138,75264635318068610969821394),(1139,391843957598208014),(1142,12550873242),(1143,589329282504743856253903773718),(1144,12483190880),(1146,1693488165703065656),(1148,2398346971951317467150),(1149,1116976274834137143),(1150,1139543212379734217),(1152,13208332681418425950255),(1156,102264246001680),(1157,1139532765609959624),(1158,1116992773347090489),(1160,139104597450972),(1161,1139532765609935048),(1163,1121515067021918378),(1164,102264782872600),(1165,102816619552915),(1166,16980476124),(1169,12322934004626560786446),(1170,25300221966),(1171,1139544860908855483),(1172,1657454966879428688),(1173,138554572169328),(1174,1139543210836107409),(1175,1116998270905163831),(1177,3449191),(1178,999917328870465671),(1179,8191349782456284315798),(1180,1071983718196101225),(1181,188030850195478),(1182,138555109081203),(1183,122059885076619),(1184,8855473062466562695215),(1185,2250768520160596934678),(1186,12953452704),(1191,13577312604388260847663),(1192,139104395927756),(1197,139103120760986),(1198,72846562344924362912047160),(1199,999917328870744214),(1200,13208332681419566800943),(1201,29058318350),(1203,126456320385126),(1204,47834258948118),(1205,19261038684),(1207,131953878524016),(1208,122059885224090),(1209,157236001456153),(1210,136351925076083),(1214,252231819058135054),(1216,1441220604597829661),(1219,23019135056),(1220,436896997980028950),(1221,869298094524833945),(1222,4169401060403439853593),(1226,53331682869262),(1227,6509772817),(1228,157234122432534),(1229,47833453641753),(1230,118211661627592),(1235,3514711),(1236,53331683262534),(1237,1544765462205054998),(1239,102815746965565),(1241,139104395927753),(1242,47834258915342),(1243,53331682869270),(1245,166029410254886),(1246,47833453641750),(1247,47833453879322),(1250,23623114825),(1252,20334911585),(1253,9150670557827942711496),(1254,1657452763560812561),(1256,1504264404458881038),(1257,508966138500882524),(1261,563003284097794077),(1262,869295894964674705),(1263,999917878962176135),(1265,157239760052279),(1267,193521630584924),(1268,8892402596457726746766),(1269,544999333566357584),(1271,1585335794821365789),(1273,9150666051479267958950),(1274,508963389251969106),(1276,157236001693722),(1277,13208413754460270772294),(1278,14832697501),(1281,1892574),(1285,85217117782030),(1287,53332488568849),(1289,999914579554689163),(1290,114905475268678),(1291,436896997980028953),(1293,14228742344),(1294,1396163716999209010),(1295,139104395796656),(1297,544999330948808729),(1298,19193348113),(1300,1589803107813351446),(1302,1139543211641413819),(1305,8523395679382683443335),(1307,238048629981240),(1311,8781442908838840983698),(1312,12655605966224876904504),(1315,86749319959964239933218841),(1317,184171888844814),(1319,11806781000567619321912),(1323,999917328870269063),(1324,193522435891229),(1325,28790497360),(1326,113652309244507547402813512),(1331,1085473625686147217),(1334,10552240255272455733265),(1335,8892402627796627103889),(1336,100954161410866409458188302),(1339,8855473083357954695207),(1341,1360149214235320362),(1343,183624683593798),(1344,7261830577983853547571568783458310),(1345,1012735900393173226457181380626),(1346,12619095225769386475590),(1347,139104597409985),(1349,252231818856939545),(1351,122408351372412926619615298),(1352,463901551636111385),(1355,23623245921),(1357,139104597278907),(1360,139104395952245),(1361,12282282134),(1362,1974487),(1363,21542740060),(1364,4464548965583463874585),(1365,9335119975917305544858),(1368,122060556165259),(1371,120960373448843),(1372,1135039063466459306),(1375,136903761952921),(1376,139104932954299),(1378,102816619511958),(1381,1139540462862344349),(1383,139104932823227),(1384,1892567),(1385,563016480116449336),(1386,1949911),(1391,31131869222130632009891854),(1394,139104597016685),(1395,157233853972505),(1397,69521130654015936266649614),(1407,19193315345),(1411,11806956639300933394492),(1412,183623811121199),(1414,122105197422657603369189401),(1415,130869909619371662828232738),(1421,15089733922307694616582),(1423,8781672607813335302286),(1424,14905419607257471377442),(1427,8855486620552499224726),(1429,103366643802266),(1430,157236001628185),(1432,117657945956491),(1435,62128917135374),(1440,103366643761299),(1442,8006855301971831169081),(1443,1139532765609918618),(1444,1441218405574606903),(1447,589329282504743856253971128342),(1448,114912589840528),(1449,1040449725516693654),(1451,6899906535768877908119),(1456,1040432681274695830),(1457,64684099083895969310842941),(1460,11142297321521979711502),(1471,1035927976296177703),(1475,1504258906229702670),(1482,1080966175620202523),(1485,16912957536),(1490,1035945574924869696),(1494,22482264144),(1498,968374537145409671),(1499,23623114769),(1500,127558852591782),(1507,67103352950441142543122578),(1508,8523413698176957669511),(1510,139104060244156),(1512,122060555919499),(1516,391858252927287366),(1519,132506990543024),(1522,139104597450940),(1523,12550643758),(1524,139104395681977),(1532,8597218688323234226386),(1533,1818799),(1534,1071953480082833547),(1536,6936818041062713122950),(1537,122056126210131),(1538,102265051635847),(1539,16443203759),(1541,1080963972637270070),(1545,139101174431920),(1546,1134986279256858705),(1547,702640713217220636),(1550,1135033558256771143),(1551,74962293209700666021634215),(1553,1044962119425318983),(1554,9298276032309361516649),(1557,1071986468854382766),(1563,819740354534367366),(1567,103366643802269),(1568,103366643810479),(1570,15089733908563463725062),(1571,999920077112828061),(1574,842274297670394009),(1575,1085463728873414798),(1581,102816686727318),(1582,842274297670328455),(1590,1040432681274720431),(1592,8781492448984833540251),(1594,139100771729562),(1598,139104396001450),(1601,1139516821147631786),(1603,117659959230487),(1604,963872585039691799),(1605,8486186851289478258711),(1606,139101174431904),(1608,9150620988537844391975),(1611,183623408468015),(1612,1504258906229653551),(1614,25233924197),(1615,14351864157160289263626),(1617,1139547061072363632),(1618,19193520154),(1619,1441214007528095791),(1622,1441187618913443865),(1628,16443203767),(1630,26391433494550),(1631,19193520150),(1633,292764765258956817),(1635,139100771704989),(1637,1040432681274515591),(1641,102816686727191),(1650,1121530463808970936),(1653,1396207697397170198),(1655,16175055023),(1656,12953297049),(1657,1585405616964206689),(1665,21542871137),(1667,16980516957),(1670,292766964819116057),(1672,12550791322),(1676,12550856861),(1677,12550619182),(1680,292764765326270486),(1682,1292558934397468686),(1683,211692274780913678),(1688,1585405617769676897),(1691,53332153016342),(1703,1914091971287982128),(1709,16980074653),(1710,102816686727303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebc1da89cb0ebd 0x131c3ac84171352 0xce41a3834b06ea 0x107c13b8467082a) (w 0xe3e23b853906e2 0x2a5c3af895103b9 0x1d6423b853906ea 0x8bc0c087e30cda)) (q (w 0x110409b838f01d6 0x286a117c46704ee 0x1694168835f07ea 0x3c06a80db082a) (w 0x14e42208069045e 0x1ce2034c27708ce 0x18dc04a80d91146 0x24d43ea83a30672))) (q (q (w 0x7742038151001e 0x224c3a78323026e 0xed4224827708ce 0x1192117c0690eb2) (w 0x1d641f981550676 0x1a411783310836 0x15f43ae433b88ce 0x1c2c22f876504fe)) (q (w 0x1d641da84490676 0x106c3b180690662 0x772117c75f045e 0x604075893708b6) (w 0x178c13b8467026e 0x11243ac846b0cf2 0x85c3b2427f80d2 0x1c2c369845f14de)))) (q (q (q (w 0x10642248999141e 0x25c40758371082e 0x9fc24784ef0646 0x1f6c13b84670ea2) (w 0x11ac33c85e30c66 0x13cc03484490eb2 0x29bc0654217845e 0x283c0c2804f0da6)) (q (w 0x106407586f10302 0xe2c24784ef082e 0x1c943ad8371086a 0x178c31987db0eaa) (w 0x1d6423586790b96 0x8bc27980690892 0x2544f487388197 0x60c25b89350da6))) (q (q (w 0x284c09b800f0b8a 0x85c0658323080e 0x9dc233822f09e6 0x1d6423586790bc6) (w 0x1d32065c0690892 0x19b42ba8765109e 0x1d4438589990fc6 0x354007893f0a36)) (q (w 0x3ac23b80690892 0xb5c2078bf90b4a 0x9dc23380cb083e 0x1c2c22f81dc842f) (w 0x1ce41f487511332 0x1a4224896b197e 0x85c191837701d6 0x32c23b84670b4a))))) (q (q (q (q (w 0x18dc3ac40698eb2 0x1d7c39c833f012a 0x13e427984fb0eba 0x114433640cb802a) (w 0xcb41be83cf13ce 0x14c324865b06e6 0x1c943ec83ab1506 0xed403480150eaa)) (q (w 0x14c45b819080a7 0x2a1443c818280a7 0x2c6c2d786570116 0x3ec07f8641113a) (w 0xcdc47e8764842f 0xebc10b83e10896 0x11ac4e2846f0702 0x543aa87250eb6))) (q (q (w 0x85e16b866700d2 0x13a41eb82f7066d 0xd6a117c2d70cce 0x19b443e83fd078e) (w 0x1a400a82d7042e 0xc244d98856842f 0x1ce213fc4e909d6 0x8f411d87530a06)) (q (w 0xedc01086d3043a 0x1d740ee80bb075e 0x1c94029875f042e 0x5407d87510eaa) (w 0x1672029c75900d2 0x14ac155843104ce 0x27ac26f853d07ba 0x1d8c3ac83b50cde)))) (q (q (q (w 0xb5c3af81dd0a22 0xcfc3ae83d50942 0x14c19c8069002a 0xcdc18c835a842f) (w 0xf5410b86670966 0xce419f875d05ae 0x14e034801500a6 0xcfc3ae822f03b9)) (q (w 0x32e03480cb002a 0xfec0fd81d105e5 0xed44a78837194e 0x19cc34e86790c66) (w 0x9ac49341d1952e 0x1ce40e8875311a2 0x117c4a88cc70ebe 0x16242bb85730eca))) (q (q (w 0x6c0aa87250eb6 0x119c0a241558eb2 0xdd43b286ef198e 0x6c2c48573029a) (w 0x6e0aa83350662 0xca0a2c1e5001d 0x2a9c5a44155837a 0x7ee4c383fe83a3)) (q (w 0x125433e82470555 0x1fba10bc1a10672 0x62c46d405d80ba 0x48c0a5841900ea) (w 0x1c00481110232 0x49c180898a80eb 0x46600380090222 0x62c08c82bb0269)))))) (q (q (q (q (q (w 0x1d400380090222 0x1c004811101ca 0x46620b8bc680eb 0xb42091c0f708c5) (w 0x1f944cc41278a7a 0x2a2a09ac1010cd6 0xd6408f414b8536 0x188a0c5c381023a)) (q (w 0x119c5fd423d8a7a 0xbde1598d5c85e7 0xc663c681011275 0xe9a196c27505a1) (w 0x2141db88d31182 0x1082198c327064a 0x1bdc19886d90602 0xbec620430199e2))) (q (q (w 0xcd6233893a85f7 0x3cc656862910fa 0xba415687988677 0xbec3b4833b05c6) (w 0x1dec19886d90476 0x22dc1d342fb8602 0x1b643148085076e 0xc9410e823b0622)) (q (w 0x119c3c64331864e 0xca419285430677 0x27f40a3817486b3 0x6241e0800f01c6) (w 0x86436c81e50372 0xd6403e80850682 0x1dec27a82e90662 0x1e6417d86f70602)))) (q (q (q (w 0x30fc3b440e3872a 0x3443cb40e381c6 0x18cc136823b1692 0x162c04286650db2) (w 0x119c3c681010a86 0xc043bd80e305c6 0x3463c78329064a 0x8ec4cc82810ed1)) (q (w 0x21433286d90bc6 0x4042a1858b00fa 0x1c4419d8329064a 0x292c37b40d181a2) (w 0x1cfc0028095192e 0x346193832501a2 0x2d2410e82e30559 0x3102071c29d0626))) (q (q (w 0x344257414785ea 0x8e4189877a81a3 0xebc2508519043a 0x19b4357846f0aca) (w 0xff4332887d0c66 0x1b620bac329064a 0x2141d784a10812 0x206c1d683a5090e)) (q (w 0x40449d866110be 0x1e341958327064a 0x1e62174c0d10f22 0x1a4c42787690aea) (w 0x68403e83af0942 0xeb41d2848d090e 0xc94330885f1036 0xba217dc32b064e))))) (q (q (q (q (w 0x119c67742e989e6 0xc9464b42e985d2 0x12343448653064e 0x1cfc0d483250656) (w 0x346068879105d2 0xba63448653192d 0xba419583251201 0xc9c19284f90f22)) (q (w 0x1464385bc85d3 0xc0639f8327064a 0x1cfc18082e90b41 0xba456a430184f6) (w 0xff2174c73f0602 0x1e3a180c329064a 0xcee42f83318fb2 0x1a24198c6530661))) (q (q (w 0xc9401c879713f6 0x1e4c3c8832b064e 0x2fec174434181a2 0xc94198435988ce) (w 0xcc60688793064e 0xeb432788770631 0xba4193869300fa 0x12340d083590682)) (q (w 0xc9419583310d12 0xcec33042e98f22 0x1e4c19383250632 0x3461748ad101a2) (w 0x8d616b81f70469 0xc9c19283b517b1 0x1e4c3c7878d0652 0x1d5413b839c85d3)))) (q (q (q (w 0x149218cc2e901a2 0x14d4007806b06ee 0x27ec3c88a3305ae 0x193c49983190f2e) (w 0xcac19383250fb2 0x1e4c3c780d10eaa 0xba6174827708ce 0x1afc04a8c4f0e7d)) (q (w 0x4dc03085c50db2 0x1e3c1748327064a 0xc641bb83228633 0x2adc07e431980d6) (w 0x3418c844917a2 0x257218cc27708ce 0x1bdc1d782a9098e 0x10644d4879706b6))) (q (q (w 0x13cc2c18375082e 0xba413b8327064a 0x3443aa80070ef6 0x54a195c5390f1e) (w 0x13bc1b6893708ba 0x1d540078935021e 0xc6413b846701a2 0xb5c1e641538656)) (q (w 0x3443aa81530a6a 0xc6625782e882a7 0x1437b80f50b79 0xcae19383250e7e) (w 0xec3c882fb0ba1 0xba40a9878d0652 0x54c3c683190656 0x5d627b81748633))))))) (q (q (q (q (q (q (w 0xa5c03282fb0f21 0x1e3418082e902ea 0x3443aa878f02a6 0x19464b873e80cb) (w 0xc94180866110be 0x1960a9878d064e 0x19603283190f2d 0x1e4423382fb1275)) (q (w 0x193c43b833482a7 0xc940a987930fb2 0x1da20a9c78f064e 0x3443aa857703e6) (w 0x54e0a980eb00ca 0x5d6233832b0f19 0x246c007415382a6 0x1cfc1b4845903e7))) (q (q (w 0x3ac2bb87690b7a 0x3443aa8327064a 0x1e4a174c06506aa 0x12bc0fcc1f90456) (w 0x1cfc04a8c970caa 0x1dec193832517f6 0x54c0688755000e 0x1acc0c2415385d2)) (q (w 0xba631985e30626 0x1f43c989e90db1 0xe941d687d9076e 0xc4217dc327064a) (w 0x87431986bf0b9a 0x1a4c109865500fa 0xc940db81e305f6 0x1e3c003877b064e)))) (q (q (q (w 0x15dc3b4815309f2 0x196068875500ca 0x1b0432a80eb03f1 0x5d464b85bd012a) (w 0xc940a980650e7e 0x1d54003877b064e 0xda40f9406581a2 0x2a0c03940d1836a)) (q (w 0x23c41da880f025a 0x1f7c32989a70d5e 0x128c19f848b0d12 0x2fc1e689750046) (w 0x344393800f0072 0xda42bb81a1036a 0x2fe032848306aa 0x128c4fa851f13d5))) (q (q (w 0x25d44788153876a 0x5d617980230072 0x26419f8a0b05dd 0xfdc1da85c10f36) (w 0x137c1b8807d043a 0x156456a86930426 0x2fc0ba81e309ae 0xd5427f84fb06d2)) (q (w 0x3b407840998906 0x38428b40bf80ca 0xfd4230859c81db 0x6043f2830e81e3) (w 0x6d6100877282eb 0xa4c188821b135d 0x1f8c14b8629051e 0x1f410e81830fe6))))) (q (q (q (q (w 0xcc0f186930426 0x7e627d81b703fe 0x94422c828d05b1 0x78c34983690136) (w 0x228c0f9409b81a2 0x26e1b480d10136 0x259c2bb80990369 0x1f41d786508133)) (q (w 0x7ce60f82190a2e 0xcfc48480850d7d 0xbcc0f980230476 0x26442984e906e2) (w 0x26c01c80bd12ce 0x135204dc4fb06aa 0x3e430a83371126 0x2a8a07cc1b709d2))) (q (q (w 0x23c41da89b701d6 0x3e42bb81b5036e 0x26e04d81f9017a 0x8240f682a70001) (w 0x8ac53d8837194e 0x604a876f0e4e 0x68417186151799 0x15020f6c2090622)) (q (w 0x1dcc27481ed043a 0x1f8c30286290002 0x25d404a81830bbe 0x15dc01c8379017a) (w 0x26c038800704f6 0xbf415640018906 0x2f7c028816e83e7 0x1ecc03f83af014a)))) (q (q (q (w 0x15cc0f987a70ad6 0x7ce0ff800509f2 0x1e2c2c781630291 0x181431484af000e) (w 0x2540c185df0fc6 0x3c087809b00e2 0x4dc0a6814f02a2 0x26e2b980bd08ce)) (q (w 0x5260f38c5d001d 0x73c1ec810d16a5 0x58e47680bc821b 0x52410cc8270179) (w 0x2f40b182910526 0x52604d800b021e 0xb820b1c10d001d 0x5240b181e70432))) (q (q (w 0x7fc04d80bd08ce 0x26e05e809b1a36 0x24aa0a4c8350179 0x1ecc04a8b37095e) (w 0x24d452b869300e2 0x15cc1b880bd08ce 0x5240a7843d001e 0x13c20a4c377017a)) (q (w 0x119c0a48507095e 0x87427d8c7082c7 0x1a7404a850900e2 0x2a5c1da8673132a) (w 0x24ac22181370f66 0x137c2b98677072e 0x119c05e81490a0e 0x1484040414982c6)))))) (q (q (q (q (q (w 0xa8c07986b108d6 0x27240d489ba8103 0x24ac56a84f90f8a 0x26c3b287b3095e) (w 0x119c0f1807103aa 0x26e0a480bd0ae6 0xbcc0a4c09500e1 0x15640dc835482c7)) (q (w 0x2d210cc693001e 0x2d641e87ff0326 0x64e27683750a0d 0xaaa10dcaab0a0d) (w 0x68416b854b11ea 0x1fdc1418285048e 0x1b04206428d8b66 0xa3c2b38404851f))) (q (q (w 0x56c1ea80a30376 0x119c00488090696 0x9f4572400985ae 0x17046468509062e) (w 0x8c411c82bb0f5a 0x1a740428005043a 0x28944788b9b0bbe 0x1b7438a876d027a)) (q (w 0x13a411788e082b7 0x96c00741bb8b3e 0xb5c2668369096a 0x1eb42e08923078a) (w 0x2e6c478815b0376 0x177c3f1885f0cda 0xe409e8085144a 0x167c3b687150dba)))) (q (q (q (w 0x56e00284670046 0xda4007831f06b5 0x8c62cf82d7099a 0x96e5c388e31329) (w 0xcfc09e80bb1379 0x1b8436a86cf0d9a 0xa3e032825b010a 0x17042338023175a)) (q (w 0xa4e0ad80050462 0xaae12d80851211 0xb665ca89970dc5 0x162446689cd0065) (w 0x21409287470672 0x178c34e82d91212 0x7fc23786790ce6 0x2eb401185c10556))) (q (q (w 0x17040ad800508ce 0x6dc05141258526 0x1622065c3390196 0xeac06580bd01f2) (w 0x19e42f1874704b6 0x32e237866d116e 0x24241df822f051d 0x19b445b80cb010a)) (q (w 0x494002859f08de 0x32e233802302b6 0x167c484822f077d 0x3ac484816c84b7) (w 0xcfc4df89bd0da6 0x1b5409e825b0dc2 0x8c0658c17076e 0xe4092815b08ce))))) (q (q (q (q (w 0x2bfc0548c888197 0xaa452740a9810a 0x49c2b141258efe 0x2c415182470496) (w 0xf1c09280070eb2 0x1f8c4da89250c52 0xea43d88085027a 0xe4237876d0e2a)) (q (w 0x216233802301ea 0x1eac5cd88f1045d 0x1db438a813d02fe 0xedc2e0802301ea) (w 0x216233859f010a 0x19e42f180a914d9 0x2a623380cb0046 0x2a40428bb70df5))) (q (q (w 0x2a8452e40858196 0xed401186e7025a 0x1a3c01c89b70766 0x112441f844d0c7e) (w 0x1fdc43b866d08d6 0x1f8c2e083b30762 0x3d427389b70bba 0x1b5436f86cd027a)) (q (w 0x32c04286dd0d96 0x21603284670046 0xb9404885ad1619 0x61409f8141018e) (w 0x26dc03f8033160e 0x1c34383870b01ea 0x18cc23380230e2e 0x11bc33c85cb0bc6)))) (q (q (q (w 0x63c0bd403380ca 0x49609b8d108153 0x11ac3d6412793f2 0x79c5ab415b8892) (w 0x1eb20bdc96f02a2 0x5ec2cd80390356 0x5ee11f810f08ce 0xaa40988b9502e9)) (q (w 0x1e1401c87c90a36 0xa5c09b817482ff 0x14ec24d836b05c6 0x1e1411f80eb02fe) (w 0x42e08586ff000e 0xddc55881e70435 0x5fe495896f02a2 0x5fc0858a0302f5))) (q (q (w 0x24d2085c23f08ce 0x8041b6888304ee 0x42c568846704be 0xcdc12a82e682f7) (w 0x20e44af891306ea 0x42c233817b04d2 0x86e1b886be82f7 0x92e0bd825112dd)) (q (w 0x7540c985d30169 0x16ec287820b0dc6 0xd401683d10826 0x1c3c28027126a) (w 0x1c4233817f02c6 0x68449582ff0402 0x92c1488297052a 0x9e085817b12de)))))))) (q (q (q (q (q (q (q (w 0x9c007814f0219 0x5ec4b7817f0402 0xd2c051402788ce 0x13b41cf8314805b) (w 0x13e411a81e105ae 0x24018802c8147 0xb610f81cc8013 0x2ae2018c2370f09)) (q (w 0x2d60f384f905ae 0xb42085c5eb1335 0x37406d80d50cf6 0x25ba06dc14f12de) (w 0x3540e340dd829e 0x3541b087a081ab 0x37406d875f026e 0x36e0a7896f0242))) (q (q (w 0x106c3e486d10f59 0x1ac43d640dd8892 0x1f2415184490f92 0xb4429e80390dfe) (w 0x1104277810501ae 0x9a206bc31f01b6 0x43618f80db0c9a 0x43438d896b1331)) (q (w 0x36c22084490f5a 0x1e840808773063e 0x6aa06bc75f01ae 0x9a40d187ad05ae) (w 0x35c13085350016 0x134c17040d7863e 0x35c00582db01a6 0x3406d831f088e)))) (q (q (q (w 0xb6c196844e81a7 0xc7c06d800d0016 0x3413e8268801b 0x1bfc67881d681af) (w 0x266431185630e36 0x199443e85e30d5e 0x1f2413d8101025a 0x28742ae8486821b)) (q (w 0x1994330861b1036 0x1d7c080810d025a 0x98423987bf0bd6 0xb44160852b048e) (w 0x1dcc01c87c901ae 0x34c23387a1001a 0x95c4b7800d863e 0x3449580db18ea))) (q (q (w 0x1682006c00d12de 0x1942d340d385e2 0x36e03285ac81af 0x18ea086c0650b5d) (w 0x194320412180ca 0x5fe03285a282f7 0x31120c9c0651635 0x19454741a380ca)) (q (w 0x7860328c9e839b 0x1a5a100c0650b9d 0x194361423580ca 0x12e032804a8497) (w 0x31a00fc065003d 0x19406f40c780ca 0x2ee03280ba81bf 0x2c3a0a1c0650285))))) (q (q (q (q (w 0x194046425b80ca 0x98603283bc811b 0x722041c0650105 0x19406441c980ca) (w 0x196032818a8193 0x1c05a81e70145 0x2d6006800e8147 0x1ac17040a38146)) (q (w 0x11920c5c0b50736 0x11044b884bd0666 0x1d413b839b00d6 0x28c0c580b504c6) (w 0xe6c277406b88ce 0xe44012406b80d6 0x1b8c0c783890a72 0x12dc20c87ad132e))) (q (q (w 0x9dc20a802908ee 0xc2c208402588ce 0x112417c833d0b32 0x119c52c846b0f96) (w 0x1eb4035847704ee 0x1bfc57387e30cda 0x1ac003875f004a 0x166411e87c8804b)) (q (w 0x1f2c22482f9067a 0x19b43d68a5908d6 0x1bfc2ee87e30fee 0x9407581090302) (w 0x1c3af871b08ee 0x960a6813700d6 0x14f433c851d05a1 0x1f2415180dd08d6)))) (q (q (q (w 0x1d3c08c86ff0f5a 0x25c407581090892 0x11dc22384ef0882 0x1ac005802504ee) (w 0x2e23380070ebe 0x31c2ff804f0301 0x19e431985e30b96 0x1d7c37f846b11f6)) (q (w 0x43c08484490232 0x13bc220897101d6 0x9dc23387310f6e 0x57c2354025801a) (w 0x1f8c2e3866d023a 0x3cc6868ae70bba 0x43c14a40298536 0x242c3e5406b84be))) (q (q (w 0x158420c81d713b6 0x1c6c01486ff00b6 0x1e140128137029a 0x1d7c23b87ad0016) (w 0x119c13b893500d6 0x2c49f800e8017 0x2e006827708ce 0x6f2012c2c30045)) (q (w 0x119c2d24029800e 0x1d6003815480d7 0xd92051c4fd0999 0x9fc0dd40dd88ce) (w 0x476075816c8233 0x1c8409e8577137a 0x55616184670046 0x1a1208ec5770239)))))) (q (q (q (q (q (w 0x26241da82690166 0x119c01187b3023a 0xd12059c2c3000a 0x2cc3748c150176) (w 0x119c01187370aee 0x1c140aa87b30586 0x2ce003878b0552 0x61443e83a10801)) (q (w 0x3d43e88a4700a2 0x1f2c01c8051875e 0x1c3c5859f076a 0x1f4208ec0230e0a) (w 0x172c06382a90072 0x19e40a086330bc6 0x3d408e846f136e 0x8c39b87bd0e0a))) (q (q (w 0x476003878b0586 0x5165b081030289 0x55600282b91899 0x5560aa82150ef1) (w 0x127410e81a11979 0xcfc3e588bd014a 0x204428a83af0672 0x254382807f1192)) (q (w 0x1ecc2cf8071000a 0x2963d387650202 0x57e24188bd08d9 0x19e40c5c5e3024d) (w 0x142a0afc15f152e 0x87434e83391272 0xed40958673142e 0x266a095c59f152e)))) (q (q (q (w 0x57c0ddcc1d024a 0x19920afc7a70e0a 0x307408084010316 0xa5c48b418b8eca) (w 0x78c054878b070a 0x28fc49488668153 0xabc6888371029e 0x217c31480a91172)) (q (w 0x78c2ef87e30d3a 0x2940af859f024e 0x1f2c1da87a70eca 0x12c423640a98f66) (w 0x1f2a054c0a50152 0x1f8c33b866d152e 0x119c3d3812703c6 0x62c0548abf0f66))) (q (q (w 0x1d9401c80a502be 0x2963d984670f4e 0x6ec0db82b30925 0x32e467240a98f4e) (w 0x20443e585150566 0x3d43bc80a900e2 0x2940aa8705023a 0x2963d984670f4e)) (q (w 0x1fc40880510f95 0x1c4002870501ea 0x1fe3d987a70b3e 0x307433c81b705d1) (w 0x1c3c58a1708de 0x1440da40a981ea 0x47415480a9076a 0x1f443d3859f0e0a))))) (q (q (q (q (w 0x1ca028c0070f16 0x1d142508c251846 0x1ef440683130aca 0x1c3c587d10e6e) (w 0x17bc164877880e7 0xb8c0758845136e 0x6dc5838b610bd2 0x1fdc03982971066)) (q (w 0x18cc336887d0ce2 0x1e9c1da8a970cf2 0x1c3c5807f00a2 0x1ce23387b3014a) (w 0x1f1440781530191 0x19b433887f700e6 0x1f443d38737152e 0x1ce3d98467014a))) (q (q (w 0x14f428f825505a1 0x9443bc40a9878e 0x1f4414b80b30522 0x2943d38c1d0f8a) (w 0x22c086411d88ce 0xecc0bd81210496 0x1ac44068a7f07c6 0x3fc07d80a9023a)) (q (w 0x21f409685d101d6 0x1cdc3de87e3116e 0x1f143d980a50fa2 0x2a623387a7183a) (w 0x1de408188dd001d 0xa5c059811d1066 0x8ec28c84a10aca 0x1abc23783af182a)))) (q (q (q (w 0x1443e8859f0cda 0x294003878b00fe 0x1f1403987cb0f66 0x2a423387a7183a) (w 0x1ba411d8bfc8153 0x40c0838aff001e 0x9945b040b381d6 0x8ec679411d9122)) (q (w 0x3c3f18bfd0cda 0x47408181070166 0x1cc3e580a9036e 0x1c3c5807f00a2) (w 0x119c05287b30b3e 0x124417486b880a3 0xd3c2508b4f03ea 0x8ec1e086590a32))) (q (q (w 0x4042cf83af182a 0xa743d984670f4e 0x2943e880510eca 0x19c421b828c80e7) (w 0x1fe237880d0cda 0x1f443d9829d00e6 0x1443b28101014a 0x1fa039c4670f4e)) (q (w 0x1fe3d387650202 0x11a40c7826d14cd 0x1de2059cc150153 0x1fc09e82970932) (w 0x33c439080b3136e 0x1e9c3b281010f66 0x278c21240b38472 0x207435c81a10bc6))))))) (q (q (q (q (q (q (w 0x305428c84a10aca 0x1c14151807f075e 0x1cc3c582390166 0x1f443d987a70b3e) (w 0x1443b28467014a 0x239c294828c80e7 0x17fc15185dd136a 0x1c400280950e0a)) (q (w 0x8dc4ee40b38202 0x1e2c38287471172 0xa5c14e82a30bc6 0xed454b807f0cf2) (w 0x1e9c05980730f96 0x119c05287d10f66 0x1462039c0510eca 0x1f411d842506a6))) (q (q (w 0x1f2c65f874700e2 0xebc1da85e31036 0x262433286610dd2 0x1f1460e812d068a) (w 0x1443b2810100e6 0x167c23387a70f66 0x1ce13b844080a3 0x12ba03fc2a300c9)) (q (w 0x97c1f887cb00a2 0x2963bc80070f16 0x1de405287dd00e1 0x2ce02885a0814b) (w 0x97c24d82750a5e 0x29424d847b0382 0x156c14841038586 0x2940aac25f08f6)))) (q (q (q (w 0xa02081c2c30206 0x1f8c3148311043a 0x4dc007818100c2 0x78c171854904ba) (w 0x11ec148815501d6 0x40c003878b04be 0xd12030c2c3014a 0x40e3d380a58202)) (q (w 0x98403884fb0165 0x1ef445c8b870caa 0x1e9c1db809f0e6e 0x40c3b280070f16) (w 0xa742918562813f 0x40e22c8b608167 0x57e0f281d30489 0x21641ff8c0308d5))) (q (q (w 0x5ee314863110fa 0x30420080190105 0x17242db89a7023e 0x660798a1d0c32) (w 0x47c06080130401 0xb5c22a4013809e 0xc611d80308107 0x76a060c3b50549)) (q (w 0x26520c5c6ff0bd6 0x3ac42a41bb875e 0x7060a681fc837b 0xcda0e9c41900d5) (w 0x10520fec46712be 0x4140e3420188ce 0x71e11d8070820b 0x85606b864506e5))))) (q (q (q (q (w 0x15b211ec3af14b5 0x136c13c843911da 0x92e2b98050848b 0x258414382470319) (w 0x178c26e418d8352 0x11ac17186791656 0x976224842f1552 0x604092c12500e1)) (q (w 0x8c12e816b197e 0xd8a130c2a908ce 0x8c0b2cc5b02ca 0x1df43d3826101d6) (w 0x15cc23387a5000e 0x1c2131c4670f36 0x11ac6888679022a 0x247208ac449085e))) (q (q (w 0x1f8c3368a9702de 0x2cb4092897282df 0x1ddc08a816f024b 0x15cc02885770f62) (w 0xe040ae8120822b 0x147c51186b1101a 0x34dc00081570792 0x15dc2b988f10ede)) (q (w 0x127c33640018552 0x158a090c46b0d62 0x5be3fb8877070e 0x18b41c28b2d00e1) (w 0x5be154816f0bba 0x603a81150002 0x49408ac33f10f5 0x2902134c7770f86)))) (q (q (q (w 0x5dc09681210892 0x15dc478837912ce 0x15dc0b782688243 0x285c1a4858c82ef) (w 0x1dfc0148ba500e2 0xd54134812102ee 0x15dc00384670002 0x3222000c57300a2)) (q (w 0x14400080eb02ca 0x119c13185730aee 0x21dc0d882828003 0x19c2ee826f0b66) (w 0x543bb8763024a 0x25f2090c577190e 0xa8c00c80b10392 0x1c9c3b784c30102))) (q (q (w 0x662bb88f10b12 0x19c0b7801d0efd 0x15cc02881210032 0x119c0008015190e) (w 0x178c2e580c68003 0x26dc33c81410c66 0x194235401988de 0x257411e8630803b)) (q (w 0x1962cf84e901c6 0x158c29e83c70989 0x1fd433286b9092e 0x462040c2a904be) (w 0xed43e480c78476 0x1b1450b812900e2 0xbac3e1833f0d4e 0x408cc4670f4a)))))) (q (q (q (q (q (w 0x4842ba80508243 0x34641c941218eee 0x4943f1866d08d6 0x48408c84670f4a) (w 0x209422241198002 0x8c2cd825f05ae 0x4ec0dd412188ce 0x13a405f895d0116)) (q (w 0xbfc389857904c2 0x94011859f0af6 0x9615484670e56 0x1c4c0a68b6309a1) (w 0x1e84012805113b6 0x97c090879f0142 0x1df415480010046 0x9608c8467000e))) (q (q (w 0x614164815d0199 0x1ae41f185e312e6 0x14f42b18a230d62 0xaa40ab83c70a56) (w 0x33603a80bf81ea 0x14f4090c45f1221 0xebc070880d010a 0x167c27483d712ba)) (q (w 0x1ed4397801881c3 0xaa405083b50ee2 0x117c520412581ea 0x17ac0858b950802) (w 0x494085c0f50552 0xaa407080cd024b 0x3360008119004a 0xac0abc45f0b09)))) (q (q (q (w 0x3360008007019a 0x2b4c55485810d61 0x1440d981658552 0x33608c8007019a) (w 0x2040148be70055 0x4640038001019a 0x117c38a4025804a 0x26f4520813d0053)) (q (w 0x336233879b0802 0x33419f82eb0f55 0x3d4040876d1736 0xaa4233879b0002) (w 0x1c012877f0f62 0x76c16689aa804b 0x23bc2ee833913f2 0x3dc2cf82d7051a))) (q (q (w 0x1aec35740818546 0xb5c5a740f58d72 0x11ac00b807e81ef 0x186c336811f050a) (w 0x199443e81410b96 0x5e0ed89bf142e 0x42a03fc59f01ed 0x6405f80e1076a)) (q (w 0x54000890d03ba 0x1d6c3928467190e 0x6601287510ec6 0x614019867501b1) (w 0x19e44db85e3027a 0x8bc3af8a97076a 0x1d7a019c7510b3e 0x1b4c1d783b5125a))))) (q (q (q (q (w 0x36619f8345142e 0xb5c01982710775 0x643a980d90eba 0x5464381dd0002) (w 0x14200cc02508ce 0x4d42ba871f02ae 0x2fc09240338eee 0xcc0b2805100ca)) (q (w 0x119c00a8001121a 0xa1a019c019004a 0x19b40d0861b1162 0x1f2454b812b0cf2) (w 0x15d4028859f045e 0xed449687c8817f 0xd1450b86e7075e 0x14405f87c3067e))) (q (q (w 0x2fe3c487770aea 0x20403f80c30949 0x2e9400b40818546 0xa8c39487810ece) (w 0x30c096877081b3 0x17ac398801681ef 0x28a454b40178546 0x327429e8303002e)) (q (w 0x36407b80f50c46 0x15ec15184670102 0x19942e58012802f 0x76c4df88c914b2) (w 0xa3419c85dd0ce2 0x4e2ba82a300fe 0x2442e5866d0039 0x285c332887d0116)))) (q (q (q (w 0x19740ed89bf1192 0xdfc2ba87270026 0x2fc151801700a2 0x119c64380150066) (w 0x4e00c80250002 0x2cb409b815900e1 0x59402884cb12e6 0x119c643801504ba)) (q (w 0xb5c1cc40178ec6 0xed401882808033 0x285c369807d00e2 0xcfc1a286a70d8a) (w 0x400b80190eba 0x9400a8c870026 0x5243a3401788ce 0x1940c58501024e))) (q (q (w 0x9a40b280510186 0x54000890d0032 0xb0c0128467190e 0x6200ec0170026) (w 0x76a00cc0130002 0x15ec03380c3174a 0x1b1468d40318586 0xce0158783029a)) (q (w 0x17740d085b30245 0x78c11c81270426 0x296438c40658b3e 0x1f8c123866d11a2) (w 0x25459686c515d6 0x2a5c2f54081802a 0x1f43f188c90cda 0x1c425f812700ca))))))))) (q (q (q (q (q (q (q (q (w 0x14415180330102 0x9a423380150062 0x54000801d0032 0xb0c0128467190e) (w 0x85a009c0170026 0x1fc295854b078e 0x334181877e802f 0x1eac3f5833f0f5a)) (q (w 0x159429e84a1002e 0x1db45cd80f50c46 0x137200bc7b10546 0x12143d54019824e) (w 0xa342b2812303b6 0xa8c3fb85b310ee 0x177400c8016803b 0x4c3ac87b1003a))) (q (q (w 0x9400a8001190e 0x40c422400188ce 0x8740f6401398da 0x181431481f309d2) (w 0x2542ef87e30dfe 0x4c0388cbf1022 0x1bec2338c5b1662 0x11437f40139232)) (q (w 0x1be438186fd02a6 0x5e000891908ce 0x1b2c27484ab1125 0x32fc66186ff02d6) (w 0xa5c3ee8071071a 0x1c0c48c80170026 0xffa009c0010df6 0x1fdc2d988770166)))) (q (q (q (w 0x246400c85dd002f 0x1bc4009856a803b 0x1c0c23386f9003a 0x71c01040138002) (w 0xed42f186ff197e 0x262433286cb075e 0x7619f812d068a 0x1be400e82eb0df9)) (q (w 0x9600086fb08ce 0xa442b882750989 0xc612f847b02aa 0x1bf423588950259) (w 0xc414b808315a6 0x94028884b04be 0x1bec23386f90e06 0x1bfa012c0130002))) (q (q (w 0xa341178671152e 0x62019c01d0dfa 0x1444258ad312d6 0x94378826f0066) (w 0x1be4381859f0026 0x437a86fb08ce 0x119c6698c868027 0xe345f486fe804b)) (q (w 0x1bd437d87dd00e2 0x4c48c8025052e 0x95414840258002 0x4c64380eb052e) (w 0xc2019c02508ce 0x1c0c27480e1061a 0x321c00086f50df6 0xcc01284670026))))) (q (q (q (q (w 0x19b4064880c808b 0x11437f8a97076a 0x9401982eb0dfa 0x1bec37c87030dda) (w 0x119c0098c870002 0xce000856a804b 0xcc14b80311095 0xc60008467190e)) (q (w 0x1bac425814d0685 0x144019803113b6 0x4c0758c87004a 0x437a84670df6) (w 0x22c467589f28027 0x2a5c33c866d0c36 0x246416b822f0dfe 0x167c643801d0dfa))) (q (q (w 0x1bec00386f10df2 0x119c00980670de6 0x42b5801d8002 0x29640e086ea804b) (w 0x212c00c87e30cda 0x9438280070de2 0x119c37c86fb190e 0x400e8013000e)) (q (w 0xd32009c0390003 0x2b3c2aa842f11da 0x92c009800108ce 0x9e4205800e8027) (w 0x7601c82f70b36 0x10e421388ed1131 0x9e412284db07da 0xe4009800108ce)))) (q (q (q (w 0x68414240018002 0x332c0a2401385d2 0xba403e8297119e 0x6dc000859f030a) (w 0x300410e8854804b 0x4dc665807d01d6 0x1f744678ac5032a 0x140f1807503f2)) (q (w 0x5401180318002 0x3ac08e403388ce 0x2a5c33c85e3004a 0x3e401881b511e2) (w 0x15dc000800500ea 0x1dca012c57300a2 0x19c40718031952e 0x25d41bc80170c5a))) (q (q (w 0x75a022c5770b12 0xe1454b846b1a0e 0x20d2032c6290cda 0x1d60f18181026e) (w 0x1f8c33680650c95 0x15cc028804500ea 0x20d42178a9a808b 0x4042c481e3180e)) (q (w 0x1162b98051008a 0xe1408080170c59 0x1dfc44b87590eda 0x9400bc0450f62) (w 0xcc2bb8001000a 0x15cc33f8050804b 0x400280250072 0x8c097832e804b)))))) (q (q (q (q (q (w 0x119c00a800108ce 0x11634280008067 0x29436a406586d2 0x344203ac7710ea2) (w 0x1d403fc5590876 0xda4019806506aa 0x15dc000800506aa 0x1fc3b64065804a)) (q (w 0xd542bb8001000a 0x2852032c02500ca 0x2f4429802106e2 0xcc2cf8771067e) (w 0x4002835506d2 0x167c0f182c48067 0xcc3b640758476 0x9411d80750aee))) (q (q (w 0xce0328001000a 0xcbc21d88a30705 0xda4000855901a2 0xd5400080050132) (w 0x1d400b801480eb 0x94000800508ce 0x5e2bb803300ca 0xe4019c35500fd)) (q (w 0x940008005002e 0x960548000802f 0x8e401281470195 0x9600b800119e2) (w 0x32c11b818f1289 0x1d600b800100cb 0x1eb203fccf10001 0x177c34e89950a1a)))) (q (q (q (w 0xbc5dc81830942 0x8640dc84df00fa 0x5442e0800f0a0e 0x8dc5a081370876) (w 0x51c17a8835043a 0x9403f807503c6 0x960008005002e 0x1400b8cf100e9)) (q (w 0xcc00240178002 0x5e01280170002 0x4e2cf861b0025 0xf9c13e85510b31) (w 0x9f40904025802e 0xce11d80ec805f 0x3c051823b1791 0xb5c2dc8369063e))) (q (q (w 0x1d60008005002e 0x5c01d80010196 0x5e433380788103 0xda421c842b0462) (w 0xb5c2dc807507ce 0x40728005002e 0xee00b803b0102 0x1d6274823b11c1)) (q (w 0x166417182b50621 0x20841e3842b043a 0x20cc00780eb05a2 0x18d40b6825504fa) (w 0x400280170562 0x400b80cb0056 0x5c0ab84670046 0x8ec410804480f3))))) (q (q (q (q (w 0x4dc32e89bc808b 0x25c02e81e500da 0x5b434280eb06ee 0x11423380230b3e) (w 0x32c0008005002e 0x17603c803b0002 0x8c2af8345077d 0x3ac5cd803b08ce)) (q (w 0x5c03c800102da 0xddc0af882080db 0xac4342883310ca 0x1b40228001000a) (w 0x116000800500ba 0x17600b81570109 0x31a029c10100a5 0x1b60008005002e))) (q (q (w 0x21a43398d4f0261 0x13240e1821d08d6 0x10ac2a785b509be 0x14012859f0892) (w 0x174036802b0002 0x17601d8017008a 0x18a4026c87d0099 0x70c1e3821d0622)) (q (w 0x166426482d105c6 0x142cf891d0c3a 0x9400b827d0002 0x1d6444b805e804b) (w 0x174168876d0e2a 0x8c01580250856 0x11400b827d08ce 0x9600b81570076)))) (q (q (q (w 0x4c332812d0abd 0x40028203053a 0x6cc02884670046 0x8c00b805303ba) (w 0x144022803b08ce 0x13b42754013804a 0x4a012c423157e 0x10e416840138072)) (q (w 0x5c12c8c07106a 0x5e000800503c6 0x18443a340138026 0x403280048057) (w 0x1fc00940018026 0x1a02000c0170002 0x2fea002c475021a 0x425740138002))) (q (q (w 0xee0008a02802f 0x232022c00119dd 0x4c03840518b62 0x19e4048896280bb) (w 0x4e44f381e102fe 0x265202fc15d0276 0x17c4db81e10116 0xc4c17682330b52)) (q (w 0x42d0405f9692 0x1b6277802280cb 0x1e60cb82050e61 0xd5403fcbfb0d59) (w 0x2a8a040c0010076 0x25411586090342 0x26423e8071020e 0xed40f786f30946))))))) (q (q (q (q (q (q (w 0x20e00087730ee2 0x20c3a881cb00bd 0xed4020870d1a06 0x1dcc393876f12ea) (w 0x15dc000803b0102 0x27c374404191e2 0xde402080bc80bf 0x20607180688083)) (q (w 0x20e000864d0e29 0x11f2042c3cb0d35 0x151204bc001021e 0x17b43b980d70122) (w 0x1c3409d81390d0e 0x2d1c07583710eda 0x9dc27783230c9a 0x43bc8727026e))) (q (q (w 0x1c340d185788133 0x423e80110e4e 0x17444458c968147 0x193422183c706e2) (w 0xcfc09b80a308be 0x1c43b880990046 0x1db40008779008a 0x28e01d80410eee)) (q (w 0xed431b817d1311 0x28c3b9876d014b 0x2640118771067e 0x38a051c03b0082) (w 0x1db4000810102f6 0x2a63a880230eee 0x128c0fa81430d71 0x1d440e580a90ee6)))) (q (q (q (w 0x1dc404c80230146 0x10401d87770ef2 0xc1c6154099826e 0x13cc22f864d0b2a) (w 0x427f871f1946 0x2a604b84ee8147 0xc4447c817d02f5 0x10a2059c001026e)) (q (w 0x874000895b143e 0x4dc05480230166 0x11403882cf0592 0x244418386ac8167) (w 0x2cc0418029017f 0x4f409b80450146 0x41c0c481728053 0x27f4554803f0e0a))) (q (q (w 0x326454040838892 0x1984253885f1036 0xf1c1b885d103d2 0x11d404184410886) (w 0x19741df86810bea 0x8c04f819301b6 0x4dc23e80a90022 0x9ec164813f0282)) (q (w 0x4f439087370f8a 0xa43e887b30002 0x8c4fa87b08053 0x117c3268073078e) (w 0x4dc3e1871f0f92 0x292041c001027a 0x27e471871b067e 0x2cdc1da817d03f5))))) (q (q (q (q (w 0x123415381ae8147 0x217c40d830f1932 0x199433084750c66 0x36c2e886810bea) (w 0x1cc43df85eb0326 0xdc409f81410146 0x117c3268443078e 0x2a40088023013e)) (q (w 0x9ec09e813708fa 0xf2c3d6409f8002 0x20c04f801300e2 0x2143e540838592) (w 0xec0148083010b 0xa600080990082 0x1b6075810100d9 0xd9c385808390e2))) (q (q (w 0x77414e8082813f 0xa404f81570fa2 0x26409e82cd0592 0x1c2014c041026e) (w 0x9545da408399de 0xf2c17980708133 0x13ec03a409f804e 0x28e4a1817480eb)) (q (w 0x427486871395 0x2cc1d783ee8167 0x254061c0010d0e 0x131c07881fc818f) (w 0x244c17180fd06ea 0x257c06a8b491126 0x1a420f84ef00d6 0x1c2064c00104ee)))) (q (q (q (w 0x31e13b8045018e 0x1db4060c0010181 0x2640d5876c8197 0x32c04a80710002) (w 0x26613b80c70ee6 0x8426c821d06ad 0x2c241d784e909e6 0x1afc2ef837110be)) (q (w 0x11403880950306 0x1dc404c8023067e 0x11d431e85fc818f 0x60c2ee8933034e) (w 0x35c07d89bc8197 0x24401187270bda 0xcfc06380cb0116 0x1ddc3b880990046))) (q (q (w 0x2d4405f843e8117 0x287c01080ed1126 0x427483d709e6 0xd7416383108043) (w 0x24410e80208123 0x1c40c187e30c52 0x1c404a8041008a 0x104014808b008a)) (q (w 0xf1c1fe40218076 0x17ac5388371087e 0x4c03883cb02b6 0x177443b809f0046) (w 0x1f8c33685df10be 0xf7a048c0010306 0x22c04880998002 0x104014803b0042)))))) (q (q (q (q (q (w 0xce410d85388043 0x30144af841513fa 0x9dc23e80a9012e 0x12ea045c7b30002) (w 0xdc43d980918002 0x22c011833f0d7e 0x17743f188770cda 0x20a045c7c50306)) (q (w 0x214000808b012a 0xec01087790fa2 0x8600080290082 0x225a041c2770185) (w 0x1644051844912d6 0x60c04180230202 0xec3e180410052 0x401087630eee))) (q (q (w 0x4a40198070810b 0x13cc1eb8085012a 0x1d72019c04109d2 0x21dc0718053025a) (w 0x18a404080230bba 0x20601d80410fc6 0x1d413b80dd0165 0x10401d80530046)) (q (w 0x6040c1809500e2 0x8401480330102 0x1f2406087b08067 0x1db4060877280eb) (w 0xa7406480eb0146 0x60c3f1862900ea 0x1062040c06904ee 0x1ac4af87031216)))) (q (q (q (w 0x178c0c080eb01e6 0x1f243d88a970cf2 0x1db2042c00104ee 0x32407580a30062) (w 0x1a414e86290cda 0x244c01a8b1e8063 0x3ac4af841506a2 0x21401887e30302)) (q (w 0x1f404a807109f6 0x9dc034841f0102 0x2a5c3df40318002 0x225c0514035825a) (w 0x19b401a876d0eb2 0x6042ee87e310ee 0xec018802300a6 0xcc02080210052))) (q (q (w 0x19e4319866a8063 0x112422e846b033e 0x10643d983750a72 0x3cc011870500d6) (w 0xa7405180eb0202 0xc43bc87d10eca 0x8602080290042 0x242014c10702d9)) (q (w 0x217c33683ad06e2 0x17742ef87e310ee 0x594014884a8063 0x15ec3bb8b9b08fa) (w 0x15c10a40338002 0xd65c383ad06f6 0xec02080330041 0xd607f80348067))))) (q (q (q (q (w 0xce01085750065 0x2b4c358858103a1 0x1d4401087770eda 0x842ba80330396) (w 0x4f4017870e8043 0x2e94018402f8ece 0x25404181830046 0xec3c1804500e2)) (q (w 0x1d9c2ba878b005e 0x843bf80410042 0x8c5d280a4805f 0x1bc15b884a8063) (w 0x13bc28d864d0ea6 0x1c3c01882770152 0x1e0c3b38137027a 0x26406040318002))) (q (q (w 0x843c2804104ee 0x15e05d89b68067 0xc402b80330045 0x10401787850b1a) (w 0xec3c187890e52 0x12a010c0210efe 0x2392017c88900ee 0x413b8309067a)) (q (w 0xce00084e28063 0x16fc0c382cb1a49 0x12e22f8aca8083 0x1b2002c19d0009) (w 0x6443df4057826e 0x2540c28adf0fc6 0x15dc1678057059a 0x1eac04a8ade80fb)))) (q (q (q (w 0xb34167805700fa 0x12c38240578aee 0x14e401984c70832 0xd42019c27713fa) (w 0x1ac4af8033180a 0xec036841f04ee 0x40401180eb01e6 0xce2ba85770002)) (q (w 0x102025ca9714ed 0x1f8c336804b012a 0x12025c0710302 0x122404780890492) (w 0x2dfc3f58041050e 0x12c2bb87ab0f5a 0x6042ee85b31266 0x1c400380570066))) (q (q (w 0x1601c803b0026 0x1a401180531021 0x15dc00287590ebe 0x12bc003801300e2) (w 0x4dc27740058002 0x23c11a82868067 0x4ca020c04f0352 0x11c419b818f0086)) (q (w 0x304304841907a2 0x1db40b182530126 0xe43bb87730946 0x1dc400980710352) (w 0x40401180eb0076 0x1c3a880f30de6 0x1052025c001000a 0x2542a9833904ee)))))))) (q (q (q (q (q (w 0x404011804b04a6 0xe43bb876d01d6 0x4c03881a90ee6 0x143b880070ea2) (w 0x612025c0010076 0x178c30d81810082 0x1db402588108083 0x1400980710ee6)) (q (w 0xd5403f80bc8027 0x19dc0e9404b8002 0x177c302820b03aa 0x1c40d480950306) (w 0x1bcc025803319de 0x3ac08080f30046 0x1c3a8803b0ee2 0x8e00080050026))) (q (q (w 0x93a019c0450025 0x182c14381df0006 0x17742d485b30bee 0x32fc69381eb0542) (w 0x6a404a8cbd10ea 0x8c025803300e2 0xec3b887270ede 0xe43bb80070ea2)) (q (w 0x2da2001c013000a 0x1b3438c8087045a 0x420940058e36 0x8e00084468027) (w 0x20f2019c001087d 0x44b840458002 0x13e000895a8097 0x2ac2029c00113bd)))) (q (q (q (w 0x41a840578002 0x1c6000893e80db 0x19a203ec00108f9 0x4437407f8002) (w 0x16e000805a8103 0xa22041c001188d 0x459340858002 0x22600081ce810f)) (q (w 0x174a045c0010b21 0x40f8408f8002 0x24e00085128123 0x1ca04fc00101a5) (w 0x7fc0df40018002 0x28e0ff80ee80e7 0x222052c1ff0a65 0x7fc053408983fe))) (q (q (w 0x2a60ff80e8814f 0x235a001c0030041 0xe400140218672 0xce1e380328007) (w 0x4a01cc22b0a09 0x17c3e240b38672 0x2ee161800280bf 0xa05ecd5b0005)) (q (w 0x95c00140bf84a2 0x31e17a80028187 0xa064c2fd0005 0x54400140cb83ce) (w 0x3460a78002819b 0xa069c14d0005 0xb7c00140d585ba 0x36605d81de81af))))) (q (q (q (q (w 0xa06ec2d50005 0x2ec2bc405780ae 0x28e051800281c3 0xa071c1170005) (w 0x12f400140e5959e 0x3be560800281d3 0xa078c8ed0005 0x28b4001407180e2)) (q (w 0x3de62e800281eb 0xa07cc4db0005 0x7dc00140fd98ea 0x41e64180028207) (w 0xa052c0a50005 0x152400140838106 0x43e14c80028217 0xa08bc54d0005))) (q (q (w 0x2ec2d541198686 0x47e2168002823b 0xa090c3db0005 0x83c001412387e2) (w 0x29e0538002824b 0xa04ec09d0005 0x229400140e781ce 0x4a62cd8002824f)) (q (w 0xa033c0670005 0x90c001412b906a 0x4c623d8002825f 0xa09ac1670005) (w 0x24c001413987f2 0x4f626780028127 0xa09fc2f70005 0x184001409f813e)))) (q (q (w 0x2e005800280c3 0xa0a0c1550005 0x90400140198032 0x10605d80408007) (w 0x2ee3b28a590e15 0x1704237804d0cd9 0xce1b88032809b 0xc7202fc05f0f65)) (w 0xaa0a1c26704ca 0xc7c1964145853a 0x18a4285857e828f 0x5262ef87e30d3a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120960708722802),(1,16980041867),(2,747788327763751478406345515036),(3,1581239),(4,127008022519922),(5,131955824672880),(6,16107331696),(9,118761685827734),(10,14362787926),(11,241),(12,157236001693718),(13,119309226369078),(14,16711606386),(15,1860211499453505570),(16,13208765039629923311654),(17,14094516378),(18,1139547609486270578),(19,131955825238128),(20,100615582703730),(21,391843957598109710),(22,277330306866150151540575690786),(23,15975330763532558262286),(24,1139547610359193714),(25,14764630091),(26,6774579849564469983860747317428238),(28,13577312604388730609711),(29,231),(32,15975393834818532139030),(34,968386083359498375),(36,216198623455789070),(37,14094540954),(38,72544035498885960405016658),(39,16980222106),(40,106390084262519086766161954),(41,118761685926023),(43,1802379),(45,118210990121095),(46,46),(47,1135033564297035900),(48,138550747037810),(49,131954280898624),(50,238),(51,16980295873),(52,118209714733110),(53,118761685434482),(54,1035946125889290374),(55,118207768879242),(56,1720459),(57,126456052375599),(58,1117024663077060622),(59,166029410197518),(60,11142914320168420458531),(62,1035928528602734689),(63,909811793634451478),(64,118761685377159),(65,14765605021),(66,1117019163707097185),(67,1080992019110355094),(68,1035946124077326383),(69,990848548709261326),(70,1837662170403078241),(71,9187446939189165613191),(72,945840590653358094),(73,14765629597),(75,8486470648441726771297),(76,15),(77,16913195123),(78,12953272434),(79,12282126450),(80,544997684231807032),(81,1035929081646825519),(82,8486326515110568149039),(83,8486331036853211119663),(84,72544035498885960337907759),(87,139104932872306),(88,544965794837250073),(89,118761685434439),(90,131950657454192),(91,10588822941716588077070),(92,124259243548786),(93,12987642835063649607734),(94,2072733),(95,1499315),(96,115456305012750),(97,1466515),(99,1581245),(100,2072765),(101,1400971),(102,1269899),(104,1269907),(105,1286299),(106,12617859226),(107,103366039781530),(108,163830185680906),(109,1823976541990764550),(110,12684976283),(111,34155844189827761848049698),(112,27381432434),(113,16980394189),(114,16980582620),(115,12953403506),(116,139101174317210),(118,8892402629995918655633),(119,16980582636),(120,1515674),(122,139104395952321),(123,101167352045703),(124,16711827570),(126,16980000922),(129,16980394098),(130,1035946122064060530),(131,139101174382762),(133,100616723710066),(134,1841990940500246534),(135,16980476074),(138,157786831511574),(139,103366375194738),(140,100615649935474),(141,36574175471421786637598734),(142,34458075437539446325788690),(143,139104932921497),(144,801702860441378830),(145,97864118706223),(146,109413688991858),(147,139101174382746),(148,12282060914),(149,1392794),(150,188023401275414),(151,16980582593),(152,101167351783538),(153,972865490711134344),(154,6936439672716134629390),(156,139102650998899),(158,100617327558790),(159,16711606407),(160,103366442541170),(161,12953477296),(162,4464503914743111925774),(163,103915795406962),(164,710653753731745931708030648368),(165,292764215503274009),(169,4464630041924179075159),(173,193530154426480),(176,136903694426226),(177,1761295),(180,292764215570276366),(184,508942495779250218),(198,886458763679773548573985464342),(200,27649777761),(205,247723820377620494),(210,1139547609352470712),(214,3837386685925720252463),(222,851263347063390222),(226,247725469846388753),(230,14942425704640249831496),(235,9150666030035837517881),(237,1540278906014588953),(240,1751930493898776586),(250,1693419987324641335),(256,118211594469526),(262,508963389251969038),(264,614090803521047506708350033967),(287,118209782145162),(294,72544035116048654251974678),(301,15975330763532558262306),(311,1116998272919207993),(313,34458075653723773915750434),(315,14430134386),(318,16980549746),(325,9150666050927229141048),(342,139104395690160),(361,139101174235289),(363,15504007282),(386,124808731189362),(388,139104933027954),(400,106115490013344),(401,118211057238130),(426,15436898419),(432,8855473044873370066970),(454,508960088569348143),(481,594272881453273220781851115656),(489,4169256925423617753102),(491,139104060350578),(523,136903762043084),(524,119311441690777),(527,15168364658),(572,134155586953330),(576,1292595222442278960),(598,139102651064474),(624,139104932790425),(626,58035154348203282918801422),(631,118207835979890),(643,129755929460851),(648,139104932913266),(664,216198623455821838),(671,1139540461721452699),(672,16980517040),(673,391858252256043022),(681,36574175471417937675730958),(683,131953274781743),(711,9298239982621621100591),(724,1747451633954258978),(728,1842027226129039394),(729,3449143),(732,15503868018),(735,2029367048981885141006),(736,16107307089),(744,188023401275474),(752,1121530462063755417),(753,3547423),(755,1787984030600593442),(757,1080990361923018823),(760,8855473044873369821198),(767,157233853964302),(770,3481903),(782,16980345011),(785,1693419988129865753),(786,193531027005537),(789,12322934004627232448526),(793,3547457),(795,62128917102606),(803,9335174029561080512725),(808,43985431379982),(838,9298023790046486437952),(846,3481969),(850,138552827338838),(851,56630687506446),(853,463918595878346769),(856,544999333096554552),(862,508960090381213718),(866,56630687686681),(867,26391433527322),(900,194069641224206),(931,157236001693710),(1003,1080969473349263407),(1009,3383583),(1013,1117019159009239136),(1016,2941215),(1017,292764765326098446),(1019,3449209),(1027,3383599),(1032,62128916914198),(1034,7084297404314104045593),(1044,29058351118),(1051,1441214007528063023),(1058,98416425255046),(1059,69520318997255801788555286),(1065,1139543212849643722),(1082,252231818856939542),(1083,3449175),(1099,1116998272918749241),(1115,3383631),(1131,13208413754460270542886),(1132,292764765326065678),(1135,216198623187353614),(1148,2398346971951317467150),(1152,13208332681418425950255),(1173,138554572169328),(1175,1116998270905163831),(1177,3449191),(1182,138555109081203),(1184,8855473062466562695215),(1191,13577312604388260847663),(1200,13208332681419566800943),(1204,47834258948118),(1216,1441220604597829661),(1222,4169401060403439853593),(1230,118211661627592),(1242,47834258915342),(1245,166029410254886),(1250,23623114825),(1256,1504264404458881038),(1257,508966138500882524),(1267,193521630584924),(1271,1585335794821365789),(1276,157236001693722),(1307,238048629981240),(1339,8855473083357954695207),(1347,139104597409985),(1349,252231818856939545),(1352,463901551636111385),(1362,1974487),(1375,136903761952921),(1384,1892567),(1385,563016480116449336),(1424,14905419607257471377442),(1430,157236001628185),(1442,8006855301971831169081),(1471,1035927976296177703),(1490,1035945574924869696),(1522,139104597450940),(1541,1080963972637270070),(1545,139101174431920),(1550,1135033558256771143),(1563,819740354534367366),(1598,139104396001450),(1603,117659959230487),(1605,8486186851289478258711),(1608,9150620988537844391975),(1612,1504258906229653551),(1618,19193520154),(1630,26391433494550),(1631,19193520150),(1656,12953297049),(1665,21542871137),(1680,292764765326270486),(1683,211692274780913678),(1688,1585405617769676897),(1691,53332153016342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569657 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xf64007805b1339 0x2545d284e4829b 0x2cc46b414f802a 0x1bd400a89330832) (w 0x3ac07981010c06 0x2540d48d271376 0x1743c187890ea6 0xce41da85528167)) (q (w 0x3ac20c80130efe 0x6b443a86f5002a 0x1743a981a91516 0x15432841518946) (w 0x340c3d5405580b2 0xa7441b83d30352 0x302c3ac405980ba 0x3ac04341558a16))) (q (q (w 0x105c14b8569050a 0x47a043c555034a 0xe437e811f8942 0x55e0ea812a8073) (w 0x3245f2826b01f9 0x5a4351803881fb 0x3bc3c184df005e 0x1efc3da805d025e)) (q (w 0x3ac05580368073 0x1242ab8347007e 0x32c18e8337001e 0x12b4061832103aa) (w 0x19c09380e901e2 0xfe02780c900ba 0x1f0c01f80590f05 0x1efc02e80730072)))) (q (q (q (w 0x304a024c09901fa 0x8ac3c180ab81e2 0x12410e82ad0f7e 0x12602e87c50192) (w 0x26c35281011979 0x6a407e80c380ba 0x843c440e980ba 0x1bd420c84e10026)) (q (w 0x53403a40138f0a 0x694381812b0196 0x4c1898297053a 0x4044998629002a) (w 0x180c40380eb01e6 0x13c10488df007e 0x25402e81a90186 0x124074805d00e6))) (q (q (w 0x55c69340138ae6 0x26c352810100ba 0x150402e8021812a 0x274c08f86f480eb) (w 0x137c224877f131a 0x30e02e80ef01ca 0x2cc06c806300a9 0x88c2f385f90186)) (q (w 0x1e143948781044e 0x17410e80ab009e 0x54080813480ab 0x52c37f82bf0bc2) (w 0x32402e81a90aaa 0xdc056836e80c7 0x4cc023800f068e 0x3ac0f0841d0086))))) (q (q (q (q (w 0xcdc0a588750dfe 0x75c0a28015095a 0x16a403184b90f92 0x87c39887b7001a) (w 0x1cc02a822b044a 0x1f5c02780490352 0x25402e821d0156 0x1240d480750042)) (q (w 0x4c10e805d0ae6 0x19c0b1803e801b 0x137c4a787588027 0x128c0aa402181de) (w 0x1a8c3af80210ec6 0x1d4c010c75b005e 0x15cc3b2805d0026 0x8ac05587528027))) (q (q (w 0x1d7c04c8013043a 0x343ae876501fa 0x3602e80730ae6 0x2542a185290b7d) (w 0x1d9460e81a90202 0xbe0c684028027 0x26c35280130f89 0x3409b805d0ae6)) (q (w 0x214c06e853e8027 0xde2798c7d09d2 0x63c169403f86aa 0x214c21a80f48087) (w 0x1484311404789e6 0x10e02186fd0162 0x8740ea8143020d 0x43a024c2090416)))) (q (q (q (w 0xee40ea850909be 0x10c4a086e10a62 0x29dc0d4812f1922 0x1a7430280470092) (w 0x60c2ee85df0fee 0xd5402e806702c6 0x1144974043826e 0x16401c87c2808b)) (q (w 0x1743df87830456 0x3400980370086 0x149c4b0403986aa 0x17401c81a90b7e) (w 0x27e42ee89330202 0x17404a800d026e 0x16c04083c2808f 0x52c37f8419007a))) (q (q (w 0x1f5c10e8785001e 0xdc043403d80ba 0x112024c35501c6 0x1e2446b81510672) (w 0xf4115800f0092 0xe40d4820900f6 0x177c2d989330c0a 0x540b181830bba)) (q (w 0x10c01b80e3008e 0x17406980d1019a 0x4c006813706aa 0x18742198052806f) (w 0x1d8a01cc067020e 0xa5c15e87590142 0x754103821d1826 0x60c2ef86050072)))))) (q (q (q (q (q (w 0x6c09b806702c6 0x334068800f00ba 0x8ac010875c8037 0x1d4c04a805d0ebe) (w 0x1d7401f875f0036 0x3402e8013006e 0x66403c8728801b 0x3601d800c8027)) (q (w 0x6e1bb80cb0a0d 0xdc422480830e15 0x19544e889e708a6 0xc00740218cf2) (w 0x4e420b8647011e 0x3401d805d0112 0x3dc40a40038136 0x16c14586f5052e))) (q (q (w 0x25c06083d1066e 0x1c3c4877f00fa 0x6c2c980d4806f 0x6e0658057019a) (w 0x4e401b80bf0241 0x34001805d02c6 0x26c00680270076 0x1dfc5d286368007)) (q (w 0x9e0038785012a 0x4fc09e812300b9 0x9c09f80b5001a 0x34001805d0036) (w 0x195431540278076 0x1ecc3d3809504b6 0x1ef43e5878b0b1e 0x15cc01387c50e6e)))) (q (q (q (w 0xec006800700ba 0x54c3be40278006 0x1e0c3c287890efe 0x17405f8122806f) (w 0xca01cc007006e 0x19e464c85d102b6 0x96a019c6550cca 0x3ec09d80db1642)) (q (w 0xcc2f18cbf0306 0x1efc38d80b50022 0x1edc39880950f42 0x2f400d80370072) (w 0xec006800700ba 0x1eca006c0270006 0x24f435287c502a6 0x9c00685731256))) (q (q (w 0x142001c03b0006 0x19b4006c21f044a 0xe00b80028023 0xd200dc115197d) (w 0x1dfa013c0c5067e 0x35a019c007010a 0xcfc017403589a6 0x8c18280d6805f)) (q (w 0xc242cb84c70992 0x3e2011c0030192 0x4dc4b440378006 0x321c01b83c70046) (w 0x14440578031002a 0x44c05240238006 0xec04f8031027e 0x8e011800300ba))))) (q (q (q (q (w 0x211405c81470069 0xc8c27780710222 0x382018c00304ee 0x1741158003003e) (w 0x20dc31488070026 0xc4004c0090516 0x8c137857b00ba 0x1b2009c0030016)) (q (w 0xc5688c3704ee 0xc00580090026 0x174011826f0af6 0x1d7c53b802a8013) (w 0xa2c108838d012a 0xb5c081401384de 0x17400480150026 0x2600b80230006))) (q (q (w 0x1bd43a98a910f05 0x7e1158d208027 0xcc14582970261 0x75409b810a8057) (w 0xc04a81710fe6 0x6f2018c05d0456 0xa5c0538141012a 0xc02e822b0062)) (q (w 0x1bfc2f887a08063 0xac018800b012a 0x462015c00300ba 0x32fc0c180eb026e) (w 0x17404a800300ba 0x5c01d802a8063 0x26d2004c0230012 0x1742dc83c7012a)))) (q (q (q (w 0xc5688c87002a 0x2dfc01087648047 0x18cc04a83d31916 0x24009801f106e) (w 0xc005805d0046 0x1a340698000803f 0x1d4c37a898d0892 0xc005805d0efe)) (q (w 0x1f8c0c88b7e8003 0xae02e8cbf197a 0x9dc03580c11689 0x8ac001802b01d6) (w 0xc005805d012a 0x8c004801f0002 0x19b40f580508003 0x6a43f188471a4e))) (q (q (w 0x4c2ff829f01e6 0x1bd43c580950f06 0x1ca43c0877f0ea6 0x1ed400687c48027) (w 0x236443a8b7f0352 0x32fc3f1866d012a 0x1d640068764803f 0x19b403b801f0eb6)) (q (w 0x32fc2ef87e30c0a 0x2006c09511b2 0x3402e4001802e 0xa6c01786fc801b) (w 0x24cc43b85b300ba 0x1bc4362875c803f 0x32fc2ee801f0057 0x54643800d00ba))))))) (q (q (q (q (q (q (w 0x2402e80130002 0x49410040018046 0x4a413b823f001e 0xc353877d0112) (w 0x1bd404a878300ba 0x36000803b00ba 0x34c38a87170021 0xc3c18982e3022e)) (q (w 0x1dc3f186291302 0x25401885df0c0a 0x28a008c05d0006 0x42009c05d0006) (w 0xc0308013052e 0x24000800d0076 0x2604a80c08003 0x11e2006c05d0f56))) (q (q (w 0x19c0328a870982 0x1bea008c00304fa 0x9dc07c40098012 0x204402e40138006) (w 0x1a2c24487eb01e6 0x6a400180f30082 0x107c239800900ba 0x17401d8277001a)) (q (w 0x4c00180170016 0x4003800300d2 0x21dc12681da8013 0x1eaa00fcb2d0bba) (w 0x21dc499801f005e 0x17459685dd0b66 0x7e0008007002a 0x25435e84490115)))) (q (q (q (w 0x7c37f86fd0df6 0x4003801500ba 0x5402e80170056 0x40038009190e) (w 0xc0b040018076 0x400180250002 0x1eb411588de8013 0x7e3bf8b7f012a)) (q (w 0x2402011c68d0d79 0x17ac3df87470fe2 0xed40a44025812a 0x15bc2508cbf0456) (w 0x8c1158d21052e 0xae13988de8047 0x1cc453b87b7004a 0x7c0118785012a))) (q (q (w 0xd82011c05d0006 0xdd403f81371022 0x40400f8023157e 0x4c00a800100ba) (w 0x37a011c03b0012 0x1d643b2875f08a6 0x1c943ad87530e16 0x8e004805d0046)) (q (w 0x2540a783c70181 0xed4240402f80ba 0xa5c2b784a10032 0x174017822b1a42) (w 0x17400f803b002a 0x54080803b0026 0x40401540198026 0x1cc453b87b7004a))))) (q (q (q (q (w 0x1740018785012a 0xae22e8092804b 0x4c00a80190049 0x8c0158abf0076) (w 0x8ac12d40138002 0x1d943af80950042 0x1c943ad87530eb2 0x26004805d0026)) (q (w 0x22009c0030039 0x1aa004c013002e 0x9dc038800100de 0x178c65240138006) (w 0x80419c89010d16 0x107c00784730212 0x4c20c804b026e 0x2c0828071001a))) (q (q (w 0x174000800304ee 0x324465e40178076 0xbc1158d21053a 0x5402e8101003e) (w 0xec00b8015004a 0x46c00a40178012 0x1d7404a822b1816 0x1d6403487630ebe)) (q (w 0xc02e80170ea6 0x1e0a00bc0090076 0xb469040198036 0x34dc3e1829d03ea) (w 0x17743fb80950336 0x21dc0968101197e 0x40402e8cbf0bba 0x13fc02e8019002a)))) (q (q (q (w 0x5c55280150202 0x21d200cc03b0012 0x40400c889716fe 0x5c552801500ba) (w 0x1b4a00cc03b0012 0x17410e822901da 0x96c33c8624803b 0x17427483d7003a)) (q (w 0x1d6c39284f30006 0x19e42c08a36803b 0x7e569846b0d62 0x178c45b80270305) (w 0x23e2010c6790cda 0x4342d88b2103b2 0x11ac04681cd0b0e 0x7c1538021138a))) (q (q (w 0x3ec07f801d0eca 0x1d8c3ae80950036 0x1c943ad87530eb2 0x17455280150032) (w 0x2600b80090076 0x4a404f8029001d 0x2600080030012 0x2dc11080cf0239)) (q (w 0x440044017838a 0x24001809c8023 0x75410e86c68033 0xaec06380e70636) (w 0x40c7805d0006 0x6600c81370012 0x181433689ef0009 0x2543a385df0fc6)))))) (q (q (q (w 0x20a43458900800b 0x12c10081370672 0x3c20c84730212 0x1c40068013083e) (w 0x1a413b81050016 0x17404a80010006 0x2e00480070076 0x13406983c70121)) (q (w 0x2a42e08095000a 0x24003805d0032 0x8343ae40058076 0x4402f80050ebe) (w 0x2c00a80a9012a 0x24003805d0032 0x33c400040058076 0x1c2469840018012))) (q (q (w 0x1aac00b8cbc8017 0x1eac5bf81010e8e 0x2c3d4872d0dba 0x6404a80110006) (w 0xec552801500ba 0x240028001000e 0x2ec010801a8007 0xc39287590eba)) (w 0x5402e80950022 0x4003803b154a 0x9000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h44 h55 h59 h61 h64 h79 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1135,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3538⟩,⟨(R u15 Z305 15),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨(R u15 Z531 15),(R u90 Z1538 90),Z2878,Z3937⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1916 34),(R u61 Z3184 61),Z4071⟩⟩,⟨⟨(R u1 Z103 1),Z1185,Z2265,Z3591⟩,⟨Z357,Z1403,Z2647,Z3831⟩,⟨Z592,(R (R Z1656 u95 95) u128 128),(R u61 Z2919 61),Z3960⟩,⟨Z917,(R u39 Z1965 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4120⟩⟩,⟨⟨Z176,(R (R Z1230 u84 84) u86 86),(R (R u109 Z2325 109) u125 125),Z3641⟩,⟨(R u1 Z411 1),Z1439,(R u117 Z2727 117),Z3870⟩,⟨(R u15 Z632 15),(R u39 Z1764 39),Z2968,Z4023⟩,⟨(R (R Z966 u81 81) u84 84),Z2056,Z3395,Z4155⟩⟩,⟨⟨(R u65 Z231 65),Z1277,Z2374,Z3721⟩,⟨(R (R Z483 u2 2) u26 26),(R (R Z1499 u95 95) u125 125),Z2767,Z3912⟩,⟨Z691,(R u98 Z1828 98),(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨Z1063,Z2117,Z3465,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1154 u31 31) u55 55),Z2203,Z3543⟩,⟨(R u15 Z314 15),Z1370,(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨Z547,Z1606,(R (R Z2883 u55 55) u64 64),Z3943⟩,⟨Z814,(R u98 Z1932 98),Z3194,Z4077⟩⟩,⟨⟨(R u65 Z118 65),Z1190,(R Z2275 u112 112),Z3614⟩,⟨Z381,Z1413,Z2664,Z3848⟩,⟨Z609,(R u34 (R u1 Z1668 1) 34),(R u61 Z2931 61),Z3987⟩,⟨Z935,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3323,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z195 1),Z1247,Z2329,Z3670⟩,⟨(R u1 Z421 1),(R u61 Z1457 61),(R u117 Z2733 117),Z3881⟩,⟨Z652,Z1782,Z2994,Z4030⟩,⟨(R u18 Z981 18),Z2067,Z3437,Z4163⟩⟩,⟨⟨(R u65 Z238 65),(R u90 (R u82 Z1322 82) 90),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3747⟩,⟨(R Z507 u66 66),Z1504,(R u117 Z2781 117),Z3917⟩,⟨Z702,(R u98 Z1838 98),(R (R Z3118 u123 123) u128 128),Z4051⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2135 34),Z3491,(R (R Z1070 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨Z88,Z1167,(R Z2219 u123 123),Z3561⟩,⟨(R u39 (R u15 Z318 15) 39),(R (R Z1390 u95 95) u123 123),Z2624,Z3800⟩,⟨(R Z559 u79 79),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2898,Z3947⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1942 98),Z3222,Z4091⟩⟩,⟨⟨(R u65 Z128 65),Z1199,(R u109 Z2307 109),Z3618⟩,⟨Z396,(R u90 Z1423 90),Z2678,Z3860⟩,⟨Z615,(R u98 Z1735 98),Z2947,Z4009⟩,⟨Z940,(R u39 Z2013 39),Z3328,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),(R u90 Z1262 90),Z2344,Z3684⟩,⟨(R u65 Z434 65),(R Z1468 u31 31),(R u117 Z2742 117),Z3900⟩,⟨(R u109 Z664 109),(R (R Z1795 u97 97) u103 103),(R u90 Z3001 90),Z4034⟩,⟨(R u18 Z985 18),(R u109 Z2091 109),Z3446,Z4167⟩⟩,⟨⟨Z267,(R u90 (R u82 Z1329 82) 90),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3760⟩,⟨(R u15 Z517 15),Z1516,(R (R Z2805 u86 86) u114 114),Z3923⟩,⟨Z718,Z1852,(R Z3123 u128 128),Z4059⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3498,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1180 u95 95),Z2253,Z3578⟩,⟨Z332,Z1399,(R Z2642 u123 123),Z3826⟩,⟨(R Z564 u79 79),Z1649,(R Z2910 u128 128),Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128),Z4101⟩⟩,⟨⟨(R Z164 u2 2),Z1217,(R u109 Z2315 109),Z3633⟩,⟨Z403,Z1430,(R (R Z2695 u84 84) u114 114),Z3864⟩,⟨(R u15 Z619 15),Z1746,(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨Z962,(R u39 Z2021 39),Z3339,Z4147⟩⟩,⟨⟨(R u1 Z213 1),(R u90 Z1268 90),(R u109 Z2362 109),Z3703⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),(R (R u117 Z2750 117) u125 125),Z3904⟩,⟨Z679,(R u34 Z1812 34),(R u90 Z3010 90),(R Z4041 u112 112)⟩,⟨Z1026,(R u109 Z2103 109),Z3460,Z1026⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1337 90),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3764⟩,⟨(R u15 Z524 15),Z1530,(R u127 (R u117 Z2843 117) 127),Z3929⟩,⟨Z722,Z1905,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4064⟩,⟨(R u18 Z1093 18),(R u98 Z2161 98),Z3521,(R u18 Z1093 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z1150 u31 31),(R (R Z2196 u47 47) u59 59),Z3539⟩,⟨(R u15 Z308 15),(R (R Z1364 u31 31) u59 59),Z2594,Z3784⟩,⟨Z541,(R u90 Z1539 90),(R (R Z2880 u55 55) u64 64),Z3938⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1917 34),(R u61 Z3185 61),Z4073⟩⟩,⟨⟨(R u1 Z104 1),Z1186,Z2269,Z3596⟩,⟨(R Z377 u16 16),Z1404,Z2652,Z3832⟩,⟨Z595,(R (R Z1657 u95 95) u128 128),Z2922,Z3981⟩,⟨Z922,(R u39 Z1971 39),Z3317,Z4121⟩⟩,⟨⟨Z185,(R (R Z1231 u84 84) u86 86),(R (R u109 Z2326 109) u125 125),Z3661⟩,⟨(R u1 Z414 1),Z1447,(R u117 Z2729 117),Z3871⟩,⟨(R Z643 u45 45),(R u39 Z1765 39),Z2977,(R Z4025 u112 112)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2058 u103 103) u112 112),Z3397,Z4156⟩⟩,⟨⟨(R u65 Z232 65),Z1280,Z2375,Z3722⟩,⟨Z486,Z1500,Z2768,Z3914⟩,⟨(R Z692 u16 16),(R u98 Z1829 98),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4048⟩,⟨(R u117 Z1064 117),(R u34 Z2122 34),Z3467,(R u117 Z1064 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1155 u31 31) u55 55),Z2207,Z3553⟩,⟨(R u39 (R u15 Z315 15) 39),Z1381,(R (R Z2619 u55 55) u59 59),Z3792⟩,⟨Z548,Z1617,(R (R Z2884 u55 55) u64 64),Z3944⟩,⟨Z815,(R u98 Z1936 98),Z3196,Z4078⟩⟩,⟨⟨(R u65 Z125 65),Z1191,(R u109 Z2303 109),Z3615⟩,⟨Z387,(R Z1415 u26 26),Z2665,Z3849⟩,⟨Z612,(R u34 (R u1 Z1669 1) 34),Z2932,Z3995⟩,⟨Z936,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3324,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),Z1248,Z2341,Z3672⟩,⟨(R u1 Z423 1),(R u61 Z1465 61),(R u117 Z2736 117),Z3895⟩,⟨(R u109 Z653 109),Z1792,(R u90 Z2995 90),Z4031⟩,⟨(R u18 Z982 18),Z2068,Z3439,Z4164⟩⟩,⟨⟨(R u65 Z239 65),(R u90 (R u82 Z1323 82) 90),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3756⟩,⟨Z512,Z1508,(R u117 Z2782 117),Z3918⟩,⟨Z705,(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),Z4054⟩,⟨(R u18 Z1077 18),(R u34 Z2137 34),Z3493,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1177 u95 95),(R Z2221 u123 123),Z3572⟩,⟨(R u39 Z319 39),(R (R Z1392 u95 95) u123 123),Z2633,Z3813⟩,⟨(R Z560 u79 79),(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2906 u128 128),Z3950⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1943 98),Z3223,Z4095⟩⟩,⟨⟨(R u65 Z129 65),Z1200,(R u109 Z2309 109),Z3619⟩,⟨Z400,(R u90 Z1424 90),Z2679,Z3861⟩,⟨Z616,(R u98 Z1736 98),Z2958,Z4011⟩,⟨Z941,(R u39 Z2016 39),Z3333,(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z207 1),(R u90 Z1264 90),Z2345,Z3686⟩,⟨(R u65 Z437 65),Z1478,(R u117 Z2745 117),Z3901⟩,⟨(R Z665 u79 79),Z1799,Z3003,Z4035⟩,⟨(R u18 Z986 18),Z2093,Z3449,(R u18 Z986 18)⟩⟩,⟨⟨Z275,(R u90 (R u82 Z1331 82) 90),Z2488,Z3761⟩,⟨(R u15 Z518 15),(R Z1525 u26 26),(R u127 (R u117 Z2834 117) 127),Z3924⟩,⟨Z719,(R (R Z1877 u45 45) u53 53),(R u63 (R u61 Z3125 61) 63),Z4061⟩,⟨(R u18 Z1087 18),(R u98 Z2154 98),Z3500,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1181 u95 95),Z2257,Z3579⟩,⟨(R (R Z348 u79 79) u103 103),Z1400,Z2643,Z3828⟩,⟨Z565,(R Z1653 u95 95),Z2912,Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),(R (R Z3227 u125 125) u128 128),(R Z4115 u112 112)⟩⟩,⟨⟨(R Z165 u2 2),Z1218,(R u109 Z2317 109),Z3635⟩,⟨Z404,(R u90 Z1432 90),(R (R Z2696 u84 84) u114 114),Z3866⟩,⟨(R u15 Z620 15),(R u39 Z1751 39),(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨Z963,Z2028,Z3341,Z4149⟩⟩,⟨⟨(R u65 Z225 65),(R u90 Z1271 90),(R u109 Z2363 109),Z3706⟩,⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),(R (R u117 Z2751 117) u125 125),Z3907⟩,⟨Z680,(R u34 Z1815 34),Z3071,Z4042⟩,⟨Z1037,Z2106,Z3462,Z1037⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1341,(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨(R u15 Z525 15),(R u90 Z1532 90),(R u127 (R u117 Z2847 117) 127),(R Z3931 u112 112)⟩,⟨Z723,(R u34 Z1906 34),Z3177,Z4065⟩,⟨(R u18 Z1094 18),Z2170,Z3524,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1151 u31 31) u55 55),Z2197,Z3540⟩,⟨(R u39 (R u15 Z309 15) 39),(R (R Z1366 u31 31) u59 59),Z2604,Z3787⟩,⟨Z542,Z1542,(R (R Z2881 u55 55) u64 64),Z3939⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 Z1922 34),(R u61 Z3186 61),Z4075⟩⟩,⟨⟨(R u65 Z116 65),Z1187,(R Z2270 u112 112),Z3602⟩,⟨(R Z378 u16 16),Z1411,Z2653,Z3833⟩,⟨Z598,(R u34 (R u1 Z1663 1) 34),(R u61 Z2929 61),Z3983⟩,⟨Z926,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3318,Z4122⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1234 u84 84) u86 86),(R (R u109 Z2327 109) u125 125),Z3665⟩,⟨(R u1 Z417 1),(R u61 Z1454 61),(R u117 Z2730 117),Z3872⟩,⟨Z650,Z1780,(R Z2990 u26 26),Z4026⟩,⟨(R u18 Z972 18),(R (R Z2059 u103 103) u112 112),Z3412,Z4157⟩⟩,⟨⟨(R u65 Z233 65),(R u90 (R u82 Z1316 82) 90),(R Z2381 u112 112),Z3724⟩,⟨(R u90 Z497 90),Z1502,Z2769,Z3915⟩,⟨(R Z695 u16 16),(R u98 Z1836 98),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4049⟩,⟨(R u117 Z1065 117),(R u34 Z2125 34),Z3488,(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1156,Z2214,Z3559⟩,⟨(R u39 Z316 39),(R Z1388 u95 95),(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨Z554,(R (R Z1628 u31 31) u64 64),(R Z2885 u64 64),Z3945⟩,⟨Z817,(R u98 Z1937 98),Z3220,Z4081⟩⟩,⟨⟨(R u65 Z126 65),Z1192,(R u109 Z2304 109),Z3616⟩,⟨Z388,(R Z1418 u26 26),Z2670,Z3854⟩,⟨Z613,(R u34 Z1723 34),(R Z2936 u59 59),(R Z3999 u112 112)⟩,⟨Z937,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3325,(R Z4137 u112 112)⟩⟩,⟨⟨(R u1 Z200 1),(R Z1259 u26 26),Z2342,Z3680⟩,⟨(R u1 Z424 1),(R u61 Z1466 61),(R u117 Z2738 117),Z3896⟩,⟨(R u109 Z654 109),(R (R Z1793 u97 97) u103 103),Z2997,Z4032⟩,⟨(R u18 Z983 18),Z2080,Z3441,Z4165⟩⟩,⟨⟨Z244,(R u90 (R u82 Z1325 82) 90),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3758⟩,⟨(R u15 Z513 15),Z1514,(R u117 Z2787 117),Z3920⟩,⟨Z710,(R u98 Z1841 98),(R (R Z3120 u123 123) u128 128),(R Z4056 u112 112)⟩,⟨(R u18 Z1081 18),(R u98 Z2145 98),Z3495,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1178,(R Z2222 u123 123),Z3575⟩,⟨(R u39 (R u15 Z320 15) 39),(R (R Z1393 u95 95) u123 123),Z2636,Z3817⟩,⟨(R Z561 u79 79),Z1643,(R Z2907 u128 128),(R Z3952 u112 112)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1944 98),(R (R Z3224 u125 125) u128 128),Z4097⟩⟩,⟨⟨(R u65 Z130 65),Z1202,(R u109 Z2311 109),Z3620⟩,⟨Z401,Z1426,Z2681,Z3862⟩,⟨Z617,(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z4013⟩,⟨Z960,(R u39 Z2019 39),Z3335,Z4141⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1265 90),(R Z2354 u45 45),Z3688⟩,⟨(R u65 Z443 65),Z1481,(R (R u117 Z2747 117) u125 125),Z3902⟩,⟨Z671,(R u34 Z1800 34),(R u90 Z3004 90),Z4036⟩,⟨Z1023,(R u109 Z2096 109),Z3452,Z1023⟩⟩,⟨⟨Z282,(R u90 (R u82 Z1332 82) 90),(R Z2513 u53 53),Z3762⟩,⟨(R u15 Z519 15),(R u90 Z1527 90),(R u127 Z2837 127),Z3925⟩,⟨Z720,(R u117 (R u109 Z1886 109) 117),(R u63 (R u61 Z3128 61) 63),Z4062⟩,⟨(R u18 Z1088 18),(R u98 Z2157 98),Z3505,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,Z2258,Z3582⟩,⟨(R (R Z352 u79 79) u103 103),Z1401,(R Z2645 u123 123),Z3829⟩,⟨(R (R Z588 u16 16) u44 44),(R (R Z1654 u95 95) u128 128),(R u61 Z2917 61),Z3958⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,(R Z3228 u125 125),Z4116⟩⟩,⟨⟨Z172,Z1228,(R u109 Z2320 109),Z3637⟩,⟨Z405,(R u90 Z1433 90),(R (R Z2697 u84 84) u114 114),Z3868⟩,⟨(R u15 Z621 15),(R u39 Z1752 39),Z2965,Z4019⟩,⟨(R (R Z964 u81 81) u84 84),Z2031,Z3351,Z4151⟩⟩,⟨⟨(R u65 Z226 65),Z1273,(R u109 Z2364 109),Z3716⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),(R (R u117 Z2752 117) u125 125),(R Z3909 u112 112)⟩,⟨Z681,(R u98 Z1826 98),Z3086,Z4044⟩,⟨(R Z1046 u53 53),(R u109 Z2109 109),Z3463,(R Z1046 u53 53)⟩⟩,⟨⟨Z300,Z1344,(R u34 (R u18 Z2557 18) 34),Z3771⟩,⟨(R u15 Z529 15),(R u90 Z1533 90),(R u127 Z2850 127),Z3934⟩,⟨(R u15 Z735 15),(R u34 Z1910 34),(R u61 Z3182 61),Z4068⟩,⟨Z1100,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3527,Z1100⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1153 u31 31) u55 55),Z2198,Z3542⟩,⟨(R u39 Z310 39),(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z546,(R u90 Z1545 90),(R Z2882 u55 55),Z3941⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1929,(R u61 Z3187 61),Z4076⟩⟩,⟨⟨(R u65 Z117 65),Z1189,(R Z2271 u112 112),Z3613⟩,⟨Z380,Z1412,Z2656,Z3847⟩,⟨Z599,(R u34 (R u1 Z1666 1) 34),(R u61 Z2930 61),Z3985⟩,⟨Z934,(R (R u39 Z1980 39) u47 47),Z3321,Z4123⟩⟩,⟨⟨Z194,Z1235,(R (R u109 Z2328 109) u125 125),Z3668⟩,⟨(R u1 Z420 1),(R u61 Z1456 61),(R u117 Z2732 117),Z3875⟩,⟨(R u109 Z651 109),Z1781,Z2992,Z4028⟩,⟨(R u18 Z974 18),Z2064,Z3434,Z4162⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u82 Z1319 82) 90),(R u127 (R u109 Z2420 109) 127),Z3745⟩,⟨Z498,Z1503,(R Z2778 u53 53),Z3916⟩,⟨Z701,(R u98 Z1837 98),Z3111,Z4050⟩,⟨(R u117 Z1069 117),(R u34 Z2134 34),Z3489,(R u117 Z1069 117)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1158,(R Z2217 u123 123),Z3560⟩,⟨(R u15 Z317 15),(R (R Z1389 u95 95) u123 123),Z2623,Z3799⟩,⟨Z558,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2892,Z3946⟩,⟨Z820,(R u98 Z1938 98),Z3221,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1197,(R u109 Z2306 109),Z3617⟩,⟨Z391,(R u90 Z1421 90),Z2673,Z3858⟩,⟨Z614,(R u34 (R Z1729 u2 2) 34),Z2946,Z4005⟩,⟨Z938,Z2011,Z3327,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1260 u26 26),Z2343,Z3683⟩,⟨(R u1 Z426 1),(R u61 Z1467 61),(R u117 Z2739 117),Z3898⟩,⟨(R u109 Z663 109),(R (R Z1794 u97 97) u103 103),(R u90 Z2998 90),Z4033⟩,⟨(R u18 Z984 18),(R Z2089 u45 45),Z3445,Z4166⟩⟩,⟨⟨Z247,(R u90 (R u82 Z1328 82) 90),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3759⟩,⟨Z516,Z1515,Z2793,Z3922⟩,⟨Z713,Z1850,(R (R Z3122 u123 123) u128 128),Z4057⟩,⟨(R u18 Z1082 18),(R u98 Z2148 98),Z3496,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1179 u95 95),Z2252,Z3577⟩,⟨Z329,Z1394,(R Z2641 u123 123),Z3823⟩,⟨(R Z563 u79 79),Z1646,(R Z2909 u128 128),Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z4099⟩⟩,⟨⟨Z139,Z1216,(R u109 Z2313 109),Z3632⟩,⟨Z402,Z1427,Z2690,Z3863⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2960 u123 123) u125 125),Z4015⟩,⟨Z961,(R u39 Z2020 39),Z3337,Z4145⟩⟩,⟨⟨(R u1 Z212 1),(R u90 Z1267 90),(R u109 Z2361 109),Z3697⟩,⟨(R u65 Z446 65),Z1490,(R (R u117 Z2748 117) u125 125),Z3903⟩,⟨Z677,(R u34 Z1802 34),(R u90 Z3007 90),Z4039⟩,⟨Z1025,(R u109 Z2102 109),Z3458,Z1025⟩⟩,⟨⟨Z288,(R u90 (R u82 Z1334 82) 90),(R u117 Z2525 117),Z3763⟩,⟨Z522,Z1529,(R u127 Z2841 127),Z3926⟩,⟨Z721,(R u117 (R u109 Z1898 109) 117),(R u63 (R u61 Z3137 61) 63),Z4063⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),Z3517,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1184,Z2259,Z3589⟩,⟨Z353,Z1402,(R Z2646 u123 123),Z3830⟩,⟨(R (R Z590 u16 16) u44 44),(R (R Z1655 u95 95) u128 128),(R u61 Z2918 61),Z3959⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u39 Z1959 39),(R u127 Z3260 127),Z4118⟩⟩,⟨⟨Z174,(R (R Z1229 u84 84) u86 86),(R (R u109 Z2323 109) u125 125),Z3639⟩,⟨Z406,(R u90 Z1436 90),(R (R Z2699 u84 84) u114 114),Z3869⟩,⟨(R u15 Z630 15),(R u39 Z1763 39),Z2966,Z4020⟩,⟨(R (R Z965 u81 81) u84 84),Z2053,Z3359,Z4154⟩⟩,⟨⟨(R u65 Z227 65),Z1274,(R u109 Z2365 109),Z3719⟩,⟨(R u65 Z452 65),(R Z1498 u125 125),Z2753,Z3910⟩,⟨Z690,(R u98 Z1827 98),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4046⟩,⟨(R Z1048 u53 53),(R Z2114 u97 97),Z3464,(R Z1048 u53 53)⟩⟩,⟨⟨(R u15 Z302 15),Z1349,(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨(R u15 Z530 15),Z1536,Z2859,Z3936⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u34 Z1911 34),(R u61 Z3183 61),(R Z4070 u112 112)⟩,⟨Z1129,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3536,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
