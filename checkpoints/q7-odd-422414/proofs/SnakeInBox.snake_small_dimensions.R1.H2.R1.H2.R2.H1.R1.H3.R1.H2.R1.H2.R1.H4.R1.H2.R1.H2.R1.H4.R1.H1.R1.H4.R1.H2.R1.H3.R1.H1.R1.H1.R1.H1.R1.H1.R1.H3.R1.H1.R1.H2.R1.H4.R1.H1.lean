import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2457315 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524279136309) (lf 106390194929471084095471648) (lf 100065759117336)) (node (lf 5570453523) (lf 118210990497927) (lf 139104127393965) (lf 117659958689846)) (node (lf 33537051025421) (lf 63228026183699) (lf 16980484285) (lf 16242221170)) (node (lf 8633859947400709554314) (lf 136904298930389) (lf 3539291) (lf 8633859947400709554314))) (node (node (lf 13355786375) (lf 9150418326558640242840) (lf 860261) (lf 10469621788)) (node (lf 954862087519248530) (lf 14027399305) (lf 16309313715) (lf 12483076154)) (node (lf 10335993998) (lf 14564368595) (lf 3514795) (lf 10335993998)) (node (lf 1433769) (lf 121510733439131) (lf 3309929) (lf 1433769))) (node (node (lf 1006739467) (lf 139100906021021) (lf 127558852821158) (lf 1335374)) (node (lf 118209782145171) (lf 15906480331) (lf 9298276040562678857908) (lf 15704342606)) (node (lf 1876137) (lf 12617996333166656897046) (lf 3506491) (lf 1876137)) (node (lf 102816485367955) (lf 68725718491165) (lf 3187075) (lf 102816485367955))) (node (node (lf 9731956875) (lf 11953940565911115726914) (lf 9150666052578913616040) (lf 1425475)) (node (lf 32437539397643) (lf 53331750412305) (lf 2072795) (lf 126458467762266)) (node (lf 8486322021408760414342) (lf 53332287348761) (lf 3490127) (lf 8486322021408760414342)) (node (lf 1499191) (lf 9298167940976811344028) (lf 85771570872336) (lf 1499191)))) (node (node (node (lf 1204363) (lf 66524279119897) (lf 15101296856) (lf 119856968712216)) (node (lf 10403111059) (lf 1646665) (lf 16175177937) (lf 15369420854)) (node (lf 121508719730843) (lf 133605092925651) (lf 778303) (lf 16108011622)) (node (lf 7315365933) (lf 136904298930329) (lf 3440993) (lf 7315365933))) (node (node (lf 11208417415) (lf 11584834534455804051482) (lf 1908965) (lf 15369207836)) (node (lf 47832447000599) (lf 1663051) (lf 2007157) (lf 16107651130)) (node (lf 53328528744465) (lf 14832836821) (lf 3522833) (lf 53328528744465)) (node (lf 1974445) (lf 1810525) (lf 3285391) (lf 1974445))) (node (node (lf 9597722763) (lf 16980091053) (lf 66527500755017) (lf 15033720928)) (node (lf 118209782145159) (lf 15906611405) (lf 13872528070710125199416) (lf 16912449614)) (node (lf 1026919682631073954) (lf 119311441748119) (lf 3547567) (lf 1026919682631073954)) (node (lf 6863008549520194945170) (lf 123709890977949) (lf 3416479) (lf 6863008549520194945170))) (node (node (lf 11745222791) (lf 1745101) (lf 1630362445917470794) (lf 15033811040)) (node (lf 10537361547) (lf 123709085524113) (lf 1990843) (lf 138553095848026)) (node (lf 1384615) (lf 66526963769417) (lf 3359063) (lf 1384615)) (node (lf 11437260579666835947558) (lf 6510338135) (lf 102264245534736) (lf 11437260579666835947558)))) (node (node (node (lf 1105927) (lf 12416639145) (lf 63229100089443) (lf 128653061865496)) (node (lf 14161240211) (lf 7047094345) (lf 64329148424243) (lf 133053121708086)) (node (lf 990895282651873428) (lf 981902380739747986) (lf 8658034785) (lf 136355146301546)) (node (lf 1417357) (lf 1794139) (lf 3162467) (lf 1417357))) (node (node (lf 13745036271623) (lf 846779546229620890) (lf 1612345848116297798) (lf 136349911810076)) (node (lf 100615582834835) (lf 119860459298954) (lf 68727597867061) (lf 14630469699)) (node (lf 1400995) (lf 14832803989) (lf 3309861) (lf 1400995)) (node (lf 1974417) (lf 53332555816989) (lf 3424627) (lf 1974417))) (node (node (lf 11476885643) (lf 4228341815) (lf 136905372803303) (lf 1966115)) (node (lf 119309428007061) (lf 12322848423588720623686) (lf 136904835801273) (lf 126458199326806)) (node (lf 127005338443943) (lf 118761685827734) (lf 3293509) (lf 127005338443943)) (node (lf 12416622771) (lf 123709890928797) (lf 3359103) (lf 12416622771))) (node (node (lf 114908697059469) (lf 47834058006599) (lf 1941613) (lf 15704899690)) (node (lf 14698111123) (lf 1080978823225868432) (lf 1135040162709586106) (lf 128657893703776)) (node (lf 1384585) (lf 136903762043093) (lf 3490135) (lf 1384585)) (node (lf 101717107859607) (lf 6376054863) (lf 15369109520) (lf 101717107859607)))) (node (node (node (lf 4764852231) (lf 16711622837) (lf 1053968771944571042) (lf 10940022812)) (node (lf 46731190542357) (lf 15638012103) (lf 1666395090623021106) (lf 12482887738)) (node (lf 10335993998) (lf 6241820755) (lf 3350935) (lf 136355683172466)) (node (lf 11745419407) (lf 12765570287955625000986) (lf 3457383) (lf 11745419407))) (node (node (lf 900812294115631238) (lf 12685107381) (lf 128108608643239) (lf 12214255651)) (node (lf 100615582834823) (lf 6241787981) (lf 139104933028021) (lf 14630469710)) (node (lf 1384611) (lf 48934106587207) (lf 3408183) (lf 1384611)) (node (lf 63225610002451) (lf 68725718605853) (lf 3408249) (lf 63225610002451))) (node (node (lf 918828891648401546) (lf 581699) (lf 136905372803273) (lf 16912449571)) (node (lf 972878684850667656) (lf 1712209) (lf 136904768684216) (lf 136353804124246)) (node (lf 127005338427527) (lf 66526426882133) (lf 3359055) (lf 127005338427527)) (node (lf 12416622741) (lf 139103053717661) (lf 3473791) (lf 12416622741))) (node (node (lf 1204243) (lf 56630151012359) (lf 132507057873101) (lf 16912859260)) (node (lf 8043618171440365453450) (lf 63228026200147) (lf 14020102025498824769596) (lf 15436914790)) (node (lf 58827831861259) (lf 123709622509721) (lf 3391835) (lf 58827831861259)) (node (lf 101167352037526) (lf 53332555735073) (lf 138548129792016) (lf 101167352037526))))) (node (node (node (node (lf 1138823) (lf 31339772715033) (lf 106390194929471083827036192) (lf 102264782405656)) (node (lf 10134659219) (lf 127008023044231) (lf 8855504637150434525356) (lf 119858981978166)) (node (lf 85837127663781805736280084) (lf 102157552558725185994768402) (lf 1139544861982818492) (lf 16644874360)) (node (lf 8633913990596238000266) (lf 123709622493337) (lf 3318163) (lf 8633913990596238000266))) (node (node (lf 10134610055) (lf 1531963) (lf 893029) (lf 117658213859356)) (node (lf 1237015) (lf 15638143177) (lf 16309182643) (lf 15369453626)) (node (lf 18143888220177) (lf 14832804051) (lf 3547567) (lf 18143888220177)) (node (lf 1433745) (lf 14832853147) (lf 3391851) (lf 1433745))) (node (node (lf 1812062219) (lf 12685058205) (lf 1044962122311188646) (lf 14362632278)) (node (lf 12282159239) (lf 14832771277) (lf 2039929) (lf 1966158)) (node (lf 1482925) (lf 12617996333166656798742) (lf 3522875) (lf 1482925)) (node (lf 102816619585683) (lf 123709890978005) (lf 3219847) (lf 102816619585683))) (node (node (lf 9731956871) (lf 1679561) (lf 1925227) (lf 1425486)) (node (lf 50029725442059) (lf 132506252353741) (lf 2072763) (lf 16107913306)) (node (lf 2751782921) (lf 66526426882121) (lf 3539279) (lf 2751782921)) (node (lf 34638441930803) (lf 9298167940976811278492) (lf 10939924496) (lf 34638441930803)))) (node (node (node (lf 1335435) (lf 66524279021593) (lf 15101296848) (lf 123155503644696)) (node (lf 12013723795) (lf 5973286983) (lf 16175145169) (lf 126456051843126)) (node (lf 121508719730837) (lf 118211795902611) (lf 210015311609918) (lf 133056342933606)) (node (lf 1417387) (lf 9150593986187843240136) (lf 3490145) (lf 1417387))) (node (node (lf 13355901063) (lf 11584834534455803985946) (lf 1941733) (lf 126454307012636)) (node (lf 47832446984211) (lf 50033081294923) (lf 68727597867123) (lf 136351925076026)) (node (lf 319523) (lf 16443449557) (lf 3522841) (lf 319523)) (node (lf 16174653585) (lf 53332555817045) (lf 3482023) (lf 16174653585))) (node (node (lf 10403045515) (lf 16980091037) (lf 66527500754985) (lf 1876131)) (node (lf 7896026202252887867526) (lf 14832738445) (lf 13872528070710125068344) (lf 119861129461846)) (node (lf 1368103) (lf 119311441649815) (lf 3178821) (lf 1368103)) (node (lf 8929043885775664726162) (lf 139103053766869) (lf 3441021) (lf 8929043885775664726162))) (node (node (lf 783705509597364358) (lf 1876173) (lf 1630361895557480490) (lf 1425509)) (node (lf 12550643867) (lf 132505178546321) (lf 1925339) (lf 15033213024)) (node (lf 12416524455) (lf 66526963769369) (lf 3408215) (lf 12416524455)) (node (lf 11437260579666835947542) (lf 6510338127) (lf 9664315408) (lf 11437260579666835947542)))) (node (node (node (lf 1006706695) (lf 12416639129) (lf 106993846205060452603936802) (lf 16107372568)) (node (lf 14161436819) (lf 99135754527527676485877768) (lf 1666395641519816786) (lf 136351656640566)) (node (lf 990895282651873420) (lf 1089990970819895442) (lf 3162371) (lf 16242311282)) (node (lf 1941677) (lf 51133398278219) (lf 3309923) (lf 1941677))) (node (node (lf 22541666230281) (lf 1548349) (lf 1612345848116068390) (lf 138548935098396)) (node (lf 10268893319) (lf 1679437) (lf 139104933028083) (lf 15704342595)) (node (lf 1466531) (lf 9003002018649834406036) (lf 3326245) (lf 1466531)) (node (lf 1080959579624636560) (lf 68725718605909) (lf 3506547) (lf 1080959579624636560))) (node (node (lf 15944059559947) (lf 174826577150006) (lf 132506789404873) (lf 1966243)) (node (lf 828746454143238280) (lf 12322848423588720623630) (lf 136905574121688) (lf 128657222615126)) (node (lf 127005875314855) (lf 118211594469526) (lf 3342661) (lf 127005875314855)) (node (lf 12685058227) (lf 139103322218701) (lf 3383707) (lf 12685058227))) (node (node (lf 9731956873) (lf 56630151028807) (lf 68726792478797) (lf 1966254)) (node (lf 12550627467) (lf 1728595) (lf 2072701) (lf 16107962464)) (node (lf 1908905) (lf 119311441764505) (lf 3539287) (lf 1908905)) (node (lf 828762948696850582) (lf 1843297) (lf 128652524994576) (lf 828762948696850582)))) (node (node (node (lf 4764917767) (lf 12416524441) (lf 1089997568963535010) (lf 11678220316)) (node (lf 86321931657363) (lf 13490512009) (lf 16443662547) (lf 117660227125306)) (node (lf 1261718) (lf 7852433491) (lf 3416479) (lf 138555109113976)) (node (lf 96218677297294) (lf 12765570287955624935450) (lf 3506535) (lf 96218677297294))) (node (node (lf 900812294652502150) (lf 12685107373) (lf 128108608413863) (lf 12215148598)) (node (lf 118209782161559) (lf 7315529805) (lf 136905641074869) (lf 15033172046)) (node (lf 1417379) (lf 52232775720983) (lf 3522871) (lf 1417379)) (node (lf 102816619602099) (lf 68725987057749) (lf 3424633) (lf 102816619602099))) (node (node (lf 1171471) (lf 614467) (lf 136905372803241) (lf 16912769148)) (node (lf 972878684850651272) (lf 53331750412365) (lf 1121530463204868280) (lf 138552827412566)) (node (lf 127005875298439) (lf 48934106603545) (lf 3408207) (lf 127005875298439)) (node (lf 16443187381) (lf 139103053652125) (lf 3506559) (lf 16443187381))) (node (node (lf 5570224147) (lf 56630687883271) (lf 132507057873069) (lf 102266795671606)) (node (lf 1286173) (lf 63228026216531) (lf 14020102025498287898684) (lf 15705350250)) (node (lf 102816082649227) (lf 136903762043081) (lf 3440987) (lf 102816082649227)) (node (lf 100617260679318) (lf 53332287299617) (lf 85772107743256) (lf 100617260679318))))) (node (node (node (node (lf 1204359) (lf 66524279136297) (lf 123709890961617) (lf 10201186328)) (node (lf 10403094675) (lf 117661167575174) (lf 9298226494919463764140) (lf 123157516910646)) (node (lf 85837127663781805736280076) (lf 102158438002440724053245970) (lf 1056863) (lf 16913309820)) (node (lf 1417261) (lf 136904298930377) (lf 3375457) (lf 1417261))) (node (node (lf 11208351879) (lf 33539064487963) (lf 958565) (lf 119857237147676)) (node (lf 47830433718291) (lf 14564270217) (lf 133605898215603) (lf 126456320278586)) (node (lf 53328528777241) (lf 16443416787) (lf 3383707) (lf 53328528777241)) (node (lf 1974447) (lf 14698569883) (lf 3457387) (lf 1974447))) (node (node (lf 5033287691) (lf 16980091061) (lf 127008761233574) (lf 14631067738)) (node (lf 14429642887) (lf 15906513101) (lf 66528306077753) (lf 16241279054)) (node (lf 1876141) (lf 12617996332616565440534) (lf 3309887) (lf 1876141)) (node (lf 133603213631667) (lf 123709890977997) (lf 3375485) (lf 133603213631667))) (node (node (lf 11745239183) (lf 1745097) (lf 59930565173323) (lf 14362722390)) (node (lf 50031738724379) (lf 123709085556881) (lf 1990891) (lf 133055537627226)) (node (lf 7046766631) (lf 66526426882073) (lf 3162451) (lf 7046766631)) (node (lf 31339772698647) (lf 9298154428528259072156) (lf 11678122000) (lf 31339772698647)))) (node (node (node (lf 1335443) (lf 12416639157) (lf 15101264080) (lf 15369175064)) (node (lf 14161207443) (lf 7047028807) (lf 132506990739664) (lf 128655075131446)) (node (lf 846763051944411276) (lf 133605361377491) (lf 8658067577) (lf 138553901154406)) (node (lf 12684992683) (lf 9150562459341049888920) (lf 3514795) (lf 12684992683))) (node (node (lf 13356032135) (lf 11584834533905444192282) (lf 2007269) (lf 128653330300956)) (node (lf 47832446984199) (lf 58829979639883) (lf 68727329415253) (lf 138550948364346)) (node (lf 811043) (lf 14564368533) (lf 3522845) (lf 811043)) (node (lf 1384593) (lf 53332555817037) (lf 3359091) (lf 1384593))) (node (node (lf 11476787339) (lf 139100905906333) (lf 13282128667113555558440) (lf 15436374118)) (node (lf 84628054252200188107210772) (lf 15906480269) (lf 13872528070709319761976) (lf 123159664394326)) (node (lf 10846928731713944436742) (lf 118761685926086) (lf 3195205) (lf 10846928731713944436742)) (node (lf 8929061900174174208146) (lf 139103053766861) (lf 3506557) (lf 8929061900174174208146))) (node (node (lf 10035389081661512728588) (lf 125358554317000) (lf 15906726115) (lf 1876142)) (node (lf 14698127515) (lf 132506252353681) (lf 1925307) (lf 15369764960)) (node (lf 15637749927) (lf 103972048137830297449857048) (lf 3424599) (lf 15637749927)) (node (lf 11437260579666835849238) (lf 6376087639) (lf 119856431841296) (lf 11437260579666835849238)))) (node (node (node (lf 1543626759) (lf 16711622839) (lf 106994141352965631956762658) (lf 136349643374616)) (node (lf 15944596496403) (lf 14027399367) (lf 1666395641519816754) (lf 138550679928886)) (node (lf 990895282651824268) (lf 1744981) (lf 3187075) (lf 16644964472)) (node (lf 12684992653) (lf 51133398278171) (lf 3342691) (lf 12684992653))) (node (node (lf 40133852274697) (lf 68723570860077) (lf 1612345298024710182) (lf 1425443)) (node (lf 12282175639) (lf 6241755211) (lf 136905641320661) (lf 1966147)) (node (lf 1859747) (lf 1761367) (lf 3260711) (lf 1859747)) (node (lf 1466419) (lf 51133398294557) (lf 3252619) (lf 1466419))) (node (node (lf 24740957921293) (lf 1548473) (lf 136904835915977) (lf 16241680498)) (node (lf 972861642219094152) (lf 12322848423588720590862) (lf 136905574121656) (lf 16107880534)) (node (lf 100617059360903) (lf 1777753) (lf 3211591) (lf 100617059360903)) (node (lf 16443154611) (lf 123709890863261) (lf 3408255) (lf 16443154611))) (node (node (lf 114908697059465) (lf 56630687948871) (lf 68726792478765) (lf 16241770610)) (node (lf 14698111115) (lf 50033618231379) (lf 14020102025498824900700) (lf 136354475212896)) (node (lf 15637881001) (lf 123709622509769) (lf 3178841) (lf 15637881001)) (node (lf 101167352135846) (lf 53332555800657) (lf 16107307024) (lf 101167352135846)))) (node (node (node (lf 9597689991) (lf 16711622825) (lf 1089999767986790562) (lf 100066027552796)) (node (lf 99516339626131) (lf 14564335817) (lf 16443662515) (lf 119859250413626)) (node (lf 1261710) (lf 7852466261) (lf 3449251) (lf 1261710)) (node (lf 1433773) (lf 12765570287405265141786) (lf 3211625) (lf 1433773))) (node (node (lf 900812294652559497) (lf 12685107357) (lf 127008828350631) (lf 12482723875)) (node (lf 12282159251) (lf 14027432139) (lf 9150688575524852891828) (lf 1876046)) (node (lf 1482915) (lf 52232641470487) (lf 3359035) (lf 1482915)) (node (lf 100617462112403) (lf 68725987057741) (lf 3449251) (lf 100617462112403))) (node (node (lf 43431850270731) (lf 680003) (lf 8855486620552901755048) (lf 12215238710)) (node (lf 1269787) (lf 44535523155985) (lf 2072819) (lf 123159932829786)) (node (lf 6715398561535624495238) (lf 53332287348809) (lf 3440975) (lf 6715398561535624495238)) (node (lf 12685058197) (lf 9298167940976811344076) (lf 3539327) (lf 12685058197))) (node (node (lf 3422773267) (lf 98531217821732469624815622) (lf 139104396091597) (lf 12214362166)) (node (lf 33537319477275) (lf 50033618214931) (lf 16980549853) (lf 1966181)) (node (lf 129204361715851) (lf 119311441666201) (lf 3473755) (lf 129204361715851)) (node (lf 1515577) (lf 106390194929471084095537232) (lf 10939990040) (lf 1515577))))) (node (node (node (node (lf 1335431) (lf 66524279136281) (lf 123709823844560) (lf 117657945423896)) (node (lf 12013707411) (lf 126457260597382) (lf 9298240007367613317292) (lf 12214640694)) (node (lf 103914386186389) (lf 102158438020455122562727954) (lf 1056831) (lf 128658296356966)) (node (lf 7315234859) (lf 123709622395033) (lf 3408225) (lf 7315234859))) (node (node (lf 13355835527) (lf 32439015923739) (lf 1876195) (lf 123155772080156)) (node (lf 47830433718279) (lf 15638012041) (lf 1099011914909499570) (lf 128655343566906)) (node (lf 53328528777233) (lf 14295916693) (lf 3375377) (lf 53328528777233)) (node (lf 1417361) (lf 990912328639266970) (lf 3244397) (lf 1417361))) (node (node (lf 2885902347) (lf 12684992669) (lf 1908841) (lf 15033172003)) (node (lf 14429905047) (lf 14027432077) (lf 13872528070710125199448) (lf 16643981390)) (node (lf 1876149) (lf 119311441748167) (lf 3350935) (lf 1876149)) (node (lf 133602945163411) (lf 139103322218715) (lf 3391869) (lf 133602945163411))) (node (node (lf 11745222795) (lf 1876169) (lf 59930564976683) (lf 14631157850)) (node (lf 10537361555) (lf 132506252353737) (lf 1990875) (lf 136354072559706)) (node (lf 7046897705) (lf 66526963769429) (lf 3277139) (lf 7046897705)) (node (lf 30239992635415) (lf 6510338139) (lf 100065222246416) (lf 30239992635415)))) (node (node (node (lf 89070240874630) (lf 136901614297269) (lf 1859683) (lf 126454038577176)) (node (lf 12013756563) (lf 5973352521) (lf 1990771) (lf 16107618358)) (node (lf 990878240020267148) (lf 133605092909203) (lf 8658067553) (lf 16108044394)) (node (lf 1548461) (lf 9150593986187708924056) (lf 3539297) (lf 1548461))) (node (node (lf 7305658333200028598407) (lf 12550758555) (lf 1892455) (lf 16107405340)) (node (lf 10268893331) (lf 50033081278475) (lf 68727597867093) (lf 639043)) (node (lf 1368227) (lf 16443482325) (lf 3178789) (lf 1368227)) (node (lf 1974441) (lf 68725987057755) (lf 3391859) (lf 1974441))) (node (node (lf 13624270987) (lf 9298010295745849426076) (lf 13282196222757233557544) (lf 15704809578)) (node (lf 84628054252200188107210760) (lf 44535523139655) (lf 136905641107641) (lf 15369683030)) (node (lf 100617059377319) (lf 118761685926038) (lf 3260741) (lf 100617059377319)) (node (lf 1482805) (lf 139103322218709) (lf 3539325) (lf 1482805))) (node (node (lf 10035389081661512728584) (lf 1630279) (lf 1062978719843958954) (lf 15436464230)) (node (lf 12550627475) (lf 1008921229187940496) (lf 1794235) (lf 126458870415456)) (node (lf 1515689) (lf 123709622509781) (lf 3473751) (lf 1515689)) (node (lf 11437260579116744491030) (lf 6376087631) (lf 123154966773776) (lf 11437260579116744491030)))) (node (node (node (lf 2617368583) (lf 12416622745) (lf 133606435250403) (lf 138548666662936)) (node (lf 29139004497941) (lf 14564270279) (lf 1666395641519685682) (lf 12482797626)) (node (lf 10403111055) (lf 5973385299) (lf 3326211) (lf 16913399932)) (node (lf 11745452175) (lf 12765570287955625001034) (lf 3424615) (lf 11745452175))) (node (node (lf 110512261243017) (lf 68723570860061) (lf 128108608643271) (lf 1425571)) (node (lf 14429659287) (lf 7315497035) (lf 136905641320629) (lf 14362001486)) (node (lf 10773348927599370633250) (lf 52232775721043) (lf 3359031) (lf 10773348927599370633250)) (node (lf 63225878470707) (lf 68725718605901) (lf 3375481) (lf 63225878470707))) (node (node (lf 112710479093899) (lf 1540280) (lf 136904835915945) (lf 16644333688)) (node (lf 972878684850667668) (lf 12322848423038629232654) (lf 136905573990584) (lf 133055269191766)) (node (lf 127005875364007) (lf 53332287348821) (lf 3424585) (lf 127005875364007)) (node (lf 12685090997) (lf 139103322218653) (lf 3441023) (lf 12685090997))) (node (node (lf 936828446616682632) (lf 47834057990151) (lf 13429788191944442740780) (lf 16644423800)) (node (lf 14698373275) (lf 63227757764691) (lf 14020102025498824900668) (lf 138553498501216)) (node (lf 1400875) (lf 136904298930391) (lf 3359067) (lf 1400875)) (node (lf 101167352135830) (lf 53332555800609) (lf 136349106503696) (lf 101167352135830)))) (node (node (node (lf 11208302727) (lf 16711622809) (lf 827491) (lf 102265050841116)) (node (lf 954862087250813074) (lf 15638077641) (lf 134706483585203) (lf 123157785346106)) (node (lf 1228942) (lf 7852499029) (lf 3482023) (lf 1228942)) (node (lf 16174669997) (lf 14832853203) (lf 3228009) (lf 16174669997))) (node (node (lf 1138699) (lf 16980091067) (lf 127558852821190) (lf 12483584058)) (node (lf 14429642899) (lf 14832738507) (lf 9298262528114529304756) (lf 15435874382)) (node (lf 1482921) (lf 12617996333166656897094) (lf 3391803) (lf 1482921)) (node (lf 133602945179827) (lf 68725987057693) (lf 3539321) (lf 133602945179827))) (node (node (lf 43431850270727) (lf 811075) (lf 9150634525732254580904) (lf 12483674170)) (node (lf 50029725442067) (lf 53331750412361) (lf 2072811) (lf 15369715802)) (node (lf 8486285992611741450374) (lf 66526963769431) (lf 3457359) (lf 8486285992611741450374)) (node (lf 16443220149) (lf 8265136760400524181660) (lf 83572547584016) (lf 16443220149))) (node (node (lf 5570256915) (lf 127008023060679) (lf 139104396091565) (lf 12214452278)) (node (lf 51129505521691) (lf 63227757748243) (lf 16980484317) (lf 1966309)) (node (lf 6862972516324592599178) (lf 136903762043033) (lf 3490139) (lf 6862972516324592599178)) (node (lf 31339772813337) (lf 106390194929471084095537184) (lf 11678187544) (lf 31339772813337))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184a38ec29d04d9 0x1c7e38a86f306d6 0x1622390c5bd0b75 0x142a2c4c5bb0b7a) (w 0x16da391c5250ba2 0x174c2e847258ba6 0x1c9e28585850ba3 0x174c29e47298806)) (q (w 0x15442c185308a7b 0x1662298c261026e 0x166621a851f8a3e 0x142c2e8c5d10b6d) (w 0x14de39285368e57 0x1c72392c16d08c1 0xec4317472d857a 0x176c285472f8dc6))) (q (q (w 0x142c29185dc8e63 0x47c044811c8e67 0x1cde059811e8e6b 0x130239cc0c70241) (w 0xa741a8473b83b6 0x7440e4473d852a 0x1cfe10b81488393 0x161a3a0c3870819)) (q (w 0x47a2c3c5c70b92 0x2dc08d4743816e 0x1a023a3c6650e8b 0x1d2608d80b5016e) (w 0x3a3a5c643001d 0x197431d874d80ce 0x196c3a686788e9f 0x1d462c6858a8e9b)))) (q (q (q (w 0x10323a9c5ab0abd 0x16342b0475585ce 0x15de2e985768ac3 0x14842a047578b0a) (w 0x14fe2e4853e8a43 0x3a290c5210afd 0x15dc2e245418c8a 0x1d6632d800e8c8b)) (q (w 0x3a324c649001d 0x63c127475b8c7e 0x175c285475d84ae 0x1cce399853a8baf) (w 0x1d7e1e983cf04d9 0xd3239fc21b0e7d 0xfc43654761861a 0xfa435b476387de))) (q (q (w 0xfc436643e98d76 0x3a1f4c3e907d6 0x1d96136864b8c96 0x1d9e07880f5001d) (w 0x15a22b6c5bd0ad9 0x1da62db85698ba6 0x34a31dc63b001d 0x15723b5c213016a)) (q (w 0xf34136476d8ada 0x1a041af8692879b 0x17242e3476f8d0a 0x1dce0ce81488ee3) (w 0x1a8c39f819d0cbd 0x190c0a4463f8c7e 0x152c13046438d9e 0x1c1432d81488e7f))))) (q (q (q (q (w 0x4dc28c85328cb7 0x14ce033811c8a33 0x3bc3bac0af0235 0x1dce0d087728eef) (w 0x1de6097813303f5 0x3dc07980ef0a81 0x8a429f85388ef7 0x46a3bfc1ef0efb)) (q (w 0x174c2ac478181e2 0x1e0e2e485788ab3 0x69438b47858ad6 0x147c2b747878cf2) (w 0x135a28fc3430866 0x4cc0fa478983fa 0x42c050478b825e 0x7d2085c1dd0662))) (q (q (w 0x20c085478d83a6 0x36c06c84090217 0x55c3c687728f1f 0x41c05047738f16) (w 0x46c19681dd010a 0x95c05a876b0f1e 0x18dc007476b8426 0x1de63bc800e8f17)) (q (w 0x1bc2320c641001d 0x4bc0af478d8822 0x176e2c685da82bf 0x1e3e37985110e29) (w 0x1e46214842d09a9 0x1e4e332835f0ced 0x189c37b83b90db9 0x10ac16284868f2b)))) (q (q (q (w 0x16c62de85b08f2f 0x4722e9c5d30b59 0xf9c35c4799809a 0x2fc08d479b87d6) (w 0x1e7e2e485388f3b 0x172a3d0c0e70235 0x14762dd84f90a3a 0x16ee06280bf001d)) (q (w 0x16e23d1c42b0909 0x1e9626484f50ee2 0x47a3c0c0bf0f01 0xfbc36e47a78146) (w 0x170428947a98d76 0x4dc000852f0f57 0x14be1b584ca826f 0x16da3d6c5c90b5d))) (q (q (w 0xcec0f547af8ba6 0x146c2db85390996 0x14142d685af0a4a 0x14dc265433b8a12) (w 0x125c19e833703d6 0xcde28485050676 0xe219dc07301a5 0x12ac36442a5854a)) (q (w 0x14542898000867b 0x145611982568a27 0x133228dc4ab092d 0x60a292c1ed0a6e) (w 0x16be0cd85ad8316 0x1ec609781310335 0x1e6c3d445af8b5e 0x14240db822c8f37)))))) (q (q (q (q (q (w 0x148e29185428f53 0x47a2a1c4ab09f1 0x28c08d47b3818a 0x14be103852e8f6b) (w 0x47a3dbc0a30241 0x109c20d47b98056 0x14f42e2441b826a 0x6dc25583368a7b)) (q (w 0xa9e15384da866f 0xf323ccc0510f31 0xcac25e43cb8796 0x16962d585a4879b) (w 0x1eee2d780510335 0x1ec600787b10c6d 0x168a3dec1b70451 0xfac32045a38b92))) (q (q (w 0x122424147bf8c92 0x1f06238848c8913 0x152c2b2c5c10ac9 0x1f1622384cc8f87) (w 0xd3c3e3c297050d 0x16f42cb47c986a6 0x1f2e1e2826c8b2f 0xd4a3e6c36f0811)) (q (w 0x9b23e7c029005a 0x1cf41a787d18652 0xf0c20447d38586 0x1f5e07881208fab) (w 0x117e246817308bd 0x9b23ecc32b04d9 0x9b23edc36f06ea 0x1ebc26547dd870a)))) (q (q (q (w 0x15e63cf85788f5f 0x9b23cfc2bd0815 0x76c25f47df8646 0x1f2a3f0c4d309b2) (w 0xd9426547e38786 0x1f9e07a811c8fcb 0x134c26b817508b9 0x1fae0b984d88fd3)) (q (w 0x1e5a3f6c17d0335 0x5ac0af47978326 0x3a3f7c1fb03ee 0xfbc36f45fd8bfa) (w 0xfbc33347f18d7a 0x6b401d80768fe7 0x1eac2a547f580c2 0xc43d5c2610002))) (q (q (w 0x33c04c8095006a 0x198a01ac123019a 0x74c12b40998fe6 0x1b1c1f786e6819b) (w 0x4e609c800e819f 0x1fce2a083ef0c81 0x1fca3fbc3ef0cc5 0x5bc11047f98122)) (q (w 0xb9c13647fb84ae 0x1ffe030811c8ffb 0x200634183ef0cfd 0x200e30283ef0c11) (w 0x201620682c30811 0x201e1318269071a 0x1d8c35c83ed0d6d 0x1b3c1f886bc8ec7))))) (q (q (q (q (w 0x198c1f886648d9f 0x19041f8874a9013 0x102c14e84089017 0x1b0a407c3c7101b) (w 0x199a408c6d507e2 0x1062409c66507da 0x9a41f14419884e 0x5d426b43e187c2)) (q (w 0x10f420d43e389a6 0x6f60de81f6902b 0x132a40bc2e50815 0x12ac2e8c50b0ba2) (w 0x206e39383fe9033 0xe5c40ec7830ba9 0x143c1d7881f8a16 0x15e40f5482187ce))) (q (q (w 0x94417d81b70732 0xaac15787aa8af3 0x20961bb834e9047 0x1262242c2c90909) (w 0xea113c46b044e 0x1eaa010c0210536 0x9b201dc2fd05ea 0x1f7214dc3870706)) (q (w 0xb8c3fe43878702 0x12340c984848fbb 0x9b4162846e890b 0xe6a3fec29d0e5a) (w 0x5a40cd4827875e 0xe643ab83fe9053 0x124c2c685b29057 0x1ccc0f545b38afe)))) (q (q (q (w 0x17662ec850a8e67 0x157e16b855f0b56 0x95a2d5c16902bd 0x176c2b8482d8496) (w 0x20be1a185db8a16 0x206a418c5d50a15 0x90430d4833877e 0x9061d783b10cf2)) (q (w 0x175241ac3af1035 0x171e28585c70b92 0x101a2a9c55304c1 0x16342b845c985b2) (w 0x175619784088ae3 0xb6416848378656 0x177241dc40d1073 0x142c116883d8a46))) (q (q (w 0x14ee2a4853a845b 0x20fe05482070e65 0x1022420c2370c35 0x18dc3b348438ebe) (w 0xd34015834e8ecf 0x211e11b8228908b 0x13ea424c0b30235 0x162e2c5858d0b9a)) (q (w 0x173642282870699 0x101a3f4c3770fd1 0x1d5c200484b86ee 0x213607b865e8eaf) (w 0x9842c885c10a95 0x11040b584d88a97 0x54c220484f88ae 0xb4142415388ae))))))) (q (q (q (q (q (q (w 0x1112428c43f0882 0x134a392c43f0e4a 0x18dc2dd485388a2 0x18de128884c8b77) (w 0x1172426c4dd0cf1 0x1544130445d82da 0x10d40b2844e8aa3 0xddc2e641658862)) (q (w 0x2156171845e889f 0x15fa3e1c7c304c1 0x20f4285457f8b1a 0x20f6128865e8b1b) (w 0x8a242bc36f0b99 0x1c9c200458d8b1a 0x142c40e839890b3 0x102c194840c903b))) (q (q (w 0x217613a82d090b7 0x46c42fc04b023d 0x218e10a865c90c3 0x1062432c21509ad) (w 0x4cc0e64419826a 0x576097815c839b 0x12fa25ec42d0979 0x4d420e44bf885a)) (q (w 0x72e09981ca883b 0x60a0bfc13102fd 0x4c40c041838262 0x58609781608303) (w 0x130239dc42d0e75 0x10ac24144c1885a 0x118621484608907 0x722243c42b090d)))) (q (q (q (w 0x10b41e641c98266 0x16b609885ac879b 0x9f2226c4210899 0x4ac0a6425984b2) (w 0x9f62118476829b 0xc0a183c25d060d 0x974182430384ba 0x10560968414860b)) (q (w 0x14ba096c12d0825 0x10ac24444138a22 0x122603387ec88ef 0x1dca297c3e7104d) (w 0x9443bf477384aa 0x96e12d88228eff 0xea3f6c3e71069 0xf9c415403b84ba))) (q (q (w 0x628b80009047 0x982129c54504a5 0x153c13045178a9a 0xa4e2ab829284c3) (w 0xa4a285c5dd0a15 0x152429442938b7a 0x14ae2a4852a8a53 0x1642296c5490a59)) (q (w 0x170c28b45458b82 0x15262da859e8a2f 0x98229ac5a90a69 0x160c2a842618b52) (w 0x62a380008a9b 0x3a097c12f001d 0x4d4007413d827a 0x4c6098800e826b))))) (q (q (q (q (w 0x3a099c133001d 0x1934007413b8276 0x153e32a800e8a8f 0x3a2a8c653001d) (w 0x195c00745578c32 0x1646327800e8b07 0x522007c5e3001d 0x2c0a44007800e)) (q (w 0x3600681488017 0x4b20a4c25f0829 0x107c0a4412d84be 0x4b620f812c8293) (w 0x11da12fc4270839 0x143c3f64415858a 0x107e1f68578883b 0x11de19183210811))) (q (q (w 0x156a2bcc2ad10b9 0x15e41cd859f8f06 0x19c416c8663055a 0x186c072840d09ca) (w 0x16a61d4832907a2 0x14c22dac5790cc5 0x12c4224844b030a 0x84426584cd000e)) (q (w 0xedc01281f903fa 0x374025839b0266 0xd0c051811f0236 0x15743c1856d0e42) (w 0xab413a85790ab6 0xb640df81c70cc6 0x1024205865d06aa 0x1984335866d04a2)))) (q (q (q (w 0x19e427286710c6a 0xb642da455d8cbe 0x16f60c987a28b6b 0x19cc2da85c188be) (w 0x16a42ae85d90ea6 0x19b413683150cee 0x197c27286710cce 0x157633786651026)) (q (w 0x211a2d4c25110c5 0xf4430d85c381ca 0x1d4c29f85b5080e 0x135c2d485d91062) (w 0x1994409855d0702 0x199c336826d0cde 0x19e40da84e50ce2 0x31c32e455d8cbe))) (q (q (w 0x15722f1c2510bbb 0x129c336826d10ae 0x139420c84e909ba 0x8dc3be81ea8abb) (w 0x199430d80a901ca 0x22c199834f07a2 0x19740e485ff010e 0x135c10a821f03fa)) (q (w 0x141c28686770702 0x6d433c865f0aba 0x106425384dd09d2 0x1394333866d04da) (w 0x11dc336826d106e 0x21e273866d04da 0x7e40b8801f02bd 0xcce10980b50ed6)))))) (q (q (q (q (q (w 0x47c1a98027050d 0x1974199838d0bc6 0x13a4402865f04a2 0x46a199c08704d2) (w 0x7ea23bc08d0122 0x12c32e878b004a 0x197c08f82510236 0xc441a484e90946)) (q (w 0x2014134833308ee 0x1c0994333810e 0x5cc0c783498016 0x95c26a81bf038e) (w 0x197c12885a90cba 0x157633684a709d2 0x157423bc4770621 0x1064402833306ee))) (q (q (w 0xcce043826909ca 0x102c2aec2e30ce5 0x170c30d83d50c33 0x6d43fb88310a7e) (w 0x137427486790cbe 0x199c0438419094e 0x186a326c33309ca 0xea41ea839901ca)) (q (w 0x15fc2ae840b0c9f 0x197c3fb82f30e62 0x199c043864d09d2 0x16d420543338666) (w 0x194e3c188308c9b 0x21a32ac2ad103d 0x74c1274657900a 0x121426881a904ae)))) (q (q (q (w 0x201420582e307aa 0x1434339867705c6 0x129c26e84e90cf2 0x1434426477d8cda) (w 0x195c1bb84768f47 0xccc3be87a30cee 0x139404382690832 0x112422585308667)) (q (w 0x1cec0ef82568897 0x21c13484dd0982 0x30c2d544778666 0x1974260c1f703ea) (w 0x13e22d5c65f04a2 0xea41ea877d9082 0x17143a9864d0f47 0x204c2d587230bb2))) (q (q (w 0x195c1bb84cf0cca 0x19e4274849d0cbe 0x21c33784770966 0x12a427286710cce) (w 0x11f442a44778666 0x19dc28686790ce6 0x1d7224ec0870cda 0x102c1ea8805099e)) (q (w 0x12cc33982e309d2 0x11dc043849d096e 0xd02043c4e70666 0x472199c4cb0ed2) (w 0xb4c1cd805b01ba 0x176439887530afe 0x16f42464477855a 0xd041b285fe893b))))) (q (q (q (q (w 0x47c01d80a3016a 0x9dc138805b00ba 0xbb416882d30bca 0x944206865d05b2) (w 0x18d433586651062 0x20ea259c6770cbe 0x214c259834d04de 0x171427d84730ce6)) (q (w 0x1e0c2bb87530ada 0x3941cd857d0af6 0xc8c197861b046e 0x197c1d4832907a2) (w 0x19141cd44b3855a 0x8dc1dc80e509f6 0x193625a88528b7b 0x195e13b82710f55))) (q (q (w 0xb4416980950082 0x14b43a98103020a 0x48c1cd85810afa 0x10611b83b901ca) (w 0x12c073815b025d 0x1d7608f811b03f6 0x3a408e8049021d 0x30c05e81348ed3)) (q (w 0x2142250c4a10eba 0x102c3b484a10916 0x16f423980408ebb 0xbb42f2875d0c36) (w 0x944205865d05b2 0x21c31a86610cd6 0x13a432f84dd0cf2 0x139c3338663055a)))) (q (q (q (w 0x10633284e50ce2 0xe6c1ce83b70075 0x16c02e811d01ba 0xb4c2f2827704e2) (w 0x102c16c82ed05a2 0x15841dbc6350cd6 0x10441887310f06 0xcb41c186650bfe)) (q (w 0x12cc339840906de 0x13943388663055a 0x19b41368315010e 0x199c27484dd0cf2) (w 0x139c33387f709ce 0x20c0ee809e8083 0x12ce08d810f0226 0x854061815b03f1))) (q (q (w 0x197c3c582510cba 0x12cc07580e901ce 0xf5440b45bd8712 0x1fb615686628ebb) (w 0x1fde00680070f15 0x85c0d488138016 0x207e33682570436 0x1eda413c2710075)) (q (w 0xec1ce834101ba 0x16c00c805d04e2 0x15842b882d305a2 0x20c439882ad0f06) (w 0xb6417285e50cc6 0x19c415986350cd6 0x1407c405d86aa 0x20ae02d811e8f6f)))))))) (q (q (q (q (q (q (q (w 0x1fb627287ed0ce1 0x20d606380b5100d 0x1c840fe87c50909 0x71c2bd81f70ce6) (w 0xb0c3f680f90736 0xe4433683a907aa 0xd5433b84dd09ca 0x37408f804b100a)) (q (w 0x94432e88350236 0x1f1627480410cbe 0x9c07c84a10e49 0x205c171806b000a) (w 0x46c02587c50816 0x94432e8835023e 0xe4402080870cda 0xe6a250c4e90cbe))) (q (q (w 0xea425087ed0ca6 0x197c1ea861b01ca 0x102250c04109d2 0x1286250840b0aba) (w 0x1f160e380bd03ed 0x16f40d9813f049d 0xb9416182c705c6 0x7d22dec18f04d2)) (q (w 0x74c25384d50872 0x102c1ea824f096e 0x63c3e283110b7a 0x19741bb821504ae) (w 0x197c1348251100a 0xddc02e86648873 0xe442508439100a 0x137402084e9010e)))) (q (q (q (w 0x1144242404189ca 0x102c21cc67300bb 0x137425080410cda 0x199a020c08709ca) (w 0x10602084a189ce 0x2622dec28306a5 0x1932020c04109ce 0x143433986770702)) (q (w 0x104336826d109a 0x17433b47c5810e 0x1d7c33c86730a1a 0x157404384e50cda) (w 0x157420580410f8a 0x2fc09840418f8a 0x1f16180825a8abb 0xbec2da859f072d))) (q (q (w 0x16d633182ad07de 0xe623f6c26f05a1 0x1e141a046458c8a 0x2a419948378732) (w 0xe5c2bf859a8667 0x166e15682750862 0x19b410c821d1025 0x39432284f89077)) (q (w 0x172c27a4645846e 0x124c22f85b108e2 0x13b433884110b6a 0x19b417d86450cbe) (w 0x10433a86770956 0x173433245b58cde 0xc8c19483a90b6a 0xf0c33383d10c36))))) (q (q (q (q (w 0x19b413683cf0cf2 0x153412945b58ce6 0x13d413881e308e6 0x171416884970992) (w 0x15dc3a985b10e42 0x111c1cb857d0af6 0x198c42882ad08ee 0x1914330866b05b2)) (q (w 0xea4255866505f6 0x13d20f1c0410cea 0x1dc41cb849308ca 0x16dc2dc85770ba6) (w 0x78c20642538956 0x197c276867104be 0xc5433282fb0c8a 0xf4430d83290752))) (q (q (w 0x19dc25583c30cce 0xf3c33c80410cea 0x78e2da866d04da 0x177223bc5e30cbd) (w 0x148c23b85c3036e 0x197c11b84f90b9e 0x16c03644c98956 0x37407e8101023a)) (q (w 0x1e0c3b8839b09f2 0xb442b1855b0a52 0xea416c82ed0bca 0x13b4338840d055a) (w 0xd3c331826f0992 0xca41d481e3069a 0x199c1e8861b0646 0x19d433b84ab0786)))) (q (q (q (w 0x9b41e786790082 0xf0c04c86730cda 0x197a080c66d04da 0x1e0c41881e38b52) (w 0x156e32f80e50732 0x19c4208859b0cc5 0x214c337855b09da 0xea433282fb0ce6)) (q (w 0xf0c33383d10c36 0x111c26b80410cea 0xca4197810109a6 0xe622adc66d04da) (w 0x124627c85c30922 0x20c42e2853f0f06 0x166e07282370e46 0x156c3398853089d))) (q (q (w 0xca419781010646 0xf0c04c866d04da 0x1e2a080c66d04da 0xd322adc0c3017a) (w 0x16a617983930fda 0x10222dac7250cdd 0x214433745dd8202 0xcca420c4470bc7)) (q (w 0x14742654333840e 0x2156138825a8a3b 0x16942b7485784ee 0x9d4208833f08d2) (w 0x47a2b7c2fb055a 0x2243c5485d80c6 0x16d2433c34f108a 0x16d6336826f04ea)))))) (q (q (q (q (q (w 0x21a6204836f1011 0x13b433c83b90991 0xee432244c989be 0x1fde12187f68c8b) (w 0x19b412b81ad031e 0x124c20785b490d7 0x16dc2b485d3067e 0xbc443581fd0996)) (q (w 0x1fda2dac6630cee 0x19b412b81a9035e 0x9c4052825a8fef 0xcfc1a083b704ee) (w 0x16dc2ac85690aee 0x16d43fb81fd0996 0xc5431a866b0ed2 0x102c17d8663065a))) (q (q (w 0x19941c185ff0202 0xd54336826d06de 0x10433a84ab0bba 0x8cc27c43b78cee) (w 0x7f42e285b584ae 0x94c1cb84cb0aee 0x197c2768671055a 0xedc30d83b90c8a)) (q (w 0xbec1aa86770956 0x9b42ee836f0cca 0x198c02086750cda 0x1e9e02d87a6876f) (w 0x1d4c2b682d30682 0x4422bec57d0af6 0x374072861b0496 0x197c156857d073a)))) (q (q (q (w 0x19e426f84e30ce2 0xb641968355076e 0x199417d81010816 0x19b413685dd06de) (w 0xede33180410cea 0x15f612b818f0365 0xd043dac0dd0f69 0x21b612f872490d7)) (q (w 0x6bc0e9800d0399 0x214412b85ab031e 0x131c265844703fa 0x1252437c0410cda) (w 0x19bc2d58411036a 0x10433a848b10a2 0xb543d383428b57 0x47c07a806a8f4f))) (q (q (w 0x11140ad81f10236 0x1e9c13782750cde 0x15642b485d30b56 0x19cc176886f0b6e) (w 0xb6433282510cba 0x10433a84ab0cbe 0x14c2176c6630cee 0x13dc224847308ea)) (q (w 0x95c42882330cde 0x82410584c7088e 0x17442db85c503fa 0x198433582ed0e46) (w 0x10433a84ab0c6a 0x19c412f86790cee 0x199c27584ef09c2 0x40418a840b076e))))) (q (q (q (q (w 0x17fc1b783550082 0x19b413685dd0706 0x19b4434826c8417 0x1772080c20b0202) (w 0x19b413681010702 0xbb6179834e8417 0xede1dc80e50921 0x15ea23ac8050415)) (q (w 0x16cc1cb44918b62 0x156610982568a63 0x4540898085013d 0x131c20888408ad3) (w 0x97c15682530a62 0x191432f84ed0ce2 0x12ac331866505f6 0x7f40fb42538cea))) (q (q (w 0x3e4390808f0996 0x94402585cb0cba 0x197c08d811f0f46 0x12ac33384ed0992) (w 0x19ca264c3d50c36 0x1c842638447090a 0x14c6279866d0af6 0x16fc2d5c52b0069)) (q (w 0x81c3fa84cb0bca 0x31405f865d0f16 0x38c08d80a3106a 0xab4298839b01ba) (w 0xde42ff84c90ce2 0xb0c165861b04a6 0x198433583a907aa 0x198c10582b30c6a)))) (q (q (q (w 0x12ac23a83550cce 0x38e33b80410cea 0x95c0c781710365 0x1974129c76b0426) (w 0xd4a264c65f04a2 0x38c30c4531804e 0xc4c1a940e38416 0x12c0358005004e)) (q (w 0x201c41a811b023e 0xb8c12884c90cba 0x138c205865f05ca 0x104071867907a6) (w 0x1232071c20b04d2 0x16ce26384c9888e 0x20643b881fd0b69 0x131a2dac4ab1062))) (q (q (w 0x11e424684470e56 0xea42da45cb8956 0x19d433b820b0c32 0x18622dac3550082) (w 0x16d433c820b07a6 0xd32071c47501c6 0x19b440945b585e6 0xc1230cc2450bbb)) (q (w 0xb3c1fe43058f86 0x1e0c3a8833f072e 0x175c41887310ada 0x6600c82588c8b) (w 0x174426381670899 0xd3c05b85fe84b3 0x1e8e0d885e48e57 0x204e1fe87c385c2))))))) (q (q (q (q (q (q (w 0xd3a41ac2fb0c89 0x21a61798841816e 0xf661ec83db04d9 0x204a1edc8690ca9) (w 0x1772409c7310ea2 0x89c1ce41ab8356 0xb442aa8018844f 0xda41fa851705a6)) (q (w 0x16a420882268033 0xeb415683f50032 0xe721fac3350756 0xb6422f455590d6) (w 0x21a626f86708b53 0xd441a6808d0625 0x19e2437c27f10d7 0x8cc40f487189be))) (q (q (w 0x21c425584f910e7 0xdac2ff88310ee2 0x21d633886730cee 0xab41cd80dd0e8d) (w 0xd7c1b585ff10ea 0x204c33b87310afe 0x4a43d148758ce6 0x19c41fa865e90ef)) (q (w 0x16c42d184df09c6 0x175c41885610afe 0x19dc330866b0e62 0xd5443a83af0cf2) (w 0x92c40f43f58f26 0x1f0c20148798cf2 0x1d4443c85ff10ee 0xebc1d8861b0e62)))) (q (q (q (w 0xfd61fa867310ea 0x19c213fc27f087d 0x17fc1ed87c389ca 0xf6e33a835506d6) (w 0x21d614c82950919 0x19dc1fa83db0f25 0x21e6272867487b7 0x9b427a847d0cf1)) (q (w 0x11c433683150636 0x17fc1be884088fb 0xb6c182847d10ee 0xe6c1fe807f05be) (w 0xbcc3c187710ea2 0x195441887311036 0x19ac43c8671055a 0x21e223ec3350cc2))) (q (q (w 0xc6c2d9487b87ea 0xb6416f82db060a 0x1d441cd83fd00fe 0x20c439887210f06) (w 0x19c415686550bae 0x19ac19a847d10f6 0xf6c1fa86770cc2 0x5416b431b8ce6)) (q (w 0x52223ec2770686 0x16ce16b846b04ea 0x11f42898043008e 0xb6c2a6873f0b26) (w 0x1d441cd83fd05be 0x15b43c185a30ac2 0xab42eb88310e62 0xbf417a88790ce2))))) (q (q (q (q (w 0x19ac18d86650c8a 0xf6c1fa86350cc2 0x19d41d7884c8637 0x53218dc31b07ea) (w 0x13340b1801303ca 0x112414982d50866 0x19ac29a826105be 0x4e39085970cc2)) (q (w 0x13dc0a6c1fd0a29 0x159c18384ab1032 0x138433c83bd0026 0x20c43b8866708e2) (w 0x1ec18c87310ac2 0x175c2b6833f0686 0xad4168416384ea 0x17c00041e58572))) (q (q (w 0xb5416885e5008a 0x198424682d905d6 0x19b42d442618c6a 0x540004293885e) (w 0x5616a82d1008a 0x1ec00a82610525 0x9d43c98343067e 0x154c33086350cca)) (q (w 0x12ac26384470892 0x159c18384e10cf2 0x1ec0b181e50026 0x158419f83430632) (w 0x175c398856d0e42 0x19dc330866b04ea 0x1e4c332831b0cce 0x5627086668027)))) (q (q (q (w 0x462022c26f087d 0x128433a407b81da 0x986273867482c7 0x9662eb872104b1) (w 0x1ee051805b00f5 0x96628b859d04b1 0x9c41a1807b05a9 0x12ac30d825905be)) (q (w 0x138433c83bf077a 0x19dc330866b02c6 0x1e4c332831b0cce 0x15842eb856d0026) (w 0x138433c40138e62 0x199c00983bb00f7 0x90c2ee40138636 0x4c339416384ae))) (q (q (w 0x124c04083028027 0x90c0054081892a 0x95c0d781a904b3 0x19b440c81fd0fee) (w 0xc6c333867704c2 0x1ec33983bf0c36 0x16f2130c31b0cce 0x21cc27b42938192)) (q (w 0x19c4208801908ca 0xcd4330866b09d6 0x17fc25583bd06ce 0x204339866706d6) (w 0x1cc42d887710ac2 0x1cfc2b285d71062 0x198433583bd0956 0x1ec1b38369066a)))))) (q (q (q (q (q (w 0x199c009867704c2 0x199c27386750636 0x15242d340138636 0x4c40986728033) (w 0x13e42c383fe8103 0xdac40f85fe84c3 0x1dc425584f90466 0x1caa15ac6751062)) (q (w 0xad4186835506d6 0xc6c33387930026 0x52009c6770102 0x4e00986790636) (w 0x19ca040c4eb0ccd 0xa6422040138026 0x132421842b5888a 0xbae14183508573))) (q (q (w 0x1022140c28104d9 0x23c0fb43038536 0x11d41aa85ca860f 0x19a4105867705c6) (w 0x1f74205431b8026 0xe6411284f886cf 0x16c43c18771092e 0x8961d485d71062)) (q (w 0xef6336826906cd 0x1df21edc0130cd2 0x12721fac3a90792 0xb9c20384498546) (w 0x4c33483db0202 0x1dc41fa867309d6 0x12ac00986691062 0x40633b86790cea)))) (q (q (q (w 0xbec07182251019 0x19d425581010cce 0x19e400986690cee 0x1394080c65f0cca) (w 0x98c224840c844b 0x104132866d0fba 0x89400986690202 0xc6c33a41018ce6)) (q (w 0xc6e1de820a844b 0xf1433382fb0ca9 0x894338831b0752 0x199400986690416) (w 0x13b408042258cea 0xef627781008637 0xbec32a83a906cd 0xc6c33883bd0cce))) (q (q (w 0x19a4336822504ca 0x19d433286790026 0xc6e13a833e844b 0x4021dec275105d) (w 0x406339822509d2 0x36a112c2750685 0x42e12b80d90216 0x19b41edc7cd06cd)) (q (w 0xb9c171820a87eb 0xfd40804449880e 0x21aa1fac0130cd2 0x1d52232c265052a) (w 0x145607184c986ea 0x127228bc26510dd 0x1452229c26308a6 0x40410583f5078a))))) (q (q (q (q (w 0x40426480130cd2 0x40633980130cd2 0x38a1fac4650819 0x96a071c80d09c2) (w 0xd041a2835904ee 0x37406f811b0146 0x15b43c18399072e 0x19ac17d85d71062)) (q (w 0x37e14486770c6a 0x37c332837507e9 0xf5c1e3861b0cce 0x19b407183a90ebe) (w 0x19d400986690202 0x37e05182248027 0x4e08084dd0025 0x282071c1c503e9))) (q (q (w 0x20e06c80db0106 0x1792080c1270f45 0x16ec2ff80610252 0x199408d8747023a) (w 0x1f841a383a6838b 0x127442882690582 0x114421f8453091a 0xc941d3422584be)) (q (w 0xd5415488530fc2 0x1d4c3a8840305a2 0xb6422885d90e62 0xb41378767044a) (w 0x19b42288441087e 0x19cc12f86690026 0x1e2c05f86648513 0x594011806104ea)))) (q (q (q (w 0x15342d0811b023a 0xb7c330866b0776 0xb0617085e505b6 0x2bc33283610bfd) (w 0x8c030878b017e 0x206c192c11b023a 0x19e400984c30582 0xb842f285d70b2e)) (q (w 0xb843d186728583 0xe9c19384b28777 0xaa402487690e8e 0xb54169806b04ea) (w 0x474192805b0046 0x186c193c0ed0236 0xeec2008403077e 0x176439887530ea2))) (q (q (w 0x19a433382890cde 0xef2144c6790102 0x89408d866f0146 0x40430d80ed038a) (w 0x19b416c83fb0ce6 0x16c16a42258026 0x3b4137811d077b 0x404228861b087e)) (q (w 0x17641fac7530ce6 0x9d43d344c98026 0xc9e0768327038a 0xc9c30d81010ce5) (w 0x175c2ec856d0ea6 0xa2411284c90cde 0x20412f86690cce 0x10fc016815c844b))))))))) (q (q (q (q (q (q (q (q (w 0x7440e642898882 0x56c193c1fb03f2 0x9d433244c98186 0x52c016843506a2) (w 0x6dc32e80c303f6 0x1384112402d836a 0xb6421c42258cce 0xfd420044398cda)) (q (w 0x4c2ec87310ea2 0xfd61d480130872 0x197c30d802d108d 0x37407b876701da) (w 0x206c1608355005b 0x175c2cb86790802 0x1cc43a888310a7e 0x71406f811a8583))) (q (q (w 0x19cc080861b01da 0x9d41de40df87f6 0xd5401681c5023a 0x1d4416080df07fa) (w 0x15b42cb853f0ea6 0x175c41885d90e62 0x19e41fa866f0822 0x135a016c3a90ce2)) (q (w 0xb206fc1fd06aa 0x20412f822509c2 0xb633386690cea 0x12340b781ab05dd) (w 0xdec1b8826c8103 0x89622a827e8203 0x9fe21f829710a1 0x1c72160c32f0fc1)))) (q (q (q (w 0x1f821b8c3290586 0x12321bdc26508b2 0x5bc2ee43bd88f2 0x5ac0f8815c87eb) (w 0x7c61a884430052 0x83e25c820f09a9 0xfee132829f0fc1 0x103221cc4090059)) (q (w 0x10e41e2820b07f6 0x19b4009802d0cce 0x10e41e384088873 0x124a21cc02d0cce) (w 0x19ca23cc5d70b62 0xe04336840b0fba 0x19b41c383c50026 0xb400984390cce))) (q (q (w 0x12a44298672805b 0xbec217812d0926 0x19ac155854d0b26 0x175c41085b10cc2) (w 0xbec41a835d06ae 0xebc23186750026 0xd5e334802d0cf2 0x11ec1aec84f0bb9)) (q (w 0x12ec134808108da 0x114442987e109b2 0xbcc43344398cda 0x71406e80e90732) (w 0x16142bf861b0802 0xebc39187310b36 0x10e4339446d8cca 0x4c1ab86650a2e))))) (q (q (q (q (w 0xd121abc02d0722 0xbec13a83990f6a 0xb4398857f0ae2 0xc9420e44398cea) (w 0xbcc1cc80dd038a 0x19cc2f2837b0b9a 0x4c336846d05c2 0x199433a87310afe)) (q (w 0x19e41d7866f0872 0x13b432f8357005a 0x1122192c4df0cd2 0x15fc276865f0c9e) (w 0x19b41bd820b0e62 0x19d417d8013064a 0x9a41054357805a 0xd5c339437b84ca))) (q (q (w 0x1f8414c847486af 0xdec1c8886b0cda 0xc9400983570cca 0x1eaa14cc4df005a) (w 0x9e4139804708e6 0x1044218846b08d2 0x14bc33984510cde 0xc042bf85970b46)) (q (w 0x1cc42eb883105f2 0x18d4330866b0caa 0x19c415686750026 0xc96223802d075e) (w 0x13d423880810ce5 0x99413484a90976 0x17143f084d309b2 0xebc009866d0e46)))) (q (q (q (w 0x19a433c8325005a 0x114433940818532 0x21abc013064b 0x197c11381790602) (w 0xeb41d584e30aa6 0x11ac31a86610cd6 0x42da86548003 0x9d413c82730cca)) (q (w 0x19bc208843104de 0x165c2d885a306ae 0x1cc42eb88310afe 0xa6433882ad0cea) (w 0x111c0408669005a 0x19cc23f835c844f 0x10fc16c87ec8603 0xc041aec673091a))) (q (q (w 0x218a180c4d30972 0x13642548495036e 0x1044271865f09a6 0x15842d883010cde) (w 0x97c33a87310bae 0xb414c8671055a 0x20611380130102 0x4c33683250fc1)) (q (w 0x1992113c08106f6 0xc06137827510d6 0x1f7423484710572 0x20c433985970b46) (w 0x89c33784110bae 0xab433a83910cda 0xdec01682990ce2 0x19b442182278102)))))) (q (q (q (q (q (w 0xae600984550102 0xea42e4804505a1 0x1cc42b082fb0caa 0xab404082b90cea) (w 0xa6412f8671005a 0x9bc41c884a808b 0x199411281f10ebe 0x19b43988561008a)) (q (w 0xa6433882ad04be 0xae426c8227005a 0x9f2022c0130102 0xaec0c381650032) (w 0x10c4234846b0522 0x15842cb85a305a2 0xc0439885d71062 0x13cc022866f0822))) (q (q (w 0xab4040837b044e 0x130c33582990ce2 0x19d401683910026 0x11617c87c48033) (w 0x1264256807d04b5 0x107203ec0450926 0x19941bf85ff10ee 0x19d400988350ce6)) (q (w 0xb41d7801906aa 0xd720b2c8710103 0x83c0a985dd0902 0x64009866d0202) (w 0x15841ab80810cf2 0x9fc00c41018e62 0x54e0b2825f06ae 0x40422081690511)))) (q (q (q (w 0xd5c0b2825f02a6 0x40415688688203 0x19a40408679005a 0xebc1dd83fc8103) (w 0x1614334801906aa 0x19ca080c02d0e46 0x21c20a9c3ff10ee 0xbec18d41658202)) (q (w 0x16140a9866883e3 0x19941bf85ff0e46 0x19bc398857103e2 0x19d401683550102) (w 0x20a9c0130032 0x1044156827904e6 0xb7c00b8000841f 0x83c16882d7086a))) (q (q (w 0x1044080867902a6 0x168c0b28671055a 0x15842bf85970b62 0x19bc39885d71062) (w 0x19d401686690102 0x4b4256854a8003 0x7dc0da8499092e 0x28c05482710cba)) (q (w 0x16c40f88341067e 0x134439885d70ae2 0xacc1aa86610cd6 0xe242ff866d070e) (w 0x41bb866505f6 0xb433a80190026 0x29c138807c8103 0xd0419f83970732))))) (q (q (q (q (w 0x175c2b8857f0b62 0xef203ec2fb0e62 0x37408d41018fba 0x9c412d839d02a7) (w 0xcfc05180a5014e 0x15c42bf83b30682 0x9fc207873100fa 0x17fc1aa86350cd6)) (q (w 0xddc33282fb0712 0x19d400c80130002 0x1f62318081005a 0x21c2040c5db03e1) (w 0x1994040866f00fa 0x641aa800106ee 0x1f60098675005a 0x1cc42b8857f0aa9))) (q (q (w 0xbec03e8671055a 0xd5400083770cca 0x4c33a802d0032 0x6614e84528003) (w 0x15fc29780dd0389 0x19c41568731083a 0x19a4000833509ca 0x1394000402d86aa)) (q (w 0x10c2c985b280fb 0xb6c01d854d008e 0xff423e852f05be 0x15842b8857f0b46) (w 0x1c8c39888310b0a 0xbd403e8671055a 0xebc01686650c8a 0x123c31a86610cd6)))) (q (q (q (w 0x12841aa86690002 0x426e86790002 0x13d416c87c0805b 0xebc2c285c507fa) (w 0x214c2548723008f 0xb4009867308a2 0xa2c16840a78cd2 0xc5c03f830505be)) (q (w 0xab432a84730a5e 0x12a427a84e50ce2 0x17142b0857f09a6 0x198433587230e62) (w 0xb40098001091e 0xd5c0538669075e 0x195417985cc814f 0x19cc22c84e50ce2))) (q (q (w 0xebc01680130002 0x19e405386650cd2 0x5960d4883a814f 0xb4418b828b0609) (w 0x5bc0d541c587fa 0x1fc0e282e10bca 0xab432a84730a5e 0x13d4339807d0ce2)) (q (w 0x134c26c84a9096e 0x17142b0857f014e 0x19ac39187310b0a 0x4c000848f0cc2) (w 0x19a433c83af005a 0x10c00b87aa814f 0xbd417e82df05b6 0x19542bc852f05ae))))))) (q (q (q (q (q (q (w 0x15fc2b083af055a 0x10cc3e182750e62 0x175c337859704ea 0x1984335844706ae) (w 0x5e33480010c6a 0xb601684d30025 0x11c24683391071 0xebc2e284f508e2)) (q (w 0x19c415686550ce6 0x158401684a900fa 0x19a41d787230e62 0x128433c80a7002e) (w 0x11ec1fa40178002 0x137400b402d891a 0xb424e40178002 0x116426984d9096e))) (q (q (w 0xdec33686730fba 0x4020838504c6 0x2009c013002e 0xeda000c01309ba) (w 0x2fc3d04013846e 0xb625d84d6802f 0x1862023c58907fd 0x9941ef407d8492)) (q (w 0x6ae10a8256814f 0x1f420e2c21f04ad 0x3041a7420f857e 0xc3c1a740c1861e) (w 0x89e1218256844b 0x46a039c0730071 0xc841894273817a 0x10fc151872484f3)))) (q (q (q (w 0x9fe17d834084fb 0xcca144c2fb067d 0x8aa145c4ab05f6 0xf1420542918a42) (w 0xae63af840a8533 0x433142bb870a 0xb6e03e82568003 0xbe6246817309a2)) (q (w 0x11fc280883b04ad 0x143c33c82f905fb 0xbe633985110cee 0x20ec180c4b909ad) (w 0x5cc0d485dd05f2 0x144433b82fd091a 0xbe628786790ce6 0x20ec2ee84b909b5))) (q (q (w 0xc16246847f035e 0x1f42ee84b90a05 0x19b41b881af0352 0x59426c42fd85fa) (w 0x9b20b2c2fd0916 0x59417c42fd865e 0x19e433985110cee 0x197a0b2c6690a1e)) (q (w 0x102c12b864f0472 0xbec0f8856b0f06 0xd541c383770cca 0x21c33a866f0cda) (w 0x177441d845908a2 0x19cc286867708b6 0x199c0d4840d0002 0x433981650cc6))))) (q (q (q (q (w 0x97c2b785e2810f 0x40433286750ce2 0xe1c1bb8381096e 0x136426a8355070a) (w 0x6a40d7883b0bba 0x19b4043848d08e2 0x19cc0b286630cce 0x19e4000850d0cee)) (q (w 0x406339848b010f 0x19dc1c085d509a5 0x1f7408080010a1a 0x19b433c8673010e) (w 0x1032043c00102ca 0x1db42bc41018576 0x97c428866f03e2 0x199433184df0ce2))) (q (q (w 0xa8c15c41f18cea 0x13fc20542b98cda 0x59420682b9091a 0xae633980870002) (w 0xd541b7848b03e1 0x10433687dd05b2 0x1f741e7840905ce 0x19b404386730572)) (q (w 0x21e00081650cce 0x6a441d83010bb9 0x1ea0b2c30508b6 0x7c604380010a1e) (w 0xe1c1c083c506cd 0x19b428686730cee 0x40f8866900f6 0x59433c407b810e)))) (q (q (q (w 0x144428786770ce6 0x594206866882cb 0x1f720b2c07b0002 0x143c33486730faa) (w 0x21c000866d0cf2 0x21c270816500f6 0xefc2c583fe8003 0x21e19584be80f7)) (q (w 0x77c26a416589aa 0x7e405e81cc83e3 0x49c13042b983ea 0x12ac28e4261877e) (w 0x3941cc42bb8a0e 0x78c11d883a85f3 0xc16032865c8603 0x180218bc0e70c75))) (q (q (w 0x1a4c3b7836b016e 0x8dc27d431b87e6 0xc5e0748316864b 0xcce1ea83d104d9) (w 0x1a24006800b0c75 0xc841884339800e 0x20a40b0819a86af 0x1f2a1aec17d02c3)) (q (w 0x3ac08e43ab8652 0xce63448338875b 0x90c1d9c21704ad 0xeee0d1865c876f) (w 0x8603b81710041 0x1de12382430671 0xef608f802706a1 0x43c088819500b1)))))) (q (q (q (q (q (w 0x6402e838c87bf 0x86c19c40198652 0xb0426943f5842e 0x111c0a585248583) (w 0x1e6a218c43f088a 0x1a41f487bf0f02 0x2fc3eb443380ce 0x1f3c27585ae886b)) (q (w 0x10d407a87bf01ee 0xe9421983e90f36 0x5dc3d443e98f36 0x10cc1f4811c886b) (w 0x9e613c835087d3 0x4ca219c0c50c91 0x4bc0cd408b8116 0x5b40ae44398262))) (q (q (w 0x19a20aec43f088a 0x2fc2fe416d87d2 0xfa433144498c0e 0x7da0b6c16d07d6) (w 0x57c09f816b039a 0x6dc24b415f864e 0x114e3c8870287d3 0x7a222ac7ad092d)) (q (w 0xa8c1a841e9836e 0x1f1a22cc48d10ea 0x116e1a9834f004e 0x57e0af8025064d) (w 0x11a601280270889 0xc2e1858329069d 0x11b606180bd0e95 0x11d600180090195)))) (q (q (q (w 0x7e40fa80c30115 0x11f6228844088f7 0x11fe05780b30a81 0x122e37284ab0dd1) (w 0x14e0298055026d 0xb5202ac4110929 0x1040b6413784ea 0x124e075811a8083)) (q (w 0x141c1d887570735 0x1c2a744a18a12 0x1a256c7010016 0x1d6a25bc1a1033a) (w 0x12e6351800b000e 0x19c3a782510eb5 0x12fe034811e8977 0x3c43ba44db8166))) (q (q (w 0x140617d882289e7 0x12e228ac23b0bb9 0x67432e44b9801a 0x944290c3f50a3b) (w 0x4cc11845258426 0x136c08e819700ce 0x3cc2a845358eee 0x1ddc29a84db0a93)) (q (w 0x149431f8255034a 0x8c427481ca8a4b 0x149440f86728397 0x5ec098425584aa) (w 0xe8419183128a4b 0x55405c81fa8a6b 0xab417084a08173 0x19c034813c8943))))) (q (q (q (q (w 0x11e02384ca8a97 0x9ca142c2b50509 0x1b0a2a7c1fb011e 0xec4319455585c2) (w 0x3cc21c4565875e 0x15be149845a8acf 0x3e22bcc025023d 0x31c08f4587861a)) (q (w 0x116c0ab806a8b13 0x8340d385dc8b17 0x5ac22d81570b16 0x24404781fb0b12) (w 0x17ea0b5c0c70ef2 0x18222c5c63106d6 0x5aa2c9c6e706d6 0x19c20b5c0c710be))) (q (q (w 0xcc02944a18942 0x31c0b5811a8067 0x47c251856e82d7 0x5ac00281fb064e) (w 0x5ac0638579018e 0x12ee03484ba82d7 0x1a3a2b7c19d0671 0x5ac2bcc65d034a)) (q (w 0x694354459784a2 0x5ac33d883d0b37 0xab416845978b2e 0x16763dd811c85a3) (w 0xf5420582c70229 0x169e077879c8b47 0x1a40328067001d 0x47406285668b53)))) (q (q (q (w 0x159e2cb85a7023e 0x1a42d9c1a50aa1 0x169c2b385b580ce 0x7440e545678b2e) (w 0x90415d45bb8462 0x199c33a866906d6 0x7f433b85ff0cf2 0x1de2120c23304aa)) (q (w 0x18e063806100c6 0x19a22dec4e90625 0x199c331861b0942 0xc842de44a18bca) (w 0x47c013835306a2 0x16f627785a7018a 0x62c0e580f30f16 0x8ec10c82150b4e))) (q (q (w 0x72e2cb85671076 0x159431283bf0dd1 0xcf619e86c48b93 0x11e2848507008d) (w 0xaea2e5c4e30b2d 0x19e433b86750772 0x16f42cb42bb8c36 0x102440283e48b7b)) (q (w 0xd54120837b0bab 0x141c119823d0576 0x13a40e585cb03fa 0x159c2cb84ef0cce) (w 0x474063804d0b76 0x16f43c580f30236 0x1362cb85670b4e 0x50c11884ed0301)))))))) (q (q (q (q (q (q (q (w 0x141c145418183a2 0x20da0e5c3650a12 0xee417d81d18a12 0x1a4c34a869106ca) (w 0x19d2120c6010c3a 0x17fc33b86790396 0x199c27184e90482 0x60406e80f701d6)) (q (w 0x11d405186650432 0x7420c0c04d04aa 0x186c2ea83b906aa 0x19e41c880dd01d6) (w 0x19ca0e5c50706f6 0x5bc2ee82418352 0xd840e586688517 0x19e41dc80dd03a2))) (q (q (w 0xa2a0e5c0eb0c36 0x13bc33341818302 0x159e23980348517 0x138c33a82fb0395) (w 0x9542ff80a909d2 0x18dc333804d0cca 0x13a415d41cb8cba 0x8f411f867706ca)) (q (w 0x46c0c082330602 0x17fc026866503fa 0x60614581cb04aa 0x209a0e5c2390a29) (w 0x6bc339428b84ee 0x6060c082570396 0xea15dc23904ad 0x34a01dc2af0556)))) (q (q (q (w 0x3cc08e42ab82e2 0x8e40e08230855f 0x65c0ce81a1001a 0xc06077811c8383) (w 0x43408882cb00b1 0x4742da81808a2b 0x16ee034819a8b6b 0x16d408f8029045e)) (q (w 0x602117c18100d2 0x16d4079822f0b66 0xf92180c301045f 0x1e522d9c26304ca) (w 0x16cc40645b58b92 0x69437f81c08b7b 0x8bc07781810602 0xb94174826c8303))) (q (q (w 0x11bc272841a8383 0x135c151845c845f 0xab41cd430189aa 0x102419785d488bb) (w 0x5d415184608b97 0x115c220417589a2 0xf64126850289a3 0x176e10a81f4849b)) (q (w 0x166620885990bb1 0x18022f1c25501ad 0x15ba30cc69306ca 0x136410e856f8432) (w 0xbc231bc40d053e 0x15bc26b463f80ca 0x18dc136832f07c6 0xf8e34488050812))))) (q (q (q (q (w 0x77c0b9818f0671 0x165c26b84d904ae 0xf8c34283610d02 0x944111865d06aa) (w 0xe8425d811c87c7 0x1cf42d9834d017e 0xce412282f1052a 0x6940c781a300ee)) (q (w 0x103420482570342 0x1a043428597100a 0xf8c349861906d6 0x88c1aa865d0c02) (w 0x6640fc43a184a2 0x5ae063816b023e 0x10340d281a305e1 0x160a1f1c355100a))) (q (q (w 0x47225dc5fd06ca 0x7d42d983a30332 0x95c0e98243048a 0x85426c456f841a) (w 0x190c00684ba8b2f 0x63c2b784b70016 0xba2b7c26704ae 0x18de03480c302aa)) (q (w 0x1916133819d0019 0x1d2a327c19d0015 0x18dc322864f0976 0x5ac2cb856f041a) (w 0x99c14f82950542 0xd54206840907c6 0x11ea1f1c3a10446 0x12dc005800d025e)))) (q (q (q (w 0x135c12b81df031e 0x182a25dc2150f22 0x1bd22b7c35f06ca 0x15be2b7861506c2) (w 0x181a30ac16b0db1 0x5ac31bc6cd06d6 0xf8c25d856f0c2a 0x6841d0822306aa)) (q (w 0xf8e05e854e82d7 0x2014204829f05f9 0x24c0e642fd881a 0x1b62049c1d5093e) (w 0x7da0e6c56f0c6e 0x1cf2049c34f0126 0x19dc1b28665018e 0x1034136829f0b2e))) (q (q (w 0x19b41aa837b100a 0x2194063809283ab 0xd8433b866503c6 0x17fc0ea866906d6) (w 0x88c1aa83a102d6 0x5c42ee40938a0e 0x36412b818f03ba 0xd5432e80b50bc6)) (q (w 0xa9c01c416b84aa 0x77c2f180db0636 0xd54342833903ba 0x99405041d584aa) (w 0x77401c8085020e 0x2d42f180d90236 0x6740d184db03aa 0xd540b582570342)))))) (q (q (q (q (q (w 0x366049825504a2 0x68c0b5c2a10071 0x1034204810b0342 0x10320eac25509b6) (w 0x20143b5826d0542 0x754336865d06f6 0x944283835501b2 0xa6c3aa40938126)) (q (w 0x3bc3bc40d984c6 0x756063873901e6 0x78e0d381ad0671 0x6ca12ac7db0819) (w 0xeaa153c7dd0382 0xfc4400868106ea 0x18ea18dc16d0d12 0x10521d0c0af0166))) (q (q (w 0x24429a41938326 0x11b6063846c882b 0xe821fac21307e9 0x341a443a1816a) (w 0x127e28685428693 0x217213fc3ed04fd 0xa7423244bb8166 0x132600284c888cb)) (q (w 0xbf2040c3ef0101 0x1e4418042fd8852 0x9360a2824c8603 0x206229ac0030fe9) (w 0x143c13045438a1a 0x1086210844a84c3 0x1952144c3ed0511 0x1a8c25c444b87de)))) (q (q (q (w 0x14c601185308973 0x1452128c2510af1 0x24121809d01ce 0x1bc019806c813b) (w 0x8640f882568067 0x141c072850083e3 0xc3db45018126 0x1ea2a7c1210a2b)) (q (w 0x17e203dc5090a0e 0x18822bcc6c905c2 0x10322f1c5e105c2 0x2f40de4615870e) (w 0x191615e82b08c6f 0x19da327c0f104e5 0x19560fe8215099a 0x198e108820d0bb9))) (q (q (w 0x19be36482750e19 0x7e2143c28706a1 0x39c13946798046 0xc060ab83008d23) (w 0x199433383b10a01 0x140630d86690cea 0x118228fc5090a3d 0x3215ac441056a)) (q (w 0xc1c13944618c6e 0x3a408e4307817a 0x47a351c0670c6f 0x12ac13046cd80ca) (w 0x1c760498509046e 0x9a419182f1080d 0x17c037440784ca 0x1be331825680bf))))) (q (q (q (q (w 0x9140b484dd0571 0x88c12b825100fa 0x7dc23b866480fb 0x93c17c81d305f6) (w 0x198c11185090c36 0x13ac1f2472184a2 0x201c3ee8367093a 0x13540fb8477016a)) (q (w 0x95c0ef81d30486 0x88c283837b05b6 0x94433184470cda 0x19cc0d481af0bba) (w 0x14ac2b3867087cb 0x1ec33a858f09ca 0xfc2ff84c507fe 0xefc13081270e3a))) (q (q (w 0x19dc051855b016a 0x90c26a81f70c36 0x1e1c11981df03a6 0x142428382db04ae) (w 0x198433586350126 0x198c0d885e5088e 0x6a40d785dd04a2 0x1ee1f286690ce6)) (q (w 0xefc1d880150f0d 0x141c09383ff002b 0x6c42f280930a12 0xbec07281d087cb) (w 0x139427586750cce 0xd9c20683a90032 0x11dc05a86650fba 0x95c0e981f70146)))) (q (q (q (w 0xf94334837b05b6 0x19b411180930a0e 0x1614339813f04a2 0x63c03e824e83a3) (w 0x195203ec22304ae 0xf9612880930a0e 0x16dc1f281d100f9 0x128203dc61b00f6)) (q (w 0x137c270866701ca 0x19cc0d885e5024e 0x12820e8c61b0cd2 0x6c42f2812709ca) (w 0x19a4339866701ca 0x10ec26a43e58c36 0x31c1a9867703f2 0xf9433a85010e3a))) (q (q (w 0x199c072882305e6 0x94400a81270a0e 0x8dc28482610952 0x19a433981b10bca) (w 0x135200ac0930c36 0x19d438e867708a2 0x984254801509ce 0x17940498509046e)) (q (w 0x186c33486730362 0x540e88786802b 0x19d43908666802b 0x15dc00c84e509d6) (w 0x2d423b82db00f6 0xa9c20583a9081a 0x94412b81d303ee 0x50c336850706f6))))))) (q (q (q (q (w 0x88c00a807d027e 0x90433140158ce6 0x58a00ac251002a 0x19cc0d481af0cc6) (w 0x130200ac251002a 0x177400a825703a6 0x9440d48663035e 0x55409740158ce6)) (q (w 0x30c21c401988f6 0x7ca03dc11f017a 0x9cc006808f041a 0x95a047c0bd00fb) (w 0x5f403d4163848a 0x3421c407b832e 0x6840bec4b70016 0x342a341d1833a))) (q (q (w 0x6840ce84b70016 0x986106800c8483 0x1c005800d0b05 0x83410a82a78e06) (w 0x111216dc16f033a 0x19c3f34285850a 0xf96033811e86f7 0xa12066c0cd03e9)) (q (w 0x7d439c81bf04be 0x2c0cd820d00a2 0x55c00180670912 0x6410684b688ef) (w 0x12860d286ff0aa2 0x11dc250826108f5 0x6940ce81a10dfe 0xab4235426182ae)))) (q (q (q (w 0x54130825088d7 0x11de02681f684c3 0x154223dc5330029 0x4740348199011e) (w 0x6840ce825108f6 0x23e00a81a50dfe 0x66408b807d0aa1 0x1bfc0d0819d00d2)) (q (w 0x2f408f407d834a 0x694047807d0aa2 0x16ba05ec251002a 0x2f40aa819b00f6) (w 0x54128822300fa 0x541f2807b811e 0x131415b803480fb 0xee427c84fb0736))) (q (q (w 0x91418087170e2a 0x1dc412b823303be 0x15cc2b5852b0f06 0x1b5413a83430a3e) (w 0x28c05a80c70c26 0x1b8c317814b00fa 0x3d4074820d0336 0xfc033800b00a2)) (q (w 0x1b0c04780dd00f6 0x1ad437f86fd0e12 0x6740d085f50ca2 0x141c13081a3034a) (w 0x5412880930a12 0x2b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,517286693199637728055689100903967705489437),(10,516155),(11,14429692051),(12,828762948495360138),(16,7674741834561635860620),(22,1121515068766748853),(25,24846642980786600741054741791356623115785481601030),(26,3122240455364105195389349438561857214248787978),(29,2028466291749516073564784185065478),(32,133604085973087),(34,2332724719933924086383570313297926),(35,299616551934913580619765579808),(38,14429921343),(41,16616688715103144019930474951534026758),(42,13651113095330943262770),(46,623997044324487282064988283088),(47,82209907568648541297508359),(49,968374534997680271),(55,103366375358636),(57,900812294048522374),(59,851280396406726710),(64,316947410474810426097557692478),(65,65289816507438526236926088),(67,1135041812513890484),(69,98416425255046),(76,14631157855),(78,815246101091344528),(83,8265136760399987286172),(92,824256600088977543),(96,1094493471136735379),(102,101167352160422),(103,136354072559711),(108,1085492869622997145),(111,136905572950073),(113,1094477526137757862),(128,1139547610225058000),(133,995414277253963912),(150,194620672491619),(151,91819019944070),(152,94018043199622),(153,98416089710726),(154,124804368777350),(155,100949106390486919353589774),(156,92918531571846),(157,95117554827398),(158,99515601338502),(164,194621209362531),(166,499769),(169,1228827),(174,8523413684433464967302),(175,599232499111764944048062873743),(176,8486322025257252274310),(177,16980050101),(178,76171514204269013099806900),(181,941344690761965702),(182,1835103),(186,131957033476281),(190,8412526041763293757582),(191,837765199746654346),(192,12550848575),(193,1053944578930204810),(201,15906717905),(213,16711647415),(222,828762948898046099),(224,1026944424327389329),(226,16711647385),(228,837771247731761298),(229,103916399607976),(230,1117015867252736089),(232,125356406595726),(234,968376736503939206),(241,100067638911030),(242,12322848430735546228806),(244,93695994050526330485137446),(248,16712007861),(261,1013422079767593088),(263,1026942225639629000),(274,1094493471136465043),(275,12349513885),(278,38689094494809606832078874),(279,1062978720112394410),(288,1035953270701809766),(294,9335151509361906786461),(297,8855450565913735274640),(298,1026944424528707788),(300,8412566572510404124811),(301,2028466290842674116885172300431366),(303,16242262243),(313,12282183827),(316,73148055835491134084399250),(318,74962256293719262833090758),(319,12618090910408166268950),(320,8412683688093364576391),(322,1040455773099180166),(323,8486475169636828758150),(324,12618090910408166268998),(325,2028466291749516073565333873770506),(328,12802319643320634392602),(329,1040449725516931207),(332,123709756670157),(333,1026944424662892697),(338,977373487780929670),(339,1116991675178483832),(341,828755250437603476),(343,12550520971),(346,9150666051479267508390),(348,8929061902373466046630),(349,12550865077),(352,76171514204269013838307544),(360,100949253964441708053258310),(365,101717107925112),(373,1040450275608019079),(374,118761685434451),(380,104575551798932480008347677),(382,134705812611288),(384,75264635363083714307678375),(385,1026944424864219289),(386,100065290084406),(387,12349530259),(389,995413729444282515),(395,819741454247182390),(397,8154438261760695328822),(402,114852675792881974466011165),(403,8929061901822569136274),(409,1026944424931295389),(411,309521584070567438007828676663),(412,819754099772031030),(413,6789090952341408063631),(414,1135040155125456974),(420,1026919683100868776),(427,981904030141407378),(430,71032878224384719387189382),(435,1085492869623152852),(440,125359158403281),(445,14698274955),(451,1121521666642092236),(464,84122774093878),(469,8412728729038447386824),(470,12550643854),(473,12617949337),(475,12147990681),(477,12215001142),(478,118761685434503),(485,1139536064883155144),(486,1117027414004408500),(492,1139536064882999453),(493,1085492869623152855),(495,66498447057536491931697290),(496,1135030266232520860),(497,12282282131),(498,11745280139),(500,13651113095329265180727),(506,101716369547318),(509,76171514204266814009647305),(515,8855450584058294853776),(521,13872496542762679066649),(522,133055739748507),(524,15705358563),(525,16242229475),(526,4612122917624927993888),(527,2332704912893443004169322554933270),(528,2454431560583041301546289728946210),(536,38386042693122816755359914631568482326),(537,8265109701964690702432),(538,94906986144187786790887450),(540,788210208669253766),(548,5608490317826732245016),(549,38689574245281106435366974),(550,1621353597059530792),(551,9187514500331140169928),(553,15369437304),(554,1878064824006098994),(556,8892393611251523592342),(557,1035946125889290383),(558,104576031423286146071388186),(559,74962293209726508034818248),(560,8412544060559849750675),(562,1089990971021205705),(564,127008760782983),(565,13355924648408021327914),(566,100615448510550),(570,963870386017198219),(571,968374537145204799),(572,38689906390261073732845630),(574,1121528813870399654),(575,981868841540862042),(577,1080994218401956012),(578,76171219020335037466517712),(579,1135039063399170220),(580,129204361674891),(581,9298249004114326233178),(584,3039579),(585,12550643862),(590,9298244509318241714380),(591,14020088512500852293692),(598,8929034874177625145458),(601,8117522241875204046988),(604,837768498281513018),(605,10268844167),(606,1117027414004367540),(607,11745280135),(612,1089998115900416135),(616,1121523315976249510),(621,11745304711),(633,14698094739),(645,237503102304318),(649,14351864145614343323654),(650,981886983818403975),(651,8929264583050610270409),(652,15089887040847405711394),(653,13651153631026661179442),(654,12215230518),(656,101717040635958),(657,3547451),(658,842269349062525062),(660,3547409),(661,3547417),(662,3547421),(663,12765709902292852490266),(664,118211594018951),(665,11745312907),(666,7674746338161263214731),(667,3088695),(669,3547447),(670,3121467),(671,3416379),(672,981864992377716826),(673,37783396492988639521259576),(674,3187043),(675,1035908187906162790),(676,1080966725309186182),(677,99517547561103),(678,14942313105852063088706),(679,8043618171440029876359),(680,131951194357894),(681,15052993570294320398402),(682,131947905556497),(683,702641815480746012),(684,12617965721),(686,968367938263400582),(687,38689094571379048176926734),(688,3514703),(690,1134992874514653275),(692,66498742345067553988214924),(694,3449175),(695,1117015863091470423),(696,3514711),(700,1134986279256858705),(702,1080965077316993168),(703,3514715),(705,1116972981198831736),(707,601703846640862854327546560650),(708,14429905038),(709,9150287705671201398812),(710,38689094494810157191938074),(712,1053922586415644778),(713,9150566928848098377817),(715,136904768684215),(716,316947410622438425180156444710),(717,12483682362),(718,1053944579131490446),(719,2842959),(721,1013422628717961364),(722,3481963),(723,14429937811),(724,96217066496016),(725,4828247463051697865716831886419456869456289802),(726,128655344099466),(727,8633913992245169733770),(728,3449203),(729,1135028616763613340),(730,1135030266030686301),(733,96218677297287),(734,1135030815786868892),(736,5111781311226121239412233716990152),(737,94905288935628472513347613),(739,209465555796030),(740,1135026963334570077),(741,9298262518768009412764),(742,1035946675981140168),(744,38690090862203211029659704),(745,3383667),(746,9298172442927037055132),(747,230906032537662),(748,233105055793214),(749,136901480038566),(750,98967724851368),(753,702640713217220636),(766,684627416971264024),(778,1121521666642018508),(780,9150404799260976144438),(795,10537255051),(797,819735405792378934),(799,8855378519866314449039),(800,80273610948686),(801,963869287847886934),(802,119860794843274),(804,1008886590141939808),(805,125903880405126),(806,9187573055923462799573),(807,14698340499),(809,190773858123838),(811,16617114724944771795730637837180223498),(813,1135006073687965820),(823,1135033558256771143),(828,828762947891355783),(840,12282208403),(849,11745337483),(870,11745280145),(871,15369683039),(911,1117024664016846937),(913,227057741840446),(915,194072393007166),(916,38689205319405182097276960),(918,1026940026280878283),(919,1080983767806124125),(920,235304079048766),(921,38689094494807957900247062),(922,1204366),(923,10268819591),(924,118209782169742),(925,1135043461982617785),(926,118211527385238),(927,14315123807345938333762),(928,123709018415257),(929,14429659278),(930,14429667481),(932,84672663699510),(934,1134987380043858044),(935,819735406127923254),(936,3514721),(940,1134987379708313724),(941,837749804301860922),(942,123708816728209),(943,1139536065151606984),(944,1094495120471548102),(945,14631485535),(946,7822338331537795268742),(952,3416445),(953,1040456870933225647),(954,10336018579),(955,12550611091),(956,824241204979908742),(957,102814740168794),(959,18136064257745605194104854),(960,14698602643),(961,3416411),(962,2842967),(964,136905573990457),(966,8634085096041432768608),(967,136355549806721),(968,16711983288),(971,138554573168849),(972,1400971),(975,123709823754443),(978,316950433453554850310979813432),(981,2028448957264014187361744988487686),(982,3416435),(983,13688060629973029552184),(984,80273879416966),(985,14429569159),(986,221207),(988,13355827335),(990,94904919870141509616984090),(996,1035946125889290374),(999,118211594215559),(1000,1026942225639637192),(1001,8412710711340798976150),(1004,1103507267595632840),(1005,1026944424662982860),(1006,1085492869623087313),(1007,1026942225236984008),(1009,1026944424931451080),(1010,113643749955257344492765209),(1011,14698004619),(1012,616567892894588977933727752392),(1013,136903694680233),(1015,8486326530506415587462),(1016,15369715807),(1017,981864992377716831),(1020,8043730760880152952927),(1021,1116996073896181912),(1022,71032804635589902595661994),(1023,10335953035),(1024,119858982019126),(1025,119856968753176),(1026,15101264077),(1027,1117016417008984216),(1028,14362722399),(1029,963850593868234847),(1030,15101296841),(1031,139103322202313),(1032,16107880543),(1034,133056142303399),(1035,123709823754385),(1037,38689205319407381657403424),(1038,38689094629935189986885658),(1042,1121520016703504534),(1045,1228815),(1046,16980050077),(1048,228707009282110),(1049,316950432568012044583183843357),(1055,316949223531480426020239458329),(1056,118761685926041),(1057,1139536065151566024),(1058,118761685926023),(1060,10336018567),(1065,1121530463808970968),(1066,16617195862012337906097615151594356742),(1067,2028466291749552967052931537059858),(1068,38689205319407381120532512),(1069,15101239504),(1070,10067517575),(1072,1228939),(1078,614091408353126426117320278214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a03dc0bb03ed 0x1f6a023c36b077e 0x12ac382407d87aa 0x12b2047c7030e02) (w 0x342c187590956 0x23e04780070016 0x1c005800d0269 0x55c15a4093884e)) (q (w 0x946006812e817b 0x98638b84ab0e25 0xade31883b90dcd 0x1a0223dc4ab0d25) (w 0x25c02944a18c32 0x2560828103012a 0xd3c1a982970fa1 0x960128678812f))) (q (q (w 0x40e28685c7093d 0x1362082c1650b2d 0x87422b84d5010e 0x10240b8810a810f) (w 0x5c60db81ea82cb 0x103214bc40d02d9 0x1f6c1a6445786ee 0xa541cf86070c1a)) (q (w 0x18341e283c304da 0x18141f8880302da 0x200c1e287db052e 0xfc4303816d0c1a) (w 0x31422444b78c0a 0x342fe4449866a 0x1834003860d0016 0x2c00385908983)))) (q (q (q (w 0x4c2262c6fb001a 0x1902098c00d000e 0x1af4006800b000e 0x400a865e89ab) (w 0x147e0d285dc8a03 0x6bc12b82450492 0x87410c851e8ab7 0x1f7c422451f8ab6)) (q (w 0x147e0d4851e8ab7 0x15022b3c0a3069d 0x15ae2ab86490762 0x2c00680070c91) (w 0x155c093800e8aef 0x2c00680070b1f 0x49c09285de8b2f 0x7a600a81e88b8f))) (q (q (w 0x15da2f2c00b001d 0x3425645778dda 0xa5414e8760895b 0x163600a858c8bfb) (w 0xfa2195c32b0e75 0xbf426c43e985f6 0xe226cc38909ae 0x134a03ac2a100ea)) (q (w 0x1c1a216c42d0852 0xb541698275055a 0x102427e85ca8c1b 0xa46148839a89fb) (w 0x110622081730569 0x80610282010a31 0x472102c0e70ee9 0x11a414245cb80ca))))) (q (q (q (q (w 0x186607487fe88d3 0x7020a8c15109a1 0x1034268c40907a2 0x14e029806c8c37) (w 0x1b627d84670735 0x89a233c0290b5d 0x69436a44fb8432 0x19560e0840c8c6b)) (q (w 0xa9232fc0150e45 0x77406b80d3003e 0xec417c401f83ae 0x199e205816c8cc7) (w 0x702334c0150f79 0x19ae204840b0706 0x1632336c47501f1 0x137c0c9458d836e))) (q (q (w 0x95a0c9c40b0a06 0xda41fe46718432 0x10341ea838686d3 0x18d433246778816) (w 0x104620884988c6b 0x102215cc14f0571 0x102c1728665870e 0xb94174875e85cb)) (q (w 0xba43a046798202 0x4fc00f81f28d7b 0xebc373401f83a6 0xbec24b41f38e36) (w 0x15562aa85f4892f 0x1ae2376c27509a9 0xffc20183af05c2 0x4c600581308df7)))) (q (q (q (w 0x17b2256c7010959 0x1aca380c5f9075e 0x1ac612e86b10896 0x1796003800d0bc9) (w 0xda2359c03901b5 0x1141cc436985be 0xcc406a40458736 0xdc408747058652)) (q (w 0x1c00685568e3b 0x342a847218016 0x1262392c00b000e 0x1eaa24cc1b705f6) (w 0x62c098472b85ee 0x1d1e28787168e83 0x14021d9c2450765 0x1c2a0474b8302))) (q (q (w 0x1c923a9c00d0016 0x9d438447558dfe 0x18141b586c68eaf 0x1b7e36f87528ec3) (w 0xb842fb836b0bbd 0x1d4e1ff84010ec2 0x17822f2c5f10bc9 0x171e2e385fb0252)) (q (w 0xdae30b836b0e35 0x100c1ff83af0af1 0x1c5c1df862e8ec3 0x1d4c1d7836a8ecf) (w 0x185c1b086da8ed3 0x69c0d887548ed7 0x1d863b487608edb 0x5a40b980e30209)))))) (q (q (q (q (q (w 0xffa071c211027e 0x185a082c3f30e3e 0x1c040948609075e 0x5ce2a184ac82d3) (w 0x12b630981250c5d 0x4340898331013d 0x4362298348813f 0x1c0437485930df5)) (q (w 0xa9a198c7530ec2 0x9620b9c65b02e6 0x150c3894259848e 0x10a421f45938e2e) (w 0x164e2c98714887f 0x946005800704a1 0x1bee1db82470ea9 0x152058c0b10379))) (q (q (w 0x156389870f04c2 0x206a0dec6290e41 0xd7c36a46298ece 0xefc2f146298c52) (w 0x206c39485798af2 0xdac1df858a8e43 0x16142e387210ea6 0xd8436a436b8e46)) (q (w 0xd84311458b8c26 0x1e640bf45fb8bf6 0x188e03087e682ff 0x110a2c4c0630b11) (w 0x12c0354443894a 0x1c8602580f8894b 0x129608d84a5023d 0x7403a4753818e)))) (q (q (q (w 0x11de063847680eb 0x1db2224c0b70891 0x541144761835a 0x8ae00a822a8453) (w 0x9022e1c0150b85 0xfc409b42418df2 0xb461f782d0826f 0x2721f3c3e70cc5)) (q (w 0x4fc043409d8286 0x59610d8164810f 0xfea1b4c51106d1 0xc8420343fb84ce) (w 0x11e0928046880f 0x7a148c0150521 0x54116401f83ae 0x8b61f6860c83af))) (q (q (w 0x157a009c0150025 0x48c04a43ed87de 0x157e284874a812b 0x5c206cc26701b1) (w 0xfac1b44171802a 0xfae1f7845c86d3 0x1121fdc29d07f5 0x154384404587de)) (q (w 0x6440d940558e2a 0x3ac11e8691013e 0x6ce109820d0422 0x9e6298802704f1) (w 0x11762f481290c05 0x25a0b1c20d02c5 0x943bc4097882a 0x46c08f804b060e))))) (q (q (q (q (w 0x1864324460d818e 0x103442d838c8cc7 0x194a37cc80705e2 0x394319474b802a) (w 0xbec3a582f88c67 0xade37382b70d56 0x190c00a83650ba1 0x12e4260808f054e)) (q (w 0x18c415b871a854f 0x30c012811e856f 0x47402783a6804b 0xe34190813d01ea) (w 0xa6c206438d8812 0x10241c183668c87 0x3409785da8707 0x38c08680070016))) (q (q (w 0x8543c884c30472 0x9d43704007831e 0x38e1a1827f0017 0xf3620483cd0325) (w 0x6f2192c3c10649 0x23c32d84c1008e 0x1a6c1af869e808f 0x1b441b2860e811f)) (q (w 0x196e00a86a88bb7 0x8ee11c823b0ea9 0x15da0e5c1cb0a01 0x83416d8173008e) (w 0x6740d0825703fa 0x11e0e681a10476 0x6740d082390ea9 0x11c109825702e7)))) (q (q (q (w 0x6743aa40478ce6 0x95c106816f05b7 0x19cc023823d0d37 0x7f410682a6808f) (w 0x18a2153c19d0342 0x1c5432d86f30b8e 0x83412b46298346 0x2f421380930ee6)) (q (w 0x7a05ec19d0342 0x95c00fc24f016a 0x68c0ce86290426 0x109e1218754816b) (w 0x68405a82a704ae 0x1bec2ac4629833a 0x11c05a81a10c52 0x13bc2de40478ce6))) (q (q (w 0x2d602388070416 0x2d40d0823b0d35 0x72c0d68252816b 0x8ee1098257008e) (w 0x8ea129c1a10ea9 0x2d4109825702e6 0x17740d381b2816b 0x95c34d816f041a)) (q (w 0xe3205ac0b5047a 0xea4371880d0c9e 0x18bc354849f0026 0x14fc3c187130e2e) (w 0x93c39188310b8a 0x94119865b033a 0x11c28082a704ae 0x152c3f34047816a))))))) (q (q (q (q (q (q (w 0xadc32780250b06 0x93c02387190db2 0x14041538257033a 0xa9c12b8427016a) (w 0x2d4280819d0342 0x10340b580da808f 0x6740d1801e82d7 0x68437d821304ae)) (q (w 0x84c12b80b50a02 0x72c037401f808e 0x6a4023c1af034a 0x196a00fc01f00df) (w 0x1b8a05ac01f09d2 0x1c5c379841d09ce 0x5ce0e680b5003e 0x1bcc09481a30be9))) (q (q (w 0x13a428081730c26 0x101c1884173803e 0x4f4253811d01ea 0x940ef81bf0a96) (w 0x68c0ce824f060e 0x1404272841904ae 0x960b9801f09d2 0x61421084730649)) (q (w 0x1c9426684b1095e 0x7f410682110fca 0x17142db862f004a 0x1ad432880b50e46) (w 0x1aa438487170dfe 0x7c27484e50e1e 0x1b5438a861306ca 0x6840ce8426804b)))) (q (q (q (w 0x67439240b584ae 0x9405a820d0422 0x7c27485010dfe 0xd5c13286b2804b) (w 0x2e425384e70622 0x77c0df81dd0162 0x84c0d181a104ae 0x940d0819d0eaa)) (q (w 0x140427280bd0832 0x1402012c01f09d2 0x94058c4e9034a 0x101c189401f803e) (w 0x169c031845b01ee 0x31c379811f0236 0x19c0ea4025803e 0x70c0fc801902aa))) (q (q (w 0x660638477009a 0x1624075836b0049 0x31c00c85a70236 0x662748673003e) (w 0x19cc0ce814f0ea9 0x1ec05d81f90376 0x6600f80190426 0x7a012c19d04a5)) (q (w 0x94280401f8c1a 0x6600f820d0032 0x103200fc1b5094d 0x961ba85bd0bfa) (w 0x13c2026c13f0571 0x46c3a9858901e2 0x14c2031c4c9018e 0x1ee02580050b0e))))) (q (q (q (q (w 0xd4c21e832b094d 0xc3c1f180c1038e 0x47c025807b0ef2 0x7ea03dc0c70236) (w 0x56c14181750886 0x47c3bc853105d6 0x1834348811b01d2 0x2f400c40b5818e)) (q (w 0x2d403d40198ce6 0xd5417640b58c1a 0x6603780188173 0x62026c2110099) (w 0x2ee280806f89c6 0x1c5436a835f0de5 0x23e04786aa817b 0xfaa060c4dd0e25))) (q (q (w 0x58c16d414f81ca 0x6405d84dd009a 0x67c023404d80de 0xf32026c04d0176) (w 0xaba037c3d70496 0x18642a840bb80ce 0x3bc075855682e7 0x3c4236877882eb)) (q (w 0x35c15280d2830b 0x6ce2cf82d0833f 0x1b120dac3550acd 0xc8414341bb84ea) (w 0x10420dfc31304ca 0x6ec38541c385f6 0x1f220ddc27f0686 0x3d40c241bf837e)))) (q (q (q (w 0xbfc3954185866a 0x47c0348808838f 0x1ebc02a40c38186 0x1ce20eac50504c2) (w 0x554034832701ee 0x1ce20aac0c9000a 0xc9c0af87cf074a 0x30c0aa80c9000a)) (q (w 0x11120aac4e709de 0xa4c141830d04be 0x13ac061815502b6 0xd44184828082ab) (w 0x56e0b687db108a 0x57e06180c9023d 0x56c13184bf0081 0x9e2020c0c30192))) (q (q (w 0x1040af81f9800a 0x1fc406180c902aa 0xfbc361404182aa 0xfbc2f640c38dc6) (w 0xcf41f7848a8193 0x57e25a87e882ab 0x84627380c70ec5 0x1de425183e50fdd)) (q (w 0x1d8c10887c9061e 0x1b1a108c04109ce 0x46a109c6d907e2 0x202a0c2c0c7030a) (w 0x8ee020864f0fce 0x202c11d80671011 0x614020823b8c9e 0xfec17841858082)))))) (q (q (q (q (q (w 0x6fc048827284c3 0x6143b180c70f92 0x17020dfc0410422 0x1232108c49d0852) (w 0x1a72139c4290856 0x1b2213cc69907de 0x1162140c6e907de 0xa1e0b6875f09fe)) (q (w 0x1d8a13ec43f04f9 0x21b211dc0410476 0x17aa149c30d068e 0x62c0bf40c98192) (w 0x2054031846f02ff 0x1de41f185a702ae 0x83c3af82c906a6 0xdd43ed84150096))) (q (q (w 0x5b4206811b023e 0x61406387f10082 0x18e33381bf0476 0x1d7c3bc85a70169) (w 0x47c1bb83750096 0x5b4031840d0236 0x61406387f10082 0x2d633381bf0476)) (q (w 0x47c048804b0fe5 0xfbc312418b8236 0x9cc1ed420f8c42 0xa9605a816d0476) (w 0xd44251843b03f5 0xf5403d41fb869e 0x1740fd87db0c1a 0x18c27284e9090a)))) (q (q (q (w 0x8ec06382a5050e 0x2d40df816d04e6 0x55c1f187f280bb 0x46c08f87530096) (w 0x1040b6836f0382 0x1fc40df80c700ba 0x106020818a80c7 0x102203dc40902d9)) (q (w 0x6140b6876300c6 0x31c02087d280c7 0x18c0c287f10ec6 0x1c0c136404180ba) (w 0x12da02ec37706ea 0xd5414d84cb040e 0x5c2031c16d0a0a 0x14143d240b58a6e))) (q (q (w 0x616062885c82af 0x62e020831b0cfd 0x10c410886ff0755 0x97c08d80a30696) (w 0x142428284e70746 0x12dc10383c706aa 0xdbc1e2805d06f2 0xba02ec4eb02da)) (q (w 0x3140fc82830f9e 0x5741a584a4805f 0x6c40d2803d005e 0x1f6c164804108be) (w 0x13e4119825702de 0xd5426585b90ee2 0xea41bc84b7040e 0x1fc43af81550502))))) (q (q (q (q (w 0x14140c5805d019e 0xc4c061816d0cce 0xdbc12f84f10b4e 0x1740b687f10ebe) (w 0xd2017c6670316 0x13e421182370d2e 0x1dc42df852b02ae 0xf628284cd0b72)) (q (w 0x142428286b10d5d 0xf4212803482af 0x129405181ed0256 0x14ac2848003007e) (w 0x141426685bf0a76 0x2fc2524035840e 0x31408d403d800a 0xd401e80f90fe6))) (q (q (w 0x6940d884470192 0x12dc1d48355091a 0xb24159818b06f2 0x1fc43ed83d5041e) (w 0x13a40ab80c302da 0xa0406783a9005e 0x1740b687f10ebe 0x9e2017c6670316)) (q (w 0x16e43b884f9046e 0x139427681550996 0xea41aa8505005e 0xde425b80cf040e) (w 0xf54107875f0502 0x1740b687f10fb6 0xbe14b86670316 0x1d8c01ac7e30815)))) (q (q (q (w 0xbe0b6802f0d9e 0x1b2201ac6cf0069 0xd94302403d87e2 0x32605f822480bb) (w 0x4ae09781390569 0x55e36283ef0dc9 0x1d8c0aec3750819 0x56a0dfc16d005e)) (q (w 0x56e1338263018a 0x576017815d02d9 0x1b1201ec03d0db5 0x62a0e0c6d707e2) (w 0x18e133826300c6 0x20420c5c4e7037d 0x1dc427a8471091a 0x70425580630b72))) (q (q (w 0x203415183a90316 0xbc0b68505052e 0x203c0ae803d0426 0xbe0df802f02da) (w 0x10434083f10cfd 0x18141f8860680c7 0x135c0e484a682bb 0x1d8a0c5c4b50612)) (q (w 0xbc0b6840d06ee 0xe141bb8034837f 0x6fc0b6802f081a 0x10f400f877e805f) (w 0x9e40cd82370296 0x374079805109e2 0x104400853300ce 0xccc107875f0502)))))))) (q (q (q (q (q (q (q (w 0x28c1a685cd065e 0xc8c3e980bf0fe6 0x10143b1855b04da 0xbc16187f102da) (w 0x18dc012401f8132 0x1fcc04c806709ba 0x7c232815b0192 0xbc0b684050ec6)) (q (w 0x134c24d834c803f 0x5b2012c29f052a 0xd63f8876307b6 0x30a028c3790811) (w 0x5b200fc01f006a 0x3143f9403580a2 0x113a04cc763017e 0x30e1bb864d0612))) (q (q (w 0x129a0adc3770811 0x15220dfc323065e 0x32c08f41c981de 0x1f8c1ed40cb8e6a) (w 0x7b6017816d05ce 0xd320fdc0c50779 0x10143f1839f052a 0x1542108c02f02da)) (q (w 0x9f41d3828301ea 0x184c10381d50526 0x20341aa836f0e5a 0x6dc108807b006a) (w 0x1a3c38a87130d52 0xbc02084ef03da 0x5b4273825f0f02 0x6941054035803e)))) (q (q (q (w 0xd4133826b0dfe 0x7c270816d0a0a 0x1f8c2fe83fa806b 0xddc216802f078e) (w 0xddc00f840902da 0x204201ac16d006a 0xd41e186cf0fba 0x756017801f02da)) (q (w 0x1a620f6c6ff04d9 0x13bc31a83f1066e 0x102414d815d040e 0xb8c1098063007a) (w 0x1b3c0b684e70382 0xd400f81d5005e 0xd4408801f09c2 0xe041b38810803f))) (q (q (w 0x1b3c0b6801f0812 0x139400fc1d5006a 0x5c43da8668806b 0x127c2e7853b0a46) (w 0x83c01a823702ae 0x10440082810752 0xccc01a8464807b 0x33c13c8207007a)) (q (w 0x1043b187f11002 0x7a01ec02f02da 0x12dc01e806389d6 0x14fc06e8228807b) (w 0x7ac0308539023a 0x214c051809905e2 0xc8c11b844f0fa6 0xccc1368789041e))))) (q (q (q (q (w 0xb0423281b705fa 0x200413c803502ae 0x142414087630fe2 0xb0c0b684050082) (w 0x7c01e84eb005e 0x1ff406e8434807b 0x1254051840f0236 0x14ec29185d302e2)) (q (w 0xdbc26585bf0b6e 0x5540db807b06aa 0x33c103803502ae 0x7c017816d0a0a) (w 0x1fc43b18803007a 0x56c13c80411002 0x18c01e816d0ec6 0x1fe2017c01f09da))) (q (q (w 0xd41bc884103f2 0x2dc08d811f0096 0x13ac017816d0ec6 0x7e00f84df003e) (w 0x175407c80bf0615 0x9e0138764805f 0x4e409e822104ad 0x47c3a180c7018a)) (q (w 0x1cf40138350806b 0x39c0848035022e 0x9e161802f07a2 0x1a6435381b307d5) (w 0x69400040358d3a 0x1c5a01ec01f002a 0x68c00040418a1a 0xd400a803d05e2)))) (q (q (q (w 0x1754191834d04de 0xea401380e90b66 0x37427484e509ba 0x7c20682c305b2) (w 0x10dc063818a804f 0x134c00487d3069a 0xbc19180c302be 0x94199826d09fa)) (q (w 0x10341618027085a 0x6fa012c4e909ba 0x2fc062808b026a 0x9426e811b0baa) (w 0x4ec3ee8754804f 0x3143258139027a 0xf44206811b017e 0x1ba2013c025004e))) (q (q (w 0x194c1f5402f8c66 0xf62998500806b 0x7c2748025004e 0x9e2868714804b) (w 0xf2030c01f0161 0xf600f864901d2 0x143c42c81730aa9 0x13a406481fb007a)) (q (w 0xf841d4801f002a 0x4a4309406389ba 0x186408d85f5016e 0x7ec01e855101d2) (w 0xf8403184e90192 0x1d3431b403d89ba 0x137406481fb0eb2 0x941f08061007a)))))) (q (q (q (q (q (w 0x184354402589ba 0x962748025007b 0x14cc05f80c50aad 0x18e06e80e50236) (w 0xa4203dc01f0ca5 0xab400f80e5046e 0x9c00a807a8117 0x140403183ea80f7)) (q (w 0x18e00f807b0dc6 0x1c6c01780410069 0x7c00a80630dd2 0x7b2017c6c30e1e) (w 0xddc1ba802f07aa 0x18437983290752 0x9427484e509ba 0xd61db8760805f))) (q (q (w 0xe3c27d81ad0ea9 0xfcc2aa81a7006a 0xff400a8726806b 0x1d1c00f8355006a) (w 0x98c1f083a900c2 0x137401783f307ba 0xf2012c0250652 0xf72012c02509d2)) (q (w 0x179a017c26304ca 0x7c02340358362 0x11e174840c807b 0x1faa030c01f0cbd) (w 0x10438d4063843a 0x1ee00f88588083 0x1d7a04cc263014d 0x9c02040a786ea)))) (q (q (q (w 0x10600f8500804f 0x1c3a058c0eb0e89 0x30e00f82d7055a 0x1bca000c01f0001) (w 0x7c39140c78e8e 0x33e00f881c8193 0x145a08bc52d0129 0x127a09dc33300fa)) (q (w 0xcfa09ec2290a7a 0x7c2014155803e 0x56e00f83fe82af 0xe620aec01f0735) (w 0x7c1cb415f803e 0x5ce00f840082db 0xd0a0c5c01f07f9 0x7c1a241b3803e))) (q (q (w 0x70600f8340837f 0xb4a0eac01f0739 0x7c16a41eb803e 0x82e00f82d683db) (w 0x150a107c01f1035 0x7c3994211803e 0x88600f883e8427 0x142a112c01f0ba1)) (q (w 0x7c2eb4229803e 0x99e00f88308477 0x1762135c01f0e61 0x7c0eb4273803e) (w 0x4e00f801283af 0x1ca20f2c01f03c9 0x7c17c4279803e 0xa0600f859884fb))))) (q (q (q (q (w 0x40a141c01f08f1 0x7c0364103803e 0x41600f810480db 0x164a143c01f0b19) (w 0x7c0714291803e 0xa4e00f833081c7 0x20ca0e5c01f0395 0x7c0264297803e)) (q (w 0x6600f8018809b 0x19d200fc01f0375 0x86401641bb834a 0xa7e2b881b2805b) (w 0x141c151c1a50001 0xa9e02d8136854b 0x8b6156822d0da5 0x87610e82190ea9))) (q (q (w 0x20fcc02303f1 0xf1c23242af8d9a 0x4ee1e4813a856b 0x1fe18c807f0f55) (w 0xd7c13587510315 0x6ec38942b78a22 0xae62cf81ea8377 0xbec06742c183aa)) (q (w 0xb5617d81d485a7 0x1aa216bc7e30811 0x66c00042db836e 0xb9e2bf83ea85c7) (w 0x61e0c481870455 0x5b20c4c3d30815 0x11c42142eb8752 0x28605080d485f3)))) (q (q (q (w 0x57a17ec0430a25 0x16c2d742ff85f6 0xc2e17d81be860f 0x7aa186c571037d) (w 0x1154133422d845a 0x540d18000861f 0x36419983828623 0xc6e1d7815a8633)) (q (w 0x282190c0710e39 0x1d7a050c265053a 0x9aa132c66b0d7a 0xebc03d429d8ac2) (w 0xbec15681d48647 0xc96341867f0d1a 0xc9e00a81810cf5 0xcae12b816f0e81))) (q (q (w 0xcbe28783bf00f5 0x9d414fc29f04d5 0xcde03487b28663 0x1b542bd856d0365) (w 0x9c371837702ba 0xea437f875f0fc6 0x19dc013433d86aa 0xcfe20586ff07ae)) (q (w 0xf1c3f18385004d 0x29c01343418dfe 0x19ca1a1c6ff06ee 0xd0c2064345833a) (w 0x68433943438816 0xd161a28754868f 0x16ac2c04347868e 0x1c3c04583eb02f2))))))) (q (q (q (q (q (q (w 0x1ad420f871309ca 0x2a407286fd0ca2 0x160413b81168117 0x1ad415683eb067a) (w 0x1b8c1d486fd0ca2 0x9dc0d941178682 0x15ec296856d012a 0x139438940958b02)) (q (w 0x1c3c04a815f05f6 0x17d40458203022e 0x194435a81a30d86 0xe141aa83a90dfa) (w 0x39437f83870566 0x184c05483410dc6 0xd0c36a86730712 0x8cc37f81010e2e))) (q (q (w 0x86412b82390d52 0x18bc206840b068e 0x14d42be408b867e 0x7dc0148301025e) (w 0x22c347846103ea 0x86412b81df03a6 0xb2c1a3813f0286 0x1bfc1c48387070a)) (q (w 0xd1a045c40d0816 0x107c060409582c6 0x9c27186a901ca 0x1a3c0548715040e) (w 0xf4c14d80950c26 0x18bc371808b004e 0x103419f83a90682 0x1bfc1a186d50816)))) (q (q (q (w 0x57a045c6f305b2 0x9c00c409585da 0x3062af80008033 0x6aa08bc1b703ad) (w 0x13c3224007800e 0x1afc0e186b6809f 0x4be35c86c50d82 0x177a0a1c78d0ddd)) (q (w 0x1d7433241d386c2 0x9d418541d78666 0xbb62c586f283ef 0x125a185c5550de5) (w 0x10b432a433d8956 0xd0605481b2867f 0x8fc003434386c2 0x83406640078356))) (q (q (w 0x8361af815a819b 0xc6a0bac0f302e9 0xa84050423f8a1e 0xa5e28782968143) (w 0x71a03fc25d00fd 0x87401341c784ba 0xd1e076811a8637 0x189a1a5c3b70655)) (q (w 0x2c365434d81ca 0x572005c22d03da 0x12404f422d8572 0xf60d4803c813f) (w 0x6601e84e30031 0x6415cc1a10081 0xdae0ce804086af 0x9c0b183570eaa))))) (q (q (q (q (w 0x6601e8019009a 0x114c086825103e9 0x13600c82150986 0x3340ef83010395) (w 0x6ac10a818f009a 0x6400382b90032 0x1dac19785fa800f 0xf4003401984f2)) (q (w 0x9e42bc820e800f 0x8bc275804e807b 0x1dac1d78608809b 0xcd40ab817306c2) (w 0x3361038224809f 0x43635c83af0d91 0xb8a0abc7570d85 0xdc04141638296))) (q (q (w 0x20e2e58000806f 0x5ce059801d023d 0x6ae33b82e903ad 0x1d7412a87db09a1) (w 0xa6c01b875e8397 0xf5c09f81410436 0x7aa01bc3d3079e 0x92c3fd41d7855a)) (q (w 0x70c38441f5800e 0x1b5438986e30e1e 0x8960038180842b 0xbec13f878504f9) (w 0xae610c82ba84fb 0xaee1848373069d 0x1802171c0690001 0xada174c007038a)))) (q (q (q (w 0x4a413c4301875e 0xcf42fc430985c2 0xb5a197c5ed0bee 0x89430f42d78d7a) (w 0x3743a2433d802a 0x1124094800e86af 0x11f2007c0bf018a 0x321b9c2510126)) (q (w 0xa121c6c243048e 0x66c015817b0aba 0x1c2af402b888a 0x1a4059854e82f7) (w 0x5ec00a859a871f 0xc402f417b844a 0x17e28783228063 0x8c2112c1590b75))) (q (q (w 0xcaa118c23d0696 0xe240b2423d8ce2 0x3643f183828647 0x75e02d81d681b3) (w 0x472195c3650681 0x3f424f409f813e 0x139c0dd40fd81fe 0xd060d285fe81ff)) (q (w 0x184a1a5c2370205 0x13a40dd43418682 0xe5e27281ba8707 0x1f8a14ec29d05a1) (w 0xbc2168c0250bfa 0x9861618261056a 0x40c1438395061d 0x17fa15ac4ab036e)))))) (q (q (q (q (q (w 0x1c06043958346 0x184c054868e8733 0x18241b286e68737 0xe760d981bf05f6) (w 0x47423a802300d5 0x1a3a011c0070236 0x13740dd439f800e 0x1c3c15686e2874b)) (q (w 0x5040a287548757 0x3e408e4141828e 0x6943c741458e6a 0x1b0a0a3c5070002) (w 0x25c31a43bd855a 0x5c405180a90236 0xef40ae85810a76 0xf4c1eb862f01ca))) (q (q (w 0x7f40ed81930752 0x184c0a0839f04ae 0x6740d087550766 0x1c3c27186a9028e) (w 0x1b8c26e81bb09be 0x141c00081a509c2 0xddc13f8634812f 0x674000414786aa)) (q (w 0x87412b43bd8a0e 0x25e04b851f077a 0x141c00081a504a5 0x25e04b82450492) (w 0x141c00081a5004d 0x136c0b54027812e 0x1d541c481c503ba 0x6840ce81a3018e)))) (q (q (q (w 0x141c000821f034a 0x9a0b5c027012e 0x71612b81df09ae 0x40d287470115) (w 0xca045c0970a0e 0x97432c85290062 0x7ac16083b90ac6 0xce0918097045a)) (q (w 0x105c29186690375 0x1e5c3fe8573045e 0xea41c9840b0382 0xe041aa8141073e) (w 0x25c06383770c6a 0xe5a0efc2a9004e 0xcc1d581df04fa 0xd5437e839101ca))) (q (q (w 0x31c1bb86350152 0xce04b839f004e 0x46c15e808d074d 0x1b8c3f180f10816) (w 0x1b0c03c808b0066 0x68c2fa805b0a96 0x8cc113862f039e 0xe1c12b82390d52)) (q (w 0xc6c0e283850282 0x31c0d0819d0eaa 0x25c2838001034a 0xa40cd4033804e) (w 0xddc019811f0196 0x184c3aa831b038a 0x6940d0819d018e 0x25c2838001000e))))) (q (q (q (q (w 0x1d02014c16b004e 0x63418d81a1038a 0x50401485070002 0x9c0a0823d012e) (w 0x512019c2a50052 0x90c11c811f08ea 0xcc0638389000e 0x16b2045c097004e)) (q (w 0x95c04584eb06f6 0xa40d08131032e 0xddc0a0819d0636 0x6940138033018e) (w 0xce04b85070002 0x4c401982390479 0x6940d0819d0282 0x141c00080270052))) (q (q (w 0xa60d28714804f 0xde416b80250cd5 0x22e013826a8067 0x2360c8818f0ad1) (w 0x6ea04bc85703d5 0x123c25e40c7894e 0x506247825e8263 0x56a0b5c48f0625)) (q (w 0x9c263415b804e 0x71601384f6831b 0x106a0c5c0270315 0x9c10741cf891e) (w 0x7ae013821283bf 0x322107c0270441 0x9c11440c9804e 0x876013823a8427)))) (q (q (q (w 0x9ca110c02704cd 0x9c2254227804e 0x4e01380128453 0x202116c48f08c9) (w 0x9c0304081804e 0x8e6013827880c3 0xa0211dc48f0829 0x9c141423d804e)) (q (w 0x1ee013807a8493 0xfb2043c48f010d 0x9c0364253804e 0x416013810480db) (w 0xa4212ec027050d 0x9c149425f891e 0x156247805484cf 0x7e200fc48f003d))) (q (q (w 0x123c03741f9891e 0x9601281ba80df 0xb4a067c027019d 0x9c08b426b804e) (w 0x9ce0138330822f 0xa7a106c0270419 0x9c0274279804e 0x4be247812e809f)) (q (w 0xf200cc0270031 0x9c187403d804e 0x856247821484fb 0x6ea066c0270199) (w 0x9c18442818576 0x4ee247813a8507 0x6ea143c0270539 0x123c130429185a2))))))))) (q (q (q (q (q (q (q (q (w 0x9e01382b484c3 0x5aa019c0330375 0x169c2a8416b880e 0x69419b811d00ce) (w 0xee4173808a8377 0x138c3ac429382f6 0x1dec0ba80dd0526 0x3cc32084ed0b22)) (q (w 0x6ee0dd80ef066e 0xee411b806d0455 0x19c1ae406d81ca 0x4c30e429d8006) (w 0xa7e07a80e90d06 0xa9636e835f0dcd 0x932154c4e10dc5 0x93619c861d0902))) (q (q (w 0x187a15ac1850cc5 0x171c1ca81250622 0x178c14342bb89c6 0xcf400086cd0c42) (w 0x34a15ec4e10c4a 0x6842cb8039042e 0x17a400a8001033a 0x102160c4e30be2)) (q (w 0xaf409382c10d9a 0x12c27080f9010a 0xdf4137811b09c6 0x3e4048834f06a6) (w 0x2dc08d81f90096 0x13841d284e30e86 0x9ac31a40418576 0xe9430e83b10082)))) (q (q (q (w 0x19ec00a84e10d06 0xdac1fa401589c6 0xd4347404189c6 0x180415dc129006b) (w 0x5412582570082 0xc5c0c285e6802b 0x1a1419380990506 0x26609281de8083)) (q (w 0x180402080ed0c3a 0xc9c1ba837d0d0a 0x1802020c3550752 0x40c349837f0132) (w 0x187433d8685046e 0x3b407b87e30d2a 0xd541d486890796 0xd60938034857b))) (q (q (w 0xea434282c183be 0x40a168c61d06aa 0x1a4c34a8211029a 0xc9c1bb83d305a7) (w 0x11216bc3550752 0x22c2bf875106d2 0x8414185e6808b 0xdfc300835303f2)) (q (w 0xc5c00880450d26 0x1a0c16b868505a2 0x1a1c13682cb057a 0x19fc06e83270c72) (w 0x1a241b883550752 0x10411d834f0652 0x8611d867f069e 0x18d413583a30d05))))) (q (q (q (q (w 0xea406e83270042 0xd5419382c08043 0x29c14d866c8083 0x10434283c707a6) (w 0x1a2430e80210112 0x19ec1a586950752 0xc9c1d486930c3a 0x116072826a8083)) (q (w 0x77c09287490c01 0xd2c34a80a70d0a 0xea434486930082 0x1874193833506aa) (w 0x26434240418cf6 0x1041bf83770c02 0x187419383550752 0x26609282968083))) (q (q (w 0xc9c14dc1bb0001 0x1a3a020c041057b 0x1041b782c186ce 0x138434140418d12) (w 0x77c34a82cb8762 0x49419383550132 0xb4630e80410d0a 0x56a16bc3bf0695)) (q (w 0xb5c34a82cb006a 0xdfc34980610b0a 0x10434282d10c02 0x18741aa82bd0cf6) (w 0x188c31d4041864e 0x18042f384bb09e6 0xb2e09282bd824e 0x19fa168c2710cfd)))) (q (q (q (w 0x137c19242e790aa 0x15fc271867b01ca 0xc9c30e86830116 0x39627080410c6a) (w 0x1a241c383c50f3d 0x4416881c68613 0x3c4115863b02f2 0x1a1c1d380dd053e)) (q (w 0x8dc34682f30c72 0x13bc184861d0cf6 0xe1c15983c509d6 0x15fc06485c50d12) (w 0x1a0c0e082130a46 0x9e4045857104fe 0x39434a832706aa 0xa5a008c0410c6a))) (q (q (w 0x443428099057a 0x18741aa827f0d06 0x39434a808b0ae2 0x4619380410c6a) (w 0x12c07882e30c75 0x9aa04cc11f0236 0x26434183b902a6 0x1a5430e80110146)) (q (w 0xc9c020863501ca 0xee404c86828023 0x187412b8233093e 0x84406481fd0b8a) (w 0x39434a80110d26 0x2660518355064e 0xee434180d90d1d 0x1a0a06cc689093e)))))) (q (q (q (q (q (w 0x3f4135867b09de 0xd5414b83bf05ae 0x1a5406485c50c3a 0x10431a832701ca) (w 0x19ea07ec0110d26 0x3620a9c23709de 0x1a0c0a980c90b8a 0x22c2b8809904fe)) (q (w 0x1a1430e80410c6a 0x39434a869301fa 0x3660088355064e 0x61c13d80e100fd) (w 0x18041048519089a 0x153433d85a101b2 0x7141e084ef0aa6 0x18e43438153093e))) (q (q (w 0x148c2e2861d0cfa 0x1a0c10881670426 0x63413c828d04fe 0x11ec06485b70d26) (w 0x2640e082f70022 0x39434a808b0ae2 0x10431a8355064e 0x1060d0865c8023)) (q (w 0x26612b807f80ee 0x1a2400883190d1d 0x9b416384b281b3 0x11d419083de81c3) (w 0x384134836f065a 0x2034205811d0236 0x162076c0ed0792 0x4640ca804900e2)))) (q (q (q (w 0xb52024c10f0222 0x29402480dd05ce 0x5540e0801b0146 0x22c17d85710afe) (w 0xc541b7832d0c6a 0xd5431c868704d2 0x3b43418601064e 0x44205868901b2)) (q (w 0x9fc2b6821c8037 0x28c06286350093 0x164171811e80b3 0x3640768683062e) (w 0xd5400883270d12 0x2034205801b01c2 0x6e06c80110d12 0xdc41eb867705a5))) (q (q (w 0xd54344801b0752 0x1a12008c011064e 0xf643af861d024a 0x3941d2401b8d12) (w 0x48c2f3804700b3 0xaec34283d70c3a 0x78a00dc6010036 0x69c1fa8257048a)) (q (w 0x29628e833880e3 0x49c34280370766 0xde00d80710bce 0x20b41db821b0149) (w 0x6e01b861d0036 0xbe201bc4bb062d 0x1874092868500b2 0x1c603886010d12))))) (q (q (q (q (w 0x45426f82cd0905 0x78c0ed81d90a06 0x92c0d3882d0362 0x7d2038c0710036) (w 0x168c26781db01a2 0x34612584090326 0xedc12681310749 0x92c07d860105d2)) (q (w 0x366134826302de 0x36409480d10d09 0x20b403885e70036 0x10243ec819281a3) (w 0x5206cc24b101a 0x644346811301ba 0x4a430083f509be 0x20b406880d90d0a))) (q (q (w 0x179c00d86890496 0x164204401580e2 0x5430e81270d0a 0x5600d80710bce) (w 0x6e13486890581 0x187400d80350d09 0xd62c2818a8037 0x49c30083030d09)) (q (w 0x1a241dd85e70246 0xf8200dc01b0c3a 0x6c00a86850596 0x1d439b40598c3a) (w 0x103408582a10072 0x1c61918389043e 0x59401c85210215 0x16cc059868906e2)))) (q (q (q (w 0x180408f83a101ea 0x4741dd85e70246 0x187400d801500b2 0x3461cb868c8073) (w 0x1034008867f0526 0x37407a86830072 0x1a5408f811d0742 0x179c0918601002a)) (q (w 0xe630e80590776 0x28c0e0828b0365 0xfc03384a50cfe 0xfe31c86870006) (w 0x19fc1d483eb01a1 0xfc1d0811b01ba 0x18d404585710afe 0xd5400883790d06))) (q (q (w 0x190c20682b3078a 0x48c30083270d12 0x6c02c83bb0bce 0x1d3a01fc0390c3a) (w 0x1c1405780d18166 0x1d400a83910baa 0xfc1b8803902ca 0x179c09186010d12)) (q (w 0x187400d80590776 0x13cc06880a081b3 0x85c06c86830fc6 0x1640b280750216) (w 0x6c01f83710072 0x179c09186010d12 0x47200dc61d0776 0xde182801b006e))))))) (q (q (q (q (q (q (w 0x45201cc0990035 0xe41fa82470322 0x1a8c32e40398036 0xa8429080da807f) (w 0x1a241b8803705e2 0xfd202cc0390586 0xbbc15080db0352 0xdc00d80590632)) (q (w 0xe4161868906e2 0x1661ea8642806f 0xe2a03ac03f0035 0x1c1410f8021004a) (w 0x7401780d301aa 0x18ec08d811f068e 0x16410280750742 0x543448039006e))) (q (q (w 0x136c32e401d8036 0x6c00e809b0c76 0x1fea00ec01b007e 0x8600e801b00fe) (w 0xccc04680410671 0x1a2401083850702 0x292010c01d0036 0x8a017c02100c6)) (q (w 0x42408181a1004a 0xf243fd823300ee 0x186c20486930752 0x1a541938689005e) (w 0x8400e801b002a 0x4a40f185e68043 0x7430080210d0a 0x8b425082108043)))) (q (q (q (w 0x102420683330792 0x5434a83270d12 0x86434981fd003a 0x8400d824304ae) (w 0xaec34240118022 0x4600e86010022 0xeb408f839708cd 0x44351854b0c76)) (q (w 0x27432e80210036 0x46010801b0776 0x97200ac3c90049 0xbec13e401b81ba) (w 0x861a686dc803b 0x1922011c45d0d3d 0xbe3d9811f001e 0x6f201bc0bf0865))) (q (q (w 0x17a201cc5e5024e 0x92201fc61f024e 0x842020c2f7063e 0x12437486e7040e) (w 0x74c2f740598152 0x1de0f986f480eb 0xb542c882ad0c81 0x1fe06e80ef0ef6)) (q (w 0x1fe03f87830441 0x50403f81590055 0x1c0c086350176 0xae276811d023e) (w 0xa1203fc4ed0281 0xac034807f0332 0x3d43ad402b8732 0xee417f407f81e2))))) (q (q (q (q (w 0x2661bc8840811b 0x1bfc04dc17b0545 0x22a052c2650143 0x28412c40bb861a) (w 0x35605081ca81a3 0x3206cc0a10fb5 0x2841b3400d8142 0x386050810081b7)) (q (w 0x742072c0a10691 0x28433b40ed8142 0x29e05080a681eb 0x1f207dc0a10fc5) (w 0x284199407d8142 0x406050817c81fb 0xc62081c0a105f1 0x28412a41098142))) (q (q (w 0x43e05082508217 0x8c2088c0a10355 0x2841b941138142 0x466050838c822b) (w 0x19e2092c0a105c9 0x28401941318142 0x4ee050813a8067 0xa420a9c0a10c29)) (q (w 0x3f406d40a18142 0x1bca06dc26904c6 0x2b40d94155834a 0x33c0ae803b059e) (w 0x15fc2b883f905be 0x25c0f6403b8116 0x1ad40d28660812f 0x12425480de82b3)))) (q (q (q (w 0x30206fc27d03d6 0x362060c0070342 0xec4371415d902e 0x7943d5416583be) (w 0x94c0b681d50086 0xbec1b1835904b6 0x15d2021c17b02b2 0xdb410581d505fa)) (q (w 0x1d20b3c15904b6 0x5ec00c803d05c2 0xf60bd808a8033 0x195a03ac17b0425) (w 0x69c3aa416d82b2 0x8f40f381be82df 0xbb4141417d82f6 0x1d520c0c6130de6))) (q (q (w 0x4620c3c21b042e 0x7ac0fe82570342 0x6dc078811b0146 0x13bc354864f0d1e) (w 0x1bca08cc17b01fe 0x6636a86c30032 0xc60ac803100a5 0xc416c829902a5)) (q (w 0x6743aa82450032 0x7fc38a82570342 0x7ac10781fd0406 0x28c02d86d50bea) (w 0x46c08e87810b96 0x3c437e865100f2 0x184c03085270d86 0x193c34781b709e6)))))) (q (q (q (q (q (w 0x18bc07f84ef0d52 0x17d200cc17b0232 0x18bc00c81230b96 0x13cc30980f10232) (w 0x1aa00cc17b0002 0xc60048005014a 0x5ec0458561012d 0xb6436a882b00a7)) (q (w 0x1b0c204840b06f2 0xea439783b50de6 0x1b8c37e865100f2 0x39c3178019015e) (w 0x5ec15740a58eea 0xfac1cb870e81e3 0x1b54022808b0afe 0x37437186c30132))) (q (q (w 0x140e486a90122 0x1dd4073862f0032 0x35a022c17b014a 0x2f61aa80bd043e) (w 0xd208cc17b04d5 0x2f40b280c90076 0x1b8c37e8651066a 0x1b0c379862f01ba)) (q (w 0x1584061403582f6 0xd4c1cb808b04de 0x1b0c00c80910dc6 0x137c387403b82f6) (w 0x15fc11b83eb0e2e 0xec0bd808b04ba 0x47c02d80350daa 0x21406e80af0dc6)))) (q (q (q (w 0x6400281c90d52 0x1a3c3ba80e70c5e 0x1b0c02280a5000e 0x1cbc256815a800b) (w 0xee0bd8082806b 0x11637982ed0069 0x20e0bd80e70105 0x11aa052c17b0301)) (q (w 0x1cfc0bc85450292 0x14c38782dd02da 0x9cc13882f5072e 0x194413f81b30382) (w 0x22c2b886c30dfa 0x56437182270b4a 0xb6407a40bd82f6 0xd941ad871500a6))) (q (q (w 0x29408e805b017a 0x1b541cd80830bea 0x1bf43288079002e 0x6437180050c26) (w 0x20e0f080e70d86 0x20e04186910d1d 0x11401a80b907cd 0xd631786e30de6)) (q (w 0x102c01283d304bd 0x1c540f6820705b2 0x20941aa80d904de 0x5ec361834f06a6) (w 0x46c0a2809100b6 0x2405f808b0ac2 0x20c11180050c26 0x5ec003868f0032))))) (q (q (q (q (w 0x103416c8052808b 0x17d405e835506b6 0x51402d800100ca 0x2402286d50736) (w 0x184c37e865100f2 0x20c3618223000a 0x5ec00380190dc6 0x1bcc1768164808b)) (q (w 0x15fc01a405382f6 0x5ec064808b0b0a 0x1bcc2568053017e 0x64041862f008a) (w 0xa6c3544035800a 0xe0a022c17b006a 0xbb4003839b0092 0x6437180450daa))) (q (q (w 0x5ec01a86a9000a 0xd41c186a8808b 0x201431f800080a7 0x14c13f8355081a) (w 0x28c36a808b0ae2 0x46c27185bd0b4e 0x3bc00c86e3023a 0x5ec02280350d52)) (q (w 0xb6404b86c28003 0x1241aa835b081a 0x1b8c37e865100f2 0x16c05180050c26) (w 0x124c05f86d5075a 0x114000808b0ac2 0x5ec00c80350d52 0x601a86a90706)))) (q (q (q (w 0x7ba002c1890215 0x5ec0ef403582f6 0x14e0bd8210808b 0x7aa03cc17b0839) (w 0x5ec107408382f6 0x2460bd80c88117 0x88204bc17b0439 0x5ec11440a582f6)) (q (w 0x2060bd80808173 0x1ea05ec17b0471 0x5ec067407b82f6 0x30e0bd82b6817f) (w 0x332064c17b04e5 0x5ec0b140cd82f6 0x39e0bd8300819f 0xa1a013c17b004d))) (q (q (w 0x5ec05d414982f6 0x1260bd80488177 0x16202fc17b00bd 0x5ec020405982f6) (w 0x37e0bd80de8083 0xe6200ec17b0039 0x6ec1cc4159833a 0x58e292839882b7)) (q (w 0x27a065c0070195 0x68c1cc40098012 0x5962d78398813f 0x66a0b6c0690731) (w 0x6c42ef417980b6 0xf43a8818b05c2 0x185c30483af0c26 0xe64032843882f7)))))))) (q (q (q (q (q (q (q (w 0x3740cb811c8303 0xcaa08bc177022e 0x1a3a0bbc61302ae 0xebc2a0418985b6) (w 0x1c0430c81850eb2 0x534041418d802e 0x3a0a6c1b704ba 0xe62007c11f0c6e)) (q (w 0x171c00b800f0b52 0x2fa007c129013e 0x3c1a040bf85e6 0x64600b82b4801f) (w 0x3a4324816d005d 0xbe0078191002e 0xdc0c8c6a30731 0xbe007802f0236))) (q (q (w 0x189c091809f0bdd 0x3e0078341005e 0xbe08180a702b9 0xde1b7807d0965) (w 0x1f62fa81230c5d 0x36406d83370aa1 0x8b2053c6a3002e 0x103400a80fd0792)) (q (w 0x1f200ac0a70812 0xd041cc8015034a 0x8cc12e400f801e 0x33425483a50a06) (w 0xe94051817080fb 0x1d406e853b0236 0x1f6103835500fa 0x3e1cc81a3001d)))) (q (q (q (w 0x1022053c15d0811 0x2861bc840d0142 0x5c2066c1550731 0xaaa06dc053036a) (w 0x21400681038436 0x20b40d281868247 0x138407c4155833a 0x6ec0ce812302aa)) (q (w 0x1d0c02580b70732 0x55600783b30e8a 0x1d0a0aec0b701e1 0x41c0cf418782da) (w 0x2fc063419384ae 0xebc0c9821f0e76 0x192407f86df0072 0x4d43ac81330272))) (q (q (w 0x3743a1804b0246 0x57405082810e8a 0x3c0aa8187016e 0x1ae0ce806a8073) (w 0x12c0ae81870072 0xe600787450e86 0x34c1be817300e5 0x1d0c12b81dd01ae)) (q (w 0x3c10b813f016e 0x40a01cc03900e7 0x12c05b8139010a 0x93a042c7450e86) (w 0x41c19d40a182b6 0x1d0c04280a10326 0x1d1405b8257031e 0x340d3806a810b))))) (q (q (q (q (w 0x86c3a287430096 0x3c0aa8073010a 0x2860ad80f880d7 0xea41df80510c91) (w 0x1fc0db8237027a 0x3742ab80a101ee 0x264084816a80a3 0x1fe05b834701aa)) (q (w 0x2660af84910a35 0xbcc1a7835500a5 0x1fc32483af0132 0x2c42a0875b036e) (w 0x7f406e8051068e 0x21410f85830eb2 0x440aa803900e6 0x1d0c025806b000e))) (q (q (w 0x5b400780b70e8a 0xe62007c00f0e86 0x5b408f403989b6 0x3f2028c0c50097) (w 0x3642048025045a 0x3a402b803680a7 0x42a8403786f2 0x14e029810a80af)) (q (w 0x61400b86190301 0x13140d7870e80d7 0x1ce12b8243048e 0x85c26281a90e1d) (w 0x4a430880730436 0x17ca039c09f0be6 0x1cc3168127013e 0x3cc299839880e7)))) (q (q (q (w 0x2160d2870e80ff 0x2606880e90011 0x1302042c0850731 0x204345409986c2) (w 0x1ae2050c67f0d06 0x15b4024c04901c6 0x28605080970152 0x24e049810f08d1)) (q (w 0x1ab200dc2330035 0x23e34e808f00f2 0x2943d681890429 0x2fe05c86c68163) (w 0x1352062c20d0e29 0x31e26286df0292 0x11e204804701f5 0x346360806d0c41))) (q (q (w 0x1b1a069c23f0dc5 0x12ac373405d80ba 0x104a06ac4950dd2 0x1ba42558207016a) (w 0x34205ac6e70c12 0x3463b887830a7e 0x11c092838501f5 0x102c40682f0808f)) (q (w 0x1ce03986f081af 0x1a6206cc3b70481 0x3a6352869d03ee 0x34635c80d10d91) (w 0x28c12b801b0235 0x6dc0f4803503fa 0x154426d86128037 0x17c2a040198032)))))) (q (q (q (q (q (w 0x63400b82e10eb2 0xc2a01ac10d0b92 0xcdc01a807b0346 0x3de27584df0732) (w 0x3dc07cc29d0731 0xa9c07640f7800e 0x4342e480d9076e 0x68c185807b009e)) (q (w 0x18d401e87510ac2 0xe6427580f709be 0xa7419b864881b3 0x189c00b8399000e) (w 0x15fc26f86f70026 0x171403a8523007a 0x4da076c6dd0122 0x10c02d8167051e))) (q (q (w 0x2b405480ab023e 0x9d4040831d0146 0x18d417d83e903ee 0x1b7437786bb01da) (w 0x364375869f0c8e 0x15842b8857f0b62 0x26c275803d012e 0x3660fc87b28087)) (q (w 0x2d4082806b0ac9 0x2d605180b704ce 0x1141aa80950dc5 0x46c43080dd006a) (w 0xf42bf8751016a 0x13ac26f80d90d52 0xd7c0698716808b 0x161203bc0c500ee)))) (q (q (q (w 0x18d4047807700c2 0x11627584df008a 0x7f406e87ff0af9 0x12240518083029a) (w 0x6c0a5805710c2 0x1aa403a81b70a76 0x11a408f406181b2 0x126406f840f0146)) (q (w 0x6c0a586e305f6 0x25c0db853b0b62 0x18431a86a900ea 0x13ac26f8045010e) (w 0x80406d40458086 0xbcc31a812d0b2a 0x146c00e8495046a 0x6dc21784ab004e))) (q (q (w 0x25c2d880750a76 0x13ec0ac8576803b 0x189c00e86f5010e 0x6dc03a85230b86) (w 0x1a7c32386dd0dee 0x118c26f80450dd6 0x35200ec4eb0086 0x72013c1b70932)) (q (w 0x7c408a401d8136 0x10e0d784510352 0x532022c33700ad 0x218429980a301ba) (w 0x1863548399008a 0x152041c37b0731 0xdec00c4055836e 0xe640ab80b10686))))) (q (q (q (q (w 0x15c400380610c6a 0x186066801d007a 0x50400d814b0881 0x1672047c0750a76) (w 0xc2c36181ed00b6 0x52c22281a304de 0x15840a0801b0732 0x25603a853b007a)) (q (w 0x26c030801d0d52 0xe92030c397003b 0x7407f40b5803a 0x17c035830a803b) (w 0x1a6436486b901a2 0xd5c297405f814a 0x1b8c03c82ad0e3e 0x1dc31a805f0e2e))) (q (q (w 0x21401e857f0ea2 0x2dc0c3819280bf 0xd203cc21f0e8a 0x18c03c800903f6) (w 0xc2c05e807b06aa 0x18ba004c4fb00d6 0x1aa4371871700da 0x1d4291803d0afe)) (q (w 0x1d5201ac0910b8a 0xc2c05e835500c6 0x87c12b818f0ec2 0x6b40b7406389f6) (w 0x18d4031804f0616 0x1d4401a84fb0012 0x7402f8085007a 0x2606680b500c2)))) (q (q (q (w 0x763a287210e85 0x26c1cf809b0011 0x178403685ec8013 0x2dc09140358bf2) (w 0xc2027c01d0e8a 0x1d0c00e804f033a 0xecc03780b10766 0x1c3a00ec4e1000e)) (q (w 0x1b8c31786c3029e 0xf42bf83a90d52 0x75c388403189c2 0x1f40a5819b0d8e) (w 0x1aa4154801b022e 0x158420480d7058a 0xd0403a853b007a 0x1416c802f003a))) (q (q (w 0xe6405880150062 0x137c1d2800709c2 0x102413083a4800b 0x5622b8377005e) (w 0x761c480710811 0x3a2017c0dd0231 0x6a018c6030152 0x1d408b853b019e)) (q (w 0x4bc005805b0732 0x7431a8031036e 0x25c2d885710262 0xb6400a83a509c2) (w 0x137c01e856101c2 0xd4414a82f08017 0x2dc1bc8805081a 0x1c6c00986e6802b))))))) (q (q (q (q (q (w 0xa7402240138d56 0x15a022c399000e 0xac4117404f89b6 0x1aa44038117090e) (w 0x1c0ce829d009e 0x13ac1cb80450732 0x25c2d88054808b 0x1560bb8714809f)) (q (w 0x13e354804f01fd 0x29c019823b1081 0x5600a83790e8a 0x18ba019c0070161) (w 0x1c5c2a8806d0d46 0x600086a90dc6 0x15fc26d805f8e1e 0x171403a8523007a))) (q (q (w 0x18602783990122 0xf42bf833700bd 0x2442e280750a46 0x152027c399009e) (w 0x15c4027863500c2 0x1940a2404f807a 0x98420440558222 0x13202fc37708ae)) (q (w 0xafc237404d8f2e 0x1340a9840b0592 0x6c08b814b0336 0x7402f86350062) (w 0x15c4003829d00aa 0x13ac03a853b007a 0x1022018c399039e 0xe5a012c377004a)))) (q (q (q (w 0x5e409b40318062 0x4da026c40b05b2 0xf140a982d9060e 0xdec08b86c3009a) (w 0x17c1cc814b0c6a 0x14ec01e85610036 0xc402386a900ea 0x31a026c0ff0e12)) (q (w 0x13ec07a819d05b2 0x17c05840558342 0xc4026809f000e 0x674376805480c3) (w 0x32a02ac4fb0342 0x2031c11d0a2a 0x154387806300d2 0x18401286350732))) (q (q (w 0xf42bf809f003a 0x2442e280750a46 0x90202ac04d0062 0x1b4315839909f6) (w 0x1a9437087070e1a 0xf42bf804d00aa 0x2442e280750a46 0x4d4095404d8062)) (q (w 0x14c204803700ab 0x15a00bc13b002e 0x81c0b880a310c2 0x1aa400b862f0026) (w 0x137c00a80d90682 0x148c29d803d0afe 0x13ac04885c500ea 0x45c0bf4013872e))))) (q (q (q (w 0xa143dc8444802b 0x6c207814b08d2 0x4c31a86a9004e 0x1d404b853b0b62) (w 0x4e26f839709d6 0xe6200bc0670731 0x5441cc40378912 0x186080839880a7)) (q (w 0xe62032c38f0731 0xa41cc406782c2 0x1a611283988053 0xe6200cc0190731) (w 0x3c31a40018002 0x324059856e80d7 0x47c05180890f62 0x1ac09b805b023a))) (w 0x1b0c07c809f0616 0x2401e8561000e 0x5b8e12 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7708172398804795323995495330791531),(2,76473708756676224744898615),(3,183),(4,15033909280),(5,76473745650164372164001847),(6,98967590600851),(7,1761313),(8,12214255649),(9,74962256311735310542651447),(10,837763546653089847),(11,1171595),(12,131956093304856),(13,1396179110363324454),(14,136904298406032),(15,103371643597288691664085014),(16,8265123215508995792923),(17,8264979098125117898785),(18,1121520016904872050),(19,7505115550092362003010017387044919),(20,2031736),(21,127007955837043),(22,136903694917813),(23,698121170335785047),(24,623997044287598296967239122999),(25,72544183289052021977989235),(26,63145348291008882482235112238170464272),(27,15771943051),(28,1253511),(29,1261713),(30,428),(31,6862891436133170233377),(32,517967839459205205),(33,16712081639),(34,623996742056143393309945446455),(35,136904298946705),(36,103371644061172647422779414),(37,1228935),(38,76171514195260714870325303),(39,76171477301774766810021943),(40,1761415),(41,136904701657257),(42,9150666051473898553478),(43,16107257990),(44,623996741243946144036853047321),(45,9150666053678559658170),(46,1116976276444995662),(47,9187559536327413334131),(48,98967590600846),(49,8043744288722673401998),(50,981886983818387591),(51,1035927981263011974),(52,15503540359),(53,704545),(57,128657893703713),(58,432),(59,7140032177227444083076540836536352),(63,1532043),(64,4243215057748501389391),(65,1794187),(66,1917034),(67,1135044010798555251),(69,544983387359035417),(70,104576695600647841765367834),(71,74962256307231703532265527),(72,413),(73,8523359631341660733583),(74,594281949540834658390943162423),(75,420),(76,54408008319307975739777111),(77,241),(78,99516339609744),(79,145),(80,69521278227975674916429849),(82,416),(92,481935743771099215),(93,47834259308566),(95,9150125551345268908114),(96,169),(97,544988887400505424),(102,1835104),(111,616528899539132577154924429334),(113,846820508149126327687409426454),(114,98968060395688),(115,4612231007314721300560),(120,1228945),(124,129208052793483),(127,1794162),(137,842270997390508185),(152,139104932864145),(160,15705333875),(161,8634112177563386011744),(163,103372345069028722682322966),(164,481935193277063238),(172,173),(173,1761467),(177,102815814008966),(178,1053944578527314058),(179,17377065107396725235215872413134773559489896203139951542550534),(180,76170370100764090078830625),(182,1171591),(186,102814740168732),(189,76170370100738250951483416),(190,6936868843000473018281953585455155),(193,1053944578930204810),(197,1585320401323098192),(200,1286283),(224,1540279456911474710),(225,111829881547431942942285874),(230,1117015867252736089),(251,103367400792108542871592982),(258,10537345171),(322,1040455773099180166),(324,12618090910408166268998),(329,4612167953620597448730),(338,9150593986729276547159),(348,16711639221),(373,1558366973212639306),(383,12765664863547799822362),(389,131956428898385),(407,7505115550092362133623752429551632),(415,1121520016770629777),(417,12618009843414642122777),(418,16107602088),(449,1532018),(459,1925234),(462,846825948315481241548315213846),(466,2072690),(475,12147990681),(544,1117024664487215270),(564,1040455773099180175),(575,981868841540862042),(604,837768498281513018),(620,136904298659993),(633,14698094739),(637,16711590045),(657,3547451),(669,3547447),(672,981864992377716826),(675,1035908187906162790),(682,131951059804241),(688,3514703),(693,67707889381477186628796509),(694,3449175),(696,3514711),(703,3514715),(711,47153494062834282639663137),(712,1053922586415644778),(728,3449203),(730,1135030266030686301),(734,1135030815786868892),(739,702645114417979425),(749,8486466127797655748697),(794,1753174),(800,80273610948686),(804,1008886590141939808),(820,11585073225236054728730),(823,1135033558256771143),(892,74962256266689966742110352),(940,1134987379708313724),(941,837749804301860922),(955,12550611091),(957,102814740168794),(961,3416411),(1026,15101264077),(1060,10336018567),(1066,16617195862012337906097615151594356742),(1072,1228939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x8142a080e70eb1 0x18c2036c0c30b6a 0x26c02d406f824e 0x1c617d80de80b7) (w 0x37408d80a308fe 0x87c12b82330cd2 0x1e60db80750a46 0x171c0c584fb0131)) (q (w 0x1614354807902d2 0xc2c379806b0122 0x26c060809f072e 0x2400380f902b2) (w 0x16e27584df00b6 0x20c13a83430031 0x1c2436180970ada 0x24066806b0136))) (q (q (w 0x3c01983a48033 0x16c004809b0032 0xc2c07386e28067 0x33438a809f0e2e) (w 0xcc04d806b0032 0xe4000407b8012 0x171c27d834480fb 0x1ec060809f00fa)) (q (w 0x171406680850136 0x1e0c03a85230122 0x2402d8019014a 0x6443ad40198066) (w 0x8c01f8039040a 0xe414240238d3e 0xfe0bd86048067 0x4a42078033039a)))) (q (q (q (w 0x137c275832f004e 0x25c2d881b7001e 0x1d429d801b0296 0x27c011839700d6) (w 0x1bda013c0090032 0x1b740108627011a 0x1924279820509be 0x1bd4045860b0072)) (q (w 0x6c0a58037004e 0x1d4052853b0f06 0x27c01181b700d6 0x262010c3970012) (w 0x171c0c584fb02b2 0x52c01b807902d2 0x1d42c2853b0036 0x27c1cb806b0122))) (q (q (w 0x1bcc26f80c109d6 0x8c010809b0616 0x23a010c009013e 0x592013c3a50136) (w 0x50400d814b08d2 0x14ec007808301fe 0x274006403380ea 0x60c060806900aa)) (q (w 0x1ba006c09f02b2 0x171c01a806500da 0x2442e28555001a 0x2943c180750a46) (w 0x8c013803300d6 0x8404280cd013e 0xd604d80190012 0xd4001809b0001))))) (q (q (q (q (w 0x2442e28085004e 0x2943c180750a46 0x8404f80230066 0xe92001c0090032) (w 0x27c0118021012a 0x2400c80030086 0x5640498060804f 0x171a01ac0c109f6)) (q (w 0x10c013803500fa 0x148c3c180330006 0x24403a80a50b8a 0x214066809f0046) (w 0x64004800f0042 0x3e1b080588007 0x1c00180110011 0x26c26f80450007))) (q (q (w 0xc04d80128013 0x2c01840098012 0x1362009c0030136 0x69c25c4019843e) (w 0xddc02f833f005a 0x215417540218006 0x9dc1ad81b90812 0x2ec0e08071028e)) (q (w 0x8431a82fb0152 0x1a8434e86990c06 0x15fc2b880030c7a 0xdc02b4021807a) (w 0x6c0a5804300d2 0x14ec00c8021002a 0x13ac021808700ea 0x2400984df072e)))) (q (q (q (w 0x1400140098006 0x26c02740058136 0x1104002c0050012 0x6c0a580090282) (w 0x4e35480750a76 0x3fa00cc09b074a 0x64400640138026 0x8e004870e801b)) (q (w 0x148c04885c500f9 0x9e01e857f00ea 0x9c37c80510001 0x27c00685bd0046) (w 0xf42bf80910b8a 0x2400c80750a46 0x26c00980050006 0x740298020800b))) (q (q (w 0x2c1d284e10282 0xc00480050262 0x52c0348284801b 0x34009c01b002a) (w 0x50402f80750a76 0x24098800b074a 0x4a005c0050006 0x50402f80750a76)) (q (w 0x2600180050012 0x2c026804701fe 0x363548003000a 0xd4031816d0001) (w 0x15fc04885c5003a 0xc03a8523007a 0x8c04f8009004a 0x2c02686a9001a)))))) (q (q (q (q (q (w 0x1a3c04d80050006 0xba000c09b000e 0x17400f40038752 0x7dc32040058d72) (w 0x9d42ed40098a82 0x16002839d01c6 0x181430481f70c1d 0xf42b880488017)) (q (w 0x4e2768000801b 0x200ac0f30001 0x3bc000401981d6 0x7627780008037) (w 0x200fc3830001 0x1dec00040218eee 0x960ba80008047 0x2013c1130001))) (q (q (w 0xae4000402d89c6 0xc60b18000805f 0x2019c15b0001 0xac000403580fe) (w 0xb404d80768003 0xcc04885850c6a 0x70c17d817c8057 0x1bc401bc6bb04ea)) (q (w 0xac34286ef0dba 0x18d404b856d0b62 0xae019801d0026 0x218408d80190b1d) (w 0x28c07880390042 0x44007800d007e 0x2fa006c0330c6a 0xa941af83f705f6)))) (q (q (q (w 0x1cc31a802d001a 0x7401980130056 0x1bbc01b86dc801b 0x25c2b685b1001a) (w 0x4c01580730022 0x7c0198635003a 0x8c1498640801b 0x6c00a80dd004a)) (q (w 0x36003800c801f 0x151a008c3610141 0xc403380170012 0x46c051800b015e) (w 0xf42b886350022 0x2600f801d0066 0x7c005c0110015 0x5b442481210146))) (q (q (w 0x18d401e80090ae2 0xbfa004c01d0066 0x6406e80230ad6 0x2a008c01b002a) (w 0x15c402580a30166 0x2401e857f0022 0x7c0198635003a 0xa3c02081668013)) (q (w 0x15fc05680a90156 0x2ec0a480b90ac2 0x204378803d0286 0x1bac342801305f6) (w 0x1aec13a86dd0c8e 0x74004801f0dde 0x3426180330c6a 0xedc0724007800e))))) (q (q (q (w 0x140608159004e 0xbc405180290b7a 0xb4019803b0236 0x1024001840d100a) (w 0x3c00d85908007 0x28c337811b0096 0xc1aa81c10512 0xb401a86e305f6)) (q (w 0x4c01e85710c6a 0x26c00e80070066 0x26c1a24003803e 0xe001802f0182) (w 0x7c00180330001 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h56 h59 h61 h79 h80 h88 h95 h96 h97 h103 h111 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1398,Z2459,Z3923⟩,⟨(R u1 Z426 1),Z1781,Z2799,Z4039⟩,⟨Z679,Z2083,(R u125 Z3212 125),Z4148⟩,⟨Z1072,Z2261,Z3741,Z1072⟩⟩,⟨⟨(R u65 Z118 65),Z1444,(R u34 (R u18 Z2557 18) 34),(R Z3949 u103 103)⟩,⟨(R Z510 u66 66),(R u98 Z1838 98),(R u125 Z2956 125),Z4057⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2145 98),Z3337,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1213 88) 96),Z2309,Z3799,(R u96 (R u88 Z1213 88) 96)⟩⟩,⟨⟨(R u1 Z195 1),Z1536,(R (R Z2642 u119 119) u123 123),(R Z3994 u103 103)⟩,⟨Z554,(R u98 Z1937 98),Z3017,(R Z4109 u103 103)⟩,⟨(R u82 Z909 82),(R Z2193 u59 59),Z3595,(R u82 Z909 82)⟩,⟨Z1267,Z2349,Z3866,Z1267⟩⟩,⟨⟨(R u79 Z328 79),(R u34 (R Z1729 u2 2) 34),Z2699,(R Z4020 u23 23)⟩,⟨Z626,Z2020,(R u127 (R u125 Z3153 125) 127),Z4127⟩,⟨Z967,Z2230,Z3686,Z967⟩,⟨Z1341,Z2378,Z3896,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1410,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3930⟩,⟨(R u65 Z443 65),Z1799,(R u88 Z2901 88),Z4043⟩,⟨Z707,Z2093,(R u63 Z3246 63),(R Z4154 u56 56)⟩,⟨(R u18 Z1094 18),Z2268,Z3760,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1470 u61 61),(R u98 (R u82 Z2583 82) 98),Z3954⟩,⟨Z522,Z1852,Z2965,(R Z4061 u56 56)⟩,⟨Z795,(R u98 Z2154 98),Z3399,Z795⟩,⟨(R u96 (R u88 Z1223 88) 96),Z2329,Z3823,(R u96 (R u88 Z1223 88) 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1541 96),Z2655,Z4000⟩,⟨Z558,(R u98 Z1948 98),(R Z3093 u59 59),(R Z4113 u103 103)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2200,Z3620,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1282,Z2359,Z3875,Z1282⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),(R Z4025 u23 23)⟩,⟨(R u79 Z646 79),Z2055,(R u127 (R u125 Z3163 125) 127),Z4132⟩,⟨(R u88 (R u82 Z997 82) 88),Z2240,Z3716,(R u88 (R u82 Z997 82) 88)⟩,⟨(R Z1363 u59 59),(R u63 Z2388 63),Z3902,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1425 96),Z2499,Z3935⟩,⟨(R u65 Z450 65),(R u34 Z1811 34),Z2922,Z4047⟩,⟨(R Z720 u80 80),(R Z2112 u97 97),(R u63 Z3270 63),Z4160⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2276,Z3765,(R u88 (R u82 Z1114 82) 88)⟩⟩,⟨⟨Z146,(R Z1494 u95 95),(R (R Z2615 u55 55) u59 59),Z3959⟩,⟨Z541,(R (R Z1900 u97 97) u103 103),Z2978,Z4083⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2161 98),Z3495,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2333,Z3837,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z1566 63),Z2678,(R Z4009 u56 56)⟩,⟨Z607,(R Z1979 u55 55),Z3117,Z4118⟩,⟨Z950,(R (R Z2221 u111 111) u123 123),Z3639,Z950⟩,⟨(R u82 Z1316 82),Z2368,Z3880,(R u82 Z1316 82)⟩⟩,⟨⟨Z383,Z1751,Z2753,(R Z4029 u23 23)⟩,⟨(R u79 Z657 79),(R Z2060 u103 103),(R u125 Z3175 125),Z4136⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2252,Z3722,(R u88 (R u82 Z1008 82) 88)⟩,⟨Z1375,(R u63 Z2399 63),Z3911,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1433 96),(R Z2537 u97 97),Z3942⟩,⟨Z472,(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),(R Z4053 u103 103)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z2122 34),Z3328,Z4165⟩,⟨(R u88 Z1161 88),(R Z2299 u61 61),Z3789,(R u88 Z1161 88)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1527 96),Z2624,Z3983⟩,⟨Z546,(R u34 Z1916 34),Z3004,(R Z4104 u103 103)⟩,⟨(R u82 Z901 82),Z2172,Z3574,(R u82 Z901 82)⟩,⟨Z1251,Z2339,Z3859,Z1251⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R u1 Z1663 1) 34),Z2690,Z4015⟩,⟨(R Z616 u80 80),Z2011,(R (R Z3122 u123 123) u128 128),Z4122⟩,⟨Z962,Z2226,Z3680,Z962⟩,⟨(R u82 Z1328 82),Z2374,Z3884,(R u82 Z1328 82)⟩⟩,⟨⟨Z406,Z1765,Z2782,(R Z4033 u23 23)⟩,⟨Z669,Z2070,(R Z3200 u61 61),Z4142⟩,⟨Z1043,Z2256,Z3735,Z1043⟩,⟨(R (R Z1392 u95 95) u123 123),Z2450,Z3917,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1402,Z2460,Z3924⟩,⟨(R u65 Z434 65),Z1792,Z2802,Z4040⟩,⟨Z694,Z2086,(R Z3229 u128 128),Z4150⟩,⟨Z1074,Z2262,Z3756,Z1074⟩⟩,⟨⟨(R u65 Z125 65),Z1447,(R u34 (R u18 Z2560 18) 34),Z3950⟩,⟨Z512,(R u98 Z1839 98),(R u125 Z2957 125),Z4058⟩,⟨Z788,(R u98 Z2148 98),Z3339,Z788⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u125 Z2312 125),Z3803,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1538 96),(R Z2644 u123 123),Z3996⟩,⟨(R u79 Z555 79),(R u98 Z1942 98),Z3071,(R (R Z4110 u56 56) u103 103)⟩,⟨(R u82 Z910 82),(R Z2195 u59 59),Z3596,(R u82 Z910 82)⟩,⟨Z1273,Z2356,Z3868,Z1273⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1735 98),Z2700,(R (R Z4022 u23 23) u103 103)⟩,⟨Z627,Z2051,(R u127 (R u125 Z3154 125) 127),(R Z4129 u56 56)⟩,⟨(R u18 Z973 18),Z2231,Z3688,(R u18 Z973 18)⟩,⟨Z1342,Z2379,Z3899,Z1342⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1414,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3931⟩,⟨(R u65 Z446 65),(R u34 Z1801 34),(R u88 Z2904 88),Z4044⟩,⟨Z716,Z2094,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4155⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2270,Z3762,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1471 u61 61),(R u98 (R u82 Z2586 82) 98),Z3955⟩,⟨Z528,Z1854,Z2966,Z4063⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3439,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u88 Z1224 88),Z2330,Z3830,(R u88 Z1224 88)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1542 96),Z2656,Z4004⟩,⟨Z562,(R u98 Z1949 98),(R Z3094 u59 59),Z4114⟩,⟨Z917,Z2205,Z3632,Z917⟩,⟨Z1285,Z2361,Z3876,Z1285⟩⟩,⟨⟨(R Z349 u103 103),(R u98 Z1740 98),(R (R Z2726 u55 55) u61 61),(R Z4026 u23 23)⟩,⟨(R u79 Z647 79),Z2056,(R u127 (R u125 Z3164 125) 127),Z4133⟩,⟨(R u82 Z998 82),Z2242,Z3718,(R u82 Z998 82)⟩,⟨(R Z1364 u59 59),(R u63 Z2390 63),(R Z3906 u103 103),(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 Z1426 96),Z2511,(R Z3936 u56 56)⟩,⟨(R u65 Z452 65),Z1824,(R (R Z2933 u59 59) u61 61),Z4048⟩,⟨(R Z721 u80 80),(R Z2115 u97 97),Z3317,(R Z4162 u56 56)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2281,Z3773,(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨Z158,Z1500,(R (R Z2619 u55 55) u59 59),Z3960⟩,⟨(R u79 Z543 79),Z1905,Z2992,Z4093⟩,⟨(R u82 (R u65 Z864 65) 82),Z2166,Z3496,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u88 Z1231 88),Z2335,Z3840,(R u88 Z1231 88)⟩⟩,⟨⟨Z249,(R (R (R Z1574 u15 15) u23 23) u32 32),Z2679,(R Z4010 u56 56)⟩,⟨(R Z612 u80 80),(R Z1982 u55 55),(R (R Z3118 u123 123) u128 128),Z4119⟩,⟨Z952,(R (R Z2222 u111 111) u123 123),Z3641,Z952⟩,⟨(R u82 Z1319 82),Z2369,Z3881,(R u82 Z1319 82)⟩⟩,⟨⟨(R u88 Z385 88),Z1752,Z2761,(R (R Z4030 u23 23) u56 56)⟩,⟨(R u79 Z658 79),Z2064,Z3177,(R Z4137 u56 56)⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2253,Z3724,(R u88 (R u82 Z1009 82) 88)⟩,⟨(R Z1388 u95 95),Z2435,Z3913,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1437 96),(R Z2538 u97 97),(R Z3943 u23 23)⟩,⟨Z486,(R u98 Z1829 98),(R u125 Z2944 125),Z4054⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z2125 34),Z3331,Z4167⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2300 u61 61),Z3791,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1528 96),Z2630,Z3984⟩,⟨Z548,(R u34 Z1917 34),Z3007,(R Z4105 u103 103)⟩,⟨(R u82 Z902 82),Z2177,Z3579,(R u82 Z902 82)⟩,⟨Z1262,Z2341,Z3860,Z1262⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1666 1) 34),Z2691,Z4016⟩,⟨(R Z617 u80 80),Z2013,(R Z3123 u128 128),Z4123⟩,⟨Z963,Z2227,Z3682,Z963⟩,⟨(R u82 Z1329 82),Z2375,Z3885,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1766,Z2783,Z4034⟩,⟨Z671,Z2076,(R Z3201 u61 61),Z4144⟩,⟨Z1063,Z2257,Z3737,Z1063⟩,⟨(R (R Z1393 u95 95) u123 123),Z2453,Z3918,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1403,Z2472,(R Z3928 u103 103)⟩,⟨(R u65 Z437 65),(R (R Z1794 u97 97) u103 103),Z2804,Z4041⟩,⟨Z695,Z2088,(R u63 Z3235 63),Z4152⟩,⟨Z1076,Z2266,Z3758,Z1076⟩⟩,⟨⟨(R u65 Z126 65),Z1453,(R u34 (R u18 Z2561 18) 34),Z3951⟩,⟨Z516,(R u98 Z1840 98),Z2958,Z4059⟩,⟨Z790,(R u98 Z2151 98),Z3341,Z790⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u125 Z2321 125),Z3806,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1539 96),(R (R Z2646 u119 119) u123 123),Z3998⟩,⟨(R u79 Z556 79),(R u98 Z1943 98),Z3086,(R Z4111 u103 103)⟩,⟨(R u82 Z912 82),(R Z2196 u59 59),Z3611,(R u82 Z912 82)⟩,⟨Z1274,Z2357,Z3873,Z1274⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1736 98),Z2706,(R Z4023 u23 23)⟩,⟨Z628,Z2052,(R u127 (R u125 Z3161 125) 127),Z4130⟩,⟨(R u18 Z974 18),Z2233,Z3697,(R u18 Z974 18)⟩,⟨Z1349,Z2380,(R Z3900 u23 23),Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1421 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3933⟩,⟨(R u65 Z447 65),(R u34 Z1802 34),(R (R Z2906 u119 119) u128 128),Z4045⟩,⟨(R Z718 u80 80),Z2102,(R u63 Z3265 63),Z4157⟩,⟨(R u82 Z1107 82),Z2273,Z3763,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1473 u61 61),(R u98 (R u82 Z2587 82) 98),Z3956⟩,⟨Z532,Z1866,Z2971,Z4064⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2158 98),Z3458,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 (R u88 Z1225 88) 96),Z2331,Z3833,(R u96 (R u88 Z1225 88) 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1546,(R Z2670 u56 56),Z4006⟩,⟨Z588,(R u98 Z1950 98),(R Z3096 u59 59),Z4115⟩,⟨(R Z938 u23 23),(R (R Z2217 u111 111) u123 123),Z3633,(R Z938 u23 23)⟩,⟨Z1286,Z2363,Z3878,Z1286⟩⟩,⟨⟨(R Z377 u24 24),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u125 Z2731 125),(R Z4027 u23 23)⟩,⟨(R u79 Z648 79),Z2057,(R u127 (R u125 Z3165 125) 127),Z4134⟩,⟨(R u82 Z1000 82),Z2249,Z3719,(R u82 Z1000 82)⟩,⟨(R Z1366 u59 59),(R u63 Z2394 63),Z3908,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1427 96),Z2512,Z3938⟩,⟨Z460,(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z4049⟩,⟨(R Z723 u80 80),Z2117,Z3318,(R Z4163 u56 56)⟩,⟨(R u82 Z1119 82),Z2283,Z3774,(R u82 Z1119 82)⟩⟩,⟨⟨Z159,Z1509,(R (R Z2620 u55 55) u59 59),(R Z3981 u23 23)⟩,⟨(R u79 Z544 79),(R u34 Z1910 34),Z2994,(R Z4095 u56 56)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2170,Z3503,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,Z2336,Z3854,Z1235⟩⟩,⟨⟨Z261,(R u96 (R u88 Z1643 88) 96),Z2681,Z4012⟩,⟨(R Z613 u80 80),(R Z1983 u55 55),(R (R Z3119 u123 123) u128 128),(R Z4120 u56 56)⟩,⟨Z960,Z2223,Z3644,Z960⟩,⟨(R u82 Z1323 82),Z2370,Z3882,(R u82 Z1323 82)⟩⟩,⟨⟨Z386,Z1763,Z2762,(R Z4031 u23 23)⟩,⟨(R u79 Z659 79),Z2065,(R Z3198 u61 61),Z4139⟩,⟨(R u82 Z1011 82),Z2254,Z3725,(R u82 Z1011 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2446,(R Z3914 u56 56),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1438 96),(R Z2539 u97 97),Z3944⟩,⟨Z491,(R u98 Z1836 98),(R u125 Z2945 125),Z4055⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z2131 34),Z3333,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z2302 u61 61),Z3794,(R u96 (R u88 Z1210 88) 96)⟩⟩,⟨⟨(R Z193 u66 66),(R u96 Z1529 96),Z2636,Z3985⟩,⟨(R u79 Z550 79),(R u98 Z1932 98),Z3015,(R Z4107 u103 103)⟩,⟨(R u82 Z903 82),Z2183,Z3589,(R u82 Z903 82)⟩,⟨Z1264,Z2343,Z3861,Z1264⟩⟩,⟨⟨Z304,(R u34 (R u1 Z1668 1) 34),Z2696,(R Z4017 u23 23)⟩,⟨Z618,Z2015,(R u127 (R u125 Z3151 125) 127),Z4124⟩,⟨Z964,Z2228,Z3683,Z964⟩,⟨(R u82 Z1331 82),Z2376,Z3886,(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1770,Z2793,Z4036⟩,⟨Z674,Z2077,(R u125 Z3209 125),(R Z4145 u56 56)⟩,⟨Z1065,Z2258,Z3738,Z1065⟩,⟨Z1394,Z2456,Z3921,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1404,(R (R Z2482 u111 111) u128 128),Z3929⟩,⟨(R u65 Z440 65),(R (R Z1795 u97 97) u103 103),Z2805,Z4042⟩,⟨Z703,Z2089,(R u63 Z3236 63),Z4153⟩,⟨(R u18 Z1083 18),Z2267,Z3759,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1464,(R u98 (R u82 Z2577 82) 98),Z3952⟩,⟨Z521,(R u98 Z1841 98),(R Z2962 u123 123),Z4060⟩,⟨Z792,(R u98 Z2152 98),Z3392,Z792⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z2324 u111 111),Z3813,(R u96 (R u88 Z1222 88) 96)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1540 96),Z2647,Z3999⟩,⟨(R u79 Z557 79),(R u98 Z1944 98),(R Z3092 u59 59),(R Z4112 u103 103)⟩,⟨(R u82 Z914 82),Z2198,Z3613,(R u82 Z914 82)⟩,⟨Z1277,Z2358,Z3874,Z1277⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1737 98),Z2710,(R Z4024 u23 23)⟩,⟨(R u79 Z645 79),Z2054,(R u127 (R u125 Z3162 125) 127),Z4131⟩,⟨(R u18 Z985 18),Z2235,Z3703,(R u18 Z985 18)⟩,⟨Z1355,(R u63 Z2385 63),Z3901,Z1355⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1424,Z2488,Z3934⟩,⟨(R u65 Z449 65),(R u34 Z1810 34),Z2912,(R Z4046 u56 56)⟩,⟨(R Z719 u80 80),Z2106,(R u63 Z3267 63),(R Z4158 u56 56)⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2275,Z3764,(R u88 (R u82 Z1113 82) 88)⟩⟩,⟨⟨Z139,(R u125 Z1493 125),Z2594,(R Z3957 u56 56)⟩,⟨(R u79 Z539 79),Z1867,Z2977,(R Z4079 u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2160 98),Z3488,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 (R u88 Z1226 88) 96),Z2332,Z3835,(R u96 (R u88 Z1226 88) 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1551,(R Z2673 u56 56),Z4008⟩,⟨Z590,Z1959,Z3113,Z4117⟩,⟨Z948,(R (R Z2219 u111 111) u123 123),Z3637,Z948⟩,⟨Z1288,Z2367,Z3879,Z1288⟩⟩,⟨⟨(R Z378 u24 24),Z1746,(R Z2749 u119 119),(R Z4028 u23 23)⟩,⟨(R u79 Z656 79),(R Z2059 u103 103),(R u127 (R u125 Z3166 125) 127),Z4135⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2250,Z3721,(R u88 (R u82 Z1007 82) 88)⟩,⟨(R Z1367 u59 59),(R u63 Z2396 63),Z3909,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1432 96),Z2525,Z3939⟩,⟨Z471,(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61),Z4051⟩,⟨(R u79 Z761 79),(R u34 Z2119 34),Z3327,(R Z4164 u56 56)⟩,⟨(R u88 Z1158 88),(R Z2297 u61 61),Z3787,(R u88 Z1158 88)⟩⟩,⟨⟨Z187,Z1510,Z2623,(R Z3982 u23 23)⟩,⟨(R u79 Z545 79),(R u34 Z1911 34),Z2995,(R Z4103 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2171,Z3572,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1248,Z2337,Z3858,Z1248⟩⟩,⟨⟨Z282,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2682,Z4014⟩,⟨(R Z614 u80 80),(R Z1984 u55 55),(R (R Z3120 u123 123) u128 128),Z4121⟩,⟨Z961,Z2224,Z3654,Z961⟩,⟨(R u82 Z1325 82),Z2371,Z3883,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z401 u80 80),Z1764,(R Z2779 u56 56),(R Z4032 u23 23)⟩,⟨(R u79 Z660 79),Z2067,(R Z3199 u61 61),Z4140⟩,⟨Z1023,Z2255,Z3733,Z1023⟩,⟨(R (R Z1390 u95 95) u123 123),Z2448,Z3916,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1439 96),(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨(R Z509 u66 66),(R u98 Z1837 98),Z2948,Z4056⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z2134 34),Z3335,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u88 Z1212 88),(R u125 Z2308 125),Z3795,(R u88 Z1212 88)⟩⟩,⟨⟨Z194,(R u96 Z1530 96),(R (R Z2641 u119 119) u123 123),Z3986⟩,⟨(R u79 Z551 79),(R u98 Z1936 98),Z3016,(R Z4108 u103 103)⟩,⟨(R u82 Z907 82),(R Z2191 u59 59),Z3591,(R u82 Z907 82)⟩,⟨Z1265,Z2345,Z3864,Z1265⟩⟩,⟨⟨Z307,(R u34 (R u1 Z1669 1) 34),Z2697,(R Z4018 u23 23)⟩,⟨Z625,Z2016,(R u127 (R u125 Z3152 125) 127),Z4126⟩,⟨Z966,Z2229,Z3684,Z966⟩,⟨(R u82 Z1332 82),Z2377,Z3895,(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1780,Z2794,(R Z4038 u103 103)⟩,⟨Z675,Z2080,(R u125 Z3211 125),(R Z4146 u56 56)⟩,⟨Z1070,Z2259,Z3739,Z1070⟩,⟨Z1397,Z2458,(R Z3922 u23 23),Z1397⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
